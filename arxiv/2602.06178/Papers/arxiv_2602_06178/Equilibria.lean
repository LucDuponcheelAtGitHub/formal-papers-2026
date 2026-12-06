module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rocio Balderrama, Ignacio Ceresa Dussel,
   Constanza Sanchez de la Vega, "Optimal Control Strategies for Epidemic Dynamics: Integrating
   SIR-SI and Lotka--Volterra Models", arXiv:2602.06178, https://arxiv.org/abs/2602.06178.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06178.Model

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Equilibria and Basic Reproduction Number $R_0$ (`arXiv:2602.06178`)

Formalizes the equilibrium points, basic reproduction number $R_0$, and equilibrium classification
of Section 3.1--3.2 of Rocio Balderrama, Ignacio Ceresa Dussel, and Constanza Sanchez de la Vega
(*Optimal Control Strategies for Epidemic Dynamics: Integrating SIR-SI and Lotka--Volterra
Models*, `arXiv:2602.06178`, `arXiv math.OC (2026)`):

- Disease-free equilibria `eqOne` ($E_1 = (1, 0, 0, 0, 0)$) and `eqTwo` ($E_2 = (1, 0, 1, 0, 1)$),
  endemic equilibrium `eqEndemic` ($E_e = (S_h^*, I_h^*, S_v^*, I_v^*, 1)$), and basic
  reproduction number `basicReproNumber` ($R_0 = \sqrt{B_h B_v / (\gamma + \mu_h)}$).
- Equivalence between `(3.4)` ($B_h B_v \ge \gamma + \mu_h$) and $R_0 \ge 1$, strict positivity
  of $E_e$ iff $R_0 > 1$, coincidence $E_e = E_2$ at $R_0 = 1$, and complete classification of
  nonnegative equilibria (`nonneg_equilibria_iff`, `nonneg_equilibria_of_R0_le_one`).
- Non-vacuity witness on Section 5 Table 1 biological parameters (`table1DimParameters`).

## Source correspondence

- `SIRSILV.tex` (compiled lines 295--331, 336--337, 394--398,
  674--697):
  - Disease-free equilibria $E_1, E_2$, endemic equilibrium $E_e$, condition `(3.4)`
    (`\label{eq: condicion_EE}`), basic reproduction number `(3.5)` (`\label{R0}`):
    `eqOne`, `eqTwo`, `eqEndemic`, `basicReproNumber`, `nonneg_equilibria_iff`.
  - Proposition `local stability` uniqueness part ($R_0 < 1 \implies$ only $E_1, E_2$):
    `nonneg_equilibria_of_R0_le_one`.
  - Section 5 Table 1 (`\label{tab:params}`): `table1DimParameters`.
-/

@[expose] public section

open Filter Metric Real Set

namespace Papers.arxiv_2602_06178

section Equilibria

/-- Trivial disease-free equilibrium $E_1 = (1, 0, 0, 0, 0)$ of `(3.3)`. -/
def eqOne : EuclideanSpace ℝ (Fin 5) := vec5 1 0 0 0 0

@[simp, grind =] theorem eqOne_0 : eqOne 0 = 1 := rfl
@[simp, grind =] theorem eqOne_1 : eqOne 1 = 0 := rfl
@[simp, grind =] theorem eqOne_2 : eqOne 2 = 0 := rfl
@[simp, grind =] theorem eqOne_3 : eqOne 3 = 0 := rfl
@[simp, grind =] theorem eqOne_4 : eqOne 4 = 0 := rfl

theorem eqOne_mem_nonnegOrthant : eqOne ∈ ODE.nonnegOrthant (Fin 5) := by
  rw [eqOne, vec5_mem_nonnegOrthant_iff]; norm_num

/-- `E₁` is an equilibrium of `dimlessField p` for all parameters `p`. -/
theorem dimlessField_eqOne (p : DimlessParameters) : dimlessField p eqOne = 0 := by
  ext i; fin_cases i <;> simp

/-- Non-trivial disease-free equilibrium $E_2 = (1, 0, 1, 0, 1)$ of `(3.3)`. -/
def eqTwo : EuclideanSpace ℝ (Fin 5) := vec5 1 0 1 0 1

@[simp, grind =] theorem eqTwo_0 : eqTwo 0 = 1 := rfl
@[simp, grind =] theorem eqTwo_1 : eqTwo 1 = 0 := rfl
@[simp, grind =] theorem eqTwo_2 : eqTwo 2 = 1 := rfl
@[simp, grind =] theorem eqTwo_3 : eqTwo 3 = 0 := rfl
@[simp, grind =] theorem eqTwo_4 : eqTwo 4 = 1 := rfl

theorem eqTwo_mem_nonnegOrthant : eqTwo ∈ ODE.nonnegOrthant (Fin 5) := by
  rw [eqTwo, vec5_mem_nonnegOrthant_iff]; norm_num

/-- `E₂` is an equilibrium of `dimlessField p` for all parameters `p`. -/
theorem dimlessField_eqTwo (p : DimlessParameters) : dimlessField p eqTwo = 0 := by
  ext i; fin_cases i <;> simp

/-- Endemic equilibrium $E_e = (S_h^*, I_h^*, S_v^*, I_v^*, 1)$ of `(3.3)`. -/
noncomputable def eqEndemic (p : DimlessParameters) : EuclideanSpace ℝ (Fin 5) :=
  vec5
    ((p.B_v * p.μ_h + p.γ + p.μ_h) / (p.B_v * (p.B_h + p.μ_h)))
    ((p.μ_h * (p.B_h * p.B_v - p.γ - p.μ_h)) / (p.B_v * (p.B_h + p.μ_h) * (p.γ + p.μ_h)))
    (((p.B_h + p.μ_h) * (p.γ + p.μ_h)) / (p.B_h * (p.B_v * p.μ_h + p.γ + p.μ_h)))
    ((p.μ_h * (p.B_h * p.B_v - p.γ - p.μ_h)) / (p.B_h * (p.B_v * p.μ_h + p.γ + p.μ_h)))
    1

@[simp, grind =] theorem eqEndemic_0 (p : DimlessParameters) :
    eqEndemic p 0 = (p.B_v * p.μ_h + p.γ + p.μ_h) / (p.B_v * (p.B_h + p.μ_h)) := rfl
@[simp, grind =] theorem eqEndemic_1 (p : DimlessParameters) :
    eqEndemic p 1 =
      (p.μ_h * (p.B_h * p.B_v - p.γ - p.μ_h)) / (p.B_v * (p.B_h + p.μ_h) * (p.γ + p.μ_h)) := rfl
@[simp, grind =] theorem eqEndemic_2 (p : DimlessParameters) :
    eqEndemic p 2 =
      ((p.B_h + p.μ_h) * (p.γ + p.μ_h)) / (p.B_h * (p.B_v * p.μ_h + p.γ + p.μ_h)) := rfl
@[simp, grind =] theorem eqEndemic_3 (p : DimlessParameters) :
    eqEndemic p 3 =
      (p.μ_h * (p.B_h * p.B_v - p.γ - p.μ_h)) / (p.B_h * (p.B_v * p.μ_h + p.γ + p.μ_h)) := rfl
@[simp, grind =] theorem eqEndemic_4 (p : DimlessParameters) : eqEndemic p 4 = 1 := rfl

/-- Basic reproduction number $R_0 = \sqrt{B_h B_v / (\gamma + \mu_h)}$ `(3.5)` (`\label{R0}`). -/
noncomputable def basicReproNumber (p : DimlessParameters) : ℝ :=
  Real.sqrt (p.B_h * p.B_v / (p.γ + p.μ_h))

theorem basicReproNumber_def (p : DimlessParameters) :
    basicReproNumber p = Real.sqrt (p.B_h * p.B_v / (p.γ + p.μ_h)) := rfl

theorem basicReproNumber_nonneg (p : DimlessParameters) : 0 ≤ basicReproNumber p :=
  Real.sqrt_nonneg _

theorem basicReproNumber_pos {p : DimlessParameters} (hp : p.IsPositive) :
    0 < basicReproNumber p := by
  have ⟨_, _, hBh, hBv, _⟩ := hp
  exact Real.sqrt_pos.mpr (div_pos (mul_pos hBh hBv) hp.gamma_add_mu_h_pos)

theorem basicReproNumber_sq {p : DimlessParameters} (hp : p.IsPositive) :
    basicReproNumber p ^ 2 = p.B_h * p.B_v / (p.γ + p.μ_h) := by
  have ⟨_, _, hBh, hBv, _⟩ := hp
  exact Real.sq_sqrt (div_pos (mul_pos hBh hBv) hp.gamma_add_mu_h_pos).le

/-- Condition `(3.4)` ($B_h B_v \ge \gamma + \mu_h$) holds iff $1 \le R_0$. -/
theorem condicionEE_iff_one_le_basicReproNumber {p : DimlessParameters} (hp : p.IsPositive) :
    p.γ + p.μ_h ≤ p.B_h * p.B_v ↔ 1 ≤ basicReproNumber p := by
  have hgm := hp.gamma_add_mu_h_pos
  rw [← one_le_div hgm, ← basicReproNumber_sq hp]
  have hn := basicReproNumber_nonneg p
  constructor <;> intro h <;> nlinarith

/-- Strict threshold $B_h B_v > \gamma + \mu_h \iff R_0 > 1$. -/
theorem strict_condicionEE_iff_one_lt_basicReproNumber {p : DimlessParameters}
    (hp : p.IsPositive) :
    p.γ + p.μ_h < p.B_h * p.B_v ↔ 1 < basicReproNumber p := by
  have hgm := hp.gamma_add_mu_h_pos
  rw [← one_lt_div hgm, ← basicReproNumber_sq hp]
  have hn := basicReproNumber_nonneg p
  constructor <;> intro h <;> nlinarith

/-- Endemic infected host formula `I_h^* = μ_h (R_0^2 - 1) / (B_v (B_h + μ_h))` (lines 395). -/
theorem eqEndemic_1_eq_R0 {p : DimlessParameters} (hp : p.IsPositive) :
    eqEndemic p 1 = p.μ_h * (basicReproNumber p ^ 2 - 1) / (p.B_v * (p.B_h + p.μ_h)) := by
  have ⟨hμh, _, hBh, hBv, _⟩ := hp
  have hgm := hp.gamma_add_mu_h_pos.ne'
  have hBv' := hBv.ne'
  have hBμ : p.B_h + p.μ_h ≠ 0 := by positivity
  rw [eqEndemic_1, basicReproNumber_sq hp]
  field_simp; ring

/-- Endemic infected vector formula (lines 396). -/
theorem eqEndemic_3_eq_R0 {p : DimlessParameters} (hp : p.IsPositive) :
    eqEndemic p 3 =
      p.μ_h * (basicReproNumber p ^ 2 - 1) * (p.γ + p.μ_h) /
        (p.B_h * (p.B_v * p.μ_h + p.γ + p.μ_h)) := by
  have ⟨hμh, hγ, hBh, hBv, _⟩ := hp
  have hgm := hp.gamma_add_mu_h_pos.ne'
  have hBh' := hBh.ne'
  have hden : p.B_v * p.μ_h + p.γ + p.μ_h ≠ 0 := by positivity
  rw [eqEndemic_3, basicReproNumber_sq hp]
  field_simp; ring

/-- At `Eₑ`, total normalized vector density satisfies `S_v^* + I_v^* = 1`. -/
theorem eqEndemic_sv_add_iv {p : DimlessParameters} (hp : p.IsPositive) :
    eqEndemic p 2 + eqEndemic p 3 = 1 := by
  have ⟨hμh, hγ, hBh, hBv, _⟩ := hp
  have hBh' := hBh.ne'
  have hden : p.B_v * p.μ_h + p.γ + p.μ_h ≠ 0 := by positivity
  simp only [eqEndemic_2, eqEndemic_3]
  field_simp
  ring

/-- `Eₑ` is an equilibrium of `dimlessField p` whenever `p.IsPositive`. -/
theorem dimlessField_eqEndemic {p : DimlessParameters} (hp : p.IsPositive) :
    dimlessField p (eqEndemic p) = 0 := by
  have ⟨hμh, hγ, hBh, hBv, _⟩ := hp
  have hgm := hp.gamma_add_mu_h_pos.ne'
  have hBh' := hBh.ne'
  have hBv' := hBv.ne'
  have hBμ : p.B_h + p.μ_h ≠ 0 := by positivity
  have hden : p.B_v * p.μ_h + p.γ + p.μ_h ≠ 0 := by positivity
  ext i; fin_cases i <;> dsimp
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · have h23 := eqEndemic_sv_add_iv hp
    simp only [eqEndemic_2, eqEndemic_3] at h23
    linear_combination p.μ_D * h23

/-- `eqEndemic p ∈ ODE.nonnegOrthant (Fin 5)` iff condition `(3.4)` ($R_0 \ge 1$) holds. -/
theorem eqEndemic_mem_nonnegOrthant_iff {p : DimlessParameters} (hp : p.IsPositive) :
    eqEndemic p ∈ ODE.nonnegOrthant (Fin 5) ↔ 1 ≤ basicReproNumber p := by
  rw [← condicionEE_iff_one_le_basicReproNumber hp, ODE.mem_nonnegOrthant_iff]
  have ⟨hμh, hγ, hBh, hBv, _⟩ := hp
  have hgm := hp.gamma_add_mu_h_pos
  have hBμ : 0 < p.B_h + p.μ_h := by positivity
  have hden : 0 < p.B_v * p.μ_h + p.γ + p.μ_h := by positivity
  constructor
  · intro h
    have h1 : 0 ≤ eqEndemic p 1 := h 1
    rw [eqEndemic_1] at h1
    have hnum := (div_nonneg_iff.mp h1).resolve_right (by
      rintro ⟨_, hneg⟩
      have : 0 < p.B_v * (p.B_h + p.μ_h) * (p.γ + p.μ_h) := by positivity
      linarith)
    nlinarith [hnum.1]
  · intro h i; fin_cases i <;> dsimp
    · positivity
    · exact div_nonneg (mul_nonneg hμh.le (by linarith)) (by positivity)
    · positivity
    · exact div_nonneg (mul_nonneg hμh.le (by linarith)) (by positivity)
    · norm_num

/-- All coordinates of `eqEndemic p` are strictly positive iff $R_0 > 1$. -/
theorem eqEndemic_pos_iff {p : DimlessParameters} (hp : p.IsPositive) :
    (∀ i, 0 < eqEndemic p i) ↔ 1 < basicReproNumber p := by
  rw [← strict_condicionEE_iff_one_lt_basicReproNumber hp]
  have ⟨hμh, hγ, hBh, hBv, _⟩ := hp
  have hgm := hp.gamma_add_mu_h_pos
  have hBμ : 0 < p.B_h + p.μ_h := by positivity
  have hden : 0 < p.B_v * p.μ_h + p.γ + p.μ_h := by positivity
  constructor
  · intro h
    have h1 := h 1; rw [eqEndemic_1, div_pos_iff] at h1
    rcases h1 with ⟨hn, _⟩ | ⟨_, hd⟩
    · nlinarith
    · have hpos : 0 < p.B_v * (p.B_h + p.μ_h) * (p.γ + p.μ_h) := by positivity
      linarith [hd]
  · intro h i; fin_cases i <;> dsimp
    · positivity
    · exact div_pos (mul_pos hμh (by linarith)) (by positivity)
    · positivity
    · exact div_pos (mul_pos hμh (by linarith)) (by positivity)
    · norm_num

/-- At the epidemic threshold $R_0 = 1$, $E_e$ coincides with the disease-free equilibrium $E_2$. -/
theorem eqEndemic_eq_eqTwo_of_R0_eq_one {p : DimlessParameters} (hp : p.IsPositive)
    (hR0 : basicReproNumber p = 1) : eqEndemic p = eqTwo := by
  have hsq : p.B_h * p.B_v = p.γ + p.μ_h := by
    have h := basicReproNumber_sq hp
    rw [hR0, one_pow] at h
    exact (div_eq_one_iff_eq hp.gamma_add_mu_h_pos.ne').mp h.symm
  have ⟨hμh, hγ, hBh, hBv, _⟩ := hp
  have hBh' := hBh.ne'
  have hBv' := hBv.ne'
  have hBμ : p.B_h + p.μ_h ≠ 0 := by positivity
  have hden : p.B_v * p.μ_h + p.γ + p.μ_h ≠ 0 := by positivity
  ext i; fin_cases i
  · dsimp; field_simp; linarith [hsq]
  · dsimp; rw [hsq]; ring
  · dsimp; field_simp; nlinarith [hsq]
  · dsimp; rw [hsq]; ring
  · rfl

/-- Complete classification of nonnegative equilibria of `(3.3)`: any $X \in \mathbb{R}^5_+$
with `dimlessField p X = 0` is $E_1$, $E_2$, or (when $R_0 > 1$) $E_e$. -/
theorem eq_eqOne_or_eqTwo_or_eqEndemic_of_dimlessField_eq_zero {p : DimlessParameters}
    (hp : p.IsPositive) {X : EuclideanSpace ℝ (Fin 5)} (hX_nn : X ∈ ODE.nonnegOrthant (Fin 5))
    (hX_eq : dimlessField p X = 0) :
    X = eqOne ∨ X = eqTwo ∨ (1 < basicReproNumber p ∧ X = eqEndemic p) := by
  have h0 : p.μ_h * (1 - X 0) - p.B_h * X 0 * X 3 = 0 := by
    simpa [dimlessField_0] using congrFun (congrArg WithLp.ofLp hX_eq) 0
  have h1 : p.B_h * X 0 * X 3 - (p.γ + p.μ_h) * X 1 = 0 := by
    simpa [dimlessField_1] using congrFun (congrArg WithLp.ofLp hX_eq) 1
  have h2 : (X 2 + X 3) - p.B_v * X 2 * X 1 - X 4 * X 2 = 0 := by
    simpa [dimlessField_2] using congrFun (congrArg WithLp.ofLp hX_eq) 2
  have h3 : p.B_v * X 2 * X 1 - X 4 * X 3 = 0 := by
    simpa [dimlessField_3] using congrFun (congrArg WithLp.ofLp hX_eq) 3
  have h4 : (X 2 + X 3) * p.μ_D * X 4 - p.μ_D * X 4 = 0 := by
    simpa [dimlessField_4] using congrFun (congrArg WithLp.ofLp hX_eq) 4
  have hLV_nv : (1 - X 4) * (X 2 + X 3) = 0 := by linarith [h2, h3]
  have hLV_d : p.μ_D * ((X 2 + X 3) - 1) * X 4 = 0 := by linarith [h4]
  have ⟨hμh, _, hBh, hBv, hμD⟩ := hp
  have hgm := hp.gamma_add_mu_h_pos
  rcases mul_eq_zero.mp hLV_nv with hD1 | hNv0
  · -- Case `X 4 = 1`, hence `X 2 + X 3 = 1`
    have hx4 : X 4 = 1 := by linarith
    have hx23 : X 2 + X 3 = 1 := by
      have hfac : p.μ_D * ((X 2 + X 3 - 1) * 1) = 0 := by linarith [hx4 ▸ hLV_d]
      linarith [(mul_eq_zero.mp hfac).resolve_left hμD.ne']
    by_cases hx3 : X 3 = 0
    · have hx2 : X 2 = 1 := by linarith
      have hx1 : X 1 = 0 := by
        have : (p.γ + p.μ_h) * X 1 = 0 := by rw [hx3, mul_zero, zero_sub] at h1; linarith
        exact (mul_eq_zero.mp this).resolve_left hgm.ne'
      have hx0 : X 0 = 1 := by
        have : p.μ_h * (1 - X 0) = 0 := by rw [hx3, mul_zero, sub_zero] at h0; exact h0
        linarith [(mul_eq_zero.mp this).resolve_left hμh.ne']
      refine Or.inr (Or.inl ?_)
      ext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3, hx4]
    · have hx3_pos : 0 < X 3 := lt_of_le_of_ne (hX_nn 3) (Ne.symm hx3)
      have hx2_nn : 0 ≤ X 2 := hX_nn 2
      have hx0_nn : 0 ≤ X 0 := hX_nn 0
      have hx0 : X 0 = p.μ_h / (p.μ_h + p.B_h * X 3) := by
        have hfac : X 0 * (p.μ_h + p.B_h * X 3) = p.μ_h := by linarith
        have hpos : p.μ_h + p.B_h * X 3 ≠ 0 := by positivity
        exact eq_div_of_mul_eq hpos hfac
      have hx1 : X 1 = p.B_h * X 0 * X 3 / (p.γ + p.μ_h) := eq_div_of_mul_eq hgm.ne' (by linarith)
      have hx2 : X 2 = 1 - X 3 := by linarith
      have hx2_pos : 0 < X 2 := by
        by_contra hle
        have hx20 : X 2 = 0 := le_antisymm (not_lt.mp hle) hx2_nn
        rw [hx20, hx4, mul_zero, zero_mul, zero_sub, one_mul] at h3
        exact hx3 (by linarith)
      have hx1_pos : 0 < X 1 := by
        have hx0_pos : 0 < X 0 := by rw [hx0]; positivity
        rw [hx1]; positivity
      have hprod : p.B_v * X 2 * X 1 = X 3 := by rw [hx4, one_mul] at h3; linarith
      have hx1_alt : p.B_h * X 0 * X 3 = (p.γ + p.μ_h) * X 1 := by linarith
      have hpoly : p.B_h * p.B_v * X 0 * (1 - X 3) = p.γ + p.μ_h := by
        have hmul := congrArg (· * (p.γ + p.μ_h)) hprod
        have heq1 : p.B_v * X 2 * X 1 * (p.γ + p.μ_h) = p.B_v * X 2 * ((p.γ + p.μ_h) * X 1) := by
          ring
        rw [heq1, ← hx1_alt] at hmul
        have heq2 : p.B_v * X 2 * (p.B_h * X 0 * X 3) =
            (p.B_h * p.B_v * X 0 * (1 - X 3)) * X 3 := by rw [hx2]; ring
        rw [heq2] at hmul
        exact mul_right_cancel₀ hx3 (hmul.trans (mul_comm _ _))
      have hden_pos : p.μ_h + p.B_h * X 3 ≠ 0 := by positivity
      have hnum_eq : p.B_h * p.B_v * p.μ_h * (1 - X 3) =
          (p.γ + p.μ_h) * (p.μ_h + p.B_h * X 3) := by
        rw [hx0] at hpoly
        field_simp [hden_pos] at hpoly
        linarith
      have hcoeff_pos : 0 < p.B_h * (p.B_v * p.μ_h + p.γ + p.μ_h) := by positivity
      have hx3_val : X 3 = (p.μ_h * (p.B_h * p.B_v - p.γ - p.μ_h)) /
          (p.B_h * (p.B_v * p.μ_h + p.γ + p.μ_h)) :=
        eq_div_of_mul_eq hcoeff_pos.ne' (by linarith)
      have hcond : p.γ + p.μ_h < p.B_h * p.B_v := by
        have hpos : 0 < (p.B_h * (p.B_v * p.μ_h + p.γ + p.μ_h)) * X 3 :=
          mul_pos hcoeff_pos hx3_pos
        rw [hx3_val, mul_div_cancel₀ _ hcoeff_pos.ne'] at hpos
        nlinarith
      have hR0 : 1 < basicReproNumber p :=
        (strict_condicionEE_iff_one_lt_basicReproNumber hp).mp hcond
      refine Or.inr (Or.inr ⟨hR0, ?_⟩)
      have hBμ : p.B_h + p.μ_h ≠ 0 := by positivity
      have hBv' : p.B_v ≠ 0 := hBv.ne'
      have hBvBμ : p.B_v * p.B_h + p.B_v * p.μ_h ≠ 0 := by positivity
      have hden : p.B_v * p.μ_h + p.γ + p.μ_h ≠ 0 := by positivity
      have hden2 : p.μ_h * p.B_v + p.γ + p.μ_h + (p.B_h * p.B_v - p.γ - p.μ_h) ≠ 0 := by
        have heq : p.μ_h * p.B_v + p.γ + p.μ_h + (p.B_h * p.B_v - p.γ - p.μ_h) =
            p.B_v * (p.B_h + p.μ_h) := by ring
        rw [heq]; positivity
      ext i; fin_cases i <;> dsimp
      · rw [hx0, hx3_val]; field_simp; ring
      · rw [hx1, hx0, hx3_val]; field_simp; ring
      · rw [hx2, hx3_val]; field_simp; ring
      · exact hx3_val
      · exact hx4
  · -- Case `X 2 + X 3 = 0`, hence `X 2 = 0, X 3 = 0, X 4 = 0, X 1 = 0, X 0 = 1`
    have hx2 : X 2 = 0 := by linarith [hX_nn 2, hX_nn 3]
    have hx3 : X 3 = 0 := by linarith [hX_nn 2, hX_nn 3]
    have hx4 : X 4 = 0 := by
      have hfac : (-p.μ_D) * X 4 = 0 := by rw [hNv0, zero_mul, zero_mul, zero_sub] at h4; linarith
      exact (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr hμD.ne')
    have hx1 : X 1 = 0 := by
      have : (p.γ + p.μ_h) * X 1 = 0 := by rw [hx3, mul_zero, zero_sub] at h1; linarith
      exact (mul_eq_zero.mp this).resolve_left hgm.ne'
    have hx0 : X 0 = 1 := by
      have : p.μ_h * (1 - X 0) = 0 := by rw [hx3, mul_zero, sub_zero] at h0; exact h0
      linarith [(mul_eq_zero.mp this).resolve_left hμh.ne']
    refine Or.inl ?_
    ext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3, hx4]

/-- Exact characterization of nonnegative equilibria of `(3.3)`. -/
theorem nonneg_equilibria_iff {p : DimlessParameters} (hp : p.IsPositive)
    {X : EuclideanSpace ℝ (Fin 5)} (hX_nn : X ∈ ODE.nonnegOrthant (Fin 5)) :
    dimlessField p X = 0 ↔
      X = eqOne ∨ X = eqTwo ∨ (1 < basicReproNumber p ∧ X = eqEndemic p) := by
  refine ⟨eq_eqOne_or_eqTwo_or_eqEndemic_of_dimlessField_eq_zero hp hX_nn, ?_⟩
  rintro (rfl | rfl | ⟨_, rfl⟩)
  · exact dimlessField_eqOne p
  · exact dimlessField_eqTwo p
  · exact dimlessField_eqEndemic hp

/-- When $R_0 \le 1$ (in particular when $R_0 < 1$, Proposition 3.4), the only nonnegative
equilibria of `(3.3)` are $E_1$ and $E_2$. -/
theorem nonneg_equilibria_of_R0_le_one {p : DimlessParameters} (hp : p.IsPositive)
    (hR0 : basicReproNumber p ≤ 1) {X : EuclideanSpace ℝ (Fin 5)}
    (hX_nn : X ∈ ODE.nonnegOrthant (Fin 5)) (hX_eq : dimlessField p X = 0) :
    X = eqOne ∨ X = eqTwo := by
  rcases eq_eqOne_or_eqTwo_or_eqEndemic_of_dimlessField_eq_zero hp hX_nn hX_eq with
    h | h | ⟨hlt, _⟩
  · exact Or.inl h
  · exact Or.inr h
  · exfalso; linarith

end Equilibria

/-! ### Non-Vacuity Witness: Table 1 Biological Parameters -/

section Table1Witness

/-- Representative parameter values from Section 5, Table 1 (`\label{tab:params}`) with total host
population $N_h = 10$ matching $S_h(0) = 9, I_h(0) = 1, R_h(0) = 0$. -/
noncomputable def table1DimParameters : DimParameters where
  μ_h := 3.4e-5
  μ_v := 0.0125
  μ_D := 0.15
  γ := 0.14
  α := 0.3
  η := 0.1
  b := 0.7
  β_h := 0.45
  β_v := 0.55
  N_h := 10

theorem table1DimParameters_isPositive : table1DimParameters.IsPositive := by
  rw [DimParameters.isPositive_iff]
  dsimp only [table1DimParameters]
  norm_num

theorem table1_toDimless_μ_D : table1DimParameters.toDimless.μ_D = 12 := by
  simp only [DimParameters.toDimless_μ_D, table1DimParameters]
  norm_num

theorem table1_one_lt_basicReproNumber :
    1 < basicReproNumber table1DimParameters.toDimless := by
  rw [← strict_condicionEE_iff_one_lt_basicReproNumber
    table1DimParameters_isPositive.toDimless_isPositive]
  simp only [DimParameters.toDimless_γ, DimParameters.toDimless_μ_h,
    DimParameters.toDimless_B_h, DimParameters.toDimless_B_v, table1DimParameters]
  norm_num

end Table1Witness

end Papers.arxiv_2602_06178
