module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjit Singh, Radhika, "Exact self similar
   solutions for nonlinear coupled heat elastic wave systems with temperature dependent material
   properties", arXiv:2607.02534, https://arxiv.org/abs/2607.02534v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02534.SimilarityReductions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Power-Law `X^(2)` Self-Similar Solutions and Section 5.3 Repairs

This module formalizes the power-law `X^(2)` scaling solutions from Section 5 of Manjit Singh and
Radhika (`arXiv:2607.02534`, Eq. (109)–(110)), proving:

1. **Repaired exact solution**: for `γ = 0`, `E₀ = 0`, `p ∉ {0, 1, 1/2}`, `(ν + 3) p + 2 ≠ 0`,
   `0 < A` with `A ^ p = -C₀ p / (2 K₀ ((ν + 3) p + 2))`, the power-law thermal profile
   `F(s) = A s ^ (2 / p)` and three-mode displacement profile
   `G(s) = C₁ s ^ ((p + 1) / p) + C₂ s ^ (1 / p) + D s ^ (2 / p - 1)` (with
   `D = 2 β A p / (ρ (2 p - 1) (p - 1))`) satisfy `RedOdeX2`, reconstruct exact physical fields
   `u(z, t) = A (z² / t)^(1/p)` and
   `w(z, t) = C₁ z^((p+1)/p) + C₂ z^(1/p) t + D z^(2/p - 1) t^(2 - 1/p)`, are invariant under
   `vecX2 p`, and satisfy both `SolvesThermoelasticDiv` and `SolvesThermoelastic`.
2. **Counterexamples for the printed discrepancies in Eq. (109)–(110)**:
   - Printed `A^p = -C₀ p / (2 K₀ (p + 1)(p + 2))` vs true `-C₀ p / (2 K₀ ((ν + 3) p + 2))`
     (`powerX2_printedAPow_iff_eq`, `powerX2_printedA_fails_redOde`).
   - Omitted coupling and elastic conditions `γ = 0` (`powerX2_nonzero_gamma_fails_redOde`) and
     `E₀ = 0` (`powerX2_nonzero_E0_fails_redOde`).
   - Printed time exponent `t^(1/p)` vs true `t` in the `C₂` mode (`powerX2_printedW_mode2_fails`).
   - Printed time exponent `t` vs true `t^(2 - 1/p)` in the `D` coupling mode
     (`powerX2_printedW_mode3_fails`).

## Main declarations

* `Papers.arxiv_2607_02534.powerX2AnsatzF`, `powerX2TrueAPow`, `powerX2TrueA`,
  `powerX2PrintedAPow`, `powerX2CoeffD`, `powerX2RepairedG`, `powerX2RepairedW`,
  `powerX2PrintedW`.
* `Papers.arxiv_2607_02534.powerX2Repaired_solves_redOdeX2`,
  `Papers.arxiv_2607_02534.powerX2Repaired_invariant`,
  `Papers.arxiv_2607_02534.powerX2Repaired_solvesThermoelastic`.
* `Papers.arxiv_2607_02534.powerX2_printedAPow_iff_eq`,
  `Papers.arxiv_2607_02534.powerX2_printedA_fails_redOde`,
  `Papers.arxiv_2607_02534.powerX2_nonzero_gamma_fails_redOde`,
  `Papers.arxiv_2607_02534.powerX2_nonzero_E0_fails_redOde`,
  `Papers.arxiv_2607_02534.powerX2_printedW_mode2_fails`,
  `Papers.arxiv_2607_02534.powerX2_printedW_mode3_fails`.

## Source correspondence

* `main.tex` (`arXiv:2607.02534`, Section 5):
  - Eq. (109)–(110) (`main.tex:1779-1821`).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_02534

open Set Topology

/-! ### 1. Profiles, Coefficients, and Repaired `X^(2)` Exact Solutions -/
section PowerX2Repaired

/-- Power-law thermal similarity ansatz `F(s) = A * s ^ (2 / p)`. -/
@[expose] def powerX2AnsatzF (A p s : ℝ) : ℝ := A * s ^ (2 / p)

@[simp] theorem powerX2AnsatzF_apply (A p s : ℝ) :
    powerX2AnsatzF A p s = A * s ^ (2 / p) := rfl

/-- True power-law amplitude `A ^ p = -C₀ * p / (2 * K₀ * ((ν + 3) * p + 2))` for `γ = 0`. -/
def powerX2TrueAPow (C₀ K₀ ν p : ℝ) : ℝ := -C₀ * p / (2 * K₀ * ((ν + 3) * p + 2))

/-- Positive principal branch `A = (-C₀ * p / (2 * K₀ * ((ν + 3) * p + 2))) ^ (1 / p)`. -/
def powerX2TrueA (C₀ K₀ ν p : ℝ) : ℝ := (powerX2TrueAPow C₀ K₀ ν p) ^ (1 / p)

/-- Printed amplitude formula in Eq. (109): `-C₀ * p / (2 * K₀ * (p + 1) * (p + 2))`. -/
def powerX2PrintedAPow (C₀ K₀ p : ℝ) : ℝ := -C₀ * p / (2 * K₀ * (p + 1) * (p + 2))

/-- Thermoelastic coupling coefficient `D = 2 * β * A * p / (ρ * (2 * p - 1) * (p - 1))`
(matches Eq. (110) verbatim when `E₀ = 0`). -/
def powerX2CoeffD (ρ β A p : ℝ) : ℝ := 2 * β * A * p / (ρ * (2 * p - 1) * (p - 1))

/-- Repaired three-mode displacement similarity profile `G(s)` solving `RedOdeX2` at `E₀ = 0`:
`C₁ * s ^ ((p + 1) / p) + C₂ * s ^ (1 / p) + D * s ^ (2 / p - 1)`. -/
@[expose] def powerX2RepairedG (ρ β A C₁ C₂ p s : ℝ) : ℝ :=
  C₁ * s ^ ((p + 1) / p) + C₂ * s ^ (1 / p) + powerX2CoeffD ρ β A p * s ^ (2 / p - 1)

@[simp] theorem powerX2RepairedG_apply (ρ β A C₁ C₂ p s : ℝ) :
    powerX2RepairedG ρ β A C₁ C₂ p s =
      C₁ * s ^ ((p + 1) / p) + C₂ * s ^ (1 / p) + powerX2CoeffD ρ β A p * s ^ (2 / p - 1) := rfl

/-- Repaired physical displacement field `w(z, t) = t ^ ((p + 1) / p) * G(z / t)`:
`C₁ * z ^ ((p + 1) / p) + C₂ * z ^ (1 / p) * t + D * z ^ (2 / p - 1) * t ^ (2 - 1 / p)`. -/
def powerX2RepairedW (C₁ C₂ D p z t : ℝ) : ℝ :=
  C₁ * z ^ ((p + 1) / p) + C₂ * z ^ (1 / p) * t + D * z ^ (2 / p - 1) * t ^ (2 - 1 / p)

/-- Literal printed physical displacement formula Eq. (110):
`C₁ * z ^ ((p + 1) / p) + C₂ * z ^ (1 / p) * t ^ (1 / p) + D * z ^ (2 / p - 1) * t`. -/
def powerX2PrintedW (C₁ C₂ D p z t : ℝ) : ℝ :=
  C₁ * z ^ ((p + 1) / p) + C₂ * z ^ (1 / p) * t ^ (1 / p) + D * z ^ (2 / p - 1) * t

theorem powerX2TrueA_rpow_self {C₀ K₀ ν p : ℝ} (hp : p ≠ 0)
    (hpos : 0 < powerX2TrueAPow C₀ K₀ ν p) :
    powerX2TrueA C₀ K₀ ν p ^ p = powerX2TrueAPow C₀ K₀ ν p := by
  rw [powerX2TrueA, ← Real.rpow_mul hpos.le, one_div_mul_cancel hp, Real.rpow_one]

private lemma hasDerivAt_const_mul_rpow {c m y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x : ℝ ↦ c * x ^ m) (c * m * y ^ (m - 1)) y := by
  refine ((Real.hasDerivAt_rpow_const (Or.inl hy.ne')).const_mul c).congr_deriv ?_
  ring

private lemma euler_cauchy_monomial {p c m s : ℝ} (hs : 0 < s) :
    ((p + 1) / p ^ 2) * (c * s ^ m) - (2 / p) * s * (c * m * s ^ (m - 1)) +
        s ^ 2 * (c * m * (m - 1) * s ^ (m - 2)) =
      c * (m ^ 2 - (2 / p + 1) * m + (p + 1) / p ^ 2) * s ^ m := by
  have hs1 : s * s ^ (m - 1) = s ^ m := by
    rw [Real.rpow_sub hs, Real.rpow_one]; field_simp [hs.ne']
  have hs2 : s ^ 2 * s ^ (m - 2) = s ^ m := by
    rw [show m - 2 = m - (2 : ℝ) by ring, Real.rpow_sub hs, Real.rpow_two]
    field_simp [hs.ne']
  calc ((p + 1) / p ^ 2) * (c * s ^ m) - (2 / p) * s * (c * m * s ^ (m - 1)) +
        s ^ 2 * (c * m * (m - 1) * s ^ (m - 2))
      = c * ((p + 1) / p ^ 2) * s ^ m - (2 / p) * c * m * (s * s ^ (m - 1)) +
          c * m * (m - 1) * (s ^ 2 * s ^ (m - 2)) := by ring
    _ = c * (m ^ 2 - (2 / p + 1) * m + (p + 1) / p ^ 2) * s ^ m := by
        rw [hs1, hs2]; ring

private lemma deriv_powerX2RepairedG_eq {ρ β A C₁ C₂ p y : ℝ} (hy : 0 < y) :
    HasDerivAt (powerX2RepairedG ρ β A C₁ C₂ p)
      (C₁ * ((p + 1) / p) * y ^ ((p + 1) / p - 1) +
        C₂ * (1 / p) * y ^ (1 / p - 1) +
        powerX2CoeffD ρ β A p * (2 / p - 1) * y ^ (2 / p - 1 - 1)) y := by
  have h1 := hasDerivAt_const_mul_rpow (c := C₁) (m := (p + 1) / p) hy
  have h2 := hasDerivAt_const_mul_rpow (c := C₂) (m := 1 / p) hy
  have h3 := hasDerivAt_const_mul_rpow (c := powerX2CoeffD ρ β A p) (m := 2 / p - 1) hy
  exact (h1.add h2).add h3

private lemma deriv2_powerX2RepairedG_eq {ρ β A C₁ C₂ p s : ℝ} (hs : 0 < s) :
    deriv (deriv (powerX2RepairedG ρ β A C₁ C₂ p)) s =
      C₁ * ((p + 1) / p) * ((p + 1) / p - 1) * s ^ ((p + 1) / p - 2) +
        C₂ * (1 / p) * (1 / p - 1) * s ^ (1 / p - 2) +
        powerX2CoeffD ρ β A p * (2 / p - 1) * (2 / p - 1 - 1) * s ^ (2 / p - 1 - 2) := by
  have hev : deriv (powerX2RepairedG ρ β A C₁ C₂ p) =ᶠ[nhds s]
      fun y ↦ C₁ * ((p + 1) / p) * y ^ ((p + 1) / p - 1) +
        C₂ * (1 / p) * y ^ (1 / p - 1) +
        powerX2CoeffD ρ β A p * (2 / p - 1) * y ^ (2 / p - 1 - 1) := by
    filter_upwards [Ioi_mem_nhds hs] with y hy
    exact (deriv_powerX2RepairedG_eq hy).deriv
  rw [hev.deriv_eq]
  have hd1 := hasDerivAt_const_mul_rpow (c := C₁ * ((p + 1) / p)) (m := (p + 1) / p - 1) hs
  have hd2 := hasDerivAt_const_mul_rpow (c := C₂ * (1 / p)) (m := 1 / p - 1) hs
  have hd3 := hasDerivAt_const_mul_rpow (c := powerX2CoeffD ρ β A p * (2 / p - 1))
    (m := 2 / p - 1 - 1) hs
  refine ((hd1.add hd2).add hd3).deriv.trans ?_
  rw [show (p + 1) / p - 1 - 1 = (p + 1) / p - 2 by ring,
    show 1 / p - 1 - 1 = 1 / p - 2 by ring,
    show 2 / p - 1 - 1 - 1 = 2 / p - 1 - 2 by ring]

private lemma powerX2AnsatzF_solves_first {C₀ K₀ ν A p s : ℝ}
    (hp : p ≠ 0) (hK₀ : K₀ ≠ 0) (hnu_p : (ν + 3) * p + 2 ≠ 0)
    (hA : 0 < A) (hAp : A ^ p = powerX2TrueAPow C₀ K₀ ν p) (hs : 0 < s) :
    C₀ * powerX2AnsatzF A p s ^ p * ((1 / p) * powerX2AnsatzF A p s -
        s * deriv (powerX2AnsatzF A p) s) =
      K₀ * s ^ (-ν) * deriv
        (fun y ↦ y ^ ν * powerX2AnsatzF A p y ^ (2 * p) * deriv (powerX2AnsatzF A p) y) s := by
  have hF_rpow : ∀ {y : ℝ}, 0 < y → ∀ r : ℝ,
      powerX2AnsatzF A p y ^ r = A ^ r * y ^ (2 / p * r) := by
    intro y hy r
    rw [powerX2AnsatzF_apply, Real.mul_rpow hA.le (Real.rpow_pos_of_pos hy (2 / p)).le,
      ← Real.rpow_mul hy.le]
  have hFs_p : powerX2AnsatzF A p s ^ p = A ^ p * s ^ 2 := by
    rw [hF_rpow hs p, div_mul_cancel₀ _ hp, Real.rpow_two]
  have hdF_s : deriv (powerX2AnsatzF A p) s = A * (2 / p) * s ^ (2 / p - 1) :=
    (hasDerivAt_const_mul_rpow (c := A) (m := 2 / p) hs).deriv
  have hs_sub : s * s ^ (2 / p - 1) = s ^ (2 / p) := by
    rw [Real.rpow_sub hs, Real.rpow_one]; field_simp [hs.ne']
  have hLHS : C₀ * powerX2AnsatzF A p s ^ p * ((1 / p) * powerX2AnsatzF A p s -
        s * deriv (powerX2AnsatzF A p) s) =
      -(C₀ * A ^ p * A / p) * (s ^ 2 * s ^ (2 / p)) := by
    rw [hFs_p, hdF_s, powerX2AnsatzF_apply]
    calc C₀ * (A ^ p * s ^ 2) * ((1 / p) * (A * s ^ (2 / p)) -
            s * (A * (2 / p) * s ^ (2 / p - 1)))
        = C₀ * (A ^ p * s ^ 2) * ((1 / p) * (A * s ^ (2 / p)) -
            A * (2 / p) * (s * s ^ (2 / p - 1))) := by ring
      _ = -(C₀ * A ^ p * A / p) * (s ^ 2 * s ^ (2 / p)) := by
          rw [hs_sub]; field_simp [hp]; ring
  have hev_flux :
      (fun y ↦ y ^ ν * powerX2AnsatzF A p y ^ (2 * p) * deriv (powerX2AnsatzF A p) y) =ᶠ[nhds s]
        fun y ↦ (A ^ (2 * p) * A * (2 / p)) * y ^ (ν + 2 / p + 3) := by
    filter_upwards [Ioi_mem_nhds hs] with y hy
    have hFy2p : powerX2AnsatzF A p y ^ (2 * p) = A ^ (2 * p) * y ^ (4 : ℝ) := by
      rw [hF_rpow hy (2 * p)]
      congr 2
      have h4 : 2 / p * (2 * p) = 4 := by field_simp [hp]; ring
      exact h4
    have hdy : deriv (powerX2AnsatzF A p) y = A * (2 / p) * y ^ (2 / p - 1) :=
      (hasDerivAt_const_mul_rpow (c := A) (m := 2 / p) hy).deriv
    rw [hFy2p, hdy]
    have hypow : y ^ ν * y ^ (4 : ℝ) * y ^ (2 / p - 1) = y ^ (ν + 2 / p + 3) := by
      rw [← Real.rpow_add hy, ← Real.rpow_add hy]; congr 1; ring
    calc y ^ ν * (A ^ (2 * p) * y ^ (4 : ℝ)) * (A * (2 / p) * y ^ (2 / p - 1))
        = (A ^ (2 * p) * A * (2 / p)) * (y ^ ν * y ^ (4 : ℝ) * y ^ (2 / p - 1)) := by ring
      _ = _ := by rw [hypow]
  rw [hLHS, hev_flux.deriv_eq, (hasDerivAt_const_mul_rpow hs).deriv]
  have hs_comb : s ^ (-ν) * s ^ (ν + 2 / p + 3 - 1) = s ^ 2 * s ^ (2 / p) := by
    rw [← Real.rpow_add hs, ← Real.rpow_two, ← Real.rpow_add hs]; congr 1; ring
  have hA2p : A ^ (2 * p) = A ^ p * A ^ p := by
    rw [show 2 * p = p + p by ring, Real.rpow_add hA]
  have hK_mul : K₀ * A ^ p * (2 / p) * (ν + 2 / p + 3) = -C₀ / p := by
    rw [hAp, powerX2TrueAPow]
    have hden : p * (ν + 3) + 2 ≠ 0 := by rwa [mul_comm]
    calc K₀ * (-C₀ * p / (2 * K₀ * ((ν + 3) * p + 2))) * (2 / p) * (ν + 2 / p + 3)
        = (-C₀ * p * 2 * K₀) / (2 * K₀ * ((ν + 3) * p + 2)) * ((ν + 2 / p + 3) / p) := by ring
      _ = -C₀ / p := by
          have h1 : (ν + 2 / p + 3) / p = ((ν + 3) * p + 2) / p ^ 2 := by field_simp [hp]; ring
          rw [h1]
          field_simp [hp, hK₀, hnu_p, hden]
  have hcoeff : K₀ * (A ^ (2 * p) * A * (2 / p) * (ν + 2 / p + 3)) = -(C₀ * A ^ p * A / p) := by
    rw [hA2p]
    calc K₀ * (A ^ p * A ^ p * A * (2 / p) * (ν + 2 / p + 3))
        = (K₀ * A ^ p * (2 / p) * (ν + 2 / p + 3)) * (A ^ p * A) := by ring
      _ = (-C₀ / p) * (A ^ p * A) := by rw [hK_mul]
      _ = -(C₀ * A ^ p * A / p) := by ring
  calc -(C₀ * A ^ p * A / p) * (s ^ 2 * s ^ (2 / p))
      = K₀ * (A ^ (2 * p) * A * (2 / p) * (ν + 2 / p + 3)) *
          (s ^ (-ν) * s ^ (ν + 2 / p + 3 - 1)) := by rw [hcoeff, hs_comb]
    _ = _ := by ring

private lemma powerX2RepairedG_solves_second {ρ β A C₁ C₂ p s : ℝ}
    (hp : p ≠ 0) (hp1 : p - 1 ≠ 0) (hp2 : 2 * p - 1 ≠ 0) (hρ : ρ ≠ 0) (hs : 0 < s) :
    ρ * (((p + 1) / p ^ 2) * powerX2RepairedG ρ β A C₁ C₂ p s -
          (2 / p) * s * deriv (powerX2RepairedG ρ β A C₁ C₂ p) s +
          s ^ 2 * deriv (deriv (powerX2RepairedG ρ β A C₁ C₂ p)) s) =
      0 * deriv (deriv (powerX2RepairedG ρ β A C₁ C₂ p)) s +
        β * deriv (powerX2AnsatzF A p) s := by
  have hd1 := (deriv_powerX2RepairedG_eq (ρ := ρ) (β := β) (A := A) (C₁ := C₁) (C₂ := C₂)
    (p := p) hs).deriv
  have hd2 := deriv2_powerX2RepairedG_eq (ρ := ρ) (β := β) (A := A) (C₁ := C₁) (C₂ := C₂)
    (p := p) hs
  have hdF : deriv (powerX2AnsatzF A p) s = A * (2 / p) * s ^ (2 / p - 1) :=
    (hasDerivAt_const_mul_rpow (c := A) (m := 2 / p) hs).deriv
  have hsplit :
      ((p + 1) / p ^ 2) * powerX2RepairedG ρ β A C₁ C₂ p s -
          (2 / p) * s * deriv (powerX2RepairedG ρ β A C₁ C₂ p) s +
          s ^ 2 * deriv (deriv (powerX2RepairedG ρ β A C₁ C₂ p)) s =
        (((p + 1) / p ^ 2) * (C₁ * s ^ ((p + 1) / p)) -
            (2 / p) * s * (C₁ * ((p + 1) / p) * s ^ ((p + 1) / p - 1)) +
            s ^ 2 * (C₁ * ((p + 1) / p) * ((p + 1) / p - 1) * s ^ ((p + 1) / p - 2))) +
          (((p + 1) / p ^ 2) * (C₂ * s ^ (1 / p)) -
            (2 / p) * s * (C₂ * (1 / p) * s ^ (1 / p - 1)) +
            s ^ 2 * (C₂ * (1 / p) * (1 / p - 1) * s ^ (1 / p - 2))) +
          (((p + 1) / p ^ 2) * (powerX2CoeffD ρ β A p * s ^ (2 / p - 1)) -
            (2 / p) * s * (powerX2CoeffD ρ β A p * (2 / p - 1) * s ^ (2 / p - 1 - 1)) +
            s ^ 2 * (powerX2CoeffD ρ β A p * (2 / p - 1) * (2 / p - 1 - 1) *
              s ^ (2 / p - 1 - 2))) := by
    rw [powerX2RepairedG_apply, hd1, hd2]; ring
  rw [hsplit, euler_cauchy_monomial hs, euler_cauchy_monomial hs, euler_cauchy_monomial hs, hdF,
    zero_mul, zero_add]
  have hm1 : ((p + 1) / p) ^ 2 - (2 / p + 1) * ((p + 1) / p) + (p + 1) / p ^ 2 = 0 := by
    field_simp [hp]; ring
  have hm2 : (1 / p) ^ 2 - (2 / p + 1) * (1 / p) + (p + 1) / p ^ 2 = 0 := by
    field_simp [hp]; ring
  have hm3 : (2 / p - 1) ^ 2 - (2 / p + 1) * (2 / p - 1) + (p + 1) / p ^ 2 =
      (2 * p - 1) * (p - 1) / p ^ 2 := by
    field_simp [hp]; ring
  rw [hm1, hm2, hm3]
  simp only [mul_zero, zero_mul, add_zero, zero_add, powerX2CoeffD]
  field_simp [hp, hp1, hp2, hρ]

/-- The repaired similarity pair `(powerX2AnsatzF A p, powerX2RepairedG ρ β A C₁ C₂ p)` solves
`RedOdeX2 C₀ K₀ 0 ν 0 ρ β p` identically on `0 < s` for `0 < A` with
`A ^ p = -C₀ p / (2 K₀ ((ν + 3) p + 2))`. -/
theorem powerX2Repaired_solves_redOdeX2
    {C₀ K₀ ν ρ β A C₁ C₂ p s : ℝ}
    (hp : p ≠ 0) (hp1 : p - 1 ≠ 0) (hp2 : 2 * p - 1 ≠ 0)
    (hK₀ : K₀ ≠ 0) (hnu_p : (ν + 3) * p + 2 ≠ 0) (hρ : ρ ≠ 0)
    (hA : 0 < A) (hAp : A ^ p = powerX2TrueAPow C₀ K₀ ν p) (hs : 0 < s) :
    RedOdeX2 C₀ K₀ 0 ν 0 ρ β p
      (powerX2AnsatzF A p) (powerX2RepairedG ρ β A C₁ C₂ p) s := by
  rw [redOdeX2_iff]
  refine ⟨?_, powerX2RepairedG_solves_second hp hp1 hp2 hρ hs⟩
  rw [zero_mul, add_zero]
  exact powerX2AnsatzF_solves_first hp hK₀ hnu_p hA hAp hs

private lemma powerX2_u_phys_eq {A p z t : ℝ} (hz : 0 < z) (ht : 0 < t) :
    t ^ (1 / p) * powerX2AnsatzF A p (z / t) = A * (z ^ 2 / t) ^ (1 / p) := by
  rw [powerX2AnsatzF_apply, mul_comm (t ^ (1 / p)), mul_assoc]
  congr 1
  have hzt : 0 < z / t := div_pos hz ht
  have hexp_eq : (2 : ℝ) * (1 / p) = 2 / p := by ring
  calc (z / t) ^ (2 / p) * t ^ (1 / p)
      = ((z / t) ^ (2 : ℝ)) ^ (1 / p) * t ^ (1 / p) := by
          rw [← Real.rpow_mul hzt.le, hexp_eq]
    _ = ((z / t) ^ 2 * t) ^ (1 / p) := by
          rw [Real.rpow_two, ← Real.mul_rpow (sq_nonneg _) ht.le]
    _ = (z ^ 2 / t) ^ (1 / p) := by congr 1; field_simp [ht.ne']

private lemma powerX2_w_phys_eq_gen {C₁ C₂ D p z t : ℝ} (hp : p ≠ 0) (hz : 0 < z) (ht : 0 < t) :
    t ^ ((p + 1) / p) * (C₁ * (z / t) ^ ((p + 1) / p) + C₂ * (z / t) ^ (1 / p) +
        D * (z / t) ^ (2 / p - 1)) =
      powerX2RepairedW C₁ C₂ D p z t := by
  rw [powerX2RepairedW]
  have hpow : ∀ m e : ℝ, (p + 1) / p - m = e →
      t ^ ((p + 1) / p) * (z / t) ^ m = z ^ m * t ^ e := by
    intro m e hm
    rw [Real.div_rpow hz.le ht.le]
    calc t ^ ((p + 1) / p) * (z ^ m / t ^ m)
        = z ^ m * (t ^ ((p + 1) / p) / t ^ m) := by ring
      _ = z ^ m * t ^ e := by rw [← Real.rpow_sub ht, hm]
  have h1 : t ^ ((p + 1) / p) * (z / t) ^ ((p + 1) / p) = z ^ ((p + 1) / p) := by
    have h := hpow ((p + 1) / p) 0 (sub_self _)
    rwa [Real.rpow_zero, mul_one] at h
  have h2 : t ^ ((p + 1) / p) * (z / t) ^ (1 / p) = z ^ (1 / p) * t := by
    have h := hpow (1 / p) 1 (by field_simp [hp]; ring)
    rwa [Real.rpow_one] at h
  have h3 : t ^ ((p + 1) / p) * (z / t) ^ (2 / p - 1) = z ^ (2 / p - 1) * t ^ (2 - 1 / p) :=
    hpow (2 / p - 1) (2 - 1 / p) (by field_simp [hp]; ring)
  calc t ^ ((p + 1) / p) * (C₁ * (z / t) ^ ((p + 1) / p) + C₂ * (z / t) ^ (1 / p) +
          D * (z / t) ^ (2 / p - 1))
      = C₁ * (t ^ ((p + 1) / p) * (z / t) ^ ((p + 1) / p)) +
          C₂ * (t ^ ((p + 1) / p) * (z / t) ^ (1 / p)) +
          D * (t ^ ((p + 1) / p) * (z / t) ^ (2 / p - 1)) := by ring
    _ = _ := by rw [h1, h2, h3]; ring

private lemma powerX2_w_phys_eq {ρ β A C₁ C₂ p z t : ℝ} (hp : p ≠ 0) (hz : 0 < z) (ht : 0 < t) :
    t ^ ((p + 1) / p) * powerX2RepairedG ρ β A C₁ C₂ p (z / t) =
      powerX2RepairedW C₁ C₂ (powerX2CoeffD ρ β A p) p z t :=
  powerX2_w_phys_eq_gen hp hz ht

/-- The repaired physical fields `u(z, t) = A (z² / t)^(1/p)` and `w = powerX2RepairedW` are
invariant under `vecX2 p` on `0 < z, 0 < t`. -/
theorem powerX2Repaired_invariant {C₁ C₂ D A p z t : ℝ} (hp : p ≠ 0) (hz : 0 < z) (ht : 0 < t) :
    IsInvariantUnder (vecX2 p)
      (fun z' t' ↦ A * (z' ^ 2 / t') ^ (1 / p))
      (fun z' t' ↦ powerX2RepairedW C₁ C₂ D p z' t') z t := by
  let G : ℝ → ℝ := fun s ↦ C₁ * s ^ ((p + 1) / p) + C₂ * s ^ (1 / p) + D * s ^ (2 / p - 1)
  have hF1 : DifferentiableAt ℝ (powerX2AnsatzF A p) (z / t) :=
    (hasDerivAt_const_mul_rpow (div_pos hz ht)).differentiableAt
  have hG1 : DifferentiableAt ℝ G (z / t) :=
    (((hasDerivAt_const_mul_rpow (c := C₁) (m := (p + 1) / p) (div_pos hz ht)).add
      (hasDerivAt_const_mul_rpow (c := C₂) (m := 1 / p) (div_pos hz ht))).add
      (hasDerivAt_const_mul_rpow (c := D) (m := 2 / p - 1) (div_pos hz ht))).differentiableAt
  have hinv := ansatzX2_invariant p z t (powerX2AnsatzF A p) G hp ht hF1 hG1
  have hu_eq : ∀ z' t', 0 < z' → 0 < t' →
      A * (z' ^ 2 / t') ^ (1 / p) = t' ^ (1 / p) * powerX2AnsatzF A p (z' / t') :=
    fun _ _ hz' ht' ↦ (powerX2_u_phys_eq hz' ht').symm
  have hw_eq : ∀ z' t', 0 < z' → 0 < t' →
      powerX2RepairedW C₁ C₂ D p z' t' = t' ^ ((p + 1) / p) * G (z' / t') :=
    fun _ _ hz' ht' ↦ (powerX2_w_phys_eq_gen hp hz' ht').symm
  have hu_ev_z : (fun z' ↦ A * (z' ^ 2 / t) ^ (1 / p)) =ᶠ[nhds z]
      fun z' ↦ t ^ (1 / p) * powerX2AnsatzF A p (z' / t) := by
    filter_upwards [Ioi_mem_nhds hz] with z' hz' using hu_eq z' t hz' ht
  have hu_ev_t : (fun t' ↦ A * (z ^ 2 / t') ^ (1 / p)) =ᶠ[nhds t]
      fun t' ↦ t' ^ (1 / p) * powerX2AnsatzF A p (z / t') := by
    filter_upwards [Ioi_mem_nhds ht] with t' ht' using hu_eq z t' hz ht'
  have hw_ev_z : (fun z' ↦ powerX2RepairedW C₁ C₂ D p z' t) =ᶠ[nhds z]
      fun z' ↦ t ^ ((p + 1) / p) * G (z' / t) := by
    filter_upwards [Ioi_mem_nhds hz] with z' hz' using hw_eq z' t hz' ht
  have hw_ev_t : (fun t' ↦ powerX2RepairedW C₁ C₂ D p z t') =ᶠ[nhds t]
      fun t' ↦ t' ^ ((p + 1) / p) * G (z / t') := by
    filter_upwards [Ioi_mem_nhds ht] with t' ht' using hw_eq z t' hz ht'
  rw [isInvariantUnder_iff] at hinv ⊢
  simpa only [vecX2_apply, hu_eq z t hz ht, hw_eq z t hz ht, hu_ev_z.deriv_eq, hu_ev_t.deriv_eq,
    hw_ev_z.deriv_eq, hw_ev_t.deriv_eq] using hinv

/-- Reconstructed physical fields `u(z, t) = A (z² / t)^(1/p)` and `w = powerX2RepairedW`
solve both `SolvesThermoelasticDiv` and `SolvesThermoelastic` at `(z, t)` for `γ = 0, E₀ = 0`,
`0 < z`, `0 < t`, and `0 < A` with `A ^ p = -C₀ p / (2 K₀ ((ν + 3) p + 2))`. -/
theorem powerX2Repaired_solvesThermoelastic
    {C₀ K₀ ν ρ β A C₁ C₂ p z t : ℝ}
    (hp : p ≠ 0) (hp1 : p - 1 ≠ 0) (hp2 : 2 * p - 1 ≠ 0)
    (hK₀ : K₀ ≠ 0) (hnu_p : (ν + 3) * p + 2 ≠ 0) (hρ : ρ ≠ 0)
    (hA : 0 < A) (hAp : A ^ p = powerX2TrueAPow C₀ K₀ ν p) (hz : 0 < z) (ht : 0 < t) :
    let u := fun z' t' ↦ A * (z' ^ 2 / t') ^ (1 / p)
    let w := powerX2RepairedW C₁ C₂ (powerX2CoeffD ρ β A p) p
    SolvesThermoelasticDiv (powerConstitutive C₀ p) (powerConstitutive K₀ (2 * p))
      (fun _ ↦ 0) ν 0 ρ β u w z t ∧
    SolvesThermoelastic (powerConstitutive C₀ p) (powerConstitutive K₀ (2 * p))
      (fun _ ↦ 0) ν 0 ρ β u w z t := by
  intro u w
  let F := powerX2AnsatzF A p
  let G := powerX2RepairedG ρ β A C₁ C₂ p
  let u_sim := fun z' t' ↦ t' ^ (1 / p) * F (z' / t')
  let w_sim := fun z' t' ↦ t' ^ ((p + 1) / p) * G (z' / t')
  have hs : 0 < z / t := div_pos hz ht
  have hode := powerX2Repaired_solves_redOdeX2 (β := β) (C₁ := C₁) (C₂ := C₂)
    hp hp1 hp2 hK₀ hnu_p hρ hA hAp hs
  have hF1 : DifferentiableAt ℝ F (z / t) :=
    (hasDerivAt_const_mul_rpow (c := A) (m := 2 / p) hs).differentiableAt
  have hF2 : DifferentiableAt ℝ (deriv F) (z / t) := by
    have hev : deriv F =ᶠ[nhds (z / t)] fun y ↦ A * (2 / p) * y ^ (2 / p - 1) := by
      filter_upwards [Ioi_mem_nhds hs] with y hy
      exact (hasDerivAt_const_mul_rpow (c := A) (m := 2 / p) hy).deriv
    exact ((hasDerivAt_const_mul_rpow hs).differentiableAt).congr_of_eventuallyEq hev
  have hG_near : ∀ᶠ y in nhds (z / t), DifferentiableAt ℝ G y := by
    filter_upwards [Ioi_mem_nhds hs] with y hy
    exact (deriv_powerX2RepairedG_eq (ρ := ρ) (β := β) (A := A) (C₁ := C₁) (C₂ := C₂)
      (p := p) hy).differentiableAt
  have hG2 : DifferentiableAt ℝ (deriv G) (z / t) := by
    have hev : deriv G =ᶠ[nhds (z / t)] fun y ↦
        C₁ * ((p + 1) / p) * y ^ ((p + 1) / p - 1) +
        C₂ * (1 / p) * y ^ (1 / p - 1) +
        powerX2CoeffD ρ β A p * (2 / p - 1) * y ^ (2 / p - 1 - 1) := by
      filter_upwards [Ioi_mem_nhds hs] with y hy
      exact (deriv_powerX2RepairedG_eq hy).deriv
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact (((hasDerivAt_const_mul_rpow hs).differentiableAt).add
      ((hasDerivAt_const_mul_rpow hs).differentiableAt)).add
      ((hasDerivAt_const_mul_rpow hs).differentiableAt)
  have hFs_ne : F (z / t) ≠ 0 := (mul_pos hA (Real.rpow_pos_of_pos hs (2 / p))).ne'
  have hsim_div := redOdeX2_implies_solvesThermoelasticDiv (C₀ := C₀) (K₀ := K₀) (E₀ := 0)
    (ν := ν) (γ := 0) (ρ := ρ) (β := β) hp hz ht hF1 hG_near hG2 hode
  have hsim_exp := redOdeX2_implies_solvesThermoelastic (C₀ := C₀) (K₀ := K₀) (E₀ := 0)
    (ν := ν) (γ := 0) (ρ := ρ) (β := β) hp hz ht hFs_ne hF1 hF2 hG_near hG2 hode
  have hu_t_ev : (fun t' ↦ u z t') =ᶠ[nhds t] fun t' ↦ u_sim z t' := by
    filter_upwards [Ioi_mem_nhds ht] with t' ht'
    exact (powerX2_u_phys_eq hz ht').symm
  have hu_z_ev : (fun z' ↦ u z' t) =ᶠ[nhds z] fun z' ↦ u_sim z' t := by
    filter_upwards [Ioi_mem_nhds hz] with z' hz'
    exact (powerX2_u_phys_eq hz' ht).symm
  have hdu_z_ev : (fun z' ↦ deriv (fun z'' ↦ u z'' t) z') =ᶠ[nhds z]
      fun z' ↦ deriv (fun z'' ↦ u_sim z'' t) z' := by
    filter_upwards [Ioi_mem_nhds hz] with z' hz'
    have hev' : (fun z'' ↦ u z'' t) =ᶠ[nhds z'] fun z'' ↦ u_sim z'' t := by
      filter_upwards [Ioi_mem_nhds hz'] with z'' hz''
      exact (powerX2_u_phys_eq hz'' ht).symm
    exact hev'.deriv_eq
  have hflux_z_ev : (fun z' ↦ powerConstitutive K₀ (2 * p) (u z' t) * z' ^ ν *
        deriv (fun z'' ↦ u z'' t) z') =ᶠ[nhds z]
      fun z' ↦ powerConstitutive K₀ (2 * p) (u_sim z' t) * z' ^ ν *
        deriv (fun z'' ↦ u_sim z'' t) z' := by
    filter_upwards [hu_z_ev, hdu_z_ev] with z' h1 h2
    rw [h1, h2]
  have hw_t_ev : (fun t' ↦ w z t') =ᶠ[nhds t] fun t' ↦ w_sim z t' := by
    filter_upwards [Ioi_mem_nhds ht] with t' ht'
    exact (powerX2_w_phys_eq hp hz ht').symm
  have hdw_t_ev : (fun t' ↦ deriv (fun t'' ↦ w z t'') t') =ᶠ[nhds t]
      fun t' ↦ deriv (fun t'' ↦ w_sim z t'') t' := by
    filter_upwards [Ioi_mem_nhds ht] with t' ht'
    have hev' : (fun t'' ↦ w z t'') =ᶠ[nhds t'] fun t'' ↦ w_sim z t'' := by
      filter_upwards [Ioi_mem_nhds ht'] with t'' ht''
      exact (powerX2_w_phys_eq hp hz ht'').symm
    exact hev'.deriv_eq
  have hw_z_ev : (fun z' ↦ w z' t) =ᶠ[nhds z] fun z' ↦ w_sim z' t := by
    filter_upwards [Ioi_mem_nhds hz] with z' hz'
    exact (powerX2_w_phys_eq hp hz' ht).symm
  have hdw_z_ev : (fun z' ↦ deriv (fun z'' ↦ w z'' t) z') =ᶠ[nhds z]
      fun z' ↦ deriv (fun z'' ↦ w_sim z'' t) z' := by
    filter_upwards [Ioi_mem_nhds hz] with z' hz'
    have hev' : (fun z'' ↦ w z'' t) =ᶠ[nhds z'] fun z'' ↦ w_sim z'' t := by
      filter_upwards [Ioi_mem_nhds hz'] with z'' hz''
      exact (powerX2_w_phys_eq hp hz'' ht).symm
    exact hev'.deriv_eq
  have he_flux_ev : (fun z' ↦ (0 : ℝ) * deriv (fun z'' ↦ w z'' t) z') =
      fun z' ↦ (0 : ℝ) * deriv (fun z'' ↦ w_sim z'' t) z' := by
    ext z'; simp
  rw [solvesThermoelasticDiv_iff] at hsim_div ⊢
  rw [solvesThermoelastic_iff] at hsim_exp ⊢
  have hu_at : u z t = u_sim z t := (powerX2_u_phys_eq hz ht).symm
  refine ⟨?_, ?_⟩
  · simpa only [hu_at, hu_t_ev.deriv_eq, hflux_z_ev.deriv_eq, hw_t_ev.deriv_eq, hdw_t_ev.deriv_eq,
      he_flux_ev, hu_z_ev.deriv_eq] using hsim_div
  · simpa only [hu_at, hu_t_ev.deriv_eq, hdu_z_ev.deriv_eq, hw_t_ev.deriv_eq, hdw_t_ev.deriv_eq,
      hdw_z_ev.deriv_eq, hw_z_ev.deriv_eq, hu_z_ev.deriv_eq] using hsim_exp

end PowerX2Repaired

/-! ### 2. Counterexamples for Printed Discrepancies in Section 5.3 -/
section PowerX2Errata

/-- Printed `powerX2PrintedAPow` equals `powerX2TrueAPow` iff `p ^ 2 - ν * p = 0`
(for `C₀ ≠ 0, K₀ ≠ 0, p ≠ 0, p ≠ -1, p ≠ -2, (ν + 3) p + 2 ≠ 0`). -/
theorem powerX2_printedAPow_iff_eq {C₀ K₀ ν p : ℝ} (hC₀ : C₀ ≠ 0) (hK₀ : K₀ ≠ 0)
    (hp : p ≠ 0) (hp1 : p + 1 ≠ 0) (hp2 : p + 2 ≠ 0) (hnup : (ν + 3) * p + 2 ≠ 0) :
    powerX2PrintedAPow C₀ K₀ p = powerX2TrueAPow C₀ K₀ ν p ↔ p ^ 2 - ν * p = 0 := by
  rw [powerX2PrintedAPow, powerX2TrueAPow, div_eq_div_iff
    (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hK₀) hp1) hp2)
    (by exact mul_ne_zero (mul_ne_zero two_ne_zero hK₀) hnup)]
  constructor <;> intro h
  · have hmul : (-C₀ * p) * (2 * K₀) * ((ν + 3) * p + 2 - (p + 1) * (p + 2)) = 0 := by
      linear_combination h
    have hz := mul_eq_zero.mp hmul
    rcases hz with h0 | hdiff
    · exfalso; apply mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hC₀) hp)
        (mul_ne_zero two_ne_zero hK₀) h0
    · linarith
  · linear_combination (-C₀ * p * (2 * K₀)) * (-h)

/-- Concrete counterexample for Eq. (109): at `C₀ = -1, K₀ = 1, ν = 1, p = 2, γ = 0`,
the printed `A = (1 / 12) ^ (1 / 2)` fails the first reduced ODE of `RedOdeX2` at `s = 1`
(whereas `A_true = (1 / 10) ^ (1 / 2)` solves it). -/
theorem powerX2_printedA_fails_redOde :
    let A_print : ℝ := (powerX2PrintedAPow (-1) 1 2) ^ (1 / 2 : ℝ)
    ¬ RedOdeX2 (-1) 1 0 1 0 1 0 2 (powerX2AnsatzF A_print 2) (fun _ ↦ 0) 1 := by
  intro A_print hode
  have hval : powerX2PrintedAPow (-1) 1 2 = (1 / 12 : ℝ) := by
    simp [powerX2PrintedAPow]; norm_num
  have hA_pos : 0 < A_print := by
    dsimp [A_print]; rw [hval]; positivity
  have hAp : A_print ^ (2 : ℝ) = (1 / 12 : ℝ) := by
    dsimp [A_print]; rw [hval, ← Real.rpow_mul (by norm_num)]; norm_num
  have h1 := (redOdeX2_iff (-1) 1 0 1 0 1 0 2 _ _ 1).mp hode |>.1
  have hF_lin : ∀ y : ℝ, 0 ≤ y → powerX2AnsatzF A_print 2 y = A_print * y := by
    intro y _; simp [powerX2AnsatzF]
  have hF1 : powerX2AnsatzF A_print 2 1 = A_print := by simp [powerX2AnsatzF]
  have hdF : ∀ y : ℝ, 0 < y → deriv (powerX2AnsatzF A_print 2) y = A_print := by
    intro y hy
    have hev : powerX2AnsatzF A_print 2 =ᶠ[nhds y] fun x ↦ A_print * x := by
      filter_upwards [Ioi_mem_nhds hy] with x hx using hF_lin x hx.le
    rw [hev.deriv_eq]; simp
  have hflux : deriv (fun y : ℝ ↦ y ^ (1 : ℝ) * powerX2AnsatzF A_print 2 y ^ (2 * (2 : ℝ)) *
      deriv (powerX2AnsatzF A_print 2) y) 1 = 5 * A_print ^ (5 : ℝ) := by
    have hev : (fun y : ℝ ↦ y ^ (1 : ℝ) * powerX2AnsatzF A_print 2 y ^ (2 * (2 : ℝ)) *
        deriv (powerX2AnsatzF A_print 2) y) =ᶠ[nhds (1 : ℝ)]
        fun y ↦ A_print ^ (5 : ℝ) * y ^ (5 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with y hy
      rw [hF_lin y hy.le, hdF y hy, Real.mul_rpow hA_pos.le hy.le, Real.rpow_one]
      have hAp5 : A_print ^ (2 * (2 : ℝ)) * A_print = A_print ^ (5 : ℝ) := by
        nth_rw 2 [← Real.rpow_one A_print]
        rw [← Real.rpow_add hA_pos]; norm_num
      have hy5 : y * y ^ (2 * (2 : ℝ)) = y ^ (5 : ℝ) := by
        nth_rw 1 [← Real.rpow_one y]
        rw [← Real.rpow_add hy]; norm_num
      calc y * (A_print ^ (2 * (2 : ℝ)) * y ^ (2 * (2 : ℝ))) * A_print
          = (A_print ^ (2 * (2 : ℝ)) * A_print) * (y * y ^ (2 * (2 : ℝ))) := by ring
        _ = A_print ^ (5 : ℝ) * y ^ (5 : ℝ) := by rw [hAp5, hy5]
    rw [hev.deriv_eq, (hasDerivAt_const_mul_rpow (by norm_num : (0 : ℝ) < 1)).deriv]
    norm_num; ring
  rw [hF1, hdF 1 (by norm_num), hflux] at h1
  have hAp3 : A_print ^ (2 : ℝ) * A_print = A_print ^ (3 : ℝ) := by
    nth_rw 2 [← Real.rpow_one A_print]
    rw [← Real.rpow_add hA_pos]; norm_num
  have hAp5_sq : A_print ^ (5 : ℝ) = A_print ^ (2 : ℝ) * A_print ^ (3 : ℝ) := by
    rw [← Real.rpow_add hA_pos]; norm_num
  have h1_simp : (1 : ℝ) / 2 * A_print ^ (3 : ℝ) =
      5 * (A_print ^ (2 : ℝ) * A_print ^ (3 : ℝ)) := by
    rw [zero_mul, add_zero, Real.rpow_neg_one, inv_one, mul_one, one_mul, hAp5_sq] at h1
    have hlhs : -1 * A_print ^ (2 : ℝ) * (1 / 2 * A_print - A_print) =
        (1 : ℝ) / 2 * (A_print ^ (2 : ℝ) * A_print) := by ring
    rw [hlhs, hAp3] at h1
    linarith
  rw [hAp] at h1_simp
  have hpos3 : 0 < A_print ^ (3 : ℝ) := Real.rpow_pos_of_pos hA_pos 3
  linarith

/-- Omitted elastic modulus term `E₀ G''`: for `E₀ = 1, ρ = 1, p = 2, β = 0`, the homogeneous
Euler–Cauchy profile `G(s) = s ^ (3 / 2)` solves `RedOdeX2.2` at `E₀ = 0` yet fails at `E₀ = 1`.
-/
theorem powerX2_nonzero_E0_fails_redOde :
    let A₀ : ℝ := 1
    let G := powerX2RepairedG 1 0 A₀ 1 0 2
    RedOdeX2 (-10) 1 0 1 0 1 0 2 (powerX2AnsatzF A₀ 2) G 1 ∧
    ¬ RedOdeX2 (-10) 1 1 1 0 1 0 2 (powerX2AnsatzF A₀ 2) G 1 := by
  intro A₀ G
  have hA_pos : 0 < A₀ := by dsimp [A₀]; norm_num
  have hAp : A₀ ^ (2 : ℝ) = powerX2TrueAPow (-10) 1 1 2 := by
    dsimp [A₀]; norm_num [powerX2TrueAPow]
  have h0 := powerX2Repaired_solves_redOdeX2 (C₀ := -10) (K₀ := 1) (ν := 1) (ρ := 1) (β := 0)
    (A := A₀) (C₁ := 1) (C₂ := 0) (p := 2) (s := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hA_pos hAp (by norm_num)
  refine ⟨h0, fun h1 ↦ ?_⟩
  have h02 := (redOdeX2_iff (-10) 1 0 1 0 1 0 2 _ G 1).mp h0 |>.2
  have h12 := (redOdeX2_iff (-10) 1 1 1 0 1 0 2 _ G 1).mp h1 |>.2
  have hd2 : deriv (deriv G) 1 = 3 / 4 := by
    have hd := deriv2_powerX2RepairedG_eq (ρ := 1) (β := 0) (A := A₀)
      (C₁ := 1) (C₂ := 0) (p := 2) (s := 1) (by norm_num)
    dsimp [G]
    rw [hd]
    simp [powerX2CoeffD]; norm_num
  rw [hd2] at h02 h12
  linarith

/-- Omitted decoupling condition `γ = 0`: for `C₀ = -10, K₀ = 1, E₀ = 0, ν = 1, ρ = 1, β = 0,
p = 2, A = 1, C₁ = 0, C₂ = 1`, the homogeneous mode `G(s) = s ^ (1 / 2)` with `F(s) = s` solves
`RedOdeX2` at `s = 1` iff `γ = 0`. -/
theorem powerX2_nonzero_gamma_fails_redOde (γ : ℝ) :
    RedOdeX2 (-10) 1 0 1 γ 1 0 2 (powerX2AnsatzF 1 2) (powerX2RepairedG 1 0 1 0 1 2) 1 ↔
      γ = 0 := by
  have hAp : (1 : ℝ) ^ (2 : ℝ) = powerX2TrueAPow (-10) 1 1 2 := by
    norm_num [powerX2TrueAPow]
  have h0 := powerX2Repaired_solves_redOdeX2 (C₀ := -10) (K₀ := 1) (ν := 1) (ρ := 1) (β := 0)
    (A := 1) (C₁ := 0) (C₂ := 1) (p := 2) (s := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) zero_lt_one hAp zero_lt_one
  constructor
  · intro hγ
    have h01 := (redOdeX2_iff (-10) 1 0 1 0 1 0 2 _ _ 1).mp h0 |>.1
    have hγ1 := (redOdeX2_iff (-10) 1 0 1 γ 1 0 2 _ _ 1).mp hγ |>.1
    have hG1 : powerX2RepairedG 1 0 1 0 1 2 1 = 1 := by
      simp [powerX2RepairedG, powerX2CoeffD]
    have hdG1 : deriv (powerX2RepairedG 1 0 1 0 1 2) 1 = 1 / 2 := by
      rw [(deriv_powerX2RepairedG_eq (ρ := 1) (β := 0) (A := 1) (C₁ := 0) (C₂ := 1)
        (p := 2) zero_lt_one).deriv]
      simp [powerX2CoeffD]
    rw [hG1, hdG1] at h01 hγ1
    linarith
  · rintro rfl
    exact h0

/-- Concrete counterexample for Eq. (110) (`C₂` mode): at `p = 2, C₀ = -1, K₀ = 1, ν = 1,
C₁ = 0, C₂ = 1, D = 0, β = 0, E₀ = 0, ρ = 1`, `A = (1 / 10)^(1/2)` satisfies `A^2 = 1/10 =
powerX2TrueAPow (-1) 1 1 2`; the repaired displacement `z^(1/2) * t` solves `SolvesThermoelastic`,
whereas the printed `z^(1/2) * t^(1/2)` fails at `(1, 1)`. -/
theorem powerX2_printedW_mode2_fails :
    let A : ℝ := (1 / 10 : ℝ) ^ (1 / 2 : ℝ)
    let u := fun z' t' : ℝ ↦ A * (z' ^ 2 / t') ^ (1 / 2 : ℝ)
    SolvesThermoelastic (powerConstitutive (-1) 2) (powerConstitutive 1 4) (fun _ ↦ 0)
        1 0 1 0 u (powerX2RepairedW 0 1 0 2) 1 1 ∧
    ¬ SolvesThermoelastic (powerConstitutive (-1) 2) (powerConstitutive 1 4) (fun _ ↦ 0)
        1 0 1 0 u (powerX2PrintedW 0 1 0 2) 1 1 := by
  intro A u
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hAp : A ^ (2 : ℝ) = powerX2TrueAPow (-1) 1 1 2 := by
    dsimp [A, powerX2TrueAPow]
    rw [← Real.rpow_mul (by norm_num)]
    norm_num
  have hrep := (powerX2Repaired_solvesThermoelastic (C₀ := -1) (K₀ := 1) (ν := 1) (ρ := 1)
    (β := 0) (A := A) (C₁ := 0) (C₂ := 1) (p := 2) (z := 1) (t := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hA_pos hAp zero_lt_one zero_lt_one).2
  have hD0 : powerX2CoeffD 1 0 A 2 = 0 := by simp [powerX2CoeffD]
  have h24 : (2 : ℝ) * 2 = 4 := by norm_num
  rw [hD0, h24] at hrep
  refine ⟨hrep, ?_⟩
  intro hpde
  have h2 := ((solvesThermoelastic_iff _ _ _ _ _ _ _ _ _ _ _).mp hpde).2
  have hwtt : deriv (fun t' ↦ deriv (fun t'' ↦ powerX2PrintedW 0 1 0 2 1 t'') t') 1 =
      -(1 / 4 : ℝ) := by
    have hev : (fun t' ↦ deriv (fun t'' ↦ powerX2PrintedW 0 1 0 2 1 t'') t') =ᶠ[nhds (1 : ℝ)]
        fun t' ↦ (1 / 2 : ℝ) * t' ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t' ht'
      have hev2 : (fun t'' ↦ powerX2PrintedW 0 1 0 2 1 t'') = fun t'' ↦ t'' ^ (1 / 2 : ℝ) := by
        ext t''; simp [powerX2PrintedW]
      rw [hev2]
      have hd := Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl ht'.ne')
      rw [hd.deriv]; norm_num
    rw [hev.deriv_eq]
    have hd2 := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ))
      (Or.inl (by norm_num : (1 : ℝ) ≠ 0))).const_mul (1 / 2 : ℝ)
    rw [hd2.deriv]; norm_num
  rw [hwtt] at h2
  norm_num at h2

/-- Concrete counterexample for Eq. (110) (`D` coupling mode): at `p = 2, β = 1, A = 1,
C₀ = -10, K₀ = 1, ν = 1, ρ = 1, E₀ = 0, C₁ = C₂ = 0`, `D = 4 / 3`, the repaired displacement
`(4 / 3) t ^ (3 / 2)` solves `SolvesThermoelastic`, whereas the printed linear-in-`t` term
`powerX2PrintedW 0 0 (4 / 3) 2 z t = (4 / 3) t` violates `SolvesThermoelastic` at `(1, 1)`. -/
theorem powerX2_printedW_mode3_fails :
    let u := fun z' t' : ℝ ↦ (z' ^ 2 / t') ^ (1 / 2 : ℝ)
    SolvesThermoelastic (powerConstitutive (-10) 2) (powerConstitutive 1 4) (fun _ ↦ 0)
        1 0 1 1 u (powerX2RepairedW 0 0 (4 / 3) 2) 1 1 ∧
    ¬ SolvesThermoelastic (powerConstitutive (-10) 2) (powerConstitutive 1 4) (fun _ ↦ 0)
        1 0 1 1 u (powerX2PrintedW 0 0 (4 / 3) 2) 1 1 := by
  intro u
  have hAp : (1 : ℝ) ^ (2 : ℝ) = powerX2TrueAPow (-10) 1 1 2 := by
    norm_num [powerX2TrueAPow]
  have hrep := (powerX2Repaired_solvesThermoelastic (C₀ := -10) (K₀ := 1) (ν := 1) (ρ := 1)
    (β := 1) (A := 1) (C₁ := 0) (C₂ := 0) (p := 2) (z := 1) (t := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    zero_lt_one hAp zero_lt_one zero_lt_one).2
  have hD : powerX2CoeffD 1 1 1 2 = 4 / 3 := by simp [powerX2CoeffD]; norm_num
  have h24 : (2 : ℝ) * 2 = 4 := by norm_num
  have hu_eq : (fun z' t' : ℝ ↦ (1 : ℝ) * (z' ^ 2 / t') ^ (1 / 2 : ℝ)) = u := by
    ext z' t'; dsimp [u]; rw [one_mul]
  rw [hD, h24, hu_eq] at hrep
  refine ⟨hrep, ?_⟩
  intro hpde
  have h2 := ((solvesThermoelastic_iff _ _ _ _ _ _ _ _ _ _ _).mp hpde).2
  have hwtt : deriv (fun t' ↦ deriv (fun t'' ↦ powerX2PrintedW 0 0 (4 / 3) 2 1 t'') t') 1 = 0 := by
    have heq : (fun t'' : ℝ ↦ powerX2PrintedW 0 0 (4 / 3) 2 1 t'') =
        fun t'' ↦ (4 / 3 : ℝ) * t'' := by
      ext t''; simp [powerX2PrintedW]
    simp_rw [heq]
    have hd : (fun t' : ℝ ↦ deriv (fun t'' : ℝ ↦ (4 / 3 : ℝ) * t'') t') = fun _ ↦ 4 / 3 := by
      ext t'; simp
    rw [hd, deriv_const']
  have huz : deriv (fun z' ↦ u z' 1) 1 = 1 := by
    have hev : (fun z' ↦ u z' 1) =ᶠ[nhds (1 : ℝ)] fun z' ↦ z' := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with z' hz'
      dsimp [u]; rw [div_one, ← Real.rpow_two, ← Real.rpow_mul hz'.le]; norm_num
    rw [hev.deriv_eq]; simp
  rw [hwtt, huz] at h2
  simp at h2

end PowerX2Errata

end Papers.arxiv_2607_02534
