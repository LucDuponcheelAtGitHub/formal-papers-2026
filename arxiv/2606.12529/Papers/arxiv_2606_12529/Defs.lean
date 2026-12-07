module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Paolo Arnaudo, Alex
   Ratcliffe, Michał Spaliński, "Analytic approaches to perturbations of strongly coupled
   Yang-Mills plasma", arXiv:2606.12529 (v2), https://arxiv.org/abs/2606.12529. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Shared Definitions for AdS5 Black Brane Quasinormal Modes

This module defines the shared mathematical objects used across the formalization of
*Analytic approaches to perturbations of strongly coupled Yang-Mills plasma*
(`arXiv:2606.12529v2`):

- The scalar-channel AdS5 black-brane potentials `scalarV0`, `scalarV2`, and `scalarPotential`,
  together with the second-order ODE predicate `IsScalarQNMSolution`.
- The normal-form Heun potential `heunNormalPotential`, the Heun ODE predicate
  `IsHeunNormalSolution`, and the gravitational-to-Heun parameter dictionary.
- The leading WKB period constant `wkbNu` and leading large-`q` frequency coefficient
  `wkbLeadingOmega1`.
- The bivariate polynomial recurrence `wkbPoly` over `ℚ[A^2][x]` generating the numerators of
  all higher-order WKB coefficients `S^+_i(z)`.

## Main declarations

- `Papers.arxiv_2606_12529.scalarV0`, `scalarV2`, `scalarPotential`, `IsScalarQNMSolution`
- `Papers.arxiv_2606_12529.heunNormalPotential`, `IsHeunNormalSolution`
- `Papers.arxiv_2606_12529.qnmHeunT`, `qnmHeunC`, `qnmHeunA0`, `qnmHeunA1`, `qnmHeunAt`,
  `qnmHeunAInf`
- `Papers.arxiv_2606_12529.wkbNu`, `wkbLeadingOmega1`
- `Papers.arxiv_2606_12529.wkbPoly`, `wkbPolyBase`, `wkbPolyStep`, `evalBivarPoly`

## Source correspondence

- `article.tex` (`arXiv:2606.12529v2`):
  `\label{HeunforWKB}`, `\label{polynomial}`.

## Formalization notes

The bivariate polynomial recurrence `wkbPoly` uses the consistent `(z^2 - 1)` sign branch for
`S^+_{-1}` so that `wkbPoly 1` equals the negative of the numerator in `\label{firstS+jterms}`
and `wkbPoly 2` reproduces `S^+_2` verbatim; see `Papers/arxiv_2606_12529/README.md`.
-/

namespace Papers.arxiv_2606_12529

open Complex Polynomial

public section

/-! ### Section 2: Scalar-channel AdS5 QNM potentials and normal-form Heun ODE -/

/-- Leading large-`q` potential `V_0(z) = (1 - s^2 - z^2) / (4 z (1 - z^2)^2)` for scalar
(helicity `± 2`) perturbations of the planar Schwarzschild-AdS5 black brane. -/
noncomputable def scalarV0 (s z : ℂ) : ℂ :=
  (1 - s ^ 2 - z ^ 2) / (4 * z * (1 - z ^ 2) ^ 2)

theorem scalarV0_def :
    scalarV0 = fun s z ↦ (1 - s ^ 2 - z ^ 2) / (4 * z * (1 - z ^ 2) ^ 2) := by
  rfl

@[simp]
theorem scalarV0_apply (s z : ℂ) :
    scalarV0 s z = (1 - s ^ 2 - z ^ 2) / (4 * z * (1 - z ^ 2) ^ 2) := by
  rfl

/-- Subleading `q^0` potential `V_2(z) = (3 - z^4 - 6 z^2) / (4 z^2 (1 - z^2)^2)` for scalar
perturbations of the planar Schwarzschild-AdS5 black brane. -/
noncomputable def scalarV2 (z : ℂ) : ℂ :=
  (3 - z ^ 4 - 6 * z ^ 2) / (4 * z ^ 2 * (1 - z ^ 2) ^ 2)

theorem scalarV2_def :
    scalarV2 = fun z ↦ (3 - z ^ 4 - 6 * z ^ 2) / (4 * z ^ 2 * (1 - z ^ 2) ^ 2) := by
  rfl

@[simp]
theorem scalarV2_apply (z : ℂ) :
    scalarV2 z = (3 - z ^ 4 - 6 * z ^ 2) / (4 * z ^ 2 * (1 - z ^ 2) ^ 2) := by
  rfl

/-- Total potential `q^2 V_0(z) + V_2(z)` in the scalar-channel QNM Schrödinger equation
`ψ''(z) - (q^2 V_0(z) + V_2(z)) ψ(z) = 0`. -/
noncomputable def scalarPotential (q s z : ℂ) : ℂ :=
  q ^ 2 * scalarV0 s z + scalarV2 z

theorem scalarPotential_def :
    scalarPotential = fun q s z ↦ q ^ 2 * scalarV0 s z + scalarV2 z := by
  rfl

@[simp]
theorem scalarPotential_apply (q s z : ℂ) :
    scalarPotential q s z = q ^ 2 * scalarV0 s z + scalarV2 z := by
  rfl

/-- Pointwise differential equation `ψ''(z) - (q^2 V_0(z) + V_2(z)) ψ(z) = 0` for a
scalar-channel black-brane perturbation. -/
def IsScalarQNMSolution (q s : ℂ) (ψ : ℂ → ℂ) (z : ℂ) : Prop :=
  deriv (deriv ψ) z - scalarPotential q s z * ψ z = 0

theorem isScalarQNMSolution_def :
    IsScalarQNMSolution = fun q s ψ z ↦ deriv (deriv ψ) z - scalarPotential q s z * ψ z = 0 := by
  rfl

@[simp]
theorem isScalarQNMSolution_iff (q s : ℂ) (ψ : ℂ → ℂ) (z : ℂ) :
    IsScalarQNMSolution q s ψ z ↔ deriv (deriv ψ) z - scalarPotential q s z * ψ z = 0 := by
  rfl

/-- Normal-form Heun potential with four regular singular points at `0, 1, t, ∞`, indicial
parameters `a_0, a_1, a_t, a_∞`, and accessory parameter `c`. -/
noncomputable def heunNormalPotential (a₀ a₁ aₜ aInf t c y : ℂ) : ℂ :=
  (a₀ ^ 2 + a₁ ^ 2 + aₜ ^ 2 - aInf ^ 2 - (1 / 2 : ℂ)) / (y * (y - 1))
    + ((1 / 4 : ℂ) - a₀ ^ 2) / y ^ 2
    + ((1 / 4 : ℂ) - a₁ ^ 2) / (y - 1) ^ 2
    + ((1 / 4 : ℂ) - aₜ ^ 2) / (y - t) ^ 2
    + (t - 1) * c / (y * (y - 1) * (y - t))

theorem heunNormalPotential_def :
    heunNormalPotential = fun a₀ a₁ aₜ aInf t c y ↦
      (a₀ ^ 2 + a₁ ^ 2 + aₜ ^ 2 - aInf ^ 2 - (1 / 2 : ℂ)) / (y * (y - 1))
        + ((1 / 4 : ℂ) - a₀ ^ 2) / y ^ 2
        + ((1 / 4 : ℂ) - a₁ ^ 2) / (y - 1) ^ 2
        + ((1 / 4 : ℂ) - aₜ ^ 2) / (y - t) ^ 2
        + (t - 1) * c / (y * (y - 1) * (y - t)) := by
  rfl

@[simp]
theorem heunNormalPotential_apply (a₀ a₁ aₜ aInf t c y : ℂ) :
    heunNormalPotential a₀ a₁ aₜ aInf t c y =
      (a₀ ^ 2 + a₁ ^ 2 + aₜ ^ 2 - aInf ^ 2 - (1 / 2 : ℂ)) / (y * (y - 1))
        + ((1 / 4 : ℂ) - a₀ ^ 2) / y ^ 2
        + ((1 / 4 : ℂ) - a₁ ^ 2) / (y - 1) ^ 2
        + ((1 / 4 : ℂ) - aₜ ^ 2) / (y - t) ^ 2
        + (t - 1) * c / (y * (y - 1) * (y - t)) := by
  rfl

/-- Pointwise normal-form Heun differential equation `ψ''(y) + U_Heun(y) ψ(y) = 0`. -/
def IsHeunNormalSolution (a₀ a₁ aₜ aInf t c : ℂ) (ψ : ℂ → ℂ) (y : ℂ) : Prop :=
  deriv (deriv ψ) y + heunNormalPotential a₀ a₁ aₜ aInf t c y * ψ y = 0

theorem isHeunNormalSolution_def :
    IsHeunNormalSolution = fun a₀ a₁ aₜ aInf t c ψ y ↦
      deriv (deriv ψ) y + heunNormalPotential a₀ a₁ aₜ aInf t c y * ψ y = 0 := by
  rfl

@[simp]
theorem isHeunNormalSolution_iff (a₀ a₁ aₜ aInf t c : ℂ) (ψ : ℂ → ℂ) (y : ℂ) :
    IsHeunNormalSolution a₀ a₁ aₜ aInf t c ψ y ↔
      deriv (deriv ψ) y + heunNormalPotential a₀ a₁ aₜ aInf t c y * ψ y = 0 := by
  rfl

/-- Physical value of the Heun modulus `t = 1 / 2` for the AdS5 scalar QNM equation. -/
noncomputable def qnmHeunT : ℂ := 1 / 2

theorem qnmHeunT_def : qnmHeunT = (1 / 2 : ℂ) := by
  rfl

@[simp]
theorem qnmHeunT_eq : qnmHeunT = (1 / 2 : ℂ) := by
  rfl

/-- Physical Heun accessory parameter `c = q^2 (1 - s^2) / 4`. -/
noncomputable def qnmHeunC (q s : ℂ) : ℂ := q ^ 2 / 4 * (1 - s ^ 2)

theorem qnmHeunC_def : qnmHeunC = fun q s ↦ q ^ 2 / 4 * (1 - s ^ 2) := by
  rfl

@[simp]
theorem qnmHeunC_apply (q s : ℂ) : qnmHeunC q s = q ^ 2 / 4 * (1 - s ^ 2) := by
  rfl

/-- Physical Heun indicial parameter `a_0 = i q s / 4` at the horizon `y = 0`. -/
noncomputable def qnmHeunA0 (q s : ℂ) : ℂ := I * q * s / 4

theorem qnmHeunA0_def : qnmHeunA0 = fun q s ↦ I * q * s / 4 := by
  rfl

@[simp]
theorem qnmHeunA0_apply (q s : ℂ) : qnmHeunA0 q s = I * q * s / 4 := by
  rfl

/-- Physical Heun indicial parameter `a_1 = q s / 4` at `y = 1`. -/
noncomputable def qnmHeunA1 (q s : ℂ) : ℂ := q * s / 4

theorem qnmHeunA1_def : qnmHeunA1 = fun q s ↦ q * s / 4 := by
  rfl

@[simp]
theorem qnmHeunA1_apply (q s : ℂ) : qnmHeunA1 q s = q * s / 4 := by
  rfl

/-- Physical Heun indicial parameter `a_t = 1` at the AdS boundary `y = 1 / 2`. -/
noncomputable def qnmHeunAt : ℂ := 1

theorem qnmHeunAt_def : qnmHeunAt = (1 : ℂ) := by
  rfl

@[simp]
theorem qnmHeunAt_eq : qnmHeunAt = (1 : ℂ) := by
  rfl

/-- Physical Heun indicial parameter `a_∞ = 0` at `y = ∞`. -/
noncomputable def qnmHeunAInf : ℂ := 0

theorem qnmHeunAInf_def : qnmHeunAInf = (0 : ℂ) := by
  rfl

@[simp]
theorem qnmHeunAInf_eq : qnmHeunAInf = (0 : ℂ) := by
  rfl

/-! ### Section 4.4: Leading WKB period constant and frequency coefficient -/

/-- Leading WKB period prefactor `ν = Γ(1/4) Γ(3/2) / (2 Γ(7/4))`. -/
noncomputable def wkbNu : ℂ :=
  Complex.Gamma (1 / 4 : ℂ) * Complex.Gamma (3 / 2 : ℂ) / (2 * Complex.Gamma (7 / 4 : ℂ))

theorem wkbNu_def :
    wkbNu = Complex.Gamma (1 / 4 : ℂ) * Complex.Gamma (3 / 2 : ℂ)
      / (2 * Complex.Gamma (7 / 4 : ℂ)) := by
  rfl

/-- Leading large-`N`, large-`q` QNM coefficient
`ω_1(N, ∞) = (e^{-i π / 3} / 2) * (√π Γ(7/4) / Γ(5/4) * (2N + 1))^{4/3}`. -/
noncomputable def wkbLeadingOmega1 (N : ℕ) : ℂ :=
  (Complex.exp (-I * Real.pi / 3) / 2)
    * ((((Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma (7 / 4 : ℂ) / Complex.Gamma (5 / 4 : ℂ))
      * (2 * (N : ℂ) + 1)) ^ (4 / 3 : ℂ))

theorem wkbLeadingOmega1_def :
    wkbLeadingOmega1 = fun N : ℕ ↦
      (Complex.exp (-I * Real.pi / 3) / 2)
        * ((((Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma (7 / 4 : ℂ)
          / Complex.Gamma (5 / 4 : ℂ)) * (2 * (N : ℂ) + 1)) ^ (4 / 3 : ℂ)) := by
  rfl

/-! ### Appendix D.3: Bivariate polynomial recurrence for higher WKB terms `S^+_i(z)` -/

/-- Constant polynomial `A^2` in the coefficient ring `ℚ[A^2]`. -/
noncomputable def polyA2 : Polynomial ℚ := Polynomial.X

theorem polyA2_def : polyA2 = (Polynomial.X : Polynomial ℚ) := by
  rfl

/-- Base bivariate polynomial `P_1(x, A^2) ∈ ℚ[A^2][x]` giving the numerator of `S^+_1(z)`
(degree `3` in `x = z^2`, total degree in `[2, 3]`) under the `(z^2 - 1)` branch of `S^+_{-1}`. -/
noncomputable def wkbPolyBase : Polynomial (Polynomial ℚ) :=
  Polynomial.C (Polynomial.C (-1 / 16 : ℚ)) *
    (Polynomial.X ^ 3
      + Polynomial.C (Polynomial.C 7 + Polynomial.C 10 * polyA2) * Polynomial.X ^ 2
      + Polynomial.C (Polynomial.C 9 * polyA2 ^ 2 - Polynomial.C 42 * polyA2) * Polynomial.X
      + Polynomial.C (Polynomial.C 15 * polyA2 ^ 2))

theorem wkbPolyBase_def :
    wkbPolyBase =
      Polynomial.C (Polynomial.C (-1 / 16 : ℚ)) *
        (Polynomial.X ^ 3
          + Polynomial.C (Polynomial.C 7 + Polynomial.C 10 * polyA2) * Polynomial.X ^ 2
          + Polynomial.C (Polynomial.C 9 * polyA2 ^ 2 - Polynomial.C 42 * polyA2) * Polynomial.X
          + Polynomial.C (Polynomial.C 15 * polyA2 ^ 2)) := by
  rfl

/-- Single inductive step computing `P_{i+1}(x, A^2)` from `P_1, …, P_i` according to the
higher-order WKB Riccati polynomial recurrence. -/
noncomputable def wkbPolyStep (i : ℕ) (P : ℕ → Polynomial (Polynomial ℚ)) :
    Polynomial (Polynomial ℚ) :=
  -(Polynomial.X - 1) *
    (Polynomial.C (Polynomial.C 2) * Polynomial.X * (Polynomial.X - Polynomial.C polyA2)
        * Polynomial.derivative (P i)
      - (Polynomial.C (Polynomial.C (3 + 7 * (i : ℚ) / 2)) * Polynomial.X
          - Polynomial.C (Polynomial.C (1 + (i : ℚ) / 2)) * Polynomial.C polyA2) * P i
      + ∑ j ∈ Finset.Ico 1 i, P j * P (i - j))
    - Polynomial.C (Polynomial.C (1 / 2 : ℚ)) *
        (Polynomial.C (Polynomial.C 3) * Polynomial.X ^ 2
          + (1 - Polynomial.C (Polynomial.C 5) * Polynomial.C polyA2) * Polynomial.X
          + Polynomial.C polyA2) * P i

theorem wkbPolyStep_def (i : ℕ) (P : ℕ → Polynomial (Polynomial ℚ)) :
    wkbPolyStep i P =
      -(Polynomial.X - 1) *
        (Polynomial.C (Polynomial.C 2) * Polynomial.X * (Polynomial.X - Polynomial.C polyA2)
            * Polynomial.derivative (P i)
          - (Polynomial.C (Polynomial.C (3 + 7 * (i : ℚ) / 2)) * Polynomial.X
              - Polynomial.C (Polynomial.C (1 + (i : ℚ) / 2)) * Polynomial.C polyA2) * P i
          + ∑ j ∈ Finset.Ico 1 i, P j * P (i - j))
        - Polynomial.C (Polynomial.C (1 / 2 : ℚ)) *
            (Polynomial.C (Polynomial.C 3) * Polynomial.X ^ 2
              + (1 - Polynomial.C (Polynomial.C 5) * Polynomial.C polyA2) * Polynomial.X
              + Polynomial.C polyA2) * P i := by
  rfl

/-- Sequence of bivariate polynomials `wkbPoly i ∈ ℚ[A^2][x]` (`wkbPoly 0 = 0`, `wkbPoly 1 = P_3`,
`wkbPoly 2 = P_5`, ..., `wkbPoly i = P_{2i+1}`) representing the numerators of `S^+_i(z)`. -/
noncomputable def wkbPoly : ℕ → Polynomial (Polynomial ℚ)
  | 0 => 0
  | 1 => wkbPolyBase
  | i + 2 => wkbPolyStep (i + 1) (fun j ↦ if j < i + 2 then wkbPoly j else 0)

@[simp]
theorem wkbPoly_zero : wkbPoly 0 = 0 := by
  rw [wkbPoly]

@[simp]
theorem wkbPoly_one : wkbPoly 1 = wkbPolyBase := by
  rw [wkbPoly]

theorem wkbPoly_succ_succ (i : ℕ) :
    wkbPoly (i + 2) = wkbPolyStep (i + 1) wkbPoly := by
  rw [wkbPoly]
  simp only [wkbPolyStep_def]
  have hlt : i + 1 < i + 2 := Nat.lt_succ_self (i + 1)
  simp only [hlt, ↓reduceIte]
  congr 2
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Ico] at hj
  have hj1 : j < i + 2 := Nat.lt_trans hj.2 hlt
  have hj2 : i + 1 - j < i + 2 := Nat.lt_of_le_of_lt (Nat.sub_le (i + 1) j) hlt
  simp [hj1, hj2]

/-- Evaluate a bivariate rational polynomial `P ∈ ℚ[A^2][x]` at complex numbers `(A2, x)`. -/
noncomputable def evalBivarPoly (P : Polynomial (Polynomial ℚ)) (A2 x : ℂ) : ℂ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) A2) x P

theorem evalBivarPoly_def :
    evalBivarPoly = fun P A2 x ↦
      Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) A2) x P := by
  rfl

@[simp]
theorem evalBivarPoly_zero (A2 x : ℂ) : evalBivarPoly 0 A2 x = 0 := by
  simp [evalBivarPoly_def]

@[simp]
theorem evalBivarPoly_one (A2 x : ℂ) : evalBivarPoly 1 A2 x = 1 := by
  simp [evalBivarPoly_def]

@[simp]
theorem evalBivarPoly_X (A2 x : ℂ) : evalBivarPoly Polynomial.X A2 x = x := by
  simp [evalBivarPoly_def]

@[simp]
theorem evalBivarPoly_C (p : Polynomial ℚ) (A2 x : ℂ) :
    evalBivarPoly (Polynomial.C p) A2 x = Polynomial.eval₂ (algebraMap ℚ ℂ) A2 p := by
  simp [evalBivarPoly_def]

@[simp]
theorem eval₂_polyA2 (A2 : ℂ) :
    Polynomial.eval₂ (algebraMap ℚ ℂ) A2 polyA2 = A2 := by
  simp [polyA2_def]

theorem evalBivarPoly_C_polyA2 (A2 x : ℂ) :
    evalBivarPoly (Polynomial.C polyA2) A2 x = A2 := by
  simp [evalBivarPoly_def, polyA2_def]

@[simp]
theorem evalBivarPoly_add (P Q : Polynomial (Polynomial ℚ)) (A2 x : ℂ) :
    evalBivarPoly (P + Q) A2 x = evalBivarPoly P A2 x + evalBivarPoly Q A2 x := by
  simp [evalBivarPoly_def]

@[simp]
theorem evalBivarPoly_sub (P Q : Polynomial (Polynomial ℚ)) (A2 x : ℂ) :
    evalBivarPoly (P - Q) A2 x = evalBivarPoly P A2 x - evalBivarPoly Q A2 x := by
  simp [evalBivarPoly_def]

@[simp]
theorem evalBivarPoly_neg (P : Polynomial (Polynomial ℚ)) (A2 x : ℂ) :
    evalBivarPoly (-P) A2 x = -evalBivarPoly P A2 x := by
  simp [evalBivarPoly_def]

@[simp]
theorem evalBivarPoly_mul (P Q : Polynomial (Polynomial ℚ)) (A2 x : ℂ) :
    evalBivarPoly (P * Q) A2 x = evalBivarPoly P A2 x * evalBivarPoly Q A2 x := by
  simp [evalBivarPoly_def]

@[simp]
theorem evalBivarPoly_pow (P : Polynomial (Polynomial ℚ)) (n : ℕ) (A2 x : ℂ) :
    evalBivarPoly (P ^ n) A2 x = (evalBivarPoly P A2 x) ^ n := by
  rw [evalBivarPoly_def]
  exact map_pow _ P n

@[simp]
theorem evalBivarPoly_sum {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial (Polynomial ℚ)) (A2 x : ℂ) :
    evalBivarPoly (∑ i ∈ s, f i) A2 x = ∑ i ∈ s, evalBivarPoly (f i) A2 x := by
  rw [evalBivarPoly_def]
  exact map_sum _ f s

/-- Differentiating `x ↦ evalBivarPoly P A2 x` equals evaluating `Polynomial.derivative P`. -/
theorem hasDerivAt_evalBivarPoly (P : Polynomial (Polynomial ℚ)) (A2 x : ℂ) :
    HasDerivAt (fun t ↦ evalBivarPoly P A2 t)
      (evalBivarPoly (Polynomial.derivative P) A2 x) x := by
  have hmap : (fun t ↦ evalBivarPoly P A2 t) =
      fun t ↦ (P.map (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) A2)).eval t := by
    ext t
    simp [evalBivarPoly_def, Polynomial.eval_map]
  rw [hmap]
  have hderiv :
      evalBivarPoly (Polynomial.derivative P) A2 x =
        (Polynomial.derivative (P.map (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) A2))).eval x := by
    simp [evalBivarPoly_def, Polynomial.derivative_map, Polynomial.eval_map]
  rw [hderiv]
  exact Polynomial.hasDerivAt _ x

end

end Papers.arxiv_2606_12529
