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

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2607_08343.ExponentialAnsatz
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Shifted Cauchy--Euler Operator and Chain-Rule Sign Analysis

This module formalizes Subsection 5.2 (Eqs. (68)–(70)) of `arXiv:2607.08343v2`,
developing the standalone shifted Cauchy--Euler differential operators in `T` and `X = T₀ - T`,
their characteristic polynomials and roots, homogeneous, non-resonant particular, and resonant
logarithmic solutions, and the chain-rule sign discrepancy in Eq. (68). The incompatibility of
Eq. (68) and its two-mode power-sum solutions with the Kantowski--Sachs field equations
is proved in `ExponentialReconstruction.lean`.

## Main declarations

* `Papers.arxiv_2607_08343.shiftedPowerMode`, `Papers.arxiv_2607_08343.shiftedEulerOpT`,
  `Papers.arxiv_2607_08343.shiftedEulerOpX`, `Papers.arxiv_2607_08343.shiftedEulerCharPolyX`,
  `Papers.arxiv_2607_08343.shiftedEulerCharPolyT`,
  `Papers.arxiv_2607_08343.shiftedEulerRootPlusX`,
  `Papers.arxiv_2607_08343.shiftedEulerRootMinusX`: Shifted Cauchy--Euler operators,
  characteristic polynomials, and explicit characteristic roots.
* `Papers.arxiv_2607_08343.expHomogeneousF`, `Papers.arxiv_2607_08343.expParticularFX`,
  `Papers.arxiv_2607_08343.expParticularFT`, `Papers.arxiv_2607_08343.expResonantLogMode`,
  `Papers.arxiv_2607_08343.expResonantParticularFX`: Homogeneous, particular, and resonant
  logarithmic branches and exact ODE verification theorems.
* `Papers.arxiv_2607_08343.erratum_shiftedEuler_chain_rule_counterexample`: Explicit
  counterexample demonstrating the sign discrepancy between `shiftedEulerOpT` and
  `shiftedEulerOpX`.

## Source correspondence

* Section 5 (Subsection 5.2, Eqs. (68)--(70)):
  `shiftedPowerMode`, `hasDerivAt_shiftedPowerMode`, `deriv_shiftedPowerMode`,
  `hasDerivAt_deriv_shiftedPowerMode`, `deriv_deriv_shiftedPowerMode`, `shiftedEulerOpT`,
  `shiftedEulerOpX`, `shiftedEulerCharPolyX`, `shiftedEulerCharPolyT`,
  `shiftedEulerRootPlusX`, `shiftedEulerRootMinusX`,
  `shiftedEulerCharPolyX_shiftedEulerRootPlusX`, `shiftedEulerCharPolyX_shiftedEulerRootMinusX`,
  `shiftedEulerOpT_const_mul_shiftedPowerMode`, `shiftedEulerOpX_const_mul_shiftedPowerMode`,
  `expHomogeneousF`, `expParticularFX`, `expParticularFT`, `expResonantLogMode`,
  `expResonantParticularFX`, `shiftedEulerOpX_expHomogeneousF`,
  `shiftedEulerOpX_expHomogeneousF_roots`, `shiftedEulerOpT_expHomogeneousF`,
  `shiftedEulerOpX_expParticularFX`, `shiftedEulerOpT_expParticularFT`,
  `shiftedEulerOpX_expResonantLogMode`, `shiftedEulerOpX_expResonantParticularFX`,
  `erratum_shiftedEuler_chain_rule_counterexample`.

## Formalization Notes

* **Chain-rule sign in the shifted Cauchy--Euler equation Eq. (68) (Subsection 5.2)**:
  The text states that in `X² F_{TT} + Γ₁ X F_T + Γ₀ F = κ ρ(X)` with `X = T₀ - T`, `F_T` and
  `F_{TT}` denote derivatives with respect to `T`, and then gives the characteristic equation
  `σ (σ - 1) + Γ₁ σ + Γ₀ = 0` and roots `μ_{1,2} = ((1 - Γ₁) ± √((Γ₁ - 1)² - 4 Γ₀)) / 2` for
  `F(T) = (T₀ - T)^μ`. Because `dX/dT = -1`, differentiating `F(T) = (T₀ - T)^μ` with respect to
  `T` yields `F_T = -μ (T₀ - T)^{μ - 1}` and `F_{TT} = μ (μ - 1) (T₀ - T)^{μ - 2}`, so the
  literal `T`-derivative operator `shiftedEulerOpT` has characteristic polynomial
  `μ (μ - 1) - Γ₁ μ + Γ₀` (`shiftedEulerOpT_const_mul_shiftedPowerMode`), whereas the printed
  characteristic polynomial `σ (σ - 1) + Γ₁ σ + Γ₀` corresponds to `shiftedEulerOpX`, i.e.,
  `X² F_{XX} + Γ₁ X F_X + Γ₀ F = X² F_{TT} - Γ₁ X F_T + Γ₀ F`
  (`shiftedEulerOpX_const_mul_shiftedPowerMode`). Both operators and an explicit counterexample for
  `Γ₁ ≠ 0` (`erratum_shiftedEuler_chain_rule_counterexample`) are formalized.
-/

public section

namespace Papers.arxiv_2607_08343

/-! ### Subsection 5.2: Shifted Cauchy--Euler Operator and Chain-Rule Sign Analysis -/

/-- Shifted power mode `F(T) = (T₀ - T)^μ = X^μ` centered at the teleparallel de Sitter torsion
value `T₀`. -/
noncomputable def shiftedPowerMode (T₀ μ T : ℝ) : ℝ := (T₀ - T) ^ μ

/-- Definitional expansion of `shiftedPowerMode`. -/
theorem shiftedPowerMode_def (T₀ μ T : ℝ) : shiftedPowerMode T₀ μ T = (T₀ - T) ^ μ := by rfl

/-- Evaluation of `shiftedPowerMode`. -/
@[simp, grind =]
theorem shiftedPowerMode_apply (T₀ μ T : ℝ) : shiftedPowerMode T₀ μ T = (T₀ - T) ^ μ := by rfl

/-- Chain-rule first derivative with respect to `T` of the shifted power mode
`F(T) = (T₀ - T)^μ` on the physical branch `T < T₀` (`X = T₀ - T > 0`):
`F'(T) = -μ (T₀ - T)^{μ - 1}` because `dX/dT = -1`. -/
theorem hasDerivAt_shiftedPowerMode (T₀ μ : ℝ) {T : ℝ} (hT : T < T₀) :
    HasDerivAt (shiftedPowerMode T₀ μ) (-μ * (T₀ - T) ^ (μ - 1)) T := by
  have hX : 0 < T₀ - T := sub_pos.mpr hT
  have h1 : HasDerivAt (fun x : ℝ ↦ T₀ - x) (-1) T := by
    simpa using (hasDerivAt_id T).const_sub T₀
  have h2 := h1.rpow_const (p := μ) (Or.inl hX.ne')
  refine h2.congr_deriv ?_
  ring

/-- First derivative `deriv (shiftedPowerMode T₀ μ) T = -μ (T₀ - T)^{μ - 1}` for `T < T₀`. -/
theorem deriv_shiftedPowerMode (T₀ μ : ℝ) {T : ℝ} (hT : T < T₀) :
    deriv (shiftedPowerMode T₀ μ) T = -μ * (T₀ - T) ^ (μ - 1) :=
  (hasDerivAt_shiftedPowerMode T₀ μ hT).deriv

/-- Pointwise derivative of `deriv (shiftedPowerMode T₀ μ)` at any `T < T₀`. -/
theorem hasDerivAt_deriv_shiftedPowerMode (T₀ μ : ℝ) {T : ℝ} (hT : T < T₀) :
    HasDerivAt (deriv (shiftedPowerMode T₀ μ)) (μ * (μ - 1) * (T₀ - T) ^ (μ - 2)) T := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -μ * shiftedPowerMode T₀ (μ - 1) x)
      (-μ * (-(μ - 1) * (T₀ - T) ^ (μ - 1 - 1))) T :=
    (hasDerivAt_shiftedPowerMode T₀ (μ - 1) hT).const_mul (-μ)
  have hcongr : deriv (shiftedPowerMode T₀ μ) =ᶠ[nhds T]
      fun x ↦ -μ * shiftedPowerMode T₀ (μ - 1) x := by
    filter_upwards [gt_mem_nhds hT] with x hx
    exact deriv_shiftedPowerMode T₀ μ hx
  refine (h1.congr_of_eventuallyEq hcongr).congr_deriv ?_
  have hexp : μ - 1 - 1 = μ - 2 := by ring
  rw [hexp]
  ring

/-- Second derivative `deriv (deriv (shiftedPowerMode T₀ μ)) T = μ (μ - 1) (T₀ - T)^{μ - 2}` for
`T < T₀`. -/
theorem deriv_deriv_shiftedPowerMode (T₀ μ : ℝ) {T : ℝ} (hT : T < T₀) :
    deriv (deriv (shiftedPowerMode T₀ μ)) T = μ * (μ - 1) * (T₀ - T) ^ (μ - 2) :=
  (hasDerivAt_deriv_shiftedPowerMode T₀ μ hT).deriv

/-- The literal `T`-derivative shifted Cauchy--Euler differential expression
`X² F_{TT}(T) + Γ₁ X F_T(T) + Γ₀ F(T)` with `X = T₀ - T`. -/
noncomputable def shiftedEulerOpT (T₀ Γ₁ Γ₀ : ℝ) (F : ℝ → ℝ) (T : ℝ) : ℝ :=
  (T₀ - T) ^ 2 * deriv (deriv F) T + Γ₁ * (T₀ - T) * deriv F T + Γ₀ * F T

/-- Definitional expansion of `shiftedEulerOpT`. -/
theorem shiftedEulerOpT_def (T₀ Γ₁ Γ₀ : ℝ) (F : ℝ → ℝ) (T : ℝ) :
    shiftedEulerOpT T₀ Γ₁ Γ₀ F T =
      (T₀ - T) ^ 2 * deriv (deriv F) T + Γ₁ * (T₀ - T) * deriv F T + Γ₀ * F T := by rfl

/-- The `X`-derivative shifted Cauchy--Euler differential expression
`X² F_{XX} + Γ₁ X F_X + Γ₀ F = X² F_{TT}(T) - Γ₁ X F_T(T) + Γ₀ F(T)` with `X = T₀ - T`, accounting
for the chain-rule sign `F_X = -F_T`. -/
noncomputable def shiftedEulerOpX (T₀ Γ₁ Γ₀ : ℝ) (F : ℝ → ℝ) (T : ℝ) : ℝ :=
  (T₀ - T) ^ 2 * deriv (deriv F) T - Γ₁ * (T₀ - T) * deriv F T + Γ₀ * F T

/-- Definitional expansion of `shiftedEulerOpX`. -/
theorem shiftedEulerOpX_def (T₀ Γ₁ Γ₀ : ℝ) (F : ℝ → ℝ) (T : ℝ) :
    shiftedEulerOpX T₀ Γ₁ Γ₀ F T =
      (T₀ - T) ^ 2 * deriv (deriv F) T - Γ₁ * (T₀ - T) * deriv F T + Γ₀ * F T := by rfl

/-- Characteristic polynomial `P_X(σ) = σ (σ - 1) + Γ₁ σ + Γ₀` of the `X`-derivative shifted
Cauchy--Euler operator `shiftedEulerOpX`. -/
def shiftedEulerCharPolyX (Γ₁ Γ₀ σ : ℝ) : ℝ := σ * (σ - 1) + Γ₁ * σ + Γ₀

/-- Definitional expansion of `shiftedEulerCharPolyX`. -/
theorem shiftedEulerCharPolyX_def (Γ₁ Γ₀ σ : ℝ) :
    shiftedEulerCharPolyX Γ₁ Γ₀ σ = σ * (σ - 1) + Γ₁ * σ + Γ₀ := by rfl

/-- Evaluation of `shiftedEulerCharPolyX`. -/
@[simp, grind =]
theorem shiftedEulerCharPolyX_apply (Γ₁ Γ₀ σ : ℝ) :
    shiftedEulerCharPolyX Γ₁ Γ₀ σ = σ * (σ - 1) + Γ₁ * σ + Γ₀ := by rfl

/-- Characteristic polynomial `P_T(σ) = σ (σ - 1) - Γ₁ σ + Γ₀` of the literal `T`-derivative
shifted Cauchy--Euler operator `shiftedEulerOpT`. -/
def shiftedEulerCharPolyT (Γ₁ Γ₀ σ : ℝ) : ℝ := σ * (σ - 1) - Γ₁ * σ + Γ₀

/-- Definitional expansion of `shiftedEulerCharPolyT`. -/
theorem shiftedEulerCharPolyT_def (Γ₁ Γ₀ σ : ℝ) :
    shiftedEulerCharPolyT Γ₁ Γ₀ σ = σ * (σ - 1) - Γ₁ * σ + Γ₀ := by rfl

/-- Evaluation of `shiftedEulerCharPolyT`. -/
@[simp, grind =]
theorem shiftedEulerCharPolyT_apply (Γ₁ Γ₀ σ : ℝ) :
    shiftedEulerCharPolyT Γ₁ Γ₀ σ = σ * (σ - 1) - Γ₁ * σ + Γ₀ := by rfl

/-- Upper characteristic root `μ₁ = (1 - Γ₁ + √((Γ₁ - 1)² - 4 Γ₀)) / 2` of the shifted
Cauchy--Euler characteristic polynomial `shiftedEulerCharPolyX Γ₁ Γ₀`. -/
noncomputable def shiftedEulerRootPlusX (Γ₁ Γ₀ : ℝ) : ℝ :=
  (1 - Γ₁ + Real.sqrt ((Γ₁ - 1) ^ 2 - 4 * Γ₀)) / 2

/-- Definitional expansion of `shiftedEulerRootPlusX`. -/
theorem shiftedEulerRootPlusX_def (Γ₁ Γ₀ : ℝ) :
    shiftedEulerRootPlusX Γ₁ Γ₀ = (1 - Γ₁ + Real.sqrt ((Γ₁ - 1) ^ 2 - 4 * Γ₀)) / 2 := by rfl

/-- Lower characteristic root `μ₂ = (1 - Γ₁ - √((Γ₁ - 1)² - 4 Γ₀)) / 2` of the shifted
Cauchy--Euler characteristic polynomial `shiftedEulerCharPolyX Γ₁ Γ₀`. -/
noncomputable def shiftedEulerRootMinusX (Γ₁ Γ₀ : ℝ) : ℝ :=
  (1 - Γ₁ - Real.sqrt ((Γ₁ - 1) ^ 2 - 4 * Γ₀)) / 2

/-- Definitional expansion of `shiftedEulerRootMinusX`. -/
theorem shiftedEulerRootMinusX_def (Γ₁ Γ₀ : ℝ) :
    shiftedEulerRootMinusX Γ₁ Γ₀ = (1 - Γ₁ - Real.sqrt ((Γ₁ - 1) ^ 2 - 4 * Γ₀)) / 2 := by rfl

/-- Whenever `(Γ₁ - 1)² - 4 Γ₀ ≥ 0`, `shiftedEulerRootPlusX Γ₁ Γ₀` is a root of
`shiftedEulerCharPolyX Γ₁ Γ₀`. -/
theorem shiftedEulerCharPolyX_shiftedEulerRootPlusX {Γ₁ Γ₀ : ℝ}
    (hΔ : 0 ≤ (Γ₁ - 1) ^ 2 - 4 * Γ₀) :
    shiftedEulerCharPolyX Γ₁ Γ₀ (shiftedEulerRootPlusX Γ₁ Γ₀) = 0 := by
  rw [shiftedEulerCharPolyX_def, shiftedEulerRootPlusX_def]
  have hsq : (Real.sqrt ((Γ₁ - 1) ^ 2 - 4 * Γ₀)) ^ 2 = (Γ₁ - 1) ^ 2 - 4 * Γ₀ :=
    Real.sq_sqrt hΔ
  linear_combination (1 : ℝ) / 4 * hsq

/-- Whenever `(Γ₁ - 1)² - 4 Γ₀ ≥ 0`, `shiftedEulerRootMinusX Γ₁ Γ₀` is a root of
`shiftedEulerCharPolyX Γ₁ Γ₀`. -/
theorem shiftedEulerCharPolyX_shiftedEulerRootMinusX {Γ₁ Γ₀ : ℝ}
    (hΔ : 0 ≤ (Γ₁ - 1) ^ 2 - 4 * Γ₀) :
    shiftedEulerCharPolyX Γ₁ Γ₀ (shiftedEulerRootMinusX Γ₁ Γ₀) = 0 := by
  rw [shiftedEulerCharPolyX_def, shiftedEulerRootMinusX_def]
  have hsq : (Real.sqrt ((Γ₁ - 1) ^ 2 - 4 * Γ₀)) ^ 2 = (Γ₁ - 1) ^ 2 - 4 * Γ₀ :=
    Real.sq_sqrt hΔ
  linear_combination (1 : ℝ) / 4 * hsq

/-- Helper identity collapsing `(T₀ - T)² (T₀ - T)^{μ - 2}` and `(T₀ - T) (T₀ - T)^{μ - 1}` to
`(T₀ - T)^μ` for `T < T₀`. -/
private lemma rpow_shifted_collapse {T₀ T : ℝ} (μ : ℝ) (hT : T < T₀) :
    (T₀ - T) ^ 2 * (T₀ - T) ^ (μ - 2) = (T₀ - T) ^ μ ∧
      (T₀ - T) * (T₀ - T) ^ (μ - 1) = (T₀ - T) ^ μ := by
  have hX : 0 < T₀ - T := sub_pos.mpr hT
  constructor
  · have h2 : (T₀ - T) ^ 2 = (T₀ - T) ^ (2 : ℝ) := (Real.rpow_two (T₀ - T)).symm
    rw [h2, ← Real.rpow_add hX]
    ring_nf
  · have h1 : (T₀ - T) * (T₀ - T) ^ (μ - 1) = (T₀ - T) ^ (1 : ℝ) * (T₀ - T) ^ (μ - 1) := by
      rw [Real.rpow_one]
    rw [h1, ← Real.rpow_add hX]
    ring_nf

/-- Action of the literal `T`-derivative shifted Cauchy--Euler operator `shiftedEulerOpT` on a
scaled shifted power mode `c (T₀ - T)^μ` for `T < T₀`: because `F_T = -μ c (T₀ - T)^{μ - 1}`, the
eigenvalue is `shiftedEulerCharPolyT Γ₁ Γ₀ μ = μ (μ - 1) - Γ₁ μ + Γ₀`. -/
theorem shiftedEulerOpT_const_mul_shiftedPowerMode (T₀ Γ₁ Γ₀ c μ : ℝ) {T : ℝ} (hT : T < T₀) :
    shiftedEulerOpT T₀ Γ₁ Γ₀ (fun x ↦ c * (T₀ - x) ^ μ) T =
      c * shiftedEulerCharPolyT Γ₁ Γ₀ μ * (T₀ - T) ^ μ := by
  have hd1 : ∀ x, deriv (fun y ↦ c * (T₀ - y) ^ μ) x = c * deriv (shiftedPowerMode T₀ μ) x :=
    fun _ ↦ deriv_const_mul_field c
  have hd2 : deriv (deriv (fun y ↦ c * (T₀ - y) ^ μ)) T =
      c * deriv (deriv (shiftedPowerMode T₀ μ)) T := by
    rw [show deriv (fun y ↦ c * (T₀ - y) ^ μ) = fun x ↦ c * deriv (shiftedPowerMode T₀ μ) x
      from funext hd1]
    exact deriv_const_mul_field c
  obtain ⟨hp2, hp1⟩ := rpow_shifted_collapse μ hT
  rw [shiftedEulerOpT_def, hd2, hd1 T, deriv_shiftedPowerMode T₀ μ hT,
    deriv_deriv_shiftedPowerMode T₀ μ hT, shiftedEulerCharPolyT_def]
  calc
    (T₀ - T) ^ 2 * (c * (μ * (μ - 1) * (T₀ - T) ^ (μ - 2))) +
        Γ₁ * (T₀ - T) * (c * (-μ * (T₀ - T) ^ (μ - 1))) + Γ₀ * (c * (T₀ - T) ^ μ)
      = c * μ * (μ - 1) * ((T₀ - T) ^ 2 * (T₀ - T) ^ (μ - 2)) -
          c * Γ₁ * μ * ((T₀ - T) * (T₀ - T) ^ (μ - 1)) + c * Γ₀ * (T₀ - T) ^ μ := by ring
    _ = c * (μ * (μ - 1) - Γ₁ * μ + Γ₀) * (T₀ - T) ^ μ := by
        rw [hp2, hp1]
        ring

/-- Action of the `X`-derivative shifted Cauchy--Euler operator `shiftedEulerOpX` on a scaled
shifted power mode `c (T₀ - T)^μ` for `T < T₀`: the eigenvalue is the printed characteristic
polynomial `shiftedEulerCharPolyX Γ₁ Γ₀ μ = μ (μ - 1) + Γ₁ μ + Γ₀`. -/
theorem shiftedEulerOpX_const_mul_shiftedPowerMode (T₀ Γ₁ Γ₀ c μ : ℝ) {T : ℝ} (hT : T < T₀) :
    shiftedEulerOpX T₀ Γ₁ Γ₀ (fun x ↦ c * (T₀ - x) ^ μ) T =
      c * shiftedEulerCharPolyX Γ₁ Γ₀ μ * (T₀ - T) ^ μ := by
  have hd1 : ∀ x, deriv (fun y ↦ c * (T₀ - y) ^ μ) x = c * deriv (shiftedPowerMode T₀ μ) x :=
    fun _ ↦ deriv_const_mul_field c
  have hd2 : deriv (deriv (fun y ↦ c * (T₀ - y) ^ μ)) T =
      c * deriv (deriv (shiftedPowerMode T₀ μ)) T := by
    rw [show deriv (fun y ↦ c * (T₀ - y) ^ μ) = fun x ↦ c * deriv (shiftedPowerMode T₀ μ) x
      from funext hd1]
    exact deriv_const_mul_field c
  obtain ⟨hp2, hp1⟩ := rpow_shifted_collapse μ hT
  rw [shiftedEulerOpX_def, hd2, hd1 T, deriv_shiftedPowerMode T₀ μ hT,
    deriv_deriv_shiftedPowerMode T₀ μ hT, shiftedEulerCharPolyX_def]
  calc
    (T₀ - T) ^ 2 * (c * (μ * (μ - 1) * (T₀ - T) ^ (μ - 2))) -
        Γ₁ * (T₀ - T) * (c * (-μ * (T₀ - T) ^ (μ - 1))) + Γ₀ * (c * (T₀ - T) ^ μ)
      = c * μ * (μ - 1) * ((T₀ - T) ^ 2 * (T₀ - T) ^ (μ - 2)) +
          c * Γ₁ * μ * ((T₀ - T) * (T₀ - T) ^ (μ - 1)) + c * Γ₀ * (T₀ - T) ^ μ := by ring
    _ = c * (μ * (μ - 1) + Γ₁ * μ + Γ₀) * (T₀ - T) ^ μ := by
        rw [hp2, hp1]
        ring

/-- Two-mode homogeneous shifted Cauchy--Euler branch
`F_h(T) = C₁ (T₀ - T)^{μ₁} + C₂ (T₀ - T)^{μ₂}`. -/
noncomputable def expHomogeneousF (T₀ C₁ C₂ μ₁ μ₂ T : ℝ) : ℝ :=
  C₁ * (T₀ - T) ^ μ₁ + C₂ * (T₀ - T) ^ μ₂

/-- Definitional expansion of `expHomogeneousF`. -/
theorem expHomogeneousF_def (T₀ C₁ C₂ μ₁ μ₂ T : ℝ) :
    expHomogeneousF T₀ C₁ C₂ μ₁ μ₂ T = C₁ * (T₀ - T) ^ μ₁ + C₂ * (T₀ - T) ^ μ₂ := by rfl

/-- Evaluation of `expHomogeneousF`. -/
@[simp, grind =]
theorem expHomogeneousF_apply (T₀ C₁ C₂ μ₁ μ₂ T : ℝ) :
    expHomogeneousF T₀ C₁ C₂ μ₁ μ₂ T = C₁ * (T₀ - T) ^ μ₁ + C₂ * (T₀ - T) ^ μ₂ := by rfl

/-- Non-resonant particular power-law solution
`F_p(T) = (κ ρ_σ / (σ (σ - 1) + Γ₁ σ + Γ₀)) (T₀ - T)^σ`
for the `X`-derivative shifted Cauchy--Euler operator `shiftedEulerOpX`. -/
noncomputable def expParticularFX (T₀ κ ρ_σ Γ₁ Γ₀ σ T : ℝ) : ℝ :=
  (κ * ρ_σ / shiftedEulerCharPolyX Γ₁ Γ₀ σ) * (T₀ - T) ^ σ

/-- Definitional expansion of `expParticularFX`. -/
theorem expParticularFX_def (T₀ κ ρ_σ Γ₁ Γ₀ σ T : ℝ) :
    expParticularFX T₀ κ ρ_σ Γ₁ Γ₀ σ T =
      (κ * ρ_σ / shiftedEulerCharPolyX Γ₁ Γ₀ σ) * (T₀ - T) ^ σ := by rfl

/-- Evaluation of `expParticularFX`. -/
@[simp, grind =]
theorem expParticularFX_apply (T₀ κ ρ_σ Γ₁ Γ₀ σ T : ℝ) :
    expParticularFX T₀ κ ρ_σ Γ₁ Γ₀ σ T =
      (κ * ρ_σ / shiftedEulerCharPolyX Γ₁ Γ₀ σ) * (T₀ - T) ^ σ := by rfl

/-- Non-resonant particular power-law solution
`F_p(T) = (κ ρ_σ / (σ (σ - 1) - Γ₁ σ + Γ₀)) (T₀ - T)^σ`
for the literal `T`-derivative shifted Cauchy--Euler operator `shiftedEulerOpT`. -/
noncomputable def expParticularFT (T₀ κ ρ_σ Γ₁ Γ₀ σ T : ℝ) : ℝ :=
  (κ * ρ_σ / shiftedEulerCharPolyT Γ₁ Γ₀ σ) * (T₀ - T) ^ σ

/-- Definitional expansion of `expParticularFT`. -/
theorem expParticularFT_def (T₀ κ ρ_σ Γ₁ Γ₀ σ T : ℝ) :
    expParticularFT T₀ κ ρ_σ Γ₁ Γ₀ σ T =
      (κ * ρ_σ / shiftedEulerCharPolyT Γ₁ Γ₀ σ) * (T₀ - T) ^ σ := by rfl

/-- Evaluation of `expParticularFT`. -/
@[simp, grind =]
theorem expParticularFT_apply (T₀ κ ρ_σ Γ₁ Γ₀ σ T : ℝ) :
    expParticularFT T₀ κ ρ_σ Γ₁ Γ₀ σ T =
      (κ * ρ_σ / shiftedEulerCharPolyT Γ₁ Γ₀ σ) * (T₀ - T) ^ σ := by rfl

/-- Resonant logarithmic mode `F_res(T) = (T₀ - T)^σ ln(T₀ - T) = X^σ ln X` generated when a source
power `X^σ` coincides with a root of the shifted Cauchy--Euler characteristic polynomial. -/
noncomputable def expResonantLogMode (T₀ σ T : ℝ) : ℝ := (T₀ - T) ^ σ * Real.log (T₀ - T)

/-- Definitional expansion of `expResonantLogMode`. -/
theorem expResonantLogMode_def (T₀ σ T : ℝ) :
    expResonantLogMode T₀ σ T = (T₀ - T) ^ σ * Real.log (T₀ - T) := by rfl

/-- Evaluation of `expResonantLogMode`. -/
@[simp, grind =]
theorem expResonantLogMode_apply (T₀ σ T : ℝ) :
    expResonantLogMode T₀ σ T = (T₀ - T) ^ σ * Real.log (T₀ - T) := by rfl

/-- Resonant particular solution `(κ ρ_σ / (2 σ - 1 + Γ₁)) (T₀ - T)^σ ln(T₀ - T)` when `σ` is a
simple characteristic root of `shiftedEulerCharPolyX Γ₁ Γ₀` (`2 σ - 1 + Γ₁ ≠ 0`). -/
noncomputable def expResonantParticularFX (T₀ κ ρ_σ Γ₁ σ T : ℝ) : ℝ :=
  (κ * ρ_σ / (2 * σ - 1 + Γ₁)) * expResonantLogMode T₀ σ T

/-- Definitional expansion of `expResonantParticularFX`. -/
theorem expResonantParticularFX_def (T₀ κ ρ_σ Γ₁ σ T : ℝ) :
    expResonantParticularFX T₀ κ ρ_σ Γ₁ σ T =
      (κ * ρ_σ / (2 * σ - 1 + Γ₁)) * expResonantLogMode T₀ σ T := by rfl

/-- Evaluation of `expResonantParticularFX`. -/
@[simp, grind =]
theorem expResonantParticularFX_apply (T₀ κ ρ_σ Γ₁ σ T : ℝ) :
    expResonantParticularFX T₀ κ ρ_σ Γ₁ σ T =
      (κ * ρ_σ / (2 * σ - 1 + Γ₁)) * expResonantLogMode T₀ σ T := by rfl

/-- First derivative of `expHomogeneousF` for `T < T₀`. -/
theorem hasDerivAt_expHomogeneousF (T₀ C₁ C₂ μ₁ μ₂ : ℝ) {T : ℝ} (hT : T < T₀) :
    HasDerivAt (expHomogeneousF T₀ C₁ C₂ μ₁ μ₂)
      (C₁ * (-μ₁ * (T₀ - T) ^ (μ₁ - 1)) + C₂ * (-μ₂ * (T₀ - T) ^ (μ₂ - 1))) T :=
  ((hasDerivAt_shiftedPowerMode T₀ μ₁ hT).const_mul C₁).add
    ((hasDerivAt_shiftedPowerMode T₀ μ₂ hT).const_mul C₂)

/-- Second derivative of `expHomogeneousF` for `T < T₀`. -/
theorem deriv_deriv_expHomogeneousF (T₀ C₁ C₂ μ₁ μ₂ : ℝ) {T : ℝ} (hT : T < T₀) :
    deriv (deriv (expHomogeneousF T₀ C₁ C₂ μ₁ μ₂)) T =
      C₁ * (μ₁ * (μ₁ - 1) * (T₀ - T) ^ (μ₁ - 2)) +
        C₂ * (μ₂ * (μ₂ - 1) * (T₀ - T) ^ (μ₂ - 2)) := by
  have h1 : HasDerivAt
      (fun x ↦ C₁ * (-μ₁ * shiftedPowerMode T₀ (μ₁ - 1) x) +
        C₂ * (-μ₂ * shiftedPowerMode T₀ (μ₂ - 1) x))
      (C₁ * (-μ₁ * (-(μ₁ - 1) * (T₀ - T) ^ (μ₁ - 1 - 1))) +
        C₂ * (-μ₂ * (-(μ₂ - 1) * (T₀ - T) ^ (μ₂ - 1 - 1)))) T :=
    (((hasDerivAt_shiftedPowerMode T₀ (μ₁ - 1) hT).const_mul (-μ₁)).const_mul C₁).add
      (((hasDerivAt_shiftedPowerMode T₀ (μ₂ - 1) hT).const_mul (-μ₂)).const_mul C₂)
  have hcongr : deriv (expHomogeneousF T₀ C₁ C₂ μ₁ μ₂) =ᶠ[nhds T]
      fun x ↦ C₁ * (-μ₁ * shiftedPowerMode T₀ (μ₁ - 1) x) +
        C₂ * (-μ₂ * shiftedPowerMode T₀ (μ₂ - 1) x) := by
    filter_upwards [gt_mem_nhds hT] with x hx
    exact (hasDerivAt_expHomogeneousF T₀ C₁ C₂ μ₁ μ₂ hx).deriv
  refine (h1.congr_of_eventuallyEq hcongr).deriv.trans ?_
  have hexp1 : μ₁ - 1 - 1 = μ₁ - 2 := by ring
  have hexp2 : μ₂ - 1 - 1 = μ₂ - 2 := by ring
  rw [hexp1, hexp2]
  ring

/-- The homogeneous combination `expHomogeneousF T₀ C₁ C₂ μ₁ μ₂` is annihilated by the
`X`-derivative shifted Cauchy--Euler operator `shiftedEulerOpX` for `T < T₀` whenever `μ₁` and `μ₂`
are roots of `shiftedEulerCharPolyX Γ₁ Γ₀`. -/
theorem shiftedEulerOpX_expHomogeneousF {T₀ Γ₁ Γ₀ C₁ C₂ μ₁ μ₂ T : ℝ}
    (hμ₁ : shiftedEulerCharPolyX Γ₁ Γ₀ μ₁ = 0)
    (hμ₂ : shiftedEulerCharPolyX Γ₁ Γ₀ μ₂ = 0)
    (hT : T < T₀) :
    shiftedEulerOpX T₀ Γ₁ Γ₀ (expHomogeneousF T₀ C₁ C₂ μ₁ μ₂) T = 0 := by
  obtain ⟨hp₁2, hp₁1⟩ := rpow_shifted_collapse μ₁ hT
  obtain ⟨hp₂2, hp₂1⟩ := rpow_shifted_collapse μ₂ hT
  rw [shiftedEulerOpX_def, deriv_deriv_expHomogeneousF T₀ C₁ C₂ μ₁ μ₂ hT,
    (hasDerivAt_expHomogeneousF T₀ C₁ C₂ μ₁ μ₂ hT).deriv, expHomogeneousF_def]
  have hsplit :
      (T₀ - T) ^ 2 *
          (C₁ * (μ₁ * (μ₁ - 1) * (T₀ - T) ^ (μ₁ - 2)) +
            C₂ * (μ₂ * (μ₂ - 1) * (T₀ - T) ^ (μ₂ - 2))) -
        Γ₁ * (T₀ - T) *
          (C₁ * (-μ₁ * (T₀ - T) ^ (μ₁ - 1)) + C₂ * (-μ₂ * (T₀ - T) ^ (μ₂ - 1))) +
        Γ₀ * (C₁ * (T₀ - T) ^ μ₁ + C₂ * (T₀ - T) ^ μ₂) =
      C₁ * μ₁ * (μ₁ - 1) * ((T₀ - T) ^ 2 * (T₀ - T) ^ (μ₁ - 2)) +
        C₁ * Γ₁ * μ₁ * ((T₀ - T) * (T₀ - T) ^ (μ₁ - 1)) + C₁ * Γ₀ * (T₀ - T) ^ μ₁ +
        (C₂ * μ₂ * (μ₂ - 1) * ((T₀ - T) ^ 2 * (T₀ - T) ^ (μ₂ - 2)) +
          C₂ * Γ₁ * μ₂ * ((T₀ - T) * (T₀ - T) ^ (μ₂ - 1)) + C₂ * Γ₀ * (T₀ - T) ^ μ₂) := by
    ring
  rw [hsplit, hp₁2, hp₁1, hp₂2, hp₂1]
  rw [shiftedEulerCharPolyX_def] at hμ₁ hμ₂
  linear_combination C₁ * (T₀ - T) ^ μ₁ * hμ₁ + C₂ * (T₀ - T) ^ μ₂ * hμ₂

/-- The homogeneous combination built from the explicit quadratic-formula roots
`shiftedEulerRootPlusX Γ₁ Γ₀` and `shiftedEulerRootMinusX Γ₁ Γ₀` solves `shiftedEulerOpX` for
all `T < T₀` whenever `(Γ₁ - 1)² - 4 Γ₀ ≥ 0`. -/
theorem shiftedEulerOpX_expHomogeneousF_roots {T₀ Γ₁ Γ₀ C₁ C₂ T : ℝ}
    (hΔ : 0 ≤ (Γ₁ - 1) ^ 2 - 4 * Γ₀) (hT : T < T₀) :
    shiftedEulerOpX T₀ Γ₁ Γ₀
      (expHomogeneousF T₀ C₁ C₂ (shiftedEulerRootPlusX Γ₁ Γ₀)
        (shiftedEulerRootMinusX Γ₁ Γ₀)) T = 0 :=
  shiftedEulerOpX_expHomogeneousF (shiftedEulerCharPolyX_shiftedEulerRootPlusX hΔ)
    (shiftedEulerCharPolyX_shiftedEulerRootMinusX hΔ) hT

/-- The homogeneous combination `expHomogeneousF T₀ C₁ C₂ μ₁ μ₂` is annihilated by the literal
`T`-derivative shifted Cauchy--Euler operator `shiftedEulerOpT` for `T < T₀` whenever `μ₁` and `μ₂`
are roots of `shiftedEulerCharPolyT Γ₁ Γ₀`. -/
theorem shiftedEulerOpT_expHomogeneousF {T₀ Γ₁ Γ₀ C₁ C₂ μ₁ μ₂ T : ℝ}
    (hμ₁ : shiftedEulerCharPolyT Γ₁ Γ₀ μ₁ = 0)
    (hμ₂ : shiftedEulerCharPolyT Γ₁ Γ₀ μ₂ = 0)
    (hT : T < T₀) :
    shiftedEulerOpT T₀ Γ₁ Γ₀ (expHomogeneousF T₀ C₁ C₂ μ₁ μ₂) T = 0 := by
  obtain ⟨hp₁2, hp₁1⟩ := rpow_shifted_collapse μ₁ hT
  obtain ⟨hp₂2, hp₂1⟩ := rpow_shifted_collapse μ₂ hT
  rw [shiftedEulerOpT_def, deriv_deriv_expHomogeneousF T₀ C₁ C₂ μ₁ μ₂ hT,
    (hasDerivAt_expHomogeneousF T₀ C₁ C₂ μ₁ μ₂ hT).deriv, expHomogeneousF_def]
  have hsplit :
      (T₀ - T) ^ 2 *
          (C₁ * (μ₁ * (μ₁ - 1) * (T₀ - T) ^ (μ₁ - 2)) +
            C₂ * (μ₂ * (μ₂ - 1) * (T₀ - T) ^ (μ₂ - 2))) +
        Γ₁ * (T₀ - T) *
          (C₁ * (-μ₁ * (T₀ - T) ^ (μ₁ - 1)) + C₂ * (-μ₂ * (T₀ - T) ^ (μ₂ - 1))) +
        Γ₀ * (C₁ * (T₀ - T) ^ μ₁ + C₂ * (T₀ - T) ^ μ₂) =
      C₁ * μ₁ * (μ₁ - 1) * ((T₀ - T) ^ 2 * (T₀ - T) ^ (μ₁ - 2)) -
        C₁ * Γ₁ * μ₁ * ((T₀ - T) * (T₀ - T) ^ (μ₁ - 1)) + C₁ * Γ₀ * (T₀ - T) ^ μ₁ +
        (C₂ * μ₂ * (μ₂ - 1) * ((T₀ - T) ^ 2 * (T₀ - T) ^ (μ₂ - 2)) -
          C₂ * Γ₁ * μ₂ * ((T₀ - T) * (T₀ - T) ^ (μ₂ - 1)) + C₂ * Γ₀ * (T₀ - T) ^ μ₂) := by
    ring
  rw [hsplit, hp₁2, hp₁1, hp₂2, hp₂1]
  rw [shiftedEulerCharPolyT_def] at hμ₁ hμ₂
  linear_combination C₁ * (T₀ - T) ^ μ₁ * hμ₁ + C₂ * (T₀ - T) ^ μ₂ * hμ₂

/-- Linearity helper for `shiftedEulerOpX` on `expHomogeneousF + c * (T₀ - x)^σ` when `μ₁, μ₂`
are roots of `shiftedEulerCharPolyX Γ₁ Γ₀` and `T < T₀`. -/
theorem shiftedEulerOpX_expHomogeneousF_add_const_mul_rpow {T₀ Γ₁ Γ₀ C₁ C₂ μ₁ μ₂ c σ T : ℝ}
    (hμ₁ : shiftedEulerCharPolyX Γ₁ Γ₀ μ₁ = 0)
    (hμ₂ : shiftedEulerCharPolyX Γ₁ Γ₀ μ₂ = 0)
    (hT : T < T₀) :
    shiftedEulerOpX T₀ Γ₁ Γ₀ (fun x ↦ expHomogeneousF T₀ C₁ C₂ μ₁ μ₂ x + c * (T₀ - x) ^ σ) T =
      c * shiftedEulerCharPolyX Γ₁ Γ₀ σ * (T₀ - T) ^ σ := by
  have hFh_ev : deriv (expHomogeneousF T₀ C₁ C₂ μ₁ μ₂) =ᶠ[nhds T] fun x ↦
      C₁ * (-μ₁ * (T₀ - x) ^ (μ₁ - 1)) + C₂ * (-μ₂ * (T₀ - x) ^ (μ₂ - 1)) := by
    filter_upwards [gt_mem_nhds hT] with x hx
    exact (hasDerivAt_expHomogeneousF T₀ C₁ C₂ μ₁ μ₂ hx).deriv
  have hp_has : ∀ {x : ℝ}, x < T₀ →
      HasDerivAt (fun y ↦ c * (T₀ - y) ^ σ) (c * (-σ * (T₀ - x) ^ (σ - 1))) x := by
    intro x hx
    have hfun : (fun y ↦ c * (T₀ - y) ^ σ) = fun y ↦ c * shiftedPowerMode T₀ σ y := by
      ext y; rw [shiftedPowerMode_apply]
    rw [hfun]
    exact (hasDerivAt_shiftedPowerMode T₀ σ hx).const_mul c
  have hp_ev : deriv (fun x ↦ c * (T₀ - x) ^ σ) =ᶠ[nhds T] fun x ↦
      c * (-σ * (T₀ - x) ^ (σ - 1)) := by
    filter_upwards [gt_mem_nhds hT] with x hx
    exact (hp_has hx).deriv
  have hsum_ev : deriv (fun x ↦ expHomogeneousF T₀ C₁ C₂ μ₁ μ₂ x + c * (T₀ - x) ^ σ) =ᶠ[nhds T]
      fun x ↦ deriv (expHomogeneousF T₀ C₁ C₂ μ₁ μ₂) x + deriv (fun y ↦ c * (T₀ - y) ^ σ) x := by
    filter_upwards [gt_mem_nhds hT] with x hx
    exact deriv_add (hasDerivAt_expHomogeneousF T₀ C₁ C₂ μ₁ μ₂ hx).differentiableAt
      (hp_has hx).differentiableAt
  have hd1 : deriv (fun x ↦ expHomogeneousF T₀ C₁ C₂ μ₁ μ₂ x + c * (T₀ - x) ^ σ) T =
      deriv (expHomogeneousF T₀ C₁ C₂ μ₁ μ₂) T + deriv (fun y ↦ c * (T₀ - y) ^ σ) T :=
    deriv_add (hasDerivAt_expHomogeneousF T₀ C₁ C₂ μ₁ μ₂ hT).differentiableAt
      (hp_has hT).differentiableAt
  have hFh_d2 : DifferentiableAt ℝ (deriv (expHomogeneousF T₀ C₁ C₂ μ₁ μ₂)) T := by
    have h := (hasDerivAt_shiftedPowerMode T₀ (μ₁ - 1) hT).const_mul (-μ₁) |>.const_mul C₁ |>.add
      ((hasDerivAt_shiftedPowerMode T₀ (μ₂ - 1) hT).const_mul (-μ₂) |>.const_mul C₂)
    exact (h.congr_of_eventuallyEq hFh_ev).differentiableAt
  have hp_d2 : DifferentiableAt ℝ (deriv (fun y ↦ c * (T₀ - y) ^ σ)) T := by
    have h := ((hasDerivAt_shiftedPowerMode T₀ (σ - 1) hT).const_mul (-σ)).const_mul c
    exact (h.congr_of_eventuallyEq hp_ev).differentiableAt
  have hd2 : deriv (deriv (fun x ↦ expHomogeneousF T₀ C₁ C₂ μ₁ μ₂ x + c * (T₀ - x) ^ σ)) T =
      deriv (deriv (expHomogeneousF T₀ C₁ C₂ μ₁ μ₂)) T +
        deriv (deriv (fun y ↦ c * (T₀ - y) ^ σ)) T := by
    rw [hsum_ev.deriv_eq]
    exact deriv_add hFh_d2 hp_d2
  have hhom := shiftedEulerOpX_expHomogeneousF (C₁ := C₁) (C₂ := C₂) hμ₁ hμ₂ hT
  have hpart := shiftedEulerOpX_const_mul_shiftedPowerMode T₀ Γ₁ Γ₀ c σ hT
  rw [shiftedEulerOpX_def] at hhom hpart ⊢
  rw [hd2, hd1]
  linarith [hhom, hpart]

/-- Linearity helper for `shiftedEulerOpX` on `expHomogeneousF + c₀ + c₁ * (T₀ - x)^σ` when
`μ₁, μ₂` are roots of `shiftedEulerCharPolyX Γ₁ Γ₀` and `T < T₀`. -/
theorem shiftedEulerOpX_expHomogeneousF_add_const_add_const_mul_rpow
    {T₀ Γ₁ Γ₀ C₁ C₂ μ₁ μ₂ c₀ c₁ σ T : ℝ}
    (hμ₁ : shiftedEulerCharPolyX Γ₁ Γ₀ μ₁ = 0)
    (hμ₂ : shiftedEulerCharPolyX Γ₁ Γ₀ μ₂ = 0)
    (hT : T < T₀) :
    shiftedEulerOpX T₀ Γ₁ Γ₀
        (fun x ↦ expHomogeneousF T₀ C₁ C₂ μ₁ μ₂ x + c₀ + c₁ * (T₀ - x) ^ σ) T =
      Γ₀ * c₀ + c₁ * shiftedEulerCharPolyX Γ₁ Γ₀ σ * (T₀ - T) ^ σ := by
  have hadd_ev :
      deriv (fun x ↦ expHomogeneousF T₀ C₁ C₂ μ₁ μ₂ x + c₀ + c₁ * (T₀ - x) ^ σ) =ᶠ[nhds T]
        deriv (fun x ↦ expHomogeneousF T₀ C₁ C₂ μ₁ μ₂ x + c₁ * (T₀ - x) ^ σ) := by
    filter_upwards [gt_mem_nhds hT] with x hx
    have hfun : (fun y ↦ expHomogeneousF T₀ C₁ C₂ μ₁ μ₂ y + c₀ + c₁ * (T₀ - y) ^ σ) =
        fun y ↦ (expHomogeneousF T₀ C₁ C₂ μ₁ μ₂ y + c₁ * (T₀ - y) ^ σ) + c₀ := by
      ext y; ring
    rw [hfun, deriv_add_const]
  have hd1 :
      deriv (fun x ↦ expHomogeneousF T₀ C₁ C₂ μ₁ μ₂ x + c₀ + c₁ * (T₀ - x) ^ σ) T =
        deriv (fun x ↦ expHomogeneousF T₀ C₁ C₂ μ₁ μ₂ x + c₁ * (T₀ - x) ^ σ) T :=
    hadd_ev.eq_of_nhds
  have hd2 :
      deriv (deriv (fun x ↦ expHomogeneousF T₀ C₁ C₂ μ₁ μ₂ x + c₀ + c₁ * (T₀ - x) ^ σ)) T =
        deriv (deriv (fun x ↦ expHomogeneousF T₀ C₁ C₂ μ₁ μ₂ x + c₁ * (T₀ - x) ^ σ)) T :=
    hadd_ev.deriv_eq
  have hhop := shiftedEulerOpX_expHomogeneousF_add_const_mul_rpow
    (C₁ := C₁) (C₂ := C₂) (c := c₁) (σ := σ) hμ₁ hμ₂ hT
  rw [shiftedEulerOpX_def] at hhop ⊢
  rw [hd2, hd1]
  linarith [hhop]

/-- In the non-resonant regime `shiftedEulerCharPolyX Γ₁ Γ₀ σ ≠ 0`, `expParticularFX` is an exact
particular solution of `shiftedEulerOpX T₀ Γ₁ Γ₀ F T = κ ρ_σ (T₀ - T)^σ` on `T < T₀`. -/
theorem shiftedEulerOpX_expParticularFX {T₀ κ ρ_σ Γ₁ Γ₀ σ T : ℝ}
    (hNR : shiftedEulerCharPolyX Γ₁ Γ₀ σ ≠ 0) (hT : T < T₀) :
    shiftedEulerOpX T₀ Γ₁ Γ₀ (expParticularFX T₀ κ ρ_σ Γ₁ Γ₀ σ) T =
      κ * ρ_σ * (T₀ - T) ^ σ := by
  have h := shiftedEulerOpX_const_mul_shiftedPowerMode T₀ Γ₁ Γ₀
    (κ * ρ_σ / shiftedEulerCharPolyX Γ₁ Γ₀ σ) σ hT
  have hfun : expParticularFX T₀ κ ρ_σ Γ₁ Γ₀ σ =
      fun x ↦ (κ * ρ_σ / shiftedEulerCharPolyX Γ₁ Γ₀ σ) * (T₀ - x) ^ σ := by
    ext x
    rw [expParticularFX_def]
  rw [hfun, h, div_mul_cancel₀ _ hNR]

/-- In the non-resonant regime `shiftedEulerCharPolyT Γ₁ Γ₀ σ ≠ 0`, `expParticularFT` is an exact
particular solution of `shiftedEulerOpT T₀ Γ₁ Γ₀ F T = κ ρ_σ (T₀ - T)^σ` on `T < T₀`. -/
theorem shiftedEulerOpT_expParticularFT {T₀ κ ρ_σ Γ₁ Γ₀ σ T : ℝ}
    (hNR : shiftedEulerCharPolyT Γ₁ Γ₀ σ ≠ 0) (hT : T < T₀) :
    shiftedEulerOpT T₀ Γ₁ Γ₀ (expParticularFT T₀ κ ρ_σ Γ₁ Γ₀ σ) T =
      κ * ρ_σ * (T₀ - T) ^ σ := by
  have h := shiftedEulerOpT_const_mul_shiftedPowerMode T₀ Γ₁ Γ₀
    (κ * ρ_σ / shiftedEulerCharPolyT Γ₁ Γ₀ σ) σ hT
  have hfun : expParticularFT T₀ κ ρ_σ Γ₁ Γ₀ σ =
      fun x ↦ (κ * ρ_σ / shiftedEulerCharPolyT Γ₁ Γ₀ σ) * (T₀ - x) ^ σ := by
    ext x
    rw [expParticularFT_def]
  rw [hfun, h, div_mul_cancel₀ _ hNR]

/-- First derivative of the resonant logarithmic mode `expResonantLogMode T₀ σ` for `T < T₀`:
`F'(T) = -(T₀ - T)^{σ - 1} (σ ln(T₀ - T) + 1)`. -/
theorem hasDerivAt_expResonantLogMode (T₀ σ : ℝ) {T : ℝ} (hT : T < T₀) :
    HasDerivAt (expResonantLogMode T₀ σ)
      (-(T₀ - T) ^ (σ - 1) * (σ * Real.log (T₀ - T) + 1)) T := by
  have hX : 0 < T₀ - T := sub_pos.mpr hT
  have hpow := hasDerivAt_shiftedPowerMode T₀ σ hT
  have hsub : HasDerivAt (fun x : ℝ ↦ T₀ - x) (-1) T := by
    simpa using (hasDerivAt_id T).const_sub T₀
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (T₀ - x)) (-1 / (T₀ - T)) T := hsub.log hX.ne'
  have hmul := hpow.mul hlog
  refine hmul.congr_deriv ?_
  rw [shiftedPowerMode_apply]
  have hsplit : (T₀ - T) ^ σ = (T₀ - T) ^ (σ - 1) * (T₀ - T) := by
    have h1 : (T₀ - T) ^ (σ - 1) * (T₀ - T) = (T₀ - T) ^ (σ - 1) * (T₀ - T) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
    rw [h1, ← Real.rpow_add hX, sub_add_cancel]
  rw [hsplit]
  field_simp [hX.ne']
  ring

/-- Second derivative of the resonant logarithmic mode `expResonantLogMode T₀ σ` for `T < T₀`:
`F''(T) = (T₀ - T)^{σ - 2} (σ (σ - 1) ln(T₀ - T) + 2 σ - 1)`. -/
theorem deriv_deriv_expResonantLogMode (T₀ σ : ℝ) {T : ℝ} (hT : T < T₀) :
    deriv (deriv (expResonantLogMode T₀ σ)) T =
      (T₀ - T) ^ (σ - 2) * (σ * (σ - 1) * Real.log (T₀ - T) + (2 * σ - 1)) := by
  have hX : 0 < T₀ - T := sub_pos.mpr hT
  have hpow : HasDerivAt (fun x : ℝ ↦ -shiftedPowerMode T₀ (σ - 1) x)
      (-(-(σ - 1) * (T₀ - T) ^ (σ - 1 - 1))) T :=
    (hasDerivAt_shiftedPowerMode T₀ (σ - 1) hT).neg
  have hsub : HasDerivAt (fun x : ℝ ↦ T₀ - x) (-1) T := by
    simpa using (hasDerivAt_id T).const_sub T₀
  have hlog : HasDerivAt (fun x : ℝ ↦ σ * Real.log (T₀ - x) + 1)
      (σ * (-1 / (T₀ - T))) T := by
    simpa using ((hsub.log hX.ne').const_mul σ).add_const 1
  have hmul := hpow.mul hlog
  have hcongr : deriv (expResonantLogMode T₀ σ) =ᶠ[nhds T]
      fun x ↦ -shiftedPowerMode T₀ (σ - 1) x * (σ * Real.log (T₀ - x) + 1) := by
    filter_upwards [gt_mem_nhds hT] with x hx
    simpa [shiftedPowerMode_apply] using (hasDerivAt_expResonantLogMode T₀ σ hx).deriv
  refine (hmul.congr_of_eventuallyEq hcongr).deriv.trans ?_
  rw [shiftedPowerMode_apply]
  have hexp : σ - 1 - 1 = σ - 2 := by ring
  have hsplit : (T₀ - T) ^ (σ - 1) = (T₀ - T) ^ (σ - 2) * (T₀ - T) := by
    have h1 : (T₀ - T) ^ (σ - 2) * (T₀ - T) = (T₀ - T) ^ (σ - 2) * (T₀ - T) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
    rw [h1, ← Real.rpow_add hX]
    ring_nf
  rw [hexp, hsplit]
  field_simp [hX.ne']
  ring

/-- When `σ` is a root of the shifted Cauchy--Euler characteristic polynomial
`shiftedEulerCharPolyX Γ₁ Γ₀ σ = 0`, applying `shiftedEulerOpX` to the resonant logarithmic mode
`expResonantLogMode T₀ σ` cancels the `ln(T₀ - T)` terms and produces the pure power source
`(2 σ - 1 + Γ₁) (T₀ - T)^σ`. -/
theorem shiftedEulerOpX_expResonantLogMode {T₀ Γ₁ Γ₀ σ T : ℝ}
    (hR : shiftedEulerCharPolyX Γ₁ Γ₀ σ = 0) (hT : T < T₀) :
    shiftedEulerOpX T₀ Γ₁ Γ₀ (expResonantLogMode T₀ σ) T =
      (2 * σ - 1 + Γ₁) * (T₀ - T) ^ σ := by
  obtain ⟨hp2, hp1⟩ := rpow_shifted_collapse σ hT
  rw [shiftedEulerOpX_def, deriv_deriv_expResonantLogMode T₀ σ hT,
    (hasDerivAt_expResonantLogMode T₀ σ hT).deriv, expResonantLogMode_def]
  have hsplit :
      (T₀ - T) ^ 2 * ((T₀ - T) ^ (σ - 2) * (σ * (σ - 1) * Real.log (T₀ - T) + (2 * σ - 1))) -
        Γ₁ * (T₀ - T) * (-(T₀ - T) ^ (σ - 1) * (σ * Real.log (T₀ - T) + 1)) +
        Γ₀ * ((T₀ - T) ^ σ * Real.log (T₀ - T)) =
      (σ * (σ - 1) * Real.log (T₀ - T) + (2 * σ - 1)) * ((T₀ - T) ^ 2 * (T₀ - T) ^ (σ - 2)) +
        Γ₁ * (σ * Real.log (T₀ - T) + 1) * ((T₀ - T) * (T₀ - T) ^ (σ - 1)) +
        Γ₀ * Real.log (T₀ - T) * (T₀ - T) ^ σ := by
    ring
  rw [hsplit, hp2, hp1]
  rw [shiftedEulerCharPolyX_def] at hR
  linear_combination Real.log (T₀ - T) * (T₀ - T) ^ σ * hR

/-- In the simple resonant case (`shiftedEulerCharPolyX Γ₁ Γ₀ σ = 0` and `2 σ - 1 + Γ₁ ≠ 0`),
`expResonantParticularFX` solves `shiftedEulerOpX T₀ Γ₁ Γ₀ F T = κ ρ_σ (T₀ - T)^σ` for `T < T₀`. -/
theorem shiftedEulerOpX_expResonantParticularFX {T₀ κ ρ_σ Γ₁ Γ₀ σ T : ℝ}
    (hR : shiftedEulerCharPolyX Γ₁ Γ₀ σ = 0) (hS : 2 * σ - 1 + Γ₁ ≠ 0) (hT : T < T₀) :
    shiftedEulerOpX T₀ Γ₁ Γ₀ (expResonantParticularFX T₀ κ ρ_σ Γ₁ σ) T =
      κ * ρ_σ * (T₀ - T) ^ σ := by
  have hfun : expResonantParticularFX T₀ κ ρ_σ Γ₁ σ =
      fun x ↦ (κ * ρ_σ / (2 * σ - 1 + Γ₁)) * expResonantLogMode T₀ σ x := by
    ext x
    rw [expResonantParticularFX_def]
  have hd1 : deriv (fun x ↦ (κ * ρ_σ / (2 * σ - 1 + Γ₁)) * expResonantLogMode T₀ σ x) T =
      (κ * ρ_σ / (2 * σ - 1 + Γ₁)) * deriv (expResonantLogMode T₀ σ) T :=
    deriv_const_mul_field _
  have hd2 : deriv (deriv
      (fun x ↦ (κ * ρ_σ / (2 * σ - 1 + Γ₁)) * expResonantLogMode T₀ σ x)) T =
      (κ * ρ_σ / (2 * σ - 1 + Γ₁)) * deriv (deriv (expResonantLogMode T₀ σ)) T := by
    rw [show deriv (fun x ↦ (κ * ρ_σ / (2 * σ - 1 + Γ₁)) * expResonantLogMode T₀ σ x) =
      fun x ↦ (κ * ρ_σ / (2 * σ - 1 + Γ₁)) * deriv (expResonantLogMode T₀ σ) x from
      funext (fun _ ↦ deriv_const_mul_field _)]
    exact deriv_const_mul_field _
  have hop := shiftedEulerOpX_expResonantLogMode hR hT
  rw [hfun, shiftedEulerOpX_def, hd1, hd2]
  have hscale :
      (T₀ - T) ^ 2 *
          ((κ * ρ_σ / (2 * σ - 1 + Γ₁)) * deriv (deriv (expResonantLogMode T₀ σ)) T) -
        Γ₁ * (T₀ - T) *
          ((κ * ρ_σ / (2 * σ - 1 + Γ₁)) * deriv (expResonantLogMode T₀ σ) T) +
        Γ₀ * ((κ * ρ_σ / (2 * σ - 1 + Γ₁)) * expResonantLogMode T₀ σ T) =
      (κ * ρ_σ / (2 * σ - 1 + Γ₁)) *
        shiftedEulerOpX T₀ Γ₁ Γ₀ (expResonantLogMode T₀ σ) T := by
    rw [shiftedEulerOpX_def]
    ring
  rw [hscale, hop]
  field_simp [hS]

/-- Explicit counterexample showing that for `Γ₁ ≠ 0`, a root
`μ = ((1 - Γ₁) + √((Γ₁ - 1)² - 4 Γ₀)) / 2` of the printed characteristic polynomial
`σ (σ - 1) + Γ₁ σ + Γ₀ = 0` annihilates `shiftedEulerOpX` on `(T₀ - T)^μ` but does not annihilate
the literal `T`-derivative operator `shiftedEulerOpT` because `d/dT (T₀ - T)^μ` carries a minus
sign from `dX/dT = -1`. -/
theorem erratum_shiftedEuler_chain_rule_counterexample :
    ∃ (T₀ Γ₁ Γ₀ μ T : ℝ),
      T < T₀ ∧ Γ₁ ≠ 0 ∧
      μ = ((1 - Γ₁) + Real.sqrt ((Γ₁ - 1) ^ 2 - 4 * Γ₀)) / 2 ∧
      shiftedEulerCharPolyX Γ₁ Γ₀ μ = 0 ∧
      shiftedEulerOpT T₀ Γ₁ Γ₀ (shiftedPowerMode T₀ μ) T ≠ 0 := by
  refine ⟨4, 2, -2, 1, 2, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · have hsqrt : Real.sqrt (((2 : ℝ) - 1) ^ 2 - 4 * (-2)) = 3 := by
      have h9 : ((2 : ℝ) - 1) ^ 2 - 4 * (-2) = 3 ^ 2 := by norm_num
      rw [h9, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num
  · simp
  · have hT : (2 : ℝ) < 4 := by norm_num
    have hfun : shiftedPowerMode 4 1 = fun x ↦ (1 : ℝ) * (4 - x) ^ (1 : ℝ) := by
      ext x
      simp
    rw [hfun, shiftedEulerOpT_const_mul_shiftedPowerMode 4 2 (-2) 1 1 hT]
    norm_num

end Papers.arxiv_2607_08343
