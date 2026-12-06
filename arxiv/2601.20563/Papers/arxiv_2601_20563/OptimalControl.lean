module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Kumar, "Sustainable and Optimal
   Harvesting in a Seasonally Harvested Fishery with a Marine Protected Area: A Two-Patch Model
   with Bang-Bang and Singular Control", arXiv:2601.20563, https://arxiv.org/abs/2601.20563.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Pontryagin Maximum Principle, Lie Brackets, Singular Control, and GLC Optimality

This module formalizes the bioeconomic optimal control problem of Dinesh Kumar, *Sustainable and
Optimal Harvesting in a Seasonally Harvested Fishery with a Marine Protected Area: A Two-Patch
Model with Bang-Bang and Singular Control* (`arXiv:2601.20563`, Sections 4 and 6).

## Main declarations

- `discountedRevenueTerm`, `summable_discountedRevenue`: convergence of the infinite-horizon
  annually discounted revenue series `∑' k, (1 - δ)^(k + 1) * I(k + 1)` for `0 < δ < 1`.
- `driftField`, `controlField`, `adjointField`, `fisheryHamiltonian`, `switchingFunction`:
  control-affine two-patch vector fields `f`, `g`, coordinate/adjoint costate dynamics, normal
  Pontryagin Hamiltonian built on `Dynamics.pontryaginHamiltonian`, and switching function
  `Φ(x, p) = -C + (P - p₁) q x₁`.
- `bangBang_maximizes_hamiltonian`, `fisheryHamiltonian_hasDerivAt`: pointwise Hamiltonian
  maximization over `[Emin, Emax]` giving bang-bang controls `Emax` (`Φ > 0`) and `Emin` (`Φ < 0`)
  and conservation of the Hamiltonian along bang-bang and singular arcs.
- `proposition1_generalized_derivative`, `switchingFunction_hasDerivAt`,
  `switchingFirstDeriv_hasDerivAt`: Proposition 1 of Section 4 expressing `d/dt Ψ(t)` via
  `VectorField.lieBracket`, yielding `d/dt Φ = Φ₁` and `d/dt Φ₁ = Φ₂`.
- `lieBracket_drift_control`, `lieBracket_drift_lieBracket`, `lieBracket_control_lieBracket`:
  explicit Lie brackets `[f, g]`, `[f, [f, g]]`, and `[g, [f, g]]`.
- `singularControlCoeff_on_singular_arc`, `glc_condition_strict`: verification that the
  `E`-coefficient in `Φ''(t)` along a singular arc equals `2 C q m (1 - R) (x₂ / x₁) > 0`,
  satisfying the strict first-order Generalized Legendre–Clebsch (GLC) condition
  `(-1)¹ ∂/∂E d²/dt² ∂H/∂E < 0`.
- `singularControl`, `singularControl_iff_secondDeriv_zero`, `compositeOptimalControl`,
  `compositeOptimalControl_mem_Icc`: exact state-feedback formula for `E^{sing}(x₁, x₂)` along
  `Φ = Φ' = Φ'' = 0` and composite bang–singular–bang control law.

## Source correspondence

- Infinite-horizon discounted sum (Section 4.1, lines 376–385): `discountedRevenueTerm`,
  `summable_discountedRevenue`.
- Hamiltonian, adjoint system, switching function, and bang-bang law (Section 4.2, lines
  439–484): `driftField`, `controlField`,
  `adjointField`, `adjointField_eq_neg_sub_adjoint`, `fisheryHamiltonian`, `switchingFunction`,
  `fisheryHamiltonian_eq_add_mul_switching`, `fisheryHamiltonian_hasDerivAt`,
  `bangBang_maximizes_hamiltonian`.
- Proposition 1 and switching derivatives (Section 4.2, lines 496–523):
  `proposition1_generalized_derivative`, `switchingFunction_hasDerivAt`,
  `switchingFirstDeriv_hasDerivAt`.
- Lie brackets, GLC verification, singular control, and composite control (Section 4.2,
  lines 524–595, and Section 6, line 650): `lieBracket_drift_control`,
  `lieBracket_drift_lieBracket`, `lieBracket_control_lieBracket`,
  `singularControlCoeff_on_singular_arc`, `glc_condition_strict`, `singularControl`,
  `singularControl_iff_secondDeriv_zero`, `compositeOptimalControl`.

## Formalization Notes

See `Papers/arxiv_2601_20563/Errata.lean` and `README.md#formalization-notes` for the sign and
simplification discrepancy in the algebraic simplification of `⟨(Pq, 0), (Df)f⟩ + ⟨p, [f, [f, g]]⟩`
and `E^{sing}` in Section 4 (lines 579, 583–585) and Section 6 (line 650, Table 3).
-/

@[expose] public section

open MeasureTheory Set

namespace Papers.arxiv_2601_20563

/-! ### Infinite-horizon annually discounted revenue series -/

/-- The `(k + 1)`-st discounted annual profit term `(1 - δ)^(k + 1) * I(k + 1)` from
Section 4.1 (line 377). -/
def discountedRevenueTerm (δ : ℝ) (I : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 - δ) ^ (k + 1) * I (k + 1)

/-- Convergence of the infinite-horizon discounted revenue series (`line 384`): for discount rate
`0 < δ < 1` and uniformly bounded seasonal profits `|I k| ≤ M`, `discountedRevenueTerm δ I` is
summable. -/
theorem summable_discountedRevenue {δ M : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {I : ℕ → ℝ} (hM : ∀ k : ℕ, |I k| ≤ M) :
    Summable (discountedRevenueTerm δ I) := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (I 0)) (hM 0)
  have h1δ_nonneg : 0 ≤ 1 - δ := by linarith
  have h1δ_lt : 1 - δ < 1 := by linarith
  have hgeom : Summable (fun k : ℕ ↦ ((1 - δ) * M) * (1 - δ) ^ k) :=
    (summable_geometric_of_lt_one h1δ_nonneg h1δ_lt).mul_left ((1 - δ) * M)
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  rw [Real.norm_eq_abs, discountedRevenueTerm, abs_mul, abs_pow, abs_of_nonneg h1δ_nonneg]
  have hk : (1 - δ) ^ (k + 1) * |I (k + 1)| ≤ (1 - δ) ^ (k + 1) * M :=
    mul_le_mul_of_nonneg_left (hM (k + 1)) (pow_nonneg h1δ_nonneg (k + 1))
  calc
    (1 - δ) ^ (k + 1) * |I (k + 1)| ≤ (1 - δ) ^ (k + 1) * M := hk
    _ = (1 - δ) * M * (1 - δ) ^ k := by ring

/-! ### Control-affine two-patch vector fields, Pontryagin Hamiltonian, and switching function -/

/-- Drift vector field `f(x₁, x₂) = (-c x₁ + m((1 - R) x₂ - R x₁), -c x₂ + m(R x₁ - (1 - R) x₂))`
of the two-patch bioeconomic system (`line 446`). -/
noncomputable def driftField (c m R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-c * x 0 + m * ((1 - R) * x 1 - R * x 0),
    -c * x 1 + m * (R * x 0 - (1 - R) * x 1)]

/-- Component `0` of `driftField`. -/
@[simp, grind =]
theorem driftField_apply_0 (c m R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    driftField c m R x 0 = -c * x 0 + m * ((1 - R) * x 1 - R * x 0) := rfl

/-- Component `1` of `driftField`. -/
@[simp, grind =]
theorem driftField_apply_1 (c m R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    driftField c m R x 1 = -c * x 1 + m * (R * x 0 - (1 - R) * x 1) := rfl

/-- Control vector field `g(x₁, x₂) = (-q x₁, 0)` of the two-patch system (`line 446`). -/
noncomputable def controlField (q : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-q * x 0, 0]

/-- Component `0` of `controlField`. -/
@[simp, grind =]
theorem controlField_apply_0 (q : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    controlField q x 0 = -q * x 0 := rfl

/-- Component `1` of `controlField`. -/
@[simp, grind =]
theorem controlField_apply_1 (q : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    controlField q x 1 = 0 := rfl

/-- Instantaneous net revenue rate `L(x, E) = (P q x₁ - C) E` (`line 380`). -/
def profitRate (P q C : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (E : ℝ) : ℝ :=
  (P * q * x 0 - C) * E

/-- Normal Pontryagin Hamiltonian (`line 439`) defined via `Dynamics.pontryaginHamiltonian`:
`H(t, x, p, E) = (P q x₁ - C) E + ⟨p, f(x) + E • g(x)⟩`. -/
noncomputable def fisheryHamiltonian (P q C c m R : ℝ)
    (t : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) (E : ℝ) : ℝ :=
  Dynamics.pontryaginHamiltonian
    (fun _ y u ↦ driftField c m R y + u • controlField q y)
    (fun _ y u ↦ profitRate P q C y u) t x p E

/-- Switching function `Φ(x, p) = -C + (P - p₁) q x₁` (`line 479`). -/
def switchingFunction (P q C : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -C + (P - p 0) * q * x 0

/-- Unfolding definition of `switchingFunction`. -/
theorem switchingFunction_def (P q C : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) :
    switchingFunction P q C x p = -C + (P - p 0) * q * x 0 := rfl

/-- Control-affine decomposition `H = ⟨p, f(x)⟩ + E * Φ(x, p)` (`line 481`). -/
theorem fisheryHamiltonian_eq_add_mul_switching (P q C c m R : ℝ)
    (t : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) (E : ℝ) :
    fisheryHamiltonian P q C c m R t x p E =
      inner ℝ p (driftField c m R x) + E * switchingFunction P q C x p := by
  simp [fisheryHamiltonian, Dynamics.pontryaginHamiltonian_apply, profitRate,
    switchingFunction, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- Bang-bang optimality (`\label{optimal_HamiltonianCondition}`, lines 481–484): for
`Emin ≤ Emax`, maximizing `fisheryHamiltonian` over `E ∈ [Emin, Emax]` selects `Emax` when
`Φ > 0` and `Emin` when `Φ < 0`. -/
theorem bangBang_maximizes_hamiltonian {P q C c m R Emin Emax : ℝ}
    (t : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) :
    (0 < switchingFunction P q C x p →
      ∀ E ∈ Set.Icc Emin Emax,
        fisheryHamiltonian P q C c m R t x p E ≤ fisheryHamiltonian P q C c m R t x p Emax) ∧
    (switchingFunction P q C x p < 0 →
      ∀ E ∈ Set.Icc Emin Emax,
        fisheryHamiltonian P q C c m R t x p E ≤ fisheryHamiltonian P q C c m R t x p Emin) := by
  refine ⟨fun hpos E hE ↦ ?_, fun hneg E hE ↦ ?_⟩
  · rw [fisheryHamiltonian_eq_add_mul_switching, fisheryHamiltonian_eq_add_mul_switching]
    linarith [mul_le_mul_of_nonneg_right hE.2 hpos.le]
  · rw [fisheryHamiltonian_eq_add_mul_switching, fisheryHamiltonian_eq_add_mul_switching]
    have h1 : (Emax - Emin) * switchingFunction P q C x p ≤ 0 := by nlinarith [hE.1, hE.2]
    nlinarith [hE.1]

/-! ### Proposition 1: Time derivative of generalized Hamiltonian brackets -/

/-- Marginal price covector `(P * q, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def priceCovector (P q : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![P * q, 0]

/-- Component `0` of `priceCovector`. -/
@[simp, grind =]
theorem priceCovector_apply_0 (P q : ℝ) : priceCovector P q 0 = P * q := rfl

/-- Component `1` of `priceCovector`. -/
@[simp, grind =]
theorem priceCovector_apply_1 (P q : ℝ) : priceCovector P q 1 = 0 := rfl

/-- **Proposition 1** (`Section 4.2`, lines 496–514): along state trajectory
`x'(t) = (f + E • g)(x(t))` and adjoint trajectory
`p'(t) = -E • (P q, 0) - (D(f + E • g)(x(t)))* p(t)`, the scalar function
`Ψ(t) = ⟨(P q, 0), h(x(t))⟩ + ⟨p(t), k(x(t))⟩` for differentiable vector fields `h, k` has
derivative `⟨(P q, 0), (Dh(x(t)))(f(x(t)) + E • g(x(t))) - E • k(x(t))⟩ +
⟨p(t), [f + E • g, k](x(t))⟩`, where `[u, v] = VectorField.lieBracket ℝ u v`. -/
theorem proposition1_generalized_derivative
    {f g h k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x p : ℝ → EuclideanSpace ℝ (Fin 2)} {P q E t : ℝ}
    (hx : HasDerivAt x (f (x t) + E • g (x t)) t)
    (hp : HasDerivAt p (-E • priceCovector P q -
      (fderiv ℝ (fun y ↦ f y + E • g y) (x t)).adjoint (p t)) t)
    (hh : DifferentiableAt ℝ h (x t))
    (hk : DifferentiableAt ℝ k (x t)) :
    HasDerivAt (fun s ↦ inner ℝ (priceCovector P q) (h (x s)) + inner ℝ (p s) (k (x s)))
      (inner ℝ (priceCovector P q)
          (fderiv ℝ h (x t) (f (x t) + E • g (x t)) - E • k (x t)) +
        inner ℝ (p t) (VectorField.lieBracket ℝ (fun y ↦ f y + E • g y) k (x t))) t := by
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ f y + E • g y
  have hhx : HasDerivAt (fun s ↦ h (x s)) (fderiv ℝ h (x t) (F (x t))) t :=
    hh.hasFDerivAt.comp_hasDerivAt t hx
  have hkx : HasDerivAt (fun s ↦ k (x s)) (fderiv ℝ k (x t) (F (x t))) t :=
    hk.hasFDerivAt.comp_hasDerivAt t hx
  have hterm1 : HasDerivAt (fun s ↦ inner ℝ (priceCovector P q) (h (x s)))
      (inner ℝ (priceCovector P q) (fderiv ℝ h (x t) (F (x t)))) t := by
    convert HasDerivAt.inner ℝ (hasDerivAt_const t (priceCovector P q)) hhx using 1
    rw [inner_zero_left, add_zero]
  have hterm2 : HasDerivAt (fun s ↦ inner ℝ (p s) (k (x s)))
      (inner ℝ (-E • priceCovector P q - (fderiv ℝ F (x t)).adjoint (p t)) (k (x t)) +
        inner ℝ (p t) (fderiv ℝ k (x t) (F (x t)))) t := by
    convert HasDerivAt.inner ℝ hp hkx using 1
    rw [add_comm]
  convert hterm1.add hterm2 using 1
  rw [inner_sub_right, inner_smul_right, inner_sub_left, neg_smul, inner_neg_left,
    inner_smul_left, RCLike.conj_to_real, ContinuousLinearMap.adjoint_inner_left,
    VectorField.lieBracket, inner_sub_right]
  ring

/-! ### Explicit Lie brackets `[f, g]`, `[f, [f, g]]`, and `[g, [f, g]]` -/

/-- Continuous linear map realizing `driftField c m R`. -/
noncomputable def driftCLM (c m R : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := driftField c m R
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;>
          simp [driftField] <;>
          ring
      map_smul' := fun a x ↦ by
        ext i
        fin_cases i <;>
          simp [driftField, smul_eq_mul] <;>
          ring }

/-- `driftCLM c m R x = driftField c m R x` for all `x`. -/
theorem driftCLM_apply (c m R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    driftCLM c m R x = driftField c m R x := rfl

/-- Continuous linear map realizing `controlField q`. -/
noncomputable def controlCLM (q : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := controlField q
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;>
          simp [controlField];
          ring
      map_smul' := fun a x ↦ by
        ext i
        fin_cases i <;>
          simp [controlField, smul_eq_mul];
          ring }

/-- `controlCLM q x = controlField q x` for all `x`. -/
theorem controlCLM_apply (q : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    controlCLM q x = controlField q x := rfl

/-- Coordinate adjoint vector field `-∂H/∂x` (`Section 4.2`, lines 451–453):
`p₁' = -(P q E + p₁ (-c - q E - m R) + p₂ m R)` and
`p₂' = -(p₁ m (1 - R) + p₂ (-c - m (1 - R)))`. -/
noncomputable def adjointField (P q c m R E : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(P * q * E + p 0 * (-c - q * E - m * R) + p 1 * (m * R)),
    -(p 0 * (m * (1 - R)) + p 1 * (-c - m * (1 - R)))]

/-- Component `0` of `adjointField`. -/
@[simp, grind =]
theorem adjointField_apply_0 (P q c m R E : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    adjointField P q c m R E p 0 =
      -(P * q * E + p 0 * (-c - q * E - m * R) + p 1 * (m * R)) := rfl

/-- Component `1` of `adjointField`. -/
@[simp, grind =]
theorem adjointField_apply_1 (P q c m R E : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    adjointField P q c m R E p 1 =
      -(p 0 * (m * (1 - R)) + p 1 * (-c - m * (1 - R))) := rfl

/-- Coordinate-free adjoint vector identity (`line 457`):
`adjointField P q c m R E p = -E • priceCovector P q - (D(f + E • g)(x))* p`. -/
theorem adjointField_eq_neg_sub_adjoint (P q c m R E : ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) :
    adjointField P q c m R E p =
      -E • priceCovector P q -
        (fderiv ℝ (fun y ↦ driftField c m R y + E • controlField q y) x).adjoint p := by
  have hlin : (fun y ↦ driftField c m R y + E • controlField q y) =
      ⇑(driftCLM c m R + E • controlCLM q) := by
    ext y
    simp only [add_apply, smul_apply, driftCLM_apply, controlCLM_apply]
  rw [hlin, ContinuousLinearMap.fderiv]
  have h0 : ((driftCLM c m R + E • controlCLM q).adjoint p) 0 =
      inner ℝ ((driftCLM c m R + E • controlCLM q).adjoint p) (WithLp.toLp 2 ![1, 0]) := by
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  have h1 : ((driftCLM c m R + E • controlCLM q).adjoint p) 1 =
      inner ℝ ((driftCLM c m R + E • controlCLM q).adjoint p) (WithLp.toLp 2 ![0, 1]) := by
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  rw [ContinuousLinearMap.adjoint_inner_left] at h0 h1
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, adjointField_apply_0, priceCovector_apply_0, h0]
    simp [driftCLM_apply, controlCLM_apply, driftField, controlField, PiLp.inner_apply,
      Fin.sum_univ_two]
    ring
  · simp only [Fin.mk_one, Fin.isValue, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, adjointField_apply_1, priceCovector_apply_1, h1]
    simp [driftCLM_apply, controlCLM_apply, driftField, controlField, PiLp.inner_apply,
      Fin.sum_univ_two]
    ring

/-- State-variation identity for `fisheryHamiltonian`: for any states `x, y`,
`H(t, y, p, E) - H(t, x, p, E) = ⟨adjointField P q c m R E p, x - y⟩`, confirming
`adjointField = -∂H/∂x` (`lines 451–453`). -/
theorem fisheryHamiltonian_sub_state (P q C c m R t E : ℝ)
    (x y p : EuclideanSpace ℝ (Fin 2)) :
    fisheryHamiltonian P q C c m R t y p E - fisheryHamiltonian P q C c m R t x p E =
      inner ℝ (adjointField P q c m R E p) (x - y) := by
  simp only [fisheryHamiltonian, Dynamics.pontryaginHamiltonian_apply, profitRate,
    PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real,
    WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, driftField_apply_0, driftField_apply_1, controlField_apply_0,
    controlField_apply_1, adjointField_apply_0, adjointField_apply_1]
  ring

/-- First Lie bracket `[f, g](x) = (-q m (1 - R) x₂, q m R x₁)` (`line 536`). -/
theorem lieBracket_drift_control (c m q R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    VectorField.lieBracket ℝ (driftField c m R) (controlField q) x =
      WithLp.toLp 2 ![-q * m * (1 - R) * x 1, q * m * R * x 0] := by
  have hf : driftField c m R = ⇑(driftCLM c m R) := funext fun y ↦ (driftCLM_apply c m R y).symm
  have hg : controlField q = ⇑(controlCLM q) := funext fun y ↦ (controlCLM_apply q y).symm
  rw [VectorField.lieBracket, hf, hg, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
  ext i
  fin_cases i <;>
    simp [driftCLM_apply, controlCLM_apply, driftField, controlField] <;>
    ring

/-- Continuous linear map realizing `[f, g]`. -/
noncomputable def fgBracketCLM (m q R : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![-q * m * (1 - R) * x 1, q * m * R * x 0]
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;>
          simp <;>
          ring
      map_smul' := fun a x ↦ by
        ext i
        fin_cases i <;>
          simp [smul_eq_mul] <;>
          ring }

/-- `fgBracketCLM m q R x = VectorField.lieBracket ℝ (driftField c m R) (controlField q) x`. -/
theorem fgBracketCLM_apply (c m q R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fgBracketCLM m q R x = VectorField.lieBracket ℝ (driftField c m R) (controlField q) x := by
  rw [lieBracket_drift_control]
  rfl

/-- Nested Lie bracket `[f, [f, g]](x)` (`lines 549–550`). -/
theorem lieBracket_drift_lieBracket (c m q R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    VectorField.lieBracket ℝ (driftField c m R)
        (VectorField.lieBracket ℝ (driftField c m R) (controlField q)) x =
      WithLp.toLp 2 ![-2 * m ^ 2 * q * R * (1 - R) * x 0 +
          q * m ^ 2 * (1 - R) ^ 2 * x 1 - q * m ^ 2 * R * (1 - R) * x 1,
        2 * m ^ 2 * q * R * (1 - R) * x 1 -
          q * m ^ 2 * R ^ 2 * x 0 + q * m ^ 2 * R * (1 - R) * x 0] := by
  have hf : driftField c m R = ⇑(driftCLM c m R) := funext fun y ↦ (driftCLM_apply c m R y).symm
  have hfg : VectorField.lieBracket ℝ (driftField c m R) (controlField q) = ⇑(fgBracketCLM m q R) :=
    funext fun y ↦ (fgBracketCLM_apply c m q R y).symm
  rw [VectorField.lieBracket, hfg, hf, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
  ext i
  fin_cases i <;>
    simp [driftCLM_apply, fgBracketCLM, driftField] <;>
    ring

/-- Nested Lie bracket `[g, [f, g]](x) = (-q² m (1 - R) x₂, -q² m R x₁)` (`line 553`). -/
theorem lieBracket_control_lieBracket (c m q R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    VectorField.lieBracket ℝ (controlField q)
        (VectorField.lieBracket ℝ (driftField c m R) (controlField q)) x =
      WithLp.toLp 2 ![-q ^ 2 * m * (1 - R) * x 1, -q ^ 2 * m * R * x 0] := by
  have hg : controlField q = ⇑(controlCLM q) := funext fun y ↦ (controlCLM_apply q y).symm
  have hfg : VectorField.lieBracket ℝ (driftField c m R) (controlField q) = ⇑(fgBracketCLM m q R) :=
    funext fun y ↦ (fgBracketCLM_apply c m q R y).symm
  rw [VectorField.lieBracket, hfg, hg, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
  ext i
  fin_cases i <;>
    simp [controlCLM_apply, fgBracketCLM, controlField] <;>
    ring

/-- Directional term `⟨(P q, 0), (Df)(x) f(x)⟩` (`line 559`). -/
theorem inner_priceCovector_fderiv_drift_drift (P c m q R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (priceCovector P q) (fderiv ℝ (driftField c m R) x (driftField c m R x)) =
      P * q * (c ^ 2 * x 0 - 2 * c * m * (1 - R) * x 1 + 2 * c * m * R * x 0 -
        m ^ 2 * R * (1 - R) * x 1 - m ^ 2 * (1 - R) ^ 2 * x 1 + m ^ 2 * R * x 0) := by
  have hf : driftField c m R = ⇑(driftCLM c m R) := funext fun y ↦ (driftCLM_apply c m R y).symm
  rw [hf, ContinuousLinearMap.fderiv]
  simp [priceCovector, driftCLM_apply, driftField, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- Directional term `⟨(P q, 0), (Df)(x) g(x)⟩ = P q² (c + m R) x₁` (`line 561`). -/
theorem inner_priceCovector_fderiv_drift_control (P c m q R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (priceCovector P q) (fderiv ℝ (driftField c m R) x (controlField q x)) =
      P * q ^ 2 * (c + m * R) * x 0 := by
  have hf : driftField c m R = ⇑(driftCLM c m R) := funext fun y ↦ (driftCLM_apply c m R y).symm
  rw [hf, ContinuousLinearMap.fderiv]
  simp [priceCovector, driftCLM_apply, driftField, controlField, PiLp.inner_apply,
    Fin.sum_univ_two]
  ring

/-! ### Singular arc derivatives, Generalized Legendre–Clebsch condition, and singular control -/

/-- First Lie-bracket derivative of the switching function (`line 515`):
`Φ₁(x, p) = ⟨(P q, 0), f(x)⟩ + ⟨p, [f, g](x)⟩ = -P q c x₁ + (P - p₁) q m (1 - R) x₂ -
(P - p₂) q m R x₁`. -/
noncomputable def switchingFirstDeriv (P q c m R : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  inner ℝ (priceCovector P q) (driftField c m R x) +
    inner ℝ p (VectorField.lieBracket ℝ (driftField c m R) (controlField q) x)

/-- Expanded coordinate formula for `switchingFirstDeriv`. -/
theorem switchingFirstDeriv_eq (P q c m R : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) :
    switchingFirstDeriv P q c m R x p =
      -P * q * c * x 0 + (P - p 0) * q * m * (1 - R) * x 1 -
        (P - p 1) * q * m * R * x 0 := by
  rw [switchingFirstDeriv, lieBracket_drift_control]
  simp [priceCovector, driftField, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- Coefficient of control `E` in `Φ''(t)` (`line 520` and `line 565`):
`⟨p, [g, [f, g]](x)⟩ - ⟨(P q, 0), [f, g](x)⟩ + ⟨(P q, 0), (Df)(x) g(x)⟩`. -/
noncomputable def singularControlCoeff (P q c m R : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  inner ℝ p (VectorField.lieBracket ℝ (controlField q)
      (VectorField.lieBracket ℝ (driftField c m R) (controlField q)) x) -
    inner ℝ (priceCovector P q) (VectorField.lieBracket ℝ (driftField c m R) (controlField q) x) +
    inner ℝ (priceCovector P q) (fderiv ℝ (driftField c m R) x (controlField q x))

/-- Unsimplified coordinate expansion of `singularControlCoeff` (`line 565`). -/
theorem singularControlCoeff_eq_expanded (P q c m R : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) :
    singularControlCoeff P q c m R x p =
      (P - p 0) * m * q ^ 2 * (1 - R) * x 1 +
        (P - p 1) * m * q ^ 2 * R * x 0 + P * c * q ^ 2 * x 0 := by
  rw [singularControlCoeff, lieBracket_control_lieBracket, lieBracket_drift_control,
    inner_priceCovector_fderiv_drift_control]
  simp [priceCovector, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- Along a singular arc (`Φ = 0` and `Φ₁ = 0`) with `x₁ ≠ 0`, `singularControlCoeff` simplifies
to `2 C q m (1 - R) (x₂ / x₁)` (`line 568`). -/
theorem singularControlCoeff_on_singular_arc {P q C c m R : ℝ}
    {x p : EuclideanSpace ℝ (Fin 2)} (hx0 : x 0 ≠ 0)
    (hPhi : switchingFunction P q C x p = 0)
    (hPhi1 : switchingFirstDeriv P q c m R x p = 0) :
    singularControlCoeff P q c m R x p = 2 * C * q * m * (1 - R) * (x 1 / x 0) := by
  rw [switchingFunction_def] at hPhi
  rw [switchingFirstDeriv_eq] at hPhi1
  rw [singularControlCoeff_eq_expanded]
  have h1 : (P - p 0) * q * x 0 = C := by linarith
  have h2 : (P - p 1) * q * m * R * x 0 =
      -P * q * c * x 0 + (P - p 0) * q * m * (1 - R) * x 1 := by linarith
  have hcoeff : (P - p 0) * m * q ^ 2 * (1 - R) * x 1 +
      (P - p 1) * m * q ^ 2 * R * x 0 + P * c * q ^ 2 * x 0 =
      q * ((P - p 0) * q) * m * (1 - R) * x 1 +
        q * ((P - p 1) * q * m * R * x 0) + P * c * q ^ 2 * x 0 := by ring
  rw [hcoeff, h2]
  have hlin : q * ((P - p 0) * q) * m * (1 - R) * x 1 +
      q * (-P * q * c * x 0 + (P - p 0) * q * m * (1 - R) * x 1) + P * c * q ^ 2 * x 0 =
      2 * ((P - p 0) * q * x 0) * q * m * (1 - R) * (x 1 / x 0) := by
    field_simp [hx0]
    ring
  rw [hlin, h1]

/-- **Strict Generalized Legendre–Clebsch (GLC) condition** (`Section 4.2`, lines 569–574):
for `k = 1`, `(-1)^1 * ∂/∂E (d²/dt² ∂H/∂E) = -singularControlCoeff = -2 C q m (1 - R) (x₂ / x₁) < 0`
whenever `C, q, m, x₁, x₂ > 0` and `R < 1`, confirming that singular arcs are of order 1 and
locally maximize the objective. -/
theorem glc_condition_strict {P q C c m R : ℝ}
    {x p : EuclideanSpace ℝ (Fin 2)} (hC : 0 < C) (hq : 0 < q) (hm : 0 < m)
    (hR1 : R < 1) (hx0 : 0 < x 0) (hx1 : 0 < x 1)
    (hPhi : switchingFunction P q C x p = 0)
    (hPhi1 : switchingFirstDeriv P q c m R x p = 0) :
    -(singularControlCoeff P q c m R x p) < 0 := by
  rw [singularControlCoeff_on_singular_arc hx0.ne' hPhi hPhi1]
  have h1R : 0 < 1 - R := sub_pos.mpr hR1
  have hxdiv : 0 < x 1 / x 0 := div_pos hx1 hx0
  exact neg_lt_zero.mpr (by positivity)

/-- Control-independent numerator term `⟨(P q, 0), (Df)(x) f(x)⟩ + ⟨p, [f, [f, g]](x)⟩` in
`Φ''(t)` (`line 522`). -/
noncomputable def singularControlNum (P q c m R : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  inner ℝ (priceCovector P q) (fderiv ℝ (driftField c m R) x (driftField c m R x)) +
    inner ℝ p (VectorField.lieBracket ℝ (driftField c m R)
      (VectorField.lieBracket ℝ (driftField c m R) (controlField q)) x)

/-- Exact identity for `singularControlNum` along a singular arc (`Φ = 0` and `Φ₁ = 0`) when
`x₁ ≠ 0`, `q ≠ 0`, `m ≠ 0`, `R ≠ 0`:
`singularControlNum = P q c (c + m) x₁ + 2 C m² R (1 - R) -
2 C m² (1 - R) (1 - 2 R) (x₂ / x₁) - 2 C m² (1 - R)² (x₂ / x₁)²`. -/
theorem singularControlNum_on_singular_arc {P q C c m R : ℝ}
    {x p : EuclideanSpace ℝ (Fin 2)} (hx0 : x 0 ≠ 0) (hq : q ≠ 0) (hm : m ≠ 0) (hR : R ≠ 0)
    (hPhi : switchingFunction P q C x p = 0)
    (hPhi1 : switchingFirstDeriv P q c m R x p = 0) :
    singularControlNum P q c m R x p =
      P * q * c * (c + m) * x 0 + 2 * C * m ^ 2 * R * (1 - R) -
        2 * C * m ^ 2 * (1 - R) * (1 - 2 * R) * (x 1 / x 0) -
        2 * C * m ^ 2 * (1 - R) ^ 2 * (x 1 / x 0) ^ 2 := by
  rw [switchingFunction_def] at hPhi
  rw [switchingFirstDeriv_eq] at hPhi1
  rw [singularControlNum, inner_priceCovector_fderiv_drift_drift, lieBracket_drift_lieBracket]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hp0 : p 0 = P - C / (q * x 0) := by
    have h1 : (P - p 0) * q * x 0 = C := by linarith
    field_simp [hq, hx0]
    linarith
  have hp1 : p 1 = P + P * c / (m * R) - C * (1 - R) * x 1 / (q * R * x 0 ^ 2) := by
    have h1 : (P - p 0) * q * x 0 = C := by linarith
    have h2 : (P - p 1) * q * m * R * x 0 ^ 2 =
        -P * q * c * x 0 ^ 2 + C * m * (1 - R) * x 1 := by
      have h2' : (P - p 1) * q * m * R * x 0 =
          -P * q * c * x 0 + (P - p 0) * q * m * (1 - R) * x 1 := by linarith
      calc
        (P - p 1) * q * m * R * x 0 ^ 2 = ((P - p 1) * q * m * R * x 0) * x 0 := by ring
        _ = (-P * q * c * x 0 + (P - p 0) * q * m * (1 - R) * x 1) * x 0 := by rw [h2']
        _ = -P * q * c * x 0 ^ 2 + ((P - p 0) * q * x 0) * m * (1 - R) * x 1 := by ring
        _ = -P * q * c * x 0 ^ 2 + C * m * (1 - R) * x 1 := by rw [h1]
    field_simp [hq, hm, hR, hx0]
    linarith
  rw [hp0, hp1]
  field_simp [hq, hm, hR, hx0]
  ring

/-- Second Lie-bracket derivative `Φ''(t) = E * singularControlCoeff + singularControlNum`
(`lines 520–522`). -/
noncomputable def switchingSecondDeriv (P q c m R : ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) (E : ℝ) : ℝ :=
  E * singularControlCoeff P q c m R x p + singularControlNum P q c m R x p

/-- Unfolding definition of `switchingSecondDeriv`. -/
theorem switchingSecondDeriv_def (P q c m R : ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) (E : ℝ) :
    switchingSecondDeriv P q c m R x p E =
      E * singularControlCoeff P q c m R x p + singularControlNum P q c m R x p := rfl

/-- Time derivative of the switching function (`line 515`): along any state trajectory
`x'(t) = f(x(t)) + E • g(x(t))` and adjoint trajectory `p'(t) = adjointField P q c m R E (p(t))`,
`d/dt Φ(x(t), p(t)) = Φ₁(x(t), p(t))`. -/
theorem switchingFunction_hasDerivAt
    {x p : ℝ → EuclideanSpace ℝ (Fin 2)} {P q C c m R E t : ℝ}
    (hx : HasDerivAt x (driftField c m R (x t) + E • controlField q (x t)) t)
    (hp : HasDerivAt p (adjointField P q c m R E (p t)) t) :
    HasDerivAt (fun s ↦ switchingFunction P q C (x s) (p s))
      (switchingFirstDeriv P q c m R (x t) (p t)) t := by
  rw [adjointField_eq_neg_sub_adjoint P q c m R E (x t) (p t)] at hp
  have hg_eq : controlField q = ⇑(controlCLM q) := funext fun y ↦ (controlCLM_apply q y).symm
  have hprop := proposition1_generalized_derivative hx hp
    (differentiableAt_id (𝕜 := ℝ))
    (hg_eq ▸ (controlCLM q).differentiableAt)
  have hrew : (fun s ↦ switchingFunction P q C (x s) (p s)) =
      fun s ↦ -C + (inner ℝ (priceCovector P q) (id (x s)) +
        inner ℝ (p s) (controlField q (x s))) := by
    ext s
    simp [switchingFunction, priceCovector, controlField, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  have hbr : VectorField.lieBracket ℝ
      (fun y ↦ driftField c m R y + E • controlField q y) (controlField q) (x t) =
      VectorField.lieBracket ℝ (driftField c m R) (controlField q) (x t) := by
    have hf_eq : driftField c m R = ⇑(driftCLM c m R) :=
      funext fun y ↦ (driftCLM_apply c m R y).symm
    have hlin : (fun y ↦ driftField c m R y + E • controlField q y) =
        ⇑(driftCLM c m R + E • controlCLM q) := by
      ext y
      simp only [add_apply, smul_apply, driftCLM_apply, controlCLM_apply]
    rw [VectorField.lieBracket, VectorField.lieBracket, hlin, hf_eq, hg_eq,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
    simp only [add_apply, smul_apply, map_add, map_smul]
    abel
  rw [hrew]
  convert (hasDerivAt_const t (-C)).add hprop using 1
  rw [fderiv_id, ContinuousLinearMap.id_apply, add_sub_cancel_right, hbr, zero_add,
    switchingFirstDeriv]

/-- Second time derivative of the switching function (`lines 518–522`): along any state
trajectory `x'(t) = f(x(t)) + E • g(x(t))` and adjoint trajectory
`p'(t) = adjointField P q c m R E (p(t))`,
`d/dt Φ₁(x(t), p(t)) = switchingSecondDeriv P q c m R (x t) (p t) E`. -/
theorem switchingFirstDeriv_hasDerivAt
    {x p : ℝ → EuclideanSpace ℝ (Fin 2)} {P q c m R E t : ℝ}
    (hx : HasDerivAt x (driftField c m R (x t) + E • controlField q (x t)) t)
    (hp : HasDerivAt p (adjointField P q c m R E (p t)) t) :
    HasDerivAt (fun s ↦ switchingFirstDeriv P q c m R (x s) (p s))
      (switchingSecondDeriv P q c m R (x t) (p t) E) t := by
  rw [adjointField_eq_neg_sub_adjoint P q c m R E (x t) (p t)] at hp
  have hf : driftField c m R = ⇑(driftCLM c m R) := funext fun y ↦ (driftCLM_apply c m R y).symm
  have hg : controlField q = ⇑(controlCLM q) := funext fun y ↦ (controlCLM_apply q y).symm
  have hfg_eq : VectorField.lieBracket ℝ (driftField c m R) (controlField q) =
      ⇑(fgBracketCLM m q R) :=
    funext fun y ↦ (fgBracketCLM_apply c m q R y).symm
  have hprop := proposition1_generalized_derivative hx hp
    (hf ▸ (driftCLM c m R).differentiableAt) (hfg_eq ▸ (fgBracketCLM m q R).differentiableAt)
  convert hprop using 1
  · ext s; rfl
  · have hlin_f : (fun y ↦ driftField c m R y + E • controlField q y) =
        ⇑(driftCLM c m R + E • controlCLM q) := by
      ext y
      simp only [add_apply, smul_apply, driftCLM_apply, controlCLM_apply]
    have hbracket_lin : VectorField.lieBracket ℝ
        (fun y ↦ driftField c m R y + E • controlField q y)
        (VectorField.lieBracket ℝ (driftField c m R) (controlField q)) (x t) =
        VectorField.lieBracket ℝ (driftField c m R)
          (VectorField.lieBracket ℝ (driftField c m R) (controlField q)) (x t) +
        E • VectorField.lieBracket ℝ (controlField q)
          (VectorField.lieBracket ℝ (driftField c m R) (controlField q)) (x t) := by
      rw [hlin_f, hfg_eq, VectorField.lieBracket, VectorField.lieBracket, VectorField.lieBracket,
        hf, hg, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv,
        ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
      simp only [add_apply, smul_apply, map_add, map_smul]
      module
    have hfderiv_lin : fderiv ℝ (driftField c m R) (x t)
        (driftField c m R (x t) + E • controlField q (x t)) =
        fderiv ℝ (driftField c m R) (x t) (driftField c m R (x t)) +
        E • fderiv ℝ (driftField c m R) (x t) (controlField q (x t)) := by
      rw [map_add, map_smul]
    rw [switchingSecondDeriv_def, singularControlCoeff, singularControlNum, hbracket_lin,
      hfderiv_lin, inner_sub_right, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right]
    ring

/-- Time derivative of the Pontryagin Hamiltonian (`line 471`): along any smooth state-costate
trajectory `(x, p)` and differentiable control `E` with `HasDerivAt E E' t`,
`d/dt H(t, x(t), p(t), E(t)) = E' * Φ(x(t), p(t))`. In particular, `d/dt H = 0` on every
bang-bang arc (`E' = 0`) and on every singular arc (`Φ = 0`). -/
theorem fisheryHamiltonian_hasDerivAt
    {x p : ℝ → EuclideanSpace ℝ (Fin 2)} {E : ℝ → ℝ}
    {P q C c m R E' t : ℝ}
    (hx : HasDerivAt x (driftField c m R (x t) + E t • controlField q (x t)) t)
    (hp : HasDerivAt p (adjointField P q c m R (E t) (p t)) t)
    (hE : HasDerivAt E E' t) :
    HasDerivAt (fun s ↦ fisheryHamiltonian P q C c m R s (x s) (p s) (E s))
      (E' * switchingFunction P q C (x t) (p t)) t := by
  have hPhi := switchingFunction_hasDerivAt (C := C) hx hp
  have hf : driftField c m R = ⇑(driftCLM c m R) := funext fun y ↦ (driftCLM_apply c m R y).symm
  have hg : controlField q = ⇑(controlCLM q) := funext fun y ↦ (controlCLM_apply q y).symm
  have hfx : HasDerivAt (fun s ↦ driftField c m R (x s))
      (fderiv ℝ (driftField c m R) (x t)
        (driftField c m R (x t) + E t • controlField q (x t))) t :=
    (hf ▸ (driftCLM c m R).differentiableAt).hasFDerivAt.comp_hasDerivAt t hx
  have hpf : HasDerivAt (fun s ↦ inner ℝ (p s) (driftField c m R (x s)))
      (inner ℝ (adjointField P q c m R (E t) (p t)) (driftField c m R (x t)) +
        inner ℝ (p t) (fderiv ℝ (driftField c m R) (x t)
          (driftField c m R (x t) + E t • controlField q (x t)))) t := by
    convert HasDerivAt.inner ℝ hp hfx using 1
    rw [add_comm]
  have hrew : (fun s ↦ fisheryHamiltonian P q C c m R s (x s) (p s) (E s)) =
      fun s ↦ inner ℝ (p s) (driftField c m R (x s)) +
        E s * switchingFunction P q C (x s) (p s) := by
    ext s
    exact fisheryHamiltonian_eq_add_mul_switching P q C c m R s (x s) (p s) (E s)
  rw [hrew]
  convert hpf.add (hE.mul hPhi) using 1
  rw [adjointField_eq_neg_sub_adjoint P q c m R (E t) (x t) (p t)]
  have hlin_f : (fun y ↦ driftField c m R y + E t • controlField q y) =
      ⇑(driftCLM c m R + E t • controlCLM q) := by
    ext y
    simp only [add_apply, smul_apply, driftCLM_apply, controlCLM_apply]
  rw [hlin_f, hf, hg, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv,
    inner_sub_left, neg_smul, inner_neg_left, inner_smul_left, RCLike.conj_to_real,
    ContinuousLinearMap.adjoint_inner_left]
  simp only [add_apply, smul_apply, map_add, map_smul, inner_add_right, inner_smul_right,
    switchingFirstDeriv, VectorField.lieBracket, hf, hg, ContinuousLinearMap.fderiv,
    inner_sub_right]
  ring

/-- Exact state-feedback singular control effort (`Section 4.2`, solving `Φ''(t) = 0`):
`E^{sing}(x₁, x₂) = (m (1 - R) / q) (1 + x₂ / x₁) - (m R / q) (1 + x₁ / x₂) -
(P c (c + m) / (2 C m (1 - R))) (x₁² / x₂)`. -/
noncomputable def singularControl (P C c m q R x₁ x₂ : ℝ) : ℝ :=
  (m * (1 - R) / q) * (1 + x₂ / x₁) - (m * R / q) * (1 + x₁ / x₂) -
    (P * c * (c + m) / (2 * C * m * (1 - R))) * (x₁ ^ 2 / x₂)

/-- Unfolding definition of `singularControl`. -/
theorem singularControl_def (P C c m q R x₁ x₂ : ℝ) :
    singularControl P C c m q R x₁ x₂ =
      (m * (1 - R) / q) * (1 + x₂ / x₁) - (m * R / q) * (1 + x₁ / x₂) -
        (P * c * (c + m) / (2 * C * m * (1 - R))) * (x₁ ^ 2 / x₂) := rfl

/-- Along a singular arc (`Φ = 0`, `Φ₁ = 0`) with `C, q, m, R, 1 - R, x₁, x₂ ≠ 0`, `Φ''(t) = 0`
holds if and only if `E = singularControl P C c m q R x₁ x₂`. -/
theorem singularControl_iff_secondDeriv_zero {P q C c m R : ℝ}
    {x p : EuclideanSpace ℝ (Fin 2)}
    (hC : C ≠ 0) (hq : q ≠ 0) (hm : m ≠ 0) (hR : R ≠ 0) (h1R : 1 - R ≠ 0)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0)
    (hPhi : switchingFunction P q C x p = 0)
    (hPhi1 : switchingFirstDeriv P q c m R x p = 0) (E : ℝ) :
    switchingSecondDeriv P q c m R x p E = 0 ↔
      E = singularControl P C c m q R (x 0) (x 1) := by
  rw [switchingSecondDeriv_def, singularControlCoeff_on_singular_arc hx0 hPhi hPhi1,
    singularControlNum_on_singular_arc hx0 hq hm hR hPhi hPhi1, singularControl_def]
  have hcoeff_ne : 2 * C * q * m * (1 - R) * (x 1 / x 0) ≠ 0 := by
    positivity
  constructor
  · intro h0
    have hsol : E * (2 * C * q * m * (1 - R) * (x 1 / x 0)) =
        -(P * q * c * (c + m) * x 0 + 2 * C * m ^ 2 * R * (1 - R) -
          2 * C * m ^ 2 * (1 - R) * (1 - 2 * R) * (x 1 / x 0) -
          2 * C * m ^ 2 * (1 - R) ^ 2 * (x 1 / x 0) ^ 2) := by linarith
    have heq := eq_div_of_mul_eq hcoeff_ne hsol
    rw [heq]
    field_simp [hC, hq, hm, hR, h1R, hx0, hx1]
    ring
  · rintro rfl
    field_simp [hC, hq, hm, hR, h1R, hx0, hx1]
    ring

/-- Composite bang–singular–bang optimal control law (`lines 591–595`), clamping the singular
feedback control `E_sing` to the admissible effort interval `[Emin, Emax]`. -/
noncomputable def compositeOptimalControl (Emin Emax Esing : ℝ) : ℝ :=
  if Esing > Emax then Emax
  else if Emin ≤ Esing then Esing
  else Emin

/-- `compositeOptimalControl` belongs to `[Emin, Emax]` whenever `Emin ≤ Emax`. -/
theorem compositeOptimalControl_mem_Icc {Emin Emax : ℝ} (hE : Emin ≤ Emax) (Esing : ℝ) :
    compositeOptimalControl Emin Emax Esing ∈ Set.Icc Emin Emax := by
  simp only [compositeOptimalControl]
  split_ifs with h1 h2
  · exact ⟨hE, le_rfl⟩
  · exact ⟨h2, le_of_not_gt h1⟩
  · exact ⟨le_rfl, hE⟩

/-- Equivalence of `compositeOptimalControl` with `max Emin (min Emax Esing)`. -/
theorem compositeOptimalControl_eq_max_min {Emin Emax : ℝ} (hE : Emin ≤ Emax) (Esing : ℝ) :
    compositeOptimalControl Emin Emax Esing = max Emin (min Emax Esing) := by
  simp only [compositeOptimalControl]
  split_ifs with h1 h2
  · rw [min_eq_left (le_of_lt h1), max_eq_right hE]
  · rw [min_eq_right (le_of_not_gt h1), max_eq_right h2]
  · push Not at h1 h2
    rw [min_eq_right (le_trans h2.le hE), max_eq_left h2.le]

end Papers.arxiv_2601_20563
