module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Hendrik Ranocha, "On
   Affordable High-Order Entropy-Conservative/Stable and Well-Balanced Methods for
   Nonconservative Hyperbolic Systems", arXiv:2603.18978, https://arxiv.org/abs/2603.18978v3.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Hendrik Ranocha,
"On Affordable High-Order Entropy-Conservative/Stable and Well-Balanced Methods for
Nonconservative Hyperbolic Systems", arXiv:2603.18978 (v3), https://arxiv.org/abs/2603.18978v3.
Original paper copyright (c) 2026 Marco Artiano, Hendrik Ranocha, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hyperbolic Conservation Laws and Tadmor's Algebraic Condition

Formalization of the finite-volume entropy conservation and entropy stability theory for
one-dimensional hyperbolic conservation laws without assuming convexity of the entropy functional.
This module develops interface mean, jump, and product-mean operators, smooth entropy conservation
via the chain rule, three-point finite-volume semi-discretizations, Tadmor's algebraic equivalence
and uniqueness of the numerical entropy flux, concrete Burgers counterexamples to alternative
candidate entropy fluxes, the local shuffle reduction for half-point pressure-equilibrium
relations, and the necessary and sufficient characterization of entropy-conservative and
entropy-stable conservative finite-volume schemes.

## Main declarations

* **Interface mean, jump, and product-mean operators**:
  `scalarMean`, `scalarJump`, `scalarProdMean`, `vecMean`, `vecJump`, discrete product-rule and
  power-jump identities `scalarJump_mul`, `scalarJump_sq`, `scalarJump_cube`,
  `two_mul_scalarMean_mul_sub_scalarMean_mul`, and mean/jump telescoping lemmas
  `scalarJump_add_scalarJump`, `scalarMean_sub_scalarMean`, `vecJump_add_vecJump`,
  `vecMean_sub_vecMean`.
* **Continuous conservation law and smooth entropy equality**:
  `smooth_entropy_conservation_of_fderiv`, `smooth_entropy_conservation`.
* **Three-point finite-volume semi-discretization and entropy predicates**:
  `fvConsCellRHS`, `IsFVEntropyStable`, `IsFVEntropyConservative`,
  `IsFVEntropyConservative.isFVEntropyStable`, `isFVEntropyStable_neg_inv_smul_iff`,
  `isFVEntropyConservative_neg_inv_smul_iff`, `hasDerivAt_entropy_along_cellRHS`,
  `deriv_entropy_le_of_fvEntropyStable`, `deriv_entropy_eq_of_fvEntropyConservative`.
* **Algebraic characterization and unique numerical entropy flux**:
  `tadmorNumericalEntropyFlux`, `tadmorNumericalEntropyFlux_eq_sub_fluxPotential`,
  `isConsistentFlux_tadmorNumericalEntropyFlux`, `isSymmetricFlux_tadmorNumericalEntropyFlux`,
  `tadmor_cell_excess_eq`, `algebraic_lemma_ineq`, `algebraic_lemma_eq`,
  `algebraic_lemma_unique_entropyFlux`.
* **Candidate numerical entropy flux counterexample and pressure-equilibrium reduction**:
  `abgrallCandidateEntropyFlux`, `isConsistentFlux_abgrallCandidateEntropyFlux`,
  `abgrallCandidateEntropyFlux_burgers_ne_tadmor`,
  `not_abgrallCandidateEntropyFlux_burgers_cell_eq`,
  `not_abgrallCandidateEntropyFlux_burgers_cell_ineq`,
  `pressure_equilibrium_iff`, `scalar_pressure_equilibrium_iff`.
* **Necessary and sufficient Tadmor characterization for conservative finite-volume schemes**:
  `fvCons_isFVEntropyStable_iff`, `fvCons_isFVEntropyConservative_iff`,
  `fvCons_isFVEntropyStable_iff_isEntropyStableFlux`,
  `fvCons_isFVEntropyConservative_of_isEntropyConservativeFlux`,
  `fvCons_isFVEntropyConservative_iff_isEntropyConservativeFlux`.

## Source correspondence

* `2_hyperbolic_conservation_laws.tex`:
  - Eqs. (8)–(9) (chain-rule and integral entropy conservation):
    `smooth_entropy_conservation_of_fderiv`, `smooth_entropy_conservation`.
  - Eq. (2) and Definition 2.1 (finite-volume entropy stability/conservation):
    `fvConsCellRHS`, `IsFVEntropyStable`, `IsFVEntropyConservative`,
    `hasDerivAt_entropy_along_cellRHS`, `deriv_entropy_le_of_fvEntropyStable`,
    `deriv_entropy_eq_of_fvEntropyConservative`.
  - Section 2 (non-convex entropies, lines 55–68):
    `scalarMean`, `scalarJump`, `scalarProdMean`, `vecMean`, `vecJump`,
    `scalarJump_mul`, `scalarJump_sq`, `two_mul_scalarMean_mul_sub_scalarMean_mul`.
  - Lemma 2.2 and Eq. (18) (Tadmor algebraic characterization and numerical entropy flux):
    `tadmorNumericalEntropyFlux`, `isConsistentFlux_tadmorNumericalEntropyFlux`,
    `algebraic_lemma_ineq`, `algebraic_lemma_eq`, `algebraic_lemma_unique_entropyFlux`.
  - Remark 2.3 (lines 158–163, Abgrall candidate numerical entropy flux):
    `abgrallCandidateEntropyFlux`, `abgrallCandidateEntropyFlux_burgers_ne_tadmor`,
    `not_abgrallCandidateEntropyFlux_burgers_cell_eq`,
    `not_abgrallCandidateEntropyFlux_burgers_cell_ineq`.
  - Remark 2.4 / Eq. (25) (lines 165–188, pressure-equilibrium shuffle reduction):
    `pressure_equilibrium_iff`, `scalar_pressure_equilibrium_iff`.
  - Theorem 2.5 / Eq. (26) (Tadmor finite-volume characterization):
    `fvCons_isFVEntropyStable_iff`, `fvCons_isFVEntropyConservative_iff`,
    `fvCons_isFVEntropyStable_iff_isEntropyStableFlux`,
    `fvCons_isFVEntropyConservative_iff_isEntropyConservativeFlux`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_18978

open NumericalAnalysis.SummationByParts

/-! ### Interface Mean, Jump, and Product-Mean Operators -/

section InterfaceOperators

/-- Arithmetic interface mean `{{a}} = (aPlus + aMinus) / 2` of left state `aMinus` and right
state `aPlus`. -/
@[expose] noncomputable def scalarMean (aMinus aPlus : ℝ) : ℝ :=
  (aPlus + aMinus) / 2

theorem scalarMean_def : scalarMean = fun aMinus aPlus ↦ (aPlus + aMinus) / 2 := rfl

@[simp, grind =]
theorem scalarMean_apply (aMinus aPlus : ℝ) :
    scalarMean aMinus aPlus = (aPlus + aMinus) / 2 := rfl

/-- The arithmetic interface mean of equal states equals the state itself. -/
theorem scalarMean_self (a : ℝ) : scalarMean a a = a := by
  rw [scalarMean_apply]
  ring

/-- Symmetry of the scalar interface mean with respect to swapping left and right states. -/
theorem scalarMean_comm (aMinus aPlus : ℝ) :
    scalarMean aMinus aPlus = scalarMean aPlus aMinus := by
  rw [scalarMean_apply, scalarMean_apply]
  ring

/-- Linearity of `scalarMean` with respect to addition. -/
theorem scalarMean_add (aMinus aPlus bMinus bPlus : ℝ) :
    scalarMean (aMinus + bMinus) (aPlus + bPlus) =
      scalarMean aMinus aPlus + scalarMean bMinus bPlus := by
  simp only [scalarMean_apply]
  ring

/-- Linearity of `scalarMean` with respect to subtraction. -/
theorem scalarMean_sub (aMinus aPlus bMinus bPlus : ℝ) :
    scalarMean (aMinus - bMinus) (aPlus - bPlus) =
      scalarMean aMinus aPlus - scalarMean bMinus bPlus := by
  simp only [scalarMean_apply]
  ring

/-- Homogeneity of `scalarMean` under constant multiplication. -/
theorem scalarMean_const_mul (c aMinus aPlus : ℝ) :
    scalarMean (c * aMinus) (c * aPlus) = c * scalarMean aMinus aPlus := by
  simp only [scalarMean_apply]
  ring

/-- For scalar functions, `arithmeticMeanFlux` coincides with `scalarMean`. -/
theorem arithmeticMeanFlux_eq_scalarMean {α : Type*} (f : α → ℝ) (uMinus uPlus : α) :
    arithmeticMeanFlux f uMinus uPlus = scalarMean (f uMinus) (f uPlus) := by
  rw [arithmeticMeanFlux_apply, scalarMean_apply, smul_eq_mul]
  ring

/-- Interface jump `⟦a⟧ = aPlus - aMinus` from left state `aMinus` to right state `aPlus`. -/
@[expose] def scalarJump (aMinus aPlus : ℝ) : ℝ :=
  aPlus - aMinus

theorem scalarJump_def : scalarJump = fun aMinus aPlus ↦ aPlus - aMinus := rfl

@[simp, grind =]
theorem scalarJump_apply (aMinus aPlus : ℝ) :
    scalarJump aMinus aPlus = aPlus - aMinus := rfl

/-- The interface jump across equal left and right states vanishes. -/
theorem scalarJump_self (a : ℝ) : scalarJump a a = 0 := by
  rw [scalarJump_apply, sub_self]

/-- Antisymmetry of the scalar interface jump under swapping left and right states. -/
theorem scalarJump_swap (aMinus aPlus : ℝ) :
    scalarJump aPlus aMinus = -scalarJump aMinus aPlus := by
  simp only [scalarJump_apply]
  ring

/-- Linearity of `scalarJump` with respect to addition. -/
theorem scalarJump_add (aMinus aPlus bMinus bPlus : ℝ) :
    scalarJump (aMinus + bMinus) (aPlus + bPlus) =
      scalarJump aMinus aPlus + scalarJump bMinus bPlus := by
  simp only [scalarJump_apply]
  ring

/-- Linearity of `scalarJump` with respect to subtraction. -/
theorem scalarJump_sub (aMinus aPlus bMinus bPlus : ℝ) :
    scalarJump (aMinus - bMinus) (aPlus - bPlus) =
      scalarJump aMinus aPlus - scalarJump bMinus bPlus := by
  simp only [scalarJump_apply]
  ring

/-- Homogeneity of `scalarJump` under constant multiplication. -/
theorem scalarJump_const_mul (c aMinus aPlus : ℝ) :
    scalarJump (c * aMinus) (c * aPlus) = c * scalarJump aMinus aPlus := by
  simp only [scalarJump_apply]
  ring

/-- Sum of adjacent right and left interface jumps equals the two-cell central difference
`aPlus - aMinus`. -/
theorem scalarJump_add_scalarJump (aMinus a0 aPlus : ℝ) :
    scalarJump a0 aPlus + scalarJump aMinus a0 = aPlus - aMinus := by
  simp only [scalarJump_apply]
  ring

/-- Difference of right and left interface means equals half the sum of adjacent jumps. -/
theorem scalarMean_sub_scalarMean (aMinus a0 aPlus : ℝ) :
    scalarMean a0 aPlus - scalarMean aMinus a0 =
      (scalarJump a0 aPlus + scalarJump aMinus a0) / 2 := by
  simp only [scalarMean_apply, scalarJump_apply]
  ring

/-- Cross-interface product mean `((a · b)) = (aMinus * bPlus + aPlus * bMinus) / 2`. -/
@[expose] noncomputable def scalarProdMean (aMinus aPlus bMinus bPlus : ℝ) : ℝ :=
  (aMinus * bPlus + aPlus * bMinus) / 2

theorem scalarProdMean_def :
    scalarProdMean = fun aMinus aPlus bMinus bPlus ↦ (aMinus * bPlus + aPlus * bMinus) / 2 := rfl

@[simp, grind =]
theorem scalarProdMean_apply (aMinus aPlus bMinus bPlus : ℝ) :
    scalarProdMean aMinus aPlus bMinus bPlus = (aMinus * bPlus + aPlus * bMinus) / 2 := rfl

/-- On equal states, `scalarProdMean` reduces to the pointwise product `a * b`. -/
theorem scalarProdMean_self (a b : ℝ) : scalarProdMean a a b b = a * b := by
  rw [scalarProdMean_apply]
  ring

/-- Symmetry of `scalarProdMean` under simultaneous swapping of left and right states. -/
theorem scalarProdMean_comm_states (aMinus aPlus bMinus bPlus : ℝ) :
    scalarProdMean aPlus aMinus bPlus bMinus = scalarProdMean aMinus aPlus bMinus bPlus := by
  simp only [scalarProdMean_apply]
  ring

/-- Symmetry of `scalarProdMean` under exchanging its two factor pairs. -/
theorem scalarProdMean_symm (aMinus aPlus bMinus bPlus : ℝ) :
    scalarProdMean bMinus bPlus aMinus aPlus =
      scalarProdMean aMinus aPlus bMinus bPlus := by
  simp only [scalarProdMean_apply]
  ring

/-- Discrete Leibniz product rule for interface jumps:
`⟦a b⟧ = {{a}} ⟦b⟧ + ⟦a⟧ {{b}}`. -/
theorem scalarJump_mul (aMinus aPlus bMinus bPlus : ℝ) :
    scalarJump (aMinus * bMinus) (aPlus * bPlus) =
      scalarMean aMinus aPlus * scalarJump bMinus bPlus +
        scalarJump aMinus aPlus * scalarMean bMinus bPlus := by
  simp only [scalarMean_apply, scalarJump_apply]
  ring

/-- Interface jump of a square: `⟦a²⟧ = 2 {{a}} ⟦a⟧`. -/
theorem scalarJump_sq (aMinus aPlus : ℝ) :
    scalarJump (aMinus ^ 2) (aPlus ^ 2) =
      2 * scalarMean aMinus aPlus * scalarJump aMinus aPlus := by
  simp only [scalarMean_apply, scalarJump_apply]
  ring

/-- Interface jump of a cube: `⟦a³⟧ = ⟦a⟧ (aPlus² + aPlus aMinus + aMinus²)`. -/
theorem scalarJump_cube (aMinus aPlus : ℝ) :
    scalarJump (aMinus ^ 3) (aPlus ^ 3) =
      scalarJump aMinus aPlus * (aPlus ^ 2 + aPlus * aMinus + aMinus ^ 2) := by
  simp only [scalarJump_apply]
  ring

/-- Algebraic identity expressing `scalarProdMean` via arithmetic means:
`2 {{a}} {{b}} - {{a b}} = ((a · b))`. -/
theorem two_mul_scalarMean_mul_sub_scalarMean_mul (aMinus aPlus bMinus bPlus : ℝ) :
    2 * scalarMean aMinus aPlus * scalarMean bMinus bPlus -
        scalarMean (aMinus * bMinus) (aPlus * bPlus) =
      scalarProdMean aMinus aPlus bMinus bPlus := by
  simp only [scalarMean_apply, scalarProdMean_apply]
  ring

/-- Vector arithmetic interface mean `{{v}} = (2⁻¹ : ℝ) • (vPlus + vMinus)` on `Fin n → ℝ`. -/
@[expose] noncomputable def vecMean {n : ℕ} (vMinus vPlus : Fin n → ℝ) : Fin n → ℝ :=
  (2⁻¹ : ℝ) • (vPlus + vMinus)

theorem vecMean_def {n : ℕ} :
    vecMean (n := n) = fun vMinus vPlus ↦ (2⁻¹ : ℝ) • (vPlus + vMinus) := rfl

@[simp, grind =]
theorem vecMean_apply {n : ℕ} (vMinus vPlus : Fin n → ℝ) :
    vecMean vMinus vPlus = (2⁻¹ : ℝ) • (vPlus + vMinus) := rfl

/-- Componentwise evaluation of `vecMean` in terms of `scalarMean`. -/
theorem vecMean_coord {n : ℕ} (vMinus vPlus : Fin n → ℝ) (i : Fin n) :
    vecMean vMinus vPlus i = scalarMean (vMinus i) (vPlus i) := by
  rw [vecMean_apply, scalarMean_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- The vector interface mean of equal states equals the state itself. -/
theorem vecMean_self {n : ℕ} (v : Fin n → ℝ) : vecMean v v = v := by
  ext i
  rw [vecMean_coord, scalarMean_self]

/-- Symmetry of `vecMean` under swapping left and right vector states. -/
theorem vecMean_comm {n : ℕ} (vMinus vPlus : Fin n → ℝ) :
    vecMean vMinus vPlus = vecMean vPlus vMinus := by
  rw [vecMean_apply, vecMean_apply, add_comm]

/-- For vector-valued maps on `Fin n → ℝ`, `arithmeticMeanFlux` coincides with `vecMean`. -/
theorem arithmeticMeanFlux_eq_vecMean {α : Type*} {n : ℕ} (g : α → Fin n → ℝ)
    (uMinus uPlus : α) :
    arithmeticMeanFlux g uMinus uPlus = vecMean (g uMinus) (g uPlus) := by
  rw [arithmeticMeanFlux_apply, vecMean_apply, add_comm]

/-- Dot product with `vecMean` expands as the arithmetic mean of the two dot products. -/
theorem vecMean_dotProduct {n : ℕ} (vMinus vPlus w : Fin n → ℝ) :
    vecMean vMinus vPlus ⬝ᵥ w = scalarMean (vMinus ⬝ᵥ w) (vPlus ⬝ᵥ w) := by
  rw [vecMean_apply, scalarMean_apply, smul_dotProduct, add_dotProduct, smul_eq_mul]
  ring

/-- Vector interface jump `⟦v⟧ = vPlus - vMinus` on `Fin n → ℝ`. -/
@[expose] def vecJump {n : ℕ} (vMinus vPlus : Fin n → ℝ) : Fin n → ℝ :=
  vPlus - vMinus

theorem vecJump_def {n : ℕ} : vecJump (n := n) = fun vMinus vPlus ↦ vPlus - vMinus := rfl

@[simp, grind =]
theorem vecJump_apply {n : ℕ} (vMinus vPlus : Fin n → ℝ) :
    vecJump vMinus vPlus = vPlus - vMinus := rfl

/-- Componentwise evaluation of `vecJump` in terms of `scalarJump`. -/
theorem vecJump_coord {n : ℕ} (vMinus vPlus : Fin n → ℝ) (i : Fin n) :
    vecJump vMinus vPlus i = scalarJump (vMinus i) (vPlus i) := rfl

/-- The vector interface jump across equal states vanishes. -/
theorem vecJump_self {n : ℕ} (v : Fin n → ℝ) : vecJump v v = 0 := by
  rw [vecJump_apply, sub_self]

/-- Antisymmetry of `vecJump` under swapping left and right states. -/
theorem vecJump_swap {n : ℕ} (vMinus vPlus : Fin n → ℝ) :
    vecJump vPlus vMinus = -vecJump vMinus vPlus := by
  rw [vecJump_apply, vecJump_apply, neg_sub]

/-- Sum of adjacent right and left vector jumps equals the central vector difference
`vPlus - vMinus`. -/
theorem vecJump_add_vecJump {n : ℕ} (vMinus v0 vPlus : Fin n → ℝ) :
    vecJump v0 vPlus + vecJump vMinus v0 = vPlus - vMinus := by
  simp only [vecJump_apply]
  abel

/-- Difference of adjacent vector interface means equals half the sum of adjacent vector jumps. -/
theorem vecMean_sub_vecMean {n : ℕ} (vMinus v0 vPlus : Fin n → ℝ) :
    vecMean v0 vPlus - vecMean vMinus v0 =
      (2⁻¹ : ℝ) • (vecJump v0 vPlus + vecJump vMinus v0) := by
  ext i
  simp only [vecMean_coord, vecJump_coord, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    scalarMean_apply, scalarJump_apply]
  ring

/-- Dot product with `vecJump` expands as the scalar jump of the two dot products. -/
theorem vecJump_dotProduct {n : ℕ} (vMinus vPlus w : Fin n → ℝ) :
    vecJump vMinus vPlus ⬝ᵥ w = scalarJump (vMinus ⬝ᵥ w) (vPlus ⬝ᵥ w) := by
  rw [vecJump_apply, scalarJump_apply, sub_dotProduct]

end InterfaceOperators

/-! ### Continuous Conservation Law and Smooth Entropy Equality -/

section SmoothEntropyConservation

/-- Smooth entropy conservation for a space-time solution `u` satisfying the quasilinear form
`u_t + fderiv ℝ f (u t x) u_x = 0` and entropy-flux compatibility
`∀ v, fderiv ℝ U (u t x) (fderiv ℝ f (u t x) v) = fderiv ℝ F (u t x) v`. -/
theorem smooth_entropy_conservation_of_fderiv {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {U F : (Fin n → ℝ) → ℝ}
    {u : ℝ → ℝ → (Fin n → ℝ)} {u_t u_x : Fin n → ℝ} {t x : ℝ}
    (hut : HasDerivAt (fun τ ↦ u τ x) u_t t)
    (hux : HasDerivAt (fun ξ ↦ u t ξ) u_x x)
    (hU : DifferentiableAt ℝ U (u t x))
    (hF : DifferentiableAt ℝ F (u t x))
    (hcompat : ∀ v : Fin n → ℝ,
      fderiv ℝ U (u t x) (fderiv ℝ f (u t x) v) = fderiv ℝ F (u t x) v)
    (hpde : u_t + fderiv ℝ f (u t x) u_x = 0) :
    HasDerivAt (fun τ ↦ U (u τ x)) (fderiv ℝ U (u t x) u_t) t ∧
      HasDerivAt (fun ξ ↦ F (u t ξ)) (fderiv ℝ F (u t x) u_x) x ∧
      fderiv ℝ U (u t x) u_t + fderiv ℝ F (u t x) u_x = 0 := by
  refine ⟨hU.hasFDerivAt.comp_hasDerivAt t hut, hF.hasFDerivAt.comp_hasDerivAt x hux, ?_⟩
  rw [← hcompat u_x, ← ContinuousLinearMap.map_add, hpde, ContinuousLinearMap.map_zero]

/-- Smooth entropy conservation `∂_t (U ∘ u) + ∂_x (F ∘ u) = 0` for a differentiable space-time
solution of the conservation law `∂_t u + ∂_x (f ∘ u) = 0` equipped with a compatible entropy
pair `(U, F)`. -/
theorem smooth_entropy_conservation {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {U F : (Fin n → ℝ) → ℝ}
    {u : ℝ → ℝ → (Fin n → ℝ)} {u_t u_x : Fin n → ℝ} {t x : ℝ}
    (hut : HasDerivAt (fun τ ↦ u τ x) u_t t)
    (hux : HasDerivAt (fun ξ ↦ u t ξ) u_x x)
    (hf : DifferentiableAt ℝ f (u t x))
    (hU : DifferentiableAt ℝ U (u t x))
    (hF : DifferentiableAt ℝ F (u t x))
    (hcompat : ∀ v : Fin n → ℝ,
      fderiv ℝ U (u t x) (fderiv ℝ f (u t x) v) = fderiv ℝ F (u t x) v)
    (hpde : deriv (fun τ ↦ u τ x) t + deriv (fun ξ ↦ f (u t ξ)) x = 0) :
    HasDerivAt (fun τ ↦ U (u τ x)) (fderiv ℝ U (u t x) u_t) t ∧
      HasDerivAt (fun ξ ↦ F (u t ξ)) (fderiv ℝ F (u t x) u_x) x ∧
      deriv (fun τ ↦ U (u τ x)) t + deriv (fun ξ ↦ F (u t ξ)) x = 0 := by
  have hfx : HasDerivAt (fun ξ ↦ f (u t ξ)) (fderiv ℝ f (u t x) u_x) x :=
    hf.hasFDerivAt.comp_hasDerivAt x hux
  rw [hut.deriv, hfx.deriv] at hpde
  obtain ⟨hUt, hFx, hsum⟩ :=
    smooth_entropy_conservation_of_fderiv hut hux hU hF hcompat hpde
  exact ⟨hUt, hFx, by rw [hUt.deriv, hFx.deriv, hsum]⟩

end SmoothEntropyConservation

/-! ### Three-Point Finite-Volume Semi-Discretization and Entropy Predicates -/

section FVEntropyPredicates

/-- Semi-discrete right-hand side `-(Δx⁻¹) • (fNum u0 uPlus - fNum uMinus u0)` of a conservative
three-point finite-volume scheme on a cell of width `Δx`. -/
@[expose] noncomputable def fvConsCellRHS {n : ℕ} (Δx : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (uMinus u0 uPlus : Fin n → ℝ) : Fin n → ℝ :=
  -(Δx⁻¹) • (fNum u0 uPlus - fNum uMinus u0)

theorem fvConsCellRHS_def {n : ℕ} (Δx : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    fvConsCellRHS Δx fNum =
      fun uMinus u0 uPlus ↦ -(Δx⁻¹) • (fNum u0 uPlus - fNum uMinus u0) := rfl

@[simp, grind =]
theorem fvConsCellRHS_apply {n : ℕ} (Δx : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (uMinus u0 uPlus : Fin n → ℝ) :
    fvConsCellRHS Δx fNum uMinus u0 uPlus =
      -(Δx⁻¹) • (fNum u0 uPlus - fNum uMinus u0) := rfl

/-- A three-point finite-volume semi-discretization `cellRHS` is entropy-stable on `Y` with
respect to entropy variables `ω` and entropy flux `F` if there exists a numerical entropy flux
`FNum` consistent with `F` on `Y` such that
`ω u0 ⬝ᵥ cellRHS Δx uMinus u0 uPlus ≤ -(Δx⁻¹) * (FNum u0 uPlus - FNum uMinus u0)` for all
`Δx > 0` and `uMinus, u0, uPlus ∈ Y`. -/
@[expose] def IsFVEntropyStable {n : ℕ} (Y : Set (Fin n → ℝ))
    (ω : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (cellRHS : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∃ FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ,
    IsConsistentFlux Y F FNum ∧
      ∀ Δx > 0, ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
        ω u0 ⬝ᵥ cellRHS Δx uMinus u0 uPlus ≤ -(Δx⁻¹) * (FNum u0 uPlus - FNum uMinus u0)

theorem isFVEntropyStable_def {n : ℕ} (Y : Set (Fin n → ℝ))
    (ω : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (cellRHS : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsFVEntropyStable Y ω F cellRHS =
      ∃ FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ,
        IsConsistentFlux Y F FNum ∧
          ∀ Δx > 0, ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
            ω u0 ⬝ᵥ cellRHS Δx uMinus u0 uPlus ≤
              -(Δx⁻¹) * (FNum u0 uPlus - FNum uMinus u0) := rfl

@[simp, grind =]
theorem isFVEntropyStable_iff {n : ℕ} (Y : Set (Fin n → ℝ))
    (ω : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (cellRHS : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsFVEntropyStable Y ω F cellRHS ↔
      ∃ FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ,
        IsConsistentFlux Y F FNum ∧
          ∀ Δx > 0, ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
            ω u0 ⬝ᵥ cellRHS Δx uMinus u0 uPlus ≤
              -(Δx⁻¹) * (FNum u0 uPlus - FNum uMinus u0) := Iff.rfl

/-- A three-point finite-volume semi-discretization `cellRHS` is entropy-conservative on `Y` with
respect to entropy variables `ω` and entropy flux `F` if there exists a numerical entropy flux
`FNum` consistent with `F` on `Y` such that
`ω u0 ⬝ᵥ cellRHS Δx uMinus u0 uPlus = -(Δx⁻¹) * (FNum u0 uPlus - FNum uMinus u0)` for all
`Δx > 0` and `uMinus, u0, uPlus ∈ Y`. -/
@[expose] def IsFVEntropyConservative {n : ℕ} (Y : Set (Fin n → ℝ))
    (ω : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (cellRHS : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∃ FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ,
    IsConsistentFlux Y F FNum ∧
      ∀ Δx > 0, ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
        ω u0 ⬝ᵥ cellRHS Δx uMinus u0 uPlus = -(Δx⁻¹) * (FNum u0 uPlus - FNum uMinus u0)

theorem isFVEntropyConservative_def {n : ℕ} (Y : Set (Fin n → ℝ))
    (ω : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (cellRHS : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsFVEntropyConservative Y ω F cellRHS =
      ∃ FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ,
        IsConsistentFlux Y F FNum ∧
          ∀ Δx > 0, ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
            ω u0 ⬝ᵥ cellRHS Δx uMinus u0 uPlus =
              -(Δx⁻¹) * (FNum u0 uPlus - FNum uMinus u0) := rfl

@[simp, grind =]
theorem isFVEntropyConservative_iff {n : ℕ} (Y : Set (Fin n → ℝ))
    (ω : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (cellRHS : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsFVEntropyConservative Y ω F cellRHS ↔
      ∃ FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ,
        IsConsistentFlux Y F FNum ∧
          ∀ Δx > 0, ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
            ω u0 ⬝ᵥ cellRHS Δx uMinus u0 uPlus =
              -(Δx⁻¹) * (FNum u0 uPlus - FNum uMinus u0) := Iff.rfl

/-- Every entropy-conservative three-point finite-volume scheme is entropy-stable. -/
theorem IsFVEntropyConservative.isFVEntropyStable {n : ℕ} {Y : Set (Fin n → ℝ)}
    {ω : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {cellRHS : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hEC : IsFVEntropyConservative Y ω F cellRHS) :
    IsFVEntropyStable Y ω F cellRHS := by
  rcases hEC with ⟨FNum, hcons, heq⟩
  exact ⟨FNum, hcons, fun Δx hΔx uMinus huM u0 hu0 uPlus huP ↦
    (heq Δx hΔx uMinus huM u0 hu0 uPlus huP).le⟩

/-- Scaling reduction of `IsFVEntropyStable` for any three-point operator of the form
`-(Δx⁻¹) • cellDiff uMinus u0 uPlus`, eliminating the positive cell-width parameter `Δx > 0`. -/
theorem isFVEntropyStable_neg_inv_smul_iff {n : ℕ} (Y : Set (Fin n → ℝ))
    (ω : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (cellDiff : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsFVEntropyStable Y ω F (fun Δx uMinus u0 uPlus ↦ -(Δx⁻¹) • cellDiff uMinus u0 uPlus) ↔
      ∃ FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ,
        IsConsistentFlux Y F FNum ∧
          ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
            FNum u0 uPlus - FNum uMinus u0 ≤ ω u0 ⬝ᵥ cellDiff uMinus u0 uPlus := by
  rw [isFVEntropyStable_iff]
  refine ⟨fun ⟨FNum, hcons, h⟩ ↦ ⟨FNum, hcons, fun uMinus huM u0 hu0 uPlus huP ↦ ?_⟩,
    fun ⟨FNum, hcons, h⟩ ↦ ⟨FNum, hcons, fun Δx hΔx uMinus huM u0 hu0 uPlus huP ↦ ?_⟩⟩
  · have h1 := h 1 zero_lt_one uMinus huM u0 hu0 uPlus huP
    rw [dotProduct_smul, smul_eq_mul, inv_one] at h1
    linarith
  · rw [dotProduct_smul, smul_eq_mul]
    have hinv : 0 ≤ Δx⁻¹ := inv_nonneg.mpr hΔx.le
    have hmul := mul_le_mul_of_nonneg_left (h uMinus huM u0 hu0 uPlus huP) hinv
    linarith

/-- Scaling reduction of `IsFVEntropyConservative` for any three-point operator of the form
`-(Δx⁻¹) • cellDiff uMinus u0 uPlus`, eliminating the positive cell-width parameter `Δx > 0`. -/
theorem isFVEntropyConservative_neg_inv_smul_iff {n : ℕ} (Y : Set (Fin n → ℝ))
    (ω : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (cellDiff : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsFVEntropyConservative Y ω F
        (fun Δx uMinus u0 uPlus ↦ -(Δx⁻¹) • cellDiff uMinus u0 uPlus) ↔
      ∃ FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ,
        IsConsistentFlux Y F FNum ∧
          ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
            ω u0 ⬝ᵥ cellDiff uMinus u0 uPlus = FNum u0 uPlus - FNum uMinus u0 := by
  rw [isFVEntropyConservative_iff]
  refine ⟨fun ⟨FNum, hcons, h⟩ ↦ ⟨FNum, hcons, fun uMinus huM u0 hu0 uPlus huP ↦ ?_⟩,
    fun ⟨FNum, hcons, h⟩ ↦ ⟨FNum, hcons, fun Δx _ uMinus huM u0 hu0 uPlus huP ↦ ?_⟩⟩
  · have h1 := h 1 zero_lt_one uMinus huM u0 hu0 uPlus huP
    rw [dotProduct_smul, smul_eq_mul, inv_one] at h1
    linarith
  · rw [dotProduct_smul, smul_eq_mul, h uMinus huM u0 hu0 uPlus huP]

/-- Chain-rule identity `d/dt U(u0(t)) = ω(u0(t)) ⬝ᵥ cellRHS Δx (uMinus t) (u0 t) (uPlus t)`
along a differentiable semi-discrete cell trajectory `u0 : ℝ → Fin n → ℝ`. -/
theorem hasDerivAt_entropy_along_cellRHS {n : ℕ}
    {U : (Fin n → ℝ) → ℝ} {ω : (Fin n → ℝ) → (Fin n → ℝ)}
    {cellRHS : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {uMinus u0 uPlus : ℝ → Fin n → ℝ} {Δx t : ℝ}
    (hu0 : HasDerivAt u0 (cellRHS Δx (uMinus t) (u0 t) (uPlus t)) t)
    (hU : DifferentiableAt ℝ U (u0 t))
    (hω : ∀ v : Fin n → ℝ, fderiv ℝ U (u0 t) v = ω (u0 t) ⬝ᵥ v) :
    HasDerivAt (fun τ ↦ U (u0 τ)) (ω (u0 t) ⬝ᵥ cellRHS Δx (uMinus t) (u0 t) (uPlus t)) t :=
  hasDerivAt_comp_of_gradient hu0 hU hω

/-- Semi-discrete cell entropy dissipation inequality along a differentiable cell trajectory `u0`
when `FNum` witnesses the finite-volume entropy-stability inequality at time `t`. -/
theorem deriv_entropy_le_of_fvEntropyStable {n : ℕ}
    {Y : Set (Fin n → ℝ)} {U F : (Fin n → ℝ) → ℝ} {ω : (Fin n → ℝ) → (Fin n → ℝ)}
    {cellRHS : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {uMinus u0 uPlus : ℝ → Fin n → ℝ} {Δx t : ℝ}
    (hΔx : Δx > 0) (huM : uMinus t ∈ Y) (hu0Y : u0 t ∈ Y) (huP : uPlus t ∈ Y)
    (hu0 : HasDerivAt u0 (cellRHS Δx (uMinus t) (u0 t) (uPlus t)) t)
    (hU : DifferentiableAt ℝ U (u0 t))
    (hω : ∀ v : Fin n → ℝ, fderiv ℝ U (u0 t) v = ω (u0 t) ⬝ᵥ v)
    (hFNum : IsConsistentFlux Y F FNum ∧
      ∀ Δx' > 0, ∀ vM ∈ Y, ∀ v0 ∈ Y, ∀ vP ∈ Y,
        ω v0 ⬝ᵥ cellRHS Δx' vM v0 vP ≤ -(Δx'⁻¹) * (FNum v0 vP - FNum vM v0)) :
    deriv (fun τ ↦ U (u0 τ)) t ≤ -(Δx⁻¹) * (FNum (u0 t) (uPlus t) - FNum (uMinus t) (u0 t)) := by
  rw [(hasDerivAt_entropy_along_cellRHS hu0 hU hω).deriv]
  exact hFNum.2 Δx hΔx (uMinus t) huM (u0 t) hu0Y (uPlus t) huP

/-- Semi-discrete cell entropy conservation equality along a differentiable cell trajectory `u0`
when `FNum` witnesses the finite-volume entropy-conservation identity at time `t`. -/
theorem deriv_entropy_eq_of_fvEntropyConservative {n : ℕ}
    {Y : Set (Fin n → ℝ)} {U F : (Fin n → ℝ) → ℝ} {ω : (Fin n → ℝ) → (Fin n → ℝ)}
    {cellRHS : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {uMinus u0 uPlus : ℝ → Fin n → ℝ} {Δx t : ℝ}
    (hΔx : Δx > 0) (huM : uMinus t ∈ Y) (hu0Y : u0 t ∈ Y) (huP : uPlus t ∈ Y)
    (hu0 : HasDerivAt u0 (cellRHS Δx (uMinus t) (u0 t) (uPlus t)) t)
    (hU : DifferentiableAt ℝ U (u0 t))
    (hω : ∀ v : Fin n → ℝ, fderiv ℝ U (u0 t) v = ω (u0 t) ⬝ᵥ v)
    (hFNum : IsConsistentFlux Y F FNum ∧
      ∀ Δx' > 0, ∀ vM ∈ Y, ∀ v0 ∈ Y, ∀ vP ∈ Y,
        ω v0 ⬝ᵥ cellRHS Δx' vM v0 vP = -(Δx'⁻¹) * (FNum v0 vP - FNum vM v0)) :
    deriv (fun τ ↦ U (u0 τ)) t = -(Δx⁻¹) * (FNum (u0 t) (uPlus t) - FNum (uMinus t) (u0 t)) := by
  rw [(hasDerivAt_entropy_along_cellRHS hu0 hU hω).deriv]
  exact hFNum.2 Δx hΔx (uMinus t) huM (u0 t) hu0Y (uPlus t) huP

end FVEntropyPredicates

/-! ### Tadmor's Algebraic Characterization and Unique Numerical Entropy Flux -/

section AlgebraicLemma

/-- Tadmor's numerical entropy flux
`FNum(uMinus, uPlus) = {{F}} + {{ω}} ⬝ᵥ fNum(uMinus, uPlus) - {{ω ⬝ᵥ f}}`
uniquely associated with an entropy-conservative numerical flux `fNum`. -/
@[expose] noncomputable def tadmorNumericalEntropyFlux {n : ℕ}
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (uMinus uPlus : Fin n → ℝ) : ℝ :=
  scalarMean (F uMinus) (F uPlus) +
    vecMean (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
    scalarMean (ω uMinus ⬝ᵥ f uMinus) (ω uPlus ⬝ᵥ f uPlus)

theorem tadmorNumericalEntropyFlux_def {n : ℕ}
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    tadmorNumericalEntropyFlux ω f F fNum = fun uMinus uPlus ↦
      scalarMean (F uMinus) (F uPlus) +
        vecMean (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
        scalarMean (ω uMinus ⬝ᵥ f uMinus) (ω uPlus ⬝ᵥ f uPlus) := rfl

@[simp, grind =]
theorem tadmorNumericalEntropyFlux_apply {n : ℕ}
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (uMinus uPlus : Fin n → ℝ) :
    tadmorNumericalEntropyFlux ω f F fNum uMinus uPlus =
      scalarMean (F uMinus) (F uPlus) +
        vecMean (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
        scalarMean (ω uMinus ⬝ᵥ f uMinus) (ω uPlus ⬝ᵥ f uPlus) := rfl

/-- Representation of `tadmorNumericalEntropyFlux` via the Tadmor flux potential `ψ`:
`FNum(uMinus, uPlus) = {{ω}} ⬝ᵥ fNum(uMinus, uPlus) - {{ψ}}`. -/
theorem tadmorNumericalEntropyFlux_eq_sub_fluxPotential {n : ℕ}
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (uMinus uPlus : Fin n → ℝ) :
    tadmorNumericalEntropyFlux ω f F fNum uMinus uPlus =
      vecMean (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
        scalarMean (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) := by
  simp only [tadmorNumericalEntropyFlux_apply, fluxPotential_apply, scalarMean_apply]
  ring

/-- Consistency of `tadmorNumericalEntropyFlux` with `F` whenever `fNum` is consistent with `f`. -/
theorem isConsistentFlux_tadmorNumericalEntropyFlux {n : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hcons : IsConsistentFlux Y f fNum) :
    IsConsistentFlux Y F (tadmorNumericalEntropyFlux ω f F fNum) := by
  rw [isConsistentFlux_iff]
  intro u hu
  rw [tadmorNumericalEntropyFlux_apply, hcons.apply hu, vecMean_self, scalarMean_self,
    scalarMean_self]
  ring

/-- Symmetry of `tadmorNumericalEntropyFlux` whenever `fNum` is symmetric on `Y`. -/
theorem isSymmetricFlux_tadmorNumericalEntropyFlux {n : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hsym : IsSymmetricFlux Y fNum) :
    IsSymmetricFlux Y (tadmorNumericalEntropyFlux ω f F fNum) := by
  rw [isSymmetricFlux_iff]
  intro u hu v hv
  rw [tadmorNumericalEntropyFlux_apply, tadmorNumericalEntropyFlux_apply, hsym.apply hu hv,
    scalarMean_comm (F u) (F v), vecMean_comm (ω u) (ω v),
    scalarMean_comm (ω u ⬝ᵥ f u) (ω v ⬝ᵥ f v)]

/-- Exact algebraic decomposition of the conservative cell entropy excess in terms of the two
adjacent interface Tadmor residuals. -/
theorem tadmor_cell_excess_eq {n : ℕ}
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (uMinus u0 uPlus : Fin n → ℝ) :
    ω u0 ⬝ᵥ (fNum u0 uPlus - fNum uMinus u0) -
        (tadmorNumericalEntropyFlux ω f F fNum u0 uPlus -
          tadmorNumericalEntropyFlux ω f F fNum uMinus u0) =
      2⁻¹ * (((ω uPlus ⬝ᵥ f uPlus - F uPlus) - (ω u0 ⬝ᵥ f u0 - F u0)) -
          (ω uPlus - ω u0) ⬝ᵥ fNum u0 uPlus) +
        2⁻¹ * (((ω u0 ⬝ᵥ f u0 - F u0) - (ω uMinus ⬝ᵥ f uMinus - F uMinus)) -
          (ω u0 - ω uMinus) ⬝ᵥ fNum uMinus u0) := by
  simp only [tadmorNumericalEntropyFlux_apply, vecMean_dotProduct, scalarMean_apply,
    dotProduct_sub, sub_dotProduct]
  ring

/-- Purely algebraic Tadmor inequality characterization (without convexity of the entropy or
openness of `Y`): a consistent numerical entropy flux `FNum` satisfies the three-point cell
inequality on `Y` if and only if `fNum` satisfies Tadmor's two-point shuffle inequality on `Y`. -/
theorem algebraic_lemma_ineq {n : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hcons : IsConsistentFlux Y f fNum) :
    (∃ FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ,
        IsConsistentFlux Y F FNum ∧
          ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
            FNum u0 uPlus - FNum uMinus u0 ≤ ω u0 ⬝ᵥ (fNum u0 uPlus - fNum uMinus u0)) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        (ω uPlus - ω uMinus) ⬝ᵥ fNum uMinus uPlus ≤
          (ω uPlus ⬝ᵥ f uPlus - F uPlus) - (ω uMinus ⬝ᵥ f uMinus - F uMinus) := by
  refine ⟨fun ⟨FNum, hFcons, hcell⟩ uMinus huM uPlus huP ↦ ?_, fun htad ↦ ?_⟩
  · have hM := hcell uMinus huM uMinus huM uPlus huP
    have hP := hcell uMinus huM uPlus huP uPlus huP
    rw [hcons.apply huM, hFcons.apply huM, dotProduct_sub] at hM
    rw [hcons.apply huP, hFcons.apply huP, dotProduct_sub] at hP
    rw [sub_dotProduct]
    linarith
  · refine ⟨tadmorNumericalEntropyFlux ω f F fNum,
      isConsistentFlux_tadmorNumericalEntropyFlux hcons, fun uMinus huM u0 hu0 uPlus huP ↦ ?_⟩
    have hR := htad u0 hu0 uPlus huP
    have hL := htad uMinus huM u0 hu0
    have hex := tadmor_cell_excess_eq ω f F fNum uMinus u0 uPlus
    linarith

/-- Uniqueness of the numerical entropy flux in Tadmor's algebraic characterization: any consistent
`FNum` satisfying the three-point cell identity with equality on `Y` coincides with
`tadmorNumericalEntropyFlux` on `Y × Y`. -/
theorem algebraic_lemma_unique_entropyFlux {n : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hcons : IsConsistentFlux Y f fNum) (hFcons : IsConsistentFlux Y F FNum)
    (heq : ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
      ω u0 ⬝ᵥ (fNum u0 uPlus - fNum uMinus u0) = FNum u0 uPlus - FNum uMinus u0) :
    ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
      FNum uMinus uPlus = tadmorNumericalEntropyFlux ω f F fNum uMinus uPlus := by
  intro uMinus huM uPlus huP
  have hM := heq uMinus huM uMinus huM uPlus huP
  have hP := heq uMinus huM uPlus huP uPlus huP
  rw [hcons.apply huM, hFcons.apply huM, dotProduct_sub] at hM
  rw [hcons.apply huP, hFcons.apply huP, dotProduct_sub] at hP
  rw [tadmorNumericalEntropyFlux_apply, vecMean_dotProduct, scalarMean_apply, scalarMean_apply,
    scalarMean_apply]
  linarith

/-- Purely algebraic Tadmor equality characterization: a consistent numerical entropy flux `FNum`
satisfies the three-point cell identity with equality on `Y` if and only if `fNum` satisfies
Tadmor's two-point shuffle condition with equality on `Y`. -/
theorem algebraic_lemma_eq {n : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hcons : IsConsistentFlux Y f fNum) :
    (∃ FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ,
        IsConsistentFlux Y F FNum ∧
          ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
            ω u0 ⬝ᵥ (fNum u0 uPlus - fNum uMinus u0) = FNum u0 uPlus - FNum uMinus u0) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        (ω uPlus - ω uMinus) ⬝ᵥ fNum uMinus uPlus =
          (ω uPlus ⬝ᵥ f uPlus - F uPlus) - (ω uMinus ⬝ᵥ f uMinus - F uMinus) := by
  refine ⟨fun ⟨FNum, hFcons, hcell⟩ uMinus huM uPlus huP ↦ ?_, fun htad ↦ ?_⟩
  · have hM := hcell uMinus huM uMinus huM uPlus huP
    have hP := hcell uMinus huM uPlus huP uPlus huP
    rw [hcons.apply huM, hFcons.apply huM, dotProduct_sub] at hM
    rw [hcons.apply huP, hFcons.apply huP, dotProduct_sub] at hP
    rw [sub_dotProduct]
    linarith
  · refine ⟨tadmorNumericalEntropyFlux ω f F fNum,
      isConsistentFlux_tadmorNumericalEntropyFlux hcons, fun uMinus huM u0 hu0 uPlus huP ↦ ?_⟩
    have hR := htad u0 hu0 uPlus huP
    have hL := htad uMinus huM u0 hu0
    have hex := tadmor_cell_excess_eq ω f F fNum uMinus u0 uPlus
    linarith

end AlgebraicLemma

/-! ### Candidate Entropy Flux Counterexample and Pressure-Equilibrium Shuffle Reduction -/

section Remarks

/-- Candidate numerical entropy flux `{{ω}} ⬝ᵥ fNum(uMinus, uPlus) - ψ({{ω}})` evaluating the
entropy potential at the arithmetic mean of the entropy variables rather than taking the mean of
the entropy potentials. -/
@[expose] noncomputable def abgrallCandidateEntropyFlux {n : ℕ}
    (ω : (Fin n → ℝ) → (Fin n → ℝ)) (ψOfOmega : (Fin n → ℝ) → ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (uMinus uPlus : Fin n → ℝ) : ℝ :=
  vecMean (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
    ψOfOmega (vecMean (ω uMinus) (ω uPlus))

theorem abgrallCandidateEntropyFlux_def {n : ℕ}
    (ω : (Fin n → ℝ) → (Fin n → ℝ)) (ψOfOmega : (Fin n → ℝ) → ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    abgrallCandidateEntropyFlux ω ψOfOmega fNum = fun uMinus uPlus ↦
      vecMean (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
        ψOfOmega (vecMean (ω uMinus) (ω uPlus)) := rfl

@[simp, grind =]
theorem abgrallCandidateEntropyFlux_apply {n : ℕ}
    (ω : (Fin n → ℝ) → (Fin n → ℝ)) (ψOfOmega : (Fin n → ℝ) → ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (uMinus uPlus : Fin n → ℝ) :
    abgrallCandidateEntropyFlux ω ψOfOmega fNum uMinus uPlus =
      vecMean (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
        ψOfOmega (vecMean (ω uMinus) (ω uPlus)) := rfl

/-- When `ψOfOmega (ω u) = fluxPotential f F ω u` on `Y` and `fNum` is consistent with `f`,
`abgrallCandidateEntropyFlux` is consistent with `F` on `Y`. -/
theorem isConsistentFlux_abgrallCandidateEntropyFlux {n : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F ψOfOmega : (Fin n → ℝ) → ℝ}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hcons : IsConsistentFlux Y f fNum)
    (hψ : ∀ u ∈ Y, ψOfOmega (ω u) = fluxPotential f F ω u) :
    IsConsistentFlux Y F (abgrallCandidateEntropyFlux ω ψOfOmega fNum) := by
  rw [isConsistentFlux_iff]
  intro u hu
  rw [abgrallCandidateEntropyFlux_apply, vecMean_self, hcons.apply hu, hψ u hu,
    dotProduct_sub_fluxPotential]

/-- For Burgers' equation with square entropy (`ω = id`, `ψ(w) = w³ / 6`) and Tadmor's EC flux
`burgersECFlux`, `abgrallCandidateEntropyFlux` disagrees with `tadmorNumericalEntropyFlux` at the
interface states `uMinus = 0` and `uPlus = 2`. -/
theorem abgrallCandidateEntropyFlux_burgers_ne_tadmor :
    abgrallCandidateEntropyFlux id (fluxPotential burgersFlux burgersEntropyFlux id)
        burgersECFlux (fun _ ↦ 0) (fun _ ↦ 2) ≠
      tadmorNumericalEntropyFlux id burgersFlux burgersEntropyFlux
        burgersECFlux (fun _ ↦ 0) (fun _ ↦ 2) := by
  rw [abgrallCandidateEntropyFlux_apply, tadmorNumericalEntropyFlux_eq_sub_fluxPotential,
    fluxPotential_burgers, fluxPotential_burgers, fluxPotential_burgers]
  simp only [vecMean_apply, scalarMean_apply, dotProduct, burgersECFlux_apply, id_eq,
    Fin.sum_univ_one, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Fin.isValue]
  norm_num

/-- Although `burgersECFlux` is entropy-conservative and `abgrallCandidateEntropyFlux` is
consistent with `burgersEntropyFlux`, `abgrallCandidateEntropyFlux` violates even the three-point
entropy-stability inequality (and hence equality) on `Set.univ`. -/
theorem not_abgrallCandidateEntropyFlux_burgers_cell_ineq :
    ¬ ∀ uMinus ∈ (Set.univ : Set (Fin 1 → ℝ)), ∀ u0 ∈ (Set.univ : Set (Fin 1 → ℝ)),
        ∀ uPlus ∈ (Set.univ : Set (Fin 1 → ℝ)),
          abgrallCandidateEntropyFlux id (fluxPotential burgersFlux burgersEntropyFlux id)
              burgersECFlux u0 uPlus -
            abgrallCandidateEntropyFlux id (fluxPotential burgersFlux burgersEntropyFlux id)
              burgersECFlux uMinus u0 ≤
            id u0 ⬝ᵥ (burgersECFlux u0 uPlus - burgersECFlux uMinus u0) := by
  intro hcell
  have h := hcell (fun _ ↦ 0) trivial (fun _ ↦ 0) trivial (fun _ ↦ 2) trivial
  rw [abgrallCandidateEntropyFlux_apply, abgrallCandidateEntropyFlux_apply,
    fluxPotential_burgers, fluxPotential_burgers] at h
  simp [vecMean_apply, dotProduct, burgersECFlux_apply] at h
  norm_num at h

/-- Consequently, `abgrallCandidateEntropyFlux` cannot serve as the numerical entropy flux in the
three-point entropy-conservation identity for `burgersECFlux`. -/
theorem not_abgrallCandidateEntropyFlux_burgers_cell_eq :
    ¬ ∀ uMinus ∈ (Set.univ : Set (Fin 1 → ℝ)), ∀ u0 ∈ (Set.univ : Set (Fin 1 → ℝ)),
        ∀ uPlus ∈ (Set.univ : Set (Fin 1 → ℝ)),
          id u0 ⬝ᵥ (burgersECFlux u0 uPlus - burgersECFlux uMinus u0) =
            abgrallCandidateEntropyFlux id (fluxPotential burgersFlux burgersEntropyFlux id)
                burgersECFlux u0 uPlus -
              abgrallCandidateEntropyFlux id (fluxPotential burgersFlux burgersEntropyFlux id)
                burgersECFlux uMinus u0 := by
  intro heq
  exact not_abgrallCandidateEntropyFlux_burgers_cell_ineq fun uMinus huM u0 hu0 uPlus huP ↦
    (heq uMinus huM u0 hu0 uPlus huP).symm.le

/-- Reduction of the local half-point equilibrium condition
`ω u0 ⬝ᵥ (ρNum u0 uPlus - ρNum uMinus u0) = eNum u0 uPlus - eNum uMinus u0` directly to Tadmor's
two-point shuffle condition via `algebraic_lemma_eq`. -/
theorem pressure_equilibrium_iff {n : ℕ} {Y : Set (Fin n → ℝ)}
    {ω ρ : (Fin n → ℝ) → (Fin n → ℝ)} {e : (Fin n → ℝ) → ℝ}
    {ρNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hcons : IsConsistentFlux Y ρ ρNum) :
    (∃ eNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ,
        IsConsistentFlux Y e eNum ∧
          ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
            ω u0 ⬝ᵥ (ρNum u0 uPlus - ρNum uMinus u0) = eNum u0 uPlus - eNum uMinus u0) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        vecJump (ω uMinus) (ω uPlus) ⬝ᵥ ρNum uMinus uPlus =
          scalarJump (fluxPotential ρ e ω uMinus) (fluxPotential ρ e ω uPlus) := by
  simpa only [vecJump_apply, scalarJump_apply, fluxPotential_apply] using
    algebraic_lemma_eq (ω := ω) (f := ρ) (F := e) hcons

/-- Single-species scalar form of the half-point pressure-equilibrium condition
`dedρ u0 * (ρNum u0 uPlus - ρNum uMinus u0) = ρeNum u0 uPlus - ρeNum uMinus u0` on any state set
`Y : Set (Fin (n + 1) → ℝ)`, reduced directly to `pressure_equilibrium_iff` (and hence
`algebraic_lemma_eq`). -/
theorem scalar_pressure_equilibrium_iff {n : ℕ} {Y : Set (Fin (n + 1) → ℝ)}
    {dedρ ρ ρe : (Fin (n + 1) → ℝ) → ℝ}
    {ρNum : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ}
    (hcons : IsConsistentFlux Y ρ ρNum) :
    (∃ ρeNum : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ,
        IsConsistentFlux Y ρe ρeNum ∧
          ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
            dedρ u0 * (ρNum u0 uPlus - ρNum uMinus u0) = ρeNum u0 uPlus - ρeNum uMinus u0) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        scalarJump (dedρ uMinus) (dedρ uPlus) * ρNum uMinus uPlus =
          scalarJump (dedρ uMinus * ρ uMinus - ρe uMinus)
            (dedρ uPlus * ρ uPlus - ρe uPlus) := by
  let embed : ℝ → (Fin (n + 1) → ℝ) := fun a i ↦ if i = 0 then a else 0
  have hdot : ∀ a b : ℝ, embed a ⬝ᵥ embed b = a * b := by
    intro a b
    simp [embed, dotProduct]
  have hsub : ∀ a b : ℝ, embed a - embed b = embed (a - b) := by
    intro a b
    ext i
    simp only [embed, Pi.sub_apply]
    split_ifs <;> ring
  have hconsVec :
      IsConsistentFlux Y (fun u ↦ embed (ρ u)) (fun uM uP ↦ embed (ρNum uM uP)) := by
    rw [isConsistentFlux_iff]
    intro u hu
    rw [hcons.apply hu]
  have hpe := pressure_equilibrium_iff (ω := fun u ↦ embed (dedρ u)) (e := ρe) hconsVec
  simpa only [vecJump_apply, scalarJump_apply, fluxPotential_apply, hsub, hdot] using hpe

end Remarks

/-! ### Tadmor's Theorem for Conservative Finite-Volume Schemes -/

section TadmorTheorem

/-- Necessary and sufficient characterization of entropy stability for a conservative three-point
finite-volume scheme `fvConsCellRHS Δx fNum` without assuming convexity of the entropy or symmetry
of `fNum`. -/
theorem fvCons_isFVEntropyStable_iff {n : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hcons : IsConsistentFlux Y f fNum) :
    IsFVEntropyStable Y ω F (fun Δx ↦ fvConsCellRHS Δx fNum) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus ≤
          scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) := by
  simp_rw [fvConsCellRHS_def]
  rw [isFVEntropyStable_neg_inv_smul_iff, algebraic_lemma_ineq hcons]
  simp only [vecJump_apply, scalarJump_apply, fluxPotential_apply]

/-- Necessary and sufficient characterization of entropy conservation for a conservative
three-point finite-volume scheme `fvConsCellRHS Δx fNum` without assuming convexity of the entropy
or symmetry of `fNum`. -/
theorem fvCons_isFVEntropyConservative_iff {n : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hcons : IsConsistentFlux Y f fNum) :
    IsFVEntropyConservative Y ω F (fun Δx ↦ fvConsCellRHS Δx fNum) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus =
          scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) := by
  simp_rw [fvConsCellRHS_def]
  rw [isFVEntropyConservative_neg_inv_smul_iff, algebraic_lemma_eq hcons]
  simp only [vecJump_apply, scalarJump_apply, fluxPotential_apply]

/-- For a consistent numerical flux `fNum`, three-point finite-volume entropy stability of
`fvConsCellRHS` is equivalent to `IsEntropyStableFlux Y f F ω fNum`. -/
theorem fvCons_isFVEntropyStable_iff_isEntropyStableFlux {n : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hcons : IsConsistentFlux Y f fNum) :
    IsFVEntropyStable Y ω F (fun Δx ↦ fvConsCellRHS Δx fNum) ↔
      IsEntropyStableFlux Y f F ω fNum := by
  rw [fvCons_isFVEntropyStable_iff hcons, isEntropyStableFlux_iff]
  simp only [vecJump_apply, scalarJump_apply, hcons, true_and]

/-- Every symmetric entropy-conservative two-point flux `IsEntropyConservativeFlux` yields an
entropy-conservative three-point finite-volume scheme `fvConsCellRHS`. -/
theorem fvCons_isFVEntropyConservative_of_isEntropyConservativeFlux {n : ℕ}
    {Y : Set (Fin n → ℝ)} {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {fEC : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hEC : IsEntropyConservativeFlux Y f F ω fEC) :
    IsFVEntropyConservative Y ω F (fun Δx ↦ fvConsCellRHS Δx fEC) := by
  rw [fvCons_isFVEntropyConservative_iff hEC.isConsistent]
  intro uMinus huM uPlus huP
  rw [vecJump_apply, scalarJump_apply]
  exact hEC.tadmor_eq_right_sub_left huM huP

/-- For a consistent and symmetric numerical flux `fNum`, three-point finite-volume entropy
conservation of `fvConsCellRHS` is equivalent to `IsEntropyConservativeFlux Y f F ω fNum`. -/
theorem fvCons_isFVEntropyConservative_iff_isEntropyConservativeFlux {n : ℕ}
    {Y : Set (Fin n → ℝ)} {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hcons : IsConsistentFlux Y f fNum) (hsym : IsSymmetricFlux Y fNum) :
    IsFVEntropyConservative Y ω F (fun Δx ↦ fvConsCellRHS Δx fNum) ↔
      IsEntropyConservativeFlux Y f F ω fNum := by
  refine ⟨fun hFV ↦ ?_, fun hEC ↦ fvCons_isFVEntropyConservative_of_isEntropyConservativeFlux hEC⟩
  rw [fvCons_isFVEntropyConservative_iff hcons] at hFV
  rw [isEntropyConservativeFlux_iff]
  refine ⟨hcons, hsym, fun u hu v hv ↦ ?_⟩
  have h := hFV u hu v hv
  rw [vecJump_apply, scalarJump_apply] at h
  have hneg : ω u - ω v = -(ω v - ω u) := by abel
  rw [hneg, neg_dotProduct, h]
  ring

end TadmorTheorem

end Papers.arxiv_2603_18978
