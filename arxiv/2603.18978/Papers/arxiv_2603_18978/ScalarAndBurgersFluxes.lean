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

public import Papers.arxiv_2603_18978.NonconservativeSystems

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy-Conservative Fluxes for Advection, Coupled Burgers, and Monomial Equations

Formalization of Sections 4.1–4.3 of Artiano–Ranocha (`arXiv:2603.18978` v1) under standard Lean
axioms (`4_construct_entropy_fluxes.tex`, lines 6–214):

* **Section 4.1**: augmented variable-coefficient advection (`varAdvDomain`, `varAdvH`,
  `varAdvG`, `varAdvEntropy`, `varAdvEntropyFlux`, `varAdvEntropyVar`,
  `varAdv_isNCConvexEntropyConservative`, `varAdv_fvNCConvex_isFVEntropyConservative`,
  `varAdv_fvNCConvexCellRHS_zero`, `varAdv_fvNCConvexCellRHS_one`).
* **Section 4.2**: coupled Burgers' equation
  (`coupledBurgers_isNCConvexEntropyConservative_iff`, `coupledBurgers_fvNCConvexCellRHS_coord`,
  `coupledBurgers_sum_eq_burgersEC`).
* **Section 4.3**: general monomial
  obstruction (`not_exists_alpha_hNum_even_monomial`), jump-mean and geometric-sum identities,
  fluctuation characterization, erratum counterexamples and sharp repairs (`monomialFluctPaper`,
  `monomialFluctOddN`, `monomialFluctOddM`), and the rewritten monomial scheme (`ec2MonomialFlux`,
  `ec2_monomial_isNCConvexEntropyConservative`, `ec2_monomial_fvNCConvex_isFVEntropyConservative`).

## Formalization Notes

In `arXiv:2603.18978v3` (`4_construct_entropy_fluxes.tex`, lines 176–181, Theorem 4.1 /
Eq. (111)), `monomialFluctPaper` is stated for all `m ∈ ℕ` and odd `n`. It instead
holds when `m` is odd and `n` is even (`monomialFluctPaper_isFVEntropyConservative`), while for
odd `n` it fails for both even `m` (`m = 2, n = 1`) and odd `m` (`m = 1, n = 1`). The factorized
fluctuations `monomialFluctOddN` (all `m`, odd `n`) and `monomialFluctOddM` (odd `m`, all `n`)
provide the sharp entropy-conservative repairs.
-/

public section

namespace Papers.arxiv_2603_18978

open NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### Variable-Coefficient Linear Advection -/

section VariableCoefficientAdvection

/-- Admissible state domain `{(u, a) | a > 0}` for augmented variable-coefficient advection. -/
@[expose] def varAdvDomain : Set (Fin 2 → ℝ) := {w | 0 < w 1}
theorem varAdvDomain_def : varAdvDomain = {w : Fin 2 → ℝ | 0 < w 1} := rfl
@[simp, grind =] theorem mem_varAdvDomain_iff (w : Fin 2 → ℝ) : w ∈ varAdvDomain ↔ 0 < w 1 :=
  Iff.rfl

/-- Nonconservative matrix `H(u, a) = [[a], [0]]` for variable-coefficient advection. -/
@[expose] def varAdvH (w : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 1) ℝ := !![w 1; 0]
theorem varAdvH_def : varAdvH = fun w : Fin 2 → ℝ ↦ !![w 1; 0] := rfl
@[simp, grind =] theorem varAdvH_apply (w : Fin 2 → ℝ) : varAdvH w = !![w 1; 0] := rfl

/-- Nonconservative argument `g(u, a) = ![u]` for variable-coefficient advection. -/
@[expose] def varAdvG (w : Fin 2 → ℝ) : Fin 1 → ℝ := ![w 0]
theorem varAdvG_def : varAdvG = fun w : Fin 2 → ℝ ↦ ![w 0] := rfl
@[simp, grind =] theorem varAdvG_apply (w : Fin 2 → ℝ) : varAdvG w = ![w 0] := rfl

/-- Energy-type entropy `U(u, a) = u² / a` for variable-coefficient advection. -/
@[expose] noncomputable def varAdvEntropy (w : Fin 2 → ℝ) : ℝ := (w 0) ^ 2 / w 1
theorem varAdvEntropy_def : varAdvEntropy = fun w : Fin 2 → ℝ ↦ (w 0) ^ 2 / w 1 := rfl
@[simp, grind =]
theorem varAdvEntropy_apply (w : Fin 2 → ℝ) : varAdvEntropy w = (w 0) ^ 2 / w 1 := rfl

/-- Entropy flux `F(u, a) = u²` for variable-coefficient advection. -/
@[expose] def varAdvEntropyFlux (w : Fin 2 → ℝ) : ℝ := (w 0) ^ 2
theorem varAdvEntropyFlux_def : varAdvEntropyFlux = fun w : Fin 2 → ℝ ↦ (w 0) ^ 2 := rfl
@[simp, grind =]
theorem varAdvEntropyFlux_apply (w : Fin 2 → ℝ) : varAdvEntropyFlux w = (w 0) ^ 2 := rfl

/-- Entropy variables `ω(u, a) = (2 u / a, -(u² / a²))` for variable-coefficient advection. -/
@[expose] noncomputable def varAdvEntropyVar (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![2 * w 0 / w 1, -((w 0) ^ 2 / (w 1) ^ 2)]
theorem varAdvEntropyVar_def :
    varAdvEntropyVar = fun w : Fin 2 → ℝ ↦ ![2 * w 0 / w 1, -((w 0) ^ 2 / (w 1) ^ 2)] := rfl
@[simp, grind =] theorem varAdvEntropyVar_apply (w : Fin 2 → ℝ) :
    varAdvEntropyVar w = ![2 * w 0 / w 1, -((w 0) ^ 2 / (w 1) ^ 2)] := rfl

/-- On `varAdvDomain`, the product `H(u, a)ᵀ ω(u, a)` simplifies to `![2 u]`. -/
theorem varAdv_entropyVar_mul_H {w : Fin 2 → ℝ} (hw : w ∈ varAdvDomain) :
    (varAdvH w)ᵀ *ᵥ varAdvEntropyVar w = ![2 * w 0] := by
  have ha : w 1 ≠ 0 := ne_of_gt hw
  ext i; fin_cases i
  simp only [varAdvH_apply, varAdvEntropyVar_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
  field_simp; ring

/-- The entropy flux potential for variable-coefficient advection is `ψ(u, a) = -u²`. -/
theorem varAdv_fluxPotential (w : Fin 2 → ℝ) :
    fluxPotential (fun _ ↦ 0) varAdvEntropyFlux varAdvEntropyVar w = -((w 0) ^ 2) := by
  simp only [fluxPotential_apply, varAdvEntropyFlux_apply, dotProduct_zero, zero_sub]

/-- At `α = 0`, variable-coefficient advection satisfies `IsNCConvexEntropyConservative` on
`varAdvDomain` for any matrix flux `HNum`. -/
theorem varAdv_isNCConvexEntropyConservative
    (HNum : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 1) ℝ) :
    IsNCConvexEntropyConservative varAdvDomain 0 varAdvEntropyVar (fun _ ↦ 0)
      varAdvEntropyFlux varAdvH varAdvG (fun _ _ ↦ 0) HNum := by
  rw [isNCConvexEntropyConservative_iff]
  intro uM huM uP huP
  rw [dotProduct_zero, varAdv_entropyVar_mul_H huM, varAdv_entropyVar_mul_H huP,
    varAdv_fluxPotential, varAdv_fluxPotential]
  simp only [vecMean_apply, vecJump_apply, scalarJump_apply, varAdvG_apply, zero_mul, sub_zero,
    Fin.sum_univ_one, dotProduct, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero,
    smul_eq_mul, Fin.isValue]
  ring

/-- The variable-coefficient advection scheme at `α = 0` is entropy-conservative on
`varAdvDomain`. -/
theorem varAdv_fvNCConvex_isFVEntropyConservative
    (HNum : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 1) ℝ) :
    IsFVEntropyConservative varAdvDomain varAdvEntropyVar varAdvEntropyFlux
      (fun Δx ↦ fvNCConvexCellRHS Δx 0 (fun _ _ ↦ 0) varAdvH HNum varAdvG) := by
  have hcons : IsConsistentFlux varAdvDomain (fun _ : Fin 2 → ℝ ↦ (0 : Fin 2 → ℝ))
      (fun _ _ ↦ (0 : Fin 2 → ℝ)) := by rw [isConsistentFlux_iff]; intro _ _; rfl
  rw [th_ec_linear_combination_ec 0 varAdvH varAdvG HNum hcons]
  exact varAdv_isNCConvexEntropyConservative HNum

/-- Component `0` of the variable-coefficient advection semi-discretization in jump form. -/
theorem varAdv_fvNCConvexCellRHS_zero_eq_jumps
    (HNum : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 1) ℝ)
    (Δx : ℝ) (uMinus u0 uPlus : Fin 2 → ℝ) :
    fvNCConvexCellRHS Δx 0 (fun _ _ ↦ 0) varAdvH HNum varAdvG uMinus u0 uPlus 0 =
      -(Δx⁻¹) * (u0 1 * (scalarJump (u0 0) (uPlus 0) + scalarJump (uMinus 0) (u0 0)) / 2) := by
  simp only [fvNCConvexCellRHS_apply, varAdvH_apply, varAdvG_apply, vecJump_apply,
    scalarJump_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul, Fin.isValue]
  ring

/-- Component `0` of the variable-coefficient advection semi-discretization equals the central
difference `-(Δx⁻¹) * (a_i * (u_{i+1} - u_{i-1}) / 2)`. -/
theorem varAdv_fvNCConvexCellRHS_zero
    (HNum : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 1) ℝ)
    (Δx : ℝ) (uMinus u0 uPlus : Fin 2 → ℝ) :
    fvNCConvexCellRHS Δx 0 (fun _ _ ↦ 0) varAdvH HNum varAdvG uMinus u0 uPlus 0 =
      -(Δx⁻¹) * (u0 1 * (uPlus 0 - uMinus 0) / 2) := by
  rw [varAdv_fvNCConvexCellRHS_zero_eq_jumps, scalarJump_add_scalarJump]

/-- Component `1` of the variable-coefficient advection semi-discretization vanishes identically. -/
theorem varAdv_fvNCConvexCellRHS_one
    (HNum : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 1) ℝ)
    (Δx : ℝ) (uMinus u0 uPlus : Fin 2 → ℝ) :
    fvNCConvexCellRHS Δx 0 (fun _ _ ↦ 0) varAdvH HNum varAdvG uMinus u0 uPlus 1 = 0 := by
  simp only [fvNCConvexCellRHS_apply, varAdvH_apply, varAdvG_apply, vecJump_apply, Pi.smul_apply,
    Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, Fin.isValue]
  ring

end VariableCoefficientAdvection

/-! ### Coupled Burgers' Equation -/

section CoupledBurgers

/-- Quadratic entropy `U(u, v) = (u + v)² / 2` for the coupled Burgers system. -/
@[expose] noncomputable def coupledBurgersEntropy (u : Fin 2 → ℝ) : ℝ := (u 0 + u 1) ^ 2 / 2
theorem coupledBurgersEntropy_def :
    coupledBurgersEntropy = fun u : Fin 2 → ℝ ↦ (u 0 + u 1) ^ 2 / 2 := rfl
@[simp, grind =] theorem coupledBurgersEntropy_apply (u : Fin 2 → ℝ) :
    coupledBurgersEntropy u = (u 0 + u 1) ^ 2 / 2 := rfl

/-- Cubic entropy flux `F(u, v) = (u + v)³ / 3` for the coupled Burgers system. -/
@[expose] noncomputable def coupledBurgersEntropyFlux (u : Fin 2 → ℝ) : ℝ := (u 0 + u 1) ^ 3 / 3
theorem coupledBurgersEntropyFlux_def :
    coupledBurgersEntropyFlux = fun u : Fin 2 → ℝ ↦ (u 0 + u 1) ^ 3 / 3 := rfl
@[simp, grind =] theorem coupledBurgersEntropyFlux_apply (u : Fin 2 → ℝ) :
    coupledBurgersEntropyFlux u = (u 0 + u 1) ^ 3 / 3 := rfl

/-- Entropy flux potential `ψ(u, v) = -(u + v)³ / 3` for the coupled Burgers system. -/
theorem coupledBurgers_fluxPotential (u : Fin 2 → ℝ) :
    fluxPotential (fun _ ↦ 0) coupledBurgersEntropyFlux (fun w _ ↦ w 0 + w 1) u =
      -((u 0 + u 1) ^ 3 / 3) := by
  simp only [fluxPotential_apply, coupledBurgersEntropyFlux_apply, dotProduct_zero, zero_sub]

/-- For coupled Burgers with `H^num = diag({{u}}, {{v}})`, two-point entropy conservation holds
if and only if `α = 2 / 3`. -/
theorem coupledBurgers_isNCConvexEntropyConservative_iff (α : ℝ) :
    IsNCConvexEntropyConservative (Set.univ : Set (Fin 2 → ℝ)) α
        (fun u _ ↦ u 0 + u 1) (fun _ ↦ 0) coupledBurgersEntropyFlux
        (fun u ↦ Matrix.diagonal u) (fun u _ ↦ u 0 + u 1) (fun _ _ ↦ 0)
        (arithmeticMeanFlux fun u ↦ Matrix.diagonal u) ↔
      α = 2 / 3 := by
  refine ⟨fun hEC ↦ ?_, fun h ↦ h ▸ coupledBurgers_isNCConvexEntropyConservative⟩
  have h := hEC 0 trivial ![1, 0] trivial
  simp only [vecJump_apply, vecMean_apply, arithmeticMeanFlux_apply, scalarJump_apply,
    fluxPotential_apply, coupledBurgersEntropyFlux_apply, Fin.sum_univ_two, dotProduct,
    Matrix.mulVec, Matrix.diagonal_transpose, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne,
    ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue] at h
  linarith

/-- Explicit componentwise finite-volume scheme for coupled Burgers at `α = 2 / 3`. -/
theorem coupledBurgers_fvNCConvexCellRHS_coord (Δx : ℝ) (uMinus u0 uPlus : Fin 2 → ℝ)
    (i : Fin 2) :
    fvNCConvexCellRHS Δx (2 / 3) (fun _ _ ↦ 0) (fun u ↦ Matrix.diagonal u)
        (arithmeticMeanFlux fun u ↦ Matrix.diagonal u) (fun u _ ↦ u 0 + u 1) uMinus u0 uPlus i =
      -((2 / 3 : ℝ) * ((scalarMean (u0 i) (uPlus i) *
            scalarJump (u0 0 + u0 1) (uPlus 0 + uPlus 1) +
          scalarMean (uMinus i) (u0 i) *
            scalarJump (uMinus 0 + uMinus 1) (u0 0 + u0 1)) / (2 * Δx)) +
        (u0 i / 3) * ((scalarJump (u0 0 + u0 1) (uPlus 0 + uPlus 1) +
          scalarJump (uMinus 0 + uMinus 1) (u0 0 + u0 1)) / (2 * Δx))) := by
  simp only [fvNCConvexCellRHS_apply, arithmeticMeanFlux_apply, vecJump_apply, scalarMean_apply,
    scalarJump_apply, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.mulVec_diagonal, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, div_eq_mul_inv, mul_inv]
  ring

/-- Summing both components of the coupled Burgers scheme at `α = 2 / 3` recovers the split-form
Burgers finite-volume scheme `fvConsCellRHS Δx burgersECFlux` on `q = u + v`. -/
theorem coupledBurgers_sum_eq_burgersEC (Δx : ℝ) (uMinus u0 uPlus : Fin 2 → ℝ) :
    fvNCConvexCellRHS Δx (2 / 3) (fun _ _ ↦ 0) (fun u ↦ Matrix.diagonal u)
        (arithmeticMeanFlux fun u ↦ Matrix.diagonal u) (fun u _ ↦ u 0 + u 1) uMinus u0 uPlus 0 +
      fvNCConvexCellRHS Δx (2 / 3) (fun _ _ ↦ 0) (fun u ↦ Matrix.diagonal u)
        (arithmeticMeanFlux fun u ↦ Matrix.diagonal u) (fun u _ ↦ u 0 + u 1) uMinus u0 uPlus 1 =
      fvConsCellRHS Δx burgersECFlux (fun _ ↦ uMinus 0 + uMinus 1) (fun _ ↦ u0 0 + u0 1)
        (fun _ ↦ uPlus 0 + uPlus 1) 0 := by
  rw [coupledBurgers_fvNCConvexCellRHS_coord Δx uMinus u0 uPlus 0,
    coupledBurgers_fvNCConvexCellRHS_coord Δx uMinus u0 uPlus 1]
  simp only [fvConsCellRHS_apply, burgersECFlux_apply, scalarMean_apply, scalarJump_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv, mul_inv]
  ring

end CoupledBurgers

/-! ### General Polynomial Equation -/

section GeneralPolynomialEquation

/-- Fundamental jump-mean factorization:
`⟦u^(m+n+1)⟧ - {{u^(m+1)}} ⟦u^n⟧ = ⟦u^(m+1)⟧ {{u^n}}`. -/
theorem scalarJump_pow_sub_scalarMean_mul_scalarJump (m n : ℕ) (uM uP : ℝ) :
    scalarJump (uM ^ (m + n + 1)) (uP ^ (m + n + 1)) -
        scalarMean (uM ^ (m + 1)) (uP ^ (m + 1)) * scalarJump (uM ^ n) (uP ^ n) =
      scalarJump (uM ^ (m + 1)) (uP ^ (m + 1)) * scalarMean (uM ^ n) (uP ^ n) := by
  have hexp : m + n + 1 = (m + 1) + n := by omega
  rw [hexp, pow_add uM (m + 1) n, pow_add uP (m + 1) n, scalarJump_mul]; ring

/-- Alternating geometric sum identity:
`(uP + uM) * ∑_{j=0}^{k} (-1)^j uP^(k-j) uM^j = uP^(k+1) + (-1)^k uM^(k+1)`. -/
theorem add_mul_altGeomSum (k : ℕ) (uM uP : ℝ) :
    (uP + uM) * ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * uP ^ (k - j) * uM ^ j =
      uP ^ (k + 1) + (-1 : ℝ) ^ k * uM ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have hsplit : ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * uP ^ (k + 1 - j) * uM ^ j =
        uP * ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * uP ^ (k - j) * uM ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show k + 1 - j = k - j + 1 by omega, pow_succ]; ring
    rw [hsplit, mul_add, ← mul_assoc, mul_comm (uP + uM) uP, mul_assoc, ih,
      pow_succ (-1 : ℝ), pow_succ uP, pow_succ uM]; ring

/-- Standard geometric sum factorization:
`(uP - uM) * ∑_{j=0}^{k-1} uP^(k-1-j) uM^j = uP^k - uM^k`. -/
theorem sub_mul_geomSum (k : ℕ) (uM uP : ℝ) :
    (uP - uM) * ∑ j ∈ Finset.range k, uP ^ (k - 1 - j) * uM ^ j = uP ^ k - uM ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hsplit : ∑ j ∈ Finset.range k, uP ^ (k - j) * uM ^ j =
        uP * ∑ j ∈ Finset.range k, uP ^ (k - 1 - j) * uM ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have := Finset.mem_range.mp hj
      rw [show k - j = k - 1 - j + 1 by omega, pow_succ]; ring
    rw [hsplit, mul_add, ← mul_assoc, mul_comm (uP - uM) uP, mul_assoc, ih,
      pow_succ uP, pow_succ uM]; ring

private theorem altGeomSum_swap (r : ℕ) (uM uP : ℝ) :
    ∑ k ∈ Finset.range r, (-1 : ℝ) ^ k * uM ^ (r - 1 - k) * uP ^ k =
      (-1 : ℝ) ^ (r - 1) * ∑ k ∈ Finset.range r, (-1 : ℝ) ^ k * uP ^ (r - 1 - k) * uM ^ k := by
  rw [← Finset.sum_range_reflect (fun k ↦ (-1 : ℝ) ^ k * uM ^ (r - 1 - k) * uP ^ k) r,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have := Finset.mem_range.mp hk
  have hmul : (-1 : ℝ) ^ (r - 1 - k) * (-1 : ℝ) ^ k = (-1 : ℝ) ^ (r - 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hsign : (-1 : ℝ) ^ (r - 1 - k) = (-1 : ℝ) ^ (r - 1) * (-1 : ℝ) ^ k := by
    rw [← hmul]; linear_combination -((-1 : ℝ) ^ (r - 1 - k)) * hsq
  rw [show r - 1 - (r - 1 - k) = k by omega, hsign]; ring

private theorem altGeomSum_self_of_even {r : ℕ} (hr : Even r) (u : ℝ) :
    ∑ k ∈ Finset.range r, (-1 : ℝ) ^ k * u ^ (r - 1 - k) * u ^ k = 0 := by
  rcases r with _ | r
  · simp
  · have hodd : Odd r := by rcases hr with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
    have hswap := altGeomSum_swap (r + 1) u u
    simp only [Nat.add_sub_cancel, hodd.neg_one_pow] at hswap ⊢; linarith

private theorem altGeomSum_add (a b : ℕ) (uM uP : ℝ) :
    ∑ k ∈ Finset.range (a + b), (-1 : ℝ) ^ k * uP ^ (a + b - 1 - k) * uM ^ k =
      uP ^ b * (∑ k ∈ Finset.range a, (-1 : ℝ) ^ k * uP ^ (a - 1 - k) * uM ^ k) +
        (-1 : ℝ) ^ a * uM ^ a *
          ∑ k ∈ Finset.range b, (-1 : ℝ) ^ k * uP ^ (b - 1 - k) * uM ^ k := by
  rw [Finset.sum_range_add, Finset.mul_sum, Finset.mul_sum]; congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have := Finset.mem_range.mp hk
    rw [show a + b - 1 - k = (a - 1 - k) + b by omega, pow_add]; ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show a + b - 1 - (a + j) = b - 1 - j by omega, pow_add (-1 : ℝ), pow_add uM]; ring

private theorem geomSum_self (k : ℕ) (u : ℝ) :
    ∑ j ∈ Finset.range k, u ^ (k - 1 - j) * u ^ j = (k : ℝ) * u ^ (k - 1) := by
  have hterm : ∑ j ∈ Finset.range k, u ^ (k - 1 - j) * u ^ j =
      ∑ _j ∈ Finset.range k, u ^ (k - 1) := Finset.sum_congr rfl fun j hj ↦ by
    have := Finset.mem_range.mp hj; rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem geomSum_swap (k : ℕ) (uM uP : ℝ) :
    ∑ j ∈ Finset.range k, uM ^ (k - 1 - j) * uP ^ j =
      ∑ j ∈ Finset.range k, uP ^ (k - 1 - j) * uM ^ j := by
  rw [← Finset.sum_range_reflect (fun j ↦ uM ^ (k - 1 - j) * uP ^ j) k]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have := Finset.mem_range.mp hj; rw [show k - 1 - (k - 1 - j) = j by omega, mul_comm]

/-- Entropy flux `F(u) = (n / (m + n + 1)) u^(m + n + 1)` for `∂_t u + u^m ∂_x (u^n) = 0`. -/
@[expose] noncomputable def monomialEntropyFlux (m n : ℕ) (u : Fin 1 → ℝ) : ℝ :=
  ((n : ℝ) / ((m : ℝ) + (n : ℝ) + 1)) * (u 0) ^ (m + n + 1)
theorem monomialEntropyFlux_def (m n : ℕ) :
    monomialEntropyFlux m n = fun u : Fin 1 → ℝ ↦
      ((n : ℝ) / ((m : ℝ) + (n : ℝ) + 1)) * (u 0) ^ (m + n + 1) := rfl
@[simp, grind =] theorem monomialEntropyFlux_apply (m n : ℕ) (u : Fin 1 → ℝ) :
    monomialEntropyFlux m n u = ((n : ℝ) / ((m : ℝ) + (n : ℝ) + 1)) * (u 0) ^ (m + n + 1) := rfl

/-- Even-exponent obstruction: whenever `m` and `n` are even with `0 < n`, no `α ∈ ℝ` and matrix
flux `HNum` satisfy `IsNCConvexEntropyConservative` on `Set.univ` for `∂_t u + u^m ∂_x (u^n) = 0`,
as witnessed by `uMinus = ![-1]` and `uPlus = ![1]`. -/
theorem not_exists_alpha_hNum_even_monomial {m n : ℕ} (hm : Even m) (hn : Even n)
    (hn_pos : 0 < n) :
    ¬ ∃ (α : ℝ) (HNum : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ),
        IsNCConvexEntropyConservative (Set.univ : Set (Fin 1 → ℝ)) α
          id (fun _ ↦ 0) (monomialEntropyFlux m n) (fun u ↦ !![(u 0) ^ m])
          (fun u _ ↦ (u 0) ^ n) (fun _ _ ↦ 0) HNum := by
  rintro ⟨α, HNum, hEC⟩
  have h := hEC ![-1] trivial ![1] trivial
  have hodd : Odd (m + n + 1) := (hm.add hn).add_one
  simp only [vecJump_apply, vecMean_apply, scalarJump_apply, fluxPotential_apply,
    monomialEntropyFlux_apply, id_eq, Fin.sum_univ_one, dotProduct, Matrix.mulVec,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Fin.isValue, one_pow, hn.neg_one_pow,
    hodd.neg_one_pow] at h
  have hpos : (0 : ℝ) < (n : ℝ) / ((m : ℝ) + (n : ℝ) + 1) := by positivity
  linarith

/-- Fluctuation-form three-point semi-discretization for `∂_t u + u^m ∂_x (u^n) = 0`. -/
@[expose] noncomputable def monomialFluctCellRHS (m n : ℕ) (Δx α : ℝ) (fluct : ℝ → ℝ → ℝ)
    (uMinus u0 uPlus : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ -(Δx⁻¹) * ((α / 2) * (fluct (u0 0) (uPlus 0) + fluct (uMinus 0) (u0 0)) +
    ((1 - α) / 2) * ((u0 0) ^ m * scalarJump ((u0 0) ^ n) ((uPlus 0) ^ n) +
      (u0 0) ^ m * scalarJump ((uMinus 0) ^ n) ((u0 0) ^ n)))
theorem monomialFluctCellRHS_def (m n : ℕ) (Δx α : ℝ) (fluct : ℝ → ℝ → ℝ) :
    monomialFluctCellRHS m n Δx α fluct = fun uMinus u0 uPlus _ ↦
      -(Δx⁻¹) * ((α / 2) * (fluct (u0 0) (uPlus 0) + fluct (uMinus 0) (u0 0)) +
        ((1 - α) / 2) * ((u0 0) ^ m * scalarJump ((u0 0) ^ n) ((uPlus 0) ^ n) +
          (u0 0) ^ m * scalarJump ((uMinus 0) ^ n) ((u0 0) ^ n))) := rfl
@[simp, grind =] theorem monomialFluctCellRHS_apply (m n : ℕ) (Δx α : ℝ) (fluct : ℝ → ℝ → ℝ)
    (uMinus u0 uPlus : Fin 1 → ℝ) (i : Fin 1) :
    monomialFluctCellRHS m n Δx α fluct uMinus u0 uPlus i =
      -(Δx⁻¹) * ((α / 2) * (fluct (u0 0) (uPlus 0) + fluct (uMinus 0) (u0 0)) +
        ((1 - α) / 2) * ((u0 0) ^ m * scalarJump ((u0 0) ^ n) ((uPlus 0) ^ n) +
          (u0 0) ^ m * scalarJump ((uMinus 0) ^ n) ((u0 0) ^ n))) := rfl

/-- Necessary and sufficient characterization of finite-volume entropy conservation for
`monomialFluctCellRHS` whenever `fluct` vanishes on the diagonal. -/
theorem monomialFluct_isFVEntropyConservative_iff (m n : ℕ) (α : ℝ) {fluct : ℝ → ℝ → ℝ}
    (hdiag : ∀ u : ℝ, fluct u u = 0) :
    IsFVEntropyConservative (Set.univ : Set (Fin 1 → ℝ)) id (monomialEntropyFlux m n)
        (fun Δx ↦ monomialFluctCellRHS m n Δx α fluct) ↔
      ∀ uM uP : ℝ,
        α * scalarMean uM uP * fluct uM uP +
          (1 - α) * scalarMean (uM ^ (m + 1)) (uP ^ (m + 1)) * scalarJump (uM ^ n) (uP ^ n) =
        ((n : ℝ) / ((m : ℝ) + (n : ℝ) + 1)) *
          scalarJump (uM ^ (m + n + 1)) (uP ^ (m + n + 1)) := by
  let DPlus : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun uM uP _ ↦
    (α / 2) * fluct (uM 0) (uP 0) +
      ((1 - α) / 2) * ((uP 0) ^ m * scalarJump ((uM 0) ^ n) ((uP 0) ^ n))
  let DMinus : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun uM uP _ ↦
    (α / 2) * fluct (uM 0) (uP 0) +
      ((1 - α) / 2) * ((uM 0) ^ m * scalarJump ((uM 0) ^ n) ((uP 0) ^ n))
  have hrhs : (fun Δx ↦ monomialFluctCellRHS m n Δx α fluct) =
      (fun Δx ↦ fvFluctuationCellRHS Δx DPlus DMinus) := by
    funext Δx uM u0 uP i
    simp only [monomialFluctCellRHS_apply, fvFluctuationCellRHS_apply, DPlus, DMinus,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have hDP : ∀ u ∈ (Set.univ : Set (Fin 1 → ℝ)), DPlus u u = 0 := fun u _ ↦ by
    ext i; simp only [DPlus, hdiag, scalarJump_self, Pi.zero_apply]; ring
  have hDM : ∀ u ∈ (Set.univ : Set (Fin 1 → ℝ)), DMinus u u = 0 := fun u _ ↦ by
    ext i; simp only [DMinus, hdiag, scalarJump_self, Pi.zero_apply]; ring
  rw [hrhs, fvFluctuation_isFVEntropyConservative_iff hDP hDM]
  refine ⟨fun h uM uP ↦ ?_, fun h uM _ uP _ ↦ ?_⟩
  · have h' := h (fun _ ↦ uM) trivial (fun _ ↦ uP) trivial
    simp only [DPlus, DMinus, monomialEntropyFlux_apply, scalarMean_apply, scalarJump_apply,
      id_eq, Fin.sum_univ_one, dotProduct, Fin.isValue] at h' ⊢
    rw [pow_succ uM m, pow_succ uP m]; linarith
  · have h' := h (uM 0) (uP 0)
    simp only [DPlus, DMinus, monomialEntropyFlux_apply, scalarMean_apply, scalarJump_apply,
      id_eq, Fin.sum_univ_one, dotProduct, Fin.isValue] at h' ⊢
    rw [pow_succ (uM 0) m, pow_succ (uP 0) m] at h'; linarith

private theorem monomialFluct_ec_of_mean_mul {m n : ℕ} {uM uP val : ℝ}
    (h : scalarMean uM uP * val = ((n : ℝ) / ((m : ℝ) + 1)) *
      (scalarJump (uM ^ (m + 1)) (uP ^ (m + 1)) * scalarMean (uM ^ n) (uP ^ n))) :
    (((m : ℝ) + 1) / ((m : ℝ) + (n : ℝ) + 1)) * scalarMean uM uP * val +
        (1 - ((m : ℝ) + 1) / ((m : ℝ) + (n : ℝ) + 1)) *
          scalarMean (uM ^ (m + 1)) (uP ^ (m + 1)) * scalarJump (uM ^ n) (uP ^ n) =
      ((n : ℝ) / ((m : ℝ) + (n : ℝ) + 1)) *
        scalarJump (uM ^ (m + n + 1)) (uP ^ (m + n + 1)) := by
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hmn1 : (m : ℝ) + (n : ℝ) + 1 ≠ 0 := by positivity
  rw [mul_assoc, h, ← scalarJump_pow_sub_scalarMean_mul_scalarJump]; field_simp; ring

/-- Alternating-sum two-point fluctuation candidate
`(2 n / (m + 1)) * (∑_{k=0}^{m+n} (-1)^k u_+^{m+n-k} u_-^k`
`- {{u^{m+1}}} ∑_{k=0}^{n-1} (-1)^k u_+^{n-1-k} u_-^k)` for `∂_t u + u^m ∂_x (u^n) = 0`. -/
@[expose] noncomputable def monomialFluctPaper (m n : ℕ) (uM uP : ℝ) : ℝ :=
  (2 * (n : ℝ) / ((m : ℝ) + 1)) *
    ((∑ k ∈ Finset.range (m + n + 1), (-1 : ℝ) ^ k * uP ^ (m + n - k) * uM ^ k) -
      scalarMean (uM ^ (m + 1)) (uP ^ (m + 1)) *
        (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * uP ^ (n - 1 - k) * uM ^ k))
theorem monomialFluctPaper_def (m n : ℕ) :
    monomialFluctPaper m n = fun uM uP : ℝ ↦ (2 * (n : ℝ) / ((m : ℝ) + 1)) *
      ((∑ k ∈ Finset.range (m + n + 1), (-1 : ℝ) ^ k * uP ^ (m + n - k) * uM ^ k) -
        scalarMean (uM ^ (m + 1)) (uP ^ (m + 1)) *
          (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * uP ^ (n - 1 - k) * uM ^ k)) := rfl
@[simp, grind =] theorem monomialFluctPaper_apply (m n : ℕ) (uM uP : ℝ) :
    monomialFluctPaper m n uM uP = (2 * (n : ℝ) / ((m : ℝ) + 1)) *
      ((∑ k ∈ Finset.range (m + n + 1), (-1 : ℝ) ^ k * uP ^ (m + n - k) * uM ^ k) -
        scalarMean (uM ^ (m + 1)) (uP ^ (m + 1)) *
          (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * uP ^ (n - 1 - k) * uM ^ k)) := rfl

/-- Counterexample (`m = 2, n = 1`): `monomialFluctPaper` fails diagonal vanishing at `u = 1`. -/
theorem monomialFluctPaper_two_one_diag : monomialFluctPaper 2 1 1 1 = -(2 / 3 : ℝ) := by
  simp only [monomialFluctPaper_apply, scalarMean_apply, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty]; norm_num

/-- Counterexample (`m = 2, n = 1`): `monomialFluctPaper` fails the EC identity at `(1, 2)`. -/
theorem monomialFluctPaper_two_one_ec_counterexample :
    (3 / 4 : ℝ) * scalarMean 1 2 * monomialFluctPaper 2 1 1 2 +
        (1 - 3 / 4 : ℝ) * scalarMean ((1 : ℝ) ^ 3) ((2 : ℝ) ^ 3) *
          scalarJump ((1 : ℝ) ^ 1) ((2 : ℝ) ^ 1) ≠
      ((1 : ℝ) / ((2 : ℝ) + (1 : ℝ) + 1)) * scalarJump ((1 : ℝ) ^ 4) ((2 : ℝ) ^ 4) := by
  simp only [monomialFluctPaper_apply, scalarMean_apply, scalarJump_apply, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty]; norm_num

/-- For `m = 2, n = 1`, the scheme with `monomialFluctPaper` fails FV entropy conservation. -/
theorem monomialFluctPaper_two_one_not_isFVEntropyConservative :
    ¬ IsFVEntropyConservative (Set.univ : Set (Fin 1 → ℝ)) id (monomialEntropyFlux 2 1)
        (fun Δx ↦ monomialFluctCellRHS 2 1 Δx (3 / 4) (monomialFluctPaper 2 1)) := by
  rintro ⟨FNum, _, heq⟩
  have h := heq 1 zero_lt_one (fun _ ↦ 1) trivial (fun _ ↦ 1) trivial (fun _ ↦ 1) trivial
  simp only [monomialFluctCellRHS_apply, monomialFluctPaper_two_one_diag, scalarJump_self,
    id_eq, Fin.sum_univ_one, dotProduct] at h
  norm_num at h

/-- Counterexample (`m = 1, n = 1`): `monomialFluctPaper` also fails the EC identity at `(1, 2)`. -/
theorem monomialFluctPaper_one_one_ec_counterexample :
    (2 / 3 : ℝ) * scalarMean 1 2 * monomialFluctPaper 1 1 1 2 +
        (1 - 2 / 3 : ℝ) * scalarMean ((1 : ℝ) ^ 2) ((2 : ℝ) ^ 2) *
          scalarJump ((1 : ℝ) ^ 1) ((2 : ℝ) ^ 1) ≠
      ((1 : ℝ) / ((1 : ℝ) + (1 : ℝ) + 1)) * scalarJump ((1 : ℝ) ^ 3) ((2 : ℝ) ^ 3) := by
  simp only [monomialFluctPaper_apply, scalarMean_apply, scalarJump_apply, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty]; norm_num

/-- For `m = 1, n = 1`, the scheme with `monomialFluctPaper` fails FV entropy conservation. -/
theorem monomialFluctPaper_one_one_not_isFVEntropyConservative :
    ¬ IsFVEntropyConservative (Set.univ : Set (Fin 1 → ℝ)) id (monomialEntropyFlux 1 1)
        (fun Δx ↦ monomialFluctCellRHS 1 1 Δx (2 / 3) (monomialFluctPaper 1 1)) := by
  have hdiag : ∀ u : ℝ, monomialFluctPaper 1 1 u u = 0 := fun u ↦ by
    simp only [monomialFluctPaper_apply, scalarMean_apply, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty]; ring
  rw [monomialFluct_isFVEntropyConservative_iff 1 1 (2 / 3) hdiag]
  exact fun h ↦ monomialFluctPaper_one_one_ec_counterexample (by simpa using h 1 2)

/-- Sharp repaired fluctuation for `∂_t u + u^m ∂_x (u^n) = 0` valid for all `m ∈ ℕ` and odd `n`. -/
@[expose] noncomputable def monomialFluctOddN (m n : ℕ) (uM uP : ℝ) : ℝ :=
  ((n : ℝ) / ((m : ℝ) + 1)) * scalarJump (uM ^ (m + 1)) (uP ^ (m + 1)) *
    ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * uP ^ (n - 1 - k) * uM ^ k
theorem monomialFluctOddN_def (m n : ℕ) :
    monomialFluctOddN m n = fun uM uP : ℝ ↦
      ((n : ℝ) / ((m : ℝ) + 1)) * scalarJump (uM ^ (m + 1)) (uP ^ (m + 1)) *
        ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * uP ^ (n - 1 - k) * uM ^ k := rfl
@[simp, grind =] theorem monomialFluctOddN_apply (m n : ℕ) (uM uP : ℝ) :
    monomialFluctOddN m n uM uP =
      ((n : ℝ) / ((m : ℝ) + 1)) * scalarJump (uM ^ (m + 1)) (uP ^ (m + 1)) *
        ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * uP ^ (n - 1 - k) * uM ^ k := rfl

/-- `monomialFluctOddN` vanishes on the diagonal `uM = uP`. -/
theorem monomialFluctOddN_diag (m n : ℕ) (u : ℝ) : monomialFluctOddN m n u u = 0 := by
  simp only [monomialFluctOddN_apply, scalarJump_self, mul_zero, zero_mul]

/-- `monomialFluctOddN` is antisymmetric whenever `n` is odd. -/
theorem monomialFluctOddN_antisymm {m n : ℕ} (hn : Odd n) (uM uP : ℝ) :
    monomialFluctOddN m n uP uM = -monomialFluctOddN m n uM uP := by
  rcases hn with ⟨r, rfl⟩
  rw [monomialFluctOddN_apply, monomialFluctOddN_apply, scalarJump_swap,
    altGeomSum_swap (2 * r + 1) uM uP, Nat.add_sub_cancel, (even_two_mul r).neg_one_pow]; ring

/-- Two-point entropy-conservation identity for `monomialFluctOddN` when `n` is odd. -/
theorem monomialFluctOddN_ec_eq {m n : ℕ} (hn : Odd n) (uM uP : ℝ) :
    (((m : ℝ) + 1) / ((m : ℝ) + (n : ℝ) + 1)) * scalarMean uM uP * monomialFluctOddN m n uM uP +
        (1 - ((m : ℝ) + 1) / ((m : ℝ) + (n : ℝ) + 1)) *
          scalarMean (uM ^ (m + 1)) (uP ^ (m + 1)) * scalarJump (uM ^ n) (uP ^ n) =
      ((n : ℝ) / ((m : ℝ) + (n : ℝ) + 1)) *
        scalarJump (uM ^ (m + n + 1)) (uP ^ (m + n + 1)) := by
  rcases hn with ⟨r, rfl⟩
  refine monomialFluct_ec_of_mean_mul ?_
  have hsum := add_mul_altGeomSum (2 * r) uM uP
  rw [(even_two_mul r).neg_one_pow, one_mul] at hsum
  rw [monomialFluctOddN_apply, scalarMean_apply uM uP,
    scalarMean_apply (uM ^ (2 * r + 1)) (uP ^ (2 * r + 1))]
  simp only [Nat.add_sub_cancel]
  linear_combination ((((2 * r + 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) *
    scalarJump (uM ^ (m + 1)) (uP ^ (m + 1)) / 2) * hsum

/-- Finite-volume entropy conservation for `monomialFluctOddN` for all `m ∈ ℕ` and odd `n`. -/
theorem monomialFluctOddN_isFVEntropyConservative {m n : ℕ} (hn : Odd n) :
    IsFVEntropyConservative (Set.univ : Set (Fin 1 → ℝ)) id (monomialEntropyFlux m n)
      (fun Δx ↦ monomialFluctCellRHS m n Δx (((m : ℝ) + 1) / ((m : ℝ) + (n : ℝ) + 1))
        (monomialFluctOddN m n)) := by
  rw [monomialFluct_isFVEntropyConservative_iff m n _ (monomialFluctOddN_diag m n)]
  exact monomialFluctOddN_ec_eq hn

/-- Sharp repaired fluctuation for `∂_t u + u^m ∂_x (u^n) = 0` valid for odd `m` and all `n ∈ ℕ`. -/
@[expose] noncomputable def monomialFluctOddM (m n : ℕ) (uM uP : ℝ) : ℝ :=
  (2 * (n : ℝ) / ((m : ℝ) + 1)) * scalarMean (uM ^ n) (uP ^ n) *
    ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * uP ^ (m - k) * uM ^ k
theorem monomialFluctOddM_def (m n : ℕ) :
    monomialFluctOddM m n = fun uM uP : ℝ ↦
      (2 * (n : ℝ) / ((m : ℝ) + 1)) * scalarMean (uM ^ n) (uP ^ n) *
        ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * uP ^ (m - k) * uM ^ k := rfl
@[simp, grind =] theorem monomialFluctOddM_apply (m n : ℕ) (uM uP : ℝ) :
    monomialFluctOddM m n uM uP =
      (2 * (n : ℝ) / ((m : ℝ) + 1)) * scalarMean (uM ^ n) (uP ^ n) *
        ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * uP ^ (m - k) * uM ^ k := rfl

/-- `monomialFluctOddM` vanishes on the diagonal `uM = uP` whenever `m` is odd. -/
theorem monomialFluctOddM_diag {m : ℕ} (hm : Odd m) (n : ℕ) (u : ℝ) :
    monomialFluctOddM m n u u = 0 := by
  rw [monomialFluctOddM_apply]
  have hzero := altGeomSum_self_of_even hm.add_one u
  simp only [Nat.add_sub_cancel] at hzero; rw [hzero, mul_zero]

/-- `monomialFluctOddM` is antisymmetric for all `n ∈ ℕ` whenever `m` is odd. -/
theorem monomialFluctOddM_antisymm {m : ℕ} (hm : Odd m) (n : ℕ) (uM uP : ℝ) :
    monomialFluctOddM m n uP uM = -monomialFluctOddM m n uM uP := by
  rw [monomialFluctOddM_apply, monomialFluctOddM_apply, scalarMean_comm]
  have hswap := altGeomSum_swap (m + 1) uM uP
  simp only [Nat.add_sub_cancel, hm.neg_one_pow] at hswap; rw [hswap]; ring

/-- Two-point entropy-conservation identity for `monomialFluctOddM` when `m` is odd. -/
theorem monomialFluctOddM_ec_eq {m : ℕ} (hm : Odd m) (n : ℕ) (uM uP : ℝ) :
    (((m : ℝ) + 1) / ((m : ℝ) + (n : ℝ) + 1)) * scalarMean uM uP * monomialFluctOddM m n uM uP +
        (1 - ((m : ℝ) + 1) / ((m : ℝ) + (n : ℝ) + 1)) *
          scalarMean (uM ^ (m + 1)) (uP ^ (m + 1)) * scalarJump (uM ^ n) (uP ^ n) =
      ((n : ℝ) / ((m : ℝ) + (n : ℝ) + 1)) *
        scalarJump (uM ^ (m + n + 1)) (uP ^ (m + n + 1)) := by
  refine monomialFluct_ec_of_mean_mul ?_
  have hsum := add_mul_altGeomSum m uM uP
  rw [hm.neg_one_pow] at hsum
  rw [monomialFluctOddM_apply, scalarMean_apply uM uP, scalarJump_apply]
  linear_combination (((n : ℝ) / ((m : ℝ) + 1)) * scalarMean (uM ^ n) (uP ^ n)) * hsum

/-- Finite-volume entropy conservation for `monomialFluctOddM` for odd `m` and all `n ∈ ℕ`. -/
theorem monomialFluctOddM_isFVEntropyConservative {m : ℕ} (hm : Odd m) (n : ℕ) :
    IsFVEntropyConservative (Set.univ : Set (Fin 1 → ℝ)) id (monomialEntropyFlux m n)
      (fun Δx ↦ monomialFluctCellRHS m n Δx (((m : ℝ) + 1) / ((m : ℝ) + (n : ℝ) + 1))
        (monomialFluctOddM m n)) := by
  rw [monomialFluct_isFVEntropyConservative_iff m n _ (monomialFluctOddM_diag hm n)]
  exact monomialFluctOddM_ec_eq hm n

/-- When `m` is odd and `n` is even, `monomialFluctOddM` coincides with `monomialFluctPaper`. -/
theorem monomialFluctOddM_eq_paper {m n : ℕ} (hm : Odd m) (hn : Even n) :
    monomialFluctOddM m n = monomialFluctPaper m n := by
  funext uM uP
  rw [monomialFluctOddM_apply, monomialFluctPaper_apply,
    scalarMean_apply (uM ^ n) (uP ^ n), scalarMean_apply (uM ^ (m + 1)) (uP ^ (m + 1))]
  have h1 := altGeomSum_add (m + 1) n uM uP
  have h2 := altGeomSum_add n (m + 1) uM uP
  rw [show m + 1 + n = m + n + 1 by omega, Nat.add_sub_cancel, Nat.add_sub_cancel,
    hm.add_one.neg_one_pow, one_mul] at h1
  rw [show n + (m + 1) = m + n + 1 by omega, Nat.add_sub_cancel, Nat.add_sub_cancel,
    hn.neg_one_pow, one_mul] at h2
  linear_combination -((n : ℝ) / ((m : ℝ) + 1)) * (h1 + h2)

/-- When both `m` and `n` are odd, `monomialFluctOddM` coincides with `monomialFluctOddN`. -/
theorem monomialFluctOddM_eq_oddN {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    monomialFluctOddM m n = monomialFluctOddN m n := by
  funext uM uP
  rcases hn with ⟨r, rfl⟩
  rw [monomialFluctOddM_apply, monomialFluctOddN_apply, scalarMean_apply, scalarJump_apply]
  have hmSum := add_mul_altGeomSum m uM uP
  rw [hm.neg_one_pow] at hmSum
  have hnSum := add_mul_altGeomSum (2 * r) uM uP
  rw [(even_two_mul r).neg_one_pow, one_mul] at hnSum
  simp only [Nat.add_sub_cancel]
  linear_combination
    (((2 * r + 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) *
      (∑ j ∈ Finset.range (2 * r + 1), (-1 : ℝ) ^ j * uP ^ (2 * r - j) * uM ^ j) * hmSum -
    (((2 * r + 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) *
      (∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * uP ^ (m - j) * uM ^ j) * hnSum

/-- In the valid `(Odd m, Even n)` regime, `monomialFluctPaper` vanishes on the diagonal. -/
theorem monomialFluctPaper_diag {m n : ℕ} (hm : Odd m) (hn : Even n) (u : ℝ) :
    monomialFluctPaper m n u u = 0 := by
  rw [← monomialFluctOddM_eq_paper hm hn]; exact monomialFluctOddM_diag hm n u

/-- In the valid `(Odd m, Even n)` regime, `monomialFluctPaper` is antisymmetric. -/
theorem monomialFluctPaper_antisymm {m n : ℕ} (hm : Odd m) (hn : Even n) (uM uP : ℝ) :
    monomialFluctPaper m n uP uM = -monomialFluctPaper m n uM uP := by
  rw [← monomialFluctOddM_eq_paper hm hn]; exact monomialFluctOddM_antisymm hm n uM uP

/-- In the valid `(Odd m, Even n)` regime, `monomialFluctPaper` satisfies the EC identity. -/
theorem monomialFluctPaper_ec_eq {m n : ℕ} (hm : Odd m) (hn : Even n) (uM uP : ℝ) :
    (((m : ℝ) + 1) / ((m : ℝ) + (n : ℝ) + 1)) * scalarMean uM uP * monomialFluctPaper m n uM uP +
        (1 - ((m : ℝ) + 1) / ((m : ℝ) + (n : ℝ) + 1)) *
          scalarMean (uM ^ (m + 1)) (uP ^ (m + 1)) * scalarJump (uM ^ n) (uP ^ n) =
      ((n : ℝ) / ((m : ℝ) + (n : ℝ) + 1)) *
        scalarJump (uM ^ (m + n + 1)) (uP ^ (m + n + 1)) := by
  rw [← monomialFluctOddM_eq_paper hm hn]; exact monomialFluctOddM_ec_eq hm n uM uP

/-- In the valid `(Odd m, Even n)` regime, the scheme with `monomialFluctPaper` is
entropy-conservative on `Set.univ`. -/
theorem monomialFluctPaper_isFVEntropyConservative {m n : ℕ} (hm : Odd m) (hn : Even n) :
    IsFVEntropyConservative (Set.univ : Set (Fin 1 → ℝ)) id (monomialEntropyFlux m n)
      (fun Δx ↦ monomialFluctCellRHS m n Δx (((m : ℝ) + 1) / ((m : ℝ) + (n : ℝ) + 1))
        (monomialFluctPaper m n)) := by
  rw [← monomialFluctOddM_eq_paper hm hn]; exact monomialFluctOddM_isFVEntropyConservative hm n

/-- Conservative two-point numerical flux for `∂_t u + ∂_x (u^(m+n)) - u^n ∂_x (u^m) = 0`. -/
@[expose] noncomputable def ec2MonomialFlux (m n : ℕ) (α : ℝ) (hNum : ℝ → ℝ → ℝ) (uM uP : ℝ) : ℝ :=
  (((m : ℝ) + 1) / ((m : ℝ) + (n : ℝ) + 1)) *
      (∑ k ∈ Finset.range (m + n + 1), uP ^ (m + n - k) * uM ^ k) -
    α * scalarMean uM uP * hNum uM uP * (∑ k ∈ Finset.range m, uP ^ (m - 1 - k) * uM ^ k) -
    (1 - α) * scalarMean (uM ^ (n + 1)) (uP ^ (n + 1)) *
      (∑ k ∈ Finset.range m, uP ^ (m - 1 - k) * uM ^ k)
theorem ec2MonomialFlux_def (m n : ℕ) (α : ℝ) (hNum : ℝ → ℝ → ℝ) :
    ec2MonomialFlux m n α hNum = fun uM uP : ℝ ↦
      (((m : ℝ) + 1) / ((m : ℝ) + (n : ℝ) + 1)) *
          (∑ k ∈ Finset.range (m + n + 1), uP ^ (m + n - k) * uM ^ k) -
        α * scalarMean uM uP * hNum uM uP * (∑ k ∈ Finset.range m, uP ^ (m - 1 - k) * uM ^ k) -
        (1 - α) * scalarMean (uM ^ (n + 1)) (uP ^ (n + 1)) *
          (∑ k ∈ Finset.range m, uP ^ (m - 1 - k) * uM ^ k) := rfl
@[simp, grind =] theorem ec2MonomialFlux_apply (m n : ℕ) (α : ℝ) (hNum : ℝ → ℝ → ℝ) (uM uP : ℝ) :
    ec2MonomialFlux m n α hNum uM uP =
      (((m : ℝ) + 1) / ((m : ℝ) + (n : ℝ) + 1)) *
          (∑ k ∈ Finset.range (m + n + 1), uP ^ (m + n - k) * uM ^ k) -
        α * scalarMean uM uP * hNum uM uP * (∑ k ∈ Finset.range m, uP ^ (m - 1 - k) * uM ^ k) -
        (1 - α) * scalarMean (uM ^ (n + 1)) (uP ^ (n + 1)) *
          (∑ k ∈ Finset.range m, uP ^ (m - 1 - k) * uM ^ k) := rfl

/-- `ec2MonomialFlux` is consistent with `u ↦ u^(m + n)` when `hNum` is consistent with `u^n`. -/
theorem isConsistentFlux_ec2MonomialFlux (m n : ℕ) (α : ℝ) {hNum : ℝ → ℝ → ℝ}
    (hcons : IsConsistentFlux Set.univ (fun u : ℝ ↦ u ^ n) hNum) :
    IsConsistentFlux Set.univ (fun u : ℝ ↦ u ^ (m + n)) (ec2MonomialFlux m n α hNum) := by
  rw [isConsistentFlux_iff]; intro u _
  rw [ec2MonomialFlux_apply, hcons.apply trivial, scalarMean_self, scalarMean_self]
  have hsum1 := geomSum_self (m + n + 1) u
  simp only [Nat.add_sub_cancel] at hsum1; rw [hsum1, geomSum_self m u]
  have hmn1 : (m : ℝ) + (n : ℝ) + 1 ≠ 0 := by positivity
  have hm_pow : (m : ℝ) * u ^ (m - 1) * u = (m : ℝ) * u ^ m := by
    cases m with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring
  rw [show ((m + n + 1 : ℕ) : ℝ) = (m : ℝ) + (n : ℝ) + 1 by push_cast; ring,
    pow_succ u n, pow_add u m n]
  field_simp; linear_combination -u ^ n * hm_pow

/-- `ec2MonomialFlux` is symmetric whenever `hNum` is symmetric. -/
theorem isSymmetricFlux_ec2MonomialFlux (m n : ℕ) (α : ℝ) {hNum : ℝ → ℝ → ℝ}
    (hsym : IsSymmetricFlux Set.univ hNum) :
    IsSymmetricFlux Set.univ (ec2MonomialFlux m n α hNum) := by
  rw [isSymmetricFlux_iff]; intro uM _ uP _
  rw [ec2MonomialFlux_apply, ec2MonomialFlux_apply, hsym.apply trivial trivial,
    scalarMean_comm uM uP, scalarMean_comm (uM ^ (n + 1)) (uP ^ (n + 1))]
  have hs1 := geomSum_swap (m + n + 1) uM uP
  simp only [Nat.add_sub_cancel] at hs1; rw [hs1, geomSum_swap m uM uP]

/-- Entropy flux potential `ψ(u) = ((m + 1) / (m + n + 1)) u^(m + n + 1)` for the rewritten
monomial equation. -/
theorem ec2Monomial_fluxPotential (m n : ℕ) (u : Fin 1 → ℝ) :
    fluxPotential (fun (w : Fin 1 → ℝ) (_ : Fin 1) ↦ (w 0) ^ (m + n))
        (monomialEntropyFlux m n) id u =
      (((m : ℝ) + 1) / ((m : ℝ) + (n : ℝ) + 1)) * (u 0) ^ (m + n + 1) := by
  have hmn1 : (m : ℝ) + (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [fluxPotential_apply, monomialEntropyFlux_apply, id_eq, Fin.sum_univ_one, dotProduct,
    Fin.isValue]
  rw [pow_succ (u 0) (m + n)]; field_simp; ring

/-- For all `m, n ∈ ℕ`, all `α ∈ ℝ`, and any `hNum`, the rewritten monomial flux pair satisfies
`IsNCConvexEntropyConservative` on `Set.univ`. -/
theorem ec2_monomial_isNCConvexEntropyConservative (m n : ℕ) (α : ℝ) (hNum : ℝ → ℝ → ℝ) :
    IsNCConvexEntropyConservative (Set.univ : Set (Fin 1 → ℝ)) α
      id (fun u _ ↦ (u 0) ^ (m + n)) (monomialEntropyFlux m n)
      (fun u ↦ !![-((u 0) ^ n)]) (fun u _ ↦ (u 0) ^ m)
      (fun uM uP _ ↦ ec2MonomialFlux m n α hNum (uM 0) (uP 0))
      (fun uM uP ↦ !![-(hNum (uM 0) (uP 0))]) := by
  rw [isNCConvexEntropyConservative_iff]; intro uM _ uP _
  rw [ec2Monomial_fluxPotential, ec2Monomial_fluxPotential]
  simp only [vecJump_apply, vecMean_apply, scalarJump_apply, id_eq, Fin.sum_univ_one, dotProduct,
    Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, ec2MonomialFlux_apply, scalarMean_apply]
  have hs1 := sub_mul_geomSum (m + n + 1) (uM 0) (uP 0)
  have hs2 := sub_mul_geomSum m (uM 0) (uP 0)
  simp only [Nat.add_sub_cancel] at hs1
  have hpowM : (uM 0) ^ n * uM 0 = (uM 0) ^ (n + 1) := (pow_succ (uM 0) n).symm
  have hpowP : (uP 0) ^ n * uP 0 = (uP 0) ^ (n + 1) := (pow_succ (uP 0) n).symm
  linear_combination
    (((m : ℝ) + 1) / ((m : ℝ) + (n : ℝ) + 1)) * hs1 -
    (α * ((uP 0 + uM 0) / 2) * hNum (uM 0) (uP 0) +
      (1 - α) * (((uP 0) ^ (n + 1) + (uM 0) ^ (n + 1)) / 2)) * hs2 +
    ((1 - α) / 2 * ((uP 0) ^ m - (uM 0) ^ m)) * (hpowP + hpowM)

/-- Finite-volume entropy conservation for the rewritten monomial scheme for all `m, n ∈ ℕ`,
all `α ∈ ℝ`, and any consistent numerical mean `hNum` for `u^n`. -/
theorem ec2_monomial_fvNCConvex_isFVEntropyConservative (m n : ℕ) (α : ℝ) {hNum : ℝ → ℝ → ℝ}
    (hcons : IsConsistentFlux Set.univ (fun u : ℝ ↦ u ^ n) hNum) :
    IsFVEntropyConservative (Set.univ : Set (Fin 1 → ℝ)) id (monomialEntropyFlux m n)
      (fun Δx ↦ fvNCConvexCellRHS Δx α
        (fun uM uP _ ↦ ec2MonomialFlux m n α hNum (uM 0) (uP 0))
        (fun u ↦ !![-((u 0) ^ n)]) (fun uM uP ↦ !![-(hNum (uM 0) (uP 0))])
        (fun u _ ↦ (u 0) ^ m)) := by
  have hfcons : IsConsistentFlux (Set.univ : Set (Fin 1 → ℝ))
      (fun (u : Fin 1 → ℝ) (_ : Fin 1) ↦ (u 0) ^ (m + n))
      (fun uM uP _ ↦ ec2MonomialFlux m n α hNum (uM 0) (uP 0)) := by
    rw [isConsistentFlux_iff]
    exact fun u _ ↦ funext fun _ ↦ (isConsistentFlux_ec2MonomialFlux m n α hcons).apply trivial
  rw [th_ec_linear_combination_ec α (fun u ↦ !![-((u 0) ^ n)]) (fun u _ ↦ (u 0) ^ m)
    (fun uM uP ↦ !![-(hNum (uM 0) (uP 0))]) hfcons]
  exact ec2_monomial_isNCConvexEntropyConservative m n α hNum

/-- Explicit cell formula for the rewritten monomial semi-discretization. -/
theorem ec2_monomial_fvNCConvexCellRHS_zero (m n : ℕ) (Δx α : ℝ) (hNum : ℝ → ℝ → ℝ)
    (uMinus u0 uPlus : Fin 1 → ℝ) :
    fvNCConvexCellRHS Δx α (fun uM uP _ ↦ ec2MonomialFlux m n α hNum (uM 0) (uP 0))
        (fun u ↦ !![-((u 0) ^ n)]) (fun uM uP ↦ !![-(hNum (uM 0) (uP 0))])
        (fun u _ ↦ (u 0) ^ m) uMinus u0 uPlus 0 =
      -((ec2MonomialFlux m n α hNum (u0 0) (uPlus 0) -
          ec2MonomialFlux m n α hNum (uMinus 0) (u0 0)) / Δx -
        α * ((hNum (u0 0) (uPlus 0) * scalarJump ((u0 0) ^ m) ((uPlus 0) ^ m) +
          hNum (uMinus 0) (u0 0) * scalarJump ((uMinus 0) ^ m) ((u0 0) ^ m)) / (2 * Δx)) -
        (1 - α) * (((u0 0) ^ n * scalarJump ((u0 0) ^ m) ((uPlus 0) ^ m) +
          (u0 0) ^ n * scalarJump ((uMinus 0) ^ m) ((u0 0) ^ m)) / (2 * Δx))) := by
  simp only [fvNCConvexCellRHS_apply, vecJump_apply, scalarJump_apply, Fin.sum_univ_one,
    Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, smul_eq_mul, Fin.isValue, div_eq_mul_inv, mul_inv]
  ring

end GeneralPolynomialEquation

end Papers.arxiv_2603_18978
