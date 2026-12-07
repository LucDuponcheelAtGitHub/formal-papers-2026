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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropy-Conservative and Well-Balanced Fluxes for Shallow-Water, Sainte-Marie, and GLM-MHD

Formalization of Sections 4.4–4.6 of Artiano–Ranocha (`arXiv:2603.18978`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):
* **Section 4.4**: one-parameter
  entropy-conservative and lake-at-rest well-balanced fluxes for 1D shallow water with bathymetry.
* **Section 4.5**: three-parameter
  entropy-conservative and lake-at-rest well-balanced semi-discretization for hyperbolized
  Sainte-Marie equations.
* **Section 4.6**: entropy potential,
  nonconservative contractions, and equivalence of the `α = 0` entropy-conservation condition for
  3D ideal GLM-MHD.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_18978

open NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### Section 4.4: 1D Shallow-Water Equations with Bathymetry -/

section ShallowWater

/-- Admissible state set `{u : Fin 3 → ℝ | 0 < u 0}` (`h > 0`) for `u = (h, hv, b)`. -/
@[expose] def swDomain : Set (Fin 3 → ℝ) := {u | 0 < u 0}
theorem swDomain_def : swDomain = {u : Fin 3 → ℝ | 0 < u 0} := rfl
@[simp, grind =] theorem mem_swDomain {u : Fin 3 → ℝ} : u ∈ swDomain ↔ 0 < u 0 := Iff.rfl

/-- Horizontal velocity `v = (hv) / h` for the augmented 1D shallow-water system. -/
@[expose] noncomputable def swVel (u : Fin 3 → ℝ) : ℝ := u 1 / u 0
theorem swVel_def : swVel = fun u ↦ u 1 / u 0 := rfl
@[simp, grind =] theorem swVel_apply (u : Fin 3 → ℝ) : swVel u = u 1 / u 0 := rfl

/-- Physical conservative flux `(hv, hv² + (1 / 2) g h², 0)` for augmented 1D shallow water. -/
@[expose] noncomputable def swFlux (g_grav : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1, u 1 * swVel u + (1 / 2) * g_grav * (u 0) ^ 2, 0]
theorem swFlux_def (g_grav) : swFlux g_grav = fun u ↦ ![u 1, u 1 * swVel u + (1 / 2) * g_grav *
    (u 0) ^ 2, 0] := rfl
@[simp, grind =] theorem swFlux_apply (g_grav u) : swFlux g_grav u = ![u 1, u 1 * swVel u +
    (1 / 2) * g_grav * (u 0) ^ 2, 0] := rfl

/-- Nonconservative coupling matrix `H(u) = (0, g h, 0)ᵀ` multiplying `∂_x b`. -/
@[expose]
def swNCMat (g_grav : ℝ) (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 1) ℝ := !![0; g_grav * u 0; 0]
theorem swNCMat_def (g_grav) : swNCMat g_grav = fun u ↦ !![0; g_grav * u 0; 0] := rfl
@[simp, grind =] theorem swNCMat_apply (g_grav u) : swNCMat g_grav u = !![0; g_grav * u 0; 0] := rfl

/-- Nonconservative differential variable `g(u) = (b)` for the 1D shallow-water equations. -/
@[expose] def swNCVar (u : Fin 3 → ℝ) : Fin 1 → ℝ := ![u 2]
theorem swNCVar_def : swNCVar = fun u ↦ ![u 2] := rfl
@[simp, grind =] theorem swNCVar_apply (u) : swNCVar u = ![u 2] := rfl

/-- Total mechanical energy `U = (1 / 2) h v² + (1 / 2) g h² + g h b` for 1D shallow water. -/
@[expose] noncomputable def swEntropy (g_grav : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * u 0 * (swVel u) ^ 2 + (1 / 2) * g_grav * (u 0) ^ 2 + g_grav * u 0 * u 2
theorem swEntropy_def (g_grav) : swEntropy g_grav = fun u ↦
    (1 / 2) * u 0 * (swVel u) ^ 2 + (1 / 2) * g_grav * (u 0) ^ 2 + g_grav * u 0 * u 2 := rfl
@[simp, grind =] theorem swEntropy_apply (g_grav u) : swEntropy g_grav u =
    (1 / 2) * u 0 * (swVel u) ^ 2 + (1 / 2) * g_grav * (u 0) ^ 2 + g_grav * u 0 * u 2 := rfl

/-- Entropy flux `F = (1 / 2) h v³ + g h v (h + b)` associated with `swEntropy`. -/
@[expose] noncomputable def swEntropyFlux (g_grav : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * u 0 * (swVel u) ^ 3 + g_grav * u 0 * swVel u * (u 0 + u 2)
theorem swEntropyFlux_def (g_grav) : swEntropyFlux g_grav = fun u ↦
    (1 / 2) * u 0 * (swVel u) ^ 3 + g_grav * u 0 * swVel u * (u 0 + u 2) := rfl
@[simp, grind =] theorem swEntropyFlux_apply (g_grav u) : swEntropyFlux g_grav u =
    (1 / 2) * u 0 * (swVel u) ^ 3 + g_grav * u 0 * swVel u * (u 0 + u 2) := rfl

/-- Entropy variables `ω = (-(1 / 2) v² + g h + g b, v, g h)` for augmented 1D shallow water. -/
@[expose] noncomputable def swEntropyVar (g_grav : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(1 / 2) * (swVel u) ^ 2 + g_grav * u 0 + g_grav * u 2, swVel u, g_grav * u 0]
theorem swEntropyVar_def (g_grav) : swEntropyVar g_grav = fun u ↦
    ![-(1 / 2) * (swVel u) ^ 2 + g_grav * u 0 + g_grav * u 2, swVel u, g_grav * u 0] := rfl
@[simp, grind =] theorem swEntropyVar_apply (g_grav u) : swEntropyVar g_grav u =
    ![-(1 / 2) * (swVel u) ^ 2 + g_grav * u 0 + g_grav * u 2, swVel u, g_grav * u 0] := rfl

/-- The shallow-water flux potential equals `(1 / 2) g h² v` on `swDomain`. -/
theorem fluxPotential_sw (g_grav : ℝ) {u : Fin 3 → ℝ} (hu : u ∈ swDomain) :
    fluxPotential (swFlux g_grav) (swEntropyFlux g_grav) (swEntropyVar g_grav) u =
      (1 / 2) * g_grav * (u 0) ^ 2 * swVel u := by
  have hh : u 0 ≠ 0 := ne_of_gt hu
  simp only [fluxPotential_apply, swFlux_apply, swEntropyFlux_apply, swEntropyVar_apply,
    swVel_apply, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; field_simp [hh]; ring

/-- Mass component `f^h = α {{h}} {{v}} + (1 - α) {{h v}}` of the shallow-water numerical flux. -/
@[expose] noncomputable def swNumFluxH (α : ℝ) (uM uP : Fin 3 → ℝ) : ℝ :=
  α * scalarMean (uM 0) (uP 0) * scalarMean (swVel uM) (swVel uP) +
    (1 - α) * scalarMean (uM 1) (uP 1)
theorem swNumFluxH_def (α) : swNumFluxH α = fun uM uP ↦ α * scalarMean (uM 0) (uP 0) *
    scalarMean (swVel uM) (swVel uP) + (1 - α) * scalarMean (uM 1) (uP 1) := rfl
@[simp, grind =] theorem swNumFluxH_apply (α uM uP) : swNumFluxH α uM uP = α *
    scalarMean (uM 0) (uP 0) * scalarMean (swVel uM) (swVel uP) +
    (1 - α) * scalarMean (uM 1) (uP 1) := rfl

/-- One-parameter entropy-conservative split-form numerical flux family for 1D shallow water. -/
@[expose] noncomputable def swNumFlux (g_grav α : ℝ) (uM uP : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![swNumFluxH α uM uP, swNumFluxH α uM uP * scalarMean (swVel uM) (swVel uP) +
    (1 - α) * g_grav * (scalarMean (uM 0) (uP 0)) ^ 2 +
    (α - 1 / 2) * g_grav * scalarMean ((uM 0) ^ 2) ((uP 0) ^ 2), 0]
theorem swNumFlux_def (g_grav α) : swNumFlux g_grav α = fun uM uP ↦
    ![swNumFluxH α uM uP, swNumFluxH α uM uP * scalarMean (swVel uM) (swVel uP) +
      (1 - α) * g_grav * (scalarMean (uM 0) (uP 0)) ^ 2 +
      (α - 1 / 2) * g_grav * scalarMean ((uM 0) ^ 2) ((uP 0) ^ 2), 0] := rfl
@[simp, grind =] theorem swNumFlux_apply (g_grav α uM uP) : swNumFlux g_grav α uM uP =
    ![swNumFluxH α uM uP, swNumFluxH α uM uP * scalarMean (swVel uM) (swVel uP) +
      (1 - α) * g_grav * (scalarMean (uM 0) (uP 0)) ^ 2 +
      (α - 1 / 2) * g_grav * scalarMean ((uM 0) ^ 2) ((uP 0) ^ 2), 0] := rfl

/-- Two-point nonconservative matrix `H^num = (0, g {{h}}, 0)ᵀ` for 1D shallow water. -/
@[expose]
noncomputable def swNCNumMat (g_grav : ℝ) (uM uP : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 1) ℝ :=
  !![0; g_grav * scalarMean (uM 0) (uP 0); 0]
theorem swNCNumMat_def (g_grav) :
    swNCNumMat g_grav = fun uM uP ↦ !![0; g_grav * scalarMean (uM 0) (uP 0); 0] := rfl
@[simp, grind =] theorem swNCNumMat_apply (g_grav uM uP) :
    swNCNumMat g_grav uM uP = !![0; g_grav * scalarMean (uM 0) (uP 0); 0] := rfl

/-- Consistency of `swNumFlux` with `swFlux` on `swDomain`. -/
theorem isConsistentFlux_swNumFlux (g_grav α : ℝ) :
    IsConsistentFlux swDomain (swFlux g_grav) (swNumFlux g_grav α) := by
  intro u hu; have hh : u 0 ≠ 0 := ne_of_gt hu; ext i; fin_cases i <;>
    simp only [swNumFlux_apply, swNumFluxH_apply, swFlux_apply, swVel_apply, scalarMean_apply,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> field_simp [hh] <;> ring

/-- Symmetry of `swNumFlux` on `swDomain`. -/
theorem isSymmetricFlux_swNumFlux (g_grav α : ℝ) :
    IsSymmetricFlux swDomain (swNumFlux g_grav α) := by
  intro uMinus _ uPlus _; ext i; fin_cases i <;>
    simp only [swNumFlux_apply, swNumFluxH_apply, scalarMean_apply, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

/-- Consistency of `swNCNumMat` with `swNCMat` on `swDomain`. -/
theorem isConsistentFlux_swNCNumMat (g_grav : ℝ) :
    IsConsistentFlux swDomain (swNCMat g_grav) (swNCNumMat g_grav) := by
  intro u _; ext i j; fin_cases j; fin_cases i <;>
    simp only [swNCNumMat_apply, swNCMat_apply, scalarMean_apply, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Symmetry of `swNCNumMat` on `swDomain`. -/
theorem isSymmetricFlux_swNCNumMat (g_grav : ℝ) :
    IsSymmetricFlux swDomain (swNCNumMat g_grav) := by
  intro uMinus _ uPlus _; ext i j; fin_cases j; fin_cases i <;>
    simp only [swNCNumMat_apply, scalarMean_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- For every `α ∈ ℝ`, `swNumFlux` and `swNCNumMat` satisfy `IsNCConvexEntropyConservative`. -/
theorem sw_isNCConvexEntropyConservative (g_grav α : ℝ) :
    IsNCConvexEntropyConservative swDomain α (swEntropyVar g_grav) (swFlux g_grav)
      (swEntropyFlux g_grav) (swNCMat g_grav) swNCVar (swNumFlux g_grav α)
      (swNCNumMat g_grav) := by
  rw [isNCConvexEntropyConservative_iff]; intro uMinus huM uPlus huP
  have hM : uMinus 0 ≠ 0 := ne_of_gt huM; have hP : uPlus 0 ≠ 0 := ne_of_gt huP
  rw [fluxPotential_sw g_grav huM, fluxPotential_sw g_grav huP]
  simp only [vecJump_apply, vecMean_apply, scalarJump_apply, scalarMean_apply, swEntropyVar_apply,
    swNumFlux_apply, swNumFluxH_apply, swNCNumMat_apply, swNCMat_apply, swNCVar_apply, swVel_apply,
    dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three,
    Fin.sum_univ_one, Fin.isValue, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; field_simp [hM, hP]; ring

/-- The `α`-linear-combination finite-volume shallow-water scheme is entropy-conservative. -/
theorem sw_fvNCConvex_isFVEntropyConservative (g_grav α : ℝ) :
    IsFVEntropyConservative swDomain (swEntropyVar g_grav) (swEntropyFlux g_grav)
      (fun Δx ↦ fvNCConvexCellRHS Δx α (swNumFlux g_grav α) (swNCMat g_grav)
        (swNCNumMat g_grav) swNCVar) := by
  rw [th_ec_linear_combination_ec α (swNCMat g_grav) swNCVar (swNCNumMat g_grav)
    (isConsistentFlux_swNumFlux g_grav α)]
  exact sw_isNCConvexEntropyConservative g_grav α

/-- Lake-at-rest steady state for 1D shallow water at surface elevation `H₀`. -/
@[expose] def IsLakeAtRestSW (H₀ : ℝ) (u : Fin 3 → ℝ) : Prop := 0 < u 0 ∧ u 1 = 0 ∧ u 0 + u 2 = H₀
theorem isLakeAtRestSW_def (H₀ : ℝ) (u : Fin 3 → ℝ) :
    IsLakeAtRestSW H₀ u = (0 < u 0 ∧ u 1 = 0 ∧ u 0 + u 2 = H₀) := rfl
@[simp, grind =] theorem isLakeAtRestSW_iff (H₀ : ℝ) (u : Fin 3 → ℝ) :
    IsLakeAtRestSW H₀ u ↔ 0 < u 0 ∧ u 1 = 0 ∧ u 0 + u 2 = H₀ := Iff.rfl

/-- Right-interface two-point well-balanced identity for shallow-water lake-at-rest states. -/
theorem sw_wellBalanced_right_interface (g_grav α H₀ : ℝ) {uMinus uPlus : Fin 3 → ℝ}
    (hM : IsLakeAtRestSW H₀ uMinus) (hP : IsLakeAtRestSW H₀ uPlus) :
    swNumFlux g_grav α uMinus uPlus +
      (α / 2) • (swNCNumMat g_grav uMinus uPlus *ᵥ vecJump (swNCVar uMinus) (swNCVar uPlus)) +
      ((1 - α) / 2) • (swNCMat g_grav uMinus *ᵥ vecJump (swNCVar uMinus) (swNCVar uPlus)) =
      swFlux g_grav uMinus := by
  rcases hM with ⟨_, hM1, hMb⟩; rcases hP with ⟨_, hP1, hPb⟩
  have hjump : uPlus 2 - uMinus 2 = uMinus 0 - uPlus 0 := by linarith
  ext i; fin_cases i <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, swNumFlux_apply, swNumFluxH_apply,
      swNCNumMat_apply, swNCMat_apply, swNCVar_apply, swFlux_apply, swVel_apply, vecJump_apply,
      scalarMean_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, hM1, hP1, zero_div] <;>
    first | ring1 | (rw [hjump]; ring)

/-- Left-interface two-point well-balanced identity for shallow-water lake-at-rest states. -/
theorem sw_wellBalanced_left_interface (g_grav α H₀ : ℝ) {uMinus uPlus : Fin 3 → ℝ}
    (hM : IsLakeAtRestSW H₀ uMinus) (hP : IsLakeAtRestSW H₀ uPlus) :
    swNumFlux g_grav α uMinus uPlus -
      (α / 2) • (swNCNumMat g_grav uMinus uPlus *ᵥ vecJump (swNCVar uMinus) (swNCVar uPlus)) -
      ((1 - α) / 2) • (swNCMat g_grav uPlus *ᵥ vecJump (swNCVar uMinus) (swNCVar uPlus)) =
      swFlux g_grav uPlus := by
  rw [isSymmetricFlux_swNumFlux g_grav α uMinus hM.1 uPlus hP.1,
    isSymmetricFlux_swNCNumMat g_grav uMinus hM.1 uPlus hP.1]
  have hj : vecJump (swNCVar uMinus) (swNCVar uPlus) =
      -vecJump (swNCVar uPlus) (swNCVar uMinus) := by
    ext k; simp only [vecJump_apply, Pi.sub_apply, Pi.neg_apply]; ring
  rw [hj, Matrix.mulVec_neg, Matrix.mulVec_neg, smul_neg, smul_neg, sub_neg_eq_add, sub_neg_eq_add]
  exact sw_wellBalanced_right_interface g_grav α H₀ hP hM

/-- Three-point finite-volume well-balancedness of the shallow-water scheme at lake-at-rest. -/
theorem sw_fvNCConvex_wellBalanced (Δx g_grav α H₀ : ℝ) {uMinus u0 uPlus : Fin 3 → ℝ}
    (hM : IsLakeAtRestSW H₀ uMinus) (h0 : IsLakeAtRestSW H₀ u0) (hP : IsLakeAtRestSW H₀ uPlus) :
    fvNCConvexCellRHS Δx α (swNumFlux g_grav α) (swNCMat g_grav) (swNCNumMat g_grav) swNCVar
      uMinus u0 uPlus = 0 := by
  have hR := sw_wellBalanced_right_interface g_grav α H₀ h0 hP
  have hL := sw_wellBalanced_left_interface g_grav α H₀ hM h0
  rw [fvNCConvexCellRHS_apply]; ext i
  have hRi := congr_fun hR i; have hLi := congr_fun hL i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hRi hLi ⊢
  linear_combination -Δx⁻¹ * (hRi - hLi)

/-- Intended-domain non-vacuity: for every surface elevation `H₀`, `IsLakeAtRestSW H₀` holds. -/
theorem sw_lakeAtRest_exists (H₀ : ℝ) : ∃ u, IsLakeAtRestSW H₀ u :=
  ⟨![1, 0, H₀ - 1], by norm_num, rfl, by simp only [Matrix.cons_val_zero, Matrix.cons_val]; ring⟩

end ShallowWater

/-! ### Section 4.5: Hyperbolized Sainte-Marie Equations -/

section SainteMarie

private lemma fvNCMultiConvexCellRHS_eq_zero_of_interfaces {n K : ℕ} (Δx : ℝ) (α : Fin K → ℝ)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ)}
    {HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {gk : Fin K → (Fin n → ℝ) → ℝ} {uM u0 uP : Fin n → ℝ}
    (hR : fNum u0 uP + ∑ k, ((α k / 2) • (scalarJump (gk k u0) (gk k uP) • HkNum k u0 uP) +
      ((1 - α k) / 2) • (scalarJump (gk k u0) (gk k uP) • Hk k u0)) = f u0)
    (hL : fNum uM u0 - ∑ k, ((α k / 2) • (scalarJump (gk k uM) (gk k u0) • HkNum k uM u0) +
      ((1 - α k) / 2) • (scalarJump (gk k uM) (gk k u0) • Hk k u0)) = f u0) :
    fvNCMultiConvexCellRHS Δx α fNum Hk HkNum gk uM u0 uP = 0 := by
  rw [fvNCMultiConvexCellRHS_apply]; ext i
  have hRi := congr_fun hR i; have hLi := congr_fun hL i
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul] at hRi hLi ⊢
  have hsum := (Finset.sum_add_distrib (s := Finset.univ)
    (f := fun k ↦ α k / 2 * (scalarJump (gk k u0) (gk k uP) * HkNum k u0 uP i) +
      (1 - α k) / 2 * (scalarJump (gk k u0) (gk k uP) * Hk k u0 i))
    (g := fun k ↦ α k / 2 * (scalarJump (gk k uM) (gk k u0) * HkNum k uM u0 i) +
      (1 - α k) / 2 * (scalarJump (gk k uM) (gk k u0) * Hk k u0 i))).symm.trans
    (Finset.sum_congr rfl fun k _ ↦ show _ = α k / 2 * (scalarJump (gk k u0) (gk k uP) *
      HkNum k u0 uP i + scalarJump (gk k uM) (gk k u0) * HkNum k uM u0 i) + (1 - α k) / 2 *
      ((scalarJump (gk k u0) (gk k uP) + scalarJump (gk k uM) (gk k u0)) * Hk k u0 i) by ring)
  linear_combination -Δx⁻¹ * (hRi - hLi - hsum)

/-- Admissible state set `{u : Fin 5 → ℝ | 0 < u 0}` (`h > 0`) for `(h, hv, hw, hp, b)`. -/
@[expose] def smDomain : Set (Fin 5 → ℝ) := {u | 0 < u 0}
theorem smDomain_def : smDomain = {u : Fin 5 → ℝ | 0 < u 0} := rfl
@[simp, grind =] theorem mem_smDomain {u : Fin 5 → ℝ} : u ∈ smDomain ↔ 0 < u 0 := Iff.rfl

/-- Depth-averaged horizontal velocity `v = (hv) / h` for the Sainte-Marie system. -/
@[expose] noncomputable def smV (u : Fin 5 → ℝ) : ℝ := u 1 / u 0
theorem smV_def : smV = fun u ↦ u 1 / u 0 := rfl
@[simp, grind =] theorem smV_apply (u : Fin 5 → ℝ) : smV u = u 1 / u 0 := rfl

/-- Depth-averaged vertical velocity `w = (hw) / h` for the Sainte-Marie system. -/
@[expose] noncomputable def smW (u : Fin 5 → ℝ) : ℝ := u 2 / u 0
theorem smW_def : smW = fun u ↦ u 2 / u 0 := rfl
@[simp, grind =] theorem smW_apply (u : Fin 5 → ℝ) : smW u = u 2 / u 0 := rfl

/-- Non-hydrostatic pressure `p = (hp) / h` for the Sainte-Marie system. -/
@[expose] noncomputable def smP (u : Fin 5 → ℝ) : ℝ := u 3 / u 0
theorem smP_def : smP = fun u ↦ u 3 / u 0 := rfl
@[simp, grind =] theorem smP_apply (u : Fin 5 → ℝ) : smP u = u 3 / u 0 := rfl

/-- Physical conservative flux `(hv, hv² + (1 / 2) g h² + hp, hwv, hpv, 0)` for Sainte-Marie. -/
@[expose] noncomputable def smFlux (g_grav : ℝ) (u : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![u 1, u 1 * smV u + (1 / 2) * g_grav * (u 0) ^ 2 + u 3, u 2 * smV u, u 3 * smV u, 0]
theorem smFlux_def (g_grav : ℝ) : smFlux g_grav = fun u ↦
    ![u 1, u 1 * smV u + (1 / 2) * g_grav * (u 0) ^ 2 + u 3, u 2 * smV u, u 3 * smV u, 0] := rfl
@[simp, grind =] theorem smFlux_apply (g_grav : ℝ) (u : Fin 5 → ℝ) : smFlux g_grav u =
    ![u 1, u 1 * smV u + (1 / 2) * g_grav * (u 0) ^ 2 + u 3, u 2 * smV u, u 3 * smV u, 0] := rfl

/-- Algebraic source vector `(0, 0, 2 p, -2 c² w, 0)` of the hyperbolized Sainte-Marie system. -/
@[expose] noncomputable def smSource (c : ℝ) (u : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![0, 0, 2 * smP u, -2 * c ^ 2 * smW u, 0]
theorem smSource_def (c : ℝ) :
    smSource c = fun u ↦ ![0, 0, 2 * smP u, -2 * c ^ 2 * smW u, 0] := rfl
@[simp, grind =] theorem smSource_apply (c : ℝ) (u : Fin 5 → ℝ) :
    smSource c u = ![0, 0, 2 * smP u, -2 * c ^ 2 * smW u, 0] := rfl

/-- The four scalar nonconservative differential variables `(b, b, v, b)` of Sainte-Marie. -/
@[expose]
noncomputable def smNCVar (k : Fin 4) (u : Fin 5 → ℝ) : ℝ := (![u 4, u 4, smV u, u 4] : Fin 4 → ℝ) k
theorem smNCVar_def : smNCVar = fun k u ↦ (![u 4, u 4, smV u, u 4] : Fin 4 → ℝ) k := rfl
@[simp, grind =] theorem smNCVar_apply (k : Fin 4) (u : Fin 5 → ℝ) :
    smNCVar k u = (![u 4, u 4, smV u, u 4] : Fin 4 → ℝ) k := rfl

/-- The four physical nonconservative vectors `H_k(u)` (`k : Fin 4`) for Sainte-Marie. -/
@[expose] noncomputable def smNCVec (g_grav c : ℝ) (k : Fin 4) (u : Fin 5 → ℝ) : Fin 5 → ℝ :=
  (![![0, g_grav * u 0, 0, 0, 0], ![0, 2 * smP u, 0, 0, 0],
     ![0, 0, 0, c ^ 2 * u 0, 0], ![0, 0, 0, -2 * c ^ 2 * smV u, 0]] : Fin 4 → Fin 5 → ℝ) k
theorem smNCVec_def (g_grav c : ℝ) : smNCVec g_grav c = fun k u ↦
    (![![0, g_grav * u 0, 0, 0, 0], ![0, 2 * smP u, 0, 0, 0],
       ![0, 0, 0, c ^ 2 * u 0, 0], ![0, 0, 0, -2 * c ^ 2 * smV u, 0]] : Fin 4 → Fin 5 → ℝ) k := rfl
@[simp, grind =] theorem smNCVec_apply (g_grav c : ℝ) (k : Fin 4) (u : Fin 5 → ℝ) :
    smNCVec g_grav c k u = (![![0, g_grav * u 0, 0, 0, 0], ![0, 2 * smP u, 0, 0, 0],
      ![0, 0, 0, c ^ 2 * u 0, 0], ![0, 0, 0, -2 * c ^ 2 * smV u, 0]] : Fin 4 → Fin 5 → ℝ) k := rfl

/-- The four two-point numerical nonconservative vectors `H_k^num` using arithmetic means. -/
@[expose] noncomputable def smNCNumVec (g_grav c : ℝ) (k : Fin 4) (uM uP : Fin 5 → ℝ) : Fin 5 → ℝ :=
  (![![0, g_grav * scalarMean (uM 0) (uP 0), 0, 0, 0], ![0, 2 * scalarMean (smP uM) (smP uP), 0, 0,
     0], ![0, 0, 0, c ^ 2 * scalarMean (uM 0) (uP 0), 0],
     ![0, 0, 0, -2 * c ^ 2 * scalarMean (smV uM) (smV uP), 0]] : Fin 4 → Fin 5 → ℝ) k
theorem smNCNumVec_def (g_grav c : ℝ) : smNCNumVec g_grav c = fun k uM uP ↦
    (![![0, g_grav * scalarMean (uM 0) (uP 0), 0, 0, 0], ![0, 2 * scalarMean (smP uM) (smP uP), 0,
       0, 0], ![0, 0, 0, c ^ 2 * scalarMean (uM 0) (uP 0), 0],
       ![0, 0, 0, -2 * c ^ 2 * scalarMean (smV uM) (smV uP), 0]] : Fin 4 → Fin 5 → ℝ) k := rfl
@[simp, grind =] theorem smNCNumVec_apply (g_grav c : ℝ) (k : Fin 4) (uM uP : Fin 5 → ℝ) :
    smNCNumVec g_grav c k uM uP = (![![0, g_grav * scalarMean (uM 0) (uP 0), 0, 0, 0],
      ![0, 2 * scalarMean (smP uM) (smP uP), 0, 0, 0],
      ![0, 0, 0, c ^ 2 * scalarMean (uM 0) (uP 0), 0],
      ![0, 0, 0, -2 * c ^ 2 * scalarMean (smV uM) (smV uP), 0]] : Fin 4 → Fin 5 → ℝ) k := rfl

/-- Total energy `U = (1 / 2) h (v² + w² + p² / c²) + (1 / 2) g h² + g h b` for Sainte-Marie. -/
@[expose] noncomputable def smEntropy (g_grav c : ℝ) (u : Fin 5 → ℝ) : ℝ :=
  (1 / 2) * u 0 * (smV u) ^ 2 + (1 / 2) * u 0 * (smW u) ^ 2 +
    (1 / (2 * c ^ 2)) * u 0 * (smP u) ^ 2 + (1 / 2) * g_grav * (u 0) ^ 2 + g_grav * u 0 * u 4
theorem smEntropy_def (g_grav c : ℝ) : smEntropy g_grav c = fun u ↦
    (1 / 2) * u 0 * (smV u) ^ 2 + (1 / 2) * u 0 * (smW u) ^ 2 + (1 / (2 * c ^ 2)) * u 0 *
      (smP u) ^ 2 + (1 / 2) * g_grav * (u 0) ^ 2 + g_grav * u 0 * u 4 := rfl
@[simp, grind =] theorem smEntropy_apply (g_grav c : ℝ) (u : Fin 5 → ℝ) : smEntropy g_grav c u =
    (1 / 2) * u 0 * (smV u) ^ 2 + (1 / 2) * u 0 * (smW u) ^ 2 + (1 / (2 * c ^ 2)) * u 0 *
      (smP u) ^ 2 + (1 / 2) * g_grav * (u 0) ^ 2 + g_grav * u 0 * u 4 := rfl

/-- Entropy flux `F = U v + (1 / 2) g h² v + h p v` for the hyperbolized Sainte-Marie system. -/
@[expose] noncomputable def smEntropyFlux (g_grav c : ℝ) (u : Fin 5 → ℝ) : ℝ :=
  smEntropy g_grav c u * smV u + (1 / 2) * g_grav * (u 0) ^ 2 * smV u + u 3 * smV u
theorem smEntropyFlux_def (g_grav c : ℝ) : smEntropyFlux g_grav c = fun u ↦
    smEntropy g_grav c u * smV u + (1 / 2) * g_grav * (u 0) ^ 2 * smV u + u 3 * smV u := rfl
@[simp, grind =] theorem smEntropyFlux_apply (g_grav c : ℝ) (u : Fin 5 → ℝ) :
    smEntropyFlux g_grav c u =
      smEntropy g_grav c u * smV u + (1 / 2) * g_grav * (u 0) ^ 2 * smV u + u 3 * smV u := rfl

/-- Entropy variables `ω = (-v² / 2 - w² / 2 - p² / (2 c²) + g h + g b, v, w, p / c², g h)`. -/
@[expose] noncomputable def smEntropyVar (g_grav c : ℝ) (u : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![-(smV u) ^ 2 / 2 - (smW u) ^ 2 / 2 - (smP u) ^ 2 / (2 * c ^ 2) + g_grav * u 0 + g_grav * u 4,
    smV u, smW u, smP u / c ^ 2, g_grav * u 0]
theorem smEntropyVar_def (g_grav c : ℝ) : smEntropyVar g_grav c = fun u ↦
    ![-(smV u) ^ 2 / 2 - (smW u) ^ 2 / 2 - (smP u) ^ 2 / (2 * c ^ 2) +
        g_grav * u 0 + g_grav * u 4, smV u, smW u, smP u / c ^ 2, g_grav * u 0] := rfl
@[simp, grind =] theorem smEntropyVar_apply (g_grav c : ℝ) (u : Fin 5 → ℝ) : smEntropyVar g_grav c u
    = ![-(smV u) ^ 2 / 2 - (smW u) ^ 2 / 2 - (smP u) ^ 2 / (2 * c ^ 2) +
        g_grav * u 0 + g_grav * u 4, smV u, smW u, smP u / c ^ 2, g_grav * u 0] := rfl

/-- The hyperbolized Sainte-Marie flux potential equals `(1 / 2) g h² v` on `smDomain` (`c ≠ 0`). -/
theorem fluxPotential_sm (g_grav c : ℝ) (hc : c ≠ 0) {u : Fin 5 → ℝ} (hu : u ∈ smDomain) :
    fluxPotential (smFlux g_grav) (smEntropyFlux g_grav c) (smEntropyVar g_grav c) u =
      (1 / 2) * g_grav * (u 0) ^ 2 * smV u := by
  have hh : u 0 ≠ 0 := ne_of_gt hu
  simp only [fluxPotential_apply, smFlux_apply, smEntropyFlux_apply, smEntropy_apply,
    smEntropyVar_apply, smV_apply, smW_apply, smP_apply, dotProduct, Fin.sum_univ_five,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hh, hc]; ring

/-- The algebraic source term `smSource c u` produces zero entropy (`ω · S = 0`) when `c ≠ 0`. -/
theorem smEntropyVar_dotProduct_smSource (g_grav c : ℝ) (hc : c ≠ 0) (u : Fin 5 → ℝ) :
    smEntropyVar g_grav c u ⬝ᵥ smSource c u = 0 := by
  simp only [smEntropyVar_apply, smSource_apply, dotProduct, Fin.sum_univ_five, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; field_simp [hc]; ring

/-- Parameter vector `(α₁, α₂, α₃, α₂)` enforcing `α₄ = α₂` for the Sainte-Marie scheme. -/
@[expose] def smAlpha (α₁ α₂ α₃ : ℝ) : Fin 4 → ℝ := ![α₁, α₂, α₃, α₂]
theorem smAlpha_def (α₁ α₂ α₃) : smAlpha α₁ α₂ α₃ = ![α₁, α₂, α₃, α₂] := rfl
@[simp, grind =] theorem smAlpha_apply (α₁ α₂ α₃ k) :
    smAlpha α₁ α₂ α₃ k = (![α₁, α₂, α₃, α₂] : Fin 4 → ℝ) k := rfl

/-- Mass component `f^h = α₁ {{h}} {{v}} + (1 - α₁) {{h v}}` of the Sainte-Marie numerical flux. -/
@[expose] noncomputable def smNumFluxH (α₁ : ℝ) (uM uP : Fin 5 → ℝ) : ℝ :=
  α₁ * scalarMean (uM 0) (uP 0) * scalarMean (smV uM) (smV uP) +
    (1 - α₁) * scalarMean (uM 1) (uP 1)
theorem smNumFluxH_def (α₁) : smNumFluxH α₁ = fun uM uP ↦ α₁ * scalarMean (uM 0) (uP 0) *
    scalarMean (smV uM) (smV uP) + (1 - α₁) * scalarMean (uM 1) (uP 1) := rfl
@[simp, grind =] theorem smNumFluxH_apply (α₁ uM uP) : smNumFluxH α₁ uM uP = α₁ *
    scalarMean (uM 0) (uP 0) * scalarMean (smV uM) (smV uP) +
    (1 - α₁) * scalarMean (uM 1) (uP 1) := rfl

/-- Entropy-conservative conservative numerical flux for the augmented Sainte-Marie equations. -/
@[expose] noncomputable def smNumFlux (g_grav α₁ α₃ : ℝ) (uM uP : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let fh := smNumFluxH α₁ uM uP
  ![fh, fh * scalarMean (smV uM) (smV uP) + (1 - α₁) * g_grav * (scalarMean (uM 0) (uP 0)) ^ 2 +
      (α₁ - 1 / 2) * g_grav * scalarMean ((uM 0) ^ 2) ((uP 0) ^ 2) + α₃ *
      scalarMean (smP uM) (smP uP) * scalarMean (uM 0) (uP 0) +
      (1 - α₃) * scalarMean (uM 3) (uP 3),
    fh * scalarMean (smW uM) (smW uP), fh * scalarMean (smP uM) (smP uP), 0]
theorem smNumFlux_def (g_grav α₁ α₃) : smNumFlux g_grav α₁ α₃ = fun uM uP ↦
    let fh := smNumFluxH α₁ uM uP
    ![fh, fh * scalarMean (smV uM) (smV uP) + (1 - α₁) * g_grav * (scalarMean (uM 0) (uP 0)) ^ 2 +
        (α₁ - 1 / 2) * g_grav * scalarMean ((uM 0) ^ 2) ((uP 0) ^ 2) + α₃ *
        scalarMean (smP uM) (smP uP) * scalarMean (uM 0) (uP 0) +
        (1 - α₃) * scalarMean (uM 3) (uP 3),
      fh * scalarMean (smW uM) (smW uP), fh * scalarMean (smP uM) (smP uP), 0] := rfl
@[simp, grind =] theorem smNumFlux_apply (g_grav α₁ α₃ uM uP) : smNumFlux g_grav α₁ α₃ uM uP =
    let fh := smNumFluxH α₁ uM uP
    ![fh, fh * scalarMean (smV uM) (smV uP) + (1 - α₁) * g_grav * (scalarMean (uM 0) (uP 0)) ^ 2 +
        (α₁ - 1 / 2) * g_grav * scalarMean ((uM 0) ^ 2) ((uP 0) ^ 2) + α₃ *
        scalarMean (smP uM) (smP uP) * scalarMean (uM 0) (uP 0) +
        (1 - α₃) * scalarMean (uM 3) (uP 3),
      fh * scalarMean (smW uM) (smW uP), fh * scalarMean (smP uM) (smP uP), 0] := rfl

/-- Consistency of `smNumFlux` with `smFlux` on `smDomain`. -/
theorem isConsistentFlux_smNumFlux (g_grav α₁ α₃ : ℝ) :
    IsConsistentFlux smDomain (smFlux g_grav) (smNumFlux g_grav α₁ α₃) := by
  intro u hu; have hh : u 0 ≠ 0 := ne_of_gt hu; ext i; fin_cases i <;>
    simp only [smNumFlux_apply, smNumFluxH_apply, smFlux_apply, smV_apply, smW_apply, smP_apply,
      scalarMean_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> field_simp [hh] <;> ring

/-- Symmetry of `smNumFlux` on `smDomain`. -/
theorem isSymmetricFlux_smNumFlux (g_grav α₁ α₃ : ℝ) :
    IsSymmetricFlux smDomain (smNumFlux g_grav α₁ α₃) := by
  intro uMinus _ uPlus _; ext i; fin_cases i <;>
    simp only [smNumFlux_apply, smNumFluxH_apply, scalarMean_apply, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

/-- Consistency of each nonconservative numerical vector `smNCNumVec g_grav c k` on `smDomain`. -/
theorem isConsistentFlux_smNCNumVec (g_grav c : ℝ) (k : Fin 4) :
    IsConsistentFlux smDomain (smNCVec g_grav c k) (smNCNumVec g_grav c k) := by
  intro u _; fin_cases k <;> ext i <;> fin_cases i <;>
    simp only [smNCNumVec_apply, smNCVec_apply, scalarMean_apply, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

/-- Symmetry of each nonconservative numerical vector `smNCNumVec g_grav c k` on `smDomain`. -/
theorem isSymmetricFlux_smNCNumVec (g_grav c : ℝ) (k : Fin 4) :
    IsSymmetricFlux smDomain (smNCNumVec g_grav c k) := by
  intro uMinus _ uPlus _; fin_cases k <;> ext i <;> fin_cases i <;>
    simp only [smNCNumVec_apply, scalarMean_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

/-- Multi-parameter two-point entropy conservation for Sainte-Marie (`α₄ = α₂`, `c ≠ 0`). -/
theorem sm_isNCMultiConvexEntropyConservative (g_grav c α₁ α₂ α₃ : ℝ) (hc : c ≠ 0) :
    IsNCMultiConvexEntropyConservative smDomain (smAlpha α₁ α₂ α₃) (smEntropyVar g_grav c)
      (smFlux g_grav) (smEntropyFlux g_grav c) (smNCVec g_grav c) (smNCNumVec g_grav c)
      smNCVar (smNumFlux g_grav α₁ α₃) := by
  rw [isNCMultiConvexEntropyConservative_iff]; intro uMinus huM uPlus huP
  have hM : uMinus 0 ≠ 0 := ne_of_gt huM; have hP : uPlus 0 ≠ 0 := ne_of_gt huP
  rw [fluxPotential_sm g_grav c hc huM, fluxPotential_sm g_grav c hc huP]
  simp only [vecJump_apply, vecMean_apply, scalarJump_apply, scalarMean_apply, smAlpha_apply,
    smEntropyVar_apply, smNumFlux_apply, smNumFluxH_apply, smNCVec_apply, smNCNumVec_apply,
    smNCVar_apply, smV_apply, smW_apply, smP_apply, dotProduct, Fin.sum_univ_five,
    Fin.sum_univ_four, Fin.isValue, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; field_simp [hM, hP, hc]; ring

/-- Finite-volume total-energy conservation of the Sainte-Marie semi-discretization (`α₄ = α₂`). -/
theorem th_ec_saintmarie (g_grav c α₁ α₂ α₃ : ℝ) (hc : c ≠ 0) :
    IsFVEntropyConservative smDomain (smEntropyVar g_grav c) (smEntropyFlux g_grav c)
      (fun Δx ↦ fvNCMultiConvexCellRHS Δx (smAlpha α₁ α₂ α₃) (smNumFlux g_grav α₁ α₃)
        (smNCVec g_grav c) (smNCNumVec g_grav c) smNCVar) := by
  rw [fvNCMultiConvex_isFVEntropyConservative_iff (smAlpha α₁ α₂ α₃) (smNCVec g_grav c)
    (smNCNumVec g_grav c) smNCVar (isConsistentFlux_smNumFlux g_grav α₁ α₃)]
  exact sm_isNCMultiConvexEntropyConservative g_grav c α₁ α₂ α₃ hc

/-- Lake-at-rest steady state for hyperbolized Sainte-Marie at surface elevation `H₀`. -/
@[expose] def IsLakeAtRestSM (H₀ : ℝ) (u : Fin 5 → ℝ) : Prop :=
  0 < u 0 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0 ∧ u 0 + u 4 = H₀
theorem isLakeAtRestSM_def (H₀ : ℝ) (u : Fin 5 → ℝ) :
    IsLakeAtRestSM H₀ u = (0 < u 0 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0 ∧ u 0 + u 4 = H₀) := rfl
@[simp, grind =] theorem isLakeAtRestSM_iff (H₀ : ℝ) (u : Fin 5 → ℝ) :
    IsLakeAtRestSM H₀ u ↔ 0 < u 0 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0 ∧ u 0 + u 4 = H₀ := Iff.rfl

/-- Right-interface two-point well-balanced identity for Sainte-Marie lake-at-rest states. -/
theorem sm_wellBalanced_right_interface (g_grav c α₁ α₂ α₃ H₀ : ℝ) {uMinus uPlus : Fin 5 → ℝ}
    (hM : IsLakeAtRestSM H₀ uMinus) (hP : IsLakeAtRestSM H₀ uPlus) :
    smNumFlux g_grav α₁ α₃ uMinus uPlus + ∑ k : Fin 4,
      ((smAlpha α₁ α₂ α₃ k / 2) • (scalarJump (smNCVar k uMinus) (smNCVar k uPlus) •
          smNCNumVec g_grav c k uMinus uPlus) +
        ((1 - smAlpha α₁ α₂ α₃ k) / 2) • (scalarJump (smNCVar k uMinus) (smNCVar k uPlus) •
          smNCVec g_grav c k uMinus)) = smFlux g_grav uMinus := by
  rcases hM with ⟨_, hM1, hM2, hM3, hMb⟩; rcases hP with ⟨_, hP1, hP2, hP3, hPb⟩
  have hjump : uPlus 4 - uMinus 4 = uMinus 0 - uPlus 0 := by linarith
  ext i; fin_cases i <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four, smNumFlux_apply,
      smNumFluxH_apply, smFlux_apply, smAlpha_apply, smNCVar_apply, smNCNumVec_apply,
      smNCVec_apply, smV_apply, smW_apply, smP_apply, scalarJump_apply, scalarMean_apply,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hM1, hM2, hM3, hP1, hP2, hP3, zero_div] <;>
    first | ring1 | (rw [hjump]; ring)

/-- Left-interface two-point well-balanced identity for Sainte-Marie lake-at-rest states. -/
theorem sm_wellBalanced_left_interface (g_grav c α₁ α₂ α₃ H₀ : ℝ) {uMinus uPlus : Fin 5 → ℝ}
    (hM : IsLakeAtRestSM H₀ uMinus) (hP : IsLakeAtRestSM H₀ uPlus) :
    smNumFlux g_grav α₁ α₃ uMinus uPlus - ∑ k : Fin 4,
      ((smAlpha α₁ α₂ α₃ k / 2) • (scalarJump (smNCVar k uMinus) (smNCVar k uPlus) •
          smNCNumVec g_grav c k uMinus uPlus) +
        ((1 - smAlpha α₁ α₂ α₃ k) / 2) • (scalarJump (smNCVar k uMinus) (smNCVar k uPlus) •
          smNCVec g_grav c k uPlus)) = smFlux g_grav uPlus := by
  rw [isSymmetricFlux_smNumFlux g_grav α₁ α₃ uMinus hM.1 uPlus hP.1,
    ← sm_wellBalanced_right_interface g_grav c α₁ α₂ α₃ H₀ hP hM, sub_eq_add_neg]
  congr 1; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [isSymmetricFlux_smNCNumVec g_grav c k uMinus hM.1 uPlus hP.1, scalarJump_swap]
  simp only [neg_smul, smul_neg, neg_add_rev, neg_neg, add_comm]

/-- The algebraic source term of the hyperbolized Sainte-Marie system vanishes at lake-at-rest. -/
theorem smSource_eq_zero_of_isLakeAtRestSM (c H₀ : ℝ) {u : Fin 5 → ℝ} (hu : IsLakeAtRestSM H₀ u) :
    smSource c u = 0 := by
  rcases hu with ⟨_, _, h2, h3, _⟩; ext i; fin_cases i <;>
    simp only [smSource_apply, smW_apply, smP_apply, Pi.zero_apply, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h2, h3,
      zero_div, mul_zero]

/-- Three-point finite-volume well-balancedness of the Sainte-Marie scheme at lake-at-rest. -/
theorem lemma_wb_saintemarie (Δx g_grav c α₁ α₂ α₃ H₀ : ℝ) {uMinus u0 uPlus : Fin 5 → ℝ}
    (hM : IsLakeAtRestSM H₀ uMinus) (h0 : IsLakeAtRestSM H₀ u0) (hP : IsLakeAtRestSM H₀ uPlus) :
    fvNCMultiConvexCellRHS Δx (smAlpha α₁ α₂ α₃) (smNumFlux g_grav α₁ α₃) (smNCVec g_grav c)
      (smNCNumVec g_grav c) smNCVar uMinus u0 uPlus = 0 :=
  fvNCMultiConvexCellRHS_eq_zero_of_interfaces Δx (smAlpha α₁ α₂ α₃)
    (sm_wellBalanced_right_interface g_grav c α₁ α₂ α₃ H₀ h0 hP)
    (sm_wellBalanced_left_interface g_grav c α₁ α₂ α₃ H₀ hM h0)

/-- Intended-domain non-vacuity: for every surface elevation `H₀`, `IsLakeAtRestSM H₀` holds. -/
theorem sm_lakeAtRest_exists (H₀ : ℝ) : ∃ u, IsLakeAtRestSM H₀ u :=
  ⟨![1, 0, 0, 0, H₀ - 1], by norm_num, rfl, rfl, rfl,
    by simp only [Matrix.cons_val_zero, Matrix.cons_val]; ring⟩

end SainteMarie

/-! ### Section 4.6: 3D Ideal GLM-MHD Equations -/

section IdealGLMMHD

private lemma sum_univ_nine (f : Fin 9 → ℝ) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  have hu : (Finset.univ : Finset (Fin 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [hu]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.sum_singleton, Fin.reduceEq, or_self, not_false_eq_true]; ring

/-- Velocity vector `v = (ρ v₁ / ρ, ρ v₂ / ρ, ρ v₃ / ρ)` of a 9-component GLM-MHD state. -/
@[expose] noncomputable def mhdVel (u : Fin 9 → ℝ) : Fin 3 → ℝ := ![u 1 / u 0, u 2 / u 0, u 3 / u 0]
theorem mhdVel_def : mhdVel = fun u ↦ ![u 1 / u 0, u 2 / u 0, u 3 / u 0] := rfl
@[simp, grind =] theorem mhdVel_apply (u) : mhdVel u = ![u 1 / u 0, u 2 / u 0, u 3 / u 0] := rfl

/-- Magnetic field vector `B = (B₁, B₂, B₃)` extracted from a GLM-MHD state. -/
@[expose] def mhdB (u : Fin 9 → ℝ) : Fin 3 → ℝ := ![u 5, u 6, u 7]
theorem mhdB_def : mhdB = fun u ↦ ![u 5, u 6, u 7] := rfl
@[simp, grind =] theorem mhdB_apply (u) : mhdB u = ![u 5, u 6, u 7] := rfl

/-- Thermal pressure `p = (γ - 1) (ρ E - (1 / 2) ρ ‖v‖² - (1 / 2) ‖B‖² - (1 / 2) Ψ²)`. -/
@[expose] noncomputable def mhdPressure (γ : ℝ) (u : Fin 9 → ℝ) : ℝ :=
  (γ - 1) * (u 4 - (1 / 2) * u 0 * (mhdVel u ⬝ᵥ mhdVel u) -
    (1 / 2) * (mhdB u ⬝ᵥ mhdB u) - (1 / 2) * (u 8) ^ 2)
theorem mhdPressure_def (γ : ℝ) : mhdPressure γ = fun u ↦ (γ - 1) *
    (u 4 - (1 / 2) * u 0 * (mhdVel u ⬝ᵥ mhdVel u) - (1 / 2) * (mhdB u ⬝ᵥ mhdB u) -
      (1 / 2) * (u 8) ^ 2) := rfl
@[simp, grind =] theorem mhdPressure_apply (γ : ℝ) (u) : mhdPressure γ u = (γ - 1) *
    (u 4 - (1 / 2) * u 0 * (mhdVel u ⬝ᵥ mhdVel u) - (1 / 2) * (mhdB u ⬝ᵥ mhdB u) -
      (1 / 2) * (u 8) ^ 2) := rfl

/-- Admissible physical state set `{u : Fin 9 → ℝ | 0 < ρ ∧ 0 < p}` for ideal GLM-MHD. -/
@[expose] def mhdDomain (γ : ℝ) : Set (Fin 9 → ℝ) := {u | 0 < u 0 ∧ 0 < mhdPressure γ u}
theorem mhdDomain_def (γ) : mhdDomain γ = {u : Fin 9 → ℝ | 0 < u 0 ∧ 0 < mhdPressure γ u} := rfl
@[simp, grind =] theorem mem_mhdDomain {γ : ℝ} {u : Fin 9 → ℝ} :
    u ∈ mhdDomain γ ↔ 0 < u 0 ∧ 0 < mhdPressure γ u := Iff.rfl

/-- Inverse temperature `β = ρ / (2 p)` for ideal GLM-MHD. -/
@[expose] noncomputable def mhdBeta (γ : ℝ) (u : Fin 9 → ℝ) : ℝ := u 0 / (2 * mhdPressure γ u)
theorem mhdBeta_def (γ : ℝ) : mhdBeta γ = fun u ↦ u 0 / (2 * mhdPressure γ u) := rfl
@[simp, grind =] theorem mhdBeta_apply (γ u) : mhdBeta γ u = u 0 / (2 * mhdPressure γ u) := rfl

/-- Scalar Powell entropy contraction `φ = 2 β (v · B)` for ideal GLM-MHD. -/
@[expose]
noncomputable def mhdPhi (γ : ℝ) (u : Fin 9 → ℝ) : ℝ := 2 * mhdBeta γ u * (mhdVel u ⬝ᵥ mhdB u)
theorem mhdPhi_def (γ) : mhdPhi γ = fun u ↦ 2 * mhdBeta γ u * (mhdVel u ⬝ᵥ mhdB u) := rfl
@[simp, grind =] theorem mhdPhi_apply (γ u) :
    mhdPhi γ u = 2 * mhdBeta γ u * (mhdVel u ⬝ᵥ mhdB u) := rfl

/-- Specific thermodynamic entropy `s = log(p / ρ^γ) = log p - γ log ρ`. -/
@[expose] noncomputable def mhdSpecificEntropy (γ : ℝ) (u : Fin 9 → ℝ) : ℝ :=
  Real.log (mhdPressure γ u) - γ * Real.log (u 0)
theorem mhdSpecificEntropy_def (γ) :
    mhdSpecificEntropy γ = fun u ↦ Real.log (mhdPressure γ u) - γ * Real.log (u 0) := rfl
@[simp, grind =] theorem mhdSpecificEntropy_apply (γ u) :
    mhdSpecificEntropy γ u = Real.log (mhdPressure γ u) - γ * Real.log (u 0) := rfl

/-- Mathematical entropy `U = -ρ s / (γ - 1)` for 3D ideal GLM-MHD. -/
@[expose] noncomputable def mhdEntropy (γ : ℝ) (u : Fin 9 → ℝ) : ℝ :=
  -(u 0 * mhdSpecificEntropy γ u) / (γ - 1)
theorem mhdEntropy_def (γ) : mhdEntropy γ = fun u ↦ -(u 0 * mhdSpecificEntropy γ u) / (γ - 1) := rfl
@[simp, grind =] theorem mhdEntropy_apply (γ u) :
    mhdEntropy γ u = -(u 0 * mhdSpecificEntropy γ u) / (γ - 1) := rfl

/-- Entropy flux `F_j = -(ρ s / (γ - 1)) v_j` in coordinate direction `j : Fin 3`. -/
@[expose] noncomputable def mhdEntropyFlux (γ : ℝ) (j : Fin 3) (u : Fin 9 → ℝ) : ℝ :=
  mhdEntropy γ u * mhdVel u j
theorem mhdEntropyFlux_def (γ j) : mhdEntropyFlux γ j = fun u ↦ mhdEntropy γ u * mhdVel u j := rfl
@[simp, grind =] theorem mhdEntropyFlux_apply (γ j u) :
    mhdEntropyFlux γ j u = mhdEntropy γ u * mhdVel u j := rfl

/-- Entropy variables `ω = ((γ - s) / (γ - 1) - β ‖v‖², 2 β v, -2 β, 2 β B, 2 β Ψ)`. -/
@[expose] noncomputable def mhdEntropyVar (γ : ℝ) (u : Fin 9 → ℝ) : Fin 9 → ℝ :=
  let β := mhdBeta γ u; let v := mhdVel u; let B := mhdB u
  ![(γ - mhdSpecificEntropy γ u) / (γ - 1) - β * (v ⬝ᵥ v), 2 * β * v 0, 2 * β * v 1, 2 * β * v 2,
    -2 * β, 2 * β * B 0, 2 * β * B 1, 2 * β * B 2, 2 * β * u 8]
theorem mhdEntropyVar_def (γ : ℝ) : mhdEntropyVar γ = fun u ↦
    let β := mhdBeta γ u; let v := mhdVel u; let B := mhdB u
    ![(γ - mhdSpecificEntropy γ u) / (γ - 1) - β * (v ⬝ᵥ v), 2 * β * v 0, 2 * β * v 1, 2 * β * v 2,
      -2 * β, 2 * β * B 0, 2 * β * B 1, 2 * β * B 2, 2 * β * u 8] := rfl
@[simp, grind =] theorem mhdEntropyVar_apply (γ : ℝ) (u : Fin 9 → ℝ) : mhdEntropyVar γ u =
    let β := mhdBeta γ u; let v := mhdVel u; let B := mhdB u
    ![(γ - mhdSpecificEntropy γ u) / (γ - 1) - β * (v ⬝ᵥ v), 2 * β * v 0, 2 * β * v 1, 2 * β * v 2,
      -2 * β, 2 * β * B 0, 2 * β * B 1, 2 * β * B 2, 2 * β * u 8] := rfl

/-- Conservative flux `f_j(u)` in coordinate direction `j : Fin 3` for 3D ideal GLM-MHD. -/
@[expose] noncomputable def mhdFlux (γ c_h : ℝ) (j : Fin 3) (u : Fin 9 → ℝ) : Fin 9 → ℝ :=
  let v := mhdVel u; let B := mhdB u; let p := mhdPressure γ u; let b2 := B ⬝ᵥ B
  let pt := p + b2 / 2; let d : Fin 3 → ℝ := fun i ↦ if i = j then 1 else 0
  ![u 0 * v j, u 0 * v 0 * v j + pt * d 0 - B 0 * B j, u 0 * v 1 * v j + pt * d 1 - B 1 * B j,
    u 0 * v 2 * v j + pt * d 2 - B 2 * B j,
    v j * (u 0 * (v ⬝ᵥ v) / 2 + γ * p / (γ - 1) + b2) - B j * (v ⬝ᵥ B) + c_h * u 8 * B j,
    v j * B 0 - B j * v 0 + c_h * u 8 * d 0, v j * B 1 - B j * v 1 + c_h * u 8 * d 1,
    v j * B 2 - B j * v 2 + c_h * u 8 * d 2, c_h * B j]
theorem mhdFlux_def (γ c_h : ℝ) (j : Fin 3) : mhdFlux γ c_h j = fun u ↦
    let v := mhdVel u; let B := mhdB u; let p := mhdPressure γ u; let b2 := B ⬝ᵥ B
    let pt := p + b2 / 2; let d : Fin 3 → ℝ := fun i ↦ if i = j then 1 else 0
    ![u 0 * v j, u 0 * v 0 * v j + pt * d 0 - B 0 * B j, u 0 * v 1 * v j + pt * d 1 - B 1 * B j,
      u 0 * v 2 * v j + pt * d 2 - B 2 * B j,
      v j * (u 0 * (v ⬝ᵥ v) / 2 + γ * p / (γ - 1) + b2) - B j * (v ⬝ᵥ B) + c_h * u 8 * B j,
      v j * B 0 - B j * v 0 + c_h * u 8 * d 0, v j * B 1 - B j * v 1 + c_h * u 8 * d 1,
      v j * B 2 - B j * v 2 + c_h * u 8 * d 2, c_h * B j] := rfl
@[simp, grind =] theorem mhdFlux_apply (γ c_h : ℝ) (j : Fin 3) (u : Fin 9 → ℝ) : mhdFlux γ c_h j u =
    let v := mhdVel u; let B := mhdB u; let p := mhdPressure γ u; let b2 := B ⬝ᵥ B
    let pt := p + b2 / 2; let d : Fin 3 → ℝ := fun i ↦ if i = j then 1 else 0
    ![u 0 * v j, u 0 * v 0 * v j + pt * d 0 - B 0 * B j, u 0 * v 1 * v j + pt * d 1 - B 1 * B j,
      u 0 * v 2 * v j + pt * d 2 - B 2 * B j,
      v j * (u 0 * (v ⬝ᵥ v) / 2 + γ * p / (γ - 1) + b2) - B j * (v ⬝ᵥ B) + c_h * u 8 * B j,
      v j * B 0 - B j * v 0 + c_h * u 8 * d 0, v j * B 1 - B j * v 1 + c_h * u 8 * d 1,
      v j * B 2 - B j * v 2 + c_h * u 8 * d 2, c_h * B j] := rfl

/-- Powell nonconservative vector `(0, B, v · B, v, 0)` multiplying `∂_{x_j} B_j`. -/
@[expose] noncomputable def mhdPowellVec (u : Fin 9 → ℝ) : Fin 9 → ℝ :=
  ![0, mhdB u 0, mhdB u 1, mhdB u 2, mhdVel u ⬝ᵥ mhdB u, mhdVel u 0, mhdVel u 1, mhdVel u 2, 0]
theorem mhdPowellVec_def : mhdPowellVec = fun u ↦ ![0, mhdB u 0, mhdB u 1, mhdB u 2,
    mhdVel u ⬝ᵥ mhdB u, mhdVel u 0, mhdVel u 1, mhdVel u 2, 0] := rfl
@[simp, grind =] theorem mhdPowellVec_apply (u : Fin 9 → ℝ) : mhdPowellVec u = ![0, mhdB u 0,
    mhdB u 1, mhdB u 2, mhdVel u ⬝ᵥ mhdB u, mhdVel u 0, mhdVel u 1, mhdVel u 2, 0] := rfl

/-- GLM nonconservative vector `(0, 0, v_j Ψ, 0, v_j)` multiplying `∂_{x_j} Ψ`. -/
@[expose] noncomputable def mhdGLMVec (j : Fin 3) (u : Fin 9 → ℝ) : Fin 9 → ℝ :=
  ![0, 0, 0, 0, mhdVel u j * u 8, 0, 0, 0, mhdVel u j]
theorem mhdGLMVec_def (j) : mhdGLMVec j = fun u ↦ ![0, 0, 0, 0, mhdVel u j * u 8, 0, 0, 0,
    mhdVel u j] := rfl
@[simp, grind =] theorem mhdGLMVec_apply (j u) : mhdGLMVec j u = ![0, 0, 0, 0, mhdVel u j * u 8,
    0, 0, 0, mhdVel u j] := rfl

/-- Two-column nonconservative matrix `[mhdPowellVec, mhdGLMVec j]` in direction `j : Fin 3`. -/
@[expose] noncomputable def mhdNCMat (j : Fin 3) (u : Fin 9 → ℝ) : Matrix (Fin 9) (Fin 2) ℝ :=
  Matrix.of fun i k ↦ match k with | 0 => mhdPowellVec u i | 1 => mhdGLMVec j u i
theorem mhdNCMat_def (j : Fin 3) : mhdNCMat j = fun u ↦
    Matrix.of fun i k ↦ match k with | 0 => mhdPowellVec u i | 1 => mhdGLMVec j u i := rfl
@[simp, grind =] theorem mhdNCMat_apply (j : Fin 3) (u : Fin 9 → ℝ) : mhdNCMat j u =
    Matrix.of fun i k ↦ match k with | 0 => mhdPowellVec u i | 1 => mhdGLMVec j u i := rfl

/-- Two-component nonconservative differential variable `(B_j, Ψ)` in direction `j : Fin 3`. -/
@[expose] def mhdNCVar (j : Fin 3) (u : Fin 9 → ℝ) : Fin 2 → ℝ := ![mhdB u j, u 8]
theorem mhdNCVar_def (j : Fin 3) : mhdNCVar j = fun u ↦ ![mhdB u j, u 8] := rfl
@[simp, grind =] theorem mhdNCVar_apply (j u) : mhdNCVar j u = ![mhdB u j, u 8] := rfl

/-- Closed-form entropy potential `ψ_j = ρ v_j + β v_j ‖B‖² + 2 β c_h B_j Ψ - φ B_j`. -/
@[expose] noncomputable def mhdFluxPotential (γ c_h : ℝ) (j : Fin 3) (u : Fin 9 → ℝ) : ℝ :=
  u 0 * mhdVel u j + mhdBeta γ u * mhdVel u j * (mhdB u ⬝ᵥ mhdB u) +
    2 * mhdBeta γ u * c_h * mhdB u j * u 8 - mhdPhi γ u * mhdB u j
theorem mhdFluxPotential_def (γ c_h : ℝ) (j : Fin 3) : mhdFluxPotential γ c_h j = fun u ↦
    u 0 * mhdVel u j + mhdBeta γ u * mhdVel u j * (mhdB u ⬝ᵥ mhdB u) +
      2 * mhdBeta γ u * c_h * mhdB u j * u 8 - mhdPhi γ u * mhdB u j := rfl
@[simp, grind =] theorem mhdFluxPotential_apply (γ c_h : ℝ) (j : Fin 3) (u : Fin 9 → ℝ) :
    mhdFluxPotential γ c_h j u = u 0 * mhdVel u j + mhdBeta γ u * mhdVel u j * (mhdB u ⬝ᵥ mhdB u) +
      2 * mhdBeta γ u * c_h * mhdB u j * u 8 - mhdPhi γ u * mhdB u j := rfl

/-- Exact entropy potential identity `ω · f_j - F_j = ρ v_j + β v_j ‖B‖² + 2 β c_h B_j Ψ - φ B_j`
for 3D ideal GLM-MHD on `mhdDomain γ` with `1 < γ`. -/
theorem fluxPotential_mhd (γ c_h : ℝ) (hγ : 1 < γ) (j : Fin 3) {u : Fin 9 → ℝ}
    (hu : u ∈ mhdDomain γ) :
    fluxPotential (mhdFlux γ c_h j) (mhdEntropyFlux γ j) (mhdEntropyVar γ) u =
      mhdFluxPotential γ c_h j u := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ)
  have hp : mhdPressure γ u ≠ 0 := ne_of_gt hu.2
  fin_cases j <;>
    simp only [fluxPotential_apply, mhdFlux_apply, mhdEntropyFlux_apply, mhdEntropy_apply,
      mhdEntropyVar_apply, mhdFluxPotential_apply, mhdPhi_apply, mhdBeta_apply, dotProduct,
      sum_univ_nine, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ite_true, ite_false,
      Fin.reduceEq] <;> field_simp [hγ1, hp] <;> ring

/-- Exact contraction of the Powell nonconservative vector with `ω`: `ω · H_Powell = φ`. -/
theorem mhdEntropyVar_dotProduct_mhdPowellVec (γ : ℝ) (u : Fin 9 → ℝ) :
    mhdEntropyVar γ u ⬝ᵥ mhdPowellVec u = mhdPhi γ u := by
  simp only [mhdEntropyVar_apply, mhdPowellVec_apply, mhdPhi_apply, dotProduct, sum_univ_nine,
    Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Exact orthogonality of the GLM nonconservative vector to `ω`: `ω · H_GLM,j = 0`. -/
theorem mhdEntropyVar_dotProduct_mhdGLMVec (γ : ℝ) (j : Fin 3) (u : Fin 9 → ℝ) :
    mhdEntropyVar γ u ⬝ᵥ mhdGLMVec j u = 0 := by
  simp only [mhdEntropyVar_apply, mhdGLMVec_apply, dotProduct, sum_univ_nine, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Contraction of the GLM-MHD nonconservative matrix transpose with `ω`: `(H_j)ᵀ ω = (φ, 0)`. -/
theorem mhdNCMat_transpose_mulVec_mhdEntropyVar (γ : ℝ) (j : Fin 3) (u : Fin 9 → ℝ) :
    (mhdNCMat j u)ᵀ *ᵥ mhdEntropyVar γ u = ![mhdPhi γ u, 0] := by
  ext k; fin_cases k
  · have h := (dotProduct_comm _ _).trans (mhdEntropyVar_dotProduct_mhdPowellVec γ u)
    simpa only [mhdNCMat_apply, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply,
      Fin.zero_eta, Matrix.cons_val_zero] using h
  · have h := (dotProduct_comm _ _).trans (mhdEntropyVar_dotProduct_mhdGLMVec γ j u)
    simpa only [mhdNCMat_apply, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply,
      Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] using h

/-- Exact equivalence between the `α = 0` generalized nonconservative entropy-conservation
condition and the Derigs–Winters–Gassner–Walch GLM-MHD interface condition. -/
theorem mhd_isNCConvexEntropyConservative_zero_iff (γ c_h : ℝ) (hγ : 1 < γ) (j : Fin 3)
    (fNum : (Fin 9 → ℝ) → (Fin 9 → ℝ) → (Fin 9 → ℝ))
    (HNum : (Fin 9 → ℝ) → (Fin 9 → ℝ) → Matrix (Fin 9) (Fin 2) ℝ) :
    IsNCConvexEntropyConservative (mhdDomain γ) 0 (mhdEntropyVar γ) (mhdFlux γ c_h j)
        (mhdEntropyFlux γ j) (mhdNCMat j) (mhdNCVar j) fNum HNum ↔
      ∀ uMinus ∈ mhdDomain γ, ∀ uPlus ∈ mhdDomain γ,
        vecJump (mhdEntropyVar γ uMinus) (mhdEntropyVar γ uPlus) ⬝ᵥ fNum uMinus uPlus -
            scalarMean (mhdPhi γ uMinus) (mhdPhi γ uPlus) *
              scalarJump (mhdB uMinus j) (mhdB uPlus j) =
          scalarJump (uMinus 0 * mhdVel uMinus j) (uPlus 0 * mhdVel uPlus j) +
            scalarJump (mhdBeta γ uMinus * mhdVel uMinus j * (mhdB uMinus ⬝ᵥ mhdB uMinus))
              (mhdBeta γ uPlus * mhdVel uPlus j * (mhdB uPlus ⬝ᵥ mhdB uPlus)) +
            scalarJump (2 * mhdBeta γ uMinus * c_h * mhdB uMinus j * uMinus 8)
              (2 * mhdBeta γ uPlus * c_h * mhdB uPlus j * uPlus 8) -
            scalarJump (mhdPhi γ uMinus * mhdB uMinus j) (mhdPhi γ uPlus * mhdB uPlus j) := by
  rw [isNCConvexEntropyConservative_iff]
  refine forall₂_congr fun uMinus huM ↦ forall₂_congr fun uPlus huP ↦ ?_
  rw [fluxPotential_mhd γ c_h hγ j huM, fluxPotential_mhd γ c_h hγ j huP,
    mhdNCMat_transpose_mulVec_mhdEntropyVar γ j uMinus,
    mhdNCMat_transpose_mulVec_mhdEntropyVar γ j uPlus]
  simp only [zero_mul, sub_zero, one_mul, vecMean_apply, vecJump_apply, mhdNCVar_apply,
    scalarMean_apply, scalarJump_apply, mhdFluxPotential_apply, dotProduct, Fin.sum_univ_two,
    Fin.isValue, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_zero, mul_zero, div_eq_inv_mul]; constructor <;> intro h <;> linarith

/-- Equivalence between finite-volume entropy conservation of the first-form (`α = 0`) GLM-MHD
semi-discretization and the interface flux-potential jump condition. -/
theorem mhd_fvNCForm1_isFVEntropyConservative_iff (γ c_h : ℝ) (hγ : 1 < γ) (j : Fin 3)
    {fNum : (Fin 9 → ℝ) → (Fin 9 → ℝ) → (Fin 9 → ℝ)}
    (hf : IsConsistentFlux (mhdDomain γ) (mhdFlux γ c_h j) fNum) :
    IsFVEntropyConservative (mhdDomain γ) (mhdEntropyVar γ) (mhdEntropyFlux γ j)
        (fun Δx ↦ fvNCForm1CellRHS Δx fNum (mhdNCMat j) (mhdNCVar j)) ↔
      ∀ uMinus ∈ mhdDomain γ, ∀ uPlus ∈ mhdDomain γ,
        vecJump (mhdEntropyVar γ uMinus) (mhdEntropyVar γ uPlus) ⬝ᵥ fNum uMinus uPlus -
            scalarMean (mhdPhi γ uMinus) (mhdPhi γ uPlus) *
              scalarJump (mhdB uMinus j) (mhdB uPlus j) =
          scalarJump (mhdFluxPotential γ c_h j uMinus) (mhdFluxPotential γ c_h j uPlus) := by
  have hEq : (fun Δx ↦ fvNCForm1CellRHS Δx fNum (mhdNCMat j) (mhdNCVar j)) = fun Δx ↦
      fvNCConvexCellRHS Δx 0 fNum (mhdNCMat j) (fun _ _ ↦ 0) (mhdNCVar j) := by
    funext Δx uM u0 uP; exact (fvNCConvexCellRHS_zero ..).symm
  rw [hEq, th_ec_linear_combination_ec 0 (mhdNCMat j) (mhdNCVar j) (fun _ _ ↦ 0) hf,
    mhd_isNCConvexEntropyConservative_zero_iff γ c_h hγ j fNum (fun _ _ ↦ 0)]
  refine forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ ?_
  simp only [scalarJump_apply, mhdFluxPotential_apply]; constructor <;> intro h <;> linarith

/-- Intended-domain non-vacuity: for every adiabatic index `γ > 1`, `mhdDomain γ` is nonempty. -/
theorem mhdDomain_nonempty {γ : ℝ} (hγ : 1 < γ) : (mhdDomain γ).Nonempty := by
  refine ⟨![1, 0, 0, 0, 1, 0, 0, 0, 0], by norm_num, ?_⟩
  simp only [mhdPressure_apply, mhdVel_apply, mhdB_apply, dotProduct, Fin.sum_univ_three,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith

end IdealGLMMHD

end Papers.arxiv_2603_18978
