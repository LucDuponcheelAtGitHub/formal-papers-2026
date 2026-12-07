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

public import PaperLib.Analysis.Real.LogarithmicMean
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2603_18978.NonconservativeSystems

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compressible Euler Equations in Nonconservative Internal-Energy Form

Formalization of Section 4.7 of Artiano–Ranocha (`arXiv:2603.18978`) under standard Lean axioms:
* **System & sign-discrepancy counterexamples**: augmented state
  `u = (ρ, ρv, ρe, φ)` on `eulerDomain`, PDE-consistent matrix `eulerNCMat` / `eulerNCNumMat`
  with `(2, 1) ↦ -vNum`, and counterexamples `not_eulerNCNumMatPaper_totalEnergy_ec` and
  `not_eulerNCNumMatPaper_entropy_ec` for the printed `+vNum` matrix `eulerNCNumMatPaper`.
* **Total energy conservation** (Section 4.7.1): `eulerTotalEnergy`,
  `fluxPotential_eulerTotalEnergy`,
  `IsEulerKEP`, `thm_total_energy_conservation_cond`, `thm_total_energy_conservation`.
* **Thermodynamic entropy conservation** (Section 4.7.2):
  `eulerSpecEntropy`, `eulerEntropy`, `fluxPotential_eulerEntropy`, `eulerECFlux`,
  `eulerEC_isNCConvexEntropyConservative`, `eulerEC_fvNCForm3_isFVEntropyConservative`,
  `eulerEC_isEulerKEP`, `eulerEC_totalEnergy_isFVEntropyConservative`.
* **Entropy stability** (Section 4.7.2, and
  KEP remark): `realSign`, `eulerInterfaceVel`, `eulerESFlux`, `eulerES_form3_residual_eq`,
  `eulerES_isNCConvexEntropyStable`, `eulerES_fvNCForm3_isFVEntropyStable`,
  `eulerESKEP_fvNCForm3_isFVEntropyStable`, `eulerESKEP_zero_totalEnergy_isFVEntropyConservative`.
* **KEP, PEP, and induced total energy fluxes** (Section 4.7.3): `euler_pep_momentum_vel`,
  `euler_pep_internalEnergy`, `eulerEC_pep`, `eulerShima_pep`, `euler_inducedTotalEnergyFlux_kep`,
  `euler_inducedTotalEnergyFlux_ranocha`, `euler_inducedTotalEnergyFlux_shima`.

## Formalization Notes

In `arXiv:2603.18978v3` (Eq. (174)), the printed entry `(3, 2)` of `H^{num}` appears as
`+v^{num}` rather than `-v^{num}`, whereas the PDE Eq. (170) has `-v ∂_x p` and both
entropy-conservation derivations use `-v^{num}`. Theorems `not_eulerNCNumMatPaper_totalEnergy_ec`
and `not_eulerNCNumMatPaper_entropy_ec` verify that the printed `+v^{num}` sign fails both
conservation conditions on `eulerDomain`, while `eulerNCNumMat` satisfies all claimed results.
-/

public section

namespace Papers.arxiv_2603_18978

open NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### System Definition and Nonconservative Coupling Matrices -/

section SystemDefinition

/-- Velocity `v = (ρ v) / ρ` for the augmented compressible Euler state `u = (ρ, ρ v, ρ e, φ)`. -/
@[expose] noncomputable def eulerVel (u : Fin 4 → ℝ) : ℝ := u 1 / u 0
theorem eulerVel_def : eulerVel = fun u ↦ u 1 / u 0 := rfl
@[simp, grind =] theorem eulerVel_apply (u : Fin 4 → ℝ) : eulerVel u = u 1 / u 0 := rfl

/-- Specific internal energy `e = (ρ e) / ρ` for `u = (ρ, ρ v, ρ e, φ)`. -/
@[expose] noncomputable def eulerIntEnergy (u : Fin 4 → ℝ) : ℝ := u 2 / u 0
theorem eulerIntEnergy_def : eulerIntEnergy = fun u ↦ u 2 / u 0 := rfl
@[simp, grind =] theorem eulerIntEnergy_apply (u : Fin 4 → ℝ) : eulerIntEnergy u = u 2 / u 0 := rfl

/-- Ideal-gas pressure `p = (γ - 1) (ρ e)` with adiabatic index `γ`. -/
@[expose] def eulerPress (γ : ℝ) (u : Fin 4 → ℝ) : ℝ := (γ - 1) * u 2
theorem eulerPress_def (γ : ℝ) : eulerPress γ = fun u ↦ (γ - 1) * u 2 := rfl
@[simp, grind =] theorem eulerPress_apply (γ : ℝ) (u : Fin 4 → ℝ) :
    eulerPress γ u = (γ - 1) * u 2 := rfl

/-- Admissible state set `{u : Fin 4 → ℝ | 0 < u 0 ∧ 0 < u 2}` (`ρ > 0` and `ρ e > 0`). -/
@[expose] def eulerDomain : Set (Fin 4 → ℝ) := {u | 0 < u 0 ∧ 0 < u 2}
theorem eulerDomain_def : eulerDomain = {u : Fin 4 → ℝ | 0 < u 0 ∧ 0 < u 2} := rfl
@[simp, grind =] theorem mem_eulerDomain {u : Fin 4 → ℝ} :
    u ∈ eulerDomain ↔ 0 < u 0 ∧ 0 < u 2 := Iff.rfl

/-- Ideal-gas pressure is strictly positive on `eulerDomain` whenever `1 < γ`. -/
theorem eulerPress_pos {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ} (hu : u ∈ eulerDomain) :
    0 < eulerPress γ u := mul_pos (sub_pos.mpr hγ) hu.2

/-- Physical conservative flux `(ρ v, ρ v² + p, ρ e v + p v, 0)` of the augmented Euler system. -/
@[expose] noncomputable def eulerFlux (γ : ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![u 1, u 1 * eulerVel u + eulerPress γ u, u 2 * eulerVel u + eulerPress γ u * eulerVel u, 0]
theorem eulerFlux_def (γ : ℝ) : eulerFlux γ = fun u ↦
    ![u 1, u 1 * eulerVel u + eulerPress γ u,
      u 2 * eulerVel u + eulerPress γ u * eulerVel u, 0] := rfl
@[simp, grind =] theorem eulerFlux_apply (γ : ℝ) (u : Fin 4 → ℝ) : eulerFlux γ u =
    ![u 1, u 1 * eulerVel u + eulerPress γ u,
      u 2 * eulerVel u + eulerPress γ u * eulerVel u, 0] := rfl

/-- Four-component numerical flux `(f^ρ, f^{ρv}, f^{ρe}, 0)` for static gravity (`∂_t φ = 0`). -/
@[expose] def eulerNumFlux (fRho fRhoV fRhoE : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (uM uP : Fin 4 → ℝ) : Fin 4 → ℝ := ![fRho uM uP, fRhoV uM uP, fRhoE uM uP, 0]
theorem eulerNumFlux_def (fRho fRhoV fRhoE : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) :
    eulerNumFlux fRho fRhoV fRhoE = fun uM uP ↦ ![fRho uM uP, fRhoV uM uP, fRhoE uM uP, 0] := rfl
@[simp, grind =] theorem eulerNumFlux_apply (fRho fRhoV fRhoE : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (uM uP : Fin 4 → ℝ) :
    eulerNumFlux fRho fRhoV fRhoE uM uP = ![fRho uM uP, fRhoV uM uP, fRhoE uM uP, 0] := rfl

/-- Nonconservative differential variable `g(u) = (φ, p)` for the augmented Euler system. -/
@[expose] def eulerNCVar (γ : ℝ) (u : Fin 4 → ℝ) : Fin 2 → ℝ := ![u 3, eulerPress γ u]
theorem eulerNCVar_def (γ : ℝ) : eulerNCVar γ = fun u ↦ ![u 3, eulerPress γ u] := rfl
@[simp, grind =] theorem eulerNCVar_apply (γ : ℝ) (u : Fin 4 → ℝ) :
    eulerNCVar γ u = ![u 3, eulerPress γ u] := rfl

/-- Continuous nonconservative coupling matrix `H(u)` with `+ρ` on `∂_x φ` and `-v` on `∂_x p`. -/
@[expose] noncomputable def eulerNCMat (u : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  !![0, 0; u 0, 0; 0, -eulerVel u; 0, 0]
theorem eulerNCMat_def : eulerNCMat = fun u ↦ !![0, 0; u 0, 0; 0, -eulerVel u; 0, 0] := rfl
@[simp, grind =] theorem eulerNCMat_apply (u : Fin 4 → ℝ) :
    eulerNCMat u = !![0, 0; u 0, 0; 0, -eulerVel u; 0, 0] := rfl

/-- Two-point nonconservative matrix `H^num` with entries `(1, 0) ↦ ρNum` and `(2, 1) ↦ -vNum`. -/
@[expose] def eulerNCNumMat (ρNum vNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (uM uP : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  !![0, 0; ρNum uM uP, 0; 0, -vNum uM uP; 0, 0]
theorem eulerNCNumMat_def (ρNum vNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) :
    eulerNCNumMat ρNum vNum = fun uM uP ↦ !![0, 0; ρNum uM uP, 0; 0, -vNum uM uP; 0, 0] := rfl
@[simp, grind =] theorem eulerNCNumMat_apply (ρNum vNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (uM uP : Fin 4 → ℝ) :
    eulerNCNumMat ρNum vNum uM uP = !![0, 0; ρNum uM uP, 0; 0, -vNum uM uP; 0, 0] := rfl

/-- Consistency of `eulerNCNumMat` with `eulerNCMat` when `ρNum` and `vNum` are consistent. -/
theorem isConsistentFlux_eulerNCNumMat {ρNum vNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ}
    (hρ : IsConsistentFlux eulerDomain (fun u ↦ u 0) ρNum)
    (hv : IsConsistentFlux eulerDomain eulerVel vNum) :
    IsConsistentFlux eulerDomain eulerNCMat (eulerNCNumMat ρNum vNum) := by
  intro u hu; ext i j; fin_cases i <;> fin_cases j <;>
    simp [eulerNCNumMat_apply, eulerNCMat_apply, hρ.apply hu, hv.apply hu]

/-- Symmetry of `eulerNCNumMat` when `ρNum` and `vNum` are symmetric. -/
theorem isSymmetricFlux_eulerNCNumMat {ρNum vNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ}
    (hρ : IsSymmetricFlux eulerDomain ρNum) (hv : IsSymmetricFlux eulerDomain vNum) :
    IsSymmetricFlux eulerDomain (eulerNCNumMat ρNum vNum) := by
  intro uM huM uP huP; ext i j; fin_cases i <;> fin_cases j <;>
    simp [eulerNCNumMat_apply, hρ.apply huM huP, hv.apply huM huP]

/-- Two-point nonconservative matrix with the printed `+vNum` sign in entry `(2, 1)`, used for
sign-discrepancy counterexamples. -/
@[expose] def eulerNCNumMatPaper (ρNum vNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (uM uP : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  !![0, 0; ρNum uM uP, 0; 0, vNum uM uP; 0, 0]
theorem eulerNCNumMatPaper_def (ρNum vNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) :
    eulerNCNumMatPaper ρNum vNum = fun uM uP ↦ !![0, 0; ρNum uM uP, 0; 0, vNum uM uP; 0, 0] := rfl
@[simp, grind =] theorem eulerNCNumMatPaper_apply (ρNum vNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (uM uP : Fin 4 → ℝ) :
    eulerNCNumMatPaper ρNum vNum uM uP = !![0, 0; ρNum uM uP, 0; 0, vNum uM uP; 0, 0] := rfl

private lemma eulerNCNumMat_mulVec (ρNum vNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (uM uP : Fin 4 → ℝ) (w : Fin 2 → ℝ) :
    eulerNCNumMat ρNum vNum uM uP *ᵥ w = ![0, ρNum uM uP * w 0, -vNum uM uP * w 1, 0] := by
  ext i; fin_cases i <;> simp [eulerNCNumMat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma eulerNCNumMatPaper_mulVec (ρNum vNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (uM uP : Fin 4 → ℝ) (w : Fin 2 → ℝ) :
    eulerNCNumMatPaper ρNum vNum uM uP *ᵥ w = ![0, ρNum uM uP * w 0, vNum uM uP * w 1, 0] := by
  ext i; fin_cases i <;>
    simp [eulerNCNumMatPaper_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma fvNCForm3_of_isNCConvex_ec {n m : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    (hf : IsConsistentFlux Y f fNum)
    (hec : IsNCConvexEntropyConservative Y 1 ω f F H g fNum HNum) :
    IsFVEntropyConservative Y ω F (fun Δx ↦ fvNCForm3CellRHS Δx fNum HNum g) := by
  have hrhs : (fun Δx ↦ fvNCForm3CellRHS Δx fNum HNum g) =
      (fun Δx ↦ fvNCConvexCellRHS Δx 1 fNum H HNum g) := by
    funext Δx uM u0 uP; exact (fvNCConvexCellRHS_one Δx fNum H HNum g uM u0 uP).symm
  rw [hrhs, th_ec_linear_combination_ec 1 H g HNum hf]; exact hec

private lemma fvNCForm3_of_isNCConvex_es {n m : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    (hf : IsConsistentFlux Y f fNum)
    (hes : IsNCConvexEntropyStable Y 1 ω f F H g fNum HNum) :
    IsFVEntropyStable Y ω F (fun Δx ↦ fvNCForm3CellRHS Δx fNum HNum g) := by
  have hrhs : (fun Δx ↦ fvNCForm3CellRHS Δx fNum HNum g) =
      (fun Δx ↦ fvNCConvexCellRHS Δx 1 fNum H HNum g) := by
    funext Δx uM u0 uP; exact (fvNCConvexCellRHS_one Δx fNum H HNum g uM u0 uP).symm
  rw [hrhs, th_ec_linear_combination_es 1 H g HNum hf]; exact hes

end SystemDefinition

/-! ### Total Energy Conservation and KEP Conditions -/

section TotalEnergyConservation

/-- Total energy `U_{ρE} = ρ e + (1 / 2) ρ v² + ρ φ` for the augmented Euler system. -/
@[expose] noncomputable def eulerTotalEnergy (u : Fin 4 → ℝ) : ℝ :=
  u 2 + (1 / 2) * u 0 * (eulerVel u) ^ 2 + u 0 * u 3
theorem eulerTotalEnergy_def : eulerTotalEnergy = fun u ↦
    u 2 + (1 / 2) * u 0 * (eulerVel u) ^ 2 + u 0 * u 3 := rfl
@[simp, grind =] theorem eulerTotalEnergy_apply (u : Fin 4 → ℝ) : eulerTotalEnergy u =
    u 2 + (1 / 2) * u 0 * (eulerVel u) ^ 2 + u 0 * u 3 := rfl

/-- Total energy flux `F_{ρE} = (ρ E + p) v` associated with `eulerTotalEnergy`. -/
@[expose] noncomputable def eulerTotalEnergyFlux (γ : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  (eulerTotalEnergy u + eulerPress γ u) * eulerVel u
theorem eulerTotalEnergyFlux_def (γ : ℝ) : eulerTotalEnergyFlux γ = fun u ↦
    (eulerTotalEnergy u + eulerPress γ u) * eulerVel u := rfl
@[simp, grind =] theorem eulerTotalEnergyFlux_apply (γ : ℝ) (u : Fin 4 → ℝ) :
    eulerTotalEnergyFlux γ u = (eulerTotalEnergy u + eulerPress γ u) * eulerVel u := rfl

/-- Entropy variables `ω_{ρE} = (-(1 / 2) v² + φ, v, 1, ρ)` for the total energy functional. -/
@[expose] noncomputable def eulerTotalEnergyVar (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-(1 / 2) * (eulerVel u) ^ 2 + u 3, eulerVel u, 1, u 0]
theorem eulerTotalEnergyVar_def : eulerTotalEnergyVar = fun u ↦
    ![-(1 / 2) * (eulerVel u) ^ 2 + u 3, eulerVel u, 1, u 0] := rfl
@[simp, grind =] theorem eulerTotalEnergyVar_apply (u : Fin 4 → ℝ) : eulerTotalEnergyVar u =
    ![-(1 / 2) * (eulerVel u) ^ 2 + u 3, eulerVel u, 1, u 0] := rfl

/-- The total-energy flux potential equals `p v` on `eulerDomain`. -/
theorem fluxPotential_eulerTotalEnergy (γ : ℝ) {u : Fin 4 → ℝ} (hu : u ∈ eulerDomain) :
    fluxPotential (eulerFlux γ) (eulerTotalEnergyFlux γ) eulerTotalEnergyVar u =
      eulerPress γ u * eulerVel u := by
  have hρ : u 0 ≠ 0 := ne_of_gt hu.1
  simp only [fluxPotential_apply, eulerFlux_apply, eulerTotalEnergyFlux_apply,
    eulerTotalEnergy_apply, eulerTotalEnergyVar_apply, eulerVel_apply, eulerPress_apply,
    dotProduct, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  field_simp [hρ]; ring

/-- Kinetic-energy-preserving (KEP) algebraic conditions: `f^{ρv} = {{v}} f^ρ + {{p}}`,
`f^ρ = ρ^num {{v}}`, and `v^num = {{v}}` on `eulerDomain`. -/
@[expose] def IsEulerKEP (γ : ℝ) (fRho fRhoV ρNum vNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) : Prop :=
  ∀ uM ∈ eulerDomain, ∀ uP ∈ eulerDomain,
    fRhoV uM uP = scalarMean (eulerVel uM) (eulerVel uP) * fRho uM uP +
        scalarMean (eulerPress γ uM) (eulerPress γ uP) ∧
      fRho uM uP = ρNum uM uP * scalarMean (eulerVel uM) (eulerVel uP) ∧
      vNum uM uP = scalarMean (eulerVel uM) (eulerVel uP)

theorem isEulerKEP_def (γ : ℝ) (fRho fRhoV ρNum vNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) :
    IsEulerKEP γ fRho fRhoV ρNum vNum = ∀ uM ∈ eulerDomain, ∀ uP ∈ eulerDomain,
      fRhoV uM uP = scalarMean (eulerVel uM) (eulerVel uP) * fRho uM uP +
          scalarMean (eulerPress γ uM) (eulerPress γ uP) ∧
        fRho uM uP = ρNum uM uP * scalarMean (eulerVel uM) (eulerVel uP) ∧
        vNum uM uP = scalarMean (eulerVel uM) (eulerVel uP) := rfl

@[simp, grind =] theorem isEulerKEP_iff (γ : ℝ)
    (fRho fRhoV ρNum vNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) :
    IsEulerKEP γ fRho fRhoV ρNum vNum ↔ ∀ uM ∈ eulerDomain, ∀ uP ∈ eulerDomain,
      fRhoV uM uP = scalarMean (eulerVel uM) (eulerVel uP) * fRho uM uP +
          scalarMean (eulerPress γ uM) (eulerPress γ uP) ∧
        fRho uM uP = ρNum uM uP * scalarMean (eulerVel uM) (eulerVel uP) ∧
        vNum uM uP = scalarMean (eulerVel uM) (eulerVel uP) := Iff.rfl

/-- Any KEP flux tuple with arbitrary internal-energy flux `fRhoE` satisfies the `α = 1`
nonconservative entropy-conservation condition for total energy. -/
theorem thm_total_energy_conservation_cond (γ : ℝ)
    {fRho fRhoV fRhoE ρNum vNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ}
    (hkep : IsEulerKEP γ fRho fRhoV ρNum vNum) :
    IsNCConvexEntropyConservative eulerDomain 1 eulerTotalEnergyVar (eulerFlux γ)
      (eulerTotalEnergyFlux γ) eulerNCMat (eulerNCVar γ) (eulerNumFlux fRho fRhoV fRhoE)
      (eulerNCNumMat ρNum vNum) := by
  rw [isNCConvexEntropyConservative_iff]; intro uM huM uP huP
  obtain ⟨hfRhoV, hfRho, hvNum⟩ := hkep uM huM uP huP
  rw [fluxPotential_eulerTotalEnergy γ huM, fluxPotential_eulerTotalEnergy γ huP,
    eulerNCNumMat_mulVec]
  simp only [sub_self, zero_mul, sub_zero, one_mul, vecJump_apply, vecMean_apply,
    scalarJump_apply, eulerTotalEnergyVar_apply, eulerNumFlux_apply, eulerNCVar_apply,
    dotProduct, Fin.sum_univ_four, Fin.isValue, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hfRhoV, hfRho, hvNum]; simp only [scalarMean_apply]; ring

/-- Any consistent KEP semi-discretization in Form 3 conserves total energy `U_{ρE}`. -/
theorem thm_total_energy_conservation (γ : ℝ)
    {fRho fRhoV fRhoE ρNum vNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ}
    (hf : IsConsistentFlux eulerDomain (eulerFlux γ) (eulerNumFlux fRho fRhoV fRhoE))
    (hkep : IsEulerKEP γ fRho fRhoV ρNum vNum) :
    IsFVEntropyConservative eulerDomain eulerTotalEnergyVar (eulerTotalEnergyFlux γ)
      (fun Δx ↦ fvNCForm3CellRHS Δx (eulerNumFlux fRho fRhoV fRhoE)
        (eulerNCNumMat ρNum vNum) (eulerNCVar γ)) :=
  fvNCForm3_of_isNCConvex_ec hf (thm_total_energy_conservation_cond γ hkep)

/-- Counterexample on `eulerDomain` showing that `eulerNCNumMatPaper` (`+vNum`) causes every KEP
flux tuple to fail total-energy conservation for any `1 < γ`. -/
theorem not_eulerNCNumMatPaper_totalEnergy_ec {γ : ℝ} (hγ : 1 < γ)
    {fRho fRhoV fRhoE ρNum vNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ}
    (hkep : IsEulerKEP γ fRho fRhoV ρNum vNum) :
    ¬ IsNCConvexEntropyConservative eulerDomain 1 eulerTotalEnergyVar (eulerFlux γ)
        (eulerTotalEnergyFlux γ) eulerNCMat (eulerNCVar γ) (eulerNumFlux fRho fRhoV fRhoE)
        (eulerNCNumMatPaper ρNum vNum) := by
  intro hpaper
  let uM : Fin 4 → ℝ := ![1, 1, 1, 0]
  let uP : Fin 4 → ℝ := ![1, 1, 2, 0]
  have huM : uM ∈ eulerDomain := by simp [uM, eulerDomain]
  have huP : uP ∈ eulerDomain := by simp [uP, eulerDomain]
  have h1 := (isNCConvexEntropyConservative_iff ..).mp hpaper uM huM uP huP
  have h2 := (isNCConvexEntropyConservative_iff ..).mp
    (thm_total_energy_conservation_cond γ (fRhoE := fRhoE) hkep) uM huM uP huP
  have hvNum : vNum uM uP = 1 := by
    simpa [uM, uP, eulerVel_apply, scalarMean_apply] using (hkep uM huM uP huP).2.2
  rw [eulerNCNumMatPaper_mulVec] at h1
  rw [eulerNCNumMat_mulVec] at h2
  have hdiff :
      vecMean (eulerTotalEnergyVar uM) (eulerTotalEnergyVar uP) ⬝ᵥ
          ![0, ρNum uM uP * vecJump (eulerNCVar γ uM) (eulerNCVar γ uP) 0,
            -vNum uM uP * vecJump (eulerNCVar γ uM) (eulerNCVar γ uP) 1, 0] =
        vecMean (eulerTotalEnergyVar uM) (eulerTotalEnergyVar uP) ⬝ᵥ
          ![0, ρNum uM uP * vecJump (eulerNCVar γ uM) (eulerNCVar γ uP) 0,
            vNum uM uP * vecJump (eulerNCVar γ uM) (eulerNCVar γ uP) 1, 0] := by linarith
  simp only [vecMean_apply, vecJump_apply, eulerTotalEnergyVar_apply, eulerNCVar_apply,
    eulerPress_apply, dotProduct, Fin.sum_univ_four, Fin.isValue, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    uM, uP, hvNum] at hdiff
  linarith

end TotalEnergyConservation

/-! ### Thermodynamic Entropy Conservation and EC+KEP Fluxes -/

section EntropyConservation

/-- Specific thermodynamic entropy `s = log (p / ρ^γ)` for the ideal-gas Euler system. -/
@[expose] noncomputable def eulerSpecEntropy (γ : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  Real.log (eulerPress γ u / (u 0) ^ γ)
theorem eulerSpecEntropy_def (γ : ℝ) : eulerSpecEntropy γ = fun u ↦
    Real.log (eulerPress γ u / (u 0) ^ γ) := rfl
@[simp, grind =] theorem eulerSpecEntropy_apply (γ : ℝ) (u : Fin 4 → ℝ) :
    eulerSpecEntropy γ u = Real.log (eulerPress γ u / (u 0) ^ γ) := rfl

/-- Convex mathematical entropy `U_{ρs} = -ρ s` for the compressible Euler system. -/
@[expose] noncomputable def eulerEntropy (γ : ℝ) (u : Fin 4 → ℝ) : ℝ := -u 0 * eulerSpecEntropy γ u
theorem eulerEntropy_def (γ : ℝ) : eulerEntropy γ = fun u ↦ -u 0 * eulerSpecEntropy γ u := rfl
@[simp, grind =] theorem eulerEntropy_apply (γ : ℝ) (u : Fin 4 → ℝ) :
    eulerEntropy γ u = -u 0 * eulerSpecEntropy γ u := rfl

/-- Thermodynamic entropy flux `F_{ρs} = -ρ s v` associated with `eulerEntropy`. -/
@[expose] noncomputable def eulerEntropyFlux (γ : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  -u 0 * eulerSpecEntropy γ u * eulerVel u
theorem eulerEntropyFlux_def (γ : ℝ) : eulerEntropyFlux γ = fun u ↦
    -u 0 * eulerSpecEntropy γ u * eulerVel u := rfl
@[simp, grind =] theorem eulerEntropyFlux_apply (γ : ℝ) (u : Fin 4 → ℝ) :
    eulerEntropyFlux γ u = -u 0 * eulerSpecEntropy γ u * eulerVel u := rfl

/-- Entropy variables `ω_{ρs} = (-s + γ, 0, -ρ / (ρ e), 0)` for thermodynamic entropy. -/
@[expose] noncomputable def eulerEntropyVar (γ : ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-eulerSpecEntropy γ u + γ, 0, -u 0 / u 2, 0]
theorem eulerEntropyVar_def (γ : ℝ) : eulerEntropyVar γ = fun u ↦
    ![-eulerSpecEntropy γ u + γ, 0, -u 0 / u 2, 0] := rfl
@[simp, grind =] theorem eulerEntropyVar_apply (γ : ℝ) (u : Fin 4 → ℝ) :
    eulerEntropyVar γ u = ![-eulerSpecEntropy γ u + γ, 0, -u 0 / u 2, 0] := rfl

/-- The thermodynamic entropy flux potential vanishes identically on `eulerDomain`. -/
theorem fluxPotential_eulerEntropy (γ : ℝ) {u : Fin 4 → ℝ} (hu : u ∈ eulerDomain) :
    fluxPotential (eulerFlux γ) (eulerEntropyFlux γ) (eulerEntropyVar γ) u = 0 := by
  have hρ : u 0 ≠ 0 := ne_of_gt hu.1
  have hE : u 2 ≠ 0 := ne_of_gt hu.2
  simp only [fluxPotential_apply, eulerFlux_apply, eulerEntropyFlux_apply, eulerEntropyVar_apply,
    eulerVel_apply, eulerPress_apply, dotProduct, Fin.sum_univ_four, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hρ, hE]; ring

private lemma logarithmicMean_mul_scalarJump_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.logarithmicMean a b * scalarJump (Real.log a) (Real.log b) = scalarJump a b := by
  rw [Real.logarithmicMean_comm, scalarJump_apply, scalarJump_apply,
    Real.logarithmicMean_mul_sub_log hb ha]

private lemma eulerSpecEntropy_eq_log_sub {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ}
    (hu : u ∈ eulerDomain) :
    eulerSpecEntropy γ u = Real.log (eulerPress γ u) - γ * Real.log (u 0) := by
  rw [eulerSpecEntropy_apply,
    Real.log_div (eulerPress_pos hγ hu).ne' (Real.rpow_pos_of_pos hu.1 γ).ne',
    Real.log_rpow hu.1]

/-- Exact algebraic form of the Form 3 thermodynamic-entropy residual on `eulerDomain` (`1 < γ`). -/
theorem eulerEntropy_form3_residual_eq {γ : ℝ} (hγ : 1 < γ)
    (fRho fRhoV fRhoE ρNum vNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    {uM uP : Fin 4 → ℝ} (huM : uM ∈ eulerDomain) (huP : uP ∈ eulerDomain) :
    vecJump (eulerEntropyVar γ uM) (eulerEntropyVar γ uP) ⬝ᵥ
        eulerNumFlux fRho fRhoV fRhoE uM uP -
      vecMean (eulerEntropyVar γ uM) (eulerEntropyVar γ uP) ⬝ᵥ
        (eulerNCNumMat ρNum vNum uM uP *ᵥ vecJump (eulerNCVar γ uM) (eulerNCVar γ uP)) =
      (γ - 1) *
        (scalarJump (Real.log (uM 0)) (Real.log (uP 0)) * fRho uM uP +
          (1 / (γ - 1)) *
            scalarJump (Real.log (uM 0 / eulerPress γ uM)) (Real.log (uP 0 / eulerPress γ uP)) *
            fRho uM uP -
          scalarJump (uM 0 / eulerPress γ uM) (uP 0 / eulerPress γ uP) * fRhoE uM uP -
          scalarMean (uM 0 / eulerPress γ uM) (uP 0 / eulerPress γ uP) *
            vNum uM uP * scalarJump (eulerPress γ uM) (eulerPress γ uP)) := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ)
  rw [eulerNCNumMat_mulVec]
  simp only [vecJump_apply, vecMean_apply, scalarJump_apply, scalarMean_apply,
    eulerEntropyVar_apply, eulerNumFlux_apply, eulerNCVar_apply, dotProduct, Fin.sum_univ_four,
    Fin.isValue, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [eulerSpecEntropy_eq_log_sub hγ huM, eulerSpecEntropy_eq_log_sub hγ huP,
    Real.log_div huM.1.ne' (eulerPress_pos hγ huM).ne',
    Real.log_div huP.1.ne' (eulerPress_pos hγ huP).ne']
  simp only [eulerPress_apply]; field_simp [hγ1, huM.2.ne', huP.2.ne']; ring

private lemma eulerEntropy_form3_inner_collapse {γ : ℝ} (hγ : 1 < γ)
    {uM uP : Fin 4 → ℝ} (huM : uM ∈ eulerDomain) (huP : uP ∈ eulerDomain) (fR vN : ℝ) :
    scalarJump (Real.log (uM 0)) (Real.log (uP 0)) * fR +
      (1 / (γ - 1)) *
        scalarJump (Real.log (uM 0 / eulerPress γ uM)) (Real.log (uP 0 / eulerPress γ uP)) * fR -
      scalarJump (uM 0 / eulerPress γ uM) (uP 0 / eulerPress γ uP) *
        ((1 / (γ - 1)) *
            (fR / Real.logarithmicMean (uM 0 / eulerPress γ uM) (uP 0 / eulerPress γ uP)) +
          scalarMean (eulerPress γ uM) (eulerPress γ uP) * vN) -
      scalarMean (uM 0 / eulerPress γ uM) (uP 0 / eulerPress γ uP) * vN *
        scalarJump (eulerPress γ uM) (eulerPress γ uP) =
      scalarJump (Real.log (uM 0)) (Real.log (uP 0)) * fR -
        scalarJump (uM 0) (uP 0) * vN := by
  have hpM := eulerPress_pos hγ huM
  have hpP := eulerPress_pos hγ huP
  have hβM : 0 < uM 0 / eulerPress γ uM := div_pos huM.1 hpM
  have hβP : 0 < uP 0 / eulerPress γ uP := div_pos huP.1 hpP
  have hLβ : Real.logarithmicMean (uM 0 / eulerPress γ uM) (uP 0 / eulerPress γ uP) ≠ 0 :=
    (Real.logarithmicMean_pos hβM hβP).ne'
  have hlogβ :
      scalarJump (uM 0 / eulerPress γ uM) (uP 0 / eulerPress γ uP) /
          Real.logarithmicMean (uM 0 / eulerPress γ uM) (uP 0 / eulerPress γ uP) =
        scalarJump (Real.log (uM 0 / eulerPress γ uM)) (Real.log (uP 0 / eulerPress γ uP)) := by
    rw [div_eq_iff hLβ, mul_comm, logarithmicMean_mul_scalarJump_log hβM hβP]
  have hprod :
      (scalarJump (uM 0 / eulerPress γ uM) (uP 0 / eulerPress γ uP) *
          scalarMean (eulerPress γ uM) (eulerPress γ uP) +
        scalarMean (uM 0 / eulerPress γ uM) (uP 0 / eulerPress γ uP) *
          scalarJump (eulerPress γ uM) (eulerPress γ uP)) * vN =
        scalarJump (uM 0) (uP 0) * vN := by
    have hmul := scalarJump_mul (uM 0 / eulerPress γ uM) (uP 0 / eulerPress γ uP)
      (eulerPress γ uM) (eulerPress γ uP)
    rw [div_mul_cancel₀ _ hpM.ne', div_mul_cancel₀ _ hpP.ne'] at hmul
    exact congrArg (· * vN) (by linarith)
  have hdiv :
      scalarJump (uM 0 / eulerPress γ uM) (uP 0 / eulerPress γ uP) *
          ((1 / (γ - 1)) *
            (fR / Real.logarithmicMean (uM 0 / eulerPress γ uM) (uP 0 / eulerPress γ uP))) =
        (1 / (γ - 1)) *
          scalarJump (Real.log (uM 0 / eulerPress γ uM)) (Real.log (uP 0 / eulerPress γ uP)) *
          fR := by
    rw [← hlogβ]; ring
  linarith

/-- Density component `f^ρ = {{ρ}}_log {{v}}` of the EC and KEP compressible Euler flux. -/
@[expose] noncomputable def eulerECRhoFlux (uM uP : Fin 4 → ℝ) : ℝ :=
  Real.logarithmicMean (uM 0) (uP 0) * scalarMean (eulerVel uM) (eulerVel uP)
theorem eulerECRhoFlux_def : eulerECRhoFlux = fun uM uP ↦
    Real.logarithmicMean (uM 0) (uP 0) * scalarMean (eulerVel uM) (eulerVel uP) := rfl
@[simp, grind =] theorem eulerECRhoFlux_apply (uM uP : Fin 4 → ℝ) : eulerECRhoFlux uM uP =
    Real.logarithmicMean (uM 0) (uP 0) * scalarMean (eulerVel uM) (eulerVel uP) := rfl

/-- Momentum component `f^{ρv} = {{v}} f^ρ + {{p}}` of the EC and KEP Euler flux. -/
@[expose] noncomputable def eulerECRhoVFlux (γ : ℝ) (uM uP : Fin 4 → ℝ) : ℝ :=
  scalarMean (eulerVel uM) (eulerVel uP) * eulerECRhoFlux uM uP +
    scalarMean (eulerPress γ uM) (eulerPress γ uP)
theorem eulerECRhoVFlux_def (γ : ℝ) : eulerECRhoVFlux γ = fun uM uP ↦
    scalarMean (eulerVel uM) (eulerVel uP) * eulerECRhoFlux uM uP +
      scalarMean (eulerPress γ uM) (eulerPress γ uP) := rfl
@[simp, grind =] theorem eulerECRhoVFlux_apply (γ : ℝ) (uM uP : Fin 4 → ℝ) :
    eulerECRhoVFlux γ uM uP = scalarMean (eulerVel uM) (eulerVel uP) * eulerECRhoFlux uM uP +
      scalarMean (eulerPress γ uM) (eulerPress γ uP) := rfl

/-- Internal-energy component `(1 / (γ - 1)) (f^ρ / {{ρ / p}}_log) + {{v}} {{p}}` of the EC+KEP
compressible Euler flux. -/
@[expose] noncomputable def eulerECRhoEFlux (γ : ℝ) (uM uP : Fin 4 → ℝ) : ℝ :=
  (1 / (γ - 1)) * (eulerECRhoFlux uM uP /
      Real.logarithmicMean (uM 0 / eulerPress γ uM) (uP 0 / eulerPress γ uP)) +
    scalarMean (eulerVel uM) (eulerVel uP) * scalarMean (eulerPress γ uM) (eulerPress γ uP)
theorem eulerECRhoEFlux_def (γ : ℝ) : eulerECRhoEFlux γ = fun uM uP ↦
    (1 / (γ - 1)) * (eulerECRhoFlux uM uP /
        Real.logarithmicMean (uM 0 / eulerPress γ uM) (uP 0 / eulerPress γ uP)) +
      scalarMean (eulerVel uM) (eulerVel uP) * scalarMean (eulerPress γ uM) (eulerPress γ uP) := rfl
@[simp, grind =] theorem eulerECRhoEFlux_apply (γ : ℝ) (uM uP : Fin 4 → ℝ) :
    eulerECRhoEFlux γ uM uP = (1 / (γ - 1)) * (eulerECRhoFlux uM uP /
        Real.logarithmicMean (uM 0 / eulerPress γ uM) (uP 0 / eulerPress γ uP)) +
      scalarMean (eulerVel uM) (eulerVel uP) * scalarMean (eulerPress γ uM) (eulerPress γ uP) := rfl

/-- Entropy-conservative and KEP numerical flux for the augmented compressible Euler system. -/
@[expose] noncomputable def eulerECFlux (γ : ℝ) (uM uP : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![eulerECRhoFlux uM uP, eulerECRhoVFlux γ uM uP, eulerECRhoEFlux γ uM uP, 0]
theorem eulerECFlux_def (γ : ℝ) : eulerECFlux γ = fun uM uP ↦
    ![eulerECRhoFlux uM uP, eulerECRhoVFlux γ uM uP, eulerECRhoEFlux γ uM uP, 0] := rfl
@[simp, grind =] theorem eulerECFlux_apply (γ : ℝ) (uM uP : Fin 4 → ℝ) : eulerECFlux γ uM uP =
    ![eulerECRhoFlux uM uP, eulerECRhoVFlux γ uM uP, eulerECRhoEFlux γ uM uP, 0] := rfl

/-- Consistency of `eulerECFlux` with `eulerFlux` on `eulerDomain` when `1 < γ`. -/
theorem isConsistentFlux_eulerECFlux {γ : ℝ} (hγ : 1 < γ) :
    IsConsistentFlux eulerDomain (eulerFlux γ) (eulerECFlux γ) := by
  intro u hu
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ)
  have hβ : 0 ≤ u 0 / eulerPress γ u := (div_pos hu.1 (eulerPress_pos hγ hu)).le
  ext i; fin_cases i <;>
    simp only [eulerECFlux_apply, eulerECRhoFlux_apply, eulerECRhoVFlux_apply,
      eulerECRhoEFlux_apply, eulerFlux_apply, Real.logarithmicMean_self hu.1.le,
      Real.logarithmicMean_self hβ, scalarMean_self, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · simp only [eulerVel_apply]; field_simp [hu.1.ne']
  · simp only [eulerVel_apply]; field_simp [hu.1.ne']
  · simp only [eulerVel_apply, eulerPress_apply]; field_simp [hγ1, hu.1.ne', hu.2.ne']

/-- Symmetry of `eulerECFlux` on `eulerDomain`. -/
theorem isSymmetricFlux_eulerECFlux (γ : ℝ) : IsSymmetricFlux eulerDomain (eulerECFlux γ) := by
  intro uM _ uP _; ext i; fin_cases i <;>
    simp only [eulerECFlux_apply, eulerECRhoFlux_apply, eulerECRhoVFlux_apply,
      eulerECRhoEFlux_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
  · rw [Real.logarithmicMean_comm, scalarMean_comm]
  · rw [Real.logarithmicMean_comm, scalarMean_comm (eulerVel uM),
      scalarMean_comm (eulerPress γ uM)]
  · rw [Real.logarithmicMean_comm (uM 0), Real.logarithmicMean_comm (uM 0 / eulerPress γ uM),
      scalarMean_comm (eulerVel uM), scalarMean_comm (eulerPress γ uM)]

/-- For any `ρNum` and `vNum = {{v}}`, `eulerECFlux` satisfies `IsNCConvexEntropyConservative` for
thermodynamic entropy at `α = 1`. -/
theorem eulerEC_isNCConvexEntropyConservative {γ : ℝ} (hγ : 1 < γ)
    (ρNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) :
    IsNCConvexEntropyConservative eulerDomain 1 (eulerEntropyVar γ) (eulerFlux γ)
      (eulerEntropyFlux γ) eulerNCMat (eulerNCVar γ) (eulerECFlux γ)
      (eulerNCNumMat ρNum (fun uM uP ↦ scalarMean (eulerVel uM) (eulerVel uP))) := by
  rw [isNCConvexEntropyConservative_iff]; intro uM huM uP huP
  rw [fluxPotential_eulerEntropy γ huM, fluxPotential_eulerEntropy γ huP, scalarJump_self]
  simp only [sub_self, zero_mul, sub_zero, one_mul]
  change vecJump (eulerEntropyVar γ uM) (eulerEntropyVar γ uP) ⬝ᵥ
      eulerNumFlux eulerECRhoFlux (eulerECRhoVFlux γ) (eulerECRhoEFlux γ) uM uP -
    vecMean (eulerEntropyVar γ uM) (eulerEntropyVar γ uP) ⬝ᵥ
      (eulerNCNumMat ρNum (fun uM uP ↦ scalarMean (eulerVel uM) (eulerVel uP)) uM uP *ᵥ
        vecJump (eulerNCVar γ uM) (eulerNCVar γ uP)) = 0
  rw [eulerEntropy_form3_residual_eq hγ _ _ _ _ _ huM huP]
  have hcomm : eulerECRhoEFlux γ uM uP = (1 / (γ - 1)) * (eulerECRhoFlux uM uP /
        Real.logarithmicMean (uM 0 / eulerPress γ uM) (uP 0 / eulerPress γ uP)) +
      scalarMean (eulerPress γ uM) (eulerPress γ uP) * scalarMean (eulerVel uM) (eulerVel uP) := by
    rw [eulerECRhoEFlux_apply, mul_comm (scalarMean (eulerVel uM) (eulerVel uP))]
  rw [hcomm, eulerEntropy_form3_inner_collapse hγ huM huP, eulerECRhoFlux_apply]
  have hLρ := logarithmicMean_mul_scalarJump_log huM.1 huP.1
  calc (γ - 1) * (scalarJump (Real.log (uM 0)) (Real.log (uP 0)) *
            (Real.logarithmicMean (uM 0) (uP 0) * scalarMean (eulerVel uM) (eulerVel uP)) -
          scalarJump (uM 0) (uP 0) * scalarMean (eulerVel uM) (eulerVel uP))
      = (γ - 1) * ((Real.logarithmicMean (uM 0) (uP 0) *
            scalarJump (Real.log (uM 0)) (Real.log (uP 0)) - scalarJump (uM 0) (uP 0)) *
          scalarMean (eulerVel uM) (eulerVel uP)) := by ring
    _ = 0 := by rw [hLρ, sub_self, zero_mul, mul_zero]

/-- The Form 3 semi-discretization with `eulerECFlux` and `vNum = {{v}}` is finite-volume
entropy-conservative for thermodynamic entropy for any `ρNum`. -/
theorem eulerEC_fvNCForm3_isFVEntropyConservative {γ : ℝ} (hγ : 1 < γ)
    (ρNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) :
    IsFVEntropyConservative eulerDomain (eulerEntropyVar γ) (eulerEntropyFlux γ)
      (fun Δx ↦ fvNCForm3CellRHS Δx (eulerECFlux γ)
        (eulerNCNumMat ρNum (fun uM uP ↦ scalarMean (eulerVel uM) (eulerVel uP)))
        (eulerNCVar γ)) :=
  fvNCForm3_of_isNCConvex_ec (isConsistentFlux_eulerECFlux hγ)
    (eulerEC_isNCConvexEntropyConservative hγ ρNum)

/-- With `ρNum = {{ρ}}_log` and `vNum = {{v}}`, the EC flux components satisfy `IsEulerKEP`. -/
theorem eulerEC_isEulerKEP (γ : ℝ) :
    IsEulerKEP γ eulerECRhoFlux (eulerECRhoVFlux γ)
      (fun uM uP ↦ Real.logarithmicMean (uM 0) (uP 0))
      (fun uM uP ↦ scalarMean (eulerVel uM) (eulerVel uP)) :=
  fun _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩

/-- With `ρNum = {{ρ}}_log` and `vNum = {{v}}`, the Form 3 scheme using `eulerECFlux` conserves
total energy `U_{ρE}` simultaneously with thermodynamic entropy. -/
theorem eulerEC_totalEnergy_isFVEntropyConservative {γ : ℝ} (hγ : 1 < γ) :
    IsFVEntropyConservative eulerDomain eulerTotalEnergyVar (eulerTotalEnergyFlux γ)
      (fun Δx ↦ fvNCForm3CellRHS Δx (eulerECFlux γ)
        (eulerNCNumMat (fun uM uP ↦ Real.logarithmicMean (uM 0) (uP 0))
          (fun uM uP ↦ scalarMean (eulerVel uM) (eulerVel uP)))
        (eulerNCVar γ)) :=
  thm_total_energy_conservation γ (isConsistentFlux_eulerECFlux hγ) (eulerEC_isEulerKEP γ)

/-- Counterexample on `eulerDomain` showing that `eulerNCNumMatPaper` (`+vNum`) causes
`eulerECFlux` to fail thermodynamic-entropy conservation for any `1 < γ`. -/
theorem not_eulerNCNumMatPaper_entropy_ec {γ : ℝ} (hγ : 1 < γ)
    (ρNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) :
    ¬ IsNCConvexEntropyConservative eulerDomain 1 (eulerEntropyVar γ) (eulerFlux γ)
        (eulerEntropyFlux γ) eulerNCMat (eulerNCVar γ) (eulerECFlux γ)
        (eulerNCNumMatPaper ρNum (fun uM uP ↦ scalarMean (eulerVel uM) (eulerVel uP))) := by
  intro hpaper
  let uM : Fin 4 → ℝ := ![1, 1, 1, 0]
  let uP : Fin 4 → ℝ := ![1, 1, 2, 0]
  have huM : uM ∈ eulerDomain := by simp [uM, eulerDomain]
  have huP : uP ∈ eulerDomain := by simp [uP, eulerDomain]
  have h1 := (isNCConvexEntropyConservative_iff ..).mp hpaper uM huM uP huP
  have h2 := (isNCConvexEntropyConservative_iff ..).mp
    (eulerEC_isNCConvexEntropyConservative hγ ρNum) uM huM uP huP
  rw [eulerNCNumMatPaper_mulVec] at h1
  rw [eulerNCNumMat_mulVec] at h2
  have hdiff :
      vecMean (eulerEntropyVar γ uM) (eulerEntropyVar γ uP) ⬝ᵥ
          ![0, ρNum uM uP * vecJump (eulerNCVar γ uM) (eulerNCVar γ uP) 0,
            -scalarMean (eulerVel uM) (eulerVel uP) *
              vecJump (eulerNCVar γ uM) (eulerNCVar γ uP) 1, 0] =
        vecMean (eulerEntropyVar γ uM) (eulerEntropyVar γ uP) ⬝ᵥ
          ![0, ρNum uM uP * vecJump (eulerNCVar γ uM) (eulerNCVar γ uP) 0,
            scalarMean (eulerVel uM) (eulerVel uP) *
              vecJump (eulerNCVar γ uM) (eulerNCVar γ uP) 1, 0] := by linarith
  simp only [vecMean_apply, vecJump_apply, eulerEntropyVar_apply, eulerNCVar_apply,
    eulerVel_apply, eulerPress_apply, scalarMean_apply, dotProduct, Fin.sum_univ_four,
    Fin.isValue, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, uM, uP] at hdiff
  linarith

end EntropyConservation

/-! ### Entropy-Stable Fluxes and Interface Velocity -/

section EntropyStability

/-- Real sign function returning `1` for `x > 0`, `-1` for `x < 0`, and `0` for `x = 0`. -/
@[expose] noncomputable def realSign (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0
theorem realSign_def : realSign = fun x : ℝ ↦ if 0 < x then 1 else if x < 0 then -1 else 0 := rfl
@[simp, grind =] theorem realSign_apply (x : ℝ) :
    realSign x = if 0 < x then 1 else if x < 0 then -1 else 0 := rfl

/-- The sign of zero vanishes. -/
theorem realSign_zero : realSign 0 = 0 := by simp [realSign_apply]

/-- Oddness of `realSign`: `realSign (-x) = -realSign x`. -/
theorem realSign_neg (x : ℝ) : realSign (-x) = -realSign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [realSign_apply, hx, neg_pos.mpr hx, not_lt.mpr hx.le]
  · simp [realSign_apply]
  · have hneg : -x < 0 := neg_neg_of_pos hx
    simp [realSign_apply, hx, hneg, not_lt.mpr hneg.le]

/-- Product identity `realSign x * x = |x|`. -/
theorem realSign_mul_self (x : ℝ) : realSign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [realSign_apply, hx, not_lt.mpr hx.le, abs_of_neg hx]
  · simp [realSign_apply]
  · simp [realSign_apply, hx, abs_of_pos hx]

/-- Interface velocity `V_int = {{v}} - β ⟦p⟧` with pressure-dissipation parameter `β`. -/
@[expose] noncomputable def eulerInterfaceVel (γ β : ℝ) (uM uP : Fin 4 → ℝ) : ℝ :=
  scalarMean (eulerVel uM) (eulerVel uP) - β * scalarJump (eulerPress γ uM) (eulerPress γ uP)
theorem eulerInterfaceVel_def (γ β : ℝ) : eulerInterfaceVel γ β = fun uM uP ↦
    scalarMean (eulerVel uM) (eulerVel uP) -
      β * scalarJump (eulerPress γ uM) (eulerPress γ uP) := rfl
@[simp, grind =] theorem eulerInterfaceVel_apply (γ β : ℝ) (uM uP : Fin 4 → ℝ) :
    eulerInterfaceVel γ β uM uP = scalarMean (eulerVel uM) (eulerVel uP) -
      β * scalarJump (eulerPress γ uM) (eulerPress γ uP) := rfl

/-- Entropy-stable density flux `({{ρ}}_log - (⟦ρ⟧ / 2) sign(V_int)) V_int`. -/
@[expose] noncomputable def eulerESRhoFlux (γ β : ℝ) (uM uP : Fin 4 → ℝ) : ℝ :=
  (Real.logarithmicMean (uM 0) (uP 0) -
      (scalarJump (uM 0) (uP 0) / 2) * realSign (eulerInterfaceVel γ β uM uP)) *
    eulerInterfaceVel γ β uM uP
theorem eulerESRhoFlux_def (γ β : ℝ) : eulerESRhoFlux γ β = fun uM uP ↦
    (Real.logarithmicMean (uM 0) (uP 0) -
        (scalarJump (uM 0) (uP 0) / 2) * realSign (eulerInterfaceVel γ β uM uP)) *
      eulerInterfaceVel γ β uM uP := rfl
@[simp, grind =] theorem eulerESRhoFlux_apply (γ β : ℝ) (uM uP : Fin 4 → ℝ) :
    eulerESRhoFlux γ β uM uP = (Real.logarithmicMean (uM 0) (uP 0) -
        (scalarJump (uM 0) (uP 0) / 2) * realSign (eulerInterfaceVel γ β uM uP)) *
      eulerInterfaceVel γ β uM uP := rfl

/-- Entropy-stable internal-energy flux `(1 / (γ - 1)) (f^ρ / {{ρ / p}}_log) + {{p}} V_int`. -/
@[expose] noncomputable def eulerESRhoEFlux (γ β : ℝ) (uM uP : Fin 4 → ℝ) : ℝ :=
  (1 / (γ - 1)) * (eulerESRhoFlux γ β uM uP /
      Real.logarithmicMean (uM 0 / eulerPress γ uM) (uP 0 / eulerPress γ uP)) +
    scalarMean (eulerPress γ uM) (eulerPress γ uP) * eulerInterfaceVel γ β uM uP
theorem eulerESRhoEFlux_def (γ β : ℝ) : eulerESRhoEFlux γ β = fun uM uP ↦
    (1 / (γ - 1)) * (eulerESRhoFlux γ β uM uP /
        Real.logarithmicMean (uM 0 / eulerPress γ uM) (uP 0 / eulerPress γ uP)) +
      scalarMean (eulerPress γ uM) (eulerPress γ uP) * eulerInterfaceVel γ β uM uP := rfl
@[simp, grind =] theorem eulerESRhoEFlux_apply (γ β : ℝ) (uM uP : Fin 4 → ℝ) :
    eulerESRhoEFlux γ β uM uP = (1 / (γ - 1)) * (eulerESRhoFlux γ β uM uP /
        Real.logarithmicMean (uM 0 / eulerPress γ uM) (uP 0 / eulerPress γ uP)) +
      scalarMean (eulerPress γ uM) (eulerPress γ uP) * eulerInterfaceVel γ β uM uP := rfl

/-- Entropy-stable numerical flux parameterized by an arbitrary momentum flux `fRhoV`. -/
@[expose] noncomputable def eulerESFlux (γ β : ℝ) (fRhoV : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (uM uP : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![eulerESRhoFlux γ β uM uP, fRhoV uM uP, eulerESRhoEFlux γ β uM uP, 0]
theorem eulerESFlux_def (γ β : ℝ) (fRhoV : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) :
    eulerESFlux γ β fRhoV = fun uM uP ↦
      ![eulerESRhoFlux γ β uM uP, fRhoV uM uP, eulerESRhoEFlux γ β uM uP, 0] := rfl
@[simp, grind =] theorem eulerESFlux_apply (γ β : ℝ) (fRhoV : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (uM uP : Fin 4 → ℝ) : eulerESFlux γ β fRhoV uM uP =
      ![eulerESRhoFlux γ β uM uP, fRhoV uM uP, eulerESRhoEFlux γ β uM uP, 0] := rfl

/-- Consistency of `eulerESFlux` on `eulerDomain` when `1 < γ` and `fRhoV` is consistent. -/
theorem isConsistentFlux_eulerESFlux {γ : ℝ} (hγ : 1 < γ) (β : ℝ)
    {fRhoV : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ}
    (hfRhoV : IsConsistentFlux eulerDomain (fun u ↦ u 1 * eulerVel u + eulerPress γ u) fRhoV) :
    IsConsistentFlux eulerDomain (eulerFlux γ) (eulerESFlux γ β fRhoV) := by
  intro u hu
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ)
  have hβ : 0 ≤ u 0 / eulerPress γ u := (div_pos hu.1 (eulerPress_pos hγ hu)).le
  ext i; fin_cases i <;>
    simp only [eulerESFlux_apply, eulerESRhoFlux_apply, eulerESRhoEFlux_apply,
      eulerInterfaceVel_apply, eulerFlux_apply, Real.logarithmicMean_self hu.1.le,
      Real.logarithmicMean_self hβ, scalarMean_self, scalarJump_self, hfRhoV.apply hu,
      zero_div, zero_mul, mul_zero, sub_zero, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · simp only [eulerVel_apply]; field_simp [hu.1.ne']
  · simp only [eulerVel_apply, eulerPress_apply]; field_simp [hγ1, hu.1.ne', hu.2.ne']

/-- Exact dissipation identity for the Form 3 Tadmor residual of `eulerESFlux` on `eulerDomain`:
it equals `-((γ - 1) / 2) ⟦log ρ⟧ ⟦ρ⟧ |V_int|` for any `1 < γ` and `β : ℝ`. -/
theorem eulerES_form3_residual_eq {γ : ℝ} (hγ : 1 < γ) (β : ℝ)
    (fRhoV ρNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    {uM uP : Fin 4 → ℝ} (huM : uM ∈ eulerDomain) (huP : uP ∈ eulerDomain) :
    vecJump (eulerEntropyVar γ uM) (eulerEntropyVar γ uP) ⬝ᵥ eulerESFlux γ β fRhoV uM uP -
      vecMean (eulerEntropyVar γ uM) (eulerEntropyVar γ uP) ⬝ᵥ
        (eulerNCNumMat ρNum (eulerInterfaceVel γ β) uM uP *ᵥ
          vecJump (eulerNCVar γ uM) (eulerNCVar γ uP)) =
      -((γ - 1) / 2) * scalarJump (Real.log (uM 0)) (Real.log (uP 0)) *
        scalarJump (uM 0) (uP 0) * |eulerInterfaceVel γ β uM uP| := by
  change vecJump (eulerEntropyVar γ uM) (eulerEntropyVar γ uP) ⬝ᵥ
      eulerNumFlux (eulerESRhoFlux γ β) fRhoV (eulerESRhoEFlux γ β) uM uP -
    vecMean (eulerEntropyVar γ uM) (eulerEntropyVar γ uP) ⬝ᵥ
      (eulerNCNumMat ρNum (eulerInterfaceVel γ β) uM uP *ᵥ
        vecJump (eulerNCVar γ uM) (eulerNCVar γ uP)) = _
  rw [eulerEntropy_form3_residual_eq hγ _ _ _ _ _ huM huP, eulerESRhoEFlux_apply,
    eulerEntropy_form3_inner_collapse hγ huM huP, eulerESRhoFlux_apply]
  have hLρ := logarithmicMean_mul_scalarJump_log huM.1 huP.1
  have hsign := realSign_mul_self (eulerInterfaceVel γ β uM uP)
  calc (γ - 1) * (scalarJump (Real.log (uM 0)) (Real.log (uP 0)) *
            ((Real.logarithmicMean (uM 0) (uP 0) -
                scalarJump (uM 0) (uP 0) / 2 * realSign (eulerInterfaceVel γ β uM uP)) *
              eulerInterfaceVel γ β uM uP) -
          scalarJump (uM 0) (uP 0) * eulerInterfaceVel γ β uM uP)
      = (γ - 1) * ((Real.logarithmicMean (uM 0) (uP 0) *
            scalarJump (Real.log (uM 0)) (Real.log (uP 0)) - scalarJump (uM 0) (uP 0)) *
          eulerInterfaceVel γ β uM uP -
          (1 / 2) * scalarJump (Real.log (uM 0)) (Real.log (uP 0)) * scalarJump (uM 0) (uP 0) *
            (realSign (eulerInterfaceVel γ β uM uP) * eulerInterfaceVel γ β uM uP)) := by ring
    _ = -((γ - 1) / 2) * scalarJump (Real.log (uM 0)) (Real.log (uP 0)) *
          scalarJump (uM 0) (uP 0) * |eulerInterfaceVel γ β uM uP| := by rw [hLρ, hsign]; ring

private lemma scalarJump_log_mul_scalarJump_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ scalarJump (Real.log a) (Real.log b) * scalarJump a b := by
  simp only [scalarJump_apply]
  rcases le_total a b with hab | hba
  · exact mul_nonneg (sub_nonneg.mpr (Real.log_le_log ha hab)) (sub_nonneg.mpr hab)
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (Real.log_le_log hb hba)) (sub_nonpos.mpr hba)

/-- For any `1 < γ`, `β : ℝ`, `fRhoV`, and `ρNum`, `eulerESFlux` satisfies
`IsNCConvexEntropyStable` at `α = 1`. -/
theorem eulerES_isNCConvexEntropyStable {γ : ℝ} (hγ : 1 < γ) (β : ℝ)
    (fRhoV ρNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) :
    IsNCConvexEntropyStable eulerDomain 1 (eulerEntropyVar γ) (eulerFlux γ)
      (eulerEntropyFlux γ) eulerNCMat (eulerNCVar γ) (eulerESFlux γ β fRhoV)
      (eulerNCNumMat ρNum (eulerInterfaceVel γ β)) := by
  rw [isNCConvexEntropyStable_iff]; intro uM huM uP huP
  rw [fluxPotential_eulerEntropy γ huM, fluxPotential_eulerEntropy γ huP, scalarJump_self]
  simp only [sub_self, zero_mul, sub_zero, one_mul]
  rw [eulerES_form3_residual_eq hγ β fRhoV ρNum huM huP]
  have hprod : 0 ≤ ((γ - 1) / 2) *
      (scalarJump (Real.log (uM 0)) (Real.log (uP 0)) * scalarJump (uM 0) (uP 0)) *
      |eulerInterfaceVel γ β uM uP| :=
    mul_nonneg (mul_nonneg (by linarith) (scalarJump_log_mul_scalarJump_nonneg huM.1 huP.1))
      (abs_nonneg _)
  linarith

/-- The Form 3 semi-discretization using `eulerESFlux` and `vNum = V_int` is finite-volume
entropy-stable for any consistent momentum flux `fRhoV` and any `ρNum`. -/
theorem eulerES_fvNCForm3_isFVEntropyStable {γ : ℝ} (hγ : 1 < γ) (β : ℝ)
    {fRhoV : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ}
    (hfRhoV : IsConsistentFlux eulerDomain (fun u ↦ u 1 * eulerVel u + eulerPress γ u) fRhoV)
    (ρNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) :
    IsFVEntropyStable eulerDomain (eulerEntropyVar γ) (eulerEntropyFlux γ)
      (fun Δx ↦ fvNCForm3CellRHS Δx (eulerESFlux γ β fRhoV)
        (eulerNCNumMat ρNum (eulerInterfaceVel γ β)) (eulerNCVar γ)) :=
  fvNCForm3_of_isNCConvex_es (isConsistentFlux_eulerESFlux hγ β hfRhoV)
    (eulerES_isNCConvexEntropyStable hγ β fRhoV ρNum)

/-- KEP momentum flux `f^ρ {{v}} + {{p}}` paired with `eulerESRhoFlux`. -/
@[expose] noncomputable def eulerESKEPRhoVFlux (γ β : ℝ) (uM uP : Fin 4 → ℝ) : ℝ :=
  eulerESRhoFlux γ β uM uP * scalarMean (eulerVel uM) (eulerVel uP) +
    scalarMean (eulerPress γ uM) (eulerPress γ uP)
theorem eulerESKEPRhoVFlux_def (γ β : ℝ) : eulerESKEPRhoVFlux γ β = fun uM uP ↦
    eulerESRhoFlux γ β uM uP * scalarMean (eulerVel uM) (eulerVel uP) +
      scalarMean (eulerPress γ uM) (eulerPress γ uP) := rfl
@[simp, grind =] theorem eulerESKEPRhoVFlux_apply (γ β : ℝ) (uM uP : Fin 4 → ℝ) :
    eulerESKEPRhoVFlux γ β uM uP =
      eulerESRhoFlux γ β uM uP * scalarMean (eulerVel uM) (eulerVel uP) +
        scalarMean (eulerPress γ uM) (eulerPress γ uP) := rfl

/-- Upwinded density flux `{{ρ}}_log - (⟦ρ⟧ / 2) sign({{v}})` matching `eulerESRhoFlux` at
`β = 0`. -/
@[expose] noncomputable def eulerESKEPRhoNum (uM uP : Fin 4 → ℝ) : ℝ :=
  Real.logarithmicMean (uM 0) (uP 0) -
    (scalarJump (uM 0) (uP 0) / 2) * realSign (scalarMean (eulerVel uM) (eulerVel uP))
theorem eulerESKEPRhoNum_def : eulerESKEPRhoNum = fun uM uP ↦
    Real.logarithmicMean (uM 0) (uP 0) -
      (scalarJump (uM 0) (uP 0) / 2) * realSign (scalarMean (eulerVel uM) (eulerVel uP)) := rfl
@[simp, grind =] theorem eulerESKEPRhoNum_apply (uM uP : Fin 4 → ℝ) : eulerESKEPRhoNum uM uP =
    Real.logarithmicMean (uM 0) (uP 0) -
      (scalarJump (uM 0) (uP 0) / 2) * realSign (scalarMean (eulerVel uM) (eulerVel uP)) := rfl

/-- Consistency of `eulerESKEPRhoVFlux` with `ρ v² + p` on `eulerDomain`. -/
theorem isConsistentFlux_eulerESKEPRhoVFlux (γ β : ℝ) :
    IsConsistentFlux eulerDomain (fun u ↦ u 1 * eulerVel u + eulerPress γ u)
      (eulerESKEPRhoVFlux γ β) := by
  intro u hu
  simp only [eulerESKEPRhoVFlux_apply, eulerESRhoFlux_apply, eulerInterfaceVel_apply,
    eulerVel_apply, Real.logarithmicMean_self hu.1.le, scalarMean_self, scalarJump_self,
    zero_div, zero_mul, mul_zero, sub_zero]
  field_simp [hu.1.ne']

/-- Choosing `f^{ρv} = f^ρ {{v}} + {{p}}` yields a Form 3 scheme that is entropy-stable for all
`β : ℝ` and satisfies the KEP momentum relation. -/
theorem eulerESKEP_fvNCForm3_isFVEntropyStable {γ : ℝ} (hγ : 1 < γ) (β : ℝ)
    (ρNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) :
    IsFVEntropyStable eulerDomain (eulerEntropyVar γ) (eulerEntropyFlux γ)
      (fun Δx ↦ fvNCForm3CellRHS Δx (eulerESFlux γ β (eulerESKEPRhoVFlux γ β))
        (eulerNCNumMat ρNum (eulerInterfaceVel γ β)) (eulerNCVar γ)) :=
  eulerES_fvNCForm3_isFVEntropyStable hγ β (isConsistentFlux_eulerESKEPRhoVFlux γ β) ρNum

/-- At `β = 0` with `ρNum = eulerESKEPRhoNum`, the entropy-stable KEP flux satisfies
`IsEulerKEP`. -/
theorem eulerESKEP_zero_isEulerKEP (γ : ℝ) :
    IsEulerKEP γ (eulerESRhoFlux γ 0) (eulerESKEPRhoVFlux γ 0)
      eulerESKEPRhoNum (eulerInterfaceVel γ 0) := by
  intro uM _ uP _
  refine ⟨by simp [eulerESKEPRhoVFlux_apply, mul_comm],
    by simp [eulerESRhoFlux_apply, eulerESKEPRhoNum_apply, eulerInterfaceVel_apply],
    by simp [eulerInterfaceVel_apply]⟩

/-- At `β = 0` with `ρNum = eulerESKEPRhoNum`, the entropy-stable KEP Form 3 scheme also conserves
total energy `U_{ρE}`. -/
theorem eulerESKEP_zero_totalEnergy_isFVEntropyConservative {γ : ℝ} (hγ : 1 < γ) :
    IsFVEntropyConservative eulerDomain eulerTotalEnergyVar (eulerTotalEnergyFlux γ)
      (fun Δx ↦ fvNCForm3CellRHS Δx (eulerESFlux γ 0 (eulerESKEPRhoVFlux γ 0))
        (eulerNCNumMat eulerESKEPRhoNum (eulerInterfaceVel γ 0)) (eulerNCVar γ)) :=
  thm_total_energy_conservation γ
    (isConsistentFlux_eulerESFlux hγ 0 (isConsistentFlux_eulerESKEPRhoVFlux γ 0))
    (eulerESKEP_zero_isEulerKEP γ)

end EntropyStability

/-! ### KEP, PEP, and Induced Total Energy Fluxes -/

section KEPAndPEP

/-- Density component `{{ρ}} {{v}}` of the Shima KEP and PEP numerical flux. -/
@[expose] noncomputable def eulerShimaRhoFlux (uM uP : Fin 4 → ℝ) : ℝ :=
  scalarMean (uM 0) (uP 0) * scalarMean (eulerVel uM) (eulerVel uP)
theorem eulerShimaRhoFlux_def : eulerShimaRhoFlux = fun uM uP ↦
    scalarMean (uM 0) (uP 0) * scalarMean (eulerVel uM) (eulerVel uP) := rfl
@[simp, grind =] theorem eulerShimaRhoFlux_apply (uM uP : Fin 4 → ℝ) : eulerShimaRhoFlux uM uP =
    scalarMean (uM 0) (uP 0) * scalarMean (eulerVel uM) (eulerVel uP) := rfl

/-- Momentum component `{{v}} f^ρ + {{p}}` of the Shima KEP and PEP numerical flux. -/
@[expose] noncomputable def eulerShimaRhoVFlux (γ : ℝ) (uM uP : Fin 4 → ℝ) : ℝ :=
  scalarMean (eulerVel uM) (eulerVel uP) * eulerShimaRhoFlux uM uP +
    scalarMean (eulerPress γ uM) (eulerPress γ uP)
theorem eulerShimaRhoVFlux_def (γ : ℝ) : eulerShimaRhoVFlux γ = fun uM uP ↦
    scalarMean (eulerVel uM) (eulerVel uP) * eulerShimaRhoFlux uM uP +
      scalarMean (eulerPress γ uM) (eulerPress γ uP) := rfl
@[simp, grind =] theorem eulerShimaRhoVFlux_apply (γ : ℝ) (uM uP : Fin 4 → ℝ) :
    eulerShimaRhoVFlux γ uM uP = scalarMean (eulerVel uM) (eulerVel uP) * eulerShimaRhoFlux uM uP +
      scalarMean (eulerPress γ uM) (eulerPress γ uP) := rfl

/-- Internal-energy component `{{ρ e}} {{v}} + {{p}} {{v}}` of the Shima numerical flux. -/
@[expose] noncomputable def eulerShimaRhoEFlux (γ : ℝ) (uM uP : Fin 4 → ℝ) : ℝ :=
  scalarMean (uM 2) (uP 2) * scalarMean (eulerVel uM) (eulerVel uP) +
    scalarMean (eulerPress γ uM) (eulerPress γ uP) * scalarMean (eulerVel uM) (eulerVel uP)
theorem eulerShimaRhoEFlux_def (γ : ℝ) : eulerShimaRhoEFlux γ = fun uM uP ↦
    scalarMean (uM 2) (uP 2) * scalarMean (eulerVel uM) (eulerVel uP) +
      scalarMean (eulerPress γ uM) (eulerPress γ uP) * scalarMean (eulerVel uM) (eulerVel uP) := rfl
@[simp, grind =] theorem eulerShimaRhoEFlux_apply (γ : ℝ) (uM uP : Fin 4 → ℝ) :
    eulerShimaRhoEFlux γ uM uP = scalarMean (uM 2) (uP 2) * scalarMean (eulerVel uM) (eulerVel uP) +
      scalarMean (eulerPress γ uM) (eulerPress γ uP) * scalarMean (eulerVel uM) (eulerVel uP) := rfl

/-- Four-component Shima KEP and PEP numerical flux for the augmented Euler system. -/
@[expose] noncomputable def eulerShimaFlux (γ : ℝ) (uM uP : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![eulerShimaRhoFlux uM uP, eulerShimaRhoVFlux γ uM uP, eulerShimaRhoEFlux γ uM uP, 0]
theorem eulerShimaFlux_def (γ : ℝ) : eulerShimaFlux γ = fun uM uP ↦
    ![eulerShimaRhoFlux uM uP, eulerShimaRhoVFlux γ uM uP, eulerShimaRhoEFlux γ uM uP, 0] := rfl
@[simp, grind =] theorem eulerShimaFlux_apply (γ : ℝ) (uM uP : Fin 4 → ℝ) : eulerShimaFlux γ uM uP =
    ![eulerShimaRhoFlux uM uP, eulerShimaRhoVFlux γ uM uP, eulerShimaRhoEFlux γ uM uP, 0] := rfl

/-- Consistency of `eulerShimaFlux` with `eulerFlux` on `eulerDomain`. -/
theorem isConsistentFlux_eulerShimaFlux (γ : ℝ) :
    IsConsistentFlux eulerDomain (eulerFlux γ) (eulerShimaFlux γ) := by
  intro u hu; ext i; fin_cases i <;>
    simp only [eulerShimaFlux_apply, eulerShimaRhoFlux_apply, eulerShimaRhoVFlux_apply,
      eulerShimaRhoEFlux_apply, eulerFlux_apply, eulerVel_apply, scalarMean_self, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · field_simp [hu.1.ne']
  · field_simp [hu.1.ne']

/-- With `ρNum = {{ρ}}` and `vNum = {{v}}`, the Shima flux satisfies `IsEulerKEP`. -/
theorem eulerShima_isEulerKEP (γ : ℝ) :
    IsEulerKEP γ eulerShimaRhoFlux (eulerShimaRhoVFlux γ)
      (fun uM uP ↦ scalarMean (uM 0) (uP 0))
      (fun uM uP ↦ scalarMean (eulerVel uM) (eulerVel uP)) :=
  fun _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩

/-- With `ρNum = {{ρ}}` and `vNum = {{v}}`, the Form 3 Shima scheme conserves total energy. -/
theorem eulerShima_totalEnergy_isFVEntropyConservative (γ : ℝ) :
    IsFVEntropyConservative eulerDomain eulerTotalEnergyVar (eulerTotalEnergyFlux γ)
      (fun Δx ↦ fvNCForm3CellRHS Δx (eulerShimaFlux γ)
        (eulerNCNumMat (fun uM uP ↦ scalarMean (uM 0) (uP 0))
          (fun uM uP ↦ scalarMean (eulerVel uM) (eulerVel uP)))
        (eulerNCVar γ)) :=
  thm_total_energy_conservation γ (isConsistentFlux_eulerShimaFlux γ) (eulerShima_isEulerKEP γ)

/-- Momentum-velocity pressure-equilibrium balance: for zero gravity potential, constant velocity
`v`, and constant pressure `p`, every KEP Form 3 scheme satisfies `(RHS)₁ - v (RHS)₀ = 0`. -/
theorem euler_pep_momentum_vel (γ Δx v p : ℝ)
    {fRho fRhoV fRhoE ρNum vNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ}
    (hkep : IsEulerKEP γ fRho fRhoV ρNum vNum)
    {uM u0 uP : Fin 4 → ℝ} (huM : uM ∈ eulerDomain) (hu0 : u0 ∈ eulerDomain)
    (huP : uP ∈ eulerDomain) (hφM : uM 3 = 0) (hφ0 : u0 3 = 0) (hφP : uP 3 = 0)
    (hvM : eulerVel uM = v) (hv0 : eulerVel u0 = v) (hvP : eulerVel uP = v)
    (hpM : eulerPress γ uM = p) (hp0 : eulerPress γ u0 = p) (hpP : eulerPress γ uP = p) :
    fvNCForm3CellRHS Δx (eulerNumFlux fRho fRhoV fRhoE) (eulerNCNumMat ρNum vNum)
        (eulerNCVar γ) uM u0 uP 1 -
      v * fvNCForm3CellRHS Δx (eulerNumFlux fRho fRhoV fRhoE) (eulerNCNumMat ρNum vNum)
        (eulerNCVar γ) uM u0 uP 0 = 0 := by
  have hM0 := (hkep uM huM u0 hu0).1
  have h0P := (hkep u0 hu0 uP huP).1
  simp only [fvNCForm3CellRHS_apply, eulerNCNumMat_mulVec, eulerNumFlux_apply, eulerNCVar_apply,
    vecJump_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, hφM, hφ0, hφP, hpM, hp0, hpP]
  rw [hM0, h0P, hvM, hv0, hvP, hpM, hp0, hpP, scalarMean_self, scalarMean_self]; ring

/-- Internal-energy pressure-equilibrium balance: for zero gravity potential and constant pressure
`p`, the Form 3 internal-energy update vanishes whenever `fRhoE u0 uP = fRhoE uM u0`. -/
theorem euler_pep_internalEnergy (γ Δx p : ℝ)
    (fRho fRhoV fRhoE ρNum vNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    {uM u0 uP : Fin 4 → ℝ} (hφM : uM 3 = 0) (hφ0 : u0 3 = 0) (hφP : uP 3 = 0)
    (hpM : eulerPress γ uM = p) (hp0 : eulerPress γ u0 = p) (hpP : eulerPress γ uP = p)
    (hE : fRhoE u0 uP = fRhoE uM u0) :
    fvNCForm3CellRHS Δx (eulerNumFlux fRho fRhoV fRhoE) (eulerNCNumMat ρNum vNum)
      (eulerNCVar γ) uM u0 uP 2 = 0 := by
  simp only [fvNCForm3CellRHS_apply, eulerNCNumMat_mulVec, eulerNumFlux_apply, eulerNCVar_apply,
    vecJump_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hφM, hφ0, hφP, hpM, hp0, hpP, hE]
  ring

/-- At constant velocity `v` and pressure `p`, `eulerECRhoEFlux` equals `(γ / (γ - 1)) p v`
independently of left and right densities. -/
theorem eulerECRhoEFlux_const_vel_press {γ : ℝ} (hγ : 1 < γ) (v p : ℝ)
    {uM uP : Fin 4 → ℝ} (huM : uM ∈ eulerDomain) (huP : uP ∈ eulerDomain)
    (hvM : eulerVel uM = v) (hvP : eulerVel uP = v)
    (hpM : eulerPress γ uM = p) (hpP : eulerPress γ uP = p) :
    eulerECRhoEFlux γ uM uP = (γ / (γ - 1)) * p * v := by
  have hp : 0 < p := hpM ▸ eulerPress_pos hγ huM
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ)
  have hL : Real.logarithmicMean (uM 0) (uP 0) ≠ 0 := (Real.logarithmicMean_pos huM.1 huP.1).ne'
  have hscale : Real.logarithmicMean (uM 0 / p) (uP 0 / p) =
      p⁻¹ * Real.logarithmicMean (uM 0) (uP 0) := by
    simpa [div_eq_inv_mul] using
      Real.logarithmicMean_smul (c := p⁻¹) (a := uM 0) (b := uP 0) (inv_nonneg.mpr hp.le)
  rw [eulerECRhoEFlux_apply, eulerECRhoFlux_apply, hvM, hvP, hpM, hpP, scalarMean_self,
    scalarMean_self, hscale]
  field_simp [hγ1, hL, hp.ne']; ring

/-- At constant velocity `v` and pressure `p`, `eulerShimaRhoEFlux` equals `(γ / (γ - 1)) p v`
independently of left and right densities. -/
theorem eulerShimaRhoEFlux_const_vel_press {γ : ℝ} (hγ : 1 < γ) (v p : ℝ)
    {uM uP : Fin 4 → ℝ} (hvM : eulerVel uM = v) (hvP : eulerVel uP = v)
    (hpM : eulerPress γ uM = p) (hpP : eulerPress γ uP = p) :
    eulerShimaRhoEFlux γ uM uP = (γ / (γ - 1)) * p * v := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ)
  have hEM : uM 2 = p / (γ - 1) := by rw [eq_div_iff hγ1, mul_comm, ← eulerPress_apply, hpM]
  have hEP : uP 2 = p / (γ - 1) := by rw [eq_div_iff hγ1, mul_comm, ← eulerPress_apply, hpP]
  rw [eulerShimaRhoEFlux_apply, hvM, hvP, hpM, hpP, hEM, hEP, scalarMean_self, scalarMean_self,
    scalarMean_self]
  field_simp [hγ1]; ring

/-- The EC+KEP (`eulerECFlux`) Form 3 scheme is pressure-equilibrium-preserving (PEP). -/
theorem eulerEC_pep {γ : ℝ} (hγ : 1 < γ) (Δx v p : ℝ)
    {uM u0 uP : Fin 4 → ℝ} (huM : uM ∈ eulerDomain) (hu0 : u0 ∈ eulerDomain)
    (huP : uP ∈ eulerDomain) (hφM : uM 3 = 0) (hφ0 : u0 3 = 0) (hφP : uP 3 = 0)
    (hvM : eulerVel uM = v) (hv0 : eulerVel u0 = v) (hvP : eulerVel uP = v)
    (hpM : eulerPress γ uM = p) (hp0 : eulerPress γ u0 = p) (hpP : eulerPress γ uP = p) :
    let HNum := eulerNCNumMat (fun uA uB ↦ Real.logarithmicMean (uA 0) (uB 0))
      (fun uA uB ↦ scalarMean (eulerVel uA) (eulerVel uB))
    fvNCForm3CellRHS Δx (eulerECFlux γ) HNum (eulerNCVar γ) uM u0 uP 2 = 0 ∧
      fvNCForm3CellRHS Δx (eulerECFlux γ) HNum (eulerNCVar γ) uM u0 uP 1 -
        v * fvNCForm3CellRHS Δx (eulerECFlux γ) HNum (eulerNCVar γ) uM u0 uP 0 = 0 :=
  ⟨euler_pep_internalEnergy γ Δx p _ _ _ _ _ hφM hφ0 hφP hpM hp0 hpP
      (by rw [eulerECRhoEFlux_const_vel_press hγ v p hu0 huP hv0 hvP hp0 hpP,
        eulerECRhoEFlux_const_vel_press hγ v p huM hu0 hvM hv0 hpM hp0]),
    euler_pep_momentum_vel γ Δx v p (eulerEC_isEulerKEP γ) huM hu0 huP hφM hφ0 hφP
      hvM hv0 hvP hpM hp0 hpP⟩

/-- The Shima (`eulerShimaFlux`) Form 3 scheme is pressure-equilibrium-preserving (PEP). -/
theorem eulerShima_pep {γ : ℝ} (hγ : 1 < γ) (Δx v p : ℝ)
    {uM u0 uP : Fin 4 → ℝ} (huM : uM ∈ eulerDomain) (hu0 : u0 ∈ eulerDomain)
    (huP : uP ∈ eulerDomain) (hφM : uM 3 = 0) (hφ0 : u0 3 = 0) (hφP : uP 3 = 0)
    (hvM : eulerVel uM = v) (hv0 : eulerVel u0 = v) (hvP : eulerVel uP = v)
    (hpM : eulerPress γ uM = p) (hp0 : eulerPress γ u0 = p) (hpP : eulerPress γ uP = p) :
    let HNum := eulerNCNumMat (fun uA uB ↦ scalarMean (uA 0) (uB 0))
      (fun uA uB ↦ scalarMean (eulerVel uA) (eulerVel uB))
    fvNCForm3CellRHS Δx (eulerShimaFlux γ) HNum (eulerNCVar γ) uM u0 uP 2 = 0 ∧
      fvNCForm3CellRHS Δx (eulerShimaFlux γ) HNum (eulerNCVar γ) uM u0 uP 1 -
        v * fvNCForm3CellRHS Δx (eulerShimaFlux γ) HNum (eulerNCVar γ) uM u0 uP 0 = 0 :=
  ⟨euler_pep_internalEnergy γ Δx p _ _ _ _ _ hφM hφ0 hφP hpM hp0 hpP
      (by rw [eulerShimaRhoEFlux_const_vel_press hγ v p hv0 hvP hp0 hpP,
        eulerShimaRhoEFlux_const_vel_press hγ v p hvM hv0 hpM hp0]),
    euler_pep_momentum_vel γ Δx v p (eulerShima_isEulerKEP γ) huM hu0 huP hφM hφ0 hφP
      hvM hv0 hvP hpM hp0 hpP⟩

/-- Induced numerical total-energy flux for any KEP scheme with zero gravity potential (`φ = 0`):
`F^{num}_{ρE} = ({{v}}² - (1 / 2) {{v²}}) f^ρ + f^{ρe} + {{p}} {{v}} - {{p v}}`. -/
theorem euler_inducedTotalEnergyFlux_kep (γ : ℝ)
    {fRho fRhoV fRhoE ρNum vNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ}
    (hkep : IsEulerKEP γ fRho fRhoV ρNum vNum)
    {uM uP : Fin 4 → ℝ} (huM : uM ∈ eulerDomain) (huP : uP ∈ eulerDomain)
    (hφM : uM 3 = 0) (hφP : uP 3 = 0) :
    ncForm3NumericalEntropyFlux eulerTotalEnergyVar (eulerFlux γ) (eulerTotalEnergyFlux γ)
        (eulerNCVar γ) (eulerNumFlux fRho fRhoV fRhoE) (eulerNCNumMat ρNum vNum) uM uP =
      (scalarMean (eulerVel uM) (eulerVel uP) ^ 2 -
          (1 / 2) * scalarMean (eulerVel uM ^ 2) (eulerVel uP ^ 2)) * fRho uM uP +
        fRhoE uM uP +
        scalarMean (eulerPress γ uM) (eulerPress γ uP) * scalarMean (eulerVel uM) (eulerVel uP) -
        scalarMean (eulerPress γ uM * eulerVel uM) (eulerPress γ uP * eulerVel uP) := by
  have hfRhoV := (hkep uM huM uP huP).1
  rw [ncForm3NumericalEntropyFlux_apply, tadmorNumericalEntropyFlux_eq_sub_fluxPotential,
    fluxPotential_eulerTotalEnergy γ huM, fluxPotential_eulerTotalEnergy γ huP,
    eulerNCNumMat_mulVec]
  simp only [vecMean_apply, vecJump_apply, scalarMean_apply, eulerTotalEnergyVar_apply,
    eulerNumFlux_apply, eulerNCVar_apply, dotProduct, Fin.sum_univ_four, Fin.isValue,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, hφM, hφP]
  rw [hfRhoV]; simp only [scalarMean_apply]; ring

/-- Induced total-energy flux when `f^{ρe} = f^{ρe,1} + {{p}} {{v}}`:
`F^{num}_{ρE} = (1 / 2) ((v · v)) f^ρ + f^{ρe,1} + ((p · v))`. -/
theorem euler_inducedTotalEnergyFlux_split (γ : ℝ)
    {fRho fRhoV fRhoE fRhoE1 ρNum vNum : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ}
    (hkep : IsEulerKEP γ fRho fRhoV ρNum vNum)
    {uM uP : Fin 4 → ℝ} (huM : uM ∈ eulerDomain) (huP : uP ∈ eulerDomain)
    (hφM : uM 3 = 0) (hφP : uP 3 = 0)
    (hsplit : fRhoE uM uP = fRhoE1 uM uP +
      scalarMean (eulerPress γ uM) (eulerPress γ uP) * scalarMean (eulerVel uM) (eulerVel uP)) :
    ncForm3NumericalEntropyFlux eulerTotalEnergyVar (eulerFlux γ) (eulerTotalEnergyFlux γ)
        (eulerNCVar γ) (eulerNumFlux fRho fRhoV fRhoE) (eulerNCNumMat ρNum vNum) uM uP =
      (1 / 2) * scalarProdMean (eulerVel uM) (eulerVel uP) (eulerVel uM) (eulerVel uP) *
          fRho uM uP + fRhoE1 uM uP +
        scalarProdMean (eulerPress γ uM) (eulerPress γ uP) (eulerVel uM) (eulerVel uP) := by
  rw [euler_inducedTotalEnergyFlux_kep γ hkep huM huP hφM hφP, hsplit]
  simp only [scalarMean_apply, scalarProdMean_apply]; ring

/-- Evaluating the induced total-energy flux on `eulerECFlux` recovers the Ranocha KEP and PEP
total-energy flux. -/
theorem euler_inducedTotalEnergyFlux_ranocha (γ : ℝ)
    {uM uP : Fin 4 → ℝ} (huM : uM ∈ eulerDomain) (huP : uP ∈ eulerDomain)
    (hφM : uM 3 = 0) (hφP : uP 3 = 0) :
    ncForm3NumericalEntropyFlux eulerTotalEnergyVar (eulerFlux γ) (eulerTotalEnergyFlux γ)
        (eulerNCVar γ) (eulerECFlux γ)
        (eulerNCNumMat (fun uA uB ↦ Real.logarithmicMean (uA 0) (uB 0))
          (fun uA uB ↦ scalarMean (eulerVel uA) (eulerVel uB))) uM uP =
      (1 / 2) * Real.logarithmicMean (uM 0) (uP 0) * scalarMean (eulerVel uM) (eulerVel uP) *
          scalarProdMean (eulerVel uM) (eulerVel uP) (eulerVel uM) (eulerVel uP) +
        (1 / (γ - 1)) * (Real.logarithmicMean (uM 0) (uP 0) /
            Real.logarithmicMean (uM 0 / eulerPress γ uM) (uP 0 / eulerPress γ uP)) *
          scalarMean (eulerVel uM) (eulerVel uP) +
        scalarProdMean (eulerPress γ uM) (eulerPress γ uP) (eulerVel uM) (eulerVel uP) := by
  have hsplit : eulerECRhoEFlux γ uM uP = (1 / (γ - 1)) * (eulerECRhoFlux uM uP /
        Real.logarithmicMean (uM 0 / eulerPress γ uM) (uP 0 / eulerPress γ uP)) +
      scalarMean (eulerPress γ uM) (eulerPress γ uP) * scalarMean (eulerVel uM) (eulerVel uP) := by
    rw [eulerECRhoEFlux_apply, mul_comm (scalarMean (eulerVel uM) (eulerVel uP))]
  have h := euler_inducedTotalEnergyFlux_split γ (fRhoE := eulerECRhoEFlux γ)
    (fRhoE1 := fun uA uB ↦ (1 / (γ - 1)) * (eulerECRhoFlux uA uB /
      Real.logarithmicMean (uA 0 / eulerPress γ uA) (uB 0 / eulerPress γ uB)))
    (eulerEC_isEulerKEP γ) huM huP hφM hφP hsplit
  change ncForm3NumericalEntropyFlux eulerTotalEnergyVar (eulerFlux γ) (eulerTotalEnergyFlux γ)
      (eulerNCVar γ) (eulerNumFlux eulerECRhoFlux (eulerECRhoVFlux γ) (eulerECRhoEFlux γ))
      (eulerNCNumMat (fun uA uB ↦ Real.logarithmicMean (uA 0) (uB 0))
        (fun uA uB ↦ scalarMean (eulerVel uA) (eulerVel uB))) uM uP = _
  rw [h, eulerECRhoFlux_apply]; ring

/-- Evaluating the induced total-energy flux on `eulerShimaFlux` recovers the Shima KEP and PEP
total-energy flux. -/
theorem euler_inducedTotalEnergyFlux_shima (γ : ℝ)
    {uM uP : Fin 4 → ℝ} (huM : uM ∈ eulerDomain) (huP : uP ∈ eulerDomain)
    (hφM : uM 3 = 0) (hφP : uP 3 = 0) :
    ncForm3NumericalEntropyFlux eulerTotalEnergyVar (eulerFlux γ) (eulerTotalEnergyFlux γ)
        (eulerNCVar γ) (eulerShimaFlux γ)
        (eulerNCNumMat (fun uA uB ↦ scalarMean (uA 0) (uB 0))
          (fun uA uB ↦ scalarMean (eulerVel uA) (eulerVel uB))) uM uP =
      (1 / 2) * scalarMean (uM 0) (uP 0) * scalarMean (eulerVel uM) (eulerVel uP) *
          scalarProdMean (eulerVel uM) (eulerVel uP) (eulerVel uM) (eulerVel uP) +
        scalarMean (uM 2) (uP 2) * scalarMean (eulerVel uM) (eulerVel uP) +
        scalarProdMean (eulerPress γ uM) (eulerPress γ uP) (eulerVel uM) (eulerVel uP) := by
  have h := euler_inducedTotalEnergyFlux_split γ (fRhoE := eulerShimaRhoEFlux γ)
    (fRhoE1 := fun uA uB ↦ scalarMean (uA 2) (uB 2) * scalarMean (eulerVel uA) (eulerVel uB))
    (eulerShima_isEulerKEP γ) huM huP hφM hφP (eulerShimaRhoEFlux_apply γ uM uP)
  change ncForm3NumericalEntropyFlux eulerTotalEnergyVar (eulerFlux γ) (eulerTotalEnergyFlux γ)
      (eulerNCVar γ) (eulerNumFlux eulerShimaRhoFlux (eulerShimaRhoVFlux γ) (eulerShimaRhoEFlux γ))
      (eulerNCNumMat (fun uA uB ↦ scalarMean (uA 0) (uB 0))
        (fun uA uB ↦ scalarMean (eulerVel uA) (eulerVel uB))) uM uP = _
  rw [h, eulerShimaRhoFlux_apply]; ring

end KEPAndPEP

end Papers.arxiv_2603_18978
