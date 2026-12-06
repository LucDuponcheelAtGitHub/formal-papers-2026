module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Shruthi Srinivasan, Siva Nadarajah, "A
   Kinetic Energy Preserving and Entropy Conserving Two-Point Flux for Multi-species
   Compressible Flow", arXiv:2609.13503 (v1), https://arxiv.org/abs/2609.13503v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13503.Thermodynamics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Multi-Species Literature EC Two-Point Fluxes: Chandrashekar and Ismail-Roe

This module formalizes the two entropy-conserving multi-species two-point numerical fluxes from
the literature analyzed in Section 1 (`introduction.tex:45-112`) of Srinivasan and Nadarajah
(`arXiv:2609.13503v1`), together with their consistency, symmetry, Tadmor shuffle entropy
conservation (EC), failure of Jameson kinetic energy preservation (KEP), and **Remark 1**:

1. **Chandrashekar Multi-Species Flux $\mathbf{f}^{\text{MS}_{\text{CH}}}$**
   (`introduction.tex:49-84`, Eq. `\label{eq:ms-ch-flux}`): consistent, symmetric, and satisfies
   the Tadmor shuffle EC condition on all admissible primitive states, but its pressure term
   $\frac{(\rho_L r_L + \rho_R r_R) T_L T_R}{T_R + T_L}$ differs from $\overline{P}$ by
   $-\frac{(T_L - T_R)(P_L - P_R)}{2(T_L + T_R)}$, failing Jameson KEP whenever $T_L \ne T_R$
   and $P_L \ne P_R$.
2. **Ismail-Roe Multi-Species Flux $\mathbf{f}^{\text{MS}_{\text{EC}}}$**
   (`introduction.tex:86-112`, Eqs. `\label{eq:ir_flux_z}` and `\label{eq:ms-ir-flux}`):
   consistent, symmetric, and satisfies the Tadmor shuffle EC condition on all admissible states,
   but its pressure term reduces at uniform density to $(\rho r)\sqrt{T_L T_R}$ rather than
   $\overline{P}$, violating Jameson KEP (**Remark 1**, `introduction.tex:45-47`).

## Main declarations

* `msChDensityFlux`, `msChPressureTerm`, `msChMomentumFlux`, `msChEnergyFlux`, `msChSpeciesFlux`,
  `msChFlux`, `msChFlux_self`, `msChFlux_symm`, `isConsistentFlux_msChFlux`,
  `isSymmetricFlux_msChFlux`, `tadmorShuffleResidual_msChFlux_eq_zero`,
  `satisfiesTadmorShuffle_msChFlux`, `msChPressureTerm_eq`, `msChPressureTerm_sub_arithPressure`,
  `satisfiesJamesonKEP_msChFlux_iff`, `not_satisfiesJamesonKEP_msChFlux`,
  `not_satisfiesJamesonKEP_msChFlux_witness`.
* `irJumpRhoSqrtTemp`, `irJumpVelDivSqrtTemp`, `irJumpInvSqrtTemp`, `msIrDensityFlux`,
  `msIrPressureTerm`, `msIrMomentumFlux`, `msIrEnergyFlux`, `msIrSpeciesFlux`, `msIrFlux`,
  `msIrFlux_self`, `msIrFlux_symm`, `isConsistentFlux_msIrFlux`, `isSymmetricFlux_msIrFlux`,
  `twoPointJump_speciesGibbs_div_temp_eq_irJump`, `twoPointJump_entropyPotential_eq_irJump`,
  `tadmorShuffleResidual_msIrFlux_eq_zero`, `satisfiesTadmorShuffle_msIrFlux`,
  `msIrPressureTerm_uniform_rho_eq`, `msIrPressureTerm_uniform_rho_sub_arithPressure`,
  `not_satisfiesJamesonKEP_msIrFlux_of_uniform_rho`, `not_satisfiesJamesonKEP_msIrFlux_witness`,
  `remark_one_current_ec_fluxes_not_kep`.

## Source correspondence

* `introduction.tex`:
  - `introduction.tex:45-47` (Remark 1): `remark_one_current_ec_fluxes_not_kep`.
  - `introduction.tex:49-84`:
    `msChFlux`, `msChFlux_self`, `msChFlux_symm`, `satisfiesTadmorShuffle_msChFlux`,
    `msChPressureTerm_eq`, `msChPressureTerm_sub_arithPressure`,
    `satisfiesJamesonKEP_msChFlux_iff`, `not_satisfiesJamesonKEP_msChFlux`.
  - `introduction.tex:86-112`:
    `msIrFlux`, `msIrFlux_self`, `msIrFlux_symm`, `satisfiesTadmorShuffle_msIrFlux`,
    `not_satisfiesJamesonKEP_msIrFlux_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_13503

open Real NumericalAnalysis.SummationByParts

/-! ### 1. Chandrashekar Multi-Species Flux $\mathbf{f}^{\text{MS}_{\text{CH}}}$ -/

/-- Total density flux $f_1 = \sum_{k=1}^{N_s} \rho_k^{\ln} \bar{v}$ of the Chandrashekar
multi-species flux (`introduction.tex:62`). -/
noncomputable def msChDensityFlux {s : ℕ} (ρL : Fin (s + 1) → ℝ) (vL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR : ℝ) : ℝ :=
  ∑ k : Fin (s + 1), Real.logMean (ρL k) (ρR k) * twoPointArith vL vR

theorem msChDensityFlux_def {s : ℕ} (ρL : Fin (s + 1) → ℝ) (vL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR : ℝ) : msChDensityFlux ρL vL ρR vR =
      ∑ k : Fin (s + 1), Real.logMean (ρL k) (ρR k) * twoPointArith vL vR := by rfl

@[simp, grind =] theorem msChDensityFlux_apply {s : ℕ} (ρL : Fin (s + 1) → ℝ) (vL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR : ℝ) : msChDensityFlux ρL vL ρR vR =
      ∑ k : Fin (s + 1), Real.logMean (ρL k) (ρR k) * twoPointArith vL vR := by rfl

/-- Pressure term $\frac{\sum_{k=1}^{N_s} r_k \bar{\rho}_k}{\overline{1/T}}$ in the momentum
component of the Chandrashekar multi-species flux (`introduction.tex:63`, `79-82`). -/
noncomputable def msChPressureTerm {s : ℕ} (r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (TL : ℝ) (ρR : Fin (s + 1) → ℝ) (TR : ℝ) : ℝ :=
  (∑ k : Fin (s + 1), r k * twoPointArith (ρL k) (ρR k)) / twoPointArith (1 / TL) (1 / TR)

theorem msChPressureTerm_def {s : ℕ} (r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (TL : ℝ) (ρR : Fin (s + 1) → ℝ) (TR : ℝ) :
    msChPressureTerm r ρL TL ρR TR =
      (∑ k : Fin (s + 1), r k * twoPointArith (ρL k) (ρR k)) /
        twoPointArith (1 / TL) (1 / TR) := by rfl

@[simp, grind =] theorem msChPressureTerm_apply {s : ℕ} (r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (TL : ℝ) (ρR : Fin (s + 1) → ℝ) (TR : ℝ) :
    msChPressureTerm r ρL TL ρR TR =
      (∑ k : Fin (s + 1), r k * twoPointArith (ρL k) (ρR k)) /
        twoPointArith (1 / TL) (1 / TR) := by rfl

/-- Momentum flux $f_2 = \frac{\sum_k r_k \bar{\rho}_k}{\overline{1/T}} + \bar{v} f_1$ of the
Chandrashekar multi-species flux (`introduction.tex:63`). -/
noncomputable def msChMomentumFlux {s : ℕ} (r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) : ℝ :=
  msChPressureTerm r ρL TL ρR TR + twoPointArith vL vR * msChDensityFlux ρL vL ρR vR

theorem msChMomentumFlux_def {s : ℕ} (r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msChMomentumFlux r ρL vL TL ρR vR TR =
      msChPressureTerm r ρL TL ρR TR + twoPointArith vL vR * msChDensityFlux ρL vL ρR vR := by rfl

@[simp, grind =] theorem msChMomentumFlux_apply {s : ℕ} (r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msChMomentumFlux r ρL vL TL ρR vR TR =
      msChPressureTerm r ρL TL ρR TR + twoPointArith vL vR * msChDensityFlux ρL vL ρR vR := by rfl

/-- Total energy flux $f_3 = \sum_{k=1}^{N_s} (e_{0,k} + c_{v,k} / (1/T)^{\ln} -
\frac{1}{2}\overline{v^2}) \rho_k^{\ln} \bar{v} + \bar{v} f_2$ of the Chandrashekar multi-species
flux (`introduction.tex:64`). -/
noncomputable def msChEnergyFlux {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) : ℝ :=
  (∑ k : Fin (s + 1), (e0 k + cv k / Real.logMean (1 / TL) (1 / TR) -
    (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2)) * Real.logMean (ρL k) (ρR k) *
      twoPointArith vL vR) + twoPointArith vL vR * msChMomentumFlux r ρL vL TL ρR vR TR

theorem msChEnergyFlux_def {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msChEnergyFlux e0 cv r ρL vL TL ρR vR TR =
      (∑ k : Fin (s + 1), (e0 k + cv k / Real.logMean (1 / TL) (1 / TR) -
        (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2)) * Real.logMean (ρL k) (ρR k) *
          twoPointArith vL vR) + twoPointArith vL vR * msChMomentumFlux r ρL vL TL ρR vR TR := by
  rfl

@[simp, grind =] theorem msChEnergyFlux_apply {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msChEnergyFlux e0 cv r ρL vL TL ρR vR TR =
      (∑ k : Fin (s + 1), (e0 k + cv k / Real.logMean (1 / TL) (1 / TR) -
        (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2)) * Real.logMean (ρL k) (ρR k) *
          twoPointArith vL vR) + twoPointArith vL vR * msChMomentumFlux r ρL vL TL ρR vR TR := by
  rfl

/-- Species mass flux $f_{4,k} = \rho_k^{\ln} \bar{v}$ for $k \in \{1, \dots, N_s - 1\}$ of the
Chandrashekar multi-species flux (`introduction.tex:65-67`). -/
noncomputable def msChSpeciesFlux {s : ℕ} (ρL : Fin (s + 1) → ℝ) (vL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR : ℝ) (k : Fin s) : ℝ :=
  Real.logMean (ρL k.castSucc) (ρR k.castSucc) * twoPointArith vL vR

theorem msChSpeciesFlux_def {s : ℕ} (ρL : Fin (s + 1) → ℝ) (vL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR : ℝ) (k : Fin s) : msChSpeciesFlux ρL vL ρR vR k =
      Real.logMean (ρL k.castSucc) (ρR k.castSucc) * twoPointArith vL vR := by rfl

@[simp, grind =] theorem msChSpeciesFlux_apply {s : ℕ} (ρL : Fin (s + 1) → ℝ) (vL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR : ℝ) (k : Fin s) : msChSpeciesFlux ρL vL ρR vR k =
      Real.logMean (ρL k.castSucc) (ρR k.castSucc) * twoPointArith vL vR := by rfl

/-- The Chandrashekar multi-species two-point flux vector $\mathbf{f}^{\text{MS}_{\text{CH}}}$
(`introduction.tex:58-70`). -/
noncomputable def msChFlux {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) : Fin (s + 3) → ℝ :=
  msVec (msChDensityFlux ρL vL ρR vR) (msChMomentumFlux r ρL vL TL ρR vR TR)
    (msChEnergyFlux e0 cv r ρL vL TL ρR vR TR) (msChSpeciesFlux ρL vL ρR vR)

theorem msChFlux_def {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msChFlux e0 cv r ρL vL TL ρR vR TR =
      msVec (msChDensityFlux ρL vL ρR vR) (msChMomentumFlux r ρL vL TL ρR vR TR)
        (msChEnergyFlux e0 cv r ρL vL TL ρR vR TR) (msChSpeciesFlux ρL vL ρR vR) := by rfl

@[simp, grind =] theorem msChFlux_zero {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msChFlux e0 cv r ρL vL TL ρR vR TR 0 = msChDensityFlux ρL vL ρR vR := by simp [msChFlux_def]

@[simp, grind =] theorem msChFlux_one {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msChFlux e0 cv r ρL vL TL ρR vR TR 1 = msChMomentumFlux r ρL vL TL ρR vR TR := by
  simp [msChFlux_def]

@[simp, grind =] theorem msChFlux_two {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msChFlux e0 cv r ρL vL TL ρR vR TR 2 = msChEnergyFlux e0 cv r ρL vL TL ρR vR TR := by
  simp [msChFlux_def]

@[simp, grind =] theorem msChFlux_species {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) (k : Fin s) :
    msChFlux e0 cv r ρL vL TL ρR vR TR k.succ.succ.succ = msChSpeciesFlux ρL vL ρR vR k := by
  simp [msChFlux_def]

/-- Decomposition of the Chandrashekar total density flux into the first `s` species fluxes and
the `Ns`-th species contribution. -/
theorem msChDensityFlux_eq_sum_species_add_last {s : ℕ}
    (ρL : Fin (s + 1) → ℝ) (vL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR : ℝ) :
    msChDensityFlux ρL vL ρR vR = (∑ k : Fin s, msChSpeciesFlux ρL vL ρR vR k) +
      Real.logMean (ρL (Fin.last s)) (ρR (Fin.last s)) * twoPointArith vL vR := by
  rw [msChDensityFlux_apply, Fin.sum_univ_castSucc]; rfl

/-! #### Consistency and Symmetry of $\mathbf{f}^{\text{MS}_{\text{CH}}}$ -/

theorem msChDensityFlux_self {s : ℕ} (ρ : Fin (s + 1) → ℝ) (v : ℝ) :
    msChDensityFlux ρ v ρ v = mixtureDensity ρ * v := by
  simp only [msChDensityFlux_apply, Real.logMean_self, twoPointArith_self,
    ← Finset.sum_mul, mixtureDensity_apply]

theorem msChPressureTerm_self {s : ℕ} (r ρ : Fin (s + 1) → ℝ) {T : ℝ} (hT : T ≠ 0) :
    msChPressureTerm r ρ T ρ T = pressure r ρ T := by
  rw [msChPressureTerm_apply, twoPointArith_inv hT hT, pressure_apply]
  simp only [twoPointArith_self]
  have h2T : T + T ≠ 0 := fun h ↦ hT (by linarith)
  rw [← Finset.sum_mul]
  have hsum_eq : (∑ k : Fin (s + 1), r k * ρ k) = ∑ k : Fin (s + 1), ρ k * r k :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm (r k) (ρ k)
  rw [hsum_eq]
  field_simp [hT, h2T]
  ring

theorem msChMomentumFlux_self {s : ℕ} (r ρ : Fin (s + 1) → ℝ) (v : ℝ) {T : ℝ}
    (hT : T ≠ 0) : msChMomentumFlux r ρ v T ρ v T = mixtureDensity ρ * v ^ 2 + pressure r ρ T := by
  rw [msChMomentumFlux_apply, msChPressureTerm_self r ρ hT, msChDensityFlux_self,
    twoPointArith_self]; ring

theorem msChEnergyFlux_self {s : ℕ} (e0 cv r ρ : Fin (s + 1) → ℝ) (v : ℝ) {T : ℝ}
    (hT : T ≠ 0) :
    msChEnergyFlux e0 cv r ρ v T ρ v T = (totalEnergyDensity e0 cv ρ v T + pressure r ρ T) * v := by
  rw [msChEnergyFlux_apply, msChMomentumFlux_self r ρ v hT]
  simp only [Real.logMean_self, twoPointArith_self, one_div, div_inv_eq_mul,
    totalEnergyDensity_apply, mixtureInternalEnergyDensity_apply, speciesInternalEnergy_apply,
    mixtureDensity_apply]
  have hsum : (∑ k : Fin (s + 1), (e0 k + cv k * T - 2⁻¹ * v ^ 2) * ρ k * v) =
      (∑ k : Fin (s + 1), ρ k * (e0 k + cv k * T)) * v -
        2⁻¹ * (∑ k : Fin (s + 1), ρ k) * v ^ 3 := by
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]; ring

theorem msChSpeciesFlux_self {s : ℕ} (ρ : Fin (s + 1) → ℝ) (v : ℝ) (k : Fin s) :
    msChSpeciesFlux ρ v ρ v k = ρ k.castSucc * v := by simp [msChSpeciesFlux_apply]

/-- **Consistency of the Chandrashekar multi-species flux (`introduction.tex:58-70`)**:
On identical left and right states with $T \ne 0$, `msChFlux` reduces to `eulerPhysicalFlux`. -/
theorem msChFlux_self {s : ℕ} (e0 cv r ρ : Fin (s + 1) → ℝ) (v : ℝ) {T : ℝ} (hT : T ≠ 0) :
    msChFlux e0 cv r ρ v T ρ v T = eulerPhysicalFlux e0 cv r ρ v T := by
  rw [msChFlux_def, eulerPhysicalFlux_def, msVec_eq_iff]
  exact ⟨msChDensityFlux_self ρ v, msChMomentumFlux_self r ρ v hT,
    msChEnergyFlux_self e0 cv r ρ v hT, msChSpeciesFlux_self ρ v⟩

theorem msChDensityFlux_symm {s : ℕ} (ρL : Fin (s + 1) → ℝ) (vL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR : ℝ) :
    msChDensityFlux ρL vL ρR vR = msChDensityFlux ρR vR ρL vL := by
  simp only [msChDensityFlux_apply, twoPointArith_comm vL vR]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.logMean_comm]

theorem msChPressureTerm_symm {s : ℕ} (r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (TL : ℝ) (ρR : Fin (s + 1) → ℝ) (TR : ℝ) :
    msChPressureTerm r ρL TL ρR TR = msChPressureTerm r ρR TR ρL TL := by
  simp only [msChPressureTerm_apply, twoPointArith_comm (1 / TL) (1 / TR)]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [twoPointArith_comm]

theorem msChMomentumFlux_symm {s : ℕ} (r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msChMomentumFlux r ρL vL TL ρR vR TR = msChMomentumFlux r ρR vR TR ρL vL TL := by
  rw [msChMomentumFlux_apply, msChMomentumFlux_apply, msChPressureTerm_symm,
    twoPointArith_comm vL vR, msChDensityFlux_symm]

theorem msChEnergyFlux_symm {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msChEnergyFlux e0 cv r ρL vL TL ρR vR TR = msChEnergyFlux e0 cv r ρR vR TR ρL vL TL := by
  rw [msChEnergyFlux_apply, msChEnergyFlux_apply, msChMomentumFlux_symm,
    twoPointArith_comm vL vR, twoPointArith_comm (vL ^ 2) (vR ^ 2),
    Real.logMean_comm (1 / TL) (1 / TR)]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.logMean_comm (ρL k) (ρR k)]

theorem msChSpeciesFlux_symm {s : ℕ} (ρL : Fin (s + 1) → ℝ) (vL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR : ℝ) (k : Fin s) :
    msChSpeciesFlux ρL vL ρR vR k = msChSpeciesFlux ρR vR ρL vL k := by
  rw [msChSpeciesFlux_apply, msChSpeciesFlux_apply, Real.logMean_comm, twoPointArith_comm]

/-- **Symmetry of the Chandrashekar multi-species flux (`introduction.tex:58-70`)**:
Swapping the left and right states leaves `msChFlux` invariant. -/
theorem msChFlux_symm {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msChFlux e0 cv r ρL vL TL ρR vR TR = msChFlux e0 cv r ρR vR TR ρL vL TL := by
  rw [msChFlux_def, msChFlux_def, msVec_eq_iff]
  exact ⟨msChDensityFlux_symm ρL vL ρR vR, msChMomentumFlux_symm r ρL vL TL ρR vR TR,
    msChEnergyFlux_symm e0 cv r ρL vL TL ρR vR TR, msChSpeciesFlux_symm ρL vL ρR vR⟩

/-- `msChFlux` is a consistent two-point numerical flux on `admissiblePrimitiveStateSet s`. -/
theorem isConsistentFlux_msChFlux {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ) :
    IsConsistentFlux (admissiblePrimitiveStateSet s)
      (fun q ↦ eulerPhysicalFlux e0 cv r q.1 q.2.1 q.2.2)
      (fun qL qR ↦ msChFlux e0 cv r qL.1 qL.2.1 qL.2.2 qR.1 qR.2.1 qR.2.2) := by
  intro q hq; rw [mem_admissiblePrimitiveStateSet_iff] at hq
  exact msChFlux_self e0 cv r q.1 q.2.1 (ne_of_gt hq.temp_pos)

/-- `msChFlux` is a symmetric two-point numerical flux on `admissiblePrimitiveStateSet s`. -/
theorem isSymmetricFlux_msChFlux {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ) :
    IsSymmetricFlux (admissiblePrimitiveStateSet s)
      (fun qL qR ↦ msChFlux e0 cv r qL.1 qL.2.1 qL.2.2 qR.1 qR.2.1 qR.2.2) :=
  fun qL _ qR _ ↦ msChFlux_symm e0 cv r qL.1 qL.2.1 qL.2.2 qR.1 qR.2.1 qR.2.2

/-! #### Entropy Conservation of $\mathbf{f}^{\text{MS}_{\text{CH}}}$ via Tadmor Shuffle -/

/-- **Tadmor shuffle residual vanishing for $\mathbf{f}^{\text{MS}_{\text{CH}}}$
(`introduction.tex:49-72`)**:
For any pair of admissible primitive states, the Tadmor shuffle residual of `msChFlux` is zero. -/
theorem tadmorShuffleResidual_msChFlux_eq_zero {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    {ρL ρR : Fin (s + 1) → ℝ} {vL TL vR TR : ℝ}
    (hL : IsAdmissiblePrimitiveState ρL TL) (hR : IsAdmissiblePrimitiveState ρR TR) :
    tadmorShuffleResidual e0 cv r ρL vL TL ρR vR TR (msChFlux e0 cv r ρL vL TL ρR vR TR) = 0 := by
  rw [msChFlux_def, tadmorShuffleResidual_eq_chJump_expansion e0 cv r hL hR]
  have h1 : (∑ k : Fin s, twoPointJump (ρL k.castSucc) (ρR k.castSucc) *
      (r k.castSucc / Real.logMean (ρL k.castSucc) (ρR k.castSucc)) *
        msChSpeciesFlux ρL vL ρR vR k) =
      ∑ k : Fin s, r k.castSucc * twoPointJump (ρL k.castSucc) (ρR k.castSucc) *
        twoPointArith vL vR := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlog := Real.logMean_ne_zero (hL.rho_pos k.castSucc) (hR.rho_pos k.castSucc)
    rw [msChSpeciesFlux_apply]; field_simp [hlog]
  have h2 : twoPointJump (ρL (Fin.last s)) (ρR (Fin.last s)) *
      ((r (Fin.last s) / Real.logMean (ρL (Fin.last s)) (ρR (Fin.last s))) *
        msChDensityFlux ρL vL ρR vR -
        ∑ k : Fin s, (r (Fin.last s) / Real.logMean (ρL (Fin.last s)) (ρR (Fin.last s))) *
          msChSpeciesFlux ρL vL ρR vR k) =
      r (Fin.last s) * twoPointJump (ρL (Fin.last s)) (ρR (Fin.last s)) *
        twoPointArith vL vR := by
    rw [← Finset.mul_sum, msChDensityFlux_eq_sum_species_add_last]
    have hlog := Real.logMean_ne_zero (hL.rho_pos (Fin.last s)) (hR.rho_pos (Fin.last s))
    field_simp [hlog]; ring
  have h3 : twoPointJump vL vR *
      (twoPointArith (1 / TL) (1 / TR) * msChMomentumFlux r ρL vL TL ρR vR TR -
        twoPointArith vL vR * twoPointArith (1 / TL) (1 / TR) * msChDensityFlux ρL vL ρR vR) =
      ∑ k : Fin (s + 1), r k * twoPointArith (ρL k) (ρR k) * twoPointJump vL vR := by
    rw [msChMomentumFlux_apply, msChPressureTerm_apply, ← Finset.sum_mul]
    have hT_ne : twoPointArith (1 / TL) (1 / TR) ≠ 0 := by
      rw [twoPointArith_apply]
      exact ne_of_gt (by linarith [one_div_pos.mpr hL.temp_pos, one_div_pos.mpr hR.temp_pos])
    field_simp [hT_ne]; ring
  have h4 : (e0 (Fin.last s) + cv (Fin.last s) / Real.logMean (1 / TL) (1 / TR) -
      (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2)) * msChDensityFlux ρL vL ρR vR +
      twoPointArith vL vR * msChMomentumFlux r ρL vL TL ρR vR TR -
      msChEnergyFlux e0 cv r ρL vL TL ρR vR TR +
      ∑ k : Fin s, (e0 k.castSucc - e0 (Fin.last s) +
        cv k.castSucc / Real.logMean (1 / TL) (1 / TR) -
        cv (Fin.last s) / Real.logMean (1 / TL) (1 / TR)) *
          msChSpeciesFlux ρL vL ρR vR k = 0 := by
    rw [msChEnergyFlux_apply, msChDensityFlux_eq_sum_species_add_last, Fin.sum_univ_castSucc,
      mul_add, Finset.mul_sum]
    simp only [msChSpeciesFlux_apply]
    have hsum : (∑ x : Fin s, (e0 (Fin.last s) + cv (Fin.last s) / Real.logMean (1 / TL) (1 / TR) -
        1 / 2 * twoPointArith (vL ^ 2) (vR ^ 2)) *
          (Real.logMean (ρL x.castSucc) (ρR x.castSucc) * twoPointArith vL vR)) +
        (∑ x : Fin s, (e0 x.castSucc - e0 (Fin.last s) +
          cv x.castSucc / Real.logMean (1 / TL) (1 / TR) -
          cv (Fin.last s) / Real.logMean (1 / TL) (1 / TR)) *
            (Real.logMean (ρL x.castSucc) (ρR x.castSucc) * twoPointArith vL vR)) =
        ∑ x : Fin s, (e0 x.castSucc + cv x.castSucc / Real.logMean (1 / TL) (1 / TR) -
          1 / 2 * twoPointArith (vL ^ 2) (vR ^ 2)) *
            Real.logMean (ρL x.castSucc) (ρR x.castSucc) * twoPointArith vL vR := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  rw [h1, h2, h3, h4]; ring

/-- **Entropy conservation of $\mathbf{f}^{\text{MS}_{\text{CH}}}$ (`introduction.tex:49-72`)**:
`msChFlux` satisfies the Tadmor shuffle condition on all admissible primitive states. -/
theorem satisfiesTadmorShuffle_msChFlux {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    {ρL ρR : Fin (s + 1) → ℝ} {vL TL vR TR : ℝ}
    (hL : IsAdmissiblePrimitiveState ρL TL) (hR : IsAdmissiblePrimitiveState ρR TR) :
    SatisfiesTadmorShuffle e0 cv r ρL vL TL ρR vR TR (msChFlux e0 cv r ρL vL TL ρR vR TR) := by
  rw [satisfiesTadmorShuffle_iff_tadmorShuffleResidual_eq_zero]
  exact tadmorShuffleResidual_msChFlux_eq_zero e0 cv r hL hR

/-! #### Failure of Jameson KEP for $\mathbf{f}^{\text{MS}_{\text{CH}}}$ -/

/-- Sum of gas-constant-weighted arithmetic-mean species densities equals the arithmetic mean of
left and right `mixtureGasDensity` values (`introduction.tex:80-81`). -/
theorem sum_gasConst_mul_twoPointArith_rho {s : ℕ} (r ρL ρR : Fin (s + 1) → ℝ) :
    (∑ k : Fin (s + 1), r k * twoPointArith (ρL k) (ρR k)) =
      (mixtureGasDensity r ρL + mixtureGasDensity r ρR) / 2 := by
  simp only [twoPointArith_apply, mixtureGasDensity_apply]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Exact Chandrashekar pressure-term identity (`introduction.tex:80-82`)**:
For $T_L \ne 0$, $T_R \ne 0$, and $T_L + T_R \ne 0$,
$\frac{\sum_k r_k \bar{\rho}_k}{\overline{1/T}}
  = \frac{(\rho_L r_L + \rho_R r_R) T_L T_R}{T_R + T_L}$. -/
theorem msChPressureTerm_eq {s : ℕ} (r ρL ρR : Fin (s + 1) → ℝ) {TL TR : ℝ}
    (hTL : TL ≠ 0) (hTR : TR ≠ 0) (hsum : TL + TR ≠ 0) :
    msChPressureTerm r ρL TL ρR TR =
      (mixtureGasDensity r ρL + mixtureGasDensity r ρR) * TL * TR / (TR + TL) := by
  rw [msChPressureTerm_apply, sum_gasConst_mul_twoPointArith_rho,
    twoPointArith_inv hTL hTR, add_comm TL TR]
  have hsum' : TR + TL ≠ 0 := by rwa [add_comm]
  field_simp [hTL, hTR, hsum']

/-- **Exact pressure discrepancy of $\mathbf{f}^{\text{MS}_{\text{CH}}}$ from $\overline{P}$
(`introduction.tex:80-82`)**:
For $T_L \ne 0$, $T_R \ne 0$, and $T_L + T_R \ne 0$,
$\text{msChPressureTerm} - \overline{P} = -\frac{(T_L - T_R)(P_L - P_R)}{2(T_L + T_R)}$. -/
theorem msChPressureTerm_sub_arithPressure {s : ℕ} (r ρL ρR : Fin (s + 1) → ℝ) {TL TR : ℝ}
    (hTL : TL ≠ 0) (hTR : TR ≠ 0) (hsum : TL + TR ≠ 0) :
    msChPressureTerm r ρL TL ρR TR - twoPointArith (pressure r ρL TL) (pressure r ρR TR) =
      -((TL - TR) * (pressure r ρL TL - pressure r ρR TR)) / (2 * (TL + TR)) := by
  rw [msChPressureTerm_eq r ρL ρR hTL hTR hsum, add_comm TR TL, twoPointArith_apply,
    pressure_eq_mixtureGasDensity_mul_temp r ρL TL,
    pressure_eq_mixtureGasDensity_mul_temp r ρR TR]
  field_simp [hsum]; ring

/-- **Characterization of Jameson KEP for $\mathbf{f}^{\text{MS}_{\text{CH}}}$
(`introduction.tex:72-84`)**:
For $T_L, T_R > 0$, `msChFlux` satisfies Jameson's KEP condition if and only if $T_L = T_R$ or
$P_L = P_R$. -/
theorem satisfiesJamesonKEP_msChFlux_iff {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL : ℝ) {TL : ℝ} (ρR : Fin (s + 1) → ℝ) (vR : ℝ) {TR : ℝ}
    (hTL : 0 < TL) (hTR : 0 < TR) :
    SatisfiesJamesonKEP r ρL vL TL ρR vR TR (msChFlux e0 cv r ρL vL TL ρR vR TR) ↔
      TL = TR ∨ pressure r ρL TL = pressure r ρR TR := by
  rw [satisfiesJamesonKEP_iff, msChFlux_zero, msChFlux_one, msChMomentumFlux_apply]
  have hsum : TL + TR ≠ 0 := ne_of_gt (add_pos hTL hTR)
  have h2sum : 2 * (TL + TR) ≠ 0 := mul_ne_zero two_ne_zero hsum
  have hsub := msChPressureTerm_sub_arithPressure r ρL ρR (ne_of_gt hTL) (ne_of_gt hTR) hsum
  constructor
  · intro h
    have hzero : msChPressureTerm r ρL TL ρR TR -
        twoPointArith (pressure r ρL TL) (pressure r ρR TR) = 0 := by linarith
    rw [hsub, div_eq_zero_iff] at hzero
    rcases hzero with hnum | hden
    · rcases mul_eq_zero.mp (neg_eq_zero.mp hnum) with hT | hP
      · exact Or.inl (sub_eq_zero.mp hT)
      · exact Or.inr (sub_eq_zero.mp hP)
    · exact False.elim (h2sum hden)
  · intro h
    have hzero : -((TL - TR) * (pressure r ρL TL - pressure r ρR TR)) / (2 * (TL + TR)) = 0 := by
      rcases h with hT | hP
      · rw [hT]; ring
      · rw [hP]; ring
    linarith [hsub, hzero]

/-- **Failure of Jameson KEP for $\mathbf{f}^{\text{MS}_{\text{CH}}}$ (`introduction.tex:72-84`)**:
Whenever $T_L \ne T_R$ and $P_L \ne P_R$ (with $T_L, T_R > 0$), `msChFlux` does not satisfy
Jameson's kinetic energy preservation condition. -/
theorem not_satisfiesJamesonKEP_msChFlux {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL : ℝ) {TL : ℝ} (ρR : Fin (s + 1) → ℝ) (vR : ℝ) {TR : ℝ}
    (hTL : 0 < TL) (hTR : 0 < TR) (hT_ne : TL ≠ TR)
    (hP_ne : pressure r ρL TL ≠ pressure r ρR TR) :
    ¬ SatisfiesJamesonKEP r ρL vL TL ρR vR TR (msChFlux e0 cv r ρL vL TL ρR vR TR) := by
  rw [satisfiesJamesonKEP_msChFlux_iff e0 cv r ρL vL ρR vR hTL hTR]
  exact fun h ↦ h.elim hT_ne hP_ne

/-- Concrete admissible multi-species state pair witnessing that `msChFlux` violates
`SatisfiesJamesonKEP` whenever $r_k > 0$. -/
theorem not_satisfiesJamesonKEP_msChFlux_witness {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (hr : ∀ k : Fin (s + 1), 0 < r k) :
    ∃ (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ),
      IsAdmissiblePrimitiveState ρL TL ∧ IsAdmissiblePrimitiveState ρR TR ∧
      ¬ SatisfiesJamesonKEP r ρL vL TL ρR vR TR (msChFlux e0 cv r ρL vL TL ρR vR TR) := by
  refine ⟨fun _ ↦ 1, 0, 1, fun _ ↦ 1, 0, 2, ?_, ?_, ?_⟩
  · exact (isAdmissiblePrimitiveState_iff _ _).mpr ⟨fun _ ↦ zero_lt_one, zero_lt_one⟩
  · exact (isAdmissiblePrimitiveState_iff _ _).mpr ⟨fun _ ↦ zero_lt_one, two_pos⟩
  · apply not_satisfiesJamesonKEP_msChFlux e0 cv r (fun _ ↦ 1) 0 (fun _ ↦ 1) 0
      zero_lt_one two_pos (by norm_num)
    rw [pressure_eq_mixtureGasDensity_mul_temp, pressure_eq_mixtureGasDensity_mul_temp]
    have hpos : 0 < mixtureGasDensity r (fun _ ↦ 1) := by
      rw [mixtureGasDensity_apply]
      exact Finset.sum_pos (fun k _ ↦ by simpa using hr k) Finset.univ_nonempty
    linarith

/-! ### 2. Ismail-Roe Multi-Species Flux $\mathbf{f}^{\text{MS}_{\text{EC}}}$ and Remark 1 -/

/-- First species jump variable $z_{1,k} = \rho_k \sqrt{T}$ of the multi-species Ismail-Roe
parameter vector (`introduction.tex:88-91`). -/
noncomputable def irJumpRhoSqrtTemp {s : ℕ} (ρ : Fin (s + 1) → ℝ) (T : ℝ)
    (k : Fin (s + 1)) : ℝ := ρ k * √T

theorem irJumpRhoSqrtTemp_def {s : ℕ} (ρ : Fin (s + 1) → ℝ) (T : ℝ) (k : Fin (s + 1)) :
    irJumpRhoSqrtTemp ρ T k = ρ k * √T := by rfl

@[simp, grind =] theorem irJumpRhoSqrtTemp_apply {s : ℕ} (ρ : Fin (s + 1) → ℝ) (T : ℝ)
    (k : Fin (s + 1)) : irJumpRhoSqrtTemp ρ T k = ρ k * √T := by rfl

/-- Velocity-temperature jump variable $z_2 = \sqrt{1/T} v$ of the multi-species Ismail-Roe
parameter vector (`introduction.tex:88-91`). -/
noncomputable def irJumpVelDivSqrtTemp (v T : ℝ) : ℝ := √(1 / T) * v

theorem irJumpVelDivSqrtTemp_def (v T : ℝ) : irJumpVelDivSqrtTemp v T = √(1 / T) * v := by rfl

@[simp, grind =] theorem irJumpVelDivSqrtTemp_apply (v T : ℝ) :
    irJumpVelDivSqrtTemp v T = √(1 / T) * v := by rfl

/-- Inverse-square-root temperature jump variable $z_3 = \sqrt{1/T}$ of the multi-species
Ismail-Roe parameter vector (`introduction.tex:88-91`). -/
noncomputable def irJumpInvSqrtTemp (T : ℝ) : ℝ := √(1 / T)

theorem irJumpInvSqrtTemp_def (T : ℝ) : irJumpInvSqrtTemp T = √(1 / T) := by rfl

@[simp, grind =] theorem irJumpInvSqrtTemp_apply (T : ℝ) :
    irJumpInvSqrtTemp T = √(1 / T) := by rfl

/-- Total density flux $f_1 = \sum_{k=1}^{N_s} (\rho_k \sqrt{T})^{\ln} \overline{(\sqrt{1/T} v)}$
of the Ismail-Roe multi-species flux (`introduction.tex:99`). -/
noncomputable def msIrDensityFlux {s : ℕ} (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) : ℝ :=
  ∑ k : Fin (s + 1), Real.logMean (ρL k * √TL) (ρR k * √TR) *
    twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR)

theorem msIrDensityFlux_def {s : ℕ} (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) : msIrDensityFlux ρL vL TL ρR vR TR =
      ∑ k : Fin (s + 1), Real.logMean (ρL k * √TL) (ρR k * √TR) *
        twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR) := by rfl

@[simp, grind =] theorem msIrDensityFlux_apply {s : ℕ} (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) : msIrDensityFlux ρL vL TL ρR vR TR =
      ∑ k : Fin (s + 1), Real.logMean (ρL k * √TL) (ρR k * √TR) *
        twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR) := by rfl

/-- Pressure term $\frac{\sum_{k=1}^{N_s} r_k \overline{\rho_k \sqrt{T}}}{\overline{\sqrt{1/T}}}$
in the momentum component of the Ismail-Roe multi-species flux (`introduction.tex:100`). -/
noncomputable def msIrPressureTerm {s : ℕ} (r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (TL : ℝ) (ρR : Fin (s + 1) → ℝ) (TR : ℝ) : ℝ :=
  (∑ k : Fin (s + 1), r k * twoPointArith (ρL k * √TL) (ρR k * √TR)) /
    twoPointArith (√(1 / TL)) (√(1 / TR))

theorem msIrPressureTerm_def {s : ℕ} (r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (TL : ℝ) (ρR : Fin (s + 1) → ℝ) (TR : ℝ) :
    msIrPressureTerm r ρL TL ρR TR =
      (∑ k : Fin (s + 1), r k * twoPointArith (ρL k * √TL) (ρR k * √TR)) /
        twoPointArith (√(1 / TL)) (√(1 / TR)) := by rfl

@[simp, grind =] theorem msIrPressureTerm_apply {s : ℕ} (r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (TL : ℝ) (ρR : Fin (s + 1) → ℝ) (TR : ℝ) :
    msIrPressureTerm r ρL TL ρR TR =
      (∑ k : Fin (s + 1), r k * twoPointArith (ρL k * √TL) (ρR k * √TR)) /
        twoPointArith (√(1 / TL)) (√(1 / TR)) := by rfl

/-- Momentum flux $f_2 = \frac{\sum_k r_k \overline{\rho_k \sqrt{T}}}{\overline{\sqrt{1/T}}} +
\frac{\overline{\sqrt{1/T} v}}{\overline{\sqrt{1/T}}} f_1$ of the Ismail-Roe multi-species flux
(`introduction.tex:100`). -/
noncomputable def msIrMomentumFlux {s : ℕ} (r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) : ℝ :=
  msIrPressureTerm r ρL TL ρR TR +
    (twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR) /
      twoPointArith (√(1 / TL)) (√(1 / TR))) * msIrDensityFlux ρL vL TL ρR vR TR

theorem msIrMomentumFlux_def {s : ℕ} (r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msIrMomentumFlux r ρL vL TL ρR vR TR = msIrPressureTerm r ρL TL ρR TR +
      (twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR) /
        twoPointArith (√(1 / TL)) (√(1 / TR))) * msIrDensityFlux ρL vL TL ρR vR TR := by rfl

@[simp, grind =] theorem msIrMomentumFlux_apply {s : ℕ} (r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msIrMomentumFlux r ρL vL TL ρR vR TR = msIrPressureTerm r ρL TL ρR TR +
      (twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR) /
        twoPointArith (√(1 / TL)) (√(1 / TR))) * msIrDensityFlux ρL vL TL ρR vR TR := by rfl

/-- Total energy flux $f_3$ of the Ismail-Roe multi-species flux (`introduction.tex:101`). -/
noncomputable def msIrEnergyFlux {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) : ℝ :=
  (∑ k : Fin (s + 1), (e0 k + (1 / (twoPointArith (√(1 / TL)) (√(1 / TR)) *
    Real.logMean (√(1 / TL)) (√(1 / TR)))) * (cv k + r k / 2)) *
      Real.logMean (ρL k * √TL) (ρR k * √TR) * twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR)) +
    (twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR) /
      (2 * twoPointArith (√(1 / TL)) (√(1 / TR)))) * msIrMomentumFlux r ρL vL TL ρR vR TR

theorem msIrEnergyFlux_def {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msIrEnergyFlux e0 cv r ρL vL TL ρR vR TR =
      (∑ k : Fin (s + 1), (e0 k + (1 / (twoPointArith (√(1 / TL)) (√(1 / TR)) *
        Real.logMean (√(1 / TL)) (√(1 / TR)))) * (cv k + r k / 2)) *
          Real.logMean (ρL k * √TL) (ρR k * √TR) *
          twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR)) +
        (twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR) /
          (2 * twoPointArith (√(1 / TL)) (√(1 / TR)))) * msIrMomentumFlux r ρL vL TL ρR vR TR := by
  rfl

@[simp, grind =] theorem msIrEnergyFlux_apply {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msIrEnergyFlux e0 cv r ρL vL TL ρR vR TR =
      (∑ k : Fin (s + 1), (e0 k + (1 / (twoPointArith (√(1 / TL)) (√(1 / TR)) *
        Real.logMean (√(1 / TL)) (√(1 / TR)))) * (cv k + r k / 2)) *
          Real.logMean (ρL k * √TL) (ρR k * √TR) *
          twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR)) +
        (twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR) /
          (2 * twoPointArith (√(1 / TL)) (√(1 / TR)))) * msIrMomentumFlux r ρL vL TL ρR vR TR := by
  rfl

/-- Species mass flux $f_{4,k} = (\rho_k \sqrt{T})^{\ln} \overline{(\sqrt{1/T} v)}$ for
$k \in \{1, \dots, N_s - 1\}$ of the Ismail-Roe multi-species flux (`introduction.tex:102-104`). -/
noncomputable def msIrSpeciesFlux {s : ℕ} (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) (k : Fin s) : ℝ :=
  Real.logMean (ρL k.castSucc * √TL) (ρR k.castSucc * √TR) *
    twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR)

theorem msIrSpeciesFlux_def {s : ℕ} (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) (k : Fin s) : msIrSpeciesFlux ρL vL TL ρR vR TR k =
      Real.logMean (ρL k.castSucc * √TL) (ρR k.castSucc * √TR) *
        twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR) := by rfl

@[simp, grind =] theorem msIrSpeciesFlux_apply {s : ℕ} (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) (k : Fin s) : msIrSpeciesFlux ρL vL TL ρR vR TR k =
      Real.logMean (ρL k.castSucc * √TL) (ρR k.castSucc * √TR) *
        twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR) := by rfl

/-- The Ismail-Roe multi-species two-point flux vector $\mathbf{f}^{\text{MS}_{\text{EC}}}$
(`introduction.tex:96-107`). -/
noncomputable def msIrFlux {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) : Fin (s + 3) → ℝ :=
  msVec (msIrDensityFlux ρL vL TL ρR vR TR) (msIrMomentumFlux r ρL vL TL ρR vR TR)
    (msIrEnergyFlux e0 cv r ρL vL TL ρR vR TR) (msIrSpeciesFlux ρL vL TL ρR vR TR)

theorem msIrFlux_def {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msIrFlux e0 cv r ρL vL TL ρR vR TR =
      msVec (msIrDensityFlux ρL vL TL ρR vR TR) (msIrMomentumFlux r ρL vL TL ρR vR TR)
        (msIrEnergyFlux e0 cv r ρL vL TL ρR vR TR) (msIrSpeciesFlux ρL vL TL ρR vR TR) := by rfl

@[simp, grind =] theorem msIrFlux_zero {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msIrFlux e0 cv r ρL vL TL ρR vR TR 0 = msIrDensityFlux ρL vL TL ρR vR TR := by
  simp [msIrFlux_def]

@[simp, grind =] theorem msIrFlux_one {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msIrFlux e0 cv r ρL vL TL ρR vR TR 1 = msIrMomentumFlux r ρL vL TL ρR vR TR := by
  simp [msIrFlux_def]

@[simp, grind =] theorem msIrFlux_two {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msIrFlux e0 cv r ρL vL TL ρR vR TR 2 = msIrEnergyFlux e0 cv r ρL vL TL ρR vR TR := by
  simp [msIrFlux_def]

@[simp, grind =] theorem msIrFlux_species {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) (k : Fin s) :
    msIrFlux e0 cv r ρL vL TL ρR vR TR k.succ.succ.succ = msIrSpeciesFlux ρL vL TL ρR vR TR k := by
  simp [msIrFlux_def]

/-- Decomposition of the Ismail-Roe total density flux into the first `s` species fluxes and
the `Ns`-th species contribution. -/
theorem msIrDensityFlux_eq_sum_species_add_last {s : ℕ}
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msIrDensityFlux ρL vL TL ρR vR TR = (∑ k : Fin s, msIrSpeciesFlux ρL vL TL ρR vR TR k) +
      Real.logMean (ρL (Fin.last s) * √TL) (ρR (Fin.last s) * √TR) *
        twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR) := by
  rw [msIrDensityFlux_apply, Fin.sum_univ_castSucc]; rfl

/-! #### Consistency and Symmetry of $\mathbf{f}^{\text{MS}_{\text{EC}}}$ -/

private lemma sqrt_mul_sqrt_one_div {T : ℝ} (hT : 0 < T) : √T * √(1 / T) = 1 := by
  rw [← Real.sqrt_mul hT.le, mul_one_div_cancel (ne_of_gt hT), Real.sqrt_one]

private lemma sqrt_one_div_mul_sqrt_one_div {T : ℝ} (hT : 0 < T) :
    √(1 / T) * √(1 / T) = 1 / T := Real.mul_self_sqrt (one_div_nonneg.mpr hT.le)

theorem msIrDensityFlux_self {s : ℕ} (ρ : Fin (s + 1) → ℝ) (v : ℝ) {T : ℝ} (hT : 0 < T) :
    msIrDensityFlux ρ v T ρ v T = mixtureDensity ρ * v := by
  simp only [msIrDensityFlux_apply, Real.logMean_self, twoPointArith_self, mixtureDensity_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc ρ k * √T * (√(1 / T) * v) = ρ k * (√T * √(1 / T)) * v := by ring
    _ = ρ k * v := by rw [sqrt_mul_sqrt_one_div hT]; ring

theorem msIrPressureTerm_self {s : ℕ} (r ρ : Fin (s + 1) → ℝ) {T : ℝ} (hT : 0 < T) :
    msIrPressureTerm r ρ T ρ T = pressure r ρ T := by
  rw [msIrPressureTerm_apply]
  simp only [twoPointArith_self, one_div, Real.sqrt_inv, div_inv_eq_mul, Finset.sum_mul,
    pressure_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc r k * (ρ k * √T) * √T = ρ k * r k * (√T * √T) := by ring
    _ = ρ k * r k * T := by rw [Real.mul_self_sqrt hT.le]

theorem msIrMomentumFlux_self {s : ℕ} (r ρ : Fin (s + 1) → ℝ) (v : ℝ) {T : ℝ}
    (hT : 0 < T) : msIrMomentumFlux r ρ v T ρ v T = mixtureDensity ρ * v ^ 2 + pressure r ρ T := by
  rw [msIrMomentumFlux_apply, msIrPressureTerm_self r ρ hT, msIrDensityFlux_self ρ v hT]
  simp only [twoPointArith_self]
  have hsqrt : √(1 / T) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (one_div_pos.mpr hT))
  rw [mul_div_cancel_left₀ v hsqrt]; ring

theorem msIrEnergyFlux_self {s : ℕ} (e0 cv r ρ : Fin (s + 1) → ℝ) (v : ℝ) {T : ℝ}
    (hT : 0 < T) :
    msIrEnergyFlux e0 cv r ρ v T ρ v T = (totalEnergyDensity e0 cv ρ v T + pressure r ρ T) * v := by
  rw [msIrEnergyFlux_apply, msIrMomentumFlux_self r ρ v hT]
  simp only [Real.logMean_self, twoPointArith_self, sqrt_one_div_mul_sqrt_one_div hT,
    one_div_one_div]
  have hsqrt : √(1 / T) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (one_div_pos.mpr hT))
  have hv2 : √(1 / T) * v / (2 * √(1 / T)) = v / 2 := by field_simp [hsqrt]
  rw [hv2]
  have hsum : (∑ k : Fin (s + 1), (e0 k + T * (cv k + r k / 2)) * (ρ k * √T) * (√(1 / T) * v)) =
      (mixtureInternalEnergyDensity e0 cv ρ T + (1 / 2 : ℝ) * pressure r ρ T) * v := by
    rw [mixtureInternalEnergyDensity_apply, pressure_apply, add_mul,
      Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [speciesInternalEnergy_apply]
    calc (e0 k + T * (cv k + r k / 2)) * (ρ k * √T) * (√(1 / T) * v)
        = (e0 k + T * (cv k + r k / 2)) * ρ k * (√T * √(1 / T)) * v := by ring
      _ = (e0 k + T * (cv k + r k / 2)) * ρ k * 1 * v := by rw [sqrt_mul_sqrt_one_div hT]
      _ = ρ k * (e0 k + cv k * T) * v + 1 / 2 * (ρ k * r k * T) * v := by ring
  rw [hsum, totalEnergyDensity_apply]; ring

theorem msIrSpeciesFlux_self {s : ℕ} (ρ : Fin (s + 1) → ℝ) (v : ℝ) {T : ℝ} (hT : 0 < T)
    (k : Fin s) : msIrSpeciesFlux ρ v T ρ v T k = ρ k.castSucc * v := by
  rw [msIrSpeciesFlux_apply, Real.logMean_self, twoPointArith_self]
  calc ρ k.castSucc * √T * (√(1 / T) * v) = ρ k.castSucc * (√T * √(1 / T)) * v := by ring
    _ = ρ k.castSucc * v := by rw [sqrt_mul_sqrt_one_div hT]; ring

/-- **Consistency of the Ismail-Roe multi-species flux (`introduction.tex:96-107`)**:
On identical left and right states with $T > 0$, `msIrFlux` reduces to `eulerPhysicalFlux`. -/
theorem msIrFlux_self {s : ℕ} (e0 cv r ρ : Fin (s + 1) → ℝ) (v : ℝ) {T : ℝ} (hT : 0 < T) :
    msIrFlux e0 cv r ρ v T ρ v T = eulerPhysicalFlux e0 cv r ρ v T := by
  rw [msIrFlux_def, eulerPhysicalFlux_def, msVec_eq_iff]
  exact ⟨msIrDensityFlux_self ρ v hT, msIrMomentumFlux_self r ρ v hT,
    msIrEnergyFlux_self e0 cv r ρ v hT, msIrSpeciesFlux_self ρ v hT⟩

theorem msIrDensityFlux_symm {s : ℕ} (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msIrDensityFlux ρL vL TL ρR vR TR = msIrDensityFlux ρR vR TR ρL vL TL := by
  simp only [msIrDensityFlux_apply, twoPointArith_comm (√(1 / TL) * vL) (√(1 / TR) * vR)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.logMean_comm]

theorem msIrPressureTerm_symm {s : ℕ} (r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (TL : ℝ) (ρR : Fin (s + 1) → ℝ) (TR : ℝ) :
    msIrPressureTerm r ρL TL ρR TR = msIrPressureTerm r ρR TR ρL TL := by
  simp only [msIrPressureTerm_apply, twoPointArith_comm (√(1 / TL)) (√(1 / TR))]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [twoPointArith_comm]

theorem msIrMomentumFlux_symm {s : ℕ} (r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msIrMomentumFlux r ρL vL TL ρR vR TR = msIrMomentumFlux r ρR vR TR ρL vL TL := by
  rw [msIrMomentumFlux_apply, msIrMomentumFlux_apply, msIrPressureTerm_symm,
    twoPointArith_comm (√(1 / TL) * vL) (√(1 / TR) * vR),
    twoPointArith_comm (√(1 / TL)) (√(1 / TR)), msIrDensityFlux_symm]

theorem msIrEnergyFlux_symm {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msIrEnergyFlux e0 cv r ρL vL TL ρR vR TR = msIrEnergyFlux e0 cv r ρR vR TR ρL vL TL := by
  rw [msIrEnergyFlux_apply, msIrEnergyFlux_apply, msIrMomentumFlux_symm,
    twoPointArith_comm (√(1 / TL) * vL) (√(1 / TR) * vR),
    twoPointArith_comm (√(1 / TL)) (√(1 / TR)), Real.logMean_comm (√(1 / TL)) (√(1 / TR))]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.logMean_comm (ρL k * √TL) (ρR k * √TR)]

theorem msIrSpeciesFlux_symm {s : ℕ} (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) (k : Fin s) :
    msIrSpeciesFlux ρL vL TL ρR vR TR k = msIrSpeciesFlux ρR vR TR ρL vL TL k := by
  rw [msIrSpeciesFlux_apply, msIrSpeciesFlux_apply, Real.logMean_comm, twoPointArith_comm]

/-- **Symmetry of the Ismail-Roe multi-species flux (`introduction.tex:96-107`)**:
Swapping the left and right states leaves `msIrFlux` invariant. -/
theorem msIrFlux_symm {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msIrFlux e0 cv r ρL vL TL ρR vR TR = msIrFlux e0 cv r ρR vR TR ρL vL TL := by
  rw [msIrFlux_def, msIrFlux_def, msVec_eq_iff]
  exact ⟨msIrDensityFlux_symm ρL vL TL ρR vR TR, msIrMomentumFlux_symm r ρL vL TL ρR vR TR,
    msIrEnergyFlux_symm e0 cv r ρL vL TL ρR vR TR, msIrSpeciesFlux_symm ρL vL TL ρR vR TR⟩

/-- `msIrFlux` is a consistent two-point numerical flux on `admissiblePrimitiveStateSet s`. -/
theorem isConsistentFlux_msIrFlux {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ) :
    IsConsistentFlux (admissiblePrimitiveStateSet s)
      (fun q ↦ eulerPhysicalFlux e0 cv r q.1 q.2.1 q.2.2)
      (fun qL qR ↦ msIrFlux e0 cv r qL.1 qL.2.1 qL.2.2 qR.1 qR.2.1 qR.2.2) := by
  intro q hq; rw [mem_admissiblePrimitiveStateSet_iff] at hq
  exact msIrFlux_self e0 cv r q.1 q.2.1 hq.temp_pos

/-- `msIrFlux` is a symmetric two-point numerical flux on `admissiblePrimitiveStateSet s`. -/
theorem isSymmetricFlux_msIrFlux {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ) :
    IsSymmetricFlux (admissiblePrimitiveStateSet s)
      (fun qL qR ↦ msIrFlux e0 cv r qL.1 qL.2.1 qL.2.2 qR.1 qR.2.1 qR.2.2) :=
  fun qL _ qR _ ↦ msIrFlux_symm e0 cv r qL.1 qL.2.1 qL.2.2 qR.1 qR.2.1 qR.2.2

/-! #### Entropy Conservation of $\mathbf{f}^{\text{MS}_{\text{EC}}}$ via Ismail-Roe Variables -/

private lemma log_temp_eq_neg_two_mul_log_sqrt_one_div {T : ℝ} (hT : 0 < T) :
    Real.log T = -(2 * Real.log (√(1 / T))) := by
  rw [one_div, Real.sqrt_inv, Real.log_inv, Real.log_sqrt hT.le]; ring

private lemma log_rho_eq_log_mul_sqrt_add_log_sqrt_one_div {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) :
    Real.log ρ = Real.log (ρ * √T) + Real.log (√(1 / T)) := by
  have hsqrtT : √T ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hT)
  rw [Real.log_mul (ne_of_gt hρ) hsqrtT, one_div, Real.sqrt_inv, Real.log_inv]; ring

/-- Two-point jump of the reduced Gibbs ratio `g_k / T` expanded in the Ismail-Roe jump variables
$z_{1,k} = \rho_k \sqrt{T}$ and $z_3 = \sqrt{1/T}$ (`introduction.tex:87-107`). -/
theorem twoPointJump_speciesGibbs_div_temp_eq_irJump {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    {ρL ρR : Fin (s + 1) → ℝ} {TL TR : ℝ}
    (hL : IsAdmissiblePrimitiveState ρL TL) (hR : IsAdmissiblePrimitiveState ρR TR)
    (k : Fin (s + 1)) :
    twoPointJump (speciesGibbs e0 cv r ρL TL k / TL) (speciesGibbs e0 cv r ρR TR k / TR) =
      2 * twoPointArith (√(1 / TL)) (√(1 / TR)) *
        (e0 k + (1 / (twoPointArith (√(1 / TL)) (√(1 / TR)) *
          Real.logMean (√(1 / TL)) (√(1 / TR)))) * (cv k + r k / 2)) *
        twoPointJump (√(1 / TL)) (√(1 / TR)) +
      (r k / Real.logMean (ρL k * √TL) (ρR k * √TR)) *
        twoPointJump (ρL k * √TL) (ρR k * √TR) := by
  have hTL : TL ≠ 0 := ne_of_gt hL.temp_pos
  have hTR : TR ≠ 0 := ne_of_gt hR.temp_pos
  have hz3L_pos : 0 < √(1 / TL) := Real.sqrt_pos.mpr (one_div_pos.mpr hL.temp_pos)
  have hz3R_pos : 0 < √(1 / TR) := Real.sqrt_pos.mpr (one_div_pos.mpr hR.temp_pos)
  have hz1L_pos : 0 < ρL k * √TL := mul_pos (hL.rho_pos k) (Real.sqrt_pos.mpr hL.temp_pos)
  have hz1R_pos : 0 < ρR k * √TR := mul_pos (hR.rho_pos k) (Real.sqrt_pos.mpr hR.temp_pos)
  have hz3_arith_ne : twoPointArith (√(1 / TL)) (√(1 / TR)) ≠ 0 := by
    rw [twoPointArith_apply]; linarith
  have h1_div_TL : 1 / TL = (√(1 / TL)) ^ 2 := by rw [sq, sqrt_one_div_mul_sqrt_one_div hL.temp_pos]
  have h1_div_TR : 1 / TR = (√(1 / TR)) ^ 2 := by rw [sq, sqrt_one_div_mul_sqrt_one_div hR.temp_pos]
  have hsplit : twoPointJump (speciesGibbs e0 cv r ρL TL k / TL)
      (speciesGibbs e0 cv r ρR TR k / TR) =
      e0 k * twoPointJump ((√(1 / TL)) ^ 2) ((√(1 / TR)) ^ 2) +
        (2 * cv k + r k) * twoPointJump (Real.log (√(1 / TL))) (Real.log (√(1 / TR))) +
        r k * twoPointJump (Real.log (ρL k * √TL)) (Real.log (ρR k * √TR)) := by
    simp only [twoPointJump_apply, speciesGibbs_apply, speciesEntropy_apply]
    rw [log_temp_eq_neg_two_mul_log_sqrt_one_div hL.temp_pos,
      log_temp_eq_neg_two_mul_log_sqrt_one_div hR.temp_pos,
      log_rho_eq_log_mul_sqrt_add_log_sqrt_one_div (hL.rho_pos k) hL.temp_pos,
      log_rho_eq_log_mul_sqrt_add_log_sqrt_one_div (hR.rho_pos k) hR.temp_pos,
      ← h1_div_TL, ← h1_div_TR]
    field_simp [hTL, hTR]; ring
  rw [hsplit, twoPointJump_sq, twoPointJump_log_eq_div_logMean hz3L_pos hz3R_pos,
    twoPointJump_log_eq_div_logMean hz1L_pos hz1R_pos]
  have hz3_log_ne := Real.logMean_ne_zero hz3L_pos hz3R_pos
  field_simp [hz3_arith_ne, hz3_log_ne]

/-- Two-point jump of the entropy potential $[\mathcal{F}]$ expanded in the Ismail-Roe jump
variables $z_{1,k} = \rho_k \sqrt{T}$ and $z_2 = \sqrt{1/T} v$. -/
theorem twoPointJump_entropyPotential_eq_irJump {s : ℕ} (r : Fin (s + 1) → ℝ)
    {ρL ρR : Fin (s + 1) → ℝ} (vL : ℝ) {TL : ℝ} (vR : ℝ) {TR : ℝ}
    (hTL : 0 < TL) (hTR : 0 < TR) :
    twoPointJump (entropyPotential r ρL vL) (entropyPotential r ρR vR) =
      (∑ k : Fin (s + 1), r k * twoPointArith (ρL k * √TL) (ρR k * √TR) *
        twoPointJump (√(1 / TL) * vL) (√(1 / TR) * vR)) +
      (∑ k : Fin (s + 1), r k * twoPointJump (ρL k * √TL) (ρR k * √TR) *
        twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR)) := by
  have hpot (ρ : Fin (s + 1) → ℝ) (v T : ℝ) (hT : 0 < T) :
      entropyPotential r ρ v = ∑ k : Fin (s + 1), r k * ((ρ k * √T) * (√(1 / T) * v)) := by
    rw [entropyPotential_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc
      ρ k * r k * v = r k * ρ k * (√T * √(1 / T)) * v := by
        rw [sqrt_mul_sqrt_one_div hT]; ring
      _ = r k * ((ρ k * √T) * (√(1 / T) * v)) := by ring
  rw [hpot ρL vL TL hTL, hpot ρR vR TR hTR, twoPointJump_apply, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [twoPointJump_apply, twoPointArith_apply]; ring

/-- **Tadmor shuffle residual vanishing for $\mathbf{f}^{\text{MS}_{\text{EC}}}$
(`introduction.tex:86-110`)**:
For any pair of admissible primitive states, the Tadmor shuffle residual of `msIrFlux` vanishes. -/
theorem tadmorShuffleResidual_msIrFlux_eq_zero {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    {ρL ρR : Fin (s + 1) → ℝ} {vL TL vR TR : ℝ}
    (hL : IsAdmissiblePrimitiveState ρL TL) (hR : IsAdmissiblePrimitiveState ρR TR) :
    tadmorShuffleResidual e0 cv r ρL vL TL ρR vR TR (msIrFlux e0 cv r ρL vL TL ρR vR TR) = 0 := by
  rw [tadmorShuffleResidual_apply, entropyVar_def, entropyVar_def, msIrFlux_def,
    msVec_sub, msVec_dotProduct,
    twoPointJump_entropyPotential_eq_irJump r vL vR hL.temp_pos hR.temp_pos]
  have hz3L_pos : 0 < √(1 / TL) := Real.sqrt_pos.mpr (one_div_pos.mpr hL.temp_pos)
  have hz3R_pos : 0 < √(1 / TR) := Real.sqrt_pos.mpr (one_div_pos.mpr hR.temp_pos)
  have hz3_arith_ne : twoPointArith (√(1 / TL)) (√(1 / TR)) ≠ 0 := by
    rw [twoPointArith_apply]; linarith
  have hv_div_T (v T : ℝ) (hT : 0 < T) : v / T = (√(1 / T) * v) * √(1 / T) := by
    calc v / T = (1 / T) * v := by ring
      _ = (√(1 / T) * √(1 / T)) * v := by rw [sqrt_one_div_mul_sqrt_one_div hT]
      _ = (√(1 / T) * v) * √(1 / T) := by ring
  have h1_div_T (T : ℝ) (hT : 0 < T) : 1 / T = (√(1 / T)) ^ 2 := by
    rw [sq, sqrt_one_div_mul_sqrt_one_div hT]
  have h_eta0 : (speciesGibbs e0 cv r ρL TL (Fin.last s) - vL ^ 2 / 2) / TL -
      (speciesGibbs e0 cv r ρR TR (Fin.last s) - vR ^ 2 / 2) / TR =
      twoPointJump (speciesGibbs e0 cv r ρL TL (Fin.last s) / TL)
        (speciesGibbs e0 cv r ρR TR (Fin.last s) / TR) -
      twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR) *
        twoPointJump (√(1 / TL) * vL) (√(1 / TR) * vR) := by
    have hL_sq : vL ^ 2 / 2 / TL = (1 / 2 : ℝ) * (√(1 / TL) * vL) ^ 2 := by
      rw [mul_pow, ← h1_div_T TL hL.temp_pos]; ring
    have hR_sq : vR ^ 2 / 2 / TR = (1 / 2 : ℝ) * (√(1 / TR) * vR) ^ 2 := by
      rw [mul_pow, ← h1_div_T TR hR.temp_pos]; ring
    simp only [twoPointJump_apply, twoPointArith_apply]
    rw [sub_div, sub_div, hL_sq, hR_sq]; ring
  have h_eta1 : vL / TL - vR / TR =
      twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR) * twoPointJump (√(1 / TL)) (√(1 / TR)) +
      twoPointJump (√(1 / TL) * vL) (√(1 / TR) * vR) * twoPointArith (√(1 / TL)) (√(1 / TR)) := by
    rw [hv_div_T vL TL hL.temp_pos, hv_div_T vR TR hR.temp_pos, ← twoPointJump_apply,
      twoPointJump_mul]
  have h_eta2 : -(1 / TL) - -(1 / TR) =
      -(2 * twoPointArith (√(1 / TL)) (√(1 / TR)) * twoPointJump (√(1 / TL)) (√(1 / TR))) := by
    rw [← twoPointJump_sq, twoPointJump_apply, ← h1_div_T TL hL.temp_pos,
      ← h1_div_T TR hR.temp_pos]; ring
  have h_gibbs_sum : twoPointJump (speciesGibbs e0 cv r ρL TL (Fin.last s) / TL)
      (speciesGibbs e0 cv r ρR TR (Fin.last s) / TR) * msIrDensityFlux ρL vL TL ρR vR TR +
      (∑ k : Fin s, ((speciesGibbs e0 cv r ρL TL k.castSucc -
        speciesGibbs e0 cv r ρL TL (Fin.last s)) / TL -
        (speciesGibbs e0 cv r ρR TR k.castSucc -
          speciesGibbs e0 cv r ρR TR (Fin.last s)) / TR) *
          msIrSpeciesFlux ρL vL TL ρR vR TR k) =
      ∑ k : Fin (s + 1), twoPointJump (speciesGibbs e0 cv r ρL TL k / TL)
        (speciesGibbs e0 cv r ρR TR k / TR) *
        (Real.logMean (ρL k * √TL) (ρR k * √TR) *
          twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR)) := by
    rw [msIrDensityFlux_eq_sum_species_add_last, Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
    simp only [msIrSpeciesFlux_apply, twoPointJump_apply]
    have hcongr : (∑ x : Fin s, (speciesGibbs e0 cv r ρL TL (Fin.last s) / TL -
        speciesGibbs e0 cv r ρR TR (Fin.last s) / TR) *
        (Real.logMean (ρL x.castSucc * √TL) (ρR x.castSucc * √TR) *
          twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR))) +
        (∑ x : Fin s, ((speciesGibbs e0 cv r ρL TL x.castSucc -
          speciesGibbs e0 cv r ρL TL (Fin.last s)) / TL -
          (speciesGibbs e0 cv r ρR TR x.castSucc -
            speciesGibbs e0 cv r ρR TR (Fin.last s)) / TR) *
          (Real.logMean (ρL x.castSucc * √TL) (ρR x.castSucc * √TR) *
            twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR))) =
        ∑ x : Fin s, (speciesGibbs e0 cv r ρL TL x.castSucc / TL -
          speciesGibbs e0 cv r ρR TR x.castSucc / TR) *
          (Real.logMean (ρL x.castSucc * √TL) (ρR x.castSucc * √TR) *
            twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have h_gibbs_expand : (∑ k : Fin (s + 1), twoPointJump (speciesGibbs e0 cv r ρL TL k / TL)
      (speciesGibbs e0 cv r ρR TR k / TR) * (Real.logMean (ρL k * √TL) (ρR k * √TR) *
        twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR))) =
      2 * twoPointArith (√(1 / TL)) (√(1 / TR)) * twoPointJump (√(1 / TL)) (√(1 / TR)) *
        (∑ k : Fin (s + 1), (e0 k + (1 / (twoPointArith (√(1 / TL)) (√(1 / TR)) *
          Real.logMean (√(1 / TL)) (√(1 / TR)))) * (cv k + r k / 2)) *
            Real.logMean (ρL k * √TL) (ρR k * √TR) *
            twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR)) +
      ∑ k : Fin (s + 1), r k * twoPointJump (ρL k * √TL) (ρR k * √TR) *
        twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [twoPointJump_speciesGibbs_div_temp_eq_irJump e0 cv r hL hR k]
    have hz1L_pos : 0 < ρL k * √TL := mul_pos (hL.rho_pos k) (Real.sqrt_pos.mpr hL.temp_pos)
    have hz1R_pos : 0 < ρR k * √TR := mul_pos (hR.rho_pos k) (Real.sqrt_pos.mpr hR.temp_pos)
    have hz1_log_ne := Real.logMean_ne_zero hz1L_pos hz1R_pos
    field_simp [hz1_log_ne]
  have h_z3_f2 : twoPointArith (√(1 / TL)) (√(1 / TR)) * msIrMomentumFlux r ρL vL TL ρR vR TR =
      (∑ k : Fin (s + 1), r k * twoPointArith (ρL k * √TL) (ρR k * √TR)) +
        twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR) * msIrDensityFlux ρL vL TL ρR vR TR := by
    rw [msIrMomentumFlux_apply, msIrPressureTerm_apply, mul_add,
      mul_div_cancel₀ _ hz3_arith_ne, ← mul_assoc, mul_div_cancel₀ _ hz3_arith_ne]
  have h_z2_cancel : twoPointJump (√(1 / TL) * vL) (√(1 / TR) * vR) *
      twoPointArith (√(1 / TL)) (√(1 / TR)) * msIrMomentumFlux r ρL vL TL ρR vR TR -
      twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR) *
        twoPointJump (√(1 / TL) * vL) (√(1 / TR) * vR) * msIrDensityFlux ρL vL TL ρR vR TR =
      ∑ k : Fin (s + 1), r k * twoPointArith (ρL k * √TL) (ρR k * √TR) *
        twoPointJump (√(1 / TL) * vL) (√(1 / TR) * vR) := by
    rw [← Finset.sum_mul, mul_assoc (twoPointJump _ _), h_z3_f2]; ring
  have h_2z3_f3 : 2 * twoPointArith (√(1 / TL)) (√(1 / TR)) *
      msIrEnergyFlux e0 cv r ρL vL TL ρR vR TR =
      2 * twoPointArith (√(1 / TL)) (√(1 / TR)) *
        (∑ k : Fin (s + 1), (e0 k + (1 / (twoPointArith (√(1 / TL)) (√(1 / TR)) *
          Real.logMean (√(1 / TL)) (√(1 / TR)))) * (cv k + r k / 2)) *
            Real.logMean (ρL k * √TL) (ρR k * √TR) *
            twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR)) +
      twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR) * msIrMomentumFlux r ρL vL TL ρR vR TR := by
    rw [msIrEnergyFlux_apply, mul_add, ← mul_assoc,
      mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hz3_arith_ne)]
  have h_z3_cancel : 2 * twoPointArith (√(1 / TL)) (√(1 / TR)) *
      twoPointJump (√(1 / TL)) (√(1 / TR)) *
      (∑ k : Fin (s + 1), (e0 k + (1 / (twoPointArith (√(1 / TL)) (√(1 / TR)) *
        Real.logMean (√(1 / TL)) (√(1 / TR)))) * (cv k + r k / 2)) *
          Real.logMean (ρL k * √TL) (ρR k * √TR) *
          twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR)) +
      twoPointArith (√(1 / TL) * vL) (√(1 / TR) * vR) *
        twoPointJump (√(1 / TL)) (√(1 / TR)) * msIrMomentumFlux r ρL vL TL ρR vR TR -
      2 * twoPointArith (√(1 / TL)) (√(1 / TR)) *
        twoPointJump (√(1 / TL)) (√(1 / TR)) * msIrEnergyFlux e0 cv r ρL vL TL ρR vR TR = 0 := by
    have hmul := congr_arg (fun x ↦ twoPointJump (√(1 / TL)) (√(1 / TR)) * x) h_2z3_f3
    linarith [hmul]
  rw [h_eta0, h_eta1, h_eta2]
  linarith [h_gibbs_sum, h_gibbs_expand, h_z2_cancel, h_z3_cancel]

/-- **Entropy conservation of $\mathbf{f}^{\text{MS}_{\text{EC}}}$ (`introduction.tex:86-110`)**:
`msIrFlux` satisfies the Tadmor shuffle condition on all admissible primitive states. -/
theorem satisfiesTadmorShuffle_msIrFlux {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    {ρL ρR : Fin (s + 1) → ℝ} {vL TL vR TR : ℝ}
    (hL : IsAdmissiblePrimitiveState ρL TL) (hR : IsAdmissiblePrimitiveState ρR TR) :
    SatisfiesTadmorShuffle e0 cv r ρL vL TL ρR vR TR (msIrFlux e0 cv r ρL vL TL ρR vR TR) := by
  rw [satisfiesTadmorShuffle_iff_tadmorShuffleResidual_eq_zero]
  exact tadmorShuffleResidual_msIrFlux_eq_zero e0 cv r hL hR

/-! #### Failure of Jameson KEP for $\mathbf{f}^{\text{MS}_{\text{EC}}}$ and Remark 1 -/

/-- At uniform species density $\rho_L = \rho_R = \rho$ and positive temperatures $T_L, T_R > 0$,
the Ismail-Roe pressure term equals $(\rho r) \sqrt{T_L} \sqrt{T_R}$. -/
theorem msIrPressureTerm_uniform_rho_eq {s : ℕ} (r ρ : Fin (s + 1) → ℝ) {TL TR : ℝ}
    (hTL : 0 < TL) (hTR : 0 < TR) :
    msIrPressureTerm r ρ TL ρ TR = mixtureGasDensity r ρ * (√TL * √TR) := by
  rw [msIrPressureTerm_apply, mixtureGasDensity_apply]
  have hsqrtL : 0 < √TL := Real.sqrt_pos.mpr hTL
  have hsqrtR : 0 < √TR := Real.sqrt_pos.mpr hTR
  have hL_ne : √TL ≠ 0 := ne_of_gt hsqrtL
  have hR_ne : √TR ≠ 0 := ne_of_gt hsqrtR
  have hsum_ne : √TL + √TR ≠ 0 := ne_of_gt (add_pos hsqrtL hsqrtR)
  have hnum : (∑ k : Fin (s + 1), r k * twoPointArith (ρ k * √TL) (ρ k * √TR)) =
      (∑ k : Fin (s + 1), ρ k * r k) * ((√TL + √TR) / 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [twoPointArith_apply]; ring
  have hden : twoPointArith (√(1 / TL)) (√(1 / TR)) = (√TL + √TR) / (2 * (√TL * √TR)) := by
    rw [twoPointArith_apply, one_div, one_div, Real.sqrt_inv, Real.sqrt_inv]
    field_simp [hL_ne, hR_ne]; ring
  rw [hnum, hden]; field_simp [hL_ne, hR_ne, hsum_ne]

/-- At uniform species density $\rho_L = \rho_R = \rho$ and $T_L, T_R > 0$, the Ismail-Roe
pressure term differs from $\overline{P}$ by $-(\rho r)(\sqrt{T_L} - \sqrt{T_R})^2 / 2$. -/
theorem msIrPressureTerm_uniform_rho_sub_arithPressure {s : ℕ} (r ρ : Fin (s + 1) → ℝ)
    {TL TR : ℝ} (hTL : 0 < TL) (hTR : 0 < TR) :
    msIrPressureTerm r ρ TL ρ TR - twoPointArith (pressure r ρ TL) (pressure r ρ TR) =
      -(mixtureGasDensity r ρ * (√TL - √TR) ^ 2 / 2) := by
  rw [msIrPressureTerm_uniform_rho_eq r ρ hTL hTR, twoPointArith_apply,
    pressure_eq_mixtureGasDensity_mul_temp r ρ TL,
    pressure_eq_mixtureGasDensity_mul_temp r ρ TR]
  have hsqL : (√TL) ^ 2 = TL := Real.sq_sqrt hTL.le
  have hsqR : (√TR) ^ 2 = TR := Real.sq_sqrt hTR.le
  calc mixtureGasDensity r ρ * (√TL * √TR) -
        (mixtureGasDensity r ρ * TL + mixtureGasDensity r ρ * TR) / 2
      = mixtureGasDensity r ρ * (√TL * √TR) -
          (mixtureGasDensity r ρ * (√TL) ^ 2 + mixtureGasDensity r ρ * (√TR) ^ 2) / 2 := by
        rw [hsqL, hsqR]
    _ = -(mixtureGasDensity r ρ * (√TL - √TR) ^ 2 / 2) := by ring

/-- At rest ($v_L = v_R = 0$) with uniform density $\rho_L = \rho_R = \rho$, $\rho r \ne 0$, and
$T_L \ne T_R$ ($T_L, T_R > 0$), `msIrFlux` violates Jameson's KEP condition
(`introduction.tex:110-112`). -/
theorem not_satisfiesJamesonKEP_msIrFlux_of_uniform_rho {s : ℕ}
    (e0 cv r ρ : Fin (s + 1) → ℝ) {TL TR : ℝ}
    (hTL : 0 < TL) (hTR : 0 < TR) (hT_ne : TL ≠ TR) (hrho : mixtureGasDensity r ρ ≠ 0) :
    ¬ SatisfiesJamesonKEP r ρ 0 TL ρ 0 TR (msIrFlux e0 cv r ρ 0 TL ρ 0 TR) := by
  rw [satisfiesJamesonKEP_iff, msIrFlux_zero, msIrFlux_one, msIrMomentumFlux_apply]
  have hdens : msIrDensityFlux ρ 0 TL ρ 0 TR = 0 := by
    simp [msIrDensityFlux_apply, twoPointArith_apply]
  have hv0 : twoPointArith (0 : ℝ) 0 = 0 := by simp [twoPointArith_apply]
  rw [hdens, hv0, mul_zero, zero_mul, add_zero, zero_add]
  intro hEq
  have hsub := msIrPressureTerm_uniform_rho_sub_arithPressure r ρ hTL hTR
  rw [hEq, sub_self] at hsub
  have hsqrt_ne : √TL - √TR ≠ 0 := fun hzero ↦ hT_ne (by
    have hsq : (√TL) ^ 2 = (√TR) ^ 2 := by rw [sub_eq_zero.mp hzero]
    rwa [Real.sq_sqrt hTL.le, Real.sq_sqrt hTR.le] at hsq)
  have hmul_ne : -(mixtureGasDensity r ρ * (√TL - √TR) ^ 2 / 2) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hrho (pow_ne_zero 2 hsqrt_ne)) two_ne_zero)
  exact hmul_ne hsub.symm

/-- Concrete admissible multi-species state pair witnessing that `msIrFlux` violates
`SatisfiesJamesonKEP` (`introduction.tex:110-112`). -/
theorem not_satisfiesJamesonKEP_msIrFlux_witness {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (hr : ∀ k : Fin (s + 1), 0 < r k) :
    ∃ (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ),
      IsAdmissiblePrimitiveState ρL TL ∧ IsAdmissiblePrimitiveState ρR TR ∧
      ¬ SatisfiesJamesonKEP r ρL vL TL ρR vR TR (msIrFlux e0 cv r ρL vL TL ρR vR TR) := by
  refine ⟨fun _ ↦ 1, 0, 1, fun _ ↦ 1, 0, 4, ?_, ?_, ?_⟩
  · exact (isAdmissiblePrimitiveState_iff _ _).mpr ⟨fun _ ↦ zero_lt_one, zero_lt_one⟩
  · exact (isAdmissiblePrimitiveState_iff _ _).mpr ⟨fun _ ↦ zero_lt_one, by norm_num⟩
  · apply not_satisfiesJamesonKEP_msIrFlux_of_uniform_rho e0 cv r (fun _ ↦ 1)
      zero_lt_one (by norm_num) (by norm_num)
    have hpos : 0 < mixtureGasDensity r (fun _ ↦ 1) := by
      rw [mixtureGasDensity_apply]
      exact Finset.sum_pos (fun k _ ↦ by simpa using hr k) Finset.univ_nonempty
    exact ne_of_gt hpos

/-- **Remark 1 (`introduction.tex:45-47`)**:
The current entropy-conserving multi-species two-point fluxes in the literature
($\mathbf{f}^{\text{MS}_{\text{CH}}}$ and $\mathbf{f}^{\text{MS}_{\text{EC}}}$) are consistent,
symmetric, and satisfy the Tadmor shuffle entropy conservation condition on all admissible
primitive states, yet neither preserves kinetic energy in the Jameson sense on all admissible
states. -/
theorem remark_one_current_ec_fluxes_not_kep {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (hr : ∀ k : Fin (s + 1), 0 < r k) :
    IsConsistentFlux (admissiblePrimitiveStateSet s)
      (fun q ↦ eulerPhysicalFlux e0 cv r q.1 q.2.1 q.2.2)
      (fun qL qR ↦ msChFlux e0 cv r qL.1 qL.2.1 qL.2.2 qR.1 qR.2.1 qR.2.2) ∧
    IsSymmetricFlux (admissiblePrimitiveStateSet s)
      (fun qL qR ↦ msChFlux e0 cv r qL.1 qL.2.1 qL.2.2 qR.1 qR.2.1 qR.2.2) ∧
    (∀ (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ),
      IsAdmissiblePrimitiveState ρL TL → IsAdmissiblePrimitiveState ρR TR →
      SatisfiesTadmorShuffle e0 cv r ρL vL TL ρR vR TR (msChFlux e0 cv r ρL vL TL ρR vR TR)) ∧
    (∃ (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ),
      IsAdmissiblePrimitiveState ρL TL ∧ IsAdmissiblePrimitiveState ρR TR ∧
      ¬ SatisfiesJamesonKEP r ρL vL TL ρR vR TR (msChFlux e0 cv r ρL vL TL ρR vR TR)) ∧
    IsConsistentFlux (admissiblePrimitiveStateSet s)
      (fun q ↦ eulerPhysicalFlux e0 cv r q.1 q.2.1 q.2.2)
      (fun qL qR ↦ msIrFlux e0 cv r qL.1 qL.2.1 qL.2.2 qR.1 qR.2.1 qR.2.2) ∧
    IsSymmetricFlux (admissiblePrimitiveStateSet s)
      (fun qL qR ↦ msIrFlux e0 cv r qL.1 qL.2.1 qL.2.2 qR.1 qR.2.1 qR.2.2) ∧
    (∀ (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ),
      IsAdmissiblePrimitiveState ρL TL → IsAdmissiblePrimitiveState ρR TR →
      SatisfiesTadmorShuffle e0 cv r ρL vL TL ρR vR TR (msIrFlux e0 cv r ρL vL TL ρR vR TR)) ∧
    (∃ (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ),
      IsAdmissiblePrimitiveState ρL TL ∧ IsAdmissiblePrimitiveState ρR TR ∧
      ¬ SatisfiesJamesonKEP r ρL vL TL ρR vR TR (msIrFlux e0 cv r ρL vL TL ρR vR TR)) :=
  ⟨isConsistentFlux_msChFlux e0 cv r, isSymmetricFlux_msChFlux e0 cv r,
    fun _ _ _ _ _ _ hL hR ↦ satisfiesTadmorShuffle_msChFlux e0 cv r hL hR,
    not_satisfiesJamesonKEP_msChFlux_witness e0 cv r hr,
    isConsistentFlux_msIrFlux e0 cv r, isSymmetricFlux_msIrFlux e0 cv r,
    fun _ _ _ _ _ _ hL hR ↦ satisfiesTadmorShuffle_msIrFlux e0 cv r hL hR,
    not_satisfiesJamesonKEP_msIrFlux_witness e0 cv r hr⟩

end Papers.arxiv_2609_13503
