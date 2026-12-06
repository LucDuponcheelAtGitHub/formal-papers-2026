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

public import PaperLib.Analysis.SpecialFunctions.LogarithmicMean
public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Multi-Species Compressible Euler Equations, Thermodynamics, and Tadmor Jump Expansions

This module formalizes the governing multi-species compressible Euler system, ideal and
calorically perfect gas thermodynamic relations, entropy variables, entropy potential function,
and two-point jump/averaging identities from Section 1 (`introduction.tex`) and the opening
Tadmor shuffle jump-variable expansion of Section 2 (`flux-derivation.tex`) of Srinivasan and
Nadarajah (`arXiv:2609.13503v1`).

## Main declarations

* `twoPointJump`, `twoPointArith`, `twoPointProd`: two-point jump `[a] = aL - aR`, arithmetic
  mean `(aL + aR) / 2`, and product `aL * aR`, together with product/square/inverse/logarithmic-mean
  jump identities (`twoPointJump_mul`, `twoPointJump_sq`, `twoPointJump_half_sq_mul`,
  `twoPointJump_inv`, `twoPointJump_log_eq_div_logMean`).
* `msVec`: constructor packing total density, momentum, total energy, and the first `s` species
  components into the canonical state/flux carrier `Fin (s + 3) → ℝ` for `Ns = s + 1` species.
* `speciesGasConst`, `mixtureDensity`, `mixtureGasDensity`, `pressure`, `partialPressure`,
  `speciesInternalEnergy`, `mixtureInternalEnergyDensity`, `totalEnergyDensity`,
  `speciesEnthalpy`, `speciesCp`, `massFraction`, `mixtureCp`, `mixtureCv`, `specificHeatRatio`,
  `speciesEntropy`, `mixtureEntropyDensity`, `speciesGibbs`: multi-species ideal and calorically
  perfect gas thermodynamic quantities (`introduction.tex:4-26`).
* `conservativeState`, `eulerPhysicalFlux`, `entropyVar`, `entropyPotential`: multi-species Euler
  conservative state vector, physical flux vector, entropy variable vector, and entropy potential
  (`introduction.tex:4-8`, `introduction.tex:34-43`).
* `entropyVar_dotProduct_eulerPhysicalFlux`, `fluxPotential_eulerPhysicalFlux`: compatibility of
  the entropy variables and physical flux with the Tadmor entropy potential.
* `tadmorShuffleResidual`, `tadmorShuffleResidual_eq_chJump_expansion`: exact expansion of the
  Tadmor shuffle residual `[\bm{\eta}]^T \mathbf{f}^* - [\mathcal{F}]` in the Chandrashekar jump
  variables `z = (\rho_1, \dots, \rho_{N_s}, v, 1/T)` (`flux-derivation.tex:12-18`).

## Source correspondence

* `introduction.tex`:
  - `introduction.tex:4-8`: `conservativeState`, `eulerPhysicalFlux`, `mixtureDensity`,
    `totalEnergyDensity`.
  - `introduction.tex:10-12`: `speciesGasConst`, `pressure`, `mixtureGasDensity`.
  - `introduction.tex:14-16`: `partialPressure`,
    `speciesInternalEnergy`, `mixtureInternalEnergyDensity`,
    `sum_partialPressure_eq_pressure`.
  - `introduction.tex:20-26`: `speciesEnthalpy`, `speciesCp`, `massFraction`,
    `sum_massFraction_eq_one`, `mixtureCp`, `mixtureCv`, `specificHeatRatio`,
    `speciesEntropy`, `mixtureEntropyDensity`, `speciesGibbs`.
  - `introduction.tex:29-43`: `entropyVar`, `entropyPotential`,
    `entropyVar_dotProduct_eulerPhysicalFlux`, `fluxPotential_eulerPhysicalFlux`,
    `tadmorShuffleResidual`.
  - `introduction.tex:51-55`: `chJumpRho`, `chJumpVel`, `chJumpInvTemp`.
* `flux-derivation.tex`:
  - `flux-derivation.tex:12-18`: `tadmorShuffleResidual_eq_chJump_expansion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_13503

open Real NumericalAnalysis.SummationByParts

/-! ### Two-Point Jump, Arithmetic Mean, Product, and Logarithmic Mean Identities -/

/-- The two-point jump `[a] = aL - aR` across left and right states `(aL, aR)`. -/
def twoPointJump (aL aR : ℝ) : ℝ :=
  aL - aR

theorem twoPointJump_def (aL aR : ℝ) :
    twoPointJump aL aR = aL - aR := by rfl

@[simp, grind =]
theorem twoPointJump_apply (aL aR : ℝ) :
    twoPointJump aL aR = aL - aR := by rfl

theorem twoPointJump_self (a : ℝ) :
    twoPointJump a a = 0 := by simp [twoPointJump_apply]

theorem twoPointJump_swap (aL aR : ℝ) :
    twoPointJump aR aL = -twoPointJump aL aR := by
  simp [twoPointJump_apply]

/-- The two-point arithmetic mean `\bar{a} = (aL + aR) / 2` across left and right states. -/
noncomputable def twoPointArith (aL aR : ℝ) : ℝ :=
  (aL + aR) / 2

theorem twoPointArith_def (aL aR : ℝ) :
    twoPointArith aL aR = (aL + aR) / 2 := by rfl

@[simp, grind =]
theorem twoPointArith_apply (aL aR : ℝ) :
    twoPointArith aL aR = (aL + aR) / 2 := by rfl

theorem twoPointArith_self (a : ℝ) :
    twoPointArith a a = a := by
  rw [twoPointArith_apply]
  ring

theorem twoPointArith_comm (aL aR : ℝ) :
    twoPointArith aL aR = twoPointArith aR aL := by
  rw [twoPointArith_apply, twoPointArith_apply, add_comm]

/-- The two-point product `a^\times = aL * aR` across left and right states. -/
def twoPointProd (aL aR : ℝ) : ℝ :=
  aL * aR

theorem twoPointProd_def (aL aR : ℝ) :
    twoPointProd aL aR = aL * aR := by rfl

@[simp, grind =]
theorem twoPointProd_apply (aL aR : ℝ) :
    twoPointProd aL aR = aL * aR := by rfl

theorem twoPointProd_self (a : ℝ) :
    twoPointProd a a = a ^ 2 := by
  rw [twoPointProd_apply, sq]

theorem twoPointProd_comm (aL aR : ℝ) :
    twoPointProd aL aR = twoPointProd aR aL :=
  mul_comm aL aR

/-- Two-point discrete Leibniz product rule `[a b] = \bar{a} [b] + [a] \bar{b}`. -/
theorem twoPointJump_mul (aL aR bL bR : ℝ) :
    twoPointJump (aL * bL) (aR * bR) =
      twoPointArith aL aR * twoPointJump bL bR +
        twoPointJump aL aR * twoPointArith bL bR := by
  simp only [twoPointJump_apply, twoPointArith_apply]
  ring

/-- Two-point jump of a square `[a^2] = 2 \bar{a} [a]`. -/
theorem twoPointJump_sq (aL aR : ℝ) :
    twoPointJump (aL ^ 2) (aR ^ 2) = 2 * twoPointArith aL aR * twoPointJump aL aR := by
  simp only [twoPointJump_apply, twoPointArith_apply]
  ring

/-- Two-point jump of kinetic-energy-type product `[(1/2) v^2 z] = (1/2) \overline{v^2} [z] +
\bar{v} \bar{z} [v]`. -/
theorem twoPointJump_half_sq_mul (vL vR zL zR : ℝ) :
    twoPointJump ((1 / 2 : ℝ) * vL ^ 2 * zL) ((1 / 2 : ℝ) * vR ^ 2 * zR) =
      (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2) * twoPointJump zL zR +
        twoPointArith vL vR * twoPointArith zL zR * twoPointJump vL vR := by
  simp only [twoPointJump_apply, twoPointArith_apply]
  ring

/-- Two-point jump of an inverse `[1/T] = -(T_L - T_R) / (T_L T_R)`. -/
theorem twoPointJump_inv {TL TR : ℝ} (hTL : TL ≠ 0) (hTR : TR ≠ 0) :
    twoPointJump (1 / TL) (1 / TR) = -twoPointJump TL TR / twoPointProd TL TR := by
  simp only [twoPointJump_apply, twoPointProd_apply]
  field_simp
  ring

/-- Two-point arithmetic mean of an inverse `\overline{1/T} = (T_L + T_R) / (2 T_L T_R)`. -/
theorem twoPointArith_inv {TL TR : ℝ} (hTL : TL ≠ 0) (hTR : TR ≠ 0) :
    twoPointArith (1 / TL) (1 / TR) = (TL + TR) / (2 * (TL * TR)) := by
  simp only [twoPointArith_apply]
  field_simp
  ring

/-- Kinetic-energy velocity mean identity `(\bar{v})^2 - (1/2) \overline{v^2} = (1/2) v_L v_R`. -/
theorem twoPointArith_sq_sub_half_sq (vL vR : ℝ) :
    (twoPointArith vL vR) ^ 2 - (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2) =
      (1 / 2 : ℝ) * twoPointProd vL vR := by
  simp only [twoPointArith_apply, twoPointProd_apply]
  ring

/-- Fundamental logarithmic-mean jump identity `[\ln a] = [a] / a^{\ln}` for positive states. -/
theorem twoPointJump_log_eq_div_logMean {aL aR : ℝ} (haL : 0 < aL) (haR : 0 < aR) :
    twoPointJump (Real.log aL) (Real.log aR) = twoPointJump aL aR / Real.logMean aL aR := by
  have hne : Real.logMean aL aR ≠ 0 := Real.logMean_ne_zero haL haR
  rw [twoPointJump_apply, twoPointJump_apply, eq_div_iff hne]
  exact Real.sub_log_mul_logMean haL haR

/-- Jump of `\ln(1/T)` equals `-\ln T_L + \ln T_R = [1/T] / (1/T)^{\ln}` for positive
temperatures. -/
theorem neg_twoPointJump_log_eq_div_logMean_inv {TL TR : ℝ} (hTL : 0 < TL) (hTR : 0 < TR) :
    -twoPointJump (Real.log TL) (Real.log TR) =
      twoPointJump (1 / TL) (1 / TR) / Real.logMean (1 / TL) (1 / TR) := by
  have h1 : 0 < 1 / TL := one_div_pos.mpr hTL
  have h2 : 0 < 1 / TR := one_div_pos.mpr hTR
  rw [← twoPointJump_log_eq_div_logMean h1 h2]
  simp only [twoPointJump_apply, one_div, Real.log_inv]
  ring

/-! ### Multi-Species State and Flux Vector Packing on `Fin (s + 3) → ℝ` -/

/-- Packs the mixture mass component `c1`, momentum component `c2`, total energy component `c3`,
and the first `s` species components `c4 : Fin s → ℝ` (for `Ns = s + 1` species) into a vector in
`Fin (s + 3) → ℝ`. -/
def msVec {s : ℕ} (c1 c2 c3 : ℝ) (c4 : Fin s → ℝ) : Fin (s + 3) → ℝ :=
  Fin.cons c1 (Fin.cons c2 (Fin.cons c3 c4))

theorem msVec_def {s : ℕ} (c1 c2 c3 : ℝ) (c4 : Fin s → ℝ) :
    msVec c1 c2 c3 c4 = Fin.cons c1 (Fin.cons c2 (Fin.cons c3 c4)) := by rfl

@[simp, grind =]
theorem msVec_zero {s : ℕ} (c1 c2 c3 : ℝ) (c4 : Fin s → ℝ) :
    msVec c1 c2 c3 c4 0 = c1 := by rfl

@[simp, grind =]
theorem msVec_one {s : ℕ} (c1 c2 c3 : ℝ) (c4 : Fin s → ℝ) :
    msVec c1 c2 c3 c4 1 = c2 := by rfl

@[simp, grind =]
theorem msVec_two {s : ℕ} (c1 c2 c3 : ℝ) (c4 : Fin s → ℝ) :
    msVec c1 c2 c3 c4 2 = c3 := by rfl

@[simp, grind =]
theorem msVec_species {s : ℕ} (c1 c2 c3 : ℝ) (c4 : Fin s → ℝ) (k : Fin s) :
    msVec c1 c2 c3 c4 k.succ.succ.succ = c4 k := by rfl

@[simp]
theorem msVec_sub {s : ℕ} (a1 a2 a3 : ℝ) (a4 : Fin s → ℝ)
    (b1 b2 b3 : ℝ) (b4 : Fin s → ℝ) :
    msVec a1 a2 a3 a4 - msVec b1 b2 b3 b4 =
      msVec (a1 - b1) (a2 - b2) (a3 - b3) (fun k ↦ a4 k - b4 k) := by
  ext i
  refine Fin.cases ?_ (fun i₁ ↦ Fin.cases ?_ (fun i₂ ↦ Fin.cases ?_ (fun k ↦ ?_) i₂) i₁) i
  · rfl
  · rfl
  · rfl
  · rfl

/-- Dot product of an `msVec` on the left with an arbitrary vector `f : Fin (s + 3) → ℝ`. -/
theorem msVec_dotProduct_left {s : ℕ} (a1 a2 a3 : ℝ) (a4 : Fin s → ℝ)
    (f : Fin (s + 3) → ℝ) :
    msVec a1 a2 a3 a4 ⬝ᵥ f =
      a1 * f 0 + a2 * f 1 + a3 * f 2 + ∑ k : Fin s, a4 k * f k.succ.succ.succ := by
  unfold dotProduct
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [msVec_zero, msVec_species]
  change a1 * f 0 + (a2 * f 1 + (a3 * f 2 + ∑ k : Fin s, a4 k * f k.succ.succ.succ)) = _
  ring

/-- Dot product of two packed multi-species vectors `msVec`. -/
@[simp]
theorem msVec_dotProduct {s : ℕ} (a1 a2 a3 : ℝ) (a4 : Fin s → ℝ)
    (b1 b2 b3 : ℝ) (b4 : Fin s → ℝ) :
    msVec a1 a2 a3 a4 ⬝ᵥ msVec b1 b2 b3 b4 =
      a1 * b1 + a2 * b2 + a3 * b3 + ∑ k : Fin s, a4 k * b4 k := by
  rw [msVec_dotProduct_left, msVec_zero, msVec_one, msVec_two]
  simp only [msVec_species]

/-- Extensionality characterization for `Fin (s + 3) → ℝ` vectors via their four logical blocks. -/
theorem msVec_eq_iff {s : ℕ} {a1 a2 a3 : ℝ} {a4 : Fin s → ℝ}
    {b1 b2 b3 : ℝ} {b4 : Fin s → ℝ} :
    msVec a1 a2 a3 a4 = msVec b1 b2 b3 b4 ↔
      a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ ∀ k : Fin s, a4 k = b4 k := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, fun k ↦ ?_⟩
    · simpa using congr_fun h 0
    · simpa using congr_fun h 1
    · simpa using congr_fun h 2
    · simpa using congr_fun h k.succ.succ.succ
  · rintro ⟨rfl, rfl, rfl, h4⟩
    ext i
    refine Fin.cases rfl (fun i₁ ↦ Fin.cases rfl (fun i₂ ↦ Fin.cases rfl (fun k ↦ h4 k) i₂) i₁) i

/-! ### Multi-Species Ideal and Calorically Perfect Gas Thermodynamics (`introduction.tex:4-43`) -/

/-- A primitive multi-species state `(ρ, v, T)` with `Ns = s + 1` species is physically admissible
if every species density `ρ k` and the temperature `T` are strictly positive. -/
def IsAdmissiblePrimitiveState {s : ℕ} (ρ : Fin (s + 1) → ℝ) (T : ℝ) : Prop :=
  (∀ k : Fin (s + 1), 0 < ρ k) ∧ 0 < T

theorem isAdmissiblePrimitiveState_def {s : ℕ} (ρ : Fin (s + 1) → ℝ) (T : ℝ) :
    IsAdmissiblePrimitiveState ρ T = ((∀ k : Fin (s + 1), 0 < ρ k) ∧ 0 < T) := by rfl

@[simp, grind =]
theorem isAdmissiblePrimitiveState_iff {s : ℕ} (ρ : Fin (s + 1) → ℝ) (T : ℝ) :
    IsAdmissiblePrimitiveState ρ T ↔ (∀ k : Fin (s + 1), 0 < ρ k) ∧ 0 < T := by rfl

theorem IsAdmissiblePrimitiveState.rho_pos {s : ℕ} {ρ : Fin (s + 1) → ℝ} {T : ℝ}
    (h : IsAdmissiblePrimitiveState ρ T) (k : Fin (s + 1)) : 0 < ρ k :=
  h.1 k

theorem IsAdmissiblePrimitiveState.temp_pos {s : ℕ} {ρ : Fin (s + 1) → ℝ} {T : ℝ}
    (h : IsAdmissiblePrimitiveState ρ T) : 0 < T :=
  h.2

/-- Specific gas constant `r_k = R / m_k` of species `k` from the universal gas constant `R` and
species molar mass `m_k` (`introduction.tex:11`). -/
noncomputable def speciesGasConst {s : ℕ} (R : ℝ) (m : Fin (s + 1) → ℝ)
    (k : Fin (s + 1)) : ℝ :=
  R / m k

theorem speciesGasConst_def {s : ℕ} (R : ℝ) (m : Fin (s + 1) → ℝ) (k : Fin (s + 1)) :
    speciesGasConst R m k = R / m k := by rfl

@[simp, grind =]
theorem speciesGasConst_apply {s : ℕ} (R : ℝ) (m : Fin (s + 1) → ℝ) (k : Fin (s + 1)) :
    speciesGasConst R m k = R / m k := by rfl

/-- Total mixture density `\rho = \sum_{k=1}^{N_s} \rho_k` (`introduction.tex:9`). -/
def mixtureDensity {s : ℕ} (ρ : Fin (s + 1) → ℝ) : ℝ :=
  ∑ k : Fin (s + 1), ρ k

theorem mixtureDensity_def {s : ℕ} (ρ : Fin (s + 1) → ℝ) :
    mixtureDensity ρ = ∑ k : Fin (s + 1), ρ k := by rfl

@[simp, grind =]
theorem mixtureDensity_apply {s : ℕ} (ρ : Fin (s + 1) → ℝ) :
    mixtureDensity ρ = ∑ k : Fin (s + 1), ρ k := by rfl

/-- For an admissible multi-species state, the mixture density `\rho` is strictly positive. -/
theorem IsAdmissiblePrimitiveState.mixtureDensity_pos {s : ℕ} {ρ : Fin (s + 1) → ℝ} {T : ℝ}
    (h : IsAdmissiblePrimitiveState ρ T) : 0 < mixtureDensity ρ := by
  rw [mixtureDensity_apply]
  exact Finset.sum_pos (fun k _ ↦ h.rho_pos k) Finset.univ_nonempty

/-- Gas-constant-weighted mixture density `\rho r = \sum_{k=1}^{N_s} \rho_k r_k`
(`introduction.tex:11`, `introduction.tex:81`). -/
def mixtureGasDensity {s : ℕ} (r ρ : Fin (s + 1) → ℝ) : ℝ :=
  ∑ k : Fin (s + 1), ρ k * r k

theorem mixtureGasDensity_def {s : ℕ} (r ρ : Fin (s + 1) → ℝ) :
    mixtureGasDensity r ρ = ∑ k : Fin (s + 1), ρ k * r k := by rfl

@[simp, grind =]
theorem mixtureGasDensity_apply {s : ℕ} (r ρ : Fin (s + 1) → ℝ) :
    mixtureGasDensity r ρ = ∑ k : Fin (s + 1), ρ k * r k := by rfl

/-- Ideal-gas mixture pressure `P = \sum_{k=1}^{N_s} \rho_k r_k T` (`introduction.tex:11`). -/
def pressure {s : ℕ} (r ρ : Fin (s + 1) → ℝ) (T : ℝ) : ℝ :=
  ∑ k : Fin (s + 1), ρ k * r k * T

theorem pressure_def {s : ℕ} (r ρ : Fin (s + 1) → ℝ) (T : ℝ) :
    pressure r ρ T = ∑ k : Fin (s + 1), ρ k * r k * T := by rfl

@[simp, grind =]
theorem pressure_apply {s : ℕ} (r ρ : Fin (s + 1) → ℝ) (T : ℝ) :
    pressure r ρ T = ∑ k : Fin (s + 1), ρ k * r k * T := by rfl

/-- Ideal-gas mixture pressure factors as `P = (\rho r) T`. -/
theorem pressure_eq_mixtureGasDensity_mul_temp {s : ℕ} (r ρ : Fin (s + 1) → ℝ) (T : ℝ) :
    pressure r ρ T = mixtureGasDensity r ρ * T := by
  rw [pressure_apply, mixtureGasDensity_apply, Finset.sum_mul]

/-- Polytropic partial pressure `P_k = \rho_k e_k (\gamma_k - 1)` of species `k`
(`introduction.tex:15`). -/
def partialPressure {s : ℕ} (γ e ρ : Fin (s + 1) → ℝ) (k : Fin (s + 1)) : ℝ :=
  ρ k * e k * (γ k - 1)

theorem partialPressure_def {s : ℕ} (γ e ρ : Fin (s + 1) → ℝ) (k : Fin (s + 1)) :
    partialPressure γ e ρ k = ρ k * e k * (γ k - 1) := by rfl

@[simp, grind =]
theorem partialPressure_apply {s : ℕ} (γ e ρ : Fin (s + 1) → ℝ) (k : Fin (s + 1)) :
    partialPressure γ e ρ k = ρ k * e k * (γ k - 1) := by rfl

/-- Species specific internal energy `e_k(T) = e_{0,k} + c_{v,k} T` for a calorically perfect gas
(`introduction.tex:15`, `introduction.tex:64`). -/
def speciesInternalEnergy {s : ℕ} (e0 cv : Fin (s + 1) → ℝ) (T : ℝ)
    (k : Fin (s + 1)) : ℝ :=
  e0 k + cv k * T

theorem speciesInternalEnergy_def {s : ℕ} (e0 cv : Fin (s + 1) → ℝ) (T : ℝ)
    (k : Fin (s + 1)) :
    speciesInternalEnergy e0 cv T k = e0 k + cv k * T := by rfl

@[simp, grind =]
theorem speciesInternalEnergy_apply {s : ℕ} (e0 cv : Fin (s + 1) → ℝ) (T : ℝ)
    (k : Fin (s + 1)) :
    speciesInternalEnergy e0 cv T k = e0 k + cv k * T := by rfl

/-- When reference energy `e_{0,k} = 0`, `speciesInternalEnergy` reduces to `e_k = c_{v,k} T`
(`introduction.tex:15`). -/
theorem speciesInternalEnergy_zero_ref {s : ℕ} (cv : Fin (s + 1) → ℝ) (T : ℝ)
    (k : Fin (s + 1)) :
    speciesInternalEnergy 0 cv T k = cv k * T := by
  simp [speciesInternalEnergy_apply]

/-- Dalton's law for polytropic ideal gases: when `e_k = c_{v,k} T` and `r_k = c_{v,k}(\gamma_k-1)`,
the sum of species partial pressures `P_k = \rho_k e_k (\gamma_k - 1)` equals the ideal gas
mixture pressure `P = \sum_k \rho_k r_k T` (`introduction.tex:11-16`). -/
theorem sum_partialPressure_eq_pressure {s : ℕ} (γ cv r ρ : Fin (s + 1) → ℝ) (T : ℝ)
    (hr : ∀ k : Fin (s + 1), r k = cv k * (γ k - 1)) :
    (∑ k : Fin (s + 1), partialPressure γ (speciesInternalEnergy 0 cv T) ρ k) =
      pressure r ρ T := by
  rw [pressure_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [partialPressure_apply, speciesInternalEnergy_zero_ref, hr k]
  ring

/-- Mixture internal energy density `\rho e = \sum_{k=1}^{N_s} \rho_k e_k(T)`
(`introduction.tex:15`). -/
def mixtureInternalEnergyDensity {s : ℕ} (e0 cv ρ : Fin (s + 1) → ℝ) (T : ℝ) : ℝ :=
  ∑ k : Fin (s + 1), ρ k * speciesInternalEnergy e0 cv T k

theorem mixtureInternalEnergyDensity_def {s : ℕ} (e0 cv ρ : Fin (s + 1) → ℝ) (T : ℝ) :
    mixtureInternalEnergyDensity e0 cv ρ T =
      ∑ k : Fin (s + 1), ρ k * speciesInternalEnergy e0 cv T k := by rfl

@[simp, grind =]
theorem mixtureInternalEnergyDensity_apply {s : ℕ} (e0 cv ρ : Fin (s + 1) → ℝ) (T : ℝ) :
    mixtureInternalEnergyDensity e0 cv ρ T =
      ∑ k : Fin (s + 1), ρ k * speciesInternalEnergy e0 cv T k := by rfl

/-- Mixture specific internal energy `e = (\rho e) / \rho` (`introduction.tex:15`). -/
noncomputable def mixtureSpecificInternalEnergy {s : ℕ} (e0 cv ρ : Fin (s + 1) → ℝ)
    (T : ℝ) : ℝ :=
  mixtureInternalEnergyDensity e0 cv ρ T / mixtureDensity ρ

theorem mixtureSpecificInternalEnergy_def {s : ℕ} (e0 cv ρ : Fin (s + 1) → ℝ) (T : ℝ) :
    mixtureSpecificInternalEnergy e0 cv ρ T =
      mixtureInternalEnergyDensity e0 cv ρ T / mixtureDensity ρ := by rfl

@[simp, grind =]
theorem mixtureSpecificInternalEnergy_apply {s : ℕ} (e0 cv ρ : Fin (s + 1) → ℝ) (T : ℝ) :
    mixtureSpecificInternalEnergy e0 cv ρ T =
      mixtureInternalEnergyDensity e0 cv ρ T / mixtureDensity ρ := by rfl

/-- Total energy density `\rho E = \rho e + (1/2) \rho v^2` (`introduction.tex:5`). -/
noncomputable def totalEnergyDensity {s : ℕ} (e0 cv ρ : Fin (s + 1) → ℝ) (v T : ℝ) : ℝ :=
  mixtureInternalEnergyDensity e0 cv ρ T + (1 / 2 : ℝ) * mixtureDensity ρ * v ^ 2

theorem totalEnergyDensity_def {s : ℕ} (e0 cv ρ : Fin (s + 1) → ℝ) (v T : ℝ) :
    totalEnergyDensity e0 cv ρ v T =
      mixtureInternalEnergyDensity e0 cv ρ T + (1 / 2 : ℝ) * mixtureDensity ρ * v ^ 2 := by rfl

@[simp, grind =]
theorem totalEnergyDensity_apply {s : ℕ} (e0 cv ρ : Fin (s + 1) → ℝ) (v T : ℝ) :
    totalEnergyDensity e0 cv ρ v T =
      mixtureInternalEnergyDensity e0 cv ρ T + (1 / 2 : ℝ) * mixtureDensity ρ * v ^ 2 := by rfl

/-- Species specific enthalpy `h_k = e_k + r_k T` (`introduction.tex:21`). -/
def speciesEnthalpy {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ) (T : ℝ) (k : Fin (s + 1)) : ℝ :=
  speciesInternalEnergy e0 cv T k + r k * T

theorem speciesEnthalpy_def {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ) (T : ℝ)
    (k : Fin (s + 1)) :
    speciesEnthalpy e0 cv r T k = speciesInternalEnergy e0 cv T k + r k * T := by rfl

@[simp, grind =]
theorem speciesEnthalpy_apply {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ) (T : ℝ)
    (k : Fin (s + 1)) :
    speciesEnthalpy e0 cv r T k = speciesInternalEnergy e0 cv T k + r k * T := by rfl

/-- Species constant-pressure specific heat `c_{p,k} = c_{v,k} + r_k` (`introduction.tex:22`). -/
def speciesCp {s : ℕ} (cv r : Fin (s + 1) → ℝ) (k : Fin (s + 1)) : ℝ :=
  cv k + r k

theorem speciesCp_def {s : ℕ} (cv r : Fin (s + 1) → ℝ) (k : Fin (s + 1)) :
    speciesCp cv r k = cv k + r k := by rfl

@[simp, grind =]
theorem speciesCp_apply {s : ℕ} (cv r : Fin (s + 1) → ℝ) (k : Fin (s + 1)) :
    speciesCp cv r k = cv k + r k := by rfl

/-- For a calorically perfect gas, `h_k(T) = e_{0,k} + c_{p,k} T` (`introduction.tex:21-22`). -/
theorem speciesEnthalpy_eq_add_speciesCp_mul {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ) (T : ℝ)
    (k : Fin (s + 1)) :
    speciesEnthalpy e0 cv r T k = e0 k + speciesCp cv r k * T := by
  simp only [speciesEnthalpy_apply, speciesInternalEnergy_apply, speciesCp_apply]
  ring

/-- Mass fraction `Y_k = \rho_k / \rho` of species `k` (`introduction.tex:23`). -/
noncomputable def massFraction {s : ℕ} (ρ : Fin (s + 1) → ℝ) (k : Fin (s + 1)) : ℝ :=
  ρ k / mixtureDensity ρ

theorem massFraction_def {s : ℕ} (ρ : Fin (s + 1) → ℝ) (k : Fin (s + 1)) :
    massFraction ρ k = ρ k / mixtureDensity ρ := by rfl

@[simp, grind =]
theorem massFraction_apply {s : ℕ} (ρ : Fin (s + 1) → ℝ) (k : Fin (s + 1)) :
    massFraction ρ k = ρ k / mixtureDensity ρ := by rfl

/-- The species mass fractions sum to unity whenever the mixture density is nonzero
(`introduction.tex:23`). -/
theorem sum_massFraction_eq_one {s : ℕ} {ρ : Fin (s + 1) → ℝ}
    (hρ : mixtureDensity ρ ≠ 0) :
    (∑ k : Fin (s + 1), massFraction ρ k) = 1 := by
  simp only [massFraction_apply, ← Finset.sum_div]
  exact div_self hρ

/-- Mixture constant-pressure specific heat `c_p = \sum_{k=1}^{N_s} Y_k c_{p,k}`
(`introduction.tex:24`). -/
noncomputable def mixtureCp {s : ℕ} (cv r ρ : Fin (s + 1) → ℝ) : ℝ :=
  ∑ k : Fin (s + 1), massFraction ρ k * speciesCp cv r k

theorem mixtureCp_def {s : ℕ} (cv r ρ : Fin (s + 1) → ℝ) :
    mixtureCp cv r ρ = ∑ k : Fin (s + 1), massFraction ρ k * speciesCp cv r k := by rfl

@[simp, grind =]
theorem mixtureCp_apply {s : ℕ} (cv r ρ : Fin (s + 1) → ℝ) :
    mixtureCp cv r ρ = ∑ k : Fin (s + 1), massFraction ρ k * speciesCp cv r k := by rfl

/-- Mixture constant-volume specific heat `c_v = \sum_{k=1}^{N_s} Y_k c_{v,k}`
(`introduction.tex:24`). -/
noncomputable def mixtureCv {s : ℕ} (cv ρ : Fin (s + 1) → ℝ) : ℝ :=
  ∑ k : Fin (s + 1), massFraction ρ k * cv k

theorem mixtureCv_def {s : ℕ} (cv ρ : Fin (s + 1) → ℝ) :
    mixtureCv cv ρ = ∑ k : Fin (s + 1), massFraction ρ k * cv k := by rfl

@[simp, grind =]
theorem mixtureCv_apply {s : ℕ} (cv ρ : Fin (s + 1) → ℝ) :
    mixtureCv cv ρ = ∑ k : Fin (s + 1), massFraction ρ k * cv k := by rfl

/-- Mixture specific heat ratio `\gamma = c_p / c_v = (\sum_k Y_k c_{p,k}) / (\sum_k Y_k c_{v,k})`
(`introduction.tex:24`). -/
noncomputable def specificHeatRatio {s : ℕ} (cv r ρ : Fin (s + 1) → ℝ) : ℝ :=
  mixtureCp cv r ρ / mixtureCv cv ρ

theorem specificHeatRatio_def {s : ℕ} (cv r ρ : Fin (s + 1) → ℝ) :
    specificHeatRatio cv r ρ = mixtureCp cv r ρ / mixtureCv cv ρ := by rfl

@[simp, grind =]
theorem specificHeatRatio_apply {s : ℕ} (cv r ρ : Fin (s + 1) → ℝ) :
    specificHeatRatio cv r ρ = mixtureCp cv r ρ / mixtureCv cv ρ := by rfl

/-- Species specific entropy `s_k = c_{v,k} \ln T - r_k \ln \rho_k` (`introduction.tex:25`). -/
noncomputable def speciesEntropy {s : ℕ} (cv r ρ : Fin (s + 1) → ℝ) (T : ℝ)
    (k : Fin (s + 1)) : ℝ :=
  cv k * Real.log T - r k * Real.log (ρ k)

theorem speciesEntropy_def {s : ℕ} (cv r ρ : Fin (s + 1) → ℝ) (T : ℝ)
    (k : Fin (s + 1)) :
    speciesEntropy cv r ρ T k = cv k * Real.log T - r k * Real.log (ρ k) := by rfl

@[simp, grind =]
theorem speciesEntropy_apply {s : ℕ} (cv r ρ : Fin (s + 1) → ℝ) (T : ℝ)
    (k : Fin (s + 1)) :
    speciesEntropy cv r ρ T k = cv k * Real.log T - r k * Real.log (ρ k) := by rfl

/-- Thermodynamic mixture entropy density `\rho s = \sum_{k=1}^{N_s} \rho_k s_k`
(`introduction.tex:25`). -/
noncomputable def mixtureEntropyDensity {s : ℕ} (cv r ρ : Fin (s + 1) → ℝ) (T : ℝ) : ℝ :=
  ∑ k : Fin (s + 1), ρ k * speciesEntropy cv r ρ T k

theorem mixtureEntropyDensity_def {s : ℕ} (cv r ρ : Fin (s + 1) → ℝ) (T : ℝ) :
    mixtureEntropyDensity cv r ρ T =
      ∑ k : Fin (s + 1), ρ k * speciesEntropy cv r ρ T k := by rfl

@[simp, grind =]
theorem mixtureEntropyDensity_apply {s : ℕ} (cv r ρ : Fin (s + 1) → ℝ) (T : ℝ) :
    mixtureEntropyDensity cv r ρ T =
      ∑ k : Fin (s + 1), ρ k * speciesEntropy cv r ρ T k := by rfl

/-- Reduced species chemical potential / Gibbs function `g_k = e_{0,k} - T s_k` used in the
entropy variable vector `\bm{\eta}` (`introduction.tex:35-42`, `flux-derivation.tex:15-17`). -/
noncomputable def speciesGibbs {s : ℕ} (e0 cv r ρ : Fin (s + 1) → ℝ) (T : ℝ)
    (k : Fin (s + 1)) : ℝ :=
  e0 k - T * speciesEntropy cv r ρ T k

theorem speciesGibbs_def {s : ℕ} (e0 cv r ρ : Fin (s + 1) → ℝ) (T : ℝ)
    (k : Fin (s + 1)) :
    speciesGibbs e0 cv r ρ T k = e0 k - T * speciesEntropy cv r ρ T k := by rfl

@[simp, grind =]
theorem speciesGibbs_apply {s : ℕ} (e0 cv r ρ : Fin (s + 1) → ℝ) (T : ℝ)
    (k : Fin (s + 1)) :
    speciesGibbs e0 cv r ρ T k = e0 k - T * speciesEntropy cv r ρ T k := by rfl

/-- Relationship between `speciesGibbs` and the full enthalpy-minus-entropy Gibbs energy
`h_k - T s_k = g_k + c_{p,k} T`, showing that `(h_k - T s_k) / T` and `g_k / T` differ only by the
state-independent constant `c_{p,k}` whose two-point jump vanishes. -/
theorem speciesEnthalpy_sub_temp_mul_speciesEntropy {s : ℕ} (e0 cv r ρ : Fin (s + 1) → ℝ)
    (T : ℝ) (k : Fin (s + 1)) :
    speciesEnthalpy e0 cv r T k - T * speciesEntropy cv r ρ T k =
      speciesGibbs e0 cv r ρ T k + speciesCp cv r k * T := by
  rw [speciesEnthalpy_eq_add_speciesCp_mul, speciesGibbs_apply]
  ring

/-! ### Multi-Species Euler Conservative State, Physical Flux, and Entropy Variables -/

/-- The conservative state vector `\bm{u} = (\rho, \rho v, \rho e + (1/2)\rho v^2, \rho_1, \dots,
\rho_{N_s-1})^T` of the multi-species compressible Euler equations (`introduction.tex:5`). -/
noncomputable def conservativeState {s : ℕ} (e0 cv ρ : Fin (s + 1) → ℝ) (v T : ℝ) :
    Fin (s + 3) → ℝ :=
  msVec (mixtureDensity ρ) (mixtureDensity ρ * v) (totalEnergyDensity e0 cv ρ v T)
    (fun k : Fin s ↦ ρ k.castSucc)

theorem conservativeState_def {s : ℕ} (e0 cv ρ : Fin (s + 1) → ℝ) (v T : ℝ) :
    conservativeState e0 cv ρ v T =
      msVec (mixtureDensity ρ) (mixtureDensity ρ * v) (totalEnergyDensity e0 cv ρ v T)
        (fun k : Fin s ↦ ρ k.castSucc) := by rfl

@[simp]
theorem conservativeState_zero {s : ℕ} (e0 cv ρ : Fin (s + 1) → ℝ) (v T : ℝ) :
    conservativeState e0 cv ρ v T 0 = mixtureDensity ρ := by rfl

@[simp]
theorem conservativeState_one {s : ℕ} (e0 cv ρ : Fin (s + 1) → ℝ) (v T : ℝ) :
    conservativeState e0 cv ρ v T 1 = mixtureDensity ρ * v := by rfl

@[simp]
theorem conservativeState_two {s : ℕ} (e0 cv ρ : Fin (s + 1) → ℝ) (v T : ℝ) :
    conservativeState e0 cv ρ v T 2 = totalEnergyDensity e0 cv ρ v T := by
  simp [conservativeState_def]

@[simp]
theorem conservativeState_species {s : ℕ} (e0 cv ρ : Fin (s + 1) → ℝ) (v T : ℝ) (k : Fin s) :
    conservativeState e0 cv ρ v T k.succ.succ.succ = ρ k.castSucc := by rfl

/-- The physical flux vector `\bm{f} = (\rho v, \rho v^2 + P, (\rho e + (1/2)\rho v^2 + P)v,
\rho_1 v, \dots, \rho_{N_s-1} v)^T` of the multi-species Euler equations (`introduction.tex:5-7`).
-/
noncomputable def eulerPhysicalFlux {s : ℕ} (e0 cv r ρ : Fin (s + 1) → ℝ) (v T : ℝ) :
    Fin (s + 3) → ℝ :=
  msVec (mixtureDensity ρ * v)
    (mixtureDensity ρ * v ^ 2 + pressure r ρ T)
    ((totalEnergyDensity e0 cv ρ v T + pressure r ρ T) * v)
    (fun k : Fin s ↦ ρ k.castSucc * v)

theorem eulerPhysicalFlux_def {s : ℕ} (e0 cv r ρ : Fin (s + 1) → ℝ) (v T : ℝ) :
    eulerPhysicalFlux e0 cv r ρ v T =
      msVec (mixtureDensity ρ * v)
        (mixtureDensity ρ * v ^ 2 + pressure r ρ T)
        ((totalEnergyDensity e0 cv ρ v T + pressure r ρ T) * v)
        (fun k : Fin s ↦ ρ k.castSucc * v) := by rfl

@[simp]
theorem eulerPhysicalFlux_zero {s : ℕ} (e0 cv r ρ : Fin (s + 1) → ℝ) (v T : ℝ) :
    eulerPhysicalFlux e0 cv r ρ v T 0 = mixtureDensity ρ * v := by rfl

@[simp]
theorem eulerPhysicalFlux_one {s : ℕ} (e0 cv r ρ : Fin (s + 1) → ℝ) (v T : ℝ) :
    eulerPhysicalFlux e0 cv r ρ v T 1 = mixtureDensity ρ * v ^ 2 + pressure r ρ T := by rfl

@[simp]
theorem eulerPhysicalFlux_two {s : ℕ} (e0 cv r ρ : Fin (s + 1) → ℝ) (v T : ℝ) :
    eulerPhysicalFlux e0 cv r ρ v T 2 =
      (totalEnergyDensity e0 cv ρ v T + pressure r ρ T) * v := by
  simp [eulerPhysicalFlux_def]

@[simp]
theorem eulerPhysicalFlux_species {s : ℕ} (e0 cv r ρ : Fin (s + 1) → ℝ) (v T : ℝ)
    (k : Fin s) :
    eulerPhysicalFlux e0 cv r ρ v T k.succ.succ.succ = ρ k.castSucc * v := by rfl

/-- The multi-species entropy variable vector `\bm{\eta} = (1/T) (g_{N_s} - v^2/2, v, -1,
g_1 - g_{N_s}, \dots, g_{N_s-1} - g_{N_s})^T` (`introduction.tex:35-42`). -/
noncomputable def entropyVar {s : ℕ} (e0 cv r ρ : Fin (s + 1) → ℝ) (v T : ℝ) :
    Fin (s + 3) → ℝ :=
  msVec ((speciesGibbs e0 cv r ρ T (Fin.last s) - v ^ 2 / 2) / T)
    (v / T)
    (-(1 / T))
    (fun k : Fin s ↦
      (speciesGibbs e0 cv r ρ T k.castSucc - speciesGibbs e0 cv r ρ T (Fin.last s)) / T)

theorem entropyVar_def {s : ℕ} (e0 cv r ρ : Fin (s + 1) → ℝ) (v T : ℝ) :
    entropyVar e0 cv r ρ v T =
      msVec ((speciesGibbs e0 cv r ρ T (Fin.last s) - v ^ 2 / 2) / T)
        (v / T)
        (-(1 / T))
        (fun k : Fin s ↦
          (speciesGibbs e0 cv r ρ T k.castSucc - speciesGibbs e0 cv r ρ T (Fin.last s)) / T) := by
  rfl

@[simp]
theorem entropyVar_zero {s : ℕ} (e0 cv r ρ : Fin (s + 1) → ℝ) (v T : ℝ) :
    entropyVar e0 cv r ρ v T 0 =
      (speciesGibbs e0 cv r ρ T (Fin.last s) - v ^ 2 / 2) / T := by rfl

@[simp]
theorem entropyVar_one {s : ℕ} (e0 cv r ρ : Fin (s + 1) → ℝ) (v T : ℝ) :
    entropyVar e0 cv r ρ v T 1 = v / T := by rfl

@[simp]
theorem entropyVar_two {s : ℕ} (e0 cv r ρ : Fin (s + 1) → ℝ) (v T : ℝ) :
    entropyVar e0 cv r ρ v T 2 = -(1 / T) := by
  simp [entropyVar_def]

@[simp]
theorem entropyVar_species {s : ℕ} (e0 cv r ρ : Fin (s + 1) → ℝ) (v T : ℝ) (k : Fin s) :
    entropyVar e0 cv r ρ v T k.succ.succ.succ =
      (speciesGibbs e0 cv r ρ T k.castSucc - speciesGibbs e0 cv r ρ T (Fin.last s)) / T := by rfl

/-- The multi-species entropy potential `\mathcal{F} = \sum_{k=1}^{N_s} \rho_k r_k v`
(`introduction.tex:42`). -/
def entropyPotential {s : ℕ} (r ρ : Fin (s + 1) → ℝ) (v : ℝ) : ℝ :=
  ∑ k : Fin (s + 1), ρ k * r k * v

theorem entropyPotential_def {s : ℕ} (r ρ : Fin (s + 1) → ℝ) (v : ℝ) :
    entropyPotential r ρ v = ∑ k : Fin (s + 1), ρ k * r k * v := by rfl

@[simp, grind =]
theorem entropyPotential_apply {s : ℕ} (r ρ : Fin (s + 1) → ℝ) (v : ℝ) :
    entropyPotential r ρ v = ∑ k : Fin (s + 1), ρ k * r k * v := by rfl

/-- The entropy potential factors as `\mathcal{F} = (\rho r) v`. -/
theorem entropyPotential_eq_mixtureGasDensity_mul_vel {s : ℕ} (r ρ : Fin (s + 1) → ℝ) (v : ℝ) :
    entropyPotential r ρ v = mixtureGasDensity r ρ * v := by
  rw [entropyPotential_apply, mixtureGasDensity_apply, Finset.sum_mul]

/-- Fundamental multi-species entropy-potential identity: for `T \ne 0`, the dot product of the
entropy variables `\bm{\eta}` with the physical Euler flux `\bm{f}` plus the shifted thermodynamic
entropy flux `\sum_k \rho_k (s_k + c_{p,k}) v` equals the entropy potential
`\mathcal{F} = \sum_k \rho_k r_k v` (`introduction.tex:29-43`). -/
theorem entropyVar_dotProduct_eulerPhysicalFlux {s : ℕ} (e0 cv r ρ : Fin (s + 1) → ℝ)
    {v T : ℝ} (hT : T ≠ 0) :
    entropyVar e0 cv r ρ v T ⬝ᵥ eulerPhysicalFlux e0 cv r ρ v T -
        (-(∑ k : Fin (s + 1), ρ k * (speciesEntropy cv r ρ T k + speciesCp cv r k) * v)) =
      entropyPotential r ρ v := by
  rw [entropyVar_def, eulerPhysicalFlux_def, msVec_dotProduct]
  have hrho : mixtureDensity ρ = (∑ k : Fin s, ρ k.castSucc) + ρ (Fin.last s) := by
    rw [mixtureDensity_apply, Fin.sum_univ_castSucc]
  have hgibbs :
      (speciesGibbs e0 cv r ρ T (Fin.last s) - v ^ 2 / 2) / T * (mixtureDensity ρ * v) +
        ∑ k : Fin s,
          (speciesGibbs e0 cv r ρ T k.castSucc - speciesGibbs e0 cv r ρ T (Fin.last s)) / T *
            (ρ k.castSucc * v) =
        (∑ k : Fin (s + 1), ρ k * speciesGibbs e0 cv r ρ T k) * (v / T) -
          mixtureDensity ρ * v ^ 3 / (2 * T) := by
    rw [Fin.sum_univ_castSucc, hrho]
    have hsum :
        ∑ k : Fin s,
          (speciesGibbs e0 cv r ρ T k.castSucc - speciesGibbs e0 cv r ρ T (Fin.last s)) / T *
            (ρ k.castSucc * v) =
          (∑ k : Fin s, ρ k.castSucc * speciesGibbs e0 cv r ρ T k.castSucc) * (v / T) -
            (∑ k : Fin s, ρ k.castSucc) * (speciesGibbs e0 cv r ρ T (Fin.last s) * (v / T)) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsum]
    ring
  calc
    (speciesGibbs e0 cv r ρ T (Fin.last s) - v ^ 2 / 2) / T * (mixtureDensity ρ * v) +
        v / T * (mixtureDensity ρ * v ^ 2 + pressure r ρ T) +
        -(1 / T) * ((totalEnergyDensity e0 cv ρ v T + pressure r ρ T) * v) +
        (∑ k : Fin s,
          (speciesGibbs e0 cv r ρ T k.castSucc - speciesGibbs e0 cv r ρ T (Fin.last s)) / T *
            (ρ k.castSucc * v)) -
        -(∑ k : Fin (s + 1), ρ k * (speciesEntropy cv r ρ T k + speciesCp cv r k) * v)
      = ((speciesGibbs e0 cv r ρ T (Fin.last s) - v ^ 2 / 2) / T * (mixtureDensity ρ * v) +
          ∑ k : Fin s,
            (speciesGibbs e0 cv r ρ T k.castSucc - speciesGibbs e0 cv r ρ T (Fin.last s)) / T *
              (ρ k.castSucc * v)) +
        v / T * (mixtureDensity ρ * v ^ 2 + pressure r ρ T) +
        -(1 / T) * ((totalEnergyDensity e0 cv ρ v T + pressure r ρ T) * v) +
        ∑ k : Fin (s + 1), ρ k * (speciesEntropy cv r ρ T k + speciesCp cv r k) * v := by ring
    _ = (∑ k : Fin (s + 1), ρ k * speciesGibbs e0 cv r ρ T k) * (v / T) -
          mixtureDensity ρ * v ^ 3 / (2 * T) +
        v / T * (mixtureDensity ρ * v ^ 2 + pressure r ρ T) +
        -(1 / T) * ((totalEnergyDensity e0 cv ρ v T + pressure r ρ T) * v) +
        ∑ k : Fin (s + 1), ρ k * (speciesEntropy cv r ρ T k + speciesCp cv r k) * v := by
          rw [hgibbs]
    _ = (∑ k : Fin (s + 1), ρ k * speciesGibbs e0 cv r ρ T k) * (v / T) -
          mixtureInternalEnergyDensity e0 cv ρ T * (v / T) +
          ∑ k : Fin (s + 1), ρ k * (speciesEntropy cv r ρ T k + speciesCp cv r k) * v := by
          rw [totalEnergyDensity_apply]
          field_simp
          ring
    _ = ∑ k : Fin (s + 1),
          (ρ k * speciesGibbs e0 cv r ρ T k * (v / T) -
            ρ k * speciesInternalEnergy e0 cv T k * (v / T) +
            ρ k * (speciesEntropy cv r ρ T k + speciesCp cv r k) * v) := by
          rw [mixtureInternalEnergyDensity_apply, Finset.sum_mul, Finset.sum_mul,
            ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    _ = entropyPotential r ρ v := by
          rw [entropyPotential_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [speciesGibbs_apply, speciesInternalEnergy_apply, speciesCp_apply]
          field_simp
          ring

/-- Compatibility with the canonical Tadmor `fluxPotential` carrier from
`PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux`: for any conservative-variable flux
`f`, entropy flux `F`, and entropy-variable map `w` on `Fin (s + 3) → ℝ` taking the physical
multi-species Euler values at `u` (with `T ≠ 0`), `fluxPotential f F w u` equals
`entropyPotential r ρ v` (`introduction.tex:29-43`). -/
theorem fluxPotential_eulerPhysicalFlux {s : ℕ} (e0 cv r ρ : Fin (s + 1) → ℝ)
    {v T : ℝ} (hT : T ≠ 0)
    (f w : (Fin (s + 3) → ℝ) → (Fin (s + 3) → ℝ))
    (F : (Fin (s + 3) → ℝ) → ℝ)
    (u : Fin (s + 3) → ℝ)
    (hf : f u = eulerPhysicalFlux e0 cv r ρ v T)
    (hw : w u = entropyVar e0 cv r ρ v T)
    (hF : F u = -(∑ k : Fin (s + 1), ρ k * (speciesEntropy cv r ρ T k + speciesCp cv r k) * v)) :
    fluxPotential f F w u = entropyPotential r ρ v := by
  rw [fluxPotential_apply, hf, hw, hF]
  exact entropyVar_dotProduct_eulerPhysicalFlux e0 cv r ρ hT

/-! ### Chandrashekar Jump Variables and Tadmor Shuffle Condition (`flux-derivation.tex:12-18`) -/

/-- Species density component `z_{1,k} = \rho_k` of the Chandrashekar jump-variable vector
`\bm{z} = (\rho_1, \dots, \rho_{N_s}, v, 1/T)` (`introduction.tex:51-54`).
-/
def chJumpRho {s : ℕ} (ρ : Fin (s + 1) → ℝ) (k : Fin (s + 1)) : ℝ :=
  ρ k

theorem chJumpRho_def {s : ℕ} (ρ : Fin (s + 1) → ℝ) (k : Fin (s + 1)) :
    chJumpRho ρ k = ρ k := by rfl

@[simp, grind =]
theorem chJumpRho_apply {s : ℕ} (ρ : Fin (s + 1) → ℝ) (k : Fin (s + 1)) :
    chJumpRho ρ k = ρ k := by rfl

/-- Velocity component `z_2 = v` of the Chandrashekar jump-variable vector `\bm{z}`
(`introduction.tex:51-54`). -/
def chJumpVel (v : ℝ) : ℝ :=
  v

theorem chJumpVel_def (v : ℝ) :
    chJumpVel v = v := by rfl

@[simp, grind =]
theorem chJumpVel_apply (v : ℝ) :
    chJumpVel v = v := by rfl

/-- Inverse-temperature component `z_3 = 1 / T` of the Chandrashekar jump-variable vector `\bm{z}`
(`introduction.tex:51-54`). -/
noncomputable def chJumpInvTemp (T : ℝ) : ℝ :=
  1 / T

theorem chJumpInvTemp_def (T : ℝ) :
    chJumpInvTemp T = 1 / T := by rfl

@[simp, grind =]
theorem chJumpInvTemp_apply (T : ℝ) :
    chJumpInvTemp T = 1 / T := by rfl

/-- The Tadmor shuffle residual `[\bm{\eta}]^T \mathbf{f}^* - [\mathcal{F}]` evaluated at left and
right primitive states `((\rho_L, v_L, T_L), (\rho_R, v_R, T_R))` and numerical flux vector
`fStar : Fin (s + 3) → ℝ` (`introduction.tex:31`, `flux-derivation.tex:13-14`). -/
noncomputable def tadmorShuffleResidual {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ)
    (fStar : Fin (s + 3) → ℝ) : ℝ :=
  (entropyVar e0 cv r ρL vL TL - entropyVar e0 cv r ρR vR TR) ⬝ᵥ fStar -
    twoPointJump (entropyPotential r ρL vL) (entropyPotential r ρR vR)

theorem tadmorShuffleResidual_def {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ)
    (fStar : Fin (s + 3) → ℝ) :
    tadmorShuffleResidual e0 cv r ρL vL TL ρR vR TR fStar =
      (entropyVar e0 cv r ρL vL TL - entropyVar e0 cv r ρR vR TR) ⬝ᵥ fStar -
        twoPointJump (entropyPotential r ρL vL) (entropyPotential r ρR vR) := by rfl

@[simp, grind =]
theorem tadmorShuffleResidual_apply {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ)
    (fStar : Fin (s + 3) → ℝ) :
    tadmorShuffleResidual e0 cv r ρL vL TL ρR vR TR fStar =
      (entropyVar e0 cv r ρL vL TL - entropyVar e0 cv r ρR vR TR) ⬝ᵥ fStar -
        twoPointJump (entropyPotential r ρL vL) (entropyPotential r ρR vR) := by rfl

/-- Two-point jump of the reduced Gibbs ratio `g_k / T` in terms of the Chandrashekar jump
variables `z_{1,k} = \rho_k` and `z_3 = 1/T`:
`[g_k / T] = [1/T] (e_{0,k} + c_{v,k} / (1/T)^{\ln}) + [\rho_k] (r_k / \rho_k^{\ln})`
(`flux-derivation.tex:15-16`). -/
theorem twoPointJump_speciesGibbs_div_temp {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    {ρL ρR : Fin (s + 1) → ℝ} {TL TR : ℝ}
    (hL : IsAdmissiblePrimitiveState ρL TL) (hR : IsAdmissiblePrimitiveState ρR TR)
    (k : Fin (s + 1)) :
    twoPointJump (speciesGibbs e0 cv r ρL TL k / TL)
        (speciesGibbs e0 cv r ρR TR k / TR) =
      twoPointJump (1 / TL) (1 / TR) *
          (e0 k + cv k / Real.logMean (1 / TL) (1 / TR)) +
        twoPointJump (ρL k) (ρR k) * (r k / Real.logMean (ρL k) (ρR k)) := by
  have hTL : TL ≠ 0 := ne_of_gt hL.temp_pos
  have hTR : TR ≠ 0 := ne_of_gt hR.temp_pos
  have hsplit :
      twoPointJump (speciesGibbs e0 cv r ρL TL k / TL)
          (speciesGibbs e0 cv r ρR TR k / TR) =
        e0 k * twoPointJump (1 / TL) (1 / TR) +
          cv k * (-twoPointJump (Real.log TL) (Real.log TR)) +
          r k * twoPointJump (Real.log (ρL k)) (Real.log (ρR k)) := by
    simp only [twoPointJump_apply, speciesGibbs_apply, speciesEntropy_apply]
    field_simp
    ring
  rw [hsplit, neg_twoPointJump_log_eq_div_logMean_inv hL.temp_pos hR.temp_pos,
    twoPointJump_log_eq_div_logMean (hL.rho_pos k) (hR.rho_pos k)]
  ring

/-- Two-point jump of the entropy potential `[\mathcal{F}]` expanded in the Chandrashekar jump
variables `z_{1,k} = \rho_k` and `z_2 = v` (`flux-derivation.tex:17`). -/
theorem twoPointJump_entropyPotential_eq_chJump {s : ℕ} (r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR : ℝ) :
    twoPointJump (entropyPotential r ρL vL) (entropyPotential r ρR vR) =
      (∑ k : Fin (s + 1), r k * twoPointArith (ρL k) (ρR k) * twoPointJump vL vR) +
        (∑ k : Fin s, r k.castSucc * twoPointJump (ρL k.castSucc) (ρR k.castSucc) *
          twoPointArith vL vR) +
        r (Fin.last s) * twoPointJump (ρL (Fin.last s)) (ρR (Fin.last s)) *
          twoPointArith vL vR := by
  have hsum :
      twoPointJump (entropyPotential r ρL vL) (entropyPotential r ρR vR) =
        ∑ k : Fin (s + 1),
          (r k * twoPointArith (ρL k) (ρR k) * twoPointJump vL vR +
            r k * twoPointJump (ρL k) (ρR k) * twoPointArith vL vR) := by
    simp only [entropyPotential_apply, twoPointJump_apply, twoPointArith_apply,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum, Finset.sum_add_distrib,
    Fin.sum_univ_castSucc (f := fun k : Fin (s + 1) ↦
      r k * twoPointJump (ρL k) (ρR k) * twoPointArith vL vR)]
  ring

/-- **Tadmor shuffle jump-variable expansion (`flux-derivation.tex:12-18`)**:
For any numerical flux vector `fStar = msVec f1 f2 f3 f4` and any pair of admissible primitive
states `((\rho_L, v_L, T_L), (\rho_R, v_R, T_R))`, the Tadmor shuffle residual
`[\bm{\eta}]^T \mathbf{f}^* - [\mathcal{F}]` expands in the Chandrashekar jump variables
`z_{1,k} = \rho_k`, `z_2 = v`, `z_3 = 1/T` to the exact expression in `flux-derivation.tex:15-17`.
-/
theorem tadmorShuffleResidual_eq_chJump_expansion {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    {ρL ρR : Fin (s + 1) → ℝ} {vL TL vR TR : ℝ}
    (hL : IsAdmissiblePrimitiveState ρL TL) (hR : IsAdmissiblePrimitiveState ρR TR)
    (f1 f2 f3 : ℝ) (f4 : Fin s → ℝ) :
    tadmorShuffleResidual e0 cv r ρL vL TL ρR vR TR (msVec f1 f2 f3 f4) =
      (∑ k : Fin s,
        twoPointJump (ρL k.castSucc) (ρR k.castSucc) *
          (r k.castSucc / Real.logMean (ρL k.castSucc) (ρR k.castSucc)) * f4 k) +
      twoPointJump (ρL (Fin.last s)) (ρR (Fin.last s)) *
        ((r (Fin.last s) / Real.logMean (ρL (Fin.last s)) (ρR (Fin.last s))) * f1 -
          ∑ k : Fin s,
            (r (Fin.last s) / Real.logMean (ρL (Fin.last s)) (ρR (Fin.last s))) * f4 k) +
      twoPointJump vL vR *
        (twoPointArith (1 / TL) (1 / TR) * f2 -
          twoPointArith vL vR * twoPointArith (1 / TL) (1 / TR) * f1) +
      twoPointJump (1 / TL) (1 / TR) *
        ((e0 (Fin.last s) + cv (Fin.last s) / Real.logMean (1 / TL) (1 / TR) -
            (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2)) * f1 +
          twoPointArith vL vR * f2 - f3 +
          ∑ k : Fin s,
            (e0 k.castSucc - e0 (Fin.last s) +
              cv k.castSucc / Real.logMean (1 / TL) (1 / TR) -
              cv (Fin.last s) / Real.logMean (1 / TL) (1 / TR)) * f4 k) -
      (∑ k : Fin (s + 1), r k * twoPointArith (ρL k) (ρR k) * twoPointJump vL vR) -
      (∑ k : Fin s,
        r k.castSucc * twoPointJump (ρL k.castSucc) (ρR k.castSucc) * twoPointArith vL vR) -
      r (Fin.last s) * twoPointJump (ρL (Fin.last s)) (ρR (Fin.last s)) *
        twoPointArith vL vR := by
  rw [tadmorShuffleResidual_apply, entropyVar_def, entropyVar_def, msVec_sub, msVec_dotProduct,
    twoPointJump_entropyPotential_eq_chJump]
  have h1 :
      (speciesGibbs e0 cv r ρL TL (Fin.last s) - vL ^ 2 / 2) / TL -
        (speciesGibbs e0 cv r ρR TR (Fin.last s) - vR ^ 2 / 2) / TR =
      twoPointJump (speciesGibbs e0 cv r ρL TL (Fin.last s) / TL)
          (speciesGibbs e0 cv r ρR TR (Fin.last s) / TR) -
        twoPointJump ((1 / 2 : ℝ) * vL ^ 2 * (1 / TL)) ((1 / 2 : ℝ) * vR ^ 2 * (1 / TR)) := by
    simp only [twoPointJump_apply]
    ring
  have h2 :
      vL / TL - vR / TR = twoPointJump (vL * (1 / TL)) (vR * (1 / TR)) := by
    simp only [twoPointJump_apply]
    ring
  have h3 :
      -(1 / TL) - -(1 / TR) = -twoPointJump (1 / TL) (1 / TR) := by
    simp only [twoPointJump_apply]
    ring
  have h4 :
      (∑ k : Fin s,
        ((speciesGibbs e0 cv r ρL TL k.castSucc - speciesGibbs e0 cv r ρL TL (Fin.last s)) / TL -
          (speciesGibbs e0 cv r ρR TR k.castSucc -
            speciesGibbs e0 cv r ρR TR (Fin.last s)) / TR) * f4 k) =
      (∑ k : Fin s,
        twoPointJump (ρL k.castSucc) (ρR k.castSucc) *
          (r k.castSucc / Real.logMean (ρL k.castSucc) (ρR k.castSucc)) * f4 k) -
      twoPointJump (ρL (Fin.last s)) (ρR (Fin.last s)) *
        (∑ k : Fin s,
          (r (Fin.last s) / Real.logMean (ρL (Fin.last s)) (ρR (Fin.last s))) * f4 k) +
      twoPointJump (1 / TL) (1 / TR) *
        (∑ k : Fin s,
          (e0 k.castSucc - e0 (Fin.last s) +
            cv k.castSucc / Real.logMean (1 / TL) (1 / TR) -
            cv (Fin.last s) / Real.logMean (1 / TL) (1 / TR)) * f4 k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk :
        (speciesGibbs e0 cv r ρL TL k.castSucc - speciesGibbs e0 cv r ρL TL (Fin.last s)) / TL -
          (speciesGibbs e0 cv r ρR TR k.castSucc -
            speciesGibbs e0 cv r ρR TR (Fin.last s)) / TR =
        twoPointJump (speciesGibbs e0 cv r ρL TL k.castSucc / TL)
            (speciesGibbs e0 cv r ρR TR k.castSucc / TR) -
          twoPointJump (speciesGibbs e0 cv r ρL TL (Fin.last s) / TL)
            (speciesGibbs e0 cv r ρR TR (Fin.last s) / TR) := by
      simp only [twoPointJump_apply]
      ring
    rw [hk, twoPointJump_speciesGibbs_div_temp e0 cv r hL hR k.castSucc,
      twoPointJump_speciesGibbs_div_temp e0 cv r hL hR (Fin.last s)]
    ring
  rw [h1, h2, h3, h4,
    twoPointJump_speciesGibbs_div_temp e0 cv r hL hR (Fin.last s),
    twoPointJump_half_sq_mul vL vR (1 / TL) (1 / TR),
    twoPointJump_mul vL vR (1 / TL) (1 / TR)]
  ring

/-- A two-point numerical flux vector `fStar : Fin (s + 3) → ℝ` satisfies the Tadmor shuffle
condition (`introduction.tex:31`) across left and right states
`((\rho_L, v_L, T_L), (\rho_R, v_R, T_R))` if `[\bm{\eta}]^T \mathbf{f}^* = [\mathcal{F}]`. -/
def SatisfiesTadmorShuffle {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ)
    (fStar : Fin (s + 3) → ℝ) : Prop :=
  (entropyVar e0 cv r ρL vL TL - entropyVar e0 cv r ρR vR TR) ⬝ᵥ fStar =
    twoPointJump (entropyPotential r ρL vL) (entropyPotential r ρR vR)

theorem satisfiesTadmorShuffle_def {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ)
    (fStar : Fin (s + 3) → ℝ) :
    SatisfiesTadmorShuffle e0 cv r ρL vL TL ρR vR TR fStar =
      ((entropyVar e0 cv r ρL vL TL - entropyVar e0 cv r ρR vR TR) ⬝ᵥ fStar =
        twoPointJump (entropyPotential r ρL vL) (entropyPotential r ρR vR)) := by rfl

@[simp, grind =]
theorem satisfiesTadmorShuffle_iff {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ)
    (fStar : Fin (s + 3) → ℝ) :
    SatisfiesTadmorShuffle e0 cv r ρL vL TL ρR vR TR fStar ↔
      (entropyVar e0 cv r ρL vL TL - entropyVar e0 cv r ρR vR TR) ⬝ᵥ fStar =
        twoPointJump (entropyPotential r ρL vL) (entropyPotential r ρR vR) := by rfl

/-- The Tadmor shuffle condition holds if and only if `tadmorShuffleResidual` vanishes. -/
theorem satisfiesTadmorShuffle_iff_tadmorShuffleResidual_eq_zero {s : ℕ}
    (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ)
    (fStar : Fin (s + 3) → ℝ) :
    SatisfiesTadmorShuffle e0 cv r ρL vL TL ρR vR TR fStar ↔
      tadmorShuffleResidual e0 cv r ρL vL TL ρR vR TR fStar = 0 := by
  rw [satisfiesTadmorShuffle_iff, tadmorShuffleResidual_apply, sub_eq_zero]

/-- A two-point numerical flux vector `fStar : Fin (s + 3) → ℝ` satisfies Jameson's kinetic energy
preservation (KEP) momentum condition (`introduction.tex:74`) across left
and right states `((\rho_L, v_L, T_L), (\rho_R, v_R, T_R))` if its momentum component equals
`f_{\rho v}^{num} = \bar{v} f_{\rho}^{num} + \overline{P}`. -/
def SatisfiesJamesonKEP {s : ℕ} (r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ)
    (fStar : Fin (s + 3) → ℝ) : Prop :=
  fStar 1 =
    twoPointArith vL vR * fStar 0 +
      twoPointArith (pressure r ρL TL) (pressure r ρR TR)

theorem satisfiesJamesonKEP_def {s : ℕ} (r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ)
    (fStar : Fin (s + 3) → ℝ) :
    SatisfiesJamesonKEP r ρL vL TL ρR vR TR fStar =
      (fStar 1 =
        twoPointArith vL vR * fStar 0 +
          twoPointArith (pressure r ρL TL) (pressure r ρR TR)) := by rfl

@[simp, grind =]
theorem satisfiesJamesonKEP_iff {s : ℕ} (r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ)
    (fStar : Fin (s + 3) → ℝ) :
    SatisfiesJamesonKEP r ρL vL TL ρR vR TR fStar ↔
      fStar 1 =
        twoPointArith vL vR * fStar 0 +
          twoPointArith (pressure r ρL TL) (pressure r ρR TR) := by rfl

/-- Set of physically admissible primitive state tuples `(ρ, v, T)` with `ρ k > 0` and `T > 0`. -/
def admissiblePrimitiveStateSet (s : ℕ) : Set ((Fin (s + 1) → ℝ) × ℝ × ℝ) :=
  {q | IsAdmissiblePrimitiveState q.1 q.2.2}

theorem admissiblePrimitiveStateSet_def (s : ℕ) :
    admissiblePrimitiveStateSet s = {q | IsAdmissiblePrimitiveState q.1 q.2.2} := by rfl

@[simp, grind =]
theorem mem_admissiblePrimitiveStateSet_iff {s : ℕ}
    (q : (Fin (s + 1) → ℝ) × ℝ × ℝ) :
    q ∈ admissiblePrimitiveStateSet s ↔ IsAdmissiblePrimitiveState q.1 q.2.2 := by rfl

end Papers.arxiv_2609_13503
