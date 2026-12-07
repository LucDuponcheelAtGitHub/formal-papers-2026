module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Shruthi Srinivasan, Siva Nadarajah, "A
   Kinetic Energy Preserving and Entropy Conserving Two-Point Flux for Multi-species
   Compressible Flow", arXiv:2609.13503 (v2), https://arxiv.org/abs/2609.13503v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13503.Thermodynamics

/-!
# An Entropy Conserving and Kinetic Energy Preserving Two-Point Flux for Multi-Species Flows

This module formalizes the calorically perfect gas (CPG) derivation of Section 2
(`flux-derivation.tex:1-58`) of Srinivasan and Nadarajah (`arXiv:2609.13503v2`), proving
consistency, symmetry, Tadmor entropy conservation, Jameson kinetic energy preservation,
uniqueness, conservative-variable bridge compatibility with
`NumericalAnalysis.SummationByParts.IsEntropyConservativeFlux`, and single-species reduction to
Ranocha's flux.

## Main declarations

* `msEcKepSpeciesFlux`, `msEcKepDensityFlux`, `msEcKepMomentumFlux`: the fixed Jameson-form
  species mass, mixture density, and momentum numerical flux components (`flux-derivation.tex:5-9`).
* `tadmorShuffleResidual_fixed_density_momentum`: substitution of the fixed density and momentum
  fluxes into the Chandrashekar jump expansion of the Tadmor shuffle residual
  (`flux-derivation.tex:20-27`).
* `msEcKepEnergyFluxRaw`, `tadmorShuffleResidual_fixed_eq_zero_iff_eq_msEcKepEnergyFluxRaw`:
  the unsimplified total energy flux from Eq. (17) (`flux-derivation.tex:31`).
* `arithPressure_mul_arithInvTemp_sub_sum_arithRho`, `pressure_invTemp_jump_simplification`:
  the pressure-temperature jump simplification identity (`flux-derivation.tex:35-43`):
  `(\overline{P} \overline{1/T} - \sum_k r_k \overline{\rho_k}) [v] / [1/T] = -(1/4) [P] [v]`.
* `msEcKepEnergyFlux`, `msEcKepFlux`: the final multi-species calorically perfect gas EC/KEP
  two-point numerical flux `\mathbf{f}^{\text{MS}_{\text{EC/KEP}}}` from Eq. (18)
  (`flux-derivation.tex:46-57`).
* `msEcKepFlux_self`, `isConsistentFlux_msEcKepFlux`, `msEcKepFlux_symm`,
  `isSymmetricFlux_msEcKepFlux`, `tadmorShuffleResidual_msEcKepFlux_eq_zero`,
  `satisfiesTadmorShuffle_msEcKepFlux`, `isEntropyConservativeFlux_of_msEcKepFlux`,
  `conservativeSpeciesRho`, `conservativeVel`, `conservativeTemp`,
  `admissibleConservativeStateSet`, `isEntropyConservativeFlux_msEcKepFlux_conservative`,
  `satisfiesJamesonKEP_msEcKepFlux`, `msEcKepFlux_is_ec_and_kep`,
  `eq_msEcKepFlux_of_tadmorShuffle_of_fixed_density_momentum`: consistency, symmetry, entropy
  conservation, kinetic energy preservation, and uniqueness of
  `\mathbf{f}^{\text{MS}_{\text{EC/KEP}}}`.
* `ranochaSingleSpeciesEnergyFlux`, `msEcKepEnergyFlux_singleSpecies_eq_ranocha`: reduction of
  `\mathbf{f}^{\text{MS}_{\text{EC/KEP}}}` to Ranocha's single-species EC/KEP flux when `Ns = 1`
  (`flux-derivation.tex:58`).

## Source correspondence

* `flux-derivation.tex`:
  - `flux-derivation.tex:5-9`: `msEcKepSpeciesFlux`, `msEcKepDensityFlux`, `msEcKepMomentumFlux`.
  - `flux-derivation.tex:20-27`: `tadmorShuffleResidual_fixed_density_momentum`.
  - `flux-derivation.tex:30-32` (Eq. 17): `msEcKepEnergyFluxRaw`,
    `tadmorShuffleResidual_fixed_eq_zero_iff_eq_msEcKepEnergyFluxRaw`.
  - `flux-derivation.tex:35-43`: `arithPressure_mul_arithInvTemp_sub_sum_arithRho`,
    `pressure_invTemp_jump_simplification`.
  - `flux-derivation.tex:46-58` (Eq. 18): `msEcKepEnergyFlux`, `msEcKepFlux`,
    `msEcKepEnergyFluxRaw_eq_msEcKepEnergyFlux`, `msEcKepFlux_is_ec_and_kep`,
    `isEntropyConservativeFlux_of_msEcKepFlux`,
    `isEntropyConservativeFlux_msEcKepFlux_conservative`,
    `ranochaSingleSpeciesEnergyFlux`, `msEcKepEnergyFlux_singleSpecies_eq_ranocha`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_13503

open Real NumericalAnalysis.SummationByParts

/-! ### Fixed Jameson Density and Momentum Flux Components (`flux-derivation.tex:5-9`) -/

/-- The `k`-th species mass numerical flux `f_{\rho,k}^{num} = \rho_k^{\ln} \bar{v}` for
`k : Fin s` (`flux-derivation.tex:6`, `flux-derivation.tex:53-55`). -/
noncomputable def msEcKepSpeciesFlux {s : ℕ} (ρL ρR : Fin (s + 1) → ℝ) (vL vR : ℝ) (k : Fin s) :
    ℝ :=
  Real.logMean (ρL k.castSucc) (ρR k.castSucc) * twoPointArith vL vR

theorem msEcKepSpeciesFlux_def {s : ℕ} (ρL ρR : Fin (s + 1) → ℝ) (vL vR : ℝ) (k : Fin s) :
    msEcKepSpeciesFlux ρL ρR vL vR k =
      Real.logMean (ρL k.castSucc) (ρR k.castSucc) * twoPointArith vL vR := by rfl

@[simp, grind =]
theorem msEcKepSpeciesFlux_apply {s : ℕ} (ρL ρR : Fin (s + 1) → ℝ) (vL vR : ℝ) (k : Fin s) :
    msEcKepSpeciesFlux ρL ρR vL vR k =
      Real.logMean (ρL k.castSucc) (ρR k.castSucc) * twoPointArith vL vR := by rfl

theorem msEcKepSpeciesFlux_self {s : ℕ} (ρ : Fin (s + 1) → ℝ) (v : ℝ) (k : Fin s) :
    msEcKepSpeciesFlux ρ ρ v v k = ρ k.castSucc * v := by
  rw [msEcKepSpeciesFlux_apply, Real.logMean_self, twoPointArith_self]

theorem msEcKepSpeciesFlux_comm {s : ℕ} (ρL ρR : Fin (s + 1) → ℝ) (vL vR : ℝ) (k : Fin s) :
    msEcKepSpeciesFlux ρL ρR vL vR k = msEcKepSpeciesFlux ρR ρL vR vL k := by
  rw [msEcKepSpeciesFlux_apply, msEcKepSpeciesFlux_apply, Real.logMean_comm, twoPointArith_comm]

/-- The mixture mass (total density) numerical flux
`f_{\rho}^{num} = \sum_{k=1}^{N_s} \rho_k^{\ln} \bar{v}` (`flux-derivation.tex:7`,
`flux-derivation.tex:50`). -/
noncomputable def msEcKepDensityFlux {s : ℕ} (ρL ρR : Fin (s + 1) → ℝ) (vL vR : ℝ) : ℝ :=
  ∑ k : Fin (s + 1), Real.logMean (ρL k) (ρR k) * twoPointArith vL vR

theorem msEcKepDensityFlux_def {s : ℕ} (ρL ρR : Fin (s + 1) → ℝ) (vL vR : ℝ) :
    msEcKepDensityFlux ρL ρR vL vR =
      ∑ k : Fin (s + 1), Real.logMean (ρL k) (ρR k) * twoPointArith vL vR := by rfl

@[simp, grind =]
theorem msEcKepDensityFlux_apply {s : ℕ} (ρL ρR : Fin (s + 1) → ℝ) (vL vR : ℝ) :
    msEcKepDensityFlux ρL ρR vL vR =
      ∑ k : Fin (s + 1), Real.logMean (ρL k) (ρR k) * twoPointArith vL vR := by rfl

theorem msEcKepDensityFlux_self {s : ℕ} (ρ : Fin (s + 1) → ℝ) (v : ℝ) :
    msEcKepDensityFlux ρ ρ v v = mixtureDensity ρ * v := by
  simp only [msEcKepDensityFlux_apply, Real.logMean_self, twoPointArith_self,
    mixtureDensity_apply, Finset.sum_mul]

theorem msEcKepDensityFlux_comm {s : ℕ} (ρL ρR : Fin (s + 1) → ℝ) (vL vR : ℝ) :
    msEcKepDensityFlux ρL ρR vL vR = msEcKepDensityFlux ρR ρL vR vL := by
  rw [msEcKepDensityFlux_apply, msEcKepDensityFlux_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.logMean_comm, twoPointArith_comm]

/-- Decomposition of `msEcKepDensityFlux` into the first `s` species fluxes plus the `N_s`-th
species contribution. -/
theorem msEcKepDensityFlux_eq_sum_speciesFlux_add_last {s : ℕ}
    (ρL ρR : Fin (s + 1) → ℝ) (vL vR : ℝ) :
    msEcKepDensityFlux ρL ρR vL vR =
      (∑ k : Fin s, msEcKepSpeciesFlux ρL ρR vL vR k) +
        Real.logMean (ρL (Fin.last s)) (ρR (Fin.last s)) * twoPointArith vL vR := by
  rw [msEcKepDensityFlux_apply, Fin.sum_univ_castSucc]; rfl

/-- The Jameson kinetic-energy-preserving momentum numerical flux
`f_{\rho v}^{num} = \bar{v} f_{\rho}^{num} + \overline{P}` (`flux-derivation.tex:8`,
`flux-derivation.tex:51`). -/
noncomputable def msEcKepMomentumFlux {s : ℕ} (r ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) : ℝ :=
  twoPointArith vL vR * msEcKepDensityFlux ρL ρR vL vR +
    twoPointArith (pressure r ρL TL) (pressure r ρR TR)

theorem msEcKepMomentumFlux_def {s : ℕ} (r ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msEcKepMomentumFlux r ρL vL TL ρR vR TR =
      twoPointArith vL vR * msEcKepDensityFlux ρL ρR vL vR +
        twoPointArith (pressure r ρL TL) (pressure r ρR TR) := by rfl

@[simp, grind =]
theorem msEcKepMomentumFlux_apply {s : ℕ} (r ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msEcKepMomentumFlux r ρL vL TL ρR vR TR =
      twoPointArith vL vR * msEcKepDensityFlux ρL ρR vL vR +
        twoPointArith (pressure r ρL TL) (pressure r ρR TR) := by rfl

theorem msEcKepMomentumFlux_self {s : ℕ} (r ρ : Fin (s + 1) → ℝ) (v T : ℝ) :
    msEcKepMomentumFlux r ρ v T ρ v T = mixtureDensity ρ * v ^ 2 + pressure r ρ T := by
  rw [msEcKepMomentumFlux_apply, msEcKepDensityFlux_self, twoPointArith_self, twoPointArith_self]
  ring

theorem msEcKepMomentumFlux_comm {s : ℕ} (r ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msEcKepMomentumFlux r ρL vL TL ρR vR TR = msEcKepMomentumFlux r ρR vR TR ρL vL TL := by
  rw [msEcKepMomentumFlux_apply, msEcKepMomentumFlux_apply, twoPointArith_comm vL vR,
    msEcKepDensityFlux_comm, twoPointArith_comm (pressure r ρL TL) (pressure r ρR TR)]

/-! ### Substitution into the Tadmor Shuffle Residual (`flux-derivation.tex:20-32`) -/

/-- **Substitution of fixed Jameson density and momentum fluxes into the Tadmor shuffle residual
(`flux-derivation.tex:20-27`)**:
When `f1 = msEcKepDensityFlux`, `f2 = msEcKepMomentumFlux`, and `f4 = msEcKepSpeciesFlux`, all
species density-jump terms `[\rho_k]` cancel identically, reducing the Tadmor shuffle residual for
any candidate energy flux `f3` to the velocity-jump and inverse-temperature-jump expression in
`flux-derivation.tex:25-26`. -/
theorem tadmorShuffleResidual_fixed_density_momentum {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    {ρL ρR : Fin (s + 1) → ℝ} {vL TL vR TR : ℝ}
    (hL : IsAdmissiblePrimitiveState ρL TL) (hR : IsAdmissiblePrimitiveState ρR TR) (f3 : ℝ) :
    tadmorShuffleResidual e0 cv r ρL vL TL ρR vR TR
        (msVec (msEcKepDensityFlux ρL ρR vL vR) (msEcKepMomentumFlux r ρL vL TL ρR vR TR)
          f3 (msEcKepSpeciesFlux ρL ρR vL vR)) =
      (twoPointArith (pressure r ρL TL) (pressure r ρR TR) * twoPointArith (1 / TL) (1 / TR) -
        ∑ k : Fin (s + 1), r k * twoPointArith (ρL k) (ρR k)) * twoPointJump vL vR +
      twoPointJump (1 / TL) (1 / TR) *
        (twoPointArith vL vR *
          ((∑ k : Fin (s + 1),
              (e0 k + cv k / Real.logMean (1 / TL) (1 / TR) -
                (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2) +
                (twoPointArith vL vR) ^ 2) * Real.logMean (ρL k) (ρR k)) +
            twoPointArith (pressure r ρL TL) (pressure r ρR TR)) - f3) := by
  rw [tadmorShuffleResidual_eq_chJump_expansion e0 cv r hL hR]
  have h1 :
      (∑ k : Fin s, twoPointJump (ρL k.castSucc) (ρR k.castSucc) *
          (r k.castSucc / Real.logMean (ρL k.castSucc) (ρR k.castSucc)) *
          msEcKepSpeciesFlux ρL ρR vL vR k) =
      ∑ k : Fin s,
        r k.castSucc * twoPointJump (ρL k.castSucc) (ρR k.castSucc) * twoPointArith vL vR := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpos := Real.logMean_ne_zero (hL.rho_pos k.castSucc) (hR.rho_pos k.castSucc)
    rw [msEcKepSpeciesFlux_apply]; field_simp
  have h2 :
      (r (Fin.last s) / Real.logMean (ρL (Fin.last s)) (ρR (Fin.last s))) *
          msEcKepDensityFlux ρL ρR vL vR -
        ∑ k : Fin s, (r (Fin.last s) / Real.logMean (ρL (Fin.last s)) (ρR (Fin.last s))) *
            msEcKepSpeciesFlux ρL ρR vL vR k =
      r (Fin.last s) * twoPointArith vL vR := by
    rw [msEcKepDensityFlux_eq_sum_speciesFlux_add_last, ← Finset.mul_sum]
    have hpos := Real.logMean_ne_zero (hL.rho_pos (Fin.last s)) (hR.rho_pos (Fin.last s))
    field_simp; ring
  have h4 :
      (e0 (Fin.last s) + cv (Fin.last s) / Real.logMean (1 / TL) (1 / TR) -
          (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2)) * msEcKepDensityFlux ρL ρR vL vR +
        twoPointArith vL vR * msEcKepMomentumFlux r ρL vL TL ρR vR TR - f3 +
        (∑ k : Fin s, (e0 k.castSucc - e0 (Fin.last s) +
            cv k.castSucc / Real.logMean (1 / TL) (1 / TR) -
            cv (Fin.last s) / Real.logMean (1 / TL) (1 / TR)) *
            msEcKepSpeciesFlux ρL ρR vL vR k) =
      twoPointArith vL vR *
        ((∑ k : Fin (s + 1), (e0 k + cv k / Real.logMean (1 / TL) (1 / TR) -
              (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2) +
              (twoPointArith vL vR) ^ 2) * Real.logMean (ρL k) (ρR k)) +
          twoPointArith (pressure r ρL TL) (pressure r ρR TR)) - f3 := by
    rw [msEcKepMomentumFlux_apply, msEcKepDensityFlux_eq_sum_speciesFlux_add_last,
      Fin.sum_univ_castSucc]
    have hsum_combine :
        (e0 (Fin.last s) + cv (Fin.last s) / Real.logMean (1 / TL) (1 / TR) -
            (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2)) *
          (∑ k : Fin s, msEcKepSpeciesFlux ρL ρR vL vR k) +
        twoPointArith vL vR * (twoPointArith vL vR *
          (∑ k : Fin s, msEcKepSpeciesFlux ρL ρR vL vR k)) +
        (∑ k : Fin s, (e0 k.castSucc - e0 (Fin.last s) +
            cv k.castSucc / Real.logMean (1 / TL) (1 / TR) -
            cv (Fin.last s) / Real.logMean (1 / TL) (1 / TR)) *
            msEcKepSpeciesFlux ρL ρR vL vR k) =
        twoPointArith vL vR *
          (∑ k : Fin s, (e0 k.castSucc + cv k.castSucc / Real.logMean (1 / TL) (1 / TR) -
              (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2) +
              (twoPointArith vL vR) ^ 2) * Real.logMean (ρL k.castSucc) (ρR k.castSucc)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [msEcKepSpeciesFlux_apply]; ring
    linarith [hsum_combine]
  have h5 : (∑ k : Fin (s + 1), r k * twoPointArith (ρL k) (ρR k) * twoPointJump vL vR) =
      (∑ k : Fin (s + 1), r k * twoPointArith (ρL k) (ρR k)) * twoPointJump vL vR :=
    (Finset.sum_mul _ _ _).symm
  rw [h1, h2, h4, h5, msEcKepMomentumFlux_apply]; ring

/-- The unsimplified total energy numerical flux `f_{\rho E}^{num}` from Eq. (17)
(`flux-derivation.tex:31`) before applying the pressure-temperature jump simplification. -/
noncomputable def msEcKepEnergyFluxRaw {s : ℕ} (e0 cv r ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) : ℝ :=
  twoPointArith vL vR *
    ((∑ k : Fin (s + 1), (e0 k + cv k / Real.logMean (1 / TL) (1 / TR) -
          (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2) +
          (twoPointArith vL vR) ^ 2) * Real.logMean (ρL k) (ρR k)) +
      twoPointArith (pressure r ρL TL) (pressure r ρR TR)) +
    (twoPointArith (pressure r ρL TL) (pressure r ρR TR) * twoPointArith (1 / TL) (1 / TR) -
      ∑ k : Fin (s + 1), r k * twoPointArith (ρL k) (ρR k)) *
      (twoPointJump vL vR / twoPointJump (1 / TL) (1 / TR))

theorem msEcKepEnergyFluxRaw_def {s : ℕ} (e0 cv r ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msEcKepEnergyFluxRaw e0 cv r ρL vL TL ρR vR TR =
      twoPointArith vL vR *
        ((∑ k : Fin (s + 1), (e0 k + cv k / Real.logMean (1 / TL) (1 / TR) -
              (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2) +
              (twoPointArith vL vR) ^ 2) * Real.logMean (ρL k) (ρR k)) +
          twoPointArith (pressure r ρL TL) (pressure r ρR TR)) +
        (twoPointArith (pressure r ρL TL) (pressure r ρR TR) * twoPointArith (1 / TL) (1 / TR) -
          ∑ k : Fin (s + 1), r k * twoPointArith (ρL k) (ρR k)) *
          (twoPointJump vL vR / twoPointJump (1 / TL) (1 / TR)) := by rfl

@[simp, grind =]
theorem msEcKepEnergyFluxRaw_apply {s : ℕ} (e0 cv r ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msEcKepEnergyFluxRaw e0 cv r ρL vL TL ρR vR TR =
      twoPointArith vL vR *
        ((∑ k : Fin (s + 1), (e0 k + cv k / Real.logMean (1 / TL) (1 / TR) -
              (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2) +
              (twoPointArith vL vR) ^ 2) * Real.logMean (ρL k) (ρR k)) +
          twoPointArith (pressure r ρL TL) (pressure r ρR TR)) +
        (twoPointArith (pressure r ρL TL) (pressure r ρR TR) * twoPointArith (1 / TL) (1 / TR) -
          ∑ k : Fin (s + 1), r k * twoPointArith (ρL k) (ρR k)) *
          (twoPointJump vL vR / twoPointJump (1 / TL) (1 / TR)) := by rfl

/-- When `T_L \ne T_R` (so `[1/T] \ne 0`), the Tadmor shuffle residual with fixed Jameson density
and momentum fluxes vanishes if and only if `f3` equals `msEcKepEnergyFluxRaw`
(`flux-derivation.tex:29-32`, Eq. 17). -/
theorem tadmorShuffleResidual_fixed_eq_zero_iff_eq_msEcKepEnergyFluxRaw {s : ℕ}
    (e0 cv r : Fin (s + 1) → ℝ) {ρL ρR : Fin (s + 1) → ℝ} {vL TL vR TR : ℝ}
    (hL : IsAdmissiblePrimitiveState ρL TL) (hR : IsAdmissiblePrimitiveState ρR TR)
    (hT : TL ≠ TR) (f3 : ℝ) :
    tadmorShuffleResidual e0 cv r ρL vL TL ρR vR TR
        (msVec (msEcKepDensityFlux ρL ρR vL vR) (msEcKepMomentumFlux r ρL vL TL ρR vR TR)
          f3 (msEcKepSpeciesFlux ρL ρR vL vR)) = 0 ↔
      f3 = msEcKepEnergyFluxRaw e0 cv r ρL vL TL ρR vR TR := by
  rw [tadmorShuffleResidual_fixed_density_momentum e0 cv r hL hR f3, msEcKepEnergyFluxRaw_apply]
  have hinv_ne : twoPointJump (1 / TL) (1 / TR) ≠ 0 := by
    rw [twoPointJump_inv (ne_of_gt hL.temp_pos) (ne_of_gt hR.temp_pos),
      twoPointJump_apply, twoPointProd_apply]
    exact div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hT))
      (mul_ne_zero (ne_of_gt hL.temp_pos) (ne_of_gt hR.temp_pos))
  constructor
  · intro h
    have hdiv :
        twoPointArith vL vR *
          ((∑ k : Fin (s + 1), (e0 k + cv k / Real.logMean (1 / TL) (1 / TR) -
                (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2) +
                (twoPointArith vL vR) ^ 2) * Real.logMean (ρL k) (ρR k)) +
            twoPointArith (pressure r ρL TL) (pressure r ρR TR)) - f3 =
        -(twoPointArith (pressure r ρL TL) (pressure r ρR TR) * twoPointArith (1 / TL) (1 / TR) -
          ∑ k : Fin (s + 1), r k * twoPointArith (ρL k) (ρR k)) *
          (twoPointJump vL vR / twoPointJump (1 / TL) (1 / TR)) := by
      rw [mul_div_assoc', eq_div_iff hinv_ne]; linarith
    linarith
  · rintro rfl
    have hmul :
        twoPointJump (1 / TL) (1 / TR) *
          ((twoPointArith (pressure r ρL TL) (pressure r ρR TR) * twoPointArith (1 / TL) (1 / TR) -
            ∑ k : Fin (s + 1), r k * twoPointArith (ρL k) (ρR k)) *
            (twoPointJump vL vR / twoPointJump (1 / TL) (1 / TR))) =
        (twoPointArith (pressure r ρL TL) (pressure r ρR TR) * twoPointArith (1 / TL) (1 / TR) -
          ∑ k : Fin (s + 1), r k * twoPointArith (ρL k) (ρR k)) * twoPointJump vL vR := by
      rw [← mul_assoc, mul_comm (twoPointJump (1 / TL) (1 / TR)), mul_assoc,
        mul_div_cancel₀ _ hinv_ne]
    linarith

/-! ### Pressure-Temperature Jump Simplification (`flux-derivation.tex:35-43`) -/

/-- **Fundamental nonsingular pressure-inverse-temperature identity (`flux-derivation.tex:36-43`)**:
For any left and right multi-species states with `T_L \ne 0` and `T_R \ne 0`,
`\overline{P} \overline{1/T} - \sum_{k=1}^{N_s} r_k \overline{\rho_k} = -(1/4) [P] [1/T]`. -/
theorem arithPressure_mul_arithInvTemp_sub_sum_arithRho {s : ℕ}
    (r ρL ρR : Fin (s + 1) → ℝ) {TL TR : ℝ} (hTL : TL ≠ 0) (hTR : TR ≠ 0) :
    twoPointArith (pressure r ρL TL) (pressure r ρR TR) * twoPointArith (1 / TL) (1 / TR) -
      (∑ k : Fin (s + 1), r k * twoPointArith (ρL k) (ρR k)) =
    -(1 / 4 : ℝ) * twoPointJump (pressure r ρL TL) (pressure r ρR TR) *
      twoPointJump (1 / TL) (1 / TR) := by
  have hsum : (∑ k : Fin (s + 1), r k * twoPointArith (ρL k) (ρR k)) =
      (mixtureGasDensity r ρL + mixtureGasDensity r ρR) / 2 := by
    rw [mixtureGasDensity_apply, mixtureGasDensity_apply, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [twoPointArith_apply]; ring
  rw [hsum, pressure_eq_mixtureGasDensity_mul_temp r ρL TL,
    pressure_eq_mixtureGasDensity_mul_temp r ρR TR]
  simp only [twoPointArith_apply, twoPointJump_apply]; field_simp; ring

/-- **Quotient form of the pressure-temperature jump simplification (`flux-derivation.tex:36-43`)**:
For `T_L \ne 0`, `T_R \ne 0`, and `T_L \ne T_R`,
`(\overline{P} \overline{1/T} - \sum_{k=1}^{N_s} r_k \overline{\rho_k}) [v] / [1/T] =
-(1/4) [P] [v]`. -/
theorem pressure_invTemp_jump_simplification {s : ℕ}
    (r ρL ρR : Fin (s + 1) → ℝ) {TL TR : ℝ} (vL vR : ℝ)
    (hTL : TL ≠ 0) (hTR : TR ≠ 0) (hT : TL ≠ TR) :
    (twoPointArith (pressure r ρL TL) (pressure r ρR TR) * twoPointArith (1 / TL) (1 / TR) -
      ∑ k : Fin (s + 1), r k * twoPointArith (ρL k) (ρR k)) *
      (twoPointJump vL vR / twoPointJump (1 / TL) (1 / TR)) =
    -(1 / 4 : ℝ) * twoPointJump (pressure r ρL TL) (pressure r ρR TR) * twoPointJump vL vR := by
  have hinv_ne : twoPointJump (1 / TL) (1 / TR) ≠ 0 := by
    rw [twoPointJump_inv hTL hTR, twoPointJump_apply, twoPointProd_apply]
    exact div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hT)) (mul_ne_zero hTL hTR)
  rw [arithPressure_mul_arithInvTemp_sub_sum_arithRho r ρL ρR hTL hTR,
    mul_assoc, mul_div_cancel₀ _ hinv_ne]

/-! ### Final Multi-Species EC/KEP Flux `\mathbf{f}^{\text{MS}_{\text{EC/KEP}}}` -/

/-- The simplified multi-species calorically perfect gas EC/KEP total energy numerical flux `f_3`
from Eq. (18) (`flux-derivation.tex:52`):
`f_3 = \sum_{k=1}^{N_s} (e_{0,k} + c_{v,k}/(1/T)^{\ln} - (1/2)\overline{v^2} + (\bar{v})^2)
\rho_k^{\ln} \bar{v} + \overline{P} \bar{v} - (1/4) [P] [v]`. -/
noncomputable def msEcKepEnergyFlux {s : ℕ} (e0 cv r ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) : ℝ :=
  (∑ k : Fin (s + 1), (e0 k + cv k / Real.logMean (1 / TL) (1 / TR) -
      (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2) + (twoPointArith vL vR) ^ 2) *
      Real.logMean (ρL k) (ρR k) * twoPointArith vL vR) +
    twoPointArith (pressure r ρL TL) (pressure r ρR TR) * twoPointArith vL vR -
    (1 / 4 : ℝ) * twoPointJump (pressure r ρL TL) (pressure r ρR TR) * twoPointJump vL vR

theorem msEcKepEnergyFlux_def {s : ℕ} (e0 cv r ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msEcKepEnergyFlux e0 cv r ρL vL TL ρR vR TR =
      (∑ k : Fin (s + 1), (e0 k + cv k / Real.logMean (1 / TL) (1 / TR) -
          (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2) + (twoPointArith vL vR) ^ 2) *
          Real.logMean (ρL k) (ρR k) * twoPointArith vL vR) +
        twoPointArith (pressure r ρL TL) (pressure r ρR TR) * twoPointArith vL vR -
        (1 / 4 : ℝ) * twoPointJump (pressure r ρL TL) (pressure r ρR TR) *
          twoPointJump vL vR := by rfl

@[simp, grind =]
theorem msEcKepEnergyFlux_apply {s : ℕ} (e0 cv r ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msEcKepEnergyFlux e0 cv r ρL vL TL ρR vR TR =
      (∑ k : Fin (s + 1), (e0 k + cv k / Real.logMean (1 / TL) (1 / TR) -
          (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2) + (twoPointArith vL vR) ^ 2) *
          Real.logMean (ρL k) (ρR k) * twoPointArith vL vR) +
        twoPointArith (pressure r ρL TL) (pressure r ρR TR) * twoPointArith vL vR -
        (1 / 4 : ℝ) * twoPointJump (pressure r ρL TL) (pressure r ρR TR) *
          twoPointJump vL vR := by rfl

/-- Equivalence of the unsimplified Eq. (17) energy flux `msEcKepEnergyFluxRaw` and the simplified
Eq. (18) energy flux `msEcKepEnergyFlux` whenever `T_L \ne 0`, `T_R \ne 0`, and `T_L \ne T_R`
(`flux-derivation.tex:31-52`). -/
theorem msEcKepEnergyFluxRaw_eq_msEcKepEnergyFlux {s : ℕ}
    (e0 cv r ρL : Fin (s + 1) → ℝ) (vL : ℝ) {TL : ℝ}
    (ρR : Fin (s + 1) → ℝ) (vR : ℝ) {TR : ℝ}
    (hTL : TL ≠ 0) (hTR : TR ≠ 0) (hT : TL ≠ TR) :
    msEcKepEnergyFluxRaw e0 cv r ρL vL TL ρR vR TR =
      msEcKepEnergyFlux e0 cv r ρL vL TL ρR vR TR := by
  rw [msEcKepEnergyFluxRaw_apply, msEcKepEnergyFlux_apply,
    pressure_invTemp_jump_simplification r ρL ρR vL vR hTL hTR hT, ← Finset.sum_mul]
  ring

/-- Diagonal consistency of `msEcKepEnergyFlux` with the physical Euler total energy flux
`(\rho E + P) v` for $T \ne 0$. -/
theorem msEcKepEnergyFlux_self {s : ℕ} (e0 cv r ρ : Fin (s + 1) → ℝ) (v : ℝ) {T : ℝ}
    (hT : T ≠ 0) :
    msEcKepEnergyFlux e0 cv r ρ v T ρ v T =
      (totalEnergyDensity e0 cv ρ v T + pressure r ρ T) * v := by
  rw [msEcKepEnergyFlux_apply, Real.logMean_self, twoPointArith_self, twoPointArith_self,
    twoPointArith_self, twoPointJump_self, twoPointJump_self,
    totalEnergyDensity_apply, mixtureInternalEnergyDensity_apply, mixtureDensity_apply]
  have hsum :
      (∑ k : Fin (s + 1), (e0 k + cv k / (1 / T) - (1 / 2 : ℝ) * v ^ 2 + v ^ 2) *
          Real.logMean (ρ k) (ρ k) * v) =
      (∑ k : Fin (s + 1), ρ k * speciesInternalEnergy e0 cv T k +
        (1 / 2 : ℝ) * (∑ k : Fin (s + 1), ρ k) * v ^ 2) * v := by
    rw [add_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hdiv : cv k / (1 / T) = cv k * T :=
      ((eq_div_iff (one_div_ne_zero hT)).mpr
        (by rw [mul_assoc, mul_one_div_cancel hT, mul_one])).symm
    rw [Real.logMean_self, speciesInternalEnergy_apply, hdiv]
    ring
  rw [hsum]; ring

/-- Symmetry of `msEcKepEnergyFlux` under swapping the left and right primitive states. -/
theorem msEcKepEnergyFlux_comm {s : ℕ} (e0 cv r ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msEcKepEnergyFlux e0 cv r ρL vL TL ρR vR TR =
      msEcKepEnergyFlux e0 cv r ρR vR TR ρL vL TL := by
  rw [msEcKepEnergyFlux_apply, msEcKepEnergyFlux_apply,
    Real.logMean_comm (1 / TL) (1 / TR), twoPointArith_comm (vL ^ 2) (vR ^ 2),
    twoPointArith_comm vL vR, twoPointArith_comm (pressure r ρL TL) (pressure r ρR TR),
    twoPointJump_swap (pressure r ρR TR) (pressure r ρL TL), twoPointJump_swap vR vL]
  have hsum :
      (∑ k : Fin (s + 1), (e0 k + cv k / Real.logMean (1 / TR) (1 / TL) -
          (1 / 2 : ℝ) * twoPointArith (vR ^ 2) (vL ^ 2) + (twoPointArith vR vL) ^ 2) *
          Real.logMean (ρL k) (ρR k) * twoPointArith vR vL) =
      ∑ k : Fin (s + 1), (e0 k + cv k / Real.logMean (1 / TR) (1 / TL) -
          (1 / 2 : ℝ) * twoPointArith (vR ^ 2) (vL ^ 2) + (twoPointArith vR vL) ^ 2) *
          Real.logMean (ρR k) (ρL k) * twoPointArith vR vL := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.logMean_comm (ρL k) (ρR k)]
  rw [hsum]; ring

/-- The complete multi-species calorically perfect gas EC/KEP two-point numerical flux vector
`\mathbf{f}^{\text{MS}_{\text{EC/KEP}}} : Fin (s + 3) → ℝ` from Eq. (18)
(`flux-derivation.tex:47-56`). -/
noncomputable def msEcKepFlux {s : ℕ} (e0 cv r ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) : Fin (s + 3) → ℝ :=
  msVec (msEcKepDensityFlux ρL ρR vL vR) (msEcKepMomentumFlux r ρL vL TL ρR vR TR)
    (msEcKepEnergyFlux e0 cv r ρL vL TL ρR vR TR) (msEcKepSpeciesFlux ρL ρR vL vR)

theorem msEcKepFlux_def {s : ℕ} (e0 cv r ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msEcKepFlux e0 cv r ρL vL TL ρR vR TR =
      msVec (msEcKepDensityFlux ρL ρR vL vR) (msEcKepMomentumFlux r ρL vL TL ρR vR TR)
        (msEcKepEnergyFlux e0 cv r ρL vL TL ρR vR TR) (msEcKepSpeciesFlux ρL ρR vL vR) := by rfl

@[simp]
theorem msEcKepFlux_zero {s : ℕ} (e0 cv r ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msEcKepFlux e0 cv r ρL vL TL ρR vR TR 0 = msEcKepDensityFlux ρL ρR vL vR := by
  rw [msEcKepFlux_def, msVec_zero]

@[simp]
theorem msEcKepFlux_one {s : ℕ} (e0 cv r ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msEcKepFlux e0 cv r ρL vL TL ρR vR TR 1 = msEcKepMomentumFlux r ρL vL TL ρR vR TR := by
  rw [msEcKepFlux_def, msVec_one]

@[simp]
theorem msEcKepFlux_two {s : ℕ} (e0 cv r ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msEcKepFlux e0 cv r ρL vL TL ρR vR TR 2 = msEcKepEnergyFlux e0 cv r ρL vL TL ρR vR TR := by
  rw [msEcKepFlux_def, msVec_two]

@[simp]
theorem msEcKepFlux_species {s : ℕ} (e0 cv r ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) (k : Fin s) :
    msEcKepFlux e0 cv r ρL vL TL ρR vR TR k.succ.succ.succ =
      msEcKepSpeciesFlux ρL ρR vL vR k := by
  rw [msEcKepFlux_def, msVec_species]

/-- **Consistency of `\mathbf{f}^{\text{MS}_{\text{EC/KEP}}}`**: evaluated on identical left and
right states with $T \ne 0$, `msEcKepFlux` reduces to the physical multi-species Euler flux
`eulerPhysicalFlux`. -/
@[simp]
theorem msEcKepFlux_self {s : ℕ} (e0 cv r ρ : Fin (s + 1) → ℝ) (v : ℝ) {T : ℝ} (hT : T ≠ 0) :
    msEcKepFlux e0 cv r ρ v T ρ v T = eulerPhysicalFlux e0 cv r ρ v T := by
  rw [msEcKepFlux_def, eulerPhysicalFlux_def, msVec_eq_iff]
  exact ⟨msEcKepDensityFlux_self ρ v, msEcKepMomentumFlux_self r ρ v T,
    msEcKepEnergyFlux_self e0 cv r ρ v hT, fun k ↦ msEcKepSpeciesFlux_self ρ v k⟩

/-- `\mathbf{f}^{\text{MS}_{\text{EC/KEP}}}` is a consistent two-point numerical flux on the
admissible primitive state set `admissiblePrimitiveStateSet s`. -/
theorem isConsistentFlux_msEcKepFlux {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ) :
    IsConsistentFlux (admissiblePrimitiveStateSet s)
      (fun q ↦ eulerPhysicalFlux e0 cv r q.1 q.2.1 q.2.2)
      (fun qL qR ↦ msEcKepFlux e0 cv r qL.1 qL.2.1 qL.2.2 qR.1 qR.2.1 qR.2.2) := by
  intro q hq
  rw [mem_admissiblePrimitiveStateSet_iff] at hq
  exact msEcKepFlux_self e0 cv r q.1 q.2.1 (ne_of_gt hq.temp_pos)

/-- **Symmetry of `\mathbf{f}^{\text{MS}_{\text{EC/KEP}}}`**: swapping the left and right states
leaves `msEcKepFlux` invariant. -/
theorem msEcKepFlux_symm {s : ℕ} (e0 cv r ρL : Fin (s + 1) → ℝ) (vL TL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msEcKepFlux e0 cv r ρL vL TL ρR vR TR = msEcKepFlux e0 cv r ρR vR TR ρL vL TL := by
  rw [msEcKepFlux_def, msEcKepFlux_def, msVec_eq_iff]
  exact ⟨msEcKepDensityFlux_comm ρL ρR vL vR, msEcKepMomentumFlux_comm r ρL vL TL ρR vR TR,
    msEcKepEnergyFlux_comm e0 cv r ρL vL TL ρR vR TR,
    fun k ↦ msEcKepSpeciesFlux_comm ρL ρR vL vR k⟩

/-- `\mathbf{f}^{\text{MS}_{\text{EC/KEP}}}` is a symmetric two-point numerical flux on any state
set `Ω`. -/
theorem isSymmetricFlux_msEcKepFlux {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (Ω : Set ((Fin (s + 1) → ℝ) × ℝ × ℝ)) :
    IsSymmetricFlux Ω
      (fun qL qR ↦ msEcKepFlux e0 cv r qL.1 qL.2.1 qL.2.2 qR.1 qR.2.1 qR.2.2) := by
  intro qL _ qR _
  exact msEcKepFlux_symm e0 cv r qL.1 qL.2.1 qL.2.2 qR.1 qR.2.1 qR.2.2

/-- **Tadmor shuffle residual vanishes for `\mathbf{f}^{\text{MS}_{\text{EC/KEP}}}`
(`flux-derivation.tex:13-57`)**:
For all admissible left and right states (including isothermal pairs with `T_L = T_R`),
the Tadmor shuffle residual of `msEcKepFlux` is identically zero. -/
theorem tadmorShuffleResidual_msEcKepFlux_eq_zero {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    {ρL ρR : Fin (s + 1) → ℝ} {vL TL vR TR : ℝ}
    (hL : IsAdmissiblePrimitiveState ρL TL) (hR : IsAdmissiblePrimitiveState ρR TR) :
    tadmorShuffleResidual e0 cv r ρL vL TL ρR vR TR
      (msEcKepFlux e0 cv r ρL vL TL ρR vR TR) = 0 := by
  rw [msEcKepFlux_def,
    tadmorShuffleResidual_fixed_density_momentum e0 cv r hL hR
      (msEcKepEnergyFlux e0 cv r ρL vL TL ρR vR TR),
    arithPressure_mul_arithInvTemp_sub_sum_arithRho r ρL ρR
      (ne_of_gt hL.temp_pos) (ne_of_gt hR.temp_pos),
    msEcKepEnergyFlux_apply, ← Finset.sum_mul]
  ring

/-- **Entropy Conservation (EC) of `\mathbf{f}^{\text{MS}_{\text{EC/KEP}}}`
(`flux-derivation.tex:13-57`)**:
`\mathbf{f}^{\text{MS}_{\text{EC/KEP}}}` satisfies the Tadmor shuffle condition
`[\bm{\eta}]^T \mathbf{f}^{\text{MS}_{\text{EC/KEP}}} = [\mathcal{F}]` for all admissible left and
right primitive states. -/
theorem satisfiesTadmorShuffle_msEcKepFlux {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    {ρL ρR : Fin (s + 1) → ℝ} {vL TL vR TR : ℝ}
    (hL : IsAdmissiblePrimitiveState ρL TL) (hR : IsAdmissiblePrimitiveState ρR TR) :
    SatisfiesTadmorShuffle e0 cv r ρL vL TL ρR vR TR
      (msEcKepFlux e0 cv r ρL vL TL ρR vR TR) := by
  rw [satisfiesTadmorShuffle_iff_tadmorShuffleResidual_eq_zero]
  exact tadmorShuffleResidual_msEcKepFlux_eq_zero e0 cv r hL hR

/-- **Kinetic Energy Preservation (KEP) of `\mathbf{f}^{\text{MS}_{\text{EC/KEP}}}`
(`flux-derivation.tex:8`, `flux-derivation.tex:51`)**:
`\mathbf{f}^{\text{MS}_{\text{EC/KEP}}}` satisfies Jameson's kinetic-energy-preserving momentum
flux relation `f_{\rho v}^{num} = \bar{v} f_{\rho}^{num} + \overline{P}`. -/
theorem satisfiesJamesonKEP_msEcKepFlux {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    SatisfiesJamesonKEP r ρL vL TL ρR vR TR (msEcKepFlux e0 cv r ρL vL TL ρR vR TR) := by
  rw [satisfiesJamesonKEP_iff, msEcKepFlux_zero, msEcKepFlux_one, msEcKepMomentumFlux_apply]

/-- **Main Joint EC + KEP Theorem for `\mathbf{f}^{\text{MS}_{\text{EC/KEP}}}`
(`flux-derivation.tex:46-57`)**:
For any pair of admissible primitive states, `\mathbf{f}^{\text{MS}_{\text{EC/KEP}}}` is
simultaneously consistent with `eulerPhysicalFlux`, symmetric, entropy-conserving in the sense of
Tadmor's shuffle condition, and kinetic-energy-preserving in the sense of Jameson. -/
theorem msEcKepFlux_is_ec_and_kep {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    {ρL ρR : Fin (s + 1) → ℝ} {vL TL vR TR : ℝ}
    (hL : IsAdmissiblePrimitiveState ρL TL) (hR : IsAdmissiblePrimitiveState ρR TR) :
    msEcKepFlux e0 cv r ρL vL TL ρL vL TL = eulerPhysicalFlux e0 cv r ρL vL TL ∧
      msEcKepFlux e0 cv r ρL vL TL ρR vR TR = msEcKepFlux e0 cv r ρR vR TR ρL vL TL ∧
      SatisfiesTadmorShuffle e0 cv r ρL vL TL ρR vR TR
        (msEcKepFlux e0 cv r ρL vL TL ρR vR TR) ∧
      SatisfiesJamesonKEP r ρL vL TL ρR vR TR
        (msEcKepFlux e0 cv r ρL vL TL ρR vR TR) :=
  ⟨msEcKepFlux_self e0 cv r ρL vL (ne_of_gt hL.temp_pos),
    msEcKepFlux_symm e0 cv r ρL vL TL ρR vR TR,
    satisfiesTadmorShuffle_msEcKepFlux e0 cv r hL hR,
    satisfiesJamesonKEP_msEcKepFlux e0 cv r ρL vL TL ρR vR TR⟩

/-- **Uniqueness of `\mathbf{f}^{\text{MS}_{\text{EC/KEP}}}` (`flux-derivation.tex:5-57`)**:
For any pair of admissible primitive states with `T_L \ne T_R`, any numerical flux vector
`fStar : Fin (s + 3) → ℝ` whose density, species mass, and momentum components take the fixed
Jameson forms (`flux-derivation.tex:5-9`) and that satisfies the Tadmor shuffle condition must
equal `msEcKepFlux e0 cv r ρL vL TL ρR vR TR`. -/
theorem eq_msEcKepFlux_of_tadmorShuffle_of_fixed_density_momentum {s : ℕ}
    (e0 cv r : Fin (s + 1) → ℝ) {ρL ρR : Fin (s + 1) → ℝ} {vL TL vR TR : ℝ}
    (hL : IsAdmissiblePrimitiveState ρL TL) (hR : IsAdmissiblePrimitiveState ρR TR)
    (hT : TL ≠ TR) (fStar : Fin (s + 3) → ℝ)
    (hf0 : fStar 0 = msEcKepDensityFlux ρL ρR vL vR)
    (hf1 : fStar 1 = msEcKepMomentumFlux r ρL vL TL ρR vR TR)
    (hf4 : ∀ k : Fin s, fStar k.succ.succ.succ = msEcKepSpeciesFlux ρL ρR vL vR k)
    (hEC : SatisfiesTadmorShuffle e0 cv r ρL vL TL ρR vR TR fStar) :
    fStar = msEcKepFlux e0 cv r ρL vL TL ρR vR TR := by
  have hfStar_vec : fStar = msVec (msEcKepDensityFlux ρL ρR vL vR)
      (msEcKepMomentumFlux r ρL vL TL ρR vR TR) (fStar 2) (msEcKepSpeciesFlux ρL ρR vL vR) := by
    ext i
    refine Fin.cases ?_ (fun i₁ ↦ Fin.cases ?_ (fun i₂ ↦ Fin.cases ?_ (fun k ↦ ?_) i₂) i₁) i
    · rw [msVec_zero, hf0]
    · change fStar 1 = msVec (msEcKepDensityFlux ρL ρR vL vR)
        (msEcKepMomentumFlux r ρL vL TL ρR vR TR) (fStar 2) (msEcKepSpeciesFlux ρL ρR vL vR) 1
      rw [msVec_one, hf1]
    · change fStar 2 = msVec (msEcKepDensityFlux ρL ρR vL vR)
        (msEcKepMomentumFlux r ρL vL TL ρR vR TR) (fStar 2) (msEcKepSpeciesFlux ρL ρR vL vR) 2
      rw [msVec_two]
    · rw [msVec_species, hf4 k]
  have hres : tadmorShuffleResidual e0 cv r ρL vL TL ρR vR TR
      (msVec (msEcKepDensityFlux ρL ρR vL vR) (msEcKepMomentumFlux r ρL vL TL ρR vR TR)
        (fStar 2) (msEcKepSpeciesFlux ρL ρR vL vR)) = 0 := by
    rw [← hfStar_vec, ← satisfiesTadmorShuffle_iff_tadmorShuffleResidual_eq_zero]; exact hEC
  have hf2 : fStar 2 = msEcKepEnergyFlux e0 cv r ρL vL TL ρR vR TR := by
    rw [(tadmorShuffleResidual_fixed_eq_zero_iff_eq_msEcKepEnergyFluxRaw
      e0 cv r hL hR hT (fStar 2)).mp hres,
      msEcKepEnergyFluxRaw_eq_msEcKepEnergyFlux e0 cv r ρL vL ρR vR
        (ne_of_gt hL.temp_pos) (ne_of_gt hR.temp_pos) hT]
  rw [hfStar_vec, hf2, msEcKepFlux_def]

/-! ### Conservative-Variable Recovery and Canonical `IsEntropyConservativeFlux` Bridge -/

/-- Bridge to the canonical `NumericalAnalysis.SummationByParts.IsEntropyConservativeFlux`
predicate on conservative state vectors `u ∈ Ω ⊆ Fin (s + 3) → ℝ`. -/
theorem isEntropyConservativeFlux_of_msEcKepFlux {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (Ω : Set (Fin (s + 3) → ℝ)) (ρOf : (Fin (s + 3) → ℝ) → Fin (s + 1) → ℝ)
    (vOf TOf : (Fin (s + 3) → ℝ) → ℝ) (f w : (Fin (s + 3) → ℝ) → (Fin (s + 3) → ℝ))
    (F : (Fin (s + 3) → ℝ) → ℝ)
    (fEC : (Fin (s + 3) → ℝ) → (Fin (s + 3) → ℝ) → (Fin (s + 3) → ℝ))
    (hadm : ∀ u ∈ Ω, IsAdmissiblePrimitiveState (ρOf u) (TOf u))
    (hf : ∀ u ∈ Ω, f u = eulerPhysicalFlux e0 cv r (ρOf u) (vOf u) (TOf u))
    (hw : ∀ u ∈ Ω, w u = entropyVar e0 cv r (ρOf u) (vOf u) (TOf u))
    (hF : ∀ u ∈ Ω, F u = -(∑ k : Fin (s + 1),
      ρOf u k * (speciesEntropy cv r (ρOf u) (TOf u) k + speciesCp cv r k) * vOf u))
    (hfEC : ∀ u ∈ Ω, ∀ v ∈ Ω,
      fEC u v = msEcKepFlux e0 cv r (ρOf u) (vOf u) (TOf u) (ρOf v) (vOf v) (TOf v)) :
    IsEntropyConservativeFlux Ω f F w fEC := by
  rw [isEntropyConservativeFlux_iff]
  refine ⟨fun u hu ↦ ?_, fun u hu v hv ↦ ?_, fun u hu v hv ↦ ?_⟩
  · rw [hfEC u hu u hu, hf u hu,
      msEcKepFlux_self e0 cv r (ρOf u) (vOf u) (ne_of_gt (hadm u hu).temp_pos)]
  · rw [hfEC u hu v hv, hfEC v hv u hu,
      msEcKepFlux_symm e0 cv r (ρOf u) (vOf u) (TOf u) (ρOf v) (vOf v) (TOf v)]
  · rw [hfEC u hu v hv, hw u hu, hw v hv,
      fluxPotential_eulerPhysicalFlux e0 cv r (ρOf u) (ne_of_gt (hadm u hu).temp_pos)
        f w F u (hf u hu) (hw u hu) (hF u hu),
      fluxPotential_eulerPhysicalFlux e0 cv r (ρOf v) (ne_of_gt (hadm v hv).temp_pos)
        f w F v (hf v hv) (hw v hv) (hF v hv), ← twoPointJump_apply]
    exact (satisfiesTadmorShuffle_iff e0 cv r (ρOf u) (vOf u) (TOf u)
      (ρOf v) (vOf v) (TOf v) _).mp
      (satisfiesTadmorShuffle_msEcKepFlux e0 cv r (hadm u hu) (hadm v hv))

/-- Recovery of the species density vector `(\rho_1, \dots, \rho_{N_s})` from a conservative
multi-species Euler state vector `u : Fin (s + 3) → ℝ`, setting `\rho_{N_s} = u_0 - \sum_{k=1}^s
u_{k+3}` (`introduction.tex:5-9`). -/
def conservativeSpeciesRho {s : ℕ} (u : Fin (s + 3) → ℝ) : Fin (s + 1) → ℝ :=
  Fin.snoc (fun k : Fin s ↦ u k.succ.succ.succ) (u 0 - ∑ k : Fin s, u k.succ.succ.succ)

@[simp]
theorem conservativeSpeciesRho_castSucc {s : ℕ} (u : Fin (s + 3) → ℝ) (k : Fin s) :
    conservativeSpeciesRho u k.castSucc = u k.succ.succ.succ := by
  simp [conservativeSpeciesRho]

@[simp]
theorem conservativeSpeciesRho_last {s : ℕ} (u : Fin (s + 3) → ℝ) :
    conservativeSpeciesRho u (Fin.last s) = u 0 - ∑ k : Fin s, u k.succ.succ.succ := by
  simp [conservativeSpeciesRho]

/-- Recovery of the fluid velocity `v = (\rho v) / \rho = u_1 / u_0` from a conservative state
vector `u : Fin (s + 3) → ℝ` (`introduction.tex:5`). -/
noncomputable def conservativeVel {s : ℕ} (u : Fin (s + 3) → ℝ) : ℝ := u 1 / u 0

@[simp, grind =]
theorem conservativeVel_apply {s : ℕ} (u : Fin (s + 3) → ℝ) :
    conservativeVel u = u 1 / u 0 := by rfl

/-- Recovery of the temperature `T` from a conservative state vector `u : Fin (s + 3) → ℝ` via
the calorically perfect gas internal energy equation `u_2 - (1/2) u_0 (u_1 / u_0)^2 =
\sum_k \rho_k (e_{0,k} + c_{v,k} T)` (`introduction.tex:5-17`). -/
noncomputable def conservativeTemp {s : ℕ} (e0 cv : Fin (s + 1) → ℝ)
    (u : Fin (s + 3) → ℝ) : ℝ :=
  (u 2 - (1 / 2 : ℝ) * u 0 * (u 1 / u 0) ^ 2 -
      ∑ k : Fin (s + 1), conservativeSpeciesRho u k * e0 k) /
    (∑ k : Fin (s + 1), conservativeSpeciesRho u k * cv k)

@[simp, grind =]
theorem conservativeTemp_apply {s : ℕ} (e0 cv : Fin (s + 1) → ℝ) (u : Fin (s + 3) → ℝ) :
    conservativeTemp e0 cv u =
      (u 2 - (1 / 2 : ℝ) * u 0 * (u 1 / u 0) ^ 2 -
          ∑ k : Fin (s + 1), conservativeSpeciesRho u k * e0 k) /
        (∑ k : Fin (s + 1), conservativeSpeciesRho u k * cv k) := by rfl

/-- Admissible conservative state set `Ω ⊆ Fin (s + 3) → ℝ` consisting of conservative vectors
whose recovered species densities and temperature are strictly positive. -/
def admissibleConservativeStateSet {s : ℕ} (e0 cv : Fin (s + 1) → ℝ) :
    Set (Fin (s + 3) → ℝ) :=
  {u | IsAdmissiblePrimitiveState (conservativeSpeciesRho u) (conservativeTemp e0 cv u)}

@[simp, grind =]
theorem mem_admissibleConservativeStateSet_iff {s : ℕ} (e0 cv : Fin (s + 1) → ℝ)
    (u : Fin (s + 3) → ℝ) :
    u ∈ admissibleConservativeStateSet e0 cv ↔
      IsAdmissiblePrimitiveState (conservativeSpeciesRho u) (conservativeTemp e0 cv u) := by rfl

/-- Primitive species densities are recovered identically from `conservativeState`. -/
theorem conservativeSpeciesRho_conservativeState {s : ℕ} (e0 cv ρ : Fin (s + 1) → ℝ)
    (v T : ℝ) :
    conservativeSpeciesRho (conservativeState e0 cv ρ v T) = ρ := by
  ext k
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simp only [conservativeSpeciesRho_last, conservativeState_zero, conservativeState_species,
      mixtureDensity_apply, Fin.sum_univ_castSucc]
    ring
  · simp only [conservativeSpeciesRho_castSucc, conservativeState_species]

/-- Primitive velocity is recovered identically from `conservativeState` for admissible states. -/
theorem conservativeVel_conservativeState {s : ℕ} (e0 cv : Fin (s + 1) → ℝ)
    {ρ : Fin (s + 1) → ℝ} (v : ℝ) {T : ℝ} (h : IsAdmissiblePrimitiveState ρ T) :
    conservativeVel (conservativeState e0 cv ρ v T) = v := by
  rw [conservativeVel_apply, conservativeState_zero, conservativeState_one,
    mul_div_cancel_left₀ v (ne_of_gt h.mixtureDensity_pos)]

/-- Primitive temperature is recovered identically from `conservativeState` for admissible states
with positive constant-volume specific heats `c_{v,k} > 0`. -/
theorem conservativeTemp_conservativeState {s : ℕ} (e0 cv : Fin (s + 1) → ℝ)
    {ρ : Fin (s + 1) → ℝ} (v : ℝ) {T : ℝ} (h : IsAdmissiblePrimitiveState ρ T)
    (hcv : ∀ k : Fin (s + 1), 0 < cv k) :
    conservativeTemp e0 cv (conservativeState e0 cv ρ v T) = T := by
  have hρ_ne : mixtureDensity ρ ≠ 0 := ne_of_gt h.mixtureDensity_pos
  have hcv_pos : 0 < ∑ k : Fin (s + 1), ρ k * cv k :=
    Finset.sum_pos (fun k _ ↦ mul_pos (h.rho_pos k) (hcv k)) Finset.univ_nonempty
  rw [conservativeTemp_apply, conservativeSpeciesRho_conservativeState,
    conservativeState_zero, conservativeState_one, conservativeState_two,
    mul_div_cancel_left₀ v hρ_ne, totalEnergyDensity_apply, mixtureInternalEnergyDensity_apply]
  have hnum :
      (∑ k : Fin (s + 1), ρ k * speciesInternalEnergy e0 cv T k) +
          (1 / 2 : ℝ) * mixtureDensity ρ * v ^ 2 -
          (1 / 2 : ℝ) * mixtureDensity ρ * v ^ 2 -
          ∑ k : Fin (s + 1), ρ k * e0 k =
        (∑ k : Fin (s + 1), ρ k * cv k) * T := by
    rw [add_sub_cancel_right, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [speciesInternalEnergy_apply]; ring
  rw [hnum, mul_div_cancel_left₀ T (ne_of_gt hcv_pos)]

/-- Every admissible primitive state maps under `conservativeState` into
`admissibleConservativeStateSet e0 cv` whenever `c_{v,k} > 0`. -/
theorem conservativeState_mem_admissibleConservativeStateSet {s : ℕ} (e0 cv : Fin (s + 1) → ℝ)
    {ρ : Fin (s + 1) → ℝ} (v : ℝ) {T : ℝ} (h : IsAdmissiblePrimitiveState ρ T)
    (hcv : ∀ k : Fin (s + 1), 0 < cv k) :
    conservativeState e0 cv ρ v T ∈ admissibleConservativeStateSet e0 cv := by
  rw [mem_admissibleConservativeStateSet_iff,
    conservativeSpeciesRho_conservativeState,
    conservativeTemp_conservativeState e0 cv v h hcv]
  exact h

/-- **Concrete conservative-variable EC theorem**: on the concrete admissible conservative state
domain `admissibleConservativeStateSet e0 cv ⊆ Fin (s + 3) → ℝ`,
`\mathbf{f}^{\text{MS}_{\text{EC/KEP}}}` satisfies the canonical
`NumericalAnalysis.SummationByParts.IsEntropyConservativeFlux` predicate directly on conservative
vectors `uL, uR : Fin (s + 3) → ℝ`. -/
theorem isEntropyConservativeFlux_msEcKepFlux_conservative {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ) :
    IsEntropyConservativeFlux (admissibleConservativeStateSet e0 cv)
      (fun u ↦ eulerPhysicalFlux e0 cv r (conservativeSpeciesRho u) (conservativeVel u)
        (conservativeTemp e0 cv u))
      (fun u ↦ -(∑ k : Fin (s + 1), conservativeSpeciesRho u k *
        (speciesEntropy cv r (conservativeSpeciesRho u) (conservativeTemp e0 cv u) k +
          speciesCp cv r k) * conservativeVel u))
      (fun u ↦ entropyVar e0 cv r (conservativeSpeciesRho u) (conservativeVel u)
        (conservativeTemp e0 cv u))
      (fun uL uR ↦ msEcKepFlux e0 cv r (conservativeSpeciesRho uL) (conservativeVel uL)
        (conservativeTemp e0 cv uL) (conservativeSpeciesRho uR) (conservativeVel uR)
        (conservativeTemp e0 cv uR)) :=
  isEntropyConservativeFlux_of_msEcKepFlux e0 cv r (admissibleConservativeStateSet e0 cv)
    conservativeSpeciesRho conservativeVel (conservativeTemp e0 cv) _ _ _ _
    (fun _ hu ↦ hu) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)

/-! ### Single-Species Reduction to Ranocha's EC/KEP Flux (`flux-derivation.tex:58`) -/

/-- Ranocha's single-species (`Ns = 1`) calorically perfect gas EC/KEP energy flux
`f_{\rho E}^{\text{Ranocha}} = (e_0 + c_v / (1/T)^{\ln} + (1/2) v_L v_R) \rho^{\ln} \bar{v} +
\overline{P} \bar{v} - (1/4) [P] [v]` (`flux-derivation.tex:58`). -/
noncomputable def ranochaSingleSpeciesEnergyFlux (e0 cv r ρL vL TL ρR vR TR : ℝ) : ℝ :=
  (e0 + cv / Real.logMean (1 / TL) (1 / TR) + (1 / 2 : ℝ) * twoPointProd vL vR) *
    Real.logMean ρL ρR * twoPointArith vL vR +
    twoPointArith (ρL * r * TL) (ρR * r * TR) * twoPointArith vL vR -
    (1 / 4 : ℝ) * twoPointJump (ρL * r * TL) (ρR * r * TR) * twoPointJump vL vR

theorem ranochaSingleSpeciesEnergyFlux_def (e0 cv r ρL vL TL ρR vR TR : ℝ) :
    ranochaSingleSpeciesEnergyFlux e0 cv r ρL vL TL ρR vR TR =
      (e0 + cv / Real.logMean (1 / TL) (1 / TR) + (1 / 2 : ℝ) * twoPointProd vL vR) *
        Real.logMean ρL ρR * twoPointArith vL vR +
        twoPointArith (ρL * r * TL) (ρR * r * TR) * twoPointArith vL vR -
        (1 / 4 : ℝ) * twoPointJump (ρL * r * TL) (ρR * r * TR) * twoPointJump vL vR := by rfl

@[simp, grind =]
theorem ranochaSingleSpeciesEnergyFlux_apply (e0 cv r ρL vL TL ρR vR TR : ℝ) :
    ranochaSingleSpeciesEnergyFlux e0 cv r ρL vL TL ρR vR TR =
      (e0 + cv / Real.logMean (1 / TL) (1 / TR) + (1 / 2 : ℝ) * twoPointProd vL vR) *
        Real.logMean ρL ρR * twoPointArith vL vR +
        twoPointArith (ρL * r * TL) (ρR * r * TR) * twoPointArith vL vR -
        (1 / 4 : ℝ) * twoPointJump (ρL * r * TL) (ρR * r * TR) * twoPointJump vL vR := by rfl

/-- **Single-species reduction (`s = 0`, `Ns = 1`, `flux-derivation.tex:58`)**:
When `s = 0` (`Ns = 1`), `msEcKepEnergyFlux` reduces identically to Ranocha's single-species
calorically perfect gas EC/KEP energy flux `ranochaSingleSpeciesEnergyFlux`. -/
theorem msEcKepEnergyFlux_singleSpecies_eq_ranocha
    (e0 cv r ρL : Fin 1 → ℝ) (vL TL : ℝ) (ρR : Fin 1 → ℝ) (vR TR : ℝ) :
    msEcKepEnergyFlux e0 cv r ρL vL TL ρR vR TR =
      ranochaSingleSpeciesEnergyFlux (e0 0) (cv 0) (r 0) (ρL 0) vL TL (ρR 0) vR TR := by
  rw [msEcKepEnergyFlux_apply, ranochaSingleSpeciesEnergyFlux_apply,
    pressure_apply, pressure_apply, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
  have hvel : e0 0 + cv 0 / Real.logMean (1 / TL) (1 / TR) -
      (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2) + (twoPointArith vL vR) ^ 2 =
      e0 0 + cv 0 / Real.logMean (1 / TL) (1 / TR) + (1 / 2 : ℝ) * twoPointProd vL vR := by
    linarith [twoPointArith_sq_sub_half_sq vL vR]
  rw [hvel]

end Papers.arxiv_2609_13503
