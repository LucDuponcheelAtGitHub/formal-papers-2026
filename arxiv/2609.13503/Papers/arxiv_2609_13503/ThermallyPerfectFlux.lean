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

public import Papers.arxiv_2609_13503.EcKepFlux

/-!
# Thermally Perfect Gas Multi-Species EC/KEP Two-Point Flux

This module formalizes Subsection 2.1 (`flux-derivation.tex:60-82`, Eq. 19) of Srinivasan and
Nadarajah (`arXiv:2609.13503v1`) on the thermally perfect gas (TPG) extension
`\mathbf{f}^{\text{MS}_{\text{EC/KEP}}, \text{TPG}}`, including the polynomial temperature
averaging operators `f_1(T), \dots, f_5(T)`, TPG thermodynamics and entropy variables, exact
reduction to the CPG derivation via effective species parameters, and counterexample/repair
analysis for the omitted `+(\bar{v})^2` term in the printed Eq. (19).

## Main declarations

* `tpgTempAvg`, `tpgTempAvg_comm`, `tpgTempAvg_self`, `tpgTempAvg_mul_twoPointJump`,
  `tpgTempAvg_mul_twoPointProd_mul_twoPointJump_inv`: temperature averaging operators
  `f_1(T), \dots, f_5(T)` and their exact divided-difference power-jump identities
  (`flux-derivation.tex:75-80`).
* `tpgHref`, `tpgSpeciesInternalEnergy`, `tpgMixtureInternalEnergyDensity`,
  `tpgTotalEnergyDensity`, `tpgEulerPhysicalFlux`, `tpgSpeciesEntropy`, `tpgSpeciesGibbs`,
  `twoPointJump_tpgSpeciesGibbs_div_temp`, `tpgEntropyVar`, `tpgTadmorShuffleResidual`,
  `SatisfiesTpgTadmorShuffle`: thermally perfect gas (TPG) thermodynamics and Tadmor shuffle
  condition (`flux-derivation.tex:60-82`).
* `msEcKepTpgEnergyFluxVerbatim`, `msEcKepTpgFluxVerbatim`: verbatim printed Eq. (19) TPG flux
  (`flux-derivation.tex:63-73`).
* `msEcKepTpgEnergyFlux`, `msEcKepTpgFlux`, `msEcKepTpgFlux_eq_msEcKepFlux_eff`,
  `msEcKepTpgFlux_zero_poly_eq_msEcKepFlux`, `msEcKepTpgFlux_self`, `msEcKepTpgFlux_symm`,
  `tpgTadmorShuffleResidual_msEcKepTpgFlux_eq_zero`, `satisfiesTpgTadmorShuffle_msEcKepTpgFlux`,
  `satisfiesJamesonKEP_msEcKepTpgFlux`: repaired Eq. (19) TPG EC/KEP flux with `+(\bar{v})^2`
  restored, together with its consistency, symmetry, EC, and KEP theorems.
* `tpgTadmorShuffleResidual_msEcKepTpgFluxVerbatim`,
  `msEcKepTpgFluxVerbatim_errata_counterexample`,
  `msEcKepTpgFluxVerbatim_twoSpecies_errata_counterexample`: exact Tadmor residual and concrete
  counterexamples for the omitted `+(\bar{v})^2` term in printed Eq. (19).

## Source correspondence

* `flux-derivation.tex`:
  - `flux-derivation.tex:60-82` (Subsection 2.1, Eq. 19): `tpgTempAvg`, `tpgHref`,
    `tpgSpeciesInternalEnergy`, `tpgSpeciesEntropy`, `tpgSpeciesGibbs`, `tpgEntropyVar`,
    `msEcKepTpgFluxVerbatim`, `msEcKepTpgFlux`, `satisfiesTpgTadmorShuffle_msEcKepTpgFlux`,
    `satisfiesJamesonKEP_msEcKepTpgFlux`,
    `msEcKepTpgFluxVerbatim_errata_counterexample`,
    `msEcKepTpgFluxVerbatim_twoSpecies_errata_counterexample`.

## Formalization Notes

* `flux-derivation.tex:68` (Eq. 19, thermally perfect gas energy
  flux `f_3`): In the printed formula for `\mathbf{f}^{\text{MS}_{\text{EC/KEP}}, \text{TPG}}`,
  the kinetic-energy velocity-square term `+(\bar{v})^2` inside the species sum (present in the
  calorically perfect gas formula Eq. 18 at `flux-derivation.tex:52`) is omitted, leaving only
  `-(1/2)\overline{v^2}`. Both the verbatim printed formula (`msEcKepTpgFluxVerbatim`) and the
  repaired formula with `+(\bar{v})^2` restored (`msEcKepTpgFlux`) are formalized; theorems
  `msEcKepTpgFluxVerbatim_errata_counterexample` and
  `msEcKepTpgFluxVerbatim_twoSpecies_errata_counterexample` demonstrate on concrete admissible
  single-species and 2-species states that the verbatim formula leaves a nonzero Tadmor shuffle
  residual `[1/T](\bar{v})^2 f_1 \ne 0` and fails diagonal consistency by `-\rho v^3 \ne 0`,
  whereas `msEcKepTpgFlux` satisfies both `SatisfiesTpgTadmorShuffle` and diagonal consistency.
-/

public section

namespace Papers.arxiv_2609_13503

open Real NumericalAnalysis.SummationByParts

/-! ### Temperature Averaging Operators `f_1(T), \dots, f_5(T)` (`flux-derivation.tex:75-80`) -/

/-- The five two-point temperature averaging operators `f_1(T), \dots, f_5(T)` indexed by
`p : Fin 5` (corresponding to `p_paper = p.val + 1 \in \{1, 2, 3, 4, 5\}`) for the thermally
perfect gas polynomial specific heat expansion (`flux-derivation.tex:75-80`). -/
noncomputable def tpgTempAvg : Fin 5 → ℝ → ℝ → ℝ
  | ⟨0, _⟩, _, _ => 1
  | ⟨1, _⟩, TL, TR => 2 * twoPointArith TL TR
  | ⟨2, _⟩, TL, TR =>
      twoPointArith (TL ^ 2) (TR ^ 2) + 2 * twoPointArith TL TR * twoPointArith TL TR
  | ⟨3, _⟩, TL, TR => 4 * twoPointArith (TL ^ 2) (TR ^ 2) * twoPointArith TL TR
  | ⟨4, _⟩, TL, TR =>
      2 * twoPointArith (TL ^ 3) (TR ^ 3) * twoPointArith TL TR +
        twoPointArith (TL ^ 2) (TR ^ 2) * twoPointArith (TL ^ 2) (TR ^ 2) +
        2 * twoPointArith (TL ^ 2) (TR ^ 2) * twoPointArith TL TR * twoPointArith TL TR

@[simp, grind =]
theorem tpgTempAvg_zero (TL TR : ℝ) : tpgTempAvg 0 TL TR = 1 := by rfl

@[simp, grind =]
theorem tpgTempAvg_one (TL TR : ℝ) : tpgTempAvg 1 TL TR = 2 * twoPointArith TL TR := by rfl

@[simp, grind =]
theorem tpgTempAvg_two (TL TR : ℝ) :
    tpgTempAvg 2 TL TR =
      twoPointArith (TL ^ 2) (TR ^ 2) + 2 * twoPointArith TL TR * twoPointArith TL TR := by rfl

@[simp, grind =]
theorem tpgTempAvg_three (TL TR : ℝ) :
    tpgTempAvg 3 TL TR = 4 * twoPointArith (TL ^ 2) (TR ^ 2) * twoPointArith TL TR := by rfl

@[simp, grind =]
theorem tpgTempAvg_four (TL TR : ℝ) :
    tpgTempAvg 4 TL TR =
      2 * twoPointArith (TL ^ 3) (TR ^ 3) * twoPointArith TL TR +
        twoPointArith (TL ^ 2) (TR ^ 2) * twoPointArith (TL ^ 2) (TR ^ 2) +
        2 * twoPointArith (TL ^ 2) (TR ^ 2) * twoPointArith TL TR * twoPointArith TL TR := by rfl

/-- Symmetry of the TPG temperature averaging operators `f_p(T_L, T_R) = f_p(T_R, T_L)`. -/
theorem tpgTempAvg_comm (p : Fin 5) (TL TR : ℝ) : tpgTempAvg p TL TR = tpgTempAvg p TR TL := by
  fin_cases p <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, tpgTempAvg_zero, tpgTempAvg_one,
      tpgTempAvg_two, tpgTempAvg_three, tpgTempAvg_four, twoPointArith_comm]

/-- Diagonal evaluation of the TPG temperature averaging operators:
`f_p(T, T) = (p + 1) T^p` for `p : Fin 5` (`f_m(T, T) = m T^{m-1}` for `m = 1, \dots, 5`). -/
@[simp]
theorem tpgTempAvg_self (p : Fin 5) (T : ℝ) :
    tpgTempAvg p T T = ((p.val + 1 : ℕ) : ℝ) * T ^ p.val := by
  fin_cases p <;>
    { simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, tpgTempAvg_zero, tpgTempAvg_one,
        tpgTempAvg_two, tpgTempAvg_three, tpgTempAvg_four, twoPointArith_self, Nat.cast_add,
        Nat.cast_one, Nat.cast_ofNat]
      ring }

/-- **Divided-difference power-jump identity for `f_1(T), \dots, f_5(T)`
(`flux-derivation.tex:75-80`)**:
For each `p : Fin 5`, `f_{p+1}(T_L, T_R) [T] = [T^{p+1}]`. -/
theorem tpgTempAvg_mul_twoPointJump (p : Fin 5) (TL TR : ℝ) :
    tpgTempAvg p TL TR * twoPointJump TL TR =
      twoPointJump (TL ^ (p.val + 1)) (TR ^ (p.val + 1)) := by
  fin_cases p <;>
    { simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, tpgTempAvg_zero, tpgTempAvg_one,
        tpgTempAvg_two, tpgTempAvg_three, tpgTempAvg_four, twoPointJump_apply, twoPointArith_apply]
      ring }

/-- **Inverse-temperature jump identity for `(f_p(T) T^\times) [1/T]`
(`flux-derivation.tex:68-80`)**:
For `T_L \ne 0` and `T_R \ne 0`, `(f_{p+1}(T_L, T_R) T^\times) [1/T] = -[T^{p+1}]`. -/
theorem tpgTempAvg_mul_twoPointProd_mul_twoPointJump_inv (p : Fin 5) {TL TR : ℝ}
    (hTL : TL ≠ 0) (hTR : TR ≠ 0) :
    (tpgTempAvg p TL TR * twoPointProd TL TR) * twoPointJump (1 / TL) (1 / TR) =
      -twoPointJump (TL ^ (p.val + 1)) (TR ^ (p.val + 1)) := by
  have hne : twoPointProd TL TR ≠ 0 := by rw [twoPointProd_apply]; exact mul_ne_zero hTL hTR
  rw [twoPointJump_inv hTL hTR, ← tpgTempAvg_mul_twoPointJump p TL TR]
  simp only [twoPointProd_apply] at hne ⊢
  field_simp

/-! ### Thermally Perfect Gas Thermodynamics and Entropy Variables -/

/-- Reference enthalpy `h_{k,\text{ref}} = h_{k,0} - h_k(T_{\text{ref}})` of species `k`
(`flux-derivation.tex:74`). -/
def tpgHref {s : ℕ} (h0 hTref : Fin (s + 1) → ℝ) (k : Fin (s + 1)) : ℝ := h0 k - hTref k

theorem tpgHref_def {s : ℕ} (h0 hTref : Fin (s + 1) → ℝ) (k : Fin (s + 1)) :
    tpgHref h0 hTref k = h0 k - hTref k := by rfl

@[simp, grind =]
theorem tpgHref_apply {s : ℕ} (h0 hTref : Fin (s + 1) → ℝ) (k : Fin (s + 1)) :
    tpgHref h0 hTref k = h0 k - hTref k := by rfl

/-- Thermally perfect gas (TPG) polynomial specific internal energy of species `k`:
`e_k^{\text{TPG}}(T) = h_{k,\text{ref}} + (a_{0,k} - r_k) T +
\sum_{p=1}^5 \frac{a_{p,k}}{p+1} T^{p+1}` (`flux-derivation.tex:68-74`). -/
noncomputable def tpgSpeciesInternalEnergy {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ) (T : ℝ) (k : Fin (s + 1)) :
    ℝ :=
  hRef k + (a0 k - r k) * T + ∑ p : Fin 5, aPoly p k / ((p.val + 2 : ℕ) : ℝ) * T ^ (p.val + 2)

theorem tpgSpeciesInternalEnergy_def {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ) (T : ℝ) (k : Fin (s + 1)) :
    tpgSpeciesInternalEnergy hRef a0 r aPoly T k =
      hRef k + (a0 k - r k) * T +
        ∑ p : Fin 5, aPoly p k / ((p.val + 2 : ℕ) : ℝ) * T ^ (p.val + 2) := by rfl

@[simp, grind =]
theorem tpgSpeciesInternalEnergy_apply {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ) (T : ℝ) (k : Fin (s + 1)) :
    tpgSpeciesInternalEnergy hRef a0 r aPoly T k =
      hRef k + (a0 k - r k) * T +
        ∑ p : Fin 5, aPoly p k / ((p.val + 2 : ℕ) : ℝ) * T ^ (p.val + 2) := by rfl

/-- Mixture internal energy density `\rho e^{\text{TPG}} = \sum_{k=1}^{N_s} \rho_k e_k^{\text{TPG}}`
for a thermally perfect gas. -/
noncomputable def tpgMixtureInternalEnergyDensity {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρ : Fin (s + 1) → ℝ) (T : ℝ) : ℝ :=
  ∑ k : Fin (s + 1), ρ k * tpgSpeciesInternalEnergy hRef a0 r aPoly T k

theorem tpgMixtureInternalEnergyDensity_def {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρ : Fin (s + 1) → ℝ) (T : ℝ) :
    tpgMixtureInternalEnergyDensity hRef a0 r aPoly ρ T =
      ∑ k : Fin (s + 1), ρ k * tpgSpeciesInternalEnergy hRef a0 r aPoly T k := by rfl

@[simp, grind =]
theorem tpgMixtureInternalEnergyDensity_apply {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρ : Fin (s + 1) → ℝ) (T : ℝ) :
    tpgMixtureInternalEnergyDensity hRef a0 r aPoly ρ T =
      ∑ k : Fin (s + 1), ρ k * tpgSpeciesInternalEnergy hRef a0 r aPoly T k := by rfl

/-- Total energy density `\rho E^{\text{TPG}} = \rho e^{\text{TPG}} + (1/2) \rho v^2` for a
thermally perfect gas. -/
noncomputable def tpgTotalEnergyDensity {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρ : Fin (s + 1) → ℝ) (v T : ℝ) : ℝ :=
  tpgMixtureInternalEnergyDensity hRef a0 r aPoly ρ T + (1 / 2 : ℝ) * mixtureDensity ρ * v ^ 2

theorem tpgTotalEnergyDensity_def {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρ : Fin (s + 1) → ℝ) (v T : ℝ) :
    tpgTotalEnergyDensity hRef a0 r aPoly ρ v T =
      tpgMixtureInternalEnergyDensity hRef a0 r aPoly ρ T +
        (1 / 2 : ℝ) * mixtureDensity ρ * v ^ 2 := by rfl

@[simp, grind =]
theorem tpgTotalEnergyDensity_apply {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρ : Fin (s + 1) → ℝ) (v T : ℝ) :
    tpgTotalEnergyDensity hRef a0 r aPoly ρ v T =
      tpgMixtureInternalEnergyDensity hRef a0 r aPoly ρ T +
        (1 / 2 : ℝ) * mixtureDensity ρ * v ^ 2 := by rfl

/-- Physical Euler flux vector `\bm{f}^{\text{TPG}}` for a thermally perfect gas mixture. -/
noncomputable def tpgEulerPhysicalFlux {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρ : Fin (s + 1) → ℝ) (v T : ℝ) : Fin (s + 3) → ℝ :=
  msVec (mixtureDensity ρ * v) (mixtureDensity ρ * v ^ 2 + pressure r ρ T)
    ((tpgTotalEnergyDensity hRef a0 r aPoly ρ v T + pressure r ρ T) * v)
    (fun k : Fin s ↦ ρ k.castSucc * v)

theorem tpgEulerPhysicalFlux_def {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρ : Fin (s + 1) → ℝ) (v T : ℝ) :
    tpgEulerPhysicalFlux hRef a0 r aPoly ρ v T =
      msVec (mixtureDensity ρ * v) (mixtureDensity ρ * v ^ 2 + pressure r ρ T)
        ((tpgTotalEnergyDensity hRef a0 r aPoly ρ v T + pressure r ρ T) * v)
        (fun k : Fin s ↦ ρ k.castSucc * v) := by rfl

/-- Thermally perfect gas specific entropy of species `k`:
`s_k^{\text{TPG}}(\rho_k, T) = (a_{0,k} - r_k) \ln T +
\sum_{p=1}^5 \frac{a_{p,k}}{p} T^p - r_k \ln \rho_k`. -/
noncomputable def tpgSpeciesEntropy {s : ℕ}
    (a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρ : Fin (s + 1) → ℝ) (T : ℝ) (k : Fin (s + 1)) : ℝ :=
  (a0 k - r k) * Real.log T +
    (∑ p : Fin 5, aPoly p k / ((p.val + 1 : ℕ) : ℝ) * T ^ (p.val + 1)) - r k * Real.log (ρ k)

theorem tpgSpeciesEntropy_def {s : ℕ}
    (a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρ : Fin (s + 1) → ℝ) (T : ℝ) (k : Fin (s + 1)) :
    tpgSpeciesEntropy a0 r aPoly ρ T k =
      (a0 k - r k) * Real.log T +
        (∑ p : Fin 5, aPoly p k / ((p.val + 1 : ℕ) : ℝ) * T ^ (p.val + 1)) -
        r k * Real.log (ρ k) := by rfl

@[simp, grind =]
theorem tpgSpeciesEntropy_apply {s : ℕ}
    (a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρ : Fin (s + 1) → ℝ) (T : ℝ) (k : Fin (s + 1)) :
    tpgSpeciesEntropy a0 r aPoly ρ T k =
      (a0 k - r k) * Real.log T +
        (∑ p : Fin 5, aPoly p k / ((p.val + 1 : ℕ) : ℝ) * T ^ (p.val + 1)) -
        r k * Real.log (ρ k) := by rfl

/-- Reduced species Gibbs function `g_k^{\text{TPG}}(\rho_k, T)` for a thermally perfect gas:
`g_k^{\text{TPG}} = h_{k,\text{ref}} - T ((a_{0,k} - r_k)\ln T +
\sum_{p=1}^5 \frac{a_{p,k}}{p(p+1)} T^p - r_k \ln \rho_k)` (`flux-derivation.tex:68-74`). -/
noncomputable def tpgSpeciesGibbs {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρ : Fin (s + 1) → ℝ) (T : ℝ) (k : Fin (s + 1)) : ℝ :=
  hRef k - T * ((a0 k - r k) * Real.log T +
    (∑ p : Fin 5, aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) * T ^ (p.val + 1)) -
    r k * Real.log (ρ k))

theorem tpgSpeciesGibbs_def {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρ : Fin (s + 1) → ℝ) (T : ℝ) (k : Fin (s + 1)) :
    tpgSpeciesGibbs hRef a0 r aPoly ρ T k =
      hRef k - T * ((a0 k - r k) * Real.log T +
        (∑ p : Fin 5,
          aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) * T ^ (p.val + 1)) -
        r k * Real.log (ρ k)) := by rfl

@[simp, grind =]
theorem tpgSpeciesGibbs_apply {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρ : Fin (s + 1) → ℝ) (T : ℝ) (k : Fin (s + 1)) :
    tpgSpeciesGibbs hRef a0 r aPoly ρ T k =
      hRef k - T * ((a0 k - r k) * Real.log T +
        (∑ p : Fin 5,
          aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) * T ^ (p.val + 1)) -
        r k * Real.log (ρ k)) := by rfl

/-- Thermodynamic relation `e_k^{\text{TPG}} - T s_k^{\text{TPG}} = g_k^{\text{TPG}} +
(a_{0,k} - r_k) T` connecting TPG internal energy, entropy, and reduced Gibbs function. -/
theorem tpgSpeciesInternalEnergy_sub_temp_mul_tpgSpeciesEntropy {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρ : Fin (s + 1) → ℝ) (T : ℝ) (k : Fin (s + 1)) :
    tpgSpeciesInternalEnergy hRef a0 r aPoly T k - T * tpgSpeciesEntropy a0 r aPoly ρ T k =
      tpgSpeciesGibbs hRef a0 r aPoly ρ T k + (a0 k - r k) * T := by
  rw [tpgSpeciesInternalEnergy_apply, tpgSpeciesEntropy_apply, tpgSpeciesGibbs_apply]
  have hpoly :
      (∑ p : Fin 5, aPoly p k / ((p.val + 2 : ℕ) : ℝ) * T ^ (p.val + 2)) -
        T * (∑ p : Fin 5, aPoly p k / ((p.val + 1 : ℕ) : ℝ) * T ^ (p.val + 1)) =
      -T * (∑ p : Fin 5,
        aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) * T ^ (p.val + 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hp1 : ((p.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hp2 : ((p.val + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; rw [pow_succ T (p.val + 1)]; field_simp; ring
  linarith [hpoly]

/-- Two-point jump of the TPG reduced Gibbs ratio `g_k^{\text{TPG}} / T` in terms of the
temperature averaging operators `f_1(T), \dots, f_5(T)` (`flux-derivation.tex:68-80`):
`[g_k^{\text{TPG}} / T] = [1/T] (h_{k,\text{ref}} + (a_{0,k} - r_k) / (1/T)^{\ln} +
\sum_{p=1}^5 \frac{a_{p,k}}{p(p+1)} (f_p(T) T^\times)) + [\rho_k] (r_k / \rho_k^{\ln})`. -/
theorem twoPointJump_tpgSpeciesGibbs_div_temp {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    {ρL ρR : Fin (s + 1) → ℝ} {TL TR : ℝ}
    (hL : IsAdmissiblePrimitiveState ρL TL) (hR : IsAdmissiblePrimitiveState ρR TR)
    (k : Fin (s + 1)) :
    twoPointJump (tpgSpeciesGibbs hRef a0 r aPoly ρL TL k / TL)
        (tpgSpeciesGibbs hRef a0 r aPoly ρR TR k / TR) =
      twoPointJump (1 / TL) (1 / TR) *
        (hRef k + (a0 k - r k) / Real.logMean (1 / TL) (1 / TR) +
          ∑ p : Fin 5, aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
              (tpgTempAvg p TL TR * twoPointProd TL TR)) +
        twoPointJump (ρL k) (ρR k) * (r k / Real.logMean (ρL k) (ρR k)) := by
  have hTL : TL ≠ 0 := ne_of_gt hL.temp_pos
  have hTR : TR ≠ 0 := ne_of_gt hR.temp_pos
  have hdiv : ∀ (h a t : ℝ), t ≠ 0 → (h - t * a) / t = h * (1 / t) - a := by
    intro h a t ht; field_simp
  have hsplit :
      twoPointJump (tpgSpeciesGibbs hRef a0 r aPoly ρL TL k / TL)
          (tpgSpeciesGibbs hRef a0 r aPoly ρR TR k / TR) =
        hRef k * twoPointJump (1 / TL) (1 / TR) +
          (a0 k - r k) * (-twoPointJump (Real.log TL) (Real.log TR)) +
          (-(∑ p : Fin 5, aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
                twoPointJump (TL ^ (p.val + 1)) (TR ^ (p.val + 1)))) +
          r k * twoPointJump (Real.log (ρL k)) (Real.log (ρR k)) := by
    rw [twoPointJump_apply, tpgSpeciesGibbs_apply, tpgSpeciesGibbs_apply,
      hdiv _ _ TL hTL, hdiv _ _ TR hTR]
    simp only [twoPointJump_apply]
    have hpoly_sub :
        (∑ p : Fin 5, aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
            TL ^ (p.val + 1)) -
        (∑ p : Fin 5, aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
            TR ^ (p.val + 1)) =
        ∑ p : Fin 5, aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
            (TL ^ (p.val + 1) - TR ^ (p.val + 1)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ ↦ by ring
    linarith [hpoly_sub]
  have hpoly_jump :
      -(∑ p : Fin 5, aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
            twoPointJump (TL ^ (p.val + 1)) (TR ^ (p.val + 1))) =
        twoPointJump (1 / TL) (1 / TR) *
          ∑ p : Fin 5, aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
              (tpgTempAvg p TL TR * twoPointProd TL TR) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hp := tpgTempAvg_mul_twoPointProd_mul_twoPointJump_inv p hTL hTR
    calc
      -(aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
          twoPointJump (TL ^ (p.val + 1)) (TR ^ (p.val + 1)))
        = aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
            (-twoPointJump (TL ^ (p.val + 1)) (TR ^ (p.val + 1))) := by ring
      _ = twoPointJump (1 / TL) (1 / TR) *
            (aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
              (tpgTempAvg p TL TR * twoPointProd TL TR)) := by
            rw [← hp]; ring
  rw [hsplit, neg_twoPointJump_log_eq_div_logMean_inv hL.temp_pos hR.temp_pos,
    twoPointJump_log_eq_div_logMean (hL.rho_pos k) (hR.rho_pos k), hpoly_jump]
  ring

/-- The thermally perfect gas entropy variable vector `\bm{\eta}^{\text{TPG}}`. -/
noncomputable def tpgEntropyVar {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρ : Fin (s + 1) → ℝ) (v T : ℝ) : Fin (s + 3) → ℝ :=
  msVec ((tpgSpeciesGibbs hRef a0 r aPoly ρ T (Fin.last s) - v ^ 2 / 2) / T) (v / T) (-(1 / T))
    (fun k : Fin s ↦ (tpgSpeciesGibbs hRef a0 r aPoly ρ T k.castSucc -
      tpgSpeciesGibbs hRef a0 r aPoly ρ T (Fin.last s)) / T)

theorem tpgEntropyVar_def {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρ : Fin (s + 1) → ℝ) (v T : ℝ) :
    tpgEntropyVar hRef a0 r aPoly ρ v T =
      msVec ((tpgSpeciesGibbs hRef a0 r aPoly ρ T (Fin.last s) - v ^ 2 / 2) / T) (v / T) (-(1 / T))
        (fun k : Fin s ↦ (tpgSpeciesGibbs hRef a0 r aPoly ρ T k.castSucc -
          tpgSpeciesGibbs hRef a0 r aPoly ρ T (Fin.last s)) / T) := by rfl

/-- The TPG Tadmor shuffle residual `[\bm{\eta}^{\text{TPG}}]^T \mathbf{f}^* - [\mathcal{F}]`. -/
noncomputable def tpgTadmorShuffleResidual {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ)
    (fStar : Fin (s + 3) → ℝ) : ℝ :=
  (tpgEntropyVar hRef a0 r aPoly ρL vL TL - tpgEntropyVar hRef a0 r aPoly ρR vR TR) ⬝ᵥ fStar -
    twoPointJump (entropyPotential r ρL vL) (entropyPotential r ρR vR)

theorem tpgTadmorShuffleResidual_def {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ)
    (fStar : Fin (s + 3) → ℝ) :
    tpgTadmorShuffleResidual hRef a0 r aPoly ρL vL TL ρR vR TR fStar =
      (tpgEntropyVar hRef a0 r aPoly ρL vL TL - tpgEntropyVar hRef a0 r aPoly ρR vR TR) ⬝ᵥ fStar -
        twoPointJump (entropyPotential r ρL vL) (entropyPotential r ρR vR) := by rfl

@[simp, grind =]
theorem tpgTadmorShuffleResidual_apply {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ)
    (fStar : Fin (s + 3) → ℝ) :
    tpgTadmorShuffleResidual hRef a0 r aPoly ρL vL TL ρR vR TR fStar =
      (tpgEntropyVar hRef a0 r aPoly ρL vL TL - tpgEntropyVar hRef a0 r aPoly ρR vR TR) ⬝ᵥ fStar -
        twoPointJump (entropyPotential r ρL vL) (entropyPotential r ρR vR) := by rfl

/-- A two-point numerical flux vector `fStar : Fin (s + 3) → ℝ` satisfies the TPG Tadmor shuffle
condition if `[\bm{\eta}^{\text{TPG}}]^T \mathbf{f}^* = [\mathcal{F}]`. -/
def SatisfiesTpgTadmorShuffle {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ)
    (fStar : Fin (s + 3) → ℝ) : Prop :=
  (tpgEntropyVar hRef a0 r aPoly ρL vL TL - tpgEntropyVar hRef a0 r aPoly ρR vR TR) ⬝ᵥ fStar =
    twoPointJump (entropyPotential r ρL vL) (entropyPotential r ρR vR)

theorem satisfiesTpgTadmorShuffle_def {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ)
    (fStar : Fin (s + 3) → ℝ) :
    SatisfiesTpgTadmorShuffle hRef a0 r aPoly ρL vL TL ρR vR TR fStar =
      ((tpgEntropyVar hRef a0 r aPoly ρL vL TL -
          tpgEntropyVar hRef a0 r aPoly ρR vR TR) ⬝ᵥ fStar =
        twoPointJump (entropyPotential r ρL vL) (entropyPotential r ρR vR)) := by rfl

@[simp, grind =]
theorem satisfiesTpgTadmorShuffle_iff {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ)
    (fStar : Fin (s + 3) → ℝ) :
    SatisfiesTpgTadmorShuffle hRef a0 r aPoly ρL vL TL ρR vR TR fStar ↔
      (tpgEntropyVar hRef a0 r aPoly ρL vL TL - tpgEntropyVar hRef a0 r aPoly ρR vR TR) ⬝ᵥ fStar =
        twoPointJump (entropyPotential r ρL vL) (entropyPotential r ρR vR) := by rfl

/-- For any pair of admissible primitive states, the TPG entropy-variable jump
`tpgEntropyVar ... TL - tpgEntropyVar ... TR` coincides with the CPG entropy-variable jump
with effective reference energy
`e_{0,k}^{\text{eff}} = h_{k,\text{ref}} + \sum_{p=1}^5 \frac{a_{p,k}}{p(p+1)} (f_p(T) T^\times)`
and `c_{v,k}^{\text{eff}} = a_{0,k} - r_k`. -/
theorem tpgEntropyVar_sub_eq_entropyVar_sub {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    {ρL ρR : Fin (s + 1) → ℝ} {vL TL vR TR : ℝ}
    (hL : IsAdmissiblePrimitiveState ρL TL) (hR : IsAdmissiblePrimitiveState ρR TR) :
    tpgEntropyVar hRef a0 r aPoly ρL vL TL - tpgEntropyVar hRef a0 r aPoly ρR vR TR =
      entropyVar
        (fun k ↦ hRef k + ∑ p : Fin 5, aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
            (tpgTempAvg p TL TR * twoPointProd TL TR))
        (fun k ↦ a0 k - r k) r ρL vL TL -
      entropyVar
        (fun k ↦ hRef k + ∑ p : Fin 5, aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
            (tpgTempAvg p TL TR * twoPointProd TL TR))
        (fun k ↦ a0 k - r k) r ρR vR TR := by
  let e0Eff : Fin (s + 1) → ℝ := fun k ↦
    hRef k + ∑ p : Fin 5, aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
        (tpgTempAvg p TL TR * twoPointProd TL TR)
  let cvEff : Fin (s + 1) → ℝ := fun k ↦ a0 k - r k
  have hgibbs_jump : ∀ k : Fin (s + 1),
      tpgSpeciesGibbs hRef a0 r aPoly ρL TL k / TL -
        tpgSpeciesGibbs hRef a0 r aPoly ρR TR k / TR =
      speciesGibbs e0Eff cvEff r ρL TL k / TL - speciesGibbs e0Eff cvEff r ρR TR k / TR := by
    intro k
    rw [← twoPointJump_apply, ← twoPointJump_apply (speciesGibbs _ _ _ _ _ _ / TL),
      twoPointJump_tpgSpeciesGibbs_div_temp hRef a0 r aPoly hL hR k,
      twoPointJump_speciesGibbs_div_temp e0Eff cvEff r hL hR k]
    dsimp [e0Eff, cvEff]; ring
  rw [tpgEntropyVar_def, tpgEntropyVar_def, entropyVar_def, entropyVar_def,
    msVec_sub, msVec_sub, msVec_eq_iff]
  refine ⟨?_, rfl, rfl, fun k ↦ ?_⟩
  · have hlast := hgibbs_jump (Fin.last s)
    dsimp [e0Eff, cvEff] at hlast; simp only [sub_div]; linarith [hlast]
  · have hk := hgibbs_jump k.castSucc
    have hlast := hgibbs_jump (Fin.last s)
    dsimp [e0Eff, cvEff] at hk hlast; simp only [sub_div]; linarith [hk, hlast]

/-- Consequently, for admissible states `((\rho_L, v_L, T_L), (\rho_R, v_R, T_R))`, the TPG Tadmor
shuffle residual equals the CPG Tadmor shuffle residual with effective reference energy
`e_{0,k}^{\text{eff}} = h_{k,\text{ref}} + \sum_{p=1}^5 \frac{a_{p,k}}{p(p+1)} (f_p(T) T^\times)`
and `c_{v,k}^{\text{eff}} = a_{0,k} - r_k` (`flux-derivation.tex:60-62`). -/
theorem tpgTadmorShuffleResidual_eq_tadmorShuffleResidual {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    {ρL ρR : Fin (s + 1) → ℝ} {vL TL vR TR : ℝ}
    (hL : IsAdmissiblePrimitiveState ρL TL) (hR : IsAdmissiblePrimitiveState ρR TR)
    (fStar : Fin (s + 3) → ℝ) :
    tpgTadmorShuffleResidual hRef a0 r aPoly ρL vL TL ρR vR TR fStar =
      tadmorShuffleResidual
        (fun k ↦ hRef k + ∑ p : Fin 5, aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
            (tpgTempAvg p TL TR * twoPointProd TL TR))
        (fun k ↦ a0 k - r k) r ρL vL TL ρR vR TR fStar := by
  rw [tpgTadmorShuffleResidual_apply, tadmorShuffleResidual_apply,
    tpgEntropyVar_sub_eq_entropyVar_sub hRef a0 r aPoly hL hR]

/-! ### Verbatim and Repaired Eq. (19) TPG EC/KEP Numerical Fluxes -/

/-- **Verbatim printed Eq. (19) TPG total energy numerical flux (`flux-derivation.tex:68`)**:
This definition formalizes the third component of Eq. (19) verbatim as printed in
`flux-derivation.tex:68`, where `+(\bar{v})^2` is omitted from the species sum. -/
noncomputable def msEcKepTpgEnergyFluxVerbatim {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) : ℝ :=
  (∑ k : Fin (s + 1),
    (hRef k + (a0 k - r k) / Real.logMean (1 / TL) (1 / TR) +
      (∑ p : Fin 5, aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
          (tpgTempAvg p TL TR * twoPointProd TL TR)) -
      (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2)) *
      Real.logMean (ρL k) (ρR k) * twoPointArith vL vR) +
    twoPointArith (pressure r ρL TL) (pressure r ρR TR) * twoPointArith vL vR -
    (1 / 4 : ℝ) * twoPointJump (pressure r ρL TL) (pressure r ρR TR) * twoPointJump vL vR

theorem msEcKepTpgEnergyFluxVerbatim_def {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msEcKepTpgEnergyFluxVerbatim hRef a0 r aPoly ρL vL TL ρR vR TR =
      (∑ k : Fin (s + 1),
        (hRef k + (a0 k - r k) / Real.logMean (1 / TL) (1 / TR) +
          (∑ p : Fin 5, aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
              (tpgTempAvg p TL TR * twoPointProd TL TR)) -
          (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2)) *
          Real.logMean (ρL k) (ρR k) * twoPointArith vL vR) +
        twoPointArith (pressure r ρL TL) (pressure r ρR TR) * twoPointArith vL vR -
        (1 / 4 : ℝ) * twoPointJump (pressure r ρL TL) (pressure r ρR TR) *
          twoPointJump vL vR := by rfl

@[simp, grind =]
theorem msEcKepTpgEnergyFluxVerbatim_apply {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msEcKepTpgEnergyFluxVerbatim hRef a0 r aPoly ρL vL TL ρR vR TR =
      (∑ k : Fin (s + 1),
        (hRef k + (a0 k - r k) / Real.logMean (1 / TL) (1 / TR) +
          (∑ p : Fin 5, aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
              (tpgTempAvg p TL TR * twoPointProd TL TR)) -
          (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2)) *
          Real.logMean (ρL k) (ρR k) * twoPointArith vL vR) +
        twoPointArith (pressure r ρL TL) (pressure r ρR TR) * twoPointArith vL vR -
        (1 / 4 : ℝ) * twoPointJump (pressure r ρL TL) (pressure r ρR TR) *
          twoPointJump vL vR := by rfl

/-- **Verbatim printed Eq. (19) TPG numerical flux vector (`flux-derivation.tex:63-73`)**. -/
noncomputable def msEcKepTpgFluxVerbatim {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) : Fin (s + 3) → ℝ :=
  msVec (msEcKepDensityFlux ρL ρR vL vR) (msEcKepMomentumFlux r ρL vL TL ρR vR TR)
    (msEcKepTpgEnergyFluxVerbatim hRef a0 r aPoly ρL vL TL ρR vR TR)
    (msEcKepSpeciesFlux ρL ρR vL vR)

theorem msEcKepTpgFluxVerbatim_def {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msEcKepTpgFluxVerbatim hRef a0 r aPoly ρL vL TL ρR vR TR =
      msVec (msEcKepDensityFlux ρL ρR vL vR) (msEcKepMomentumFlux r ρL vL TL ρR vR TR)
        (msEcKepTpgEnergyFluxVerbatim hRef a0 r aPoly ρL vL TL ρR vR TR)
        (msEcKepSpeciesFlux ρL ρR vL vR) := by rfl

/-- **Repaired Eq. (19) TPG total energy numerical flux (`flux-derivation.tex:68`)**:
Restores the kinetic-energy velocity-square term `+(\bar{v})^2` inside the species sum so that
`\mathbf{f}^{\text{MS}_{\text{EC/KEP}}, \text{TPG}}` is consistent, entropy-conservative, and
reduces to Eq. (18) when `a_{p,k} = 0` for `p \ge 1`. -/
noncomputable def msEcKepTpgEnergyFlux {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) : ℝ :=
  (∑ k : Fin (s + 1),
    (hRef k + (a0 k - r k) / Real.logMean (1 / TL) (1 / TR) +
      (∑ p : Fin 5, aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
          (tpgTempAvg p TL TR * twoPointProd TL TR)) -
      (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2) + (twoPointArith vL vR) ^ 2) *
      Real.logMean (ρL k) (ρR k) * twoPointArith vL vR) +
    twoPointArith (pressure r ρL TL) (pressure r ρR TR) * twoPointArith vL vR -
    (1 / 4 : ℝ) * twoPointJump (pressure r ρL TL) (pressure r ρR TR) * twoPointJump vL vR

theorem msEcKepTpgEnergyFlux_def {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msEcKepTpgEnergyFlux hRef a0 r aPoly ρL vL TL ρR vR TR =
      (∑ k : Fin (s + 1),
        (hRef k + (a0 k - r k) / Real.logMean (1 / TL) (1 / TR) +
          (∑ p : Fin 5, aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
              (tpgTempAvg p TL TR * twoPointProd TL TR)) -
          (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2) + (twoPointArith vL vR) ^ 2) *
          Real.logMean (ρL k) (ρR k) * twoPointArith vL vR) +
        twoPointArith (pressure r ρL TL) (pressure r ρR TR) * twoPointArith vL vR -
        (1 / 4 : ℝ) * twoPointJump (pressure r ρL TL) (pressure r ρR TR) *
          twoPointJump vL vR := by rfl

@[simp, grind =]
theorem msEcKepTpgEnergyFlux_apply {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msEcKepTpgEnergyFlux hRef a0 r aPoly ρL vL TL ρR vR TR =
      (∑ k : Fin (s + 1),
        (hRef k + (a0 k - r k) / Real.logMean (1 / TL) (1 / TR) +
          (∑ p : Fin 5, aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
              (tpgTempAvg p TL TR * twoPointProd TL TR)) -
          (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2) + (twoPointArith vL vR) ^ 2) *
          Real.logMean (ρL k) (ρR k) * twoPointArith vL vR) +
        twoPointArith (pressure r ρL TL) (pressure r ρR TR) * twoPointArith vL vR -
        (1 / 4 : ℝ) * twoPointJump (pressure r ρL TL) (pressure r ρR TR) *
          twoPointJump vL vR := by rfl

/-- Exact difference between the repaired and verbatim Eq. (19) TPG energy fluxes:
`msEcKepTpgEnergyFlux - msEcKepTpgEnergyFluxVerbatim = (\bar{v})^2 f_{\rho}^{num}`. -/
theorem msEcKepTpgEnergyFlux_sub_verbatim {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msEcKepTpgEnergyFlux hRef a0 r aPoly ρL vL TL ρR vR TR -
        msEcKepTpgEnergyFluxVerbatim hRef a0 r aPoly ρL vL TL ρR vR TR =
      (twoPointArith vL vR) ^ 2 * msEcKepDensityFlux ρL ρR vL vR := by
  rw [msEcKepTpgEnergyFlux_apply, msEcKepTpgEnergyFluxVerbatim_apply,
    msEcKepDensityFlux_apply, Finset.mul_sum]
  have hdiff :
      (∑ k : Fin (s + 1),
        (hRef k + (a0 k - r k) / Real.logMean (1 / TL) (1 / TR) +
          (∑ p : Fin 5, aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
              (tpgTempAvg p TL TR * twoPointProd TL TR)) -
          (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2) + (twoPointArith vL vR) ^ 2) *
          Real.logMean (ρL k) (ρR k) * twoPointArith vL vR) -
      (∑ k : Fin (s + 1),
        (hRef k + (a0 k - r k) / Real.logMean (1 / TL) (1 / TR) +
          (∑ p : Fin 5, aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
              (tpgTempAvg p TL TR * twoPointProd TL TR)) -
          (1 / 2 : ℝ) * twoPointArith (vL ^ 2) (vR ^ 2)) *
          Real.logMean (ρL k) (ρR k) * twoPointArith vL vR) =
      ∑ k : Fin (s + 1),
        (twoPointArith vL vR) ^ 2 * (Real.logMean (ρL k) (ρR k) * twoPointArith vL vR) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  linarith [hdiff]

/-- **Repaired Eq. (19) TPG EC/KEP two-point numerical flux vector
`\mathbf{f}^{\text{MS}_{\text{EC/KEP}}, \text{TPG}}` (`flux-derivation.tex:63-73`)**. -/
noncomputable def msEcKepTpgFlux {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) : Fin (s + 3) → ℝ :=
  msVec (msEcKepDensityFlux ρL ρR vL vR) (msEcKepMomentumFlux r ρL vL TL ρR vR TR)
    (msEcKepTpgEnergyFlux hRef a0 r aPoly ρL vL TL ρR vR TR) (msEcKepSpeciesFlux ρL ρR vL vR)

theorem msEcKepTpgFlux_def {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msEcKepTpgFlux hRef a0 r aPoly ρL vL TL ρR vR TR =
      msVec (msEcKepDensityFlux ρL ρR vL vR) (msEcKepMomentumFlux r ρL vL TL ρR vR TR)
        (msEcKepTpgEnergyFlux hRef a0 r aPoly ρL vL TL ρR vR TR)
        (msEcKepSpeciesFlux ρL ρR vL vR) := by rfl

/-- `msEcKepTpgFlux` is obtained from `msEcKepFlux` by substituting the TPG effective reference
energy `e_{0,k}^{\text{eff}} = h_{k,\text{ref}} +
\sum_{p=1}^5 \frac{a_{p,k}}{p(p+1)} (f_p(T) T^\times)` and `c_{v,k}^{\text{eff}} = a_{0,k} - r_k`
(`flux-derivation.tex:60-62`). -/
theorem msEcKepTpgFlux_eq_msEcKepFlux_eff {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msEcKepTpgFlux hRef a0 r aPoly ρL vL TL ρR vR TR =
      msEcKepFlux
        (fun k ↦ hRef k + ∑ p : Fin 5, aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
            (tpgTempAvg p TL TR * twoPointProd TL TR))
        (fun k ↦ a0 k - r k) r ρL vL TL ρR vR TR := by
  rw [msEcKepTpgFlux_def, msEcKepFlux_def, msVec_eq_iff]
  refine ⟨rfl, rfl, ?_, fun _ ↦ rfl⟩
  rw [msEcKepTpgEnergyFlux_apply, msEcKepEnergyFlux_apply]
  congr 2; refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- When the higher-order polynomial specific-heat coefficients vanish (`aPoly = 0`),
`msEcKepTpgFlux` reduces identically to the calorically perfect gas flux `msEcKepFlux` with
`e0 = hRef` and `cv k = a0 k - r k`. -/
theorem msEcKepTpgFlux_zero_poly_eq_msEcKepFlux {s : ℕ} (hRef a0 r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msEcKepTpgFlux hRef a0 r 0 ρL vL TL ρR vR TR =
      msEcKepFlux hRef (fun k ↦ a0 k - r k) r ρL vL TL ρR vR TR := by
  rw [msEcKepTpgFlux_eq_msEcKepFlux_eff]; congr 1; ext k; simp

/-- **Consistency of `\mathbf{f}^{\text{MS}_{\text{EC/KEP}}, \text{TPG}}`**: on identical left and
right states with $T \ne 0$, `msEcKepTpgFlux` equals the TPG physical Euler flux
`tpgEulerPhysicalFlux`. -/
@[simp]
theorem msEcKepTpgFlux_self {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρ : Fin (s + 1) → ℝ) (v : ℝ) {T : ℝ} (hT : T ≠ 0) :
    msEcKepTpgFlux hRef a0 r aPoly ρ v T ρ v T = tpgEulerPhysicalFlux hRef a0 r aPoly ρ v T := by
  rw [msEcKepTpgFlux_def, tpgEulerPhysicalFlux_def, msVec_eq_iff]
  refine ⟨msEcKepDensityFlux_self ρ v, msEcKepMomentumFlux_self r ρ v T, ?_,
    fun k ↦ msEcKepSpeciesFlux_self ρ v k⟩
  rw [msEcKepTpgEnergyFlux_apply, Real.logMean_self, twoPointArith_self, twoPointArith_self,
    twoPointArith_self, twoPointJump_self, twoPointJump_self,
    tpgTotalEnergyDensity_apply, tpgMixtureInternalEnergyDensity_apply, mixtureDensity_apply]
  have hsum :
      (∑ k : Fin (s + 1),
        (hRef k + (a0 k - r k) / (1 / T) +
          (∑ p : Fin 5, aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
              (tpgTempAvg p T T * twoPointProd T T)) -
          (1 / 2 : ℝ) * v ^ 2 + v ^ 2) * Real.logMean (ρ k) (ρ k) * v) =
      (∑ k : Fin (s + 1), ρ k * tpgSpeciesInternalEnergy hRef a0 r aPoly T k +
        (1 / 2 : ℝ) * (∑ k : Fin (s + 1), ρ k) * v ^ 2) * v := by
    rw [add_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.logMean_self, tpgSpeciesInternalEnergy_apply]
    have hpoly :
        (∑ p : Fin 5, aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
            (tpgTempAvg p T T * twoPointProd T T)) =
        ∑ p : Fin 5, aPoly p k / ((p.val + 2 : ℕ) : ℝ) * T ^ (p.val + 2) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [tpgTempAvg_self, twoPointProd_self]
      have hp1 : ((p.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hp2 : ((p.val + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hpow : T ^ p.val * T ^ 2 = T ^ (p.val + 2) := (pow_add T p.val 2).symm
      calc
        aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
            (((p.val + 1 : ℕ) : ℝ) * T ^ p.val * T ^ 2)
          = aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
              (((p.val + 1 : ℕ) : ℝ) * (T ^ p.val * T ^ 2)) := by ring
        _ = aPoly p k / ((p.val + 2 : ℕ) : ℝ) * T ^ (p.val + 2) := by rw [hpow]; field_simp
    have hdiv : (a0 k - r k) / (1 / T) = (a0 k - r k) * T :=
      ((eq_div_iff (one_div_ne_zero hT)).mpr
        (by rw [mul_assoc, mul_one_div_cancel hT, mul_one])).symm
    rw [hpoly, hdiv]; ring
  rw [hsum]; ring

/-- `\mathbf{f}^{\text{MS}_{\text{EC/KEP}}, \text{TPG}}` is a consistent two-point numerical flux
on `admissiblePrimitiveStateSet s`. -/
theorem isConsistentFlux_msEcKepTpgFlux {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ) :
    IsConsistentFlux (admissiblePrimitiveStateSet s)
      (fun q ↦ tpgEulerPhysicalFlux hRef a0 r aPoly q.1 q.2.1 q.2.2)
      (fun qL qR ↦ msEcKepTpgFlux hRef a0 r aPoly qL.1 qL.2.1 qL.2.2 qR.1 qR.2.1 qR.2.2) := by
  intro q hq
  rw [mem_admissiblePrimitiveStateSet_iff] at hq
  exact msEcKepTpgFlux_self hRef a0 r aPoly q.1 q.2.1 (ne_of_gt hq.temp_pos)

/-- **Symmetry of `\mathbf{f}^{\text{MS}_{\text{EC/KEP}}, \text{TPG}}`**: swapping left and right
states leaves `msEcKepTpgFlux` invariant. -/
theorem msEcKepTpgFlux_symm {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msEcKepTpgFlux hRef a0 r aPoly ρL vL TL ρR vR TR =
      msEcKepTpgFlux hRef a0 r aPoly ρR vR TR ρL vL TL := by
  rw [msEcKepTpgFlux_eq_msEcKepFlux_eff, msEcKepTpgFlux_eq_msEcKepFlux_eff]
  have heff :
      (fun k ↦ hRef k + ∑ p : Fin 5, aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
          (tpgTempAvg p TL TR * twoPointProd TL TR)) =
      (fun k ↦ hRef k + ∑ p : Fin 5, aPoly p k / (((p.val + 1 : ℕ) : ℝ) * ((p.val + 2 : ℕ) : ℝ)) *
          (tpgTempAvg p TR TL * twoPointProd TR TL)) := by
    ext k; congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [tpgTempAvg_comm p TL TR, twoPointProd_comm TL TR]
  rw [heff]; exact msEcKepFlux_symm _ _ r ρL vL TL ρR vR TR

/-- **TPG Tadmor shuffle residual vanishes for `msEcKepTpgFlux` (`flux-derivation.tex:60-82`)**:
For all admissible left and right states, the TPG Tadmor shuffle residual of `msEcKepTpgFlux` is
identically zero. -/
theorem tpgTadmorShuffleResidual_msEcKepTpgFlux_eq_zero {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    {ρL ρR : Fin (s + 1) → ℝ} {vL TL vR TR : ℝ}
    (hL : IsAdmissiblePrimitiveState ρL TL) (hR : IsAdmissiblePrimitiveState ρR TR) :
    tpgTadmorShuffleResidual hRef a0 r aPoly ρL vL TL ρR vR TR
      (msEcKepTpgFlux hRef a0 r aPoly ρL vL TL ρR vR TR) = 0 := by
  rw [tpgTadmorShuffleResidual_eq_tadmorShuffleResidual hRef a0 r aPoly hL hR,
    msEcKepTpgFlux_eq_msEcKepFlux_eff]
  exact tadmorShuffleResidual_msEcKepFlux_eq_zero _ _ r hL hR

/-- **Entropy Conservation (EC) of `\mathbf{f}^{\text{MS}_{\text{EC/KEP}}, \text{TPG}}`
(`flux-derivation.tex:60-82`)**:
`msEcKepTpgFlux` satisfies the TPG Tadmor shuffle condition for all admissible left and right
primitive states. -/
theorem satisfiesTpgTadmorShuffle_msEcKepTpgFlux {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    {ρL ρR : Fin (s + 1) → ℝ} {vL TL vR TR : ℝ}
    (hL : IsAdmissiblePrimitiveState ρL TL) (hR : IsAdmissiblePrimitiveState ρR TR) :
    SatisfiesTpgTadmorShuffle hRef a0 r aPoly ρL vL TL ρR vR TR
      (msEcKepTpgFlux hRef a0 r aPoly ρL vL TL ρR vR TR) := by
  rw [satisfiesTpgTadmorShuffle_iff, ← sub_eq_zero]
  exact tpgTadmorShuffleResidual_msEcKepTpgFlux_eq_zero hRef a0 r aPoly hL hR

/-- **Kinetic Energy Preservation (KEP) of `\mathbf{f}^{\text{MS}_{\text{EC/KEP}}, \text{TPG}}`
(`flux-derivation.tex:67`)**:
`msEcKepTpgFlux` satisfies Jameson's KEP momentum flux condition. -/
theorem satisfiesJamesonKEP_msEcKepTpgFlux {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    SatisfiesJamesonKEP r ρL vL TL ρR vR TR
      (msEcKepTpgFlux hRef a0 r aPoly ρL vL TL ρR vR TR) := by
  rw [msEcKepTpgFlux_eq_msEcKepFlux_eff]
  exact satisfiesJamesonKEP_msEcKepFlux _ _ r ρL vL TL ρR vR TR

/-! ### Errata Analysis for Printed Eq. (19) (`flux-derivation.tex:68`) -/

/-- **Exact TPG Tadmor shuffle residual of the verbatim printed Eq. (19) flux
(`flux-derivation.tex:68`)**:
Because `msEcKepTpgFluxVerbatim` omits `+(\bar{v})^2` from the energy component, its TPG Tadmor
shuffle residual equals `[1/T] (\bar{v})^2 f_{\rho}^{num}`. -/
theorem tpgTadmorShuffleResidual_msEcKepTpgFluxVerbatim {s : ℕ}
    (hRef a0 r : Fin (s + 1) → ℝ) (aPoly : Fin 5 → Fin (s + 1) → ℝ)
    {ρL ρR : Fin (s + 1) → ℝ} {vL TL vR TR : ℝ}
    (hL : IsAdmissiblePrimitiveState ρL TL) (hR : IsAdmissiblePrimitiveState ρR TR) :
    tpgTadmorShuffleResidual hRef a0 r aPoly ρL vL TL ρR vR TR
        (msEcKepTpgFluxVerbatim hRef a0 r aPoly ρL vL TL ρR vR TR) =
      twoPointJump (1 / TL) (1 / TR) *
        ((twoPointArith vL vR) ^ 2 * msEcKepDensityFlux ρL ρR vL vR) := by
  have hzero :=
    tpgTadmorShuffleResidual_msEcKepTpgFlux_eq_zero hRef a0 r aPoly (vL := vL) (vR := vR) hL hR
  have hverb :
      msEcKepTpgEnergyFluxVerbatim hRef a0 r aPoly ρL vL TL ρR vR TR =
        msEcKepTpgEnergyFlux hRef a0 r aPoly ρL vL TL ρR vR TR -
          (twoPointArith vL vR) ^ 2 * msEcKepDensityFlux ρL ρR vL vR := by
    linarith [msEcKepTpgEnergyFlux_sub_verbatim hRef a0 r aPoly ρL vL TL ρR vR TR]
  rw [tpgTadmorShuffleResidual_eq_tadmorShuffleResidual hRef a0 r aPoly hL hR,
    msEcKepTpgFluxVerbatim_def, hverb,
    tadmorShuffleResidual_fixed_density_momentum _ _ r hL hR]
  rw [tpgTadmorShuffleResidual_eq_tadmorShuffleResidual hRef a0 r aPoly hL hR,
    msEcKepTpgFlux_def,
    tadmorShuffleResidual_fixed_density_momentum _ _ r hL hR] at hzero
  linarith [hzero]

/-- **Errata counterexample for verbatim printed Eq. (19) (`flux-derivation.tex:68`)**:
On the concrete admissible state with `\rho_k = 1`, `v_L = v_R = 1`, `T_L = 1`, `T_R = 2`,
the verbatim printed Eq. (19) flux `msEcKepTpgFluxVerbatim` has a strictly positive TPG Tadmor
shuffle residual (`= 1/2 \ne 0`, violating `SatisfiesTpgTadmorShuffle`) and fails diagonal
consistency at `(\rho_L, v_L, T_L)` (`\ne tpgEulerPhysicalFlux`), whereas the repaired flux
`msEcKepTpgFlux` satisfies both. -/
theorem msEcKepTpgFluxVerbatim_errata_counterexample :
    let hRef : Fin 1 → ℝ := fun _ ↦ 0
    let a0 : Fin 1 → ℝ := fun _ ↦ 2
    let r : Fin 1 → ℝ := fun _ ↦ 1
    let aPoly : Fin 5 → Fin 1 → ℝ := 0
    let ρ : Fin 1 → ℝ := fun _ ↦ 1
    IsAdmissiblePrimitiveState ρ 1 ∧ IsAdmissiblePrimitiveState ρ 2 ∧
      ¬SatisfiesTpgTadmorShuffle hRef a0 r aPoly ρ 1 1 ρ 1 2
        (msEcKepTpgFluxVerbatim hRef a0 r aPoly ρ 1 1 ρ 1 2) ∧
      msEcKepTpgFluxVerbatim hRef a0 r aPoly ρ 1 1 ρ 1 1 ≠
        tpgEulerPhysicalFlux hRef a0 r aPoly ρ 1 1 ∧
      SatisfiesTpgTadmorShuffle hRef a0 r aPoly ρ 1 1 ρ 1 2
        (msEcKepTpgFlux hRef a0 r aPoly ρ 1 1 ρ 1 2) ∧
      msEcKepTpgFlux hRef a0 r aPoly ρ 1 1 ρ 1 1 =
        tpgEulerPhysicalFlux hRef a0 r aPoly ρ 1 1 := by
  dsimp
  have hadm1 : IsAdmissiblePrimitiveState (fun _ : Fin 1 ↦ (1 : ℝ)) 1 := by
    rw [isAdmissiblePrimitiveState_iff]; exact ⟨fun _ ↦ zero_lt_one, zero_lt_one⟩
  have hadm2 : IsAdmissiblePrimitiveState (fun _ : Fin 1 ↦ (1 : ℝ)) 2 := by
    rw [isAdmissiblePrimitiveState_iff]; exact ⟨fun _ ↦ zero_lt_one, by norm_num⟩
  refine ⟨hadm1, hadm2, ?_, ?_,
    satisfiesTpgTadmorShuffle_msEcKepTpgFlux _ _ _ _ hadm1 hadm2,
    msEcKepTpgFlux_self _ _ _ _ _ 1 one_ne_zero⟩
  · rw [satisfiesTpgTadmorShuffle_iff, ← sub_eq_zero, ← tpgTadmorShuffleResidual_apply,
      tpgTadmorShuffleResidual_msEcKepTpgFluxVerbatim _ _ _ _ hadm1 hadm2]
    simp only [twoPointJump_apply, twoPointArith_apply, msEcKepDensityFlux_apply, Real.logMean_self]
    norm_num
  · intro hEq
    have h2 : msEcKepTpgFluxVerbatim (fun _ : Fin 1 ↦ 0) (fun _ ↦ 2) (fun _ ↦ 1) 0
          (fun _ ↦ 1) 1 1 (fun _ ↦ 1) 1 1 2 =
        msEcKepTpgFlux (fun _ : Fin 1 ↦ 0) (fun _ ↦ 2) (fun _ ↦ 1) 0
          (fun _ ↦ 1) 1 1 (fun _ ↦ 1) 1 1 2 := by
      rw [hEq, msEcKepTpgFlux_self _ _ _ _ _ 1 one_ne_zero]
    rw [msEcKepTpgFluxVerbatim_def, msEcKepTpgFlux_def, msVec_two, msVec_two] at h2
    have hdiff := msEcKepTpgEnergyFlux_sub_verbatim
      (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 2) (fun _ ↦ 1) 0 (fun _ ↦ 1) 1 1 (fun _ ↦ 1) 1 1
    rw [h2, sub_self, twoPointArith_self, msEcKepDensityFlux_self,
      mixtureDensity_apply, Fin.sum_univ_one] at hdiff
    norm_num at hdiff

/-- **Non-degenerate 2-species thermally perfect gas counterexample for verbatim printed Eq. (19)
(`flux-derivation.tex:68`)**:
On a realistic 2-species mixture (`H_2`, `O_2`) with nonzero polynomial specific-heat coefficients
`aPoly`, distinct temperatures `T_L = 300`, `T_R = 350`, and distinct velocities `v_L = 100`,
`v_R = 120`, the verbatim printed Eq. (19) flux violates both the TPG Tadmor shuffle condition and
diagonal consistency, whereas the repaired flux `msEcKepTpgFlux` satisfies both. -/
theorem msEcKepTpgFluxVerbatim_twoSpecies_errata_counterexample :
    let hRef : Fin 2 → ℝ := ![100, 50]
    let a0 : Fin 2 → ℝ := ![14124, 909]
    let r : Fin 2 → ℝ := ![4124, 259]
    let aPoly : Fin 5 → Fin 2 → ℝ := fun p k ↦ ((p.val + 1 : ℕ) : ℝ) * ((k.val + 1 : ℕ) : ℝ)
    let ρL : Fin 2 → ℝ := ![1 / 10, 9 / 10]
    let ρR : Fin 2 → ℝ := ![1 / 5, 4 / 5]
    IsAdmissiblePrimitiveState ρL 300 ∧ IsAdmissiblePrimitiveState ρR 350 ∧
      ¬SatisfiesTpgTadmorShuffle hRef a0 r aPoly ρL 100 300 ρR 120 350
        (msEcKepTpgFluxVerbatim hRef a0 r aPoly ρL 100 300 ρR 120 350) ∧
      msEcKepTpgFluxVerbatim hRef a0 r aPoly ρL 100 300 ρL 100 300 ≠
        tpgEulerPhysicalFlux hRef a0 r aPoly ρL 100 300 ∧
      SatisfiesTpgTadmorShuffle hRef a0 r aPoly ρL 100 300 ρR 120 350
        (msEcKepTpgFlux hRef a0 r aPoly ρL 100 300 ρR 120 350) ∧
      msEcKepTpgFlux hRef a0 r aPoly ρL 100 300 ρL 100 300 =
        tpgEulerPhysicalFlux hRef a0 r aPoly ρL 100 300 := by
  dsimp
  have hL : IsAdmissiblePrimitiveState (![1 / 10, 9 / 10] : Fin 2 → ℝ) 300 := by
    rw [isAdmissiblePrimitiveState_iff]; refine ⟨fun k ↦ ?_, by norm_num⟩
    fin_cases k <;> norm_num
  have hR : IsAdmissiblePrimitiveState (![1 / 5, 4 / 5] : Fin 2 → ℝ) 350 := by
    rw [isAdmissiblePrimitiveState_iff]; refine ⟨fun k ↦ ?_, by norm_num⟩
    fin_cases k <;> norm_num
  refine ⟨hL, hR, ?_, ?_,
    satisfiesTpgTadmorShuffle_msEcKepTpgFlux _ _ _ _ hL hR,
    msEcKepTpgFlux_self _ _ _ _ _ 100 (by norm_num)⟩
  · rw [satisfiesTpgTadmorShuffle_iff, ← sub_eq_zero, ← tpgTadmorShuffleResidual_apply,
      tpgTadmorShuffleResidual_msEcKepTpgFluxVerbatim _ _ _ _ hL hR]
    have hj : 0 < twoPointJump (1 / (300 : ℝ)) (1 / 350) := by
      rw [twoPointJump_apply]; norm_num
    have hv : 0 < twoPointArith (100 : ℝ) 120 := by
      rw [twoPointArith_apply]; norm_num
    have hdens : 0 < msEcKepDensityFlux (![1 / 10, 9 / 10] : Fin 2 → ℝ)
        (![1 / 5, 4 / 5] : Fin 2 → ℝ) 100 120 := by
      rw [msEcKepDensityFlux_apply]
      exact Finset.sum_pos (fun k _ ↦
        mul_pos (Real.logMean_pos (hL.rho_pos k) (hR.rho_pos k)) hv) Finset.univ_nonempty
    exact ne_of_gt (mul_pos hj (mul_pos (pow_pos hv 2) hdens))
  · intro hEq
    have h2 : msEcKepTpgFluxVerbatim (![100, 50] : Fin 2 → ℝ) (![14124, 909]) (![4124, 259])
          (fun p k ↦ ((p.val + 1 : ℕ) : ℝ) * ((k.val + 1 : ℕ) : ℝ))
          (![1 / 10, 9 / 10]) 100 300 (![1 / 10, 9 / 10]) 100 300 2 =
        msEcKepTpgFlux (![100, 50] : Fin 2 → ℝ) (![14124, 909]) (![4124, 259])
          (fun p k ↦ ((p.val + 1 : ℕ) : ℝ) * ((k.val + 1 : ℕ) : ℝ))
          (![1 / 10, 9 / 10]) 100 300 (![1 / 10, 9 / 10]) 100 300 2 := by
      rw [hEq, msEcKepTpgFlux_self _ _ _ _ _ 100 (by norm_num)]
    rw [msEcKepTpgFluxVerbatim_def, msEcKepTpgFlux_def, msVec_two, msVec_two] at h2
    have hdiff := msEcKepTpgEnergyFlux_sub_verbatim
      (![100, 50] : Fin 2 → ℝ) (![14124, 909]) (![4124, 259])
      (fun p k ↦ ((p.val + 1 : ℕ) : ℝ) * ((k.val + 1 : ℕ) : ℝ))
      (![1 / 10, 9 / 10]) 100 300 (![1 / 10, 9 / 10]) 100 300
    rw [h2, sub_self, twoPointArith_self, msEcKepDensityFlux_self,
      mixtureDensity_apply, Fin.sum_univ_two] at hdiff
    norm_num at hdiff

end Papers.arxiv_2609_13503
