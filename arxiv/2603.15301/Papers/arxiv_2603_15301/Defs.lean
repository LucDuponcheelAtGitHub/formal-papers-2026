/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz Siedentop, "On Csanyi's and Arias'
   Functional for Ground States Energy of Multi-Particle Fermion Systems: Asymptotics",
   arXiv:2603.15301 (v1), https://arxiv.org/abs/2603.15301. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.LiebThirring.HartreeFockMuller

/-!
# Definitions for Csányi–Arias and General One-Body Mean-Field Functionals

This module defines the Csányi–Arias ("corrected Hartree–Fock") one-particle reduced density
matrix functional $\mathcal{E}_Z^{\mathrm{CA}}(\gamma)$ and its neutral atomic ground state
energy $E_{\mathrm{CA}}(q, Z)$ on the canonical fermionic one-body density matrix spaces
`LiebThirring.IsAdmissibleDensityMatrix` ($\mathfrak{Q}$) and
`LiebThirring.IsParticleBoundedDensityMatrix` ($\mathfrak{Q}_N$), together with parametric
one-body dispersion and external potential forms `generalHartreeFockEnergy`,
`generalCsanyiAriasEnergy`, and `generalMullerEnergy`.

## Main declarations

* `Papers.arxiv_2603_15301.csanyiAriasEnergy`, `_def`, `_eq_expansion`, `_zero_op`:
  $\mathcal{E}_Z^{\mathrm{CA}}(\gamma) := \mathcal{E}_Z^{\mathrm{HF}}(\gamma) -
  X[\sqrt{\gamma(1 - \gamma)}]$.
* `Papers.arxiv_2603_15301.csanyiAriasGroundStateEnergy`, `_def`:
  $E_{\mathrm{CA}}(q, Z) := \inf \mathcal{E}_Z^{\mathrm{CA}}(\mathfrak{Q}_Z)$.
* `Papers.arxiv_2603_15301.generalKineticEnergy`, `_def`, `_zero_op`, `_atomic`:
  $\mathrm{tr}(T(\mathbf{p})\gamma)$ for general momentum dispersion
  $T : \mathbb{R}^3 \to \mathbb{R}$.
* `Papers.arxiv_2603_15301.generalExternalEnergy`, `_def`, `_zero_op`, `_atomic`:
  $\mathrm{tr}(V(\mathbf{x})\gamma)$ for general external potential
  $V : \mathbb{R}^3 \to \mathbb{R}$.
* `Papers.arxiv_2603_15301.generalHartreeFockEnergy`, `generalCsanyiAriasEnergy`,
  `generalMullerEnergy` and specialization lemmas to `hartreeFockEnergy`, `csanyiAriasEnergy`,
  and `mullerEnergy`.

## Source correspondence

Corresponds to `ca.tex` (`arXiv:2603.15301v1`):
* `\label{eq:hf}` (`ca.tex:85-107`) — canonical `LiebThirring.hartreeFockEnergy` and general
  `(T, V)` form.
* `\label{eq:ca}` (`ca.tex:111-114`) — `csanyiAriasEnergy`.
* `\label{eq:muller}` (`ca.tex:122-125`) — canonical `LiebThirring.mullerEnergy` and general
  `(T, V)` form.
* `\label{eq:groundstateenergy-ca}` (`ca.tex:258-260`) — `csanyiAriasGroundStateEnergy`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15301

open ContinuousLinearMap LiebThirring MeasureTheory
open scoped ENNReal

/-! ### 1. Csányi–Arias Energy Functional and Ground State Energy -/

/-- The Csányi–Arias ("corrected Hartree–Fock") energy functional
$$\mathcal{E}_Z^{\mathrm{CA}}(\gamma)
  := \mathcal{E}_Z^{\mathrm{HF}}(\gamma) - X[\sqrt{\gamma(1 - \gamma)}]$$
for one-body operators $\gamma$ on $L^2(\mathbb{R}^3 \times \mathrm{Fin}\,q; \mathbb{C})$. -/
def csanyiAriasEnergy {q : ℕ} (Z : ℝ)
    (γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) : ℝ :=
  hartreeFockEnergy Z γ - exchangeEnergy (γ ∘L (1 - γ)).posSqrt

/-- Definitional unfolding of `csanyiAriasEnergy`. -/
theorem csanyiAriasEnergy_def {q : ℕ} (Z : ℝ)
    (γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) :
    csanyiAriasEnergy Z γ =
      hartreeFockEnergy Z γ - exchangeEnergy (γ ∘L (1 - γ)).posSqrt := by
  rw [csanyiAriasEnergy]

/-- Expanded component form of `csanyiAriasEnergy`. -/
theorem csanyiAriasEnergy_eq_expansion {q : ℕ} (Z : ℝ)
    (γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) :
    csanyiAriasEnergy Z γ =
      spinKineticEnergy γ - spinNuclearAttraction Z γ +
        directCoulombEnergy (spinOneBodyDensity γ) -
        exchangeEnergy γ - exchangeEnergy (γ ∘L (1 - γ)).posSqrt := by
  rw [csanyiAriasEnergy_def, hartreeFockEnergy_def]

/-- At the zero density matrix `γ = 0`, `csanyiAriasEnergy Z 0` vanishes. -/
@[simp]
theorem csanyiAriasEnergy_zero_op {q : ℕ} (Z : ℝ) :
    csanyiAriasEnergy (q := q) Z 0 = 0 := by
  simp [csanyiAriasEnergy_def]

/-- The neutral $q$-spin Csányi–Arias ground state energy
$$E_{\mathrm{CA}}(q, Z) := \inf \mathcal{E}_Z^{\mathrm{CA}}(\mathfrak{Q}_Z).$$ -/
def csanyiAriasGroundStateEnergy (q Z : ℕ) : ℝ :=
  sInf (csanyiAriasEnergy (q := q) (Z : ℝ) ''
    {γ | IsParticleBoundedDensityMatrix (Z : ℝ) γ})

/-- Definitional unfolding of `csanyiAriasGroundStateEnergy`. -/
theorem csanyiAriasGroundStateEnergy_def (q Z : ℕ) :
    csanyiAriasGroundStateEnergy q Z =
      sInf (csanyiAriasEnergy (q := q) (Z : ℝ) ''
        {γ | IsParticleBoundedDensityMatrix (Z : ℝ) γ}) := by
  rw [csanyiAriasGroundStateEnergy]

/-! ### 2. General One-Body Dispersion and External Potential Forms -/

/-- One-body kinetic trace $\mathrm{tr}(T(\mathbf{p})\gamma) =
\sum_{\sigma=1}^q \int_{\mathbb{R}^3} T(\mathbf{p})\,
\rho_{\mathcal{F}_B \gamma_{\sigma\sigma} \mathcal{F}_B^{-1}}(\mathbf{p})\,d\mathbf{p}$
for an arbitrary momentum dispersion symbol $T : \mathbb{R}^3 \to \mathbb{R}$. -/
def generalKineticEnergy {q : ℕ} (T : EuclideanSpace ℝ (Fin 3) → ℝ)
    (γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) : ℝ :=
  ∑ σ : Fin q, ∫ p : EuclideanSpace ℝ (Fin 3),
    T p * oneBodyDensity (momentumOperator (spinDiagonalBlock σ γ)) p

/-- Definitional unfolding of `generalKineticEnergy`. -/
theorem generalKineticEnergy_def {q : ℕ} (T : EuclideanSpace ℝ (Fin 3) → ℝ)
    (γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) :
    generalKineticEnergy T γ =
      ∑ σ : Fin q, ∫ p : EuclideanSpace ℝ (Fin 3),
        T p * oneBodyDensity (momentumOperator (spinDiagonalBlock σ γ)) p := by
  rw [generalKineticEnergy]

/-- For the zero operator `γ = 0`, `generalKineticEnergy T 0` vanishes. -/
@[simp]
theorem generalKineticEnergy_zero_op {q : ℕ} (T : EuclideanSpace ℝ (Fin 3) → ℝ) :
    generalKineticEnergy (q := q) T 0 = 0 := by
  rw [generalKineticEnergy_def]
  have hmom0 :
      momentumOperator (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) →L[ℂ]
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) = 0 := by
    rw [momentumOperator_def]
    simp
  have hdens0 :
      oneBodyDensity (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) →L[ℂ]
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) =ᵐ[volume] 0 := by
    have hint : Integrable
        (oneBodyDensity (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) →L[ℂ]
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))) volume :=
      integrable_oneBodyDensity le_rfl (by simp)
    have hzero : ∫ p : EuclideanSpace ℝ (Fin 3),
        oneBodyDensity (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) →L[ℂ]
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p = 0 := by
      rw [integral_oneBodyDensity_eq_nuclearENorm le_rfl (by simp)]
      simp
    exact (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun p ↦ oneBodyDensity_nonneg _ p)
      hint).mp hzero
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [spinDiagonalBlock_zero, hmom0]
  have hae : (fun p : EuclideanSpace ℝ (Fin 3) ↦
      T p * oneBodyDensity (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) →L[ℂ]
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p) =ᵐ[volume] fun _ ↦ 0 :=
    hdens0.mono fun p hp ↦ by simp [hp]
  rw [integral_congr_ae hae, integral_zero]

/-- One-body external potential trace
$\mathrm{tr}(V(\mathbf{x})\gamma) = \int_{\mathbb{R}^3} V(\mathbf{x})\,\rho_\gamma(\mathbf{x})\,
d\mathbf{x}$
for an arbitrary external potential $V : \mathbb{R}^3 \to \mathbb{R}$. -/
def generalExternalEnergy {q : ℕ} (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin 3), V x * spinOneBodyDensity γ x

/-- Definitional unfolding of `generalExternalEnergy`. -/
theorem generalExternalEnergy_def {q : ℕ} (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) :
    generalExternalEnergy V γ =
      ∫ x : EuclideanSpace ℝ (Fin 3), V x * spinOneBodyDensity γ x := by
  rw [generalExternalEnergy]

/-- For the zero operator `γ = 0`, `generalExternalEnergy V 0` vanishes. -/
@[simp]
theorem generalExternalEnergy_zero_op {q : ℕ} (V : EuclideanSpace ℝ (Fin 3) → ℝ) :
    generalExternalEnergy (q := q) V 0 = 0 := by
  rw [generalExternalEnergy_def]
  have hae : (fun x : EuclideanSpace ℝ (Fin 3) ↦
      V x * spinOneBodyDensity (q := q) 0 x) =ᵐ[volume] fun _ ↦ 0 :=
    (spinOneBodyDensity_zero_ae (E := EuclideanSpace ℝ (Fin 3)) (q := q)).mono fun x hx ↦ by
      simp [hx]
  rw [integral_congr_ae hae, integral_zero]

/-- For the atomic kinetic dispersion $T(\mathbf{p}) = \frac{1}{2}\|\mathbf{p}\|^2$ and any
admissible density matrix `γ ∈ 𝔔`, `generalKineticEnergy T γ` equals `spinKineticEnergy γ`. -/
theorem generalKineticEnergy_atomic {q : ℕ}
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : IsAdmissibleDensityMatrix γ) :
    generalKineticEnergy (fun p : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) γ =
      spinKineticEnergy γ := by
  obtain ⟨_, _, _, hγ_kin⟩ := (isAdmissibleDensityMatrix_iff γ).mp hγ
  have hsum_ne_top : (∑ σ : Fin q, kineticEnergyENorm (spinDiagonalBlock σ γ)) ≠ ∞ := by
    intro htop
    apply hγ_kin
    rw [spinKineticEnergyENorm_def, htop, ENNReal.mul_top (by simp)]
  have hσ_ne_top (σ : Fin q) : kineticEnergyENorm (spinDiagonalBlock σ γ) ≠ ∞ :=
    ((Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ σ)).trans_lt
      hsum_ne_top.lt_top).ne
  have hσ_int (σ : Fin q) :
      (∫ p : EuclideanSpace ℝ (Fin 3), ((1 / 2 : ℝ) * ‖p‖ ^ 2) *
          oneBodyDensity (momentumOperator (spinDiagonalBlock σ γ)) p) =
        (1 / 2 : ℝ) * (kineticEnergyENorm (spinDiagonalBlock σ γ)).toReal := by
    have hae_eq : (fun p : EuclideanSpace ℝ (Fin 3) ↦ ((1 / 2 : ℝ) * ‖p‖ ^ 2) *
          oneBodyDensity (momentumOperator (spinDiagonalBlock σ γ)) p) =
        fun p ↦ (1 / 2 : ℝ) * (‖p‖ ^ 2 *
          oneBodyDensity (momentumOperator (spinDiagonalBlock σ γ)) p) := by
      ext p; ring
    rw [hae_eq, integral_const_mul]
    congr 1
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦
      ‖p‖ ^ 2 * oneBodyDensity (momentumOperator (spinDiagonalBlock σ γ)) p
    have hnn : ∀ p, 0 ≤ f p := fun p ↦ mul_nonneg (sq_nonneg _) (oneBodyDensity_nonneg _ p)
    have hmom_pos : 0 ≤ momentumOperator (spinDiagonalBlock σ γ) :=
      momentumOperator_nonneg
        (spinDiagonalBlock_nonneg σ ((isAdmissibleDensityMatrix_iff γ).mp hγ).1)
    have hmom_tr : (momentumOperator (spinDiagonalBlock σ γ)).nuclearENorm ≠ ∞ := by
      rw [nuclearENorm_momentumOperator]
      exact ((nuclearENorm_spinDiagonalBlock_le σ γ).trans_lt
        ((isAdmissibleDensityMatrix_iff γ).mp hγ).2.2.1.lt_top).ne
    have hmeas : AEStronglyMeasurable f volume :=
      ((continuous_norm.pow 2).aestronglyMeasurable).mul
        (integrable_oneBodyDensity hmom_pos hmom_tr).aestronglyMeasurable
    have hofReal : (fun p : EuclideanSpace ℝ (Fin 3) ↦ ENNReal.ofReal (f p)) =
        fun p ↦ ENNReal.ofReal (‖p‖ ^ 2) *
          ENNReal.ofReal (oneBodyDensity (momentumOperator (spinDiagonalBlock σ γ)) p) := by
      ext p; exact ENNReal.ofReal_mul (sq_nonneg _)
    have hfin : Integrable f volume := by
      refine ⟨hmeas, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (.of_forall hnn), hofReal, ← kineticEnergyENorm_def]
      exact (hσ_ne_top σ).lt_top
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hnn) hmeas, hofReal,
      ← kineticEnergyENorm_def]
  rw [generalKineticEnergy_def, spinKineticEnergy_def, spinKineticEnergyENorm_def,
    ENNReal.toReal_mul, show (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num,
    ENNReal.toReal_sum fun σ _ ↦ hσ_ne_top σ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ hσ_int σ

/-- For the nuclear Coulomb potential $V(\mathbf{x}) = Z / \|\mathbf{x}\|$,
`generalExternalEnergy V γ` equals `spinNuclearAttraction Z γ`. -/
theorem generalExternalEnergy_atomic {q : ℕ} (Z : ℝ)
    (γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) :
    generalExternalEnergy (fun x : EuclideanSpace ℝ (Fin 3) ↦ Z / ‖x‖) γ =
      spinNuclearAttraction Z γ := by
  rw [generalExternalEnergy_def, spinNuclearAttraction_def]
  have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ (Z / ‖x‖) * spinOneBodyDensity γ x) =
      fun x ↦ Z * (spinOneBodyDensity γ x / ‖x‖) := by
    ext x; ring
  rw [heq, integral_const_mul]

/-- General Hartree–Fock functional with arbitrary momentum dispersion $T$ and external potential
$V$: $\mathcal{E}_{T,V}^{\mathrm{HF}}(\gamma) = \mathrm{tr}(T(\mathbf{p})\gamma) -
\mathrm{tr}(V(\mathbf{x})\gamma) + D[\rho_\gamma] - X[\gamma]$. -/
def generalHartreeFockEnergy {q : ℕ} (T V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) : ℝ :=
  generalKineticEnergy T γ - generalExternalEnergy V γ +
    directCoulombEnergy (spinOneBodyDensity γ) - exchangeEnergy γ

/-- Definitional unfolding of `generalHartreeFockEnergy`. -/
theorem generalHartreeFockEnergy_def {q : ℕ} (T V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) :
    generalHartreeFockEnergy T V γ =
      generalKineticEnergy T γ - generalExternalEnergy V γ +
        directCoulombEnergy (spinOneBodyDensity γ) - exchangeEnergy γ := by
  rw [generalHartreeFockEnergy]

/-- General Csányi–Arias functional with arbitrary momentum dispersion $T$ and external potential
$V$: $\mathcal{E}_{T,V}^{\mathrm{CA}}(\gamma) = \mathcal{E}_{T,V}^{\mathrm{HF}}(\gamma) -
X[\sqrt{\gamma(1 - \gamma)}]$. -/
def generalCsanyiAriasEnergy {q : ℕ} (T V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) : ℝ :=
  generalHartreeFockEnergy T V γ - exchangeEnergy (γ ∘L (1 - γ)).posSqrt

/-- Definitional unfolding of `generalCsanyiAriasEnergy`. -/
theorem generalCsanyiAriasEnergy_def {q : ℕ} (T V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) :
    generalCsanyiAriasEnergy T V γ =
      generalHartreeFockEnergy T V γ - exchangeEnergy (γ ∘L (1 - γ)).posSqrt := by
  rw [generalCsanyiAriasEnergy]

/-- General Müller functional with arbitrary momentum dispersion $T$ and external potential $V$:
$\mathcal{E}_{T,V}^{\mathrm{M}}(\gamma) = \mathrm{tr}(T(\mathbf{p})\gamma) -
\mathrm{tr}(V(\mathbf{x})\gamma) + D[\rho_\gamma] - X[\sqrt{\gamma}]$. -/
def generalMullerEnergy {q : ℕ} (T V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) : ℝ :=
  generalKineticEnergy T γ - generalExternalEnergy V γ +
    directCoulombEnergy (spinOneBodyDensity γ) - exchangeEnergy γ.posSqrt

/-- Definitional unfolding of `generalMullerEnergy`. -/
theorem generalMullerEnergy_def {q : ℕ} (T V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) :
    generalMullerEnergy T V γ =
      generalKineticEnergy T γ - generalExternalEnergy V γ +
        directCoulombEnergy (spinOneBodyDensity γ) - exchangeEnergy γ.posSqrt := by
  rw [generalMullerEnergy]

/-- Specialization of `generalHartreeFockEnergy` to atomic
$T(\mathbf{p}) = \frac{1}{2}\|\mathbf{p}\|^2$ and $V(\mathbf{x}) = Z / \|\mathbf{x}\|$ on
`IsAdmissibleDensityMatrix γ`. -/
theorem generalHartreeFockEnergy_atomic {q : ℕ} (Z : ℝ)
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : IsAdmissibleDensityMatrix γ) :
    generalHartreeFockEnergy (fun p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) (fun x ↦ Z / ‖x‖) γ =
      hartreeFockEnergy Z γ := by
  rw [generalHartreeFockEnergy_def, hartreeFockEnergy_def,
    generalKineticEnergy_atomic hγ, generalExternalEnergy_atomic]

/-- Specialization of `generalCsanyiAriasEnergy` to atomic
$T(\mathbf{p}) = \frac{1}{2}\|\mathbf{p}\|^2$ and $V(\mathbf{x}) = Z / \|\mathbf{x}\|$ on
`IsAdmissibleDensityMatrix γ`. -/
theorem generalCsanyiAriasEnergy_atomic {q : ℕ} (Z : ℝ)
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : IsAdmissibleDensityMatrix γ) :
    generalCsanyiAriasEnergy (fun p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) (fun x ↦ Z / ‖x‖) γ =
      csanyiAriasEnergy Z γ := by
  rw [generalCsanyiAriasEnergy_def, csanyiAriasEnergy_def, generalHartreeFockEnergy_atomic Z hγ]

/-- Specialization of `generalMullerEnergy` to atomic
$T(\mathbf{p}) = \frac{1}{2}\|\mathbf{p}\|^2$ and $V(\mathbf{x}) = Z / \|\mathbf{x}\|$ on
`IsAdmissibleDensityMatrix γ`. -/
theorem generalMullerEnergy_atomic {q : ℕ} (Z : ℝ)
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : IsAdmissibleDensityMatrix γ) :
    generalMullerEnergy (fun p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) (fun x ↦ Z / ‖x‖) γ =
      mullerEnergy Z γ := by
  rw [generalMullerEnergy_def, mullerEnergy_def,
    generalKineticEnergy_atomic hγ, generalExternalEnergy_atomic]

end Papers.arxiv_2603_15301

end
