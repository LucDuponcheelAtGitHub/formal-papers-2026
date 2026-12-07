module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prateek Prateek, Giuseppe Capobianco, Kai
   Partmann, Kerstin Weinberg, Michael Ortiz, Sigrid Leyendecker, "A variational framework for
   bond-based peridynamics with spatially varying horizons and its asynchronous time
   integration", arXiv:2608.23121 (v2), https://arxiv.org/abs/2608.23121. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23121.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Continuous

import TauCeti.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Micro-Elastic Constitutive Model, Fracture, Critical Time Step, and Bar Boundary Condition

Constitutive relations, damage mechanics, time-step stability criteria, and axial wave-loading
boundary conditions for dual-horizon bond-based peridynamics from Prateek et al.
(`arXiv:2608.23121v2`).

## Main declarations
- Micro-elastic model: `bondStretch`, `microElasticPotential`, `microElasticForce`,
  `hasFDerivAt_microElasticPotential`, `microElasticForce_antisymm`, `microElasticForce_central`,
  `microElasticLagrangian`, `internalPotentialEnergy_microElastic_eq`.
- Calibrated parameters: `ElasticDimensionMode`, `microModulusDH`, `microModulusSH`,
  `microModulusDH_eq_half_SH`, `FractureDimensionMode`, `criticalStretch`, `criticalStretch_pos`.
- Erratum witness (missing `1 / 2` in Lagrangian display):
  `internalPotentialEnergy_microElastic_ne_double_of_nonzero`,
  `internalPotentialEnergy_microElastic_ne_double`.
- Fracture and damage model: `bondDamageIndicator`, `bondDamageIndicator_mem_zero_one`,
  `bondDamageIndicator_antitone`, `damagedPairwiseForce`, `pointDamage`, `pointDamage_mem_Icc`,
  `pointDamage_eq_zero_of_all_intact`, `pointDamage_eq_one_of_all_broken`.
- Critical time step: `sum_horizonFamily_div_norm_eq_properHorizonFamily`,
  `pointCriticalTimeStep`, `regionCriticalTimeStep`, `criticalTimeStep`, `safetyTimeStep`,
  `criticalTimeStep_le_regionCriticalTimeStep`, `safetyTimeStep_pos`.
- Bar velocity boundary condition: `barVelocityBC`, `barVelocityBC_zero`, `barVelocityBC_T`,
  `barVelocityBC_continuous`, `barVelocityBC_continuousAt_T`.

## Source correspondence
- `chapter/constitutive_model.tex`
  (`\label{sec:constitutive_model}`, `\label{eq:micro_potential_bbpd}`,
  `\label{eq:pairwise_force_function_bbpd}`, `\label{eq:pairwise_force_function_bbpd_failure}`,
  `\label{eq:point_damage}`): Section 3 (micro-elastic model, calibrated micro-moduli,
  irreversible bond damage, critical stretch, and point damage).
- `chapter/numerical_examples.tex`
  (`\label{sec:numerical_examples}`): Section 5.1 (critical time step `h_c`, region step `h_c1`,
  and safety factor `h = α h_c`).
- `chapter/bbpd.tex`
  (`\label{sec:wave_prop_in_a_bar}`): Section 2.3 (bar axial velocity boundary condition `v_x(t)`).

## Formalization notes
- In `chapter/constitutive_model.tex` (Section 3.1, lines 40–47, Eq. (26)), the displayed
  Lagrangian omits the factor `1 / 2` from the micro-potential (Eq. (23), lines 14–16) when
  substituting into the total internal potential energy (Eq. (8), `chapter/bbpd.tex`, lines 63–67).
  The exact identity `internalPotentialEnergy_microElastic_eq` carries `(1 / 2 : ℝ)`, and both
  `internalPotentialEnergy_microElastic_ne_double_of_nonzero` and
  `internalPotentialEnergy_microElastic_ne_double` prove that omitting `1 / 2` disagrees with
  `internalPotentialEnergy` whenever an active bond has nonzero stretch and positive volume and
  micro-modulus.
-/

public section

namespace Papers.arxiv_2608_23121

open scoped BigOperators

section MicroElastic

variable {d : ℕ}

/-- Bond stretch $s_{ij}(\mathbf{x}_{ij}) = (\|\mathbf{x}_{ij}\| - \|\mathbf{X}_{ij}\|) /
\|\mathbf{X}_{ij}\|$ between deformed bond vector `x_ij` and reference bond vector `X_ij`. -/
noncomputable def bondStretch (x_ij X_ij : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (‖x_ij‖ - ‖X_ij‖) / ‖X_ij‖

lemma bondStretch_def (x_ij X_ij : EuclideanSpace ℝ (Fin d)) :
    bondStretch x_ij X_ij = (‖x_ij‖ - ‖X_ij‖) / ‖X_ij‖ := by unfold bondStretch; rfl

@[simp, grind =]
lemma bondStretch_self (X_ij : EuclideanSpace ℝ (Fin d)) : bondStretch X_ij X_ij = 0 := by
  rw [bondStretch_def, sub_self, zero_div]

@[simp, grind =]
lemma bondStretch_zero_right (x_ij : EuclideanSpace ℝ (Fin d)) : bondStretch x_ij 0 = 0 := by
  rw [bondStretch_def, norm_zero, div_zero]

@[simp, grind =]
lemma bondStretch_neg_neg (x_ij X_ij : EuclideanSpace ℝ (Fin d)) :
    bondStretch (-x_ij) (-X_ij) = bondStretch x_ij X_ij := by
  rw [bondStretch_def, bondStretch_def, norm_neg, norm_neg]

lemma bondStretch_add_one {x_ij X_ij : EuclideanSpace ℝ (Fin d)} (hX : X_ij ≠ 0) :
    bondStretch x_ij X_ij + 1 = ‖x_ij‖ / ‖X_ij‖ := by
  have hnorm : ‖X_ij‖ ≠ 0 := norm_ne_zero_iff.mpr hX
  rw [bondStretch_def]; field_simp; ring

/-- Micro-elastic bond potential energy density
$\pi^{\mathrm{int}}_{ij}(\mathbf{x}_{ij}, \mathbf{X}_{ij}) =
\frac{1}{2} c s_{ij}(\mathbf{x}_{ij})^2 \|\mathbf{X}_{ij}\|$
for micro-modulus `c`. -/
noncomputable def microElasticPotential (c : ℝ)
    (x_ij X_ij : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * c * (bondStretch x_ij X_ij) ^ 2 * ‖X_ij‖

lemma microElasticPotential_def (c : ℝ) (x_ij X_ij : EuclideanSpace ℝ (Fin d)) :
    microElasticPotential c x_ij X_ij =
      (1 / 2 : ℝ) * c * (bondStretch x_ij X_ij) ^ 2 * ‖X_ij‖ := by
  unfold microElasticPotential; rfl

@[simp, grind =]
lemma microElasticPotential_self (c : ℝ) (X_ij : EuclideanSpace ℝ (Fin d)) :
    microElasticPotential c X_ij X_ij = 0 := by
  rw [microElasticPotential_def, bondStretch_self]; ring

@[simp, grind =]
lemma microElasticPotential_zero_right (c : ℝ) (x_ij : EuclideanSpace ℝ (Fin d)) :
    microElasticPotential c x_ij 0 = 0 := by
  rw [microElasticPotential_def, norm_zero, mul_zero]

@[simp, grind =]
lemma microElasticPotential_neg_neg (c : ℝ) (x_ij X_ij : EuclideanSpace ℝ (Fin d)) :
    microElasticPotential c (-x_ij) (-X_ij) = microElasticPotential c x_ij X_ij := by
  rw [microElasticPotential_def, microElasticPotential_def, bondStretch_neg_neg, norm_neg]

lemma microElasticPotential_nonneg {c : ℝ} (hc : 0 ≤ c)
    (x_ij X_ij : EuclideanSpace ℝ (Fin d)) : 0 ≤ microElasticPotential c x_ij X_ij := by
  rw [microElasticPotential_def]; positivity

/-- Micro-elastic pairwise force density vector
$\mathbf{f}_{ij}(\mathbf{x}_{ij}, \mathbf{X}_{ij}) =
c s_{ij}(\mathbf{x}_{ij}) \frac{\mathbf{x}_{ij}}{\|\mathbf{x}_{ij}\|}$
for micro-modulus `c`. -/
noncomputable def microElasticForce (c : ℝ)
    (x_ij X_ij : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (c * bondStretch x_ij X_ij / ‖x_ij‖) • x_ij

lemma microElasticForce_def (c : ℝ) (x_ij X_ij : EuclideanSpace ℝ (Fin d)) :
    microElasticForce c x_ij X_ij =
      (c * bondStretch x_ij X_ij / ‖x_ij‖) • x_ij := by unfold microElasticForce; rfl

@[simp, grind =]
lemma microElasticForce_self (c : ℝ) (X_ij : EuclideanSpace ℝ (Fin d)) :
    microElasticForce c X_ij X_ij = 0 := by
  rw [microElasticForce_def, bondStretch_self, mul_zero, zero_div, zero_smul]

@[simp, grind =]
lemma microElasticForce_zero_left (c : ℝ) (X_ij : EuclideanSpace ℝ (Fin d)) :
    microElasticForce c 0 X_ij = 0 := by
  rw [microElasticForce_def, smul_zero]

/-- Antisymmetry of the micro-elastic pairwise force under bond reversal for fixed modulus `c`:
$\mathbf{f}_{ij}(-\mathbf{u}, -\mathbf{Y}) = -\mathbf{f}_{ij}(\mathbf{u}, \mathbf{Y})$. -/
theorem microElasticForce_antisymm (c : ℝ) (u Y : EuclideanSpace ℝ (Fin d)) :
    microElasticForce c (-u) (-Y) = -microElasticForce c u Y := by
  rw [microElasticForce_def, microElasticForce_def, bondStretch_neg_neg, norm_neg, smul_neg]

/-- Centrality of the micro-elastic pairwise force: $\mathbf{f}_{ij}(\mathbf{u}, \mathbf{Y})$ is
collinear with the deformed bond vector `u`. -/
theorem microElasticForce_central (c : ℝ) (u Y : EuclideanSpace ℝ (Fin d)) :
    ∃ φ : ℝ, microElasticForce c u Y = φ • u :=
  ⟨c * bondStretch u Y / ‖u‖, microElasticForce_def c u Y⟩

/-- Fréchet differentiability of the micro-elastic potential $y \mapsto \pi^{\mathrm{int}}_{ij}(y,
\mathbf{X}_{ij})$ away from `x_ij = 0` and `X_ij = 0`, whose gradient recovers the pairwise force
vector `microElasticForce c x_ij X_ij`. -/
theorem hasFDerivAt_microElasticPotential (c : ℝ)
    {x_ij X_ij : EuclideanSpace ℝ (Fin d)} (hx : x_ij ≠ 0) (hX : X_ij ≠ 0) :
    HasFDerivAt (fun y ↦ microElasticPotential c y X_ij)
      (innerSL ℝ (microElasticForce c x_ij X_ij)) x_ij := by
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖)
      (‖x_ij‖⁻¹ • innerSL ℝ x_ij) x_ij := TauCeti.hasFDerivAt_norm_of_ne hx
  have hstretch : HasFDerivAt (fun y ↦ ‖X_ij‖⁻¹ * (‖y‖ - ‖X_ij‖))
      (‖X_ij‖⁻¹ • (‖x_ij‖⁻¹ • innerSL ℝ x_ij)) x_ij :=
    (hnorm.sub_const ‖X_ij‖).const_mul ‖X_ij‖⁻¹
  have hpot : HasFDerivAt
      (fun y ↦ ((1 / 2 : ℝ) * c * ‖X_ij‖) * (‖X_ij‖⁻¹ * (‖y‖ - ‖X_ij‖)) ^ 2)
      (((1 / 2 : ℝ) * c * ‖X_ij‖) •
        (((2 : ℕ) • (‖X_ij‖⁻¹ * (‖x_ij‖ - ‖X_ij‖)) ^ (2 - 1)) •
          (‖X_ij‖⁻¹ • (‖x_ij‖⁻¹ • innerSL ℝ x_ij)))) x_ij :=
    (hstretch.pow 2).const_mul ((1 / 2 : ℝ) * c * ‖X_ij‖)
  have hfun : (fun y ↦ ((1 / 2 : ℝ) * c * ‖X_ij‖) * (‖X_ij‖⁻¹ * (‖y‖ - ‖X_ij‖)) ^ 2) =
      fun y ↦ microElasticPotential c y X_ij := by
    funext y; rw [microElasticPotential_def, bondStretch_def, div_eq_inv_mul]; ring
  have hderiv :
      ((1 / 2 : ℝ) * c * ‖X_ij‖) •
        (((2 : ℕ) • (‖X_ij‖⁻¹ * (‖x_ij‖ - ‖X_ij‖)) ^ (2 - 1)) •
          (‖X_ij‖⁻¹ • (‖x_ij‖⁻¹ • innerSL ℝ x_ij))) =
        innerSL ℝ (microElasticForce c x_ij X_ij) := by
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
      microElasticForce_def, real_inner_smul_left, bondStretch_def, div_eq_mul_inv]
    have hmul : ‖X_ij‖ * ‖X_ij‖⁻¹ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mpr hX)
    calc _
        = c * (‖X_ij‖ * ‖X_ij‖⁻¹) * ((‖x_ij‖ - ‖X_ij‖) * ‖X_ij‖⁻¹) *
            ‖x_ij‖⁻¹ * inner ℝ x_ij v := by norm_num; ring
      _ = _ := by rw [hmul]; ring
  rw [← hfun, ← hderiv]
  exact hpot

end MicroElastic

section CalibratedParameters

/-- Geometric dimension reduction mode for calibrating the peridynamic micro-modulus `c(δ)`. -/
inductive ElasticDimensionMode : Type
  /-- One-dimensional bar with cross-sectional area `A`. -/
  | oneD (A : ℝ)
  /-- Three-dimensional continuum (`ν = 1 / 4`). -/
  | threeD
  /-- Two-dimensional plane stress with thickness `z` (`ν = 1 / 3`). -/
  | planeStress (z : ℝ)
  /-- Two-dimensional plane strain with thickness `z` (`ν = 1 / 4`). -/
  | planeStrain (z : ℝ)

/-- Calibrated dual-horizon bond-based peridynamic micro-modulus `c(δ)` for Young's modulus `E`
and horizon `δ`. -/
noncomputable def microModulusDH (mode : ElasticDimensionMode) (E δ : ℝ) : ℝ :=
  match mode with
  | .oneD A => E / (δ ^ 2 * A)
  | .threeD => 6 * E / (Real.pi * δ ^ 4)
  | .planeStress z => 9 * E / (2 * Real.pi * δ ^ 3 * z)
  | .planeStrain z => 24 * E / (5 * Real.pi * δ ^ 3 * z)

/-- Calibrated single-horizon bond-based peridynamic micro-modulus, equal to `2 * microModulusDH`.
-/
noncomputable def microModulusSH (mode : ElasticDimensionMode) (E δ : ℝ) : ℝ :=
  2 * microModulusDH mode E δ

@[simp, grind =]
lemma microModulusDH_oneD (A E δ : ℝ) :
    microModulusDH (.oneD A) E δ = E / (δ ^ 2 * A) := by unfold microModulusDH; rfl

@[simp, grind =]
lemma microModulusDH_threeD (E δ : ℝ) :
    microModulusDH .threeD E δ = 6 * E / (Real.pi * δ ^ 4) := by unfold microModulusDH; rfl

@[simp, grind =]
lemma microModulusDH_planeStress (z E δ : ℝ) :
    microModulusDH (.planeStress z) E δ = 9 * E / (2 * Real.pi * δ ^ 3 * z) := by
  unfold microModulusDH; rfl

@[simp, grind =]
lemma microModulusDH_planeStrain (z E δ : ℝ) :
    microModulusDH (.planeStrain z) E δ = 24 * E / (5 * Real.pi * δ ^ 3 * z) := by
  unfold microModulusDH; rfl

lemma microModulusSH_def (mode : ElasticDimensionMode) (E δ : ℝ) :
    microModulusSH mode E δ = 2 * microModulusDH mode E δ := by unfold microModulusSH; rfl

/-- The DHBB-PD calibrated micro-modulus is exactly half of the SHBB-PD micro-modulus. -/
theorem microModulusDH_eq_half_SH (mode : ElasticDimensionMode) (E δ : ℝ) :
    microModulusDH mode E δ = (1 / 2 : ℝ) * microModulusSH mode E δ := by
  rw [microModulusSH_def]; ring

theorem microModulusDH_oneD_pos {A E δ : ℝ} (hA : 0 < A) (hE : 0 < E) (hδ : 0 < δ) :
    0 < microModulusDH (.oneD A) E δ := by rw [microModulusDH_oneD]; positivity

theorem microModulusDH_threeD_pos {E δ : ℝ} (hE : 0 < E) (hδ : 0 < δ) :
    0 < microModulusDH .threeD E δ := by
  rw [microModulusDH_threeD]; have hpi := Real.pi_pos; positivity

theorem microModulusDH_planeStress_pos {z E δ : ℝ} (hz : 0 < z) (hE : 0 < E) (hδ : 0 < δ) :
    0 < microModulusDH (.planeStress z) E δ := by
  rw [microModulusDH_planeStress]; have hpi := Real.pi_pos; positivity

theorem microModulusDH_planeStrain_pos {z E δ : ℝ} (hz : 0 < z) (hE : 0 < E) (hδ : 0 < δ) :
    0 < microModulusDH (.planeStrain z) E δ := by
  rw [microModulusDH_planeStrain]; have hpi := Real.pi_pos; positivity

theorem microModulusSH_pos_of_DH_pos {mode : ElasticDimensionMode} {E δ : ℝ}
    (hDH : 0 < microModulusDH mode E δ) : 0 < microModulusSH mode E δ := by
  rw [microModulusSH_def]; linarith

/-- Fracture dimension mode for critical bond stretch `s_c(δ)`. -/
inductive FractureDimensionMode : Type
  /-- Three-dimensional fracture mode. -/
  | threeD
  /-- Two-dimensional plane stress fracture mode. -/
  | planeStress
  /-- Two-dimensional plane strain fracture mode. -/
  | planeStrain

/-- Critical bond stretch $s_c(\delta)$ expressed in terms of fracture energy release rate `G_c`,
Young's modulus `E`, and horizon `δ`. -/
noncomputable def criticalStretch (mode : FractureDimensionMode) (G_c E δ : ℝ) : ℝ :=
  match mode with
  | .threeD => Real.sqrt (5 * G_c / (6 * E * δ))
  | .planeStress => Real.sqrt (4 * Real.pi * G_c / (9 * E * δ))
  | .planeStrain => Real.sqrt (5 * Real.pi * G_c / (12 * E * δ))

@[simp, grind =]
lemma criticalStretch_threeD (G_c E δ : ℝ) :
    criticalStretch .threeD G_c E δ = Real.sqrt (5 * G_c / (6 * E * δ)) := by
  unfold criticalStretch; rfl

@[simp, grind =]
lemma criticalStretch_planeStress (G_c E δ : ℝ) :
    criticalStretch .planeStress G_c E δ = Real.sqrt (4 * Real.pi * G_c / (9 * E * δ)) := by
  unfold criticalStretch; rfl

@[simp, grind =]
lemma criticalStretch_planeStrain (G_c E δ : ℝ) :
    criticalStretch .planeStrain G_c E δ = Real.sqrt (5 * Real.pi * G_c / (12 * E * δ)) := by
  unfold criticalStretch; rfl

/-- Positivity of the critical stretch `s_c(δ)` whenever `0 < G_c`, `0 < E`, and `0 < δ`. -/
theorem criticalStretch_pos (mode : FractureDimensionMode) {G_c E δ : ℝ}
    (hG : 0 < G_c) (hE : 0 < E) (hδ : 0 < δ) :
    0 < criticalStretch mode G_c E δ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  cases mode
  · rw [criticalStretch_threeD]; positivity
  · rw [criticalStretch_planeStress]; positivity
  · rw [criticalStretch_planeStrain]; positivity

end CalibratedParameters

section MicroElasticEnergyAndErratum

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- Exact total internal potential energy of the discrete micro-elastic DHBB-PD body, carrying the
factor `1 / 2` from the micro-potential density `microElasticPotential`. -/
theorem internalPotentialEnergy_microElastic_eq (X : ι → EuclideanSpace ℝ (Fin d))
    (V δ : ι → ℝ) (c : ℝ → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) :
    internalPotentialEnergy X V δ
      (fun _ j x_ij X_ij ↦ microElasticPotential (c (δ j)) x_ij X_ij) x =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j ∈ horizonFamily X δ i,
        c (δ j) * (bondStretch (defBond x i j) (refBond X i j)) ^ 2 *
          ‖refBond X i j‖ * V j * V i := by
  rw [internalPotentialEnergy_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [microElasticPotential_def]; ring

/-- Exact micro-elastic DHBB-PD Lagrangian $L(\mathbf{x}, \dot{\mathbf{x}}) = T(\dot{\mathbf{x}}) -
\Pi^{\mathrm{int}}(\mathbf{x}) - \Pi^{\mathrm{ext}}(\mathbf{x})$. -/
noncomputable def microElasticLagrangian (X : ι → EuclideanSpace ℝ (Fin d))
    (ϱ V δ : ι → ℝ) (c : ℝ → ℝ) (piExt : (ι → EuclideanSpace ℝ (Fin d)) → ℝ)
    (x v : ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  kineticEnergy ϱ V v -
    internalPotentialEnergy X V δ
      (fun _ j x_ij X_ij ↦ microElasticPotential (c (δ j)) x_ij X_ij) x -
    piExt x

lemma microElasticLagrangian_def (X : ι → EuclideanSpace ℝ (Fin d))
    (ϱ V δ : ι → ℝ) (c : ℝ → ℝ) (piExt : (ι → EuclideanSpace ℝ (Fin d)) → ℝ)
    (x v : ι → EuclideanSpace ℝ (Fin d)) :
    microElasticLagrangian X ϱ V δ c piExt x v =
      kineticEnergy ϱ V v -
        internalPotentialEnergy X V δ
          (fun _ j x_ij X_ij ↦ microElasticPotential (c (δ j)) x_ij X_ij) x -
        piExt x := by unfold microElasticLagrangian; rfl

/-- Expanded micro-elastic DHBB-PD Lagrangian with the exact `1 / 2` factor on both kinetic and
internal potential energy sums. -/
theorem microElasticLagrangian_eq (X : ι → EuclideanSpace ℝ (Fin d))
    (ϱ V δ : ι → ℝ) (c : ℝ → ℝ) (piExt : (ι → EuclideanSpace ℝ (Fin d)) → ℝ)
    (x v : ι → EuclideanSpace ℝ (Fin d)) :
    microElasticLagrangian X ϱ V δ c piExt x v =
      (1 / 2 : ℝ) * ∑ i : ι, ϱ i * V i * ‖v i‖ ^ 2 -
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j ∈ horizonFamily X δ i,
          c (δ j) * (bondStretch (defBond x i j) (refBond X i j)) ^ 2 *
            ‖refBond X i j‖ * V j * V i -
        piExt x := by
  rw [microElasticLagrangian_def, kineticEnergy_def, internalPotentialEnergy_microElastic_eq]

/-- General erratum theorem: under nonnegative micro-moduli and voxel volumes, whenever some
active bond `(i₀, j₀)` with `j₀ ∈ horizonFamily X δ i₀` has positive modulus, positive volumes,
nonzero reference vector, and nonzero bond stretch, the internal potential energy formula omitting
`1 / 2` disagrees with `internalPotentialEnergy`. -/
theorem internalPotentialEnergy_microElastic_ne_double_of_nonzero
    {X : ι → EuclideanSpace ℝ (Fin d)} {V δ : ι → ℝ} {c : ℝ → ℝ}
    {x : ι → EuclideanSpace ℝ (Fin d)}
    (hc : ∀ j, 0 ≤ c (δ j)) (hV : ∀ i, 0 ≤ V i)
    (hbond : ∃ i₀ : ι, ∃ j₀ ∈ horizonFamily X δ i₀,
      0 < c (δ j₀) ∧ 0 < V i₀ ∧ 0 < V j₀ ∧
      refBond X i₀ j₀ ≠ 0 ∧ bondStretch (defBond x i₀ j₀) (refBond X i₀ j₀) ≠ 0) :
    internalPotentialEnergy X V δ
        (fun _ j x_ij X_ij ↦ microElasticPotential (c (δ j)) x_ij X_ij) x ≠
      ∑ i : ι, ∑ j ∈ horizonFamily X δ i,
        c (δ j) * (bondStretch (defBond x i j) (refBond X i j)) ^ 2 *
          ‖refBond X i j‖ * V j * V i := by
  rw [internalPotentialEnergy_microElastic_eq]
  obtain ⟨i₀, j₀, hj₀, hcj₀, hVi₀, hVj₀, hX₀, hs₀⟩ := hbond
  have hterm_nonneg : ∀ i : ι, ∀ j ∈ horizonFamily X δ i,
      0 ≤ c (δ j) * (bondStretch (defBond x i j) (refBond X i j)) ^ 2 *
        ‖refBond X i j‖ * V j * V i := fun i j _ ↦ by
    have hci := hc j; have hVi := hV i; have hVj := hV j; positivity
  have hterm_pos :
      0 < c (δ j₀) * (bondStretch (defBond x i₀ j₀) (refBond X i₀ j₀)) ^ 2 *
        ‖refBond X i₀ j₀‖ * V j₀ * V i₀ := by
    have hnorm : 0 < ‖refBond X i₀ j₀‖ := norm_pos_iff.mpr hX₀
    have hs2 : 0 < (bondStretch (defBond x i₀ j₀) (refBond X i₀ j₀)) ^ 2 := sq_pos_of_ne_zero hs₀
    positivity
  have hS_pos :
      0 < ∑ i : ι, ∑ j ∈ horizonFamily X δ i,
        c (δ j) * (bondStretch (defBond x i j) (refBond X i j)) ^ 2 *
          ‖refBond X i j‖ * V j * V i :=
    Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg (hterm_nonneg i))
      ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (hterm_nonneg i₀) ⟨j₀, hj₀, hterm_pos⟩⟩
  linarith

/-- The exact micro-elastic Lagrangian disagrees with the displayed Lagrangian formula omitting
`1 / 2` whenever an active bond has nonzero stretch and positive volume and micro-modulus. -/
theorem microElasticLagrangian_ne_omittedHalf_of_nonzero
    {X : ι → EuclideanSpace ℝ (Fin d)} {ϱ V δ : ι → ℝ} {c : ℝ → ℝ}
    {piExt : (ι → EuclideanSpace ℝ (Fin d)) → ℝ} {x v : ι → EuclideanSpace ℝ (Fin d)}
    (hc : ∀ j, 0 ≤ c (δ j)) (hV : ∀ i, 0 ≤ V i)
    (hbond : ∃ i₀ : ι, ∃ j₀ ∈ horizonFamily X δ i₀,
      0 < c (δ j₀) ∧ 0 < V i₀ ∧ 0 < V j₀ ∧
      refBond X i₀ j₀ ≠ 0 ∧ bondStretch (defBond x i₀ j₀) (refBond X i₀ j₀) ≠ 0) :
    microElasticLagrangian X ϱ V δ c piExt x v ≠
      kineticEnergy ϱ V v -
        (∑ i : ι, ∑ j ∈ horizonFamily X δ i,
          c (δ j) * (bondStretch (defBond x i j) (refBond X i j)) ^ 2 *
            ‖refBond X i j‖ * V j * V i) -
        piExt x := by
  have hne := internalPotentialEnergy_microElastic_ne_double_of_nonzero hc hV hbond
  rw [microElasticLagrangian_def]
  exact fun h ↦ hne (by linarith)

/-- Two-point reference configuration along the first axis for the micro-elastic Lagrangian
erratum witness (`X₀ = 0`, `X₁ = e₁`). -/
def erratumRefPos (i : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![if i = 0 then (0 : ℝ) else 1, 0, 0]

/-- Two-point deformed configuration with unit stretch (`x₀ = 0`, `x₁ = 2 e₁`). -/
def erratumDefPos (i : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![if i = 0 then (0 : ℝ) else 2, 0, 0]

/-- Concrete 2-point erratum witness showing that the Lagrangian expression omitting the factor
`1 / 2` disagrees with `internalPotentialEnergy` (`1 ≠ 2`) even for unit calibrated 1D modulus,
unit volumes, unit horizons, and nonzero bond stretch `s = 1`. -/
theorem internalPotentialEnergy_microElastic_ne_double :
    let V : Fin 2 → ℝ := fun _ ↦ 1
    let δ : Fin 2 → ℝ := fun _ ↦ 1
    let c : ℝ → ℝ := microModulusDH (.oneD 1) 1
    internalPotentialEnergy erratumRefPos V δ
        (fun _ j x_ij X_ij ↦ microElasticPotential (c (δ j)) x_ij X_ij) erratumDefPos ≠
      ∑ i : Fin 2, ∑ j ∈ horizonFamily erratumRefPos δ i,
        c (δ j) * (bondStretch (defBond erratumDefPos i j) (refBond erratumRefPos i j)) ^ 2 *
          ‖refBond erratumRefPos i j‖ * V j * V i := by
  intro V δ c
  have href01 : refBond erratumRefPos 0 1 = WithLp.toLp 2 ![1, 0, 0] := by
    ext k; fin_cases k <;> simp [refBond_def, erratumRefPos]
  have hdef01 : defBond erratumDefPos 0 1 = WithLp.toLp 2 ![2, 0, 0] := by
    ext k; fin_cases k <;> simp [defBond_def, erratumDefPos]
  have hnorm_ref : ‖refBond erratumRefPos 0 1‖ = 1 := by
    rw [href01, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
  have hnorm_def : ‖defBond erratumDefPos 0 1‖ = 2 := by
    rw [hdef01, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
  have hmem01 : (1 : Fin 2) ∈ horizonFamily erratumRefPos δ 0 := by
    rw [mem_horizonFamily_iff, hnorm_ref]
  have hc_nonneg : ∀ j : Fin 2, 0 ≤ c (δ j) := fun j ↦ by simp [c, δ, microModulusDH_oneD]
  have hV_nonneg : ∀ i : Fin 2, 0 ≤ V i := fun i ↦ by norm_num [V]
  have hc1_pos : 0 < c (δ 1) := by simp [c, δ, microModulusDH_oneD]
  have href_ne : refBond erratumRefPos 0 1 ≠ 0 := by
    intro h; rw [h, norm_zero] at hnorm_ref; norm_num at hnorm_ref
  have hs_ne : bondStretch (defBond erratumDefPos 0 1) (refBond erratumRefPos 0 1) ≠ 0 := by
    rw [bondStretch_def, hnorm_def, hnorm_ref]; norm_num
  exact internalPotentialEnergy_microElastic_ne_double_of_nonzero hc_nonneg hV_nonneg
    ⟨0, 1, hmem01, hc1_pos, by norm_num [V], by norm_num [V], href_ne, hs_ne⟩

end MicroElasticEnergyAndErratum

section DamageAndFracture

variable {ι : Type*} {d : ℕ}

/-- History-dependent irreversible bond damage indicator $\mu_{ij}(t) \in \{0, 1\}$: equals `1` if
the bond stretch `s i j t'` stays strictly below the critical stretch `s_c` for all `0 ≤ t' ≤ t`,
and `0` once the bond breaks. -/
noncomputable def bondDamageIndicator (s : ι → ι → ℝ → ℝ) (s_c : ℝ) (i j : ι) (t : ℝ) : ℝ := by
  classical
  exact if ∀ t' ∈ Set.Icc 0 t, s i j t' < s_c then 1 else 0

lemma bondDamageIndicator_eq_one_iff (s : ι → ι → ℝ → ℝ) (s_c : ℝ) (i j : ι) (t : ℝ) :
    bondDamageIndicator s s_c i j t = 1 ↔ ∀ t' ∈ Set.Icc 0 t, s i j t' < s_c := by
  classical
  unfold bondDamageIndicator
  split_ifs with h
  · simp only [true_iff]; exact h
  · simp only [zero_ne_one, false_iff]; exact h

lemma bondDamageIndicator_eq_zero_iff (s : ι → ι → ℝ → ℝ) (s_c : ℝ) (i j : ι) (t : ℝ) :
    bondDamageIndicator s s_c i j t = 0 ↔ ∃ t' ∈ Set.Icc 0 t, s_c ≤ s i j t' := by
  classical
  unfold bondDamageIndicator
  split_ifs with h
  · simp only [one_ne_zero, false_iff, not_exists, not_and, not_le]; exact h
  · simp only [true_iff]; push Not at h; exact h

/-- Binary range of the bond damage indicator: $\mu_{ij}(t) \in \{0, 1\}$. -/
theorem bondDamageIndicator_mem_zero_one (s : ι → ι → ℝ → ℝ) (s_c : ℝ) (i j : ι) (t : ℝ) :
    bondDamageIndicator s s_c i j t = 0 ∨ bondDamageIndicator s s_c i j t = 1 := by
  classical
  unfold bondDamageIndicator
  split_ifs <;> simp

lemma bondDamageIndicator_nonneg (s : ι → ι → ℝ → ℝ) (s_c : ℝ) (i j : ι) (t : ℝ) :
    0 ≤ bondDamageIndicator s s_c i j t := by
  rcases bondDamageIndicator_mem_zero_one s s_c i j t with h | h <;> linarith

lemma bondDamageIndicator_le_one (s : ι → ι → ℝ → ℝ) (s_c : ℝ) (i j : ι) (t : ℝ) :
    bondDamageIndicator s s_c i j t ≤ 1 := by
  rcases bondDamageIndicator_mem_zero_one s s_c i j t with h | h <;> linarith

/-- Irreversibility of bond damage: for `t₁ ≤ t₂`, `μ_{ij}(t₂) ≤ μ_{ij}(t₁)`, so a broken bond
cannot heal. -/
theorem bondDamageIndicator_antitone (s : ι → ι → ℝ → ℝ) (s_c : ℝ) (i j : ι)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    bondDamageIndicator s s_c i j t₂ ≤ bondDamageIndicator s s_c i j t₁ := by
  rcases bondDamageIndicator_mem_zero_one s s_c i j t₂ with h2 | h2
  · rw [h2]; exact bondDamageIndicator_nonneg s s_c i j t₁
  · have h1 : bondDamageIndicator s s_c i j t₁ = 1 := by
      rw [bondDamageIndicator_eq_one_iff] at h2 ⊢
      exact fun t' ht' ↦ h2 t' ⟨ht'.1, ht'.2.trans ht⟩
    rw [h2, h1]

theorem bondDamageIndicator_eq_zero_of_le (s : ι → ι → ℝ → ℝ) (s_c : ℝ) (i j : ι)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (h0 : bondDamageIndicator s s_c i j t₁ = 0) :
    bondDamageIndicator s s_c i j t₂ = 0 := by
  have hle := bondDamageIndicator_antitone s s_c i j ht
  have hnn := bondDamageIndicator_nonneg s s_c i j t₂
  linarith

/-- Pairwise micro-elastic force modified by a scalar damage indicator `μ`:
$\mathbf{f}_{ij} = c \mu s_{ij} \frac{\mathbf{x}_{ij}}{\|\mathbf{x}_{ij}\|}$. -/
noncomputable def damagedPairwiseForce (c μ : ℝ)
    (x_ij X_ij : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  μ • microElasticForce c x_ij X_ij

lemma damagedPairwiseForce_def (c μ : ℝ) (x_ij X_ij : EuclideanSpace ℝ (Fin d)) :
    damagedPairwiseForce c μ x_ij X_ij = μ • microElasticForce c x_ij X_ij := by
  unfold damagedPairwiseForce; rfl

lemma damagedPairwiseForce_eq (c μ : ℝ) (x_ij X_ij : EuclideanSpace ℝ (Fin d)) :
    damagedPairwiseForce c μ x_ij X_ij =
      (c * μ * bondStretch x_ij X_ij / ‖x_ij‖) • x_ij := by
  rw [damagedPairwiseForce_def, microElasticForce_def, smul_smul]; congr 1; ring

@[simp, grind =]
lemma damagedPairwiseForce_one (c : ℝ) (x_ij X_ij : EuclideanSpace ℝ (Fin d)) :
    damagedPairwiseForce c 1 x_ij X_ij = microElasticForce c x_ij X_ij := by
  rw [damagedPairwiseForce_def, one_smul]

@[simp, grind =]
lemma damagedPairwiseForce_zero (c : ℝ) (x_ij X_ij : EuclideanSpace ℝ (Fin d)) :
    damagedPairwiseForce c 0 x_ij X_ij = 0 := by rw [damagedPairwiseForce_def, zero_smul]

theorem damagedPairwiseForce_antisymm (c μ : ℝ) (u Y : EuclideanSpace ℝ (Fin d)) :
    damagedPairwiseForce c μ (-u) (-Y) = -damagedPairwiseForce c μ u Y := by
  rw [damagedPairwiseForce_def, damagedPairwiseForce_def, microElasticForce_antisymm, smul_neg]

theorem damagedPairwiseForce_central (c μ : ℝ) (u Y : EuclideanSpace ℝ (Fin d)) :
    ∃ φ : ℝ, damagedPairwiseForce c μ u Y = φ • u :=
  ⟨c * μ * bondStretch u Y / ‖u‖, damagedPairwiseForce_eq c μ u Y⟩

/-- Volume-weighted local damage at material point `i`:
$D_i = 1 - \frac{\sum_{j \in \mathscr{H}_i} \mu_{ij} V_j}{\sum_{j \in \mathscr{H}_i} V_j}$. -/
noncomputable def pointDamage [Fintype ι] (X : ι → EuclideanSpace ℝ (Fin d))
    (V δ : ι → ℝ) (μ : ι → ι → ℝ) (i : ι) : ℝ :=
  1 - (∑ j ∈ horizonFamily X δ i, μ i j * V j) / (∑ j ∈ horizonFamily X δ i, V j)

lemma pointDamage_def [Fintype ι] (X : ι → EuclideanSpace ℝ (Fin d))
    (V δ : ι → ℝ) (μ : ι → ι → ℝ) (i : ι) :
    pointDamage X V δ μ i =
      1 - (∑ j ∈ horizonFamily X δ i, μ i j * V j) / (∑ j ∈ horizonFamily X δ i, V j) := by
  unfold pointDamage; rfl

/-- Local damage satisfies $0 \le D_i \le 1$ when voxel volumes are nonnegative with positive
horizon total volume and bond damage indicators lie in `[0, 1]`. -/
theorem pointDamage_mem_Icc [Fintype ι] {X : ι → EuclideanSpace ℝ (Fin d)}
    {V δ : ι → ℝ} {μ : ι → ι → ℝ} {i : ι}
    (hV : ∀ j, 0 ≤ V j)
    (hsum : 0 < ∑ j ∈ horizonFamily X δ i, V j)
    (hμ : ∀ j, 0 ≤ μ i j ∧ μ i j ≤ 1) :
    pointDamage X V δ μ i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [pointDamage_def, Set.mem_Icc]
  have hnum_nonneg : 0 ≤ ∑ j ∈ horizonFamily X δ i, μ i j * V j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hμ j).1 (hV j)
  have hnum_le : (∑ j ∈ horizonFamily X δ i, μ i j * V j) ≤ ∑ j ∈ horizonFamily X δ i, V j :=
    Finset.sum_le_sum fun j _ ↦ by simpa using mul_le_mul_of_nonneg_right (hμ j).2 (hV j)
  have hdiv_le : (∑ j ∈ horizonFamily X δ i, μ i j * V j) /
      (∑ j ∈ horizonFamily X δ i, V j) ≤ 1 := (div_le_one hsum).mpr hnum_le
  have hdiv_nonneg : 0 ≤ (∑ j ∈ horizonFamily X δ i, μ i j * V j) /
      (∑ j ∈ horizonFamily X δ i, V j) := div_nonneg hnum_nonneg hsum.le
  exact ⟨by linarith, by linarith⟩

/-- When all bonds in $\mathscr{H}_i$ are intact (`μ i j = 1`) and the horizon volume sum is
nonzero, the local point damage vanishes (`D_i = 0`). -/
theorem pointDamage_eq_zero_of_all_intact [Fintype ι] {X : ι → EuclideanSpace ℝ (Fin d)}
    {V δ : ι → ℝ} {μ : ι → ι → ℝ} {i : ι}
    (hsum : ∑ j ∈ horizonFamily X δ i, V j ≠ 0)
    (hμ : ∀ j ∈ horizonFamily X δ i, μ i j = 1) :
    pointDamage X V δ μ i = 0 := by
  rw [pointDamage_def]
  have hnum : (∑ j ∈ horizonFamily X δ i, μ i j * V j) = ∑ j ∈ horizonFamily X δ i, V j :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hμ j hj, one_mul]
  rw [hnum, div_self hsum, sub_self]

/-- When all bonds in $\mathscr{H}_i$ are broken (`μ i j = 0`), the local point damage equals `1`.
-/
theorem pointDamage_eq_one_of_all_broken [Fintype ι] {X : ι → EuclideanSpace ℝ (Fin d)}
    {V δ : ι → ℝ} {μ : ι → ι → ℝ} {i : ι}
    (hμ : ∀ j ∈ horizonFamily X δ i, μ i j = 0) : pointDamage X V δ μ i = 1 := by
  rw [pointDamage_def]
  have hnum : (∑ j ∈ horizonFamily X δ i, μ i j * V j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hμ j hj, zero_mul]
  rw [hnum, zero_div, sub_zero]

end DamageAndFracture

section CriticalTimeStep

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- Because `‖refBond X i i‖ = 0` gives `c (δ i) * V i / 0 = 0` in Lean, summing the stiffness
denominator over the full horizon family $\mathscr{H}_i$ agrees identically with summing over the
proper horizon family $\mathscr{H}_i \setminus \{i\}$. -/
theorem sum_horizonFamily_div_norm_eq_properHorizonFamily
    (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ) (c : ℝ → ℝ) (i : ι) :
    (∑ j ∈ horizonFamily X δ i, c (δ j) * V j / ‖refBond X i j‖) =
      ∑ j ∈ properHorizonFamily X δ i, c (δ j) * V j / ‖refBond X i j‖ := by
  classical
  rw [properHorizonFamily_def]
  by_cases hi : i ∈ horizonFamily X δ i
  · have h := Finset.add_sum_erase (horizonFamily X δ i)
      (fun j ↦ c (δ j) * V j / ‖refBond X i j‖) hi
    have hself : c (δ i) * V i / ‖refBond X i i‖ = 0 := by rw [refBond_self, norm_zero, div_zero]
    rw [hself, zero_add] at h
    exact h.symm
  · rw [Finset.erase_eq_of_notMem hi]

/-- Critical explicit time step at material point `i`, guarded over `properHorizonFamily X δ i`
to exclude the self-bond `j = i`. -/
noncomputable def pointCriticalTimeStep (X : ι → EuclideanSpace ℝ (Fin d))
    (ϱ V δ : ι → ℝ) (c : ℝ → ℝ) (i : ι) : ℝ :=
  Real.sqrt ((2 * ϱ i) /
    ∑ j ∈ properHorizonFamily X δ i, c (δ j) * V j / ‖refBond X i j‖)

lemma pointCriticalTimeStep_def (X : ι → EuclideanSpace ℝ (Fin d))
    (ϱ V δ : ι → ℝ) (c : ℝ → ℝ) (i : ι) :
    pointCriticalTimeStep X ϱ V δ c i =
      Real.sqrt ((2 * ϱ i) /
        ∑ j ∈ properHorizonFamily X δ i, c (δ j) * V j / ‖refBond X i j‖) := by
  unfold pointCriticalTimeStep; rfl

lemma pointCriticalTimeStep_eq_horizonFamily (X : ι → EuclideanSpace ℝ (Fin d))
    (ϱ V δ : ι → ℝ) (c : ℝ → ℝ) (i : ι) :
    pointCriticalTimeStep X ϱ V δ c i =
      Real.sqrt ((2 * ϱ i) /
        ∑ j ∈ horizonFamily X δ i, c (δ j) * V j / ‖refBond X i j‖) := by
  rw [pointCriticalTimeStep_def, sum_horizonFamily_div_norm_eq_properHorizonFamily]

/-- Positivity of the pointwise critical time step when density `ϱ i > 0`, proper neighbor
volumes and moduli are positive, the proper horizon family is nonempty, and reference points are
separated from `X i`. -/
theorem pointCriticalTimeStep_pos {X : ι → EuclideanSpace ℝ (Fin d)}
    {ϱ V δ : ι → ℝ} {c : ℝ → ℝ} {i : ι} (hϱ : 0 < ϱ i)
    (hprop : (properHorizonFamily X δ i).Nonempty)
    (hc : ∀ j ∈ properHorizonFamily X δ i, 0 < c (δ j))
    (hV : ∀ j ∈ properHorizonFamily X δ i, 0 < V j)
    (hX : ∀ j ∈ properHorizonFamily X δ i, refBond X i j ≠ 0) :
    0 < pointCriticalTimeStep X ϱ V δ c i := by
  rw [pointCriticalTimeStep_def]
  have hdenom : 0 < ∑ j ∈ properHorizonFamily X δ i, c (δ j) * V j / ‖refBond X i j‖ := by
    refine Finset.sum_pos (fun j hj ↦ ?_) hprop
    have hcj := hc j hj; have hVj := hV j hj
    have hnorm : 0 < ‖refBond X i j‖ := norm_pos_iff.mpr (hX j hj)
    positivity
  positivity

/-- Regionwise critical time step $h_{c1} = \min_{i \in \Omega_1} h_{c, i}$ over a nonempty finite
region `Ω₁`. -/
noncomputable def regionCriticalTimeStep (X : ι → EuclideanSpace ℝ (Fin d))
    (ϱ V δ : ι → ℝ) (c : ℝ → ℝ) (Ω₁ : Finset ι) (hΩ : Ω₁.Nonempty) : ℝ :=
  Ω₁.inf' hΩ (pointCriticalTimeStep X ϱ V δ c)

lemma regionCriticalTimeStep_def (X : ι → EuclideanSpace ℝ (Fin d))
    (ϱ V δ : ι → ℝ) (c : ℝ → ℝ) (Ω₁ : Finset ι) (hΩ : Ω₁.Nonempty) :
    regionCriticalTimeStep X ϱ V δ c Ω₁ hΩ =
      Ω₁.inf' hΩ (pointCriticalTimeStep X ϱ V δ c) := by unfold regionCriticalTimeStep; rfl

/-- Global critical time step $h_c = \min_i h_{c, i}$ across all material points. -/
noncomputable def criticalTimeStep [Nonempty ι] (X : ι → EuclideanSpace ℝ (Fin d))
    (ϱ V δ : ι → ℝ) (c : ℝ → ℝ) : ℝ :=
  regionCriticalTimeStep X ϱ V δ c Finset.univ Finset.univ_nonempty

lemma criticalTimeStep_def [Nonempty ι] (X : ι → EuclideanSpace ℝ (Fin d))
    (ϱ V δ : ι → ℝ) (c : ℝ → ℝ) :
    criticalTimeStep X ϱ V δ c =
      Finset.univ.inf' Finset.univ_nonempty (pointCriticalTimeStep X ϱ V δ c) := by
  unfold criticalTimeStep regionCriticalTimeStep; rfl

/-- Scaled explicit time step $h = \alpha h_c$ with stability safety factor `α`. -/
def safetyTimeStep (α h_c : ℝ) : ℝ := α * h_c

lemma safetyTimeStep_def (α h_c : ℝ) : safetyTimeStep α h_c = α * h_c := by
  unfold safetyTimeStep; rfl

/-- The global critical time step is bounded above by the critical time step of every nonempty
region `Ω₁ ⊆ Finset.univ`. -/
theorem criticalTimeStep_le_regionCriticalTimeStep [Nonempty ι]
    (X : ι → EuclideanSpace ℝ (Fin d)) (ϱ V δ : ι → ℝ) (c : ℝ → ℝ)
    (Ω₁ : Finset ι) (hΩ : Ω₁.Nonempty) :
    criticalTimeStep X ϱ V δ c ≤ regionCriticalTimeStep X ϱ V δ c Ω₁ hΩ := by
  rw [criticalTimeStep_def, regionCriticalTimeStep_def]
  exact Finset.le_inf' hΩ _ fun i _ ↦ Finset.inf'_le _ (Finset.mem_univ i)

theorem regionCriticalTimeStep_pos (X : ι → EuclideanSpace ℝ (Fin d))
    (ϱ V δ : ι → ℝ) (c : ℝ → ℝ) (Ω₁ : Finset ι) (hΩ : Ω₁.Nonempty)
    (hpt : ∀ i ∈ Ω₁, 0 < pointCriticalTimeStep X ϱ V δ c i) :
    0 < regionCriticalTimeStep X ϱ V δ c Ω₁ hΩ := by
  rw [regionCriticalTimeStep_def]; exact (Finset.lt_inf'_iff hΩ).mpr hpt

theorem criticalTimeStep_pos [Nonempty ι] (X : ι → EuclideanSpace ℝ (Fin d))
    (ϱ V δ : ι → ℝ) (c : ℝ → ℝ)
    (hpt : ∀ i : ι, 0 < pointCriticalTimeStep X ϱ V δ c i) :
    0 < criticalTimeStep X ϱ V δ c :=
  regionCriticalTimeStep_pos X ϱ V δ c Finset.univ Finset.univ_nonempty fun i _ ↦ hpt i

theorem safetyTimeStep_pos {α h_c : ℝ} (hα : 0 < α) (hh : 0 < h_c) : 0 < safetyTimeStep α h_c := by
  rw [safetyTimeStep_def]; positivity

end CriticalTimeStep

section BarBoundaryCondition

/-- Prescribed axial velocity boundary condition on the left face of the bar:
$v_x(t) = \hat{v}_x \sin(2\pi t / T)$ for $t \le T$, and $0$ for $t > T$. -/
noncomputable def barVelocityBC (vHat T t : ℝ) : ℝ :=
  if t ≤ T then vHat * Real.sin (2 * Real.pi / T * t) else 0

lemma barVelocityBC_def (vHat T t : ℝ) :
    barVelocityBC vHat T t =
      if t ≤ T then vHat * Real.sin (2 * Real.pi / T * t) else 0 := by unfold barVelocityBC; rfl

@[simp, grind =]
theorem barVelocityBC_zero (vHat T : ℝ) : barVelocityBC vHat T 0 = 0 := by
  rw [barVelocityBC_def]; split_ifs <;> simp

@[simp, grind =]
theorem barVelocityBC_T (vHat T : ℝ) : barVelocityBC vHat T T = 0 := by
  rw [barVelocityBC_def, ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]
  by_cases hT : T = 0
  · subst hT; simp
  · rw [div_mul_cancel₀ _ hT, Real.sin_two_pi, mul_zero]

theorem barVelocityBC_of_gt {vHat T t : ℝ} (ht : T < t) : barVelocityBC vHat T t = 0 := by
  rw [barVelocityBC_def, ite_eq_right_iff.mpr fun h ↦ absurd ht (not_lt.mpr h)]

/-- Global continuity of the piecewise velocity boundary condition `barVelocityBC vHat T`. -/
theorem barVelocityBC_continuous (vHat T : ℝ) : Continuous (barVelocityBC vHat T) := by
  have hfun : barVelocityBC vHat T =
      fun t ↦ if t ≤ T then vHat * Real.sin (2 * Real.pi / T * t) else 0 :=
    funext (barVelocityBC_def vHat T)
  rw [hfun]
  refine Continuous.if ?_ ?_ continuous_const
  · intro t ht
    have htT : t = T := Set.mem_singleton_iff.mp (frontier_Iic_subset T ht)
    subst htT
    by_cases hT : t = 0
    · subst hT; simp
    · rw [div_mul_cancel₀ _ hT, Real.sin_two_pi, mul_zero]
  · exact continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))

/-- Continuity of `barVelocityBC vHat T` at the cutoff time `t = T`. -/
theorem barVelocityBC_continuousAt_T (vHat T : ℝ) : ContinuousAt (barVelocityBC vHat T) T :=
  (barVelocityBC_continuous vHat T).continuousAt

end BarBoundaryCondition

end Papers.arxiv_2608_23121
