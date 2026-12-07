module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wu, "Diagnostic Certificates of Data
   Quality and Regression Identifiability for Koopman Identification", arXiv:2605.09545,
   https://arxiv.org/abs/2605.09545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2605_09545.PopulationStandardization

import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact $L^2(\Omega)$ Identifiability Bridge

This module formalizes the compact $L^2(\Omega)$ dictionary identifiability bridge from Section 5.3
("Identifiability bridge and Schur-complement condition", lines 356–363, Equation (29)) of
`main.tex` (`arXiv:2605.09545`) under standard Lean axioms.

Given a dictionary $\psi_A : E \to \mathbb{R}^d$ whose coordinates are linearly independent modulo
constants on a compact set $\Omega \subseteq E$ and a sampling probability distribution $\rho$
dominating a positive multiple of the reference measure on $\Omega$, the centered population
lifted-feature Gram matrix $A_\rho = \mathbb{E}_\rho[(\psi_A - \mu_\psi)(\psi_A - \mu_\psi)^\top]$
satisfies a strict Loewner lower bound $\alpha I_d \preceq A_\rho$ for some $\alpha > 0$.

## Main declarations

* `Papers.arxiv_2605_09545.IsLinIndepModConstOn`,
  `Papers.arxiv_2605_09545.IsLinIndepModConstOn_def`,
  `Papers.arxiv_2605_09545.isLinIndepModConstOn_iff`
* `Papers.arxiv_2605_09545.IsLinIndepModConstAE`,
  `Papers.arxiv_2605_09545.IsLinIndepModConstAE_def`,
  `Papers.arxiv_2605_09545.isLinIndepModConstAE_iff`
* `Papers.arxiv_2605_09545.isLinIndepModConstAE_of_isLinIndepModConstOn`,
  `Papers.arxiv_2605_09545.isLinIndepModConstAE_iff_isLinIndepModConstOn`
* `Papers.arxiv_2605_09545.smul_restrict_le_withDensity_restrict`,
  `Papers.arxiv_2605_09545.memLp_two_of_continuousOn_compact_of_ae_mem`
* `Papers.arxiv_2605_09545.popCenteredLiftGram`,
  `Papers.arxiv_2605_09545.popCenteredLiftGram_def`,
  `Papers.arxiv_2605_09545.popCenteredLiftGram_apply`,
  `Papers.arxiv_2605_09545.popCenteredLiftGram_isSymm`,
  `Papers.arxiv_2605_09545.popCenteredLiftGram_posSemidef`,
  `Papers.arxiv_2605_09545.popCenteredLiftGram_map`
* `Papers.arxiv_2605_09545.exists_pos_loewner_popCenteredLiftGram_of_ae`,
  `Papers.arxiv_2605_09545.exists_pos_loewner_popCenteredLiftGram_of_isCompact`,
  `Papers.arxiv_2605_09545.exists_pos_loewner_popCenteredLiftGram`,
  `Papers.arxiv_2605_09545.exists_pos_loewner_popCenteredLiftGram_withDensity`

## Source correspondence

* `main.tex`, Section 5.3 (lines 356–363): Equation (29).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_09545

open Finset Matrix MeasureTheory
open scoped ENNReal MatrixOrder

section CompactIdentifiability

/-- Pointwise linear independence modulo constants on `Ωset : Set E` for dictionary `ψA`. -/
def IsLinIndepModConstOn {E d : Type*} [Fintype d] (Ωset : Set E) (ψA : E → d → ℝ) : Prop :=
  ∀ (c : d → ℝ) (c₀ : ℝ), (∀ x ∈ Ωset, ∑ j : d, c j * ψA x j + c₀ = 0) → c = 0

/-- Definitional unfolding of `IsLinIndepModConstOn`. -/
lemma IsLinIndepModConstOn_def {E d : Type*} [Fintype d] (Ωset : Set E) (ψA : E → d → ℝ) :
    IsLinIndepModConstOn Ωset ψA =
      ∀ (c : d → ℝ) (c₀ : ℝ), (∀ x ∈ Ωset, ∑ j : d, c j * ψA x j + c₀ = 0) → c = 0 := by rfl

/-- Characterization of `IsLinIndepModConstOn`. -/
@[simp, grind =]
lemma isLinIndepModConstOn_iff {E d : Type*} [Fintype d] (Ωset : Set E) (ψA : E → d → ℝ) :
    IsLinIndepModConstOn Ωset ψA ↔
      ∀ (c : d → ℝ) (c₀ : ℝ), (∀ x ∈ Ωset, ∑ j : d, c j * ψA x j + c₀ = 0) → c = 0 := by rfl

/-- Almost-everywhere ($L^2(\Omega, \nu)$) linear independence modulo constants on
`ν.restrict Ωset`. -/
def IsLinIndepModConstAE {E d : Type*} [MeasurableSpace E] [Fintype d]
    (ν : Measure E) (Ωset : Set E) (ψA : E → d → ℝ) : Prop :=
  ∀ (c : d → ℝ) (c₀ : ℝ), (∀ᵐ x ∂(ν.restrict Ωset), ∑ j : d, c j * ψA x j + c₀ = 0) → c = 0

/-- Definitional unfolding of `IsLinIndepModConstAE`. -/
lemma IsLinIndepModConstAE_def {E d : Type*} [MeasurableSpace E] [Fintype d]
    (ν : Measure E) (Ωset : Set E) (ψA : E → d → ℝ) :
    IsLinIndepModConstAE ν Ωset ψA = ∀ (c : d → ℝ) (c₀ : ℝ),
      (∀ᵐ x ∂(ν.restrict Ωset), ∑ j : d, c j * ψA x j + c₀ = 0) → c = 0 := by rfl

/-- Characterization of `IsLinIndepModConstAE`. -/
@[simp, grind =]
lemma isLinIndepModConstAE_iff {E d : Type*} [MeasurableSpace E] [Fintype d]
    (ν : Measure E) (Ωset : Set E) (ψA : E → d → ℝ) :
    IsLinIndepModConstAE ν Ωset ψA ↔ ∀ (c : d → ℝ) (c₀ : ℝ),
      (∀ᵐ x ∂(ν.restrict Ωset), ∑ j : d, c j * ψA x j + c₀ = 0) → c = 0 := by rfl

/-- For continuous `ψA` on `Ωset ⊆ closure (interior Ωset)` under an open-positive measure `ν`,
pointwise linear independence modulo constants implies the a.e. version. -/
theorem isLinIndepModConstAE_of_isLinIndepModConstOn {E d : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [Fintype d] {ν : Measure E} [ν.IsOpenPosMeasure] {Ωset : Set E}
    (hΩ_cl : Ωset ⊆ closure (interior Ωset)) {ψA : E → d → ℝ}
    (hψ_cont : ContinuousOn ψA Ωset) (h_li : IsLinIndepModConstOn Ωset ψA) :
    IsLinIndepModConstAE ν Ωset ψA := by
  rw [isLinIndepModConstAE_iff]
  intro c c₀ hae
  exact (isLinIndepModConstOn_iff _ _).mp h_li c c₀ fun _ hx ↦
    Measure.eqOn_of_ae_eq (μ := ν) hae ((continuousOn_finsetSum Finset.univ fun j _ ↦
      continuousOn_const.mul ((continuousOn_pi.mp hψ_cont) j)).add continuousOn_const)
      continuousOn_const hΩ_cl hx

/-- Equivalence between `IsLinIndepModConstAE` and `IsLinIndepModConstOn` for continuous
dictionaries on measurable sets `Ωset ⊆ closure (interior Ωset)`. -/
theorem isLinIndepModConstAE_iff_isLinIndepModConstOn {E d : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [Fintype d] {ν : Measure E} [ν.IsOpenPosMeasure] {Ωset : Set E}
    (hΩ_meas : MeasurableSet Ωset) (hΩ_cl : Ωset ⊆ closure (interior Ωset)) {ψA : E → d → ℝ}
    (hψ_cont : ContinuousOn ψA Ωset) :
    IsLinIndepModConstAE ν Ωset ψA ↔ IsLinIndepModConstOn Ωset ψA :=
  ⟨fun hae ↦ (isLinIndepModConstOn_iff _ _).mpr fun c c₀ hpt ↦
    (isLinIndepModConstAE_iff _ _ _).mp hae c c₀
      (by filter_upwards [ae_restrict_mem hΩ_meas] with x hx; exact hpt x hx),
    isLinIndepModConstAE_of_isLinIndepModConstOn hΩ_cl hψ_cont⟩

/-- Radon–Nikodym density lower bound `ENNReal.ofReal cDens ≤ f` on `Ωset` implies
`ENNReal.ofReal cDens • ν.restrict Ωset ≤ (ν.withDensity f).restrict Ωset`. -/
theorem smul_restrict_le_withDensity_restrict {E : Type*} [MeasurableSpace E]
    (ν : Measure E) (f : E → ℝ≥0∞) {Ωset : Set E} (hΩ : MeasurableSet Ωset) {cDens : ℝ}
    (hf : ∀ᵐ x ∂(ν.restrict Ωset), ENNReal.ofReal cDens ≤ f x) :
    ENNReal.ofReal cDens • ν.restrict Ωset ≤ (ν.withDensity f).restrict Ωset := by
  rw [restrict_withDensity hΩ, ← withDensity_const]; exact withDensity_mono hf

/-- Continuous coordinates on a compact set `Ωset` supporting a finite measure `ρ` lie in `L²(ρ)`.
-/
theorem memLp_two_of_continuousOn_compact_of_ae_mem {E d : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [T2Space E] {ρ : Measure E} [IsFiniteMeasure ρ]
    {Ωset : Set E} (hΩ_cpct : IsCompact Ωset) {ψA : E → d → ℝ} (hψ_cont : ContinuousOn ψA Ωset)
    (hρ_supp : ∀ᵐ x ∂ρ, x ∈ Ωset) (j : d) : MemLp (fun x ↦ ψA x j) 2 ρ := by
  rcases Ωset.eq_empty_or_nonempty with rfl | hΩ_ne
  · have hρ0 : ρ = 0 := Measure.measure_univ_eq_zero.mp (by simpa [ae_iff] using hρ_supp)
    rw [hρ0]; exact memLp_measure_zero
  · have hcoord : ContinuousOn (fun x ↦ ψA x j) Ωset := continuousOn_pi.mp hψ_cont j
    have hmeas : AEStronglyMeasurable (fun x ↦ ψA x j) ρ := by
      rw [← Measure.restrict_eq_self_of_ae_mem hρ_supp]
      exact hcoord.aestronglyMeasurable_of_isCompact hΩ_cpct hΩ_cpct.isClosed.measurableSet
    obtain ⟨x₀, _, hx₀⟩ := hΩ_cpct.exists_isMaxOn hΩ_ne hcoord.norm
    exact (memLp_const ‖ψA x₀ j‖).mono' hmeas
      (by filter_upwards [hρ_supp] with x hx; exact hx₀ hx)

/-- Population centered lifted-feature Gram matrix
$A_\rho = \mathbb{E}_\rho[(\psi_A - \mu_\psi)(\psi_A - \mu_\psi)^{\mathrm{T}}]$. -/
def popCenteredLiftGram {Ω d : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (ψA : Ω → d → ℝ) : Matrix d d ℝ :=
  popSecondMoment ρ (fun ω j ↦ ψA ω j - popMean ρ ψA j)

/-- Definitional unfolding of `popCenteredLiftGram`. -/
lemma popCenteredLiftGram_def {Ω d : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (ψA : Ω → d → ℝ) :
    popCenteredLiftGram ρ ψA = popSecondMoment ρ (fun ω j ↦ ψA ω j - popMean ρ ψA j) := by rfl

/-- Entrywise evaluation of `popCenteredLiftGram`. -/
@[simp, grind =]
lemma popCenteredLiftGram_apply {Ω d : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (ψA : Ω → d → ℝ) (i j : d) : popCenteredLiftGram ρ ψA i j =
      ∫ ω, (ψA ω i - popMean ρ ψA i) * (ψA ω j - popMean ρ ψA j) ∂ρ := by
  rw [popCenteredLiftGram_def, popSecondMoment_apply]

/-- `popCenteredLiftGram ρ ψA` is symmetric. -/
theorem popCenteredLiftGram_isSymm {Ω d : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (ψA : Ω → d → ℝ) : (popCenteredLiftGram ρ ψA).IsSymm := by
  rw [popCenteredLiftGram_def]; exact popSecondMoment_isSymm ρ _

private lemma memLp_centered_coord {Ω d : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsFiniteMeasure ρ] {ψA : Ω → d → ℝ} (hψ : ∀ j, MemLp (fun ω ↦ ψA ω j) 2 ρ) (j : d) :
    MemLp (fun ω ↦ ψA ω j - popMean ρ ψA j) 2 ρ := (hψ j).sub (memLp_const _)

private lemma integrable_centered_prod {Ω d₁ d₂ : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsFiniteMeasure ρ] {f : Ω → d₁ → ℝ} {g : Ω → d₂ → ℝ}
    (hf : ∀ i, MemLp (fun ω ↦ f ω i) 2 ρ) (hg : ∀ j, MemLp (fun ω ↦ g ω j) 2 ρ)
    (i : d₁) (j : d₂) :
    Integrable (fun ω ↦ (f ω i - popMean ρ f i) * (g ω j - popMean ρ g j)) ρ :=
  (memLp_centered_coord hf i).integrable_mul (memLp_centered_coord hg j)

/-- `popCenteredLiftGram ρ ψA` is positive semidefinite when all coordinates lie in `L²(ρ)`. -/
theorem popCenteredLiftGram_posSemidef {Ω d : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsFiniteMeasure ρ] {ψA : Ω → d → ℝ} (hψ : ∀ j, MemLp (fun ω ↦ ψA ω j) 2 ρ) :
    (popCenteredLiftGram ρ ψA).PosSemidef := by
  rw [popCenteredLiftGram_def]
  exact popSecondMoment_posSemidef fun i j ↦ integrable_centered_prod hψ hψ i j

private lemma dotProduct_mulVec_popCenteredLiftGram {Ω d : Type*} [MeasurableSpace Ω] [Fintype d]
    {ρ : Measure Ω} [IsFiniteMeasure ρ] {ψA : Ω → d → ℝ}
    (hψ : ∀ j, MemLp (fun ω ↦ ψA ω j) 2 ρ) (v : d → ℝ) :
    v ⬝ᵥ popCenteredLiftGram ρ ψA *ᵥ v =
      ∫ ω, (∑ j : d, v j * (ψA ω j - popMean ρ ψA j)) ^ 2 ∂ρ := by
  have hX (i j : d) := integrable_centered_prod hψ hψ i j
  have hint (i : d) : Integrable (fun ω ↦ ∑ j : d,
      v i * (ψA ω i - popMean ρ ψA i) * (ψA ω j - popMean ρ ψA j) * v j) ρ :=
    integrable_finsetSum Finset.univ fun j _ ↦ by
      simpa only [mul_assoc] using ((hX i j).const_mul (v i)).mul_const (v j)
  calc v ⬝ᵥ popCenteredLiftGram ρ ψA *ᵥ v
      = ∑ i : d, ∑ j : d, ∫ ω,
          v i * (ψA ω i - popMean ρ ψA i) * (ψA ω j - popMean ρ ψA j) * v j ∂ρ := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [popCenteredLiftGram_apply, ← mul_assoc, ← integral_const_mul, ← integral_mul_const]
          simp only [mul_assoc]
    _ = ∑ i : d, ∫ ω, ∑ j : d,
          v i * (ψA ω i - popMean ρ ψA i) * (ψA ω j - popMean ρ ψA j) * v j ∂ρ :=
          Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum Finset.univ fun j _ ↦ by
            simpa only [mul_assoc] using ((hX i j).const_mul (v i)).mul_const (v j)).symm
    _ = ∫ ω, ∑ i : d, ∑ j : d,
          v i * (ψA ω i - popMean ρ ψA i) * (ψA ω j - popMean ρ ψA j) * v j ∂ρ :=
          (integral_finsetSum Finset.univ fun i _ ↦ hint i).symm
    _ = ∫ ω, (∑ j : d, v j * (ψA ω j - popMean ρ ψA j)) ^ 2 ∂ρ :=
          integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
            simp only [sq, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Pushforward invariance of `popCenteredLiftGram` under an a.e. measurable map `f : Ω → E`. -/
theorem popCenteredLiftGram_map {Ω E d : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {ρ : Measure Ω} {f : Ω → E} (hf : AEMeasurable f ρ) {ψA : E → d → ℝ}
    (hψ : ∀ j, MemLp (fun x ↦ ψA x j) 2 (ρ.map f)) (hρ_fin : IsFiniteMeasure ρ) :
    popCenteredLiftGram (ρ.map f) ψA = popCenteredLiftGram ρ (fun ω ↦ ψA (f ω)) := by
  have : IsFiniteMeasure (ρ.map f) := Measure.isFiniteMeasure_map ρ f
  have hmean : popMean (ρ.map f) ψA = popMean ρ (fun ω ↦ ψA (f ω)) := by
    ext j; rw [popMean_apply, popMean_apply,
      integral_map hf ((hψ j).integrable one_le_two).aestronglyMeasurable]
  ext i j; rw [popCenteredLiftGram_apply, popCenteredLiftGram_apply, hmean]
  exact integral_map hf (by
    rw [← hmean]; exact (integrable_centered_prod hψ hψ i j).aestronglyMeasurable)

/-- General almost-everywhere $L^2(\Omega)$ identifiability bridge: positive density dominance and
almost-everywhere linear independence modulo constants imply a strict Loewner lower bound on
`popCenteredLiftGram`. -/
theorem exists_pos_loewner_popCenteredLiftGram_of_ae {E d : Type*} [MeasurableSpace E]
    [Fintype d] [DecidableEq d] {ν ρ : Measure E} [IsProbabilityMeasure ρ] {Ωset : Set E}
    (hΩ_fin : ν Ωset ≠ ⊤) {cDens : ℝ} (hcDens : 0 < cDens)
    (hdens : ENNReal.ofReal cDens • ν.restrict Ωset ≤ ρ.restrict Ωset)
    {ψA : E → d → ℝ} (hψ_mem : ∀ j, MemLp (fun x ↦ ψA x j) 2 ρ)
    (hψ_li : IsLinIndepModConstAE ν Ωset ψA) :
    ∃ α : ℝ, 0 < α ∧ α • (1 : Matrix d d ℝ) ≤ popCenteredLiftGram ρ ψA := by
  by_cases hd : IsEmpty d
  · have : IsEmpty d := hd
    exact ⟨1, zero_lt_one, Matrix.le_iff.mpr (PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr ((popCenteredLiftGram_isSymm ρ ψA).sub (isSymm_one.smul 1)))
      fun v ↦ by have hv : v = 0 := Subsingleton.elim _ _; simp [hv])⟩
  · have : Nonempty d := not_isEmpty_iff.mp hd
    set M := popCenteredLiftGram ρ ψA
    let Q : EuclideanSpace ℝ d → ℝ := fun v ↦ v.ofLp ⬝ᵥ M *ᵥ v.ofLp
    have hQ_cont : Continuous Q := by
      have hQ_eq : Q = fun v ↦ ∑ i : d, ∑ j : d, v i * M i j * v j := by
        ext v; simp only [Q, dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hQ_eq]; exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum
        Finset.univ fun j _ ↦ ((PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) i).mul
          continuous_const).mul (PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j)
    have : IsFiniteMeasure (ν.restrict Ωset) := ⟨by simp [lt_top_iff_ne_top.mpr hΩ_fin]⟩
    have hψ_nu : ∀ j, MemLp (fun x ↦ ψA x j) 2 (ν.restrict Ωset) := fun j ↦
      (hψ_mem j).of_measure_le_smul (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hcDens).ne')
        (calc ν.restrict Ωset
            = (ENNReal.ofReal cDens)⁻¹ • (ENNReal.ofReal cDens • ν.restrict Ωset) := by
                rw [smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hcDens).ne'
                  ENNReal.ofReal_ne_top, one_smul]
          _ ≤ (ENNReal.ofReal cDens)⁻¹ • ρ.restrict Ωset := by gcongr
          _ ≤ (ENNReal.ofReal cDens)⁻¹ • ρ := by gcongr; exact Measure.restrict_le_self)
    have hQ_pos : ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ d) 1, 0 < Q v := fun v hv ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hv
      have hv_ne : v.ofLp ≠ 0 := fun h0 ↦ zero_ne_one (by
        rw [show v = 0 from PiLp.ext fun i ↦ congrFun h0 i, norm_zero] at hv; exact hv)
      let g : E → ℝ := fun x ↦ ∑ j : d, v.ofLp j * (ψA x j - popMean ρ ψA j)
      have hgsq_ρ : Integrable (fun x ↦ g x ^ 2) ρ := by
        have hg := memLp_finsetSum Finset.univ fun j _ ↦
          ((hψ_mem j).sub (memLp_const (popMean ρ ψA j))).const_mul (v.ofLp j)
        rw [show (fun x ↦ g x ^ 2) = g * g by ext x; simp [sq]]; exact hg.integrable_mul hg
      have hgsq_ν : Integrable (fun x ↦ g x ^ 2) (ν.restrict Ωset) := by
        have hg := memLp_finsetSum Finset.univ fun j _ ↦
          ((hψ_nu j).sub (memLp_const (popMean ρ ψA j))).const_mul (v.ofLp j)
        rw [show (fun x ↦ g x ^ 2) = g * g by ext x; simp [sq]]; exact hg.integrable_mul hg
      have h_le : cDens * ∫ x in Ωset, g x ^ 2 ∂ν ≤ Q v := calc
        cDens * ∫ x in Ωset, g x ^ 2 ∂ν
            = ∫ x, g x ^ 2 ∂(ENNReal.ofReal cDens • ν.restrict Ωset) := by
                rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hcDens.le]
        _ ≤ ∫ x in Ωset, g x ^ 2 ∂ρ := integral_mono_measure hdens
              (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hgsq_ρ.restrict
        _ ≤ ∫ x, g x ^ 2 ∂ρ :=
              setIntegral_le_integral hgsq_ρ (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        _ = Q v := (dotProduct_mulVec_popCenteredLiftGram hψ_mem v.ofLp).symm
      refine lt_of_lt_of_le (mul_pos hcDens (lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _)
        fun hzero ↦ hv_ne ((isLinIndepModConstAE_iff _ _ _).mp hψ_li v.ofLp
          (-(∑ j : d, v.ofLp j * popMean ρ ψA j)) ?_))) h_le
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hgsq_ν).mp hzero.symm]
        with x hx
      calc ∑ j : d, v.ofLp j * ψA x j + (-(∑ j : d, v.ofLp j * popMean ρ ψA j))
          = g x := by simp only [g, mul_sub, Finset.sum_sub_distrib]; ring
        _ = 0 := sq_eq_zero_iff.mp hx
    obtain ⟨i₀⟩ := ‹Nonempty d›
    let e₀ : EuclideanSpace ℝ d := WithLp.toLp 2 (Pi.single i₀ (1 : ℝ))
    have hS_ne : (Metric.sphere (0 : EuclideanSpace ℝ d) 1).Nonempty := ⟨e₀, by
      rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
        EuclideanSpace.real_norm_sq_eq]; simp [e₀, Pi.single_apply]⟩
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ d) 1).exists_isMinOn hS_ne hQ_cont.continuousOn
    refine ⟨Q v₀, hQ_pos v₀ hv₀_mem, Matrix.le_iff.mpr (PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr ((popCenteredLiftGram_isSymm ρ ψA).sub (isSymm_one.smul (Q v₀))))
      fun w ↦ ?_)⟩
    by_cases hw0 : w = 0
    · simp [hw0]
    · let wLp : EuclideanSpace ℝ d := WithLp.toLp 2 w
      have hw_pos : 0 < ‖wLp‖ := norm_pos_iff.mpr fun h0 ↦
        hw0 (funext fun i ↦ congrFun (congrArg WithLp.ofLp h0) i)
      have hα_le : Q v₀ ≤ Q (‖wLp‖⁻¹ • wLp) := hv₀_min (by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg
          (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne'])
      have hQu : Q (‖wLp‖⁻¹ • wLp) = (‖wLp‖ ^ 2)⁻¹ * (w ⬝ᵥ M *ᵥ w) := by
        have hu_of : (‖wLp‖⁻¹ • wLp).ofLp = ‖wLp‖⁻¹ • w := rfl
        simp only [Q]; rw [hu_of, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul,
          smul_eq_mul]; ring
      have hww : w ⬝ᵥ w = ‖wLp‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq, wLp]
      rw [hQu, le_inv_mul_iff₀ (pow_pos hw_pos 2)] at hα_le
      simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, sub_nonneg, hww]; linarith

/-- Compact $L^2(\Omega)$ identifiability bridge on compact sets `Ωset ⊆ closure (interior Ωset)`
under an open-positive locally finite measure `ν`. -/
theorem exists_pos_loewner_popCenteredLiftGram_of_isCompact {E d : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [Fintype d] [DecidableEq d] {ν ρ : Measure E}
    [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν] [IsProbabilityMeasure ρ] {Ωset : Set E}
    (hΩ_cpct : IsCompact Ωset) (hΩ_cl : Ωset ⊆ closure (interior Ωset)) {cDens : ℝ}
    (hcDens : 0 < cDens) (hdens : ENNReal.ofReal cDens • ν.restrict Ωset ≤ ρ.restrict Ωset)
    {ψA : E → d → ℝ} (hψ_cont : ContinuousOn ψA Ωset)
    (hψ_mem : ∀ j, MemLp (fun x ↦ ψA x j) 2 ρ) (hψ_li : IsLinIndepModConstOn Ωset ψA) :
    ∃ α : ℝ, 0 < α ∧ α • (1 : Matrix d d ℝ) ≤ popCenteredLiftGram ρ ψA :=
  exists_pos_loewner_popCenteredLiftGram_of_ae hΩ_cpct.measure_lt_top.ne hcDens hdens hψ_mem
    (isLinIndepModConstAE_of_isLinIndepModConstOn hΩ_cl hψ_cont hψ_li)

/-- Compact $L^2(\Omega)$ identifiability bridge specialized to `closure U` for a bounded open
subset `U` of `EuclideanSpace ℝ (Fin nx)` with Lebesgue `volume`. -/
theorem exists_pos_loewner_popCenteredLiftGram {nx : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    {U : Set (EuclideanSpace ℝ (Fin nx))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {ρ : Measure (EuclideanSpace ℝ (Fin nx))} [IsProbabilityMeasure ρ] {cDens : ℝ}
    (hcDens : 0 < cDens)
    (hdens : ENNReal.ofReal cDens • volume.restrict (closure U) ≤ ρ.restrict (closure U))
    {ψA : EuclideanSpace ℝ (Fin nx) → d → ℝ} (hψ_cont : ContinuousOn ψA (closure U))
    (hψ_mem : ∀ j, MemLp (fun x ↦ ψA x j) 2 ρ) (hψ_li : IsLinIndepModConstOn (closure U) ψA) :
    ∃ α : ℝ, 0 < α ∧ α • (1 : Matrix d d ℝ) ≤ popCenteredLiftGram ρ ψA :=
  exists_pos_loewner_popCenteredLiftGram_of_isCompact
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hU_bdd.closure)
    (closure_mono (interior_maximal subset_closure hU_open)) hcDens hdens hψ_cont hψ_mem hψ_li

/-- Radon–Nikodym `withDensity` variant of `exists_pos_loewner_popCenteredLiftGram`. -/
theorem exists_pos_loewner_popCenteredLiftGram_withDensity {nx : ℕ} {d : Type*} [Fintype d]
    [DecidableEq d] {U : Set (EuclideanSpace ℝ (Fin nx))} (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (f : EuclideanSpace ℝ (Fin nx) → ℝ≥0∞)
    [IsProbabilityMeasure (volume.withDensity f)] {cDens : ℝ} (hcDens : 0 < cDens)
    (hf : ∀ x ∈ closure U, ENNReal.ofReal cDens ≤ f x) {ψA : EuclideanSpace ℝ (Fin nx) → d → ℝ}
    (hψ_cont : ContinuousOn ψA (closure U))
    (hψ_mem : ∀ j, MemLp (fun x ↦ ψA x j) 2 (volume.withDensity f))
    (hψ_li : IsLinIndepModConstOn (closure U) ψA) :
    ∃ α : ℝ, 0 < α ∧ α • (1 : Matrix d d ℝ) ≤ popCenteredLiftGram (volume.withDensity f) ψA :=
  exists_pos_loewner_popCenteredLiftGram hU_open hU_bdd hcDens
    (smul_restrict_le_withDensity_restrict volume f isClosed_closure.measurableSet (by
      filter_upwards [ae_restrict_mem isClosed_closure.measurableSet] with x hx; exact hf x hx))
    hψ_cont hψ_mem hψ_li

end CompactIdentifiability

end Papers.arxiv_2605_09545
