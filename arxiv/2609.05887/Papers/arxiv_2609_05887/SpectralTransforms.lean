module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elad Parnes, Nir Barnea, "Improving the
   accuracy of the Lorentz Integral Transform method using complex kernels", arXiv:2609.05887
   (v1), https://arxiv.org/abs/2609.05887v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2609_05887.Kernels
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent

/-!
# Spectral Integral Transforms and Resolvent Identities for the LIT Method

Formalizes the spectral-measure response function, the general integral-transform key identity,
the Lorentz integral transform (LIT) auxiliary state and uniqueness theorem, the standard LIT
norm identity, the complex Stieltjes overlap and LIT-GS equivalence, the double-pole squared-
resolvent and two-sign bracket identities, antiunitary time-reversal and coordinate-space
complex-conjugation reductions, and a concrete two-level quantum witness.

## Main declarations

- `responseMeasure`, `responseMeasure_univ`, `responseMeasure_eq_eigenbasis_sum`: spectral
  response measure `R(ω) dω` of an unbounded self-adjoint Hamiltonian `H` and its discrete
  eigenbasis specialization.
- `spectralTransform`, `spectralTransform_eq_inner_pvm`, `spectralTransform_eq_inner_pvm_of_symbol`:
  general integral transform and the key identity `L = ⟪Φ, K(H - E₀) Φ⟫`.
- `litState`, `litState_mem_domain`, `litState_solves_litEq`, `litState_unique`,
  `litState_eq_pvm_integral`: existence, uniqueness, and spectral representation of the LIT
  wavefunction solving `(H - E₀ - σ + i Γ) ψ = Φ`.
- `litTransform`, `litTransform_eq_norm_sq`, `litTransform_eq_inner_self`: standard LIT norm
  identity `L_LIT(σ, Γ) = ‖ψ‖²`.
- `csTransform`, `gsTransform`, `csTransform_eq_inner`, `gsTransform_eq_neg_div_im_inner`,
  `gsTransform_eq_litTransform`: complex Stieltjes overlap and analytic equivalence `L_GS = L_LIT`.
- `doublePoleTransform`, `doublePoleTransform_eq_neg_inner_sq_resolvent`,
  `doublePoleTransform_eq_neg_inner_opposite_gamma`: double-pole squared-resolvent and two-sign
  bracket identities.
- `CommutesWithAntiunitary`, `litState_neg_gamma_eq_of_antiunitary`,
  `doublePoleTransform_eq_of_antiunitary`, `exists_antiunitary_eigenvector_proj`,
  `exists_phase_antiunitary_fixed_of_nondegenerate`, `conjL2`,
  `doublePoleTransform_eq_neg_inner_conjL2`: time-reversal and `L²` complex-conjugation reductions.
- `twoLevel_witness`: non-degenerate two-level quantum system verifying all identities jointly.

## Source correspondence

Formalizes Sections II.A–II.C (`PRC_Fable_8.tex`, `arXiv:2609.05887v1`), including the
general spectral framework in Section II.A (Eqs. (2)–(4)) through Eq. (16).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory Filter Set Topology
open scoped InnerProductSpace Real ENNReal

namespace Papers.arxiv_2609_05887

section ResponseAndKeyIdentity

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-! ### Response spectral measure -/

/-- The spectral response measure `R(ω) dω` of an unbounded self-adjoint Hamiltonian `H`
at ground-state energy `E₀` and source state `Φ`, defined as the pushforward of the diagonal
spectral measure `(H.realSpectralPVM hH).diag Φ` along `E ↦ E - E₀`. -/
def responseMeasure (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (E₀ : ℝ) (Φ : ℋ) : Measure ℝ :=
  ((H.realSpectralPVM hH).diag Φ).map (fun E : ℝ ↦ E - E₀)

/-- Defining formula for `responseMeasure`. -/
theorem responseMeasure_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (E₀ : ℝ) (Φ : ℋ) :
    responseMeasure H hH E₀ Φ =
      ((H.realSpectralPVM hH).diag Φ).map (fun E : ℝ ↦ E - E₀) := by
  rfl

/-- Total mass of the spectral response measure equals `‖Φ‖ₑ ^ 2`. -/
@[simp]
theorem responseMeasure_univ (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (E₀ : ℝ) (Φ : ℋ) :
    responseMeasure H hH E₀ Φ Set.univ = ‖Φ‖ₑ ^ 2 := by
  have hmeas : Measurable fun E : ℝ ↦ E - E₀ := measurable_id.sub_const E₀
  rw [responseMeasure_def, Measure.map_apply hmeas MeasurableSet.univ,
    Set.preimage_univ, (H.realSpectralPVM hH).diag_univ]

/-- The spectral response measure is a finite measure. -/
instance instIsFiniteMeasureResponseMeasure (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (E₀ : ℝ) (Φ : ℋ) : IsFiniteMeasure (responseMeasure H hH E₀ Φ) :=
  ⟨by rw [responseMeasure_univ]; exact ENNReal.pow_lt_top eNorm_lt_top⟩

/-- Explicit theorem form of finiteness of `responseMeasure`. -/
theorem isFiniteMeasure_responseMeasure (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (E₀ : ℝ) (Φ : ℋ) : IsFiniteMeasure (responseMeasure H hH E₀ Φ) :=
  instIsFiniteMeasureResponseMeasure H hH E₀ Φ

/-- Discrete eigenbasis specialization of the response spectral measure: when `H` has a Hilbert
eigenbasis `(e, Λ)`, `responseMeasure` is the sum of weighted Dirac masses at `Λ i - E₀`. -/
theorem responseMeasure_eq_eigenbasis_sum {ι : Type*} (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (E₀ : ℝ) (Φ : ℋ) (e : HilbertBasis ι ℂ ℋ) {Λ : ι → ℝ}
    (he : ∀ i, ∃ h : e i ∈ H.domain, H ⟨e i, h⟩ = (Λ i : ℂ) • e i) :
    responseMeasure H hH E₀ Φ =
      Measure.sum fun i : ι ↦ (‖⟪e i, Φ⟫_ℂ‖ₑ ^ 2) • Measure.dirac (Λ i - E₀) := by
  rw [responseMeasure_def, LinearPMap.realSpectralPVM_eq_eigenbasisPVM hH e he,
    TauCeti.ProjValMeasure.eigenbasisPVM_diag]
  refine Measure.ext fun B hB ↦ ?_
  have hmeas : Measurable fun E : ℝ ↦ E - E₀ := measurable_id.sub_const E₀
  rw [Measure.map_apply hmeas hB, Measure.sum_apply _ (hmeas hB), Measure.sum_apply _ hB]
  refine tsum_congr fun i ↦ ?_
  simp only [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hmeas hB),
    Measure.dirac_apply' _ hB]
  by_cases hi : Λ i - E₀ ∈ B <;> simp [hi]

/-! ### General integral transform and Key Identity -/

/-- General integral transform of the spectral response measure against a complex kernel `K`. -/
def spectralTransform (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (E₀ : ℝ) (Φ : ℋ)
    (K : ℝ → ℂ) : ℂ :=
  ∫ ω : ℝ, K ω ∂(responseMeasure H hH E₀ Φ)

/-- Defining formula for `spectralTransform`. -/
theorem spectralTransform_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (E₀ : ℝ) (Φ : ℋ)
    (K : ℝ → ℂ) :
    spectralTransform H hH E₀ Φ K = ∫ ω : ℝ, K ω ∂(responseMeasure H hH E₀ Φ) := by
  rfl

/-- **Key identity (symbol form)**: if a bounded Borel symbol `f` represents `E ↦ K (E - E₀)`,
then the integral transform of the response equals the ground-state expectation value
`⟪Φ, f(H) Φ⟫`. -/
theorem spectralTransform_eq_inner_pvm_of_symbol (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (E₀ : ℝ) (Φ : ℋ) {K : ℝ → ℂ} (f : TauCeti.BoundedBorelFunction ℝ)
    (hf : ∀ E : ℝ, f E = K (E - E₀)) :
    spectralTransform H hH E₀ Φ K = ⟪Φ, (H.realSpectralPVM hH).integral f Φ⟫_ℂ := by
  have hK_eq : K = fun ω : ℝ ↦ f (ω + E₀) := by
    ext ω
    simpa [add_sub_cancel_right] using (hf (ω + E₀)).symm
  have hK_meas : Measurable K := by
    rw [hK_eq]
    exact f.measurable.comp (measurable_id.add_const E₀)
  have hmeas : Measurable fun E : ℝ ↦ E - E₀ := measurable_id.sub_const E₀
  rw [spectralTransform_def, responseMeasure_def,
    MeasureTheory.integral_map hmeas.aemeasurable hK_meas.aestronglyMeasurable]
  have hcongr : (fun E : ℝ ↦ K (E - E₀)) = fun E : ℝ ↦ f E :=
    funext fun E ↦ (hf E).symm
  rw [hcongr, (H.realSpectralPVM hH).integral_diag_eq_inner_integral f Φ]

/-- **Key identity (bounded Borel kernel form)**: for any bounded Borel kernel `K`,
`spectralTransform H hH E₀ Φ K = ⟪Φ, K(H - E₀) Φ⟫`. -/
theorem spectralTransform_eq_inner_pvm (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (E₀ : ℝ) (Φ : ℋ) (K : TauCeti.BoundedBorelFunction ℝ) :
    spectralTransform H hH E₀ Φ K =
      ⟪Φ, (H.realSpectralPVM hH).integral
        (TauCeti.BoundedBorelFunction.compStarAlgHom'
          (fun E : ℝ ↦ E - E₀) (measurable_id.sub_const E₀) K) Φ⟫_ℂ :=
  spectralTransform_eq_inner_pvm_of_symbol H hH E₀ Φ _ fun E ↦
    TauCeti.BoundedBorelFunction.compStarAlgHom'_apply _ _ K E

end ResponseAndKeyIdentity

section LITStateAndTransforms

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-! ### Auxiliary resolvent point and LIT wavefunction -/

private lemma complexEnergy_im (E₀ σ Γ : ℝ) :
    ((((E₀ + σ : ℝ) : ℂ) - Complex.I * (Γ : ℂ)).im) = -Γ := by
  simp

/-- For `Γ ≠ 0`, the complex energy `E₀ + σ - i Γ` has nonzero imaginary part. -/
theorem complexEnergy_im_ne_zero (E₀ σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    ((((E₀ + σ : ℝ) : ℂ) - Complex.I * (Γ : ℂ)).im) ≠ 0 := by
  rw [complexEnergy_im]
  exact neg_ne_zero.2 hΓ

private lemma complexEnergy_mem_resolventSet {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (E₀ σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    (((E₀ + σ : ℝ) : ℂ) - Complex.I * (Γ : ℂ)) ∈ H.resolventSet :=
  hH.mem_resolventSet_of_im_ne_zero (by simpa using complexEnergy_im_ne_zero E₀ σ hΓ)

private lemma neg_resolventSymbol_apply (E₀ σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) (E : ℝ) :
    (-TauCeti.ProjValMeasure.resolventSymbol
      (((E₀ + σ : ℝ) : ℂ) - Complex.I * (Γ : ℂ))
      (complexEnergy_im_ne_zero E₀ σ hΓ)) E =
      (((E - E₀ - σ : ℝ) : ℂ) + Complex.I * (Γ : ℂ))⁻¹ := by
  rw [TauCeti.BoundedBorelFunction.neg_apply, TauCeti.ProjValMeasure.resolventSymbol_apply,
    ← inv_neg]
  congr 1
  push_cast
  ring

/-- The LIT auxiliary wavefunction solving `(H - E₀ - σ + i Γ) ψ = Φ`, expressed via the
resolvent of `H` at `z = E₀ + σ - i Γ` as `ψ = -H.resolvent z Φ`. -/
def litState (H : ℋ →ₗ.[ℂ] ℋ) (E₀ : ℝ) (Φ : ℋ) (σ Γ : ℝ) : ℋ :=
  -H.resolvent (((E₀ + σ : ℝ) : ℂ) - Complex.I * (Γ : ℂ)) Φ

omit [CompleteSpace ℋ] in
/-- Defining formula for `litState`. -/
theorem litState_def (H : ℋ →ₗ.[ℂ] ℋ) (E₀ : ℝ) (Φ : ℋ) (σ Γ : ℝ) :
    litState H E₀ Φ σ Γ =
      -H.resolvent (((E₀ + σ : ℝ) : ℂ) - Complex.I * (Γ : ℂ)) Φ := by
  rfl

/-- For `Γ ≠ 0`, the LIT wavefunction belongs to the domain of `H`. -/
theorem litState_mem_domain {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (E₀ : ℝ) (Φ : ℋ) (σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    litState H E₀ Φ σ Γ ∈ H.domain := by
  rw [litState_def]
  exact Submodule.neg_mem H.domain
    (LinearPMap.resolvent_mem_domain (complexEnergy_mem_resolventSet hH E₀ σ hΓ) Φ)

/-- The LIT wavefunction satisfies the Schrödinger-like equation `(H - E₀ - σ + i Γ) ψ = Φ`. -/
theorem litState_solves_litEq {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (E₀ : ℝ) (Φ : ℋ) (σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    H ⟨litState H E₀ Φ σ Γ, litState_mem_domain hH E₀ Φ σ hΓ⟩ -
      (((E₀ + σ : ℝ) : ℂ) - Complex.I * (Γ : ℂ)) • litState H E₀ Φ σ Γ = Φ := by
  set z : ℂ := ((E₀ + σ : ℝ) : ℂ) - Complex.I * (Γ : ℂ)
  have hz : z ∈ H.resolventSet := complexEnergy_mem_resolventSet hH E₀ σ hΓ
  have hmem : H.resolvent z Φ ∈ H.domain := LinearPMap.resolvent_mem_domain hz Φ
  have hsub : (⟨litState H E₀ Φ σ Γ, litState_mem_domain hH E₀ Φ σ hΓ⟩ : H.domain) =
      -⟨H.resolvent z Φ, hmem⟩ := Subtype.ext rfl
  rw [hsub, H.map_neg, litState_def, smul_neg, sub_neg_eq_add, neg_add_eq_sub]
  exact LinearPMap.smul_sub_apply_resolvent hz Φ

/-- Uniqueness of the LIT wavefunction: any `ψ ∈ H.domain` solving
`(H - E₀ - σ + i Γ) ψ = Φ` with `Γ ≠ 0` equals `litState H E₀ Φ σ Γ`. -/
theorem litState_unique {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (E₀ : ℝ) (Φ : ℋ) (σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) (ψ : H.domain)
    (hψ : H ψ - (((E₀ + σ : ℝ) : ℂ) - Complex.I * (Γ : ℂ)) • (ψ : ℋ) = Φ) :
    (ψ : ℋ) = litState H E₀ Φ σ Γ := by
  set z : ℂ := ((E₀ + σ : ℝ) : ℂ) - Complex.I * (Γ : ℂ)
  have hz : z ∈ H.resolventSet := complexEnergy_mem_resolventSet hH E₀ σ hΓ
  have hneg : z • (ψ : ℋ) - H ψ = -Φ := by
    rw [← hψ, neg_sub]
  have h1 := LinearPMap.resolvent_smul_sub_apply hz ψ
  rw [hneg, map_neg] at h1
  rw [litState_def]
  exact h1.symm

/-- Spectral-integral representation of the LIT wavefunction:
`litState H E₀ Φ σ Γ = (H.realSpectralPVM hH).integral (-(resolventSymbol z hz)) Φ`. -/
theorem litState_eq_pvm_integral {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (E₀ : ℝ) (Φ : ℋ) (σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    litState H E₀ Φ σ Γ =
      (H.realSpectralPVM hH).integral
        (-TauCeti.ProjValMeasure.resolventSymbol
          (((E₀ + σ : ℝ) : ℂ) - Complex.I * (Γ : ℂ))
          (complexEnergy_im_ne_zero E₀ σ hΓ)) Φ := by
  rw [litState_def, map_neg, _root_.neg_apply,
    LinearPMap.resolvent_eq_integral_realSpectralPVM hH (complexEnergy_im_ne_zero E₀ σ hΓ)]

/-! ### Standard LIT norm identity -/

/-- The standard Lorentz integral transform `L_LIT(σ, Γ) = ∫ K_LIT(ω; σ, Γ) dR(ω)`. -/
def litTransform (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (E₀ : ℝ) (Φ : ℋ)
    (σ Γ : ℝ) : ℝ :=
  ∫ ω : ℝ, litKernel ω σ Γ ∂(responseMeasure H hH E₀ Φ)

/-- Defining formula for `litTransform`. -/
theorem litTransform_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (E₀ : ℝ) (Φ : ℋ)
    (σ Γ : ℝ) :
    litTransform H hH E₀ Φ σ Γ =
      ∫ ω : ℝ, litKernel ω σ Γ ∂(responseMeasure H hH E₀ Φ) := by
  rfl

/-- **Standard LIT norm identity**: for `Γ ≠ 0`, `L_LIT(σ, Γ) = ‖ψ(σ, Γ)‖ ^ 2`. -/
theorem litTransform_eq_norm_sq {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (E₀ : ℝ) (Φ : ℋ) (σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    litTransform H hH E₀ Φ σ Γ = ‖litState H E₀ Φ σ Γ‖ ^ 2 := by
  have hmeas : Measurable fun E : ℝ ↦ E - E₀ := measurable_id.sub_const E₀
  rw [litTransform_def, responseMeasure_def,
    MeasureTheory.integral_map hmeas.aemeasurable
      (continuous_litKernel σ hΓ).aestronglyMeasurable,
    litState_eq_pvm_integral hH E₀ Φ σ hΓ,
    (H.realSpectralPVM hH).norm_sq_integral_apply]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun E ↦ ?_)
  dsimp only
  rw [neg_resolventSymbol_apply E₀ σ hΓ E, norm_inv, inv_pow, Complex.sq_norm,
    Complex.normSq_apply, litKernel_def]
  simp [sq, sub_sub]

/-- **Standard LIT inner-product identity**: for `Γ ≠ 0`,
`(L_LIT(σ, Γ) : ℂ) = ⟪ψ(σ, Γ), ψ(σ, Γ)⟫`. -/
theorem litTransform_eq_inner_self {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (E₀ : ℝ) (Φ : ℋ) (σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    (litTransform H hH E₀ Φ σ Γ : ℂ) =
      ⟪litState H E₀ Φ σ Γ, litState H E₀ Φ σ Γ⟫_ℂ := by
  rw [litTransform_eq_norm_sq hH E₀ Φ σ hΓ]
  simp [inner_self_eq_norm_sq_to_K]

/-! ### Complex Stieltjes overlap and LIT-GS equivalence -/

/-- The complex Stieltjes integral transform `L_CS(σ, Γ) = ∫ K_CS(ω; σ, Γ) dR(ω)`. -/
def csTransform (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (E₀ : ℝ) (Φ : ℋ)
    (σ Γ : ℝ) : ℂ :=
  spectralTransform H hH E₀ Φ (fun ω ↦ csKernel ω σ Γ)

/-- Defining formula for `csTransform`. -/
theorem csTransform_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (E₀ : ℝ) (Φ : ℋ)
    (σ Γ : ℝ) :
    csTransform H hH E₀ Φ σ Γ =
      spectralTransform H hH E₀ Φ (fun ω ↦ csKernel ω σ Γ) := by
  rfl

/-- The LIT-GS estimator `L_GS(σ, Γ) = Im L_CS(σ, Γ)`. -/
def gsTransform (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (E₀ : ℝ) (Φ : ℋ)
    (σ Γ : ℝ) : ℝ :=
  (csTransform H hH E₀ Φ σ Γ).im

/-- Defining formula for `gsTransform`. -/
theorem gsTransform_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (E₀ : ℝ) (Φ : ℋ)
    (σ Γ : ℝ) :
    gsTransform H hH E₀ Φ σ Γ = (csTransform H hH E₀ Φ σ Γ).im := by
  rfl

/-- **Complex Stieltjes overlap identity**: for `Γ ≠ 0`,
`L_CS(σ, Γ) = -(1 / Γ) * ⟪Φ, ψ(σ, Γ)⟫`. -/
theorem csTransform_eq_inner {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (E₀ : ℝ) (Φ : ℋ) (σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    csTransform H hH E₀ Φ σ Γ =
      -((Γ : ℂ)⁻¹) * ⟪Φ, litState H E₀ Φ σ Γ⟫_ℂ := by
  rw [csTransform_def,
    spectralTransform_eq_inner_pvm_of_symbol H hH E₀ Φ (csKernelSymbol E₀ σ hΓ)
      (fun E ↦ csKernelSymbol_apply E₀ σ hΓ E)]
  have hsym : csKernelSymbol E₀ σ hΓ =
      (-((Γ : ℂ)⁻¹)) •
        (-TauCeti.ProjValMeasure.resolventSymbol
          (((E₀ + σ : ℝ) : ℂ) - Complex.I * (Γ : ℂ))
          (complexEnergy_im_ne_zero E₀ σ hΓ)) := by
    ext E
    rw [csKernelSymbol_apply, csKernel_def, TauCeti.BoundedBorelFunction.smul_apply,
      neg_resolventSymbol_apply E₀ σ hΓ E]
  rw [hsym, map_smul, _root_.smul_apply, inner_smul_right,
    ← litState_eq_pvm_integral hH E₀ Φ σ hΓ]

/-- Overlap expression for the LIT-GS estimator:
`L_GS(σ, Γ) = -(1 / Γ) * Im ⟪Φ, ψ(σ, Γ)⟫`. -/
theorem gsTransform_eq_neg_div_im_inner {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (E₀ : ℝ) (Φ : ℋ) (σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    gsTransform H hH E₀ Φ σ Γ =
      -(Γ⁻¹) * (⟪Φ, litState H E₀ Φ σ Γ⟫_ℂ).im := by
  rw [gsTransform_def, csTransform_eq_inner hH E₀ Φ σ hΓ]
  have hcast : (-((Γ : ℂ)⁻¹)) = ((-(Γ⁻¹) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

/-- **Analytic equivalence of LIT-GS and standard LIT**: for `Γ ≠ 0`,
`L_GS(σ, Γ) = L_LIT(σ, Γ)`. -/
theorem gsTransform_eq_litTransform {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (E₀ : ℝ) (Φ : ℋ) (σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    gsTransform H hH E₀ Φ σ Γ = litTransform H hH E₀ Φ σ Γ := by
  rw [gsTransform_def, csTransform_def, spectralTransform_def, litTransform_def]
  have hint : Integrable (fun ω : ℝ ↦ csKernel ω σ Γ) (responseMeasure H hH E₀ Φ) := by
    refine Integrable.of_bound (continuous_csKernel σ hΓ).aestronglyMeasurable
      (Γ ^ 2)⁻¹ (Eventually.of_forall fun ω ↦ norm_csKernel_le ω σ hΓ)
  rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  exact im_csKernel_eq_litKernel ω σ hΓ

/-! ### Double-pole squared-resolvent and two-sign bracket identities -/

/-- The double-pole integral transform `L₂(σ, Γ) = ∫ K₂(ω; σ, Γ) dR(ω)`. -/
def doublePoleTransform (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (E₀ : ℝ) (Φ : ℋ)
    (σ Γ : ℝ) : ℂ :=
  spectralTransform H hH E₀ Φ (fun ω ↦ doublePoleKernel ω σ Γ)

/-- Defining formula for `doublePoleTransform`. -/
theorem doublePoleTransform_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (E₀ : ℝ) (Φ : ℋ)
    (σ Γ : ℝ) :
    doublePoleTransform H hH E₀ Φ σ Γ =
      spectralTransform H hH E₀ Φ (fun ω ↦ doublePoleKernel ω σ Γ) := by
  rfl

/-- **Double-pole squared-resolvent identity**: for `Γ ≠ 0`,
`L₂(σ, Γ) = -⟪Φ, R(z) (R(z) Φ)⟫` where `z = E₀ + σ - i Γ`. -/
theorem doublePoleTransform_eq_neg_inner_sq_resolvent {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (E₀ : ℝ) (Φ : ℋ) (σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    doublePoleTransform H hH E₀ Φ σ Γ =
      -⟪Φ, H.resolvent (((E₀ + σ : ℝ) : ℂ) - Complex.I * (Γ : ℂ))
        (H.resolvent (((E₀ + σ : ℝ) : ℂ) - Complex.I * (Γ : ℂ)) Φ)⟫_ℂ := by
  set z : ℂ := ((E₀ + σ : ℝ) : ℂ) - Complex.I * (Γ : ℂ)
  have hz : z.im ≠ 0 := complexEnergy_im_ne_zero E₀ σ hΓ
  rw [doublePoleTransform_def,
    spectralTransform_eq_inner_pvm_of_symbol H hH E₀ Φ (doublePoleKernelSymbol E₀ σ hΓ)
      (fun E ↦ doublePoleKernelSymbol_apply E₀ σ hΓ E)]
  have hsym : doublePoleKernelSymbol E₀ σ hΓ =
      -(TauCeti.ProjValMeasure.resolventSymbol z hz *
        TauCeti.ProjValMeasure.resolventSymbol z hz) := by
    ext E
    rw [doublePoleKernelSymbol_apply, doublePoleKernel_def,
      TauCeti.BoundedBorelFunction.neg_apply, TauCeti.BoundedBorelFunction.mul_apply,
      TauCeti.ProjValMeasure.resolventSymbol_apply, ← sq, inv_pow]
    congr 2
    have hneg : z - (E : ℂ) = -(((E - E₀ - σ : ℝ) : ℂ) + Complex.I * (Γ : ℂ)) := by
      simp only [z]
      push_cast
      ring
    rw [hneg, neg_sq]
  rw [hsym, map_neg, map_mul, ← LinearPMap.resolvent_eq_integral_realSpectralPVM hH hz,
    _root_.neg_apply, mul_apply_eq_comp, inner_neg_right]

/-- **Double-pole two-sign bracket identity**: for `Γ ≠ 0`,
`L₂(σ, Γ) = -⟪ψ(σ, -Γ), ψ(σ, Γ)⟫`. -/
theorem doublePoleTransform_eq_neg_inner_opposite_gamma {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (E₀ : ℝ) (Φ : ℋ) (σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    doublePoleTransform H hH E₀ Φ σ Γ =
      -⟪litState H E₀ Φ σ (-Γ), litState H E₀ Φ σ Γ⟫_ℂ := by
  set z : ℂ := ((E₀ + σ : ℝ) : ℂ) - Complex.I * (Γ : ℂ)
  have hz : z ∈ H.resolventSet := complexEnergy_mem_resolventSet hH E₀ σ hΓ
  have hconj : starRingEnd ℂ z = ((E₀ + σ : ℝ) : ℂ) - Complex.I * ((-Γ : ℝ) : ℂ) := by
    simp only [z, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring
  rw [doublePoleTransform_eq_neg_inner_sq_resolvent hH E₀ Φ σ hΓ, litState_def, litState_def,
    inner_neg_left, inner_neg_right, neg_neg, ← hconj, ← hH.adjoint_resolvent hz,
    ContinuousLinearMap.adjoint_inner_left]

end LITStateAndTransforms

section TimeReversalAndConjugation

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-! ### Antiunitary time-reversal symmetry -/

/-- An unbounded operator `H` commutes with an antiunitary operator `T : ℋ ≃ₗᵢ⋆[ℂ] ℋ` when `T`
preserves `H.domain` and satisfies `H (T x) = T (H x)` on `H.domain`. -/
def CommutesWithAntiunitary (H : ℋ →ₗ.[ℂ] ℋ) (T : ℋ ≃ₗᵢ⋆[ℂ] ℋ) : Prop :=
  ∀ x : H.domain, ∃ hx : T (x : ℋ) ∈ H.domain, H ⟨T (x : ℋ), hx⟩ = T (H x)

omit [CompleteSpace ℋ] in
/-- Defining equivalence for `CommutesWithAntiunitary`. -/
theorem commutesWithAntiunitary_def (H : ℋ →ₗ.[ℂ] ℋ) (T : ℋ ≃ₗᵢ⋆[ℂ] ℋ) :
    CommutesWithAntiunitary H T ↔
      ∀ x : H.domain, ∃ hx : T (x : ℋ) ∈ H.domain, H ⟨T (x : ℋ), hx⟩ = T (H x) := by
  rfl

/-- Under antiunitary symmetry `[H, T] = 0` and `T Φ = η • Φ` with `η ∈ {±1}` (`η ^ 2 = 1`),
the opposite-width LIT state equals `η • T (ψ(σ, Γ))` (without assuming `T² = 1`). -/
theorem litState_neg_gamma_eq_of_antiunitary {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {T : ℋ ≃ₗᵢ⋆[ℂ] ℋ} (hT : CommutesWithAntiunitary H T) {E₀ : ℝ} {Φ : ℋ} {η : ℝ}
    (hη : η ^ 2 = 1) (hΦ : T Φ = (η : ℂ) • Φ) (σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    litState H E₀ Φ σ (-Γ) = (η : ℂ) • T (litState H E₀ Φ σ Γ) := by
  set z : ℂ := ((E₀ + σ : ℝ) : ℂ) - Complex.I * (Γ : ℂ)
  set ψ : ℋ := litState H E₀ Φ σ Γ
  have hψ_dom : ψ ∈ H.domain := litState_mem_domain hH E₀ Φ σ hΓ
  have hψ_eq : H ⟨ψ, hψ_dom⟩ - z • ψ = Φ := litState_solves_litEq hH E₀ Φ σ hΓ
  obtain ⟨hTψ_dom, hTψ_eq⟩ := hT ⟨ψ, hψ_dom⟩
  have hdom : (η : ℂ) • T ψ ∈ H.domain := Submodule.smul_mem H.domain _ hTψ_dom
  have hconj : starRingEnd ℂ z = ((E₀ + σ : ℝ) : ℂ) - Complex.I * ((-Γ : ℝ) : ℂ) := by
    simp only [z, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring
  have hsol : H ⟨(η : ℂ) • T ψ, hdom⟩ -
      (((E₀ + σ : ℝ) : ℂ) - Complex.I * ((-Γ : ℝ) : ℂ)) • ((η : ℂ) • T ψ) = Φ := by
    have hsub : (⟨(η : ℂ) • T ψ, hdom⟩ : H.domain) = (η : ℂ) • ⟨T ψ, hTψ_dom⟩ := rfl
    rw [hsub, H.map_smul, hTψ_eq, ← hconj, smul_comm, ← T.map_smulₛₗ, ← smul_sub, ← map_sub,
      hψ_eq, hΦ, smul_smul, ← sq]
    have hηc : ((η : ℂ) ^ 2) = 1 := by exact_mod_cast hη
    rw [hηc, one_smul]
  exact (litState_unique hH E₀ Φ σ (neg_ne_zero.2 hΓ) ⟨(η : ℂ) • T ψ, hdom⟩ hsol).symm

/-- **Time-reversal reduction of the double-pole transform**: when `[H, T] = 0` and
`T Φ = η • Φ` with `η ^ 2 = 1`, `L₂(σ, Γ) = -η * ⟪T ψ(σ, Γ), ψ(σ, Γ)⟫`. -/
theorem doublePoleTransform_eq_of_antiunitary {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {T : ℋ ≃ₗᵢ⋆[ℂ] ℋ} (hT : CommutesWithAntiunitary H T) {E₀ : ℝ} {Φ : ℋ} {η : ℝ}
    (hη : η ^ 2 = 1) (hΦ : T Φ = (η : ℂ) • Φ) (σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    doublePoleTransform H hH E₀ Φ σ Γ =
      -(η : ℂ) * ⟪T (litState H E₀ Φ σ Γ), litState H E₀ Φ σ Γ⟫_ℂ := by
  rw [doublePoleTransform_eq_neg_inner_opposite_gamma hH E₀ Φ σ hΓ,
    litState_neg_gamma_eq_of_antiunitary hH hT hη hΦ σ hΓ, inner_smul_left,
    Complex.conj_ofReal, neg_mul]

/-- Specialization of `doublePoleTransform_eq_of_antiunitary` to `T Φ = Φ` (`η = 1`). -/
theorem doublePoleTransform_eq_of_antiunitary_fixed {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {T : ℋ ≃ₗᵢ⋆[ℂ] ℋ} (hT : CommutesWithAntiunitary H T) {E₀ : ℝ} {Φ : ℋ}
    (hΦ : T Φ = Φ) (σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    doublePoleTransform H hH E₀ Φ σ Γ =
      -⟪T (litState H E₀ Φ σ Γ), litState H E₀ Φ σ Γ⟫_ℂ := by
  have h1 := doublePoleTransform_eq_of_antiunitary hH hT (E₀ := E₀) (η := 1) (by norm_num)
    (by simpa using hΦ) σ hΓ
  simpa using h1

omit [CompleteSpace ℋ] in
/-- For an involutive antiunitary symmetry `T` (`T (T x) = x`) commuting with `H`, every nonzero
real-energy eigenvector `ψ` of `H` admits a nonzero projection `(1 / 2) • (ψ + η • T ψ)` with
`η ∈ {±1}` that is simultaneously a `T`-eigenvector with eigenvalue `η` and an `H`-eigenvector
with the same energy `E`. -/
theorem exists_antiunitary_eigenvector_proj {H : ℋ →ₗ.[ℂ] ℋ} {T : ℋ ≃ₗᵢ⋆[ℂ] ℋ}
    (hTinv : Function.Involutive T) (hT : CommutesWithAntiunitary H T) {E : ℝ}
    (ψ : H.domain) (hψ0 : (ψ : ℋ) ≠ 0) (hψE : H ψ = (E : ℂ) • (ψ : ℋ)) :
    ∃ η : ℝ, η ^ 2 = 1 ∧
      let p : ℋ := (2 : ℂ)⁻¹ • ((ψ : ℋ) + (η : ℂ) • T (ψ : ℋ))
      p ≠ 0 ∧ T p = (η : ℂ) • p ∧ ∃ hp : p ∈ H.domain, H ⟨p, hp⟩ = (E : ℂ) • p := by
  obtain ⟨hTψ_dom, hTψ_eq⟩ := hT ψ
  have hproj : ∀ η : ℝ, η ^ 2 = 1 →
      let p : ℋ := (2 : ℂ)⁻¹ • ((ψ : ℋ) + (η : ℂ) • T (ψ : ℋ))
      T p = (η : ℂ) • p ∧ ∃ hp : p ∈ H.domain, H ⟨p, hp⟩ = (E : ℂ) • p := by
    intro η hη
    dsimp only
    have hηc : (η : ℂ) ^ 2 = 1 := by exact_mod_cast hη
    have hTp : T ((2 : ℂ)⁻¹ • ((ψ : ℋ) + (η : ℂ) • T (ψ : ℋ))) =
        (η : ℂ) • ((2 : ℂ)⁻¹ • ((ψ : ℋ) + (η : ℂ) • T (ψ : ℋ))) := by
      rw [T.map_smulₛₗ, map_add, T.map_smulₛₗ, hTinv, map_inv₀, map_ofNat, Complex.conj_ofReal,
        smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
        show (η : ℂ) * (2 : ℂ)⁻¹ * (η : ℂ) = (2 : ℂ)⁻¹ by linear_combination (2 : ℂ)⁻¹ * hηc,
        mul_comm (η : ℂ) (2 : ℂ)⁻¹, add_comm]
    have hp_dom : (2 : ℂ)⁻¹ • ((ψ : ℋ) + (η : ℂ) • T (ψ : ℋ)) ∈ H.domain :=
      Submodule.smul_mem H.domain _ (Submodule.add_mem H.domain ψ.2
        (Submodule.smul_mem H.domain _ hTψ_dom))
    have hHp : H ⟨(2 : ℂ)⁻¹ • ((ψ : ℋ) + (η : ℂ) • T (ψ : ℋ)), hp_dom⟩ =
        (E : ℂ) • ((2 : ℂ)⁻¹ • ((ψ : ℋ) + (η : ℂ) • T (ψ : ℋ))) := by
      have hsub : (⟨(2 : ℂ)⁻¹ • ((ψ : ℋ) + (η : ℂ) • T (ψ : ℋ)), hp_dom⟩ : H.domain) =
          (2 : ℂ)⁻¹ • (ψ + (η : ℂ) • ⟨T (ψ : ℋ), hTψ_dom⟩) := rfl
      rw [hsub, H.map_smul, H.map_add, H.map_smul, hψE, hTψ_eq, hψE, T.map_smulₛₗ,
        Complex.conj_ofReal, smul_comm (η : ℂ) (E : ℂ), ← smul_add, smul_comm (2 : ℂ)⁻¹ (E : ℂ)]
    exact ⟨hTp, hp_dom, hHp⟩
  by_cases hplus : (2 : ℂ)⁻¹ • ((ψ : ℋ) + (1 : ℂ) • T (ψ : ℋ)) ≠ 0
  · refine ⟨1, by norm_num, hplus, ?_⟩
    simpa using hproj 1 (by norm_num)
  · push Not at hplus
    refine ⟨-1, by norm_num, ?_, ?_⟩
    · intro hminus
      have hsum : (2 : ℂ)⁻¹ • ((ψ : ℋ) + (1 : ℂ) • T (ψ : ℋ)) +
          (2 : ℂ)⁻¹ • ((ψ : ℋ) + ((-1 : ℝ) : ℂ) • T (ψ : ℋ)) = (ψ : ℋ) := by
        rw [← smul_add, one_smul]
        simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul]
        rw [add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℂ (ψ : ℋ), smul_smul,
          inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
      rw [hplus, hminus, add_zero] at hsum
      exact hψ0 hsum.symm
    · exact hproj (-1) (by norm_num)

omit [CompleteSpace ℋ] in
/-- For a non-degenerate real-energy eigenspace of `H` (any eigenvector of energy `E` is a scalar
multiple of `ψ₀`), if an antiunitary symmetry `T` commutes with `H`, then there exists a
unit-modulus phase `u : ℂ` (`‖u‖ = 1`) such that the phase-adjusted eigenvector `u • ψ₀` is
strictly `T`-invariant (`T (u • ψ₀) = u • ψ₀`) and has the same norm and energy `E`. -/
theorem exists_phase_antiunitary_fixed_of_nondegenerate {H : ℋ →ₗ.[ℂ] ℋ} {T : ℋ ≃ₗᵢ⋆[ℂ] ℋ}
    (hT : CommutesWithAntiunitary H T) {E : ℝ} (ψ₀ : H.domain) (hψ₀0 : (ψ₀ : ℋ) ≠ 0)
    (hψ₀E : H ψ₀ = (E : ℂ) • (ψ₀ : ℋ))
    (hnondeg : ∀ φ : H.domain, H φ = (E : ℂ) • (φ : ℋ) → ∃ c : ℂ, (φ : ℋ) = c • (ψ₀ : ℋ)) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ T (u • (ψ₀ : ℋ)) = u • (ψ₀ : ℋ) ∧
      ∃ hmem : u • (ψ₀ : ℋ) ∈ H.domain, H ⟨u • (ψ₀ : ℋ), hmem⟩ = (E : ℂ) • (u • (ψ₀ : ℋ)) := by
  obtain ⟨hT_dom, hT_eq⟩ := hT ψ₀
  have hT_eig : H ⟨T (ψ₀ : ℋ), hT_dom⟩ = (E : ℂ) • T (ψ₀ : ℋ) := by
    rw [hT_eq, hψ₀E, T.map_smulₛₗ, Complex.conj_ofReal]
  obtain ⟨c, hc⟩ := hnondeg ⟨T (ψ₀ : ℋ), hT_dom⟩ hT_eig
  dsimp only at hc
  have hc_norm : ‖c‖ = 1 := by
    have h1 : ‖T (ψ₀ : ℋ)‖ = ‖(ψ₀ : ℋ)‖ := T.norm_map _
    rw [hc, norm_smul] at h1
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 hψ₀0) (by simpa using h1)
  let θ : ℝ := Complex.arg c / 2
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hu_sq : u ^ 2 = c := by
    have hexp : u ^ 2 = Complex.exp ((Complex.arg c : ℂ) * Complex.I) := by
      simp only [u, θ, sq, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    have hpolar := Complex.norm_mul_exp_arg_mul_I c
    rw [hc_norm, Complex.ofReal_one, one_mul] at hpolar
    exact hpolar
  have hconj_mul : starRingEnd ℂ u * c = u := by
    have hmul : starRingEnd ℂ u * u = 1 := by
      rw [mul_comm, Complex.mul_conj', hu_norm]
      simp
    calc starRingEnd ℂ u * c = starRingEnd ℂ u * (u * u) := by rw [← sq, hu_sq]
      _ = (starRingEnd ℂ u * u) * u := by ring
      _ = u := by rw [hmul, one_mul]
  refine ⟨u, hu_norm, ?_, Submodule.smul_mem H.domain u ψ₀.2, ?_⟩
  · rw [T.map_smulₛₗ, hc, smul_smul, hconj_mul]
  · have hsub : (⟨u • (ψ₀ : ℋ), Submodule.smul_mem H.domain u ψ₀.2⟩ : H.domain) = u • ψ₀ := rfl
    rw [hsub, H.map_smul, hψ₀E, smul_comm]

/-! ### Coordinate-space complex conjugation on `L²(μ)` -/

section ConjL2

variable {α : Type*} [MeasurableSpace α]

private def conjCLM : ℂ →SL[starRingEnd ℂ] ℂ :=
  (starₗᵢ ℂ : ℂ ≃ₗᵢ⋆[ℂ] ℂ).toContinuousLinearEquiv.toContinuousLinearMap

private lemma conjCLM_apply (z : ℂ) : conjCLM z = starRingEnd ℂ z :=
  rfl

/-- Canonical antiunitary coordinate-space complex conjugation on `Lp ℂ 2 μ`, acting pointwise
almost everywhere by `starRingEnd ℂ`. -/
def conjL2 (μ : Measure α) : Lp ℂ 2 μ ≃ₗᵢ⋆[ℂ] Lp ℂ 2 μ :=
  let L : Lp ℂ 2 μ →SL[starRingEnd ℂ] Lp ℂ 2 μ := conjCLM.compLpL 2 μ
  have hinv : ∀ f : Lp ℂ 2 μ, L (L f) = f := fun f ↦ by
    apply Lp.ext
    filter_upwards [ContinuousLinearMap.coeFn_compLp conjCLM (L f),
      ContinuousLinearMap.coeFn_compLp conjCLM f] with x hx1 hx2
    change (conjCLM.compLp (L f) : α → ℂ) x = (f : α → ℂ) x
    rw [hx1]
    change conjCLM ((conjCLM.compLp f : α → ℂ) x) = (f : α → ℂ) x
    rw [hx2, conjCLM_apply, conjCLM_apply, starRingEnd_self_apply]
  have hnorm : ∀ f : Lp ℂ 2 μ, ‖L f‖ = ‖f‖ := fun f ↦ by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLp conjCLM f] with x hx
    change ‖(conjCLM.compLp f : α → ℂ) x‖ = ‖(f : α → ℂ) x‖
    rw [hx, conjCLM_apply, Complex.norm_conj]
  { toFun := L
    invFun := L
    left_inv := hinv
    right_inv := hinv
    map_add' := L.map_add
    map_smul' := L.map_smulₛₗ
    norm_map' := hnorm }

/-- Pointwise a.e. evaluation of `conjL2 μ f`: `(conjL2 μ f) x = conj (f x)` almost everywhere. -/
theorem conjL2_coeFn (μ : Measure α) (f : Lp ℂ 2 μ) :
    (conjL2 μ f : α → ℂ) =ᵐ[μ] fun x ↦ starRingEnd ℂ (f x) := by
  exact ContinuousLinearMap.coeFn_compLp conjCLM f

/-- Coordinate-space conjugation `conjL2 μ` is involutive. -/
@[simp]
theorem conjL2_involutive (μ : Measure α) (f : Lp ℂ 2 μ) :
    conjL2 μ (conjL2 μ f) = f :=
  (conjL2 μ).left_inv f

/-- **Coordinate-space complex-conjugation reduction**: if a self-adjoint Hamiltonian `H` on
`L²(μ)` commutes with `conjL2 μ` and `Φ` is real (`conjL2 μ Φ = Φ`), then
`L₂(σ, Γ) = -⟪conjL2 μ ψ(σ, Γ), ψ(σ, Γ)⟫`. -/
theorem doublePoleTransform_eq_neg_inner_conjL2 (μ : Measure α)
    {H : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ} (hH : IsSelfAdjoint H)
    (hHreal : CommutesWithAntiunitary H (conjL2 μ)) {E₀ : ℝ} {Φ : Lp ℂ 2 μ}
    (hΦreal : conjL2 μ Φ = Φ) (σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    doublePoleTransform H hH E₀ Φ σ Γ =
      -⟪conjL2 μ (litState H E₀ Φ σ Γ), litState H E₀ Φ σ Γ⟫_ℂ :=
  doublePoleTransform_eq_of_antiunitary_fixed hH hHreal hΦreal σ hΓ

end ConjL2

end TimeReversalAndConjugation

section ConcreteWitness

/-! ### Concrete non-degenerate two-level quantum witness -/

/-- Bounded diagonal two-level Hamiltonian `diag(0, 2)` on `EuclideanSpace ℂ (Fin 2)`. -/
def twoLevelHamiltonianCLM :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![0, (2 : ℂ) * v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }

/-- Defining action of `twoLevelHamiltonianCLM`. -/
theorem twoLevelHamiltonianCLM_apply (v : EuclideanSpace ℂ (Fin 2)) :
    twoLevelHamiltonianCLM v = WithLp.toLp 2 ![0, (2 : ℂ) * v 1] := by
  rfl

/-- Unbounded `LinearPMap` form of the two-level Hamiltonian `diag(0, 2)`. -/
def twoLevelHamiltonian :
    EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2) :=
  twoLevelHamiltonianCLM.toLinearMap.toPMap ⊤

/-- Defining formula for `twoLevelHamiltonian`. -/
theorem twoLevelHamiltonian_def :
    twoLevelHamiltonian = twoLevelHamiltonianCLM.toLinearMap.toPMap ⊤ := by
  rfl

private lemma twoLevelHamiltonianCLM_isSelfAdjoint : IsSelfAdjoint twoLevelHamiltonianCLM := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, twoLevelHamiltonianCLM_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, map_mul, map_ofNat,
    map_zero, mul_zero, zero_mul]
  ring

/-- The two-level Hamiltonian `twoLevelHamiltonian` is self-adjoint. -/
theorem twoLevelHamiltonian_isSelfAdjoint : IsSelfAdjoint twoLevelHamiltonian :=
  LinearPMap.isSelfAdjoint_toPMap_top twoLevelHamiltonianCLM_isSelfAdjoint

/-- Coordinatewise complex conjugation on `EuclideanSpace ℂ (Fin 2)`. -/
def conjFin2 : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i : Fin 2 ↦ starRingEnd ℂ (v i)
  invFun v := WithLp.toLp 2 fun i : Fin 2 ↦ starRingEnd ℂ (v i)
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  map_add' u v := by ext i; simp
  map_smul' c v := by ext i; simp
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp

/-- Coordinate evaluation of `conjFin2`. -/
@[simp]
theorem conjFin2_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    conjFin2 v i = starRingEnd ℂ (v i) := by
  rfl

/-- `twoLevelHamiltonian` commutes with coordinatewise complex conjugation `conjFin2`. -/
theorem twoLevelHamiltonian_commutesWithAntiunitary :
    CommutesWithAntiunitary twoLevelHamiltonian conjFin2 := by
  intro x
  refine ⟨trivial, ?_⟩
  change twoLevelHamiltonianCLM (conjFin2 (x : EuclideanSpace ℂ (Fin 2))) =
    conjFin2 (twoLevelHamiltonianCLM (x : EuclideanSpace ℂ (Fin 2)))
  ext i
  fin_cases i <;> simp [twoLevelHamiltonianCLM_apply, map_ofNat]

/-- Exact response spectral measure of the two-level system for `E₀ = 0` and excited source
state `Φ = e₁`: it is the unit Dirac mass at transition energy `ω = 2`. -/
theorem twoLevel_responseMeasure :
    responseMeasure twoLevelHamiltonian twoLevelHamiltonian_isSelfAdjoint 0
      (EuclideanSpace.basisFun (Fin 2) ℂ 1) = Measure.dirac 2 := by
  let e : HilbertBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis
  let Λ : Fin 2 → ℝ := ![0, 2]
  have he : ∀ i : Fin 2, ∃ h : e i ∈ twoLevelHamiltonian.domain,
      twoLevelHamiltonian ⟨e i, h⟩ = (Λ i : ℂ) • e i := by
    intro i
    refine ⟨trivial, ?_⟩
    change twoLevelHamiltonianCLM (e i) = (Λ i : ℂ) • e i
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [e, Λ, twoLevelHamiltonianCLM_apply, EuclideanSpace.basisFun_apply]
  rw [responseMeasure_eq_eigenbasis_sum twoLevelHamiltonian twoLevelHamiltonian_isSelfAdjoint
    0 (EuclideanSpace.basisFun (Fin 2) ℂ 1) e he]
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.sum_apply _ hB, tsum_fintype, Fin.sum_univ_two]
  have he1 : EuclideanSpace.basisFun (Fin 2) ℂ 1 = e 1 := by
    simp [e]
  have h0 : ⟪e 0, EuclideanSpace.basisFun (Fin 2) ℂ 1⟫_ℂ = 0 := by
    rw [he1]
    exact e.orthonormal.2 (by decide)
  have h1 : ⟪e 1, EuclideanSpace.basisFun (Fin 2) ℂ 1⟫_ℂ = 1 := by
    rw [he1, inner_self_eq_norm_sq_to_K, e.orthonormal.1 1]
    simp
  rw [h0, h1]
  simp [Λ]

/-- Joint intended-domain witness: on `EuclideanSpace ℂ (Fin 2)` with `H = diag(0, 2)`, `E₀ = 0`,
excited source `Φ = e₁`, and time-reversal conjugation `T = conjFin2`, self-adjointness,
antiunitary symmetry, real-source invariance, and all four closed-form transform values hold
simultaneously for every `(σ, Γ)` with `Γ ≠ 0`. -/
theorem twoLevel_witness :
    Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      let Φ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ 1
      IsSelfAdjoint twoLevelHamiltonian ∧
      CommutesWithAntiunitary twoLevelHamiltonian conjFin2 ∧
      conjFin2 Φ = Φ ∧
      ∀ (σ Γ : ℝ), Γ ≠ 0 →
        litTransform twoLevelHamiltonian twoLevelHamiltonian_isSelfAdjoint 0 Φ σ Γ =
          litKernel 2 σ Γ ∧
        csTransform twoLevelHamiltonian twoLevelHamiltonian_isSelfAdjoint 0 Φ σ Γ =
          csKernel 2 σ Γ ∧
        gsTransform twoLevelHamiltonian twoLevelHamiltonian_isSelfAdjoint 0 Φ σ Γ =
          litKernel 2 σ Γ ∧
        doublePoleTransform twoLevelHamiltonian twoLevelHamiltonian_isSelfAdjoint 0 Φ σ Γ =
          doublePoleKernel 2 σ Γ := by
  refine ⟨inferInstance, twoLevelHamiltonian_isSelfAdjoint,
    twoLevelHamiltonian_commutesWithAntiunitary, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  · intro σ Γ hΓ
    have hlit : litTransform twoLevelHamiltonian twoLevelHamiltonian_isSelfAdjoint 0
        (EuclideanSpace.basisFun (Fin 2) ℂ 1) σ Γ = litKernel 2 σ Γ := by
      rw [litTransform_def, twoLevel_responseMeasure, integral_dirac]
    have hcs : csTransform twoLevelHamiltonian twoLevelHamiltonian_isSelfAdjoint 0
        (EuclideanSpace.basisFun (Fin 2) ℂ 1) σ Γ = csKernel 2 σ Γ := by
      rw [csTransform_def, spectralTransform_def, twoLevel_responseMeasure, integral_dirac]
    have hgs : gsTransform twoLevelHamiltonian twoLevelHamiltonian_isSelfAdjoint 0
        (EuclideanSpace.basisFun (Fin 2) ℂ 1) σ Γ = litKernel 2 σ Γ := by
      rw [gsTransform_eq_litTransform twoLevelHamiltonian_isSelfAdjoint 0 _ σ hΓ, hlit]
    have hdbl : doublePoleTransform twoLevelHamiltonian twoLevelHamiltonian_isSelfAdjoint 0
        (EuclideanSpace.basisFun (Fin 2) ℂ 1) σ Γ = doublePoleKernel 2 σ Γ := by
      rw [doublePoleTransform_def, spectralTransform_def, twoLevel_responseMeasure, integral_dirac]
    exact ⟨hlit, hcs, hgs, hdbl⟩

end ConcreteWitness

end Papers.arxiv_2609_05887
