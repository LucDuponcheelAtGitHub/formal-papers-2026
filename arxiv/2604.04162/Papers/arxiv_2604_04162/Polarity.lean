module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Fontinha, Jorge Buescu, Jaouen
   Ramalho, "Laplace measure transitions and ghosts for meromorphic functions",
   arXiv:2604.04162, https://arxiv.org/abs/2604.04162. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2604_04162.Defs
public import TauCeti.Analysis.Bochner.BochnerTheorem

import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.Basic
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Co-Positive / Co-Negative Definite and Polar Functions on Vertical Strips

This module formalizes Definition `def_coco` and the Bochner correspondence remark (L116–132) of
Fontinha–Buescu–Ramalho (`arXiv:2604.04162`):
- co-positive definite, co-negative definite, and polar functions on vertical strips
  $\Omega_{a, b}$,
- equivalence with normalized monotone / antitone determining functions,
- restriction along every vertical line $\mathrm{Re}\,s = x$ to a continuous positive-semidefinite
  kernel and unique finite Bochner measure (`TauCeti.bochner_posSemidef`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `Revised_Laplace_ghosts.tex`:
  - Definition 2.5 (L119–128): `IsCoPositiveDefinite`,
    `isCoPositiveDefinite_of_monotone_of_integrable`,
    `IsCoPositiveDefinite.exists_monotone_normalized_rep`, `IsCoNegativeDefinite`, `IsPolar`.
  - Remark (L130–134): `IsCoPositiveDefinite.existsUnique_bochnerMeasure_vertical`,
    `IsCoPositiveDefinite.posSemidef_vertical`.

## Source notes

None in Section 2 definitions (see `README.md`, `## Formalization Notes`,
for Sections 3–6).
-/

public section

namespace Papers.arxiv_2604_04162

open Filter MeasureTheory Set
open scoped ComplexOrder ENNReal NNReal Topology

/-- A holomorphic function $F$ on $\Omega_{a, b}$ is *co-positive definite* (`def_coco`) if it
admits an absolutely convergent bilateral Laplace representation
$F(s) = \int_{-\infty}^{+\infty} e^{-s t}\,d\mu(t)$ on $\Omega_{a, b}$ for a non-decreasing
determining measure (`Measure ℝ`). -/
def IsCoPositiveDefinite (F : ℂ → ℂ) (a b : EReal) : Prop :=
  DifferentiableOn ℂ F (verticalStrip a b) ∧
    ∃ M : Measure ℝ, IsLocallyFiniteMeasure M ∧
      ∀ s ∈ verticalStrip a b,
        Integrable (fun t : ℝ ↦ Real.exp (-s.re * t)) M ∧ F s = complexTwoSidedLaplace M s

/-- Unfolding characterization of `IsCoPositiveDefinite`. -/
@[simp, grind =]
theorem isCoPositiveDefinite_iff (F : ℂ → ℂ) (a b : EReal) :
    IsCoPositiveDefinite F a b ↔
      DifferentiableOn ℂ F (verticalStrip a b) ∧
        ∃ M : Measure ℝ, IsLocallyFiniteMeasure M ∧
          ∀ s ∈ verticalStrip a b,
            Integrable (fun t : ℝ ↦ Real.exp (-s.re * t)) M ∧ F s = complexTwoSidedLaplace M s :=
  Iff.rfl

private lemma locallyBoundedVariationOn_ofReal_monotone {μ : ℝ → ℝ} (hμ : Monotone μ) :
    LocallyBoundedVariationOn (fun t : ℝ ↦ (μ t : ℂ)) univ :=
  Complex.isometry_ofReal.lipschitzWith.comp_locallyBoundedVariationOn
    (hμ.monotoneOn univ).locallyBoundedVariationOn

/-- Any monotone function $\mu : \mathbb{R} \to \mathbb{R}$ whose Stieltjes exponential integral
$\int_{\mathbb{R}} e^{-s t}\,d\mu(t)$ converges absolutely to $F(s)$ on $\Omega_{a, b}$ induces
co-positive definiteness of $F$ on $\Omega_{a, b}$. -/
theorem isCoPositiveDefinite_of_monotone_of_integrable {F : ℂ → ℂ} {μ : ℝ → ℝ} (hμ : Monotone μ)
    {a b : EReal}
    (hint : ∀ s ∈ verticalStrip a b,
      Integrable (fun t : ℝ ↦ Real.exp (-s.re * t)) hμ.stieltjesFunction.measure)
    (hF : ∀ s ∈ verticalStrip a b,
      F s = complexTwoSidedLaplace hμ.stieltjesFunction.measure s) :
    IsCoPositiveDefinite F a b := by
  have hrep : BilateralLaplace.HasBilateralLaplaceOnStrip (fun t ↦ (μ t : ℂ)) a b F :=
    (BilateralLaplace.hasBilateralLaplaceOnStrip_iff _ _ _ _).2 fun s hsa hsb ↦ by
      have hs : s ∈ verticalStrip a b := (mem_verticalStrip_iff a b s).2 ⟨hsa, hsb⟩
      rw [hF s hs]
      exact BilateralLaplace.hasBilateralLaplace_of_monotone_of_integrable hμ (hint s hs)
  refine ⟨?_, hμ.stieltjesFunction.measure, inferInstance, fun s hs ↦ ⟨hint s hs, hF s hs⟩⟩
  simpa only [verticalStrip_def] using
    BilateralLaplace.differentiableOn_strip (locallyBoundedVariationOn_ofReal_monotone hμ) hrep

/-- Every co-positive definite function on $\Omega_{a, b}$ admits a monotone midpoint-normalized
real determining function $\mu : \mathbb{R} \to \mathbb{R}$ representing $F$ bilaterally on
$\Omega_{a, b}$. -/
theorem IsCoPositiveDefinite.exists_monotone_normalized_rep {F : ℂ → ℂ} {a b : EReal}
    (hF : IsCoPositiveDefinite F a b) :
    ∃ μ : ℝ → ℝ, Monotone μ ∧ Function.IsMidpointNormalized μ ∧
      BilateralLaplace.HasBilateralLaplaceOnStrip (fun t ↦ (μ t : ℂ)) a b F := by
  obtain ⟨-, M, hM_fin, hM_rep⟩ := hF
  let μ₀ : ℝ → ℝ := BilateralLaplace.stieltjesOfMeasure M
  let μ : ℝ → ℝ := Function.midpointNormalize μ₀
  have hμ₀_mono : Monotone μ₀ := (BilateralLaplace.stieltjesOfMeasure M).mono
  have hμ₀_lbv : LocallyBoundedVariationOn (fun t : ℝ ↦ (μ₀ t : ℂ)) univ :=
    locallyBoundedVariationOn_ofReal_monotone hμ₀_mono
  have hμ_mono : Monotone μ := by
    intro x y hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · have hR : Function.rightLim μ₀ x ≤ Function.rightLim μ₀ y := by
        have hpt : ∀ z : ℝ, y < z → Function.rightLim μ₀ x ≤ μ₀ z := fun z hz ↦ by
          refine le_of_tendsto (hμ₀_mono.tendsto_rightLim x) ?_
          filter_upwards [Ioo_mem_nhdsGT hlt] with w hw
          exact hμ₀_mono (hw.2.le.trans hz.le)
        refine ge_of_tendsto (hμ₀_mono.tendsto_rightLim y) ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact hpt z hz
      have hL : Function.leftLim μ₀ x ≤ Function.leftLim μ₀ y := by
        have hpt : ∀ w : ℝ, w < x → μ₀ w ≤ Function.leftLim μ₀ y := fun w hw ↦ by
          refine ge_of_tendsto (hμ₀_mono.tendsto_leftLim y) ?_
          filter_upwards [Ioo_mem_nhdsLT hlt] with z hz
          exact hμ₀_mono (hw.le.trans hz.1.le)
        refine le_of_tendsto (hμ₀_mono.tendsto_leftLim x) ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact hpt w hw
      dsimp [μ]
      rw [Function.midpointNormalize_apply, Function.midpointNormalize_apply]
      simp only [smul_eq_mul]
      linarith
  have hRL : ∀ t : ℝ, Function.rightLim (fun u ↦ (μ₀ u : ℂ)) t =
      ↑(Function.rightLim μ₀ t : ℝ) := fun t ↦
    _root_.rightLim_eq_of_tendsto
      ((Complex.continuous_ofReal.tendsto (Function.rightLim μ₀ t)).comp
        (hμ₀_mono.tendsto_rightLim t))
  have hLR : ∀ t : ℝ, Function.leftLim (fun u ↦ (μ₀ u : ℂ)) t =
      ↑(Function.leftLim μ₀ t : ℝ) := fun t ↦
    _root_.leftLim_eq_of_tendsto
      ((Complex.continuous_ofReal.tendsto (Function.leftLim μ₀ t)).comp
        (hμ₀_mono.tendsto_leftLim t))
  have hofReal_eq : (fun t : ℝ ↦ (μ t : ℂ)) =
      Function.midpointNormalize (fun u ↦ (μ₀ u : ℂ)) := by
    ext t
    simp only [μ, Function.midpointNormalize_apply, hRL, hLR, smul_eq_mul, Complex.real_smul]
    push_cast; rfl
  have hμ_norm : Function.IsMidpointNormalized μ := by
    have hnormC := Function.isMidpointNormalized_midpointNormalize hμ₀_lbv
    have hRL_mid : ∀ t : ℝ, Function.rightLim (fun u ↦ (μ u : ℂ)) t =
        ↑(Function.rightLim μ t : ℝ) := fun t ↦
      _root_.rightLim_eq_of_tendsto
        ((Complex.continuous_ofReal.tendsto (Function.rightLim μ t)).comp
          (hμ_mono.tendsto_rightLim t))
    have hLR_mid : ∀ t : ℝ, Function.leftLim (fun u ↦ (μ u : ℂ)) t =
        ↑(Function.leftLim μ t : ℝ) := fun t ↦
      _root_.leftLim_eq_of_tendsto
        ((Complex.continuous_ofReal.tendsto (Function.leftLim μ t)).comp
          (hμ_mono.tendsto_leftLim t))
    rw [Function.isMidpointNormalized_iff]
    refine ⟨?_, fun t ↦ ?_⟩
    · have hz := hnormC.zero
      rw [← hofReal_eq] at hz
      exact Complex.ofReal_eq_zero.1 hz
    · have ht := hnormC.apply_eq t
      rw [← hofReal_eq, hRL_mid, hLR_mid] at ht
      simpa only [Complex.real_smul, ← Complex.ofReal_add, ← Complex.ofReal_mul,
        Complex.ofReal_re, smul_eq_mul] using congrArg Complex.re ht
  refine ⟨μ, hμ_mono, hμ_norm,
    (BilateralLaplace.hasBilateralLaplaceOnStrip_iff _ _ _ _).2 fun s hsa hsb ↦ ?_⟩
  have hs : s ∈ verticalStrip a b := (mem_verticalStrip_iff a b s).2 ⟨hsa, hsb⟩
  have hint : Integrable (fun t : ℝ ↦ Real.exp (-s.re * t)) M := (hM_rep s hs).1
  have hrep₀ : BilateralLaplace.HasBilateralLaplace (fun t ↦ (μ₀ t : ℂ)) s (F s) := by
    rw [(hM_rep s hs).2]
    exact BilateralLaplace.hasBilateralLaplace_stieltjesOfMeasure_of_integrable M hint
  have hrep₁ := hasBilateralLaplace_midpointNormalize hμ₀_lbv hrep₀
  rwa [hofReal_eq]

/-- A holomorphic function $F$ on $\Omega_{a, b}$ is *co-negative definite* (`def_coco`) if $-F$
is co-positive definite on $\Omega_{a, b}$. -/
def IsCoNegativeDefinite (F : ℂ → ℂ) (a b : EReal) : Prop :=
  IsCoPositiveDefinite (fun s ↦ -F s) a b

/-- Characterization of `IsCoNegativeDefinite`. -/
@[simp, grind =]
theorem isCoNegativeDefinite_iff (F : ℂ → ℂ) (a b : EReal) :
    IsCoNegativeDefinite F a b ↔ IsCoPositiveDefinite (fun s ↦ -F s) a b :=
  Iff.rfl

/-- A function $F$ is *polar* (has *polarity*) on $\Omega_{a, b}$ if it is either co-positive
definite or co-negative definite on $\Omega_{a, b}$ (`def_coco`). -/
def IsPolar (F : ℂ → ℂ) (a b : EReal) : Prop :=
  IsCoPositiveDefinite F a b ∨ IsCoNegativeDefinite F a b

/-- Characterization of `IsPolar`. -/
@[simp, grind =]
theorem isPolar_iff (F : ℂ → ℂ) (a b : EReal) :
    IsPolar F a b ↔ IsCoPositiveDefinite F a b ∨ IsCoNegativeDefinite F a b :=
  Iff.rfl

/-- Along every vertical line $\mathrm{Re}\,s = x$ inside $\Omega_{a, b}$, a co-positive definite
function $F$ restricts to a continuous positive-semidefinite function in the sense of Bochner's
theorem (Remark L128–132). -/
theorem IsCoPositiveDefinite.existsUnique_bochnerMeasure_vertical {F : ℂ → ℂ} {a b : EReal}
    (hF : IsCoPositiveDefinite F a b) {x : ℝ} (hx : a < (x : EReal) ∧ (x : EReal) < b) :
    (Continuous (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * Complex.I)) ∧
        Matrix.PosSemidef fun u v : ℝ ↦ F ((x : ℂ) + ((u - v : ℝ) : ℂ) * Complex.I)) ∧
      ∃! ν : Measure ℝ, IsFiniteMeasure ν ∧
        ∀ y : ℝ, F ((x : ℂ) + (y : ℂ) * Complex.I) = ∫ q, TauCeti.fourierAtom y q ∂ν := by
  obtain ⟨-, M, _, hM⟩ := hF
  have hx_mem : (x : ℂ) ∈ verticalStrip a b := by
    rw [mem_verticalStrip_iff]; simpa using hx
  have hint : Integrable (fun t : ℝ ↦ Real.exp (-x * t)) M := by
    simpa using (hM (x : ℂ) hx_mem).1
  let w₀ : ℝ → ℝ≥0 := fun t ↦ ⟨Real.exp (-x * t), (Real.exp_pos _).le⟩
  let w : ℝ → ℝ≥0∞ := fun t ↦ (w₀ t : ℝ≥0∞)
  let M_w : Measure ℝ := M.withDensity w
  have hM_w_fin : IsFiniteMeasure M_w := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hfin := hint.2
    rw [hasFiniteIntegral_iff_eNorm] at hfin
    have heq : w = fun t : ℝ ↦ ‖Real.exp (-x * t)‖ₑ := by
      ext t
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _),
        ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]
      rfl
    rwa [heq]
  let ν : Measure ℝ := M_w.map (fun t : ℝ ↦ t / (2 * Real.pi))
  have hν_fin : IsFiniteMeasure ν := Measure.isFiniteMeasure_map M_w _
  have hrep : ∀ y : ℝ, F ((x : ℂ) + (y : ℂ) * Complex.I) = ∫ q, TauCeti.fourierAtom y q ∂ν := by
    intro y
    have hmem : (x : ℂ) + (y : ℂ) * Complex.I ∈ verticalStrip a b := by
      rw [mem_verticalStrip_iff]; simpa using hx
    rw [(hM _ hmem).2, complexTwoSidedLaplace_apply]
    have hmeas : AEMeasurable (fun t : ℝ ↦ t / (2 * Real.pi)) M_w :=
      (continuous_id.div_const _).measurable.aemeasurable
    have hint_at : AEStronglyMeasurable (TauCeti.fourierAtom y) ν :=
      (TauCeti.continuous_fourierAtom y).aestronglyMeasurable
    rw [integral_map hmeas hint_at]
    have hw₀_meas : Measurable w₀ :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).subtype_mk _).measurable
    have hwd : (∫ t : ℝ, TauCeti.fourierAtom y (t / (2 * Real.pi)) ∂M_w) =
        ∫ t : ℝ, Real.exp (-x * t) • TauCeti.fourierAtom y (t / (2 * Real.pi)) ∂M := by
      dsimp only [M_w, w]
      rw [integral_withDensity_eq_integral_smul hw₀_meas]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only
      rw [NNReal.smul_def]; rfl
    rw [hwd]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [TauCeti.fourierAtom_apply, real_inner_eq_re_inner ℝ, RCLike.inner_apply, conj_trivial,
      show RCLike.re (y * (t / (2 * Real.pi))) = y * (t / (2 * Real.pi)) from rfl,
      Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      norm_cast; exact mul_ne_zero two_ne_zero Real.pi_ne_zero
    push_cast
    field_simp [hpi]
    ring
  have hpd := TauCeti.continuous_and_isPositiveDefiniteSub_of_integral_fourierAtom_eq ν hrep
  refine ⟨⟨hpd.1, hpd.2.posSemidef⟩, ?_⟩
  exact (TauCeti.bochner_posSemidef (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * Complex.I))).1
    ⟨hpd.1, hpd.2.posSemidef⟩

/-- Along every vertical line $\mathrm{Re}\,s = x$ inside $\Omega_{a, b}$, a co-positive definite
function restricts to a positive semidefinite kernel in the sense of Bochner's theorem. -/
theorem IsCoPositiveDefinite.posSemidef_vertical {F : ℂ → ℂ} {a b : EReal}
    (hF : IsCoPositiveDefinite F a b) {x : ℝ} (hx : a < (x : EReal) ∧ (x : EReal) < b) :
    Matrix.PosSemidef fun u v : ℝ ↦ F ((x : ℂ) + ((u - v : ℝ) : ℂ) * Complex.I) :=
  (hF.existsUnique_bochnerMeasure_vertical hx).1.2

end Papers.arxiv_2604_04162
