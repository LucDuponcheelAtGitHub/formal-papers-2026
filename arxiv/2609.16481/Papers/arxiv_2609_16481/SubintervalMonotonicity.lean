module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia, "Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching",
arXiv:2609.16481 (v2), https://arxiv.org/abs/2609.16481. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_16481.AnnulusSpaces
public import Papers.arxiv_2609_16481.RadialH10Deriv
public import Papers.arxiv_2609_16481.SubintervalGroundState
public import Papers.arxiv_2609_16481.SubintervalSpaces
public import Papers.arxiv_2609_16481.SubintervalWeakCont

import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Strict Subinterval Domain Monotonicity and Shrink-to-Infinity Bounds (`arXiv:2609.16481`)

Strict monotonicity of principal Dirichlet eigenvalues on $(0, b)$ and $(a, b)$ under strict
domain enlargement, cross-comparison between ball and annulus ground eigenvalues, and uniform
divergence to $+\infty$ as $b 	o 0^+$ or $b - a 	o 0^+$ away from zero under standard Lean axioms,
for Zhibo Cheng, Yuchao He, Sunan Wang, and Yonghui Xia, *Finite inverse nodal problems for
singular weighted Sturm--Liouville equations: variational selection and spectral matching*
(`arXiv:2609.16481v2`, `radial_inverse_nodal260916.tex`).

## Main declarations

- **Subinterval extension & Poincaré helpers**: `annulus_extendByZeroL_ae_value`,
  `norm_annulusValL_extendByZeroL`, `annulusRep_extendByZeroL`, `annulus_extendByZeroL_form`,
  `sq_setIntegral_Ioo_abs_le`, `memLp_Ioo_of_radialMeasure`.
- **Strict domain monotonicity**: `radialFirstEig_strictAnti_right`,
  `annulusFirstEig_lt_of_ssubset`, `annulusFirstEig_strictMono_left`,
  `annulusFirstEig_strictAnti_right`, `radialFirstEig_lt_annulusFirstEig`.
- **Shrink-to-`+∞` lower bounds**: `tendsto_radialFirstEig_atTop_nhdsGT_zero`,
  `annulusFirstEig_gt_of_sub_lt`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16481

open Bornology Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

private lemma radialRestrictMeasure_trans {n : ℕ} {b₁ b₂ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hb₁₂ : b₁ ≤ b₂) (hb₂R : b₂ ≤ R) (q : Lp ℝ p (radialMeasure n R)) :
    radialRestrictMeasure hb₁₂ (radialRestrictMeasure hb₂R q) =
      radialRestrictMeasure (hb₁₂.trans hb₂R) q := by
  refine Lp.ext ?_
  filter_upwards [radialRestrictMeasure_ae hb₁₂ (radialRestrictMeasure hb₂R q),
    ae_mono (radialMeasure_le_radialMeasure hb₁₂) (radialRestrictMeasure_ae hb₂R q),
    radialRestrictMeasure_ae (hb₁₂.trans hb₂R) q] with r h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

private lemma radialRestrictLp_to_radialRestrictMeasure {n : ℕ} {a b₁ b₂ R : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (ha : 0 ≤ a) (hb₁₂ : b₁ ≤ b₂) (hb₂R : b₂ ≤ R)
    (q : Lp ℝ p (radialMeasure n R)) :
    radialRestrictLp ha hb₁₂ (radialRestrictMeasure hb₂R q) =
      radialRestrictLp ha (hb₁₂.trans hb₂R) q := by
  refine Lp.ext ?_
  filter_upwards [radialRestrictLp_ae ha hb₁₂ (radialRestrictMeasure hb₂R q),
    ae_mono (radialMeasureOn_le_radialMeasure ha hb₁₂) (radialRestrictMeasure_ae hb₂R q),
    radialRestrictLp_ae ha (hb₁₂.trans hb₂R) q] with r h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

/-- Almost-everywhere value of zero-extension `W1p0.extendByZeroL` on an annulus. -/
theorem annulus_extendByZeroL_ae_value {a₁ a₂ b₁ b₂ : ℝ} (hsub :
    (⟨Ioo a₁ b₁, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a₂ b₂, isOpen_Ioo⟩) (u : AnnulusH10 a₁ b₁) :
    (TauCeti.W1p.value ((TauCeti.W1p0.extendByZeroL hsub u : AnnulusH10 a₂ b₂) :
      TauCeti.W1p volume ⟨Ioo a₂ b₂, isOpen_Ioo⟩ 2) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a₂ b₂)]
      (Ioo a₁ b₁).indicator (TauCeti.W1p.value
        (u : TauCeti.W1p volume ⟨Ioo a₁ b₁, isOpen_Ioo⟩ 2)) := by
  rw [TauCeti.W1p0.value_extendByZeroL]
  exact TauCeti.coeFn_extendByZeroLpₗᵢ ℝ isOpen_Ioo.nullMeasurableSet hsub _

private lemma annulus_extendByZeroL_ae_gradient {a₁ a₂ b₁ b₂ : ℝ} (hsub :
    (⟨Ioo a₁ b₁, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a₂ b₂, isOpen_Ioo⟩) (u : AnnulusH10 a₁ b₁) :
    (TauCeti.W1p.gradient ((TauCeti.W1p0.extendByZeroL hsub u : AnnulusH10 a₂ b₂) :
      TauCeti.W1p volume ⟨Ioo a₂ b₂, isOpen_Ioo⟩ 2) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a₂ b₂)]
      (Ioo a₁ b₁).indicator (TauCeti.W1p.gradient
        (u : TauCeti.W1p volume ⟨Ioo a₁ b₁, isOpen_Ioo⟩ 2)) := by
  rw [TauCeti.W1p0.gradient_extendByZeroL]
  exact TauCeti.coeFn_extendByZeroLpₗᵢ ℝ isOpen_Ioo.nullMeasurableSet hsub _

private lemma setIntegral_indicator_mul_sq {a₁ a₂ b₁ b₂ : ℝ}
    (hsub : Ioo a₁ b₁ ⊆ Ioo a₂ b₂) (w F₁ F₂ : ℝ → ℝ)
    (hF : F₂ =ᵐ[volume.restrict (Ioo a₂ b₂)] (Ioo a₁ b₁).indicator F₁) :
    ∫ r in Ioo a₂ b₂, w r * (F₂ r * F₂ r) = ∫ r in Ioo a₁ b₁, w r * (F₁ r * F₁ r) := by
  have h1 : (fun r ↦ w r * (F₂ r * F₂ r)) =ᵐ[volume.restrict (Ioo a₂ b₂)]
      (Ioo a₁ b₁).indicator (fun r ↦ w r * (F₁ r * F₁ r)) := hF.mono fun r hr ↦ by
    dsimp only; rw [hr]; by_cases h : r ∈ Ioo a₁ b₁
    · simp only [indicator_of_mem h]
    · simp only [indicator_of_notMem h, mul_zero]
  rw [MeasureTheory.integral_congr_ae h1, MeasureTheory.integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub]

/-- `annulusValL` preserves `L²_w` norm under `W1p0.extendByZeroL`. -/
theorem norm_annulusValL_extendByZeroL {n : ℕ} {a₁ a₂ b₁ b₂ : ℝ} (ha₂ : 0 < a₂)
    (ha₂₁ : a₂ ≤ a₁) (hab₁ : a₁ < b₁) (hb₁₂ : b₁ ≤ b₂) (u : AnnulusH10 a₁ b₁) :
    let hsub : (⟨Ioo a₁ b₁, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a₂ b₂, isOpen_Ioo⟩ :=
      Ioo_subset_Ioo ha₂₁ hb₁₂
    ‖annulusValL n a₂ b₂ ha₂ (ha₂₁.trans_lt (hab₁.trans_le hb₁₂))
        (TauCeti.W1p0.extendByZeroL hsub u)‖ =
      ‖annulusValL n a₁ b₁ (ha₂.trans_le ha₂₁) hab₁ u‖ := by
  intro hsub
  have ha₁ : 0 < a₁ := ha₂.trans_le ha₂₁
  have hab₂ : a₂ < b₂ := ha₂₁.trans_lt (hab₁.trans_le hb₁₂)
  obtain ⟨u₂, hu₂⟩ : ∃ u₂ : AnnulusH10 a₂ b₂, u₂ = TauCeti.W1p0.extendByZeroL hsub u := ⟨_, rfl⟩
  have hv_ae := hu₂ ▸ annulus_extendByZeroL_ae_value hsub u
  have hsq : ‖annulusValL n a₂ b₂ ha₂ hab₂ u₂‖ ^ 2 = ‖annulusValL n a₁ b₁ ha₁ hab₁ u‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
      integral_radialMeasureOn ha₂.le, integral_radialMeasureOn ha₁.le]
    have hL : (fun r ↦ r ^ (n - 1) • ‖annulusValL n a₂ b₂ ha₂ hab₂ u₂ r‖ ^ 2) =ᵐ[
        volume.restrict (Ioo a₂ b₂)]
        fun r ↦ r ^ (n - 1) * (TauCeti.W1p.value
          (u₂ : TauCeti.W1p volume ⟨Ioo a₂ b₂, isOpen_Ioo⟩ 2) r *
          TauCeti.W1p.value (u₂ : TauCeti.W1p volume ⟨Ioo a₂ b₂, isOpen_Ioo⟩ 2) r) :=
      (annulusValL_ae_volume (n := n) ha₂ hab₂ u₂).mono fun r hr ↦ by
        dsimp only at hr ⊢; rw [hr, Real.norm_eq_abs, sq_abs, sq, smul_eq_mul]
    have hR : (fun r ↦ r ^ (n - 1) • ‖annulusValL n a₁ b₁ ha₁ hab₁ u r‖ ^ 2) =ᵐ[
        volume.restrict (Ioo a₁ b₁)]
        fun r ↦ r ^ (n - 1) * (TauCeti.W1p.value
          (u : TauCeti.W1p volume ⟨Ioo a₁ b₁, isOpen_Ioo⟩ 2) r *
          TauCeti.W1p.value (u : TauCeti.W1p volume ⟨Ioo a₁ b₁, isOpen_Ioo⟩ 2) r) :=
      (annulusValL_ae_volume (n := n) ha₁ hab₁ u).mono fun r hr ↦ by
        dsimp only at hr ⊢; rw [hr, Real.norm_eq_abs, sq_abs, sq, smul_eq_mul]
    rw [MeasureTheory.integral_congr_ae hL, MeasureTheory.integral_congr_ae hR]
    exact setIntegral_indicator_mul_sq (Ioo_subset_Ioo ha₂₁ hb₁₂) (fun r ↦ r ^ (n - 1)) _ _ hv_ae
  rw [← hu₂]
  nlinarith [norm_nonneg (annulusValL n a₂ b₂ ha₂ hab₂ u₂),
    norm_nonneg (annulusValL n a₁ b₁ ha₁ hab₁ u)]

private lemma annulusDirichletForm_extendByZeroL {n : ℕ} {a₁ a₂ b₁ b₂ : ℝ}
    {ha₂₁ : a₂ ≤ a₁} {hb₁₂ : b₁ ≤ b₂} (u : AnnulusH10 a₁ b₁) :
    let hsub : (⟨Ioo a₁ b₁, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a₂ b₂, isOpen_Ioo⟩ :=
      Ioo_subset_Ioo ha₂₁ hb₁₂
    annulusDirichletForm n a₂ b₂ (TauCeti.W1p0.extendByZeroL hsub u)
        (TauCeti.W1p0.extendByZeroL hsub u) = annulusDirichletForm n a₁ b₁ u u := by
  intro hsub
  obtain ⟨u₂, hu₂⟩ : ∃ u₂ : AnnulusH10 a₂ b₂, u₂ = TauCeti.W1p0.extendByZeroL hsub u := ⟨_, rfl⟩
  have hg_ae := hu₂ ▸ annulus_extendByZeroL_ae_gradient hsub u
  change annulusDirichletForm n a₂ b₂ (TauCeti.W1p0.extendByZeroL hsub u)
    (TauCeti.W1p0.extendByZeroL hsub u) = _
  rw [← hu₂, annulusDirichletForm_apply, annulusDirichletForm_apply]
  have hL : (fun r ↦ TauCeti.W1p.gradient
        (u₂ : TauCeti.W1p volume ⟨Ioo a₂ b₂, isOpen_Ioo⟩ 2) r *
        TauCeti.W1p.gradient (u₂ : TauCeti.W1p volume ⟨Ioo a₂ b₂, isOpen_Ioo⟩ 2) r *
        radialWeight n r) =ᵐ[volume.restrict (Ioo a₂ b₂)] fun r ↦ radialWeight n r *
        (TauCeti.W1p.gradient (u₂ : TauCeti.W1p volume ⟨Ioo a₂ b₂, isOpen_Ioo⟩ 2) r *
          TauCeti.W1p.gradient (u₂ : TauCeti.W1p volume ⟨Ioo a₂ b₂, isOpen_Ioo⟩ 2) r) :=
    ae_of_all _ fun _ ↦ mul_comm _ _
  have hR : (fun r ↦ TauCeti.W1p.gradient
        (u : TauCeti.W1p volume ⟨Ioo a₁ b₁, isOpen_Ioo⟩ 2) r *
        TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo a₁ b₁, isOpen_Ioo⟩ 2) r *
        radialWeight n r) =ᵐ[volume.restrict (Ioo a₁ b₁)] fun r ↦ radialWeight n r *
        (TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo a₁ b₁, isOpen_Ioo⟩ 2) r *
          TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo a₁ b₁, isOpen_Ioo⟩ 2) r) :=
    ae_of_all _ fun _ ↦ mul_comm _ _
  rw [MeasureTheory.integral_congr_ae hL, MeasureTheory.integral_congr_ae hR]
  exact setIntegral_indicator_mul_sq (Ioo_subset_Ioo ha₂₁ hb₁₂) (radialWeight n) _ _ hg_ae

/-- Continuity-representative extension formula under `W1p0.extendByZeroL`. -/
theorem annulusRep_extendByZeroL {a₁ a₂ b₁ b₂ : ℝ} (ha₂₁ : a₂ ≤ a₁) (hab₁ : a₁ < b₁)
    (hb₁₂ : b₁ ≤ b₂) (u : AnnulusH10 a₁ b₁) (r : ℝ) :
    let hsub : (⟨Ioo a₁ b₁, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a₂ b₂, isOpen_Ioo⟩ :=
      Ioo_subset_Ioo ha₂₁ hb₁₂
    annulusRep (ha₂₁.trans_lt (hab₁.trans_le hb₁₂)) (TauCeti.W1p0.extendByZeroL hsub u) r =
      annulusRep hab₁ u r := by
  intro hsub
  have hab₂ : a₂ < b₂ := ha₂₁.trans_lt (hab₁.trans_le hb₁₂)
  obtain ⟨u₂, hu₂⟩ : ∃ u₂ : AnnulusH10 a₂ b₂, u₂ = TauCeti.W1p0.extendByZeroL hsub u := ⟨_, rfl⟩
  have hv_ae := hu₂ ▸ annulus_extendByZeroL_ae_value hsub u
  rw [← hu₂]
  by_cases hr : r ∈ Icc a₂ b₂
  · have hae_rep : annulusRep hab₂ u₂ =ᵐ[volume.restrict (Ioo a₂ b₂)] annulusRep hab₁ u := by
      have h1 : (Ioo a₁ b₁).indicator (TauCeti.W1p.value
          (u : TauCeti.W1p volume ⟨Ioo a₁ b₁, isOpen_Ioo⟩ 2) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo a₂ b₂)] annulusRep hab₁ u := by
        have hsub' : ∀ᵐ r ∂(volume.restrict (Ioo a₂ b₂)),
            r ∈ Ioo a₁ b₁ → annulusRep hab₁ u r = TauCeti.W1p.value
              (u : TauCeti.W1p volume ⟨Ioo a₁ b₁, isOpen_Ioo⟩ 2) r :=
          ae_mono Measure.restrict_le_self ((ae_restrict_iff' measurableSet_Ioo).mp
            (annulusRep_ae_volume hab₁ u))
        filter_upwards [hsub'] with s hs
        by_cases hs1 : s ∈ Ioo a₁ b₁
        · rw [indicator_of_mem hs1, hs hs1]
        · rw [indicator_of_notMem hs1]
          rcases le_or_gt s a₁ with hsa | hsa
          · exact (annulusRep_eq_zero_of_le hab₁ u hsa).symm
          · exact (annulusRep_eq_zero_of_ge hab₁ u (le_of_not_gt fun h ↦ hs1 ⟨hsa, h⟩)).symm
      exact (annulusRep_ae_volume hab₂ u₂).trans (hv_ae.trans h1)
    exact ((Measure.eqOn_open_of_ae_eq hae_rep isOpen_Ioo
      (continuous_annulusRep hab₂ u₂).continuousOn
      (continuous_annulusRep hab₁ u).continuousOn).of_subset_closure
      (continuous_annulusRep hab₂ u₂).continuousOn
      (continuous_annulusRep hab₁ u).continuousOn Ioo_subset_Icc_self
      (closure_Ioo hab₂.ne).ge) hr
  · rcases not_and_or.mp hr with hr_lt | hr_gt
    · have hle : r ≤ a₂ := le_of_lt (not_le.mp hr_lt)
      rw [annulusRep_eq_zero_of_le hab₂ u₂ hle, annulusRep_eq_zero_of_le hab₁ u (hle.trans ha₂₁)]
    · have hge : b₂ ≤ r := le_of_lt (not_le.mp hr_gt)
      rw [annulusRep_eq_zero_of_ge hab₂ u₂ hge, annulusRep_eq_zero_of_ge hab₁ u (hb₁₂.trans hge)]

private lemma annulus_extendByZeroL_pot {n : ℕ} {a₁ a₂ b₁ b₂ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₂₁ : a₂ ≤ a₁) (hab₁ : a₁ < b₁) (hb₁₂ : b₁ ≤ b₂)
    (hab₂ : a₂ < b₂) (hb₁R : b₁ ≤ R) (hb₂R : b₂ ≤ R)
    (q : Lp ℝ p (radialMeasure n R)) (u : AnnulusH10 a₁ b₁) (u₂ : AnnulusH10 a₂ b₂)
    (hu₂ : u₂ = TauCeti.W1p0.extendByZeroL (Ioo_subset_Ioo ha₂₁ hb₁₂ :
      (⟨Ioo a₁ b₁, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a₂ b₂, isOpen_Ioo⟩) u) :
    annulusPotentialForm ha₂ hab₂ (radialRestrictLp ha₂.le hb₂R q) u₂ u₂ =
      annulusPotentialForm ha₁ hab₁ (radialRestrictLp ha₁.le hb₁R q) u u := by
  let hsub : (⟨Ioo a₁ b₁, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a₂ b₂, isOpen_Ioo⟩ :=
    Ioo_subset_Ioo ha₂₁ hb₁₂
  have hv_ae : (TauCeti.W1p.value (u₂ : TauCeti.W1p volume ⟨Ioo a₂ b₂, isOpen_Ioo⟩ 2) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo a₂ b₂)]
      (Ioo a₁ b₁).indicator (TauCeti.W1p.value
        (u : TauCeti.W1p volume ⟨Ioo a₁ b₁, isOpen_Ioo⟩ 2)) :=
    hu₂ ▸ annulus_extendByZeroL_ae_value hsub u
  have hq2 := (Measure.absolutelyContinuous_of_le_smul
    (volume_le_smul_radialMeasureOn (n := n) (b := b₂) ha₂)).ae_eq
    (radialRestrictLp_ae ha₂.le hb₂R q)
  have hq1 := (Measure.absolutelyContinuous_of_le_smul
    (volume_le_smul_radialMeasureOn (n := n) (b := b₁) ha₁)).ae_eq
    (radialRestrictLp_ae ha₁.le hb₁R q)
  rw [annulusPotentialForm_apply, annulusPotentialForm_apply,
    integral_radialMeasureOn ha₂.le, integral_radialMeasureOn ha₁.le]
  have hL : ∫ r in Ioo a₂ b₂, r ^ (n - 1) • (radialRestrictLp ha₂.le hb₂R q r *
      (annulusValL n a₂ b₂ ha₂ hab₂ u₂ r * annulusValL n a₂ b₂ ha₂ hab₂ u₂ r)) =
      ∫ r in Ioo a₁ b₁, r ^ (n - 1) * q r * (TauCeti.W1p.value
        (u : TauCeti.W1p volume ⟨Ioo a₁ b₁, isOpen_Ioo⟩ 2) r *
        TauCeti.W1p.value (u : TauCeti.W1p volume ⟨Ioo a₁ b₁, isOpen_Ioo⟩ 2) r) := by
    have hae : (fun r ↦ r ^ (n - 1) • (radialRestrictLp ha₂.le hb₂R q r *
        (annulusValL n a₂ b₂ ha₂ hab₂ u₂ r * annulusValL n a₂ b₂ ha₂ hab₂ u₂ r))) =ᵐ[
        volume.restrict (Ioo a₂ b₂)]
        (Ioo a₁ b₁).indicator (fun r ↦ r ^ (n - 1) * q r * (TauCeti.W1p.value
          (u : TauCeti.W1p volume ⟨Ioo a₁ b₁, isOpen_Ioo⟩ 2) r *
          TauCeti.W1p.value (u : TauCeti.W1p volume ⟨Ioo a₁ b₁, isOpen_Ioo⟩ 2) r)) := by
      filter_upwards [hq2, annulusValL_ae_volume (n := n) ha₂ hab₂ u₂, hv_ae] with r hrq hru hv
      rw [hrq, hru, hv, smul_eq_mul]
      by_cases hr1 : r ∈ Ioo a₁ b₁
      · simp only [indicator_of_mem hr1]; ring
      · simp only [indicator_of_notMem hr1, mul_zero]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Ioo ha₂₁ hb₁₂)]
  have hR : ∫ r in Ioo a₁ b₁, r ^ (n - 1) • (radialRestrictLp ha₁.le hb₁R q r *
      (annulusValL n a₁ b₁ ha₁ hab₁ u r * annulusValL n a₁ b₁ ha₁ hab₁ u r)) =
      ∫ r in Ioo a₁ b₁, r ^ (n - 1) * q r * (TauCeti.W1p.value
        (u : TauCeti.W1p volume ⟨Ioo a₁ b₁, isOpen_Ioo⟩ 2) r *
        TauCeti.W1p.value (u : TauCeti.W1p volume ⟨Ioo a₁ b₁, isOpen_Ioo⟩ 2) r) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hq1, annulusValL_ae_volume (n := n) ha₁ hab₁ u] with r hrq hru
    rw [hrq, hru, smul_eq_mul]; ring
  exact hL.trans hR.symm

/-- Quadratic form invariance under `W1p0.extendByZeroL` on annuli. -/
theorem annulus_extendByZeroL_form {n : ℕ} {a₁ a₂ b₁ b₂ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₂₁ : a₂ ≤ a₁) (hab₁ : a₁ < b₁) (hb₁₂ : b₁ ≤ b₂)
    (hab₂ : a₂ < b₂) (hb₁R : b₁ ≤ R) (hb₂R : b₂ ≤ R)
    (q : Lp ℝ p (radialMeasure n R)) (u : AnnulusH10 a₁ b₁) (u₂ : AnnulusH10 a₂ b₂)
    (hu₂ : u₂ = TauCeti.W1p0.extendByZeroL (Ioo_subset_Ioo ha₂₁ hb₁₂ :
      (⟨Ioo a₁ b₁, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a₂ b₂, isOpen_Ioo⟩) u) :
    annulusForm ha₂ hab₂ (radialRestrictLp ha₂.le hb₂R q) u₂ u₂ =
      annulusForm ha₁ hab₁ (radialRestrictLp ha₁.le hb₁R q) u u := by
  have hdir : annulusDirichletForm n a₂ b₂ u₂ u₂ = annulusDirichletForm n a₁ b₁ u u := by
    rw [hu₂]
    exact annulusDirichletForm_extendByZeroL (n := n) (ha₂₁ := ha₂₁) (hb₁₂ := hb₁₂) u
  have hpot := annulus_extendByZeroL_pot ha₁ ha₂ ha₂₁ hab₁ hb₁₂ hab₂ hb₁R hb₂R q u u₂ hu₂
  rw [annulusPotentialForm_apply, annulusPotentialForm_apply] at hpot
  rw [annulusForm_apply, annulusForm_apply]
  exact congrArg₂ (· + ·) hdir hpot

/-- Cauchy--Schwarz bound on `(∫_{Ioo a b} |g|)^2` in terms of `∫_{Ioo a b} g^2`. -/
theorem sq_setIntegral_Ioo_abs_le {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioo a b))) :
    (∫ s in Ioo a b, |g s|) ^ 2 ≤ (b - a) * ∫ s in Ioo a b, g s ^ 2 := by
  let gk : Lp ℝ 2 (volume.restrict (Ioo a b)) := hg.toLp g
  let _ : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  have hcs := Lp.integral_norm_le_mul_norm gk
  have heq1 : ∫ s in Ioo a b, ‖gk s‖ = ∫ s in Ioo a b, |g s| :=
    MeasureTheory.integral_congr_ae (hg.coeFn_toLp.mono fun _ hs ↦ by
      dsimp only [gk]; rw [hs, Real.norm_eq_abs])
  have hmeas : (volume.restrict (Ioo a b) Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal =
      Real.sqrt (b - a) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_ofNat,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), Real.sqrt_eq_rpow]
  have hsq : ‖gk‖ ^ 2 = ∫ s in Ioo a b, g s ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact MeasureTheory.integral_congr_ae (hg.coeFn_toLp.mono fun _ hs ↦ by
      dsimp only [gk]; rw [hs, Real.norm_eq_abs, sq_abs])
  rw [heq1, hmeas] at hcs
  calc (∫ s in Ioo a b, |g s|) ^ 2 ≤ (Real.sqrt (b - a) * ‖gk‖) ^ 2 :=
        pow_le_pow_left₀ (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _) hcs 2
    _ = (b - a) * ∫ s in Ioo a b, g s ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab), hsq]

/-- A function in `L²(radialMeasure n R)` lies in `L²(Ioo a b)` for `0 < a` and `b ≤ R`. -/
theorem memLp_Ioo_of_radialMeasure {n : ℕ} {a b R : ℝ} (ha : 0 < a) (hbR : b ≤ R)
    (f : Lp ℝ 2 (radialMeasure n R)) : MemLp (f : ℝ → ℝ) 2 (volume.restrict (Ioo a b)) := by
  have hsm : AEStronglyMeasurable (f : ℝ → ℝ) (volume.restrict (Ioo a b)) := by
    obtain ⟨g, hg_sm, hg_ae⟩ := Lp.aestronglyMeasurable f
    refine ⟨g, hg_sm, (ae_restrict_iff' measurableSet_Ioo).mpr ?_⟩
    filter_upwards [ae_radialMeasure_iff.mp hg_ae] with r hr hrab
    exact hr ⟨ha.trans hrab.1, hrab.2.trans_le hbR⟩
  rw [memLp_two_iff_integrable_sq hsm]
  have hsq : IntegrableOn (fun r ↦ r ^ (n - 1) * (f r) ^ 2) (Ioo 0 R) := by
    simpa [smul_eq_mul, Real.norm_eq_abs, sq_abs] using
      (integrable_radialMeasureOn_iff (n := n) (a := 0) (b := R) le_rfl).mp
        (Lp.memLp f).integrable_sq
  have hap : 0 < a ^ (n - 1) := pow_pos ha _
  refine ((hsq.mono_set (Ioo_subset_Ioo ha.le hbR)).const_mul (a ^ (n - 1))⁻¹).mono' (hsm.pow 2)
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_le_mul_iff_right₀ hap, ← mul_assoc,
    mul_inv_cancel₀ hap.ne', one_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hr.1.le _) (sq_nonneg _)


/-- **Strict domain anti-monotonicity on `(0, b)`**: expanding `(0, b₁)` to `(0, b₂)` strictly
decreases `λ_L(q; b)`. -/
theorem radialFirstEig_strictAnti_right {n : ℕ} {b₁ b₂ R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hb₁ : 0 < b₁) (hb₁₂ : b₁ < b₂) (hb₂R : b₂ ≤ R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    radialFirstEig hn (hb₁.trans hb₁₂) hp hpn (radialRestrictMeasure hb₂R q) <
      radialFirstEig hn hb₁ hp hpn (radialRestrictMeasure (hb₁₂.le.trans hb₂R) q) := by
  intro _
  let hb₂ : 0 < b₂ := hb₁.trans hb₁₂
  let q₁ := radialRestrictMeasure (hb₁₂.le.trans hb₂R) q
  let q₂ := radialRestrictMeasure hb₂R q
  let u₁ := ballGroundState hn hb₁ hp hpn q₁
  let u₂ : RadialH10 n b₂ := ballExtendL (by omega) hb₁₂.le u₁
  have hnorm₂ : ‖radialValL n b₂ (by omega) u₂‖ = 1 :=
    (norm_radialValL_ballExtendL (by omega) hb₁₂.le u₁).trans
      (norm_radialValL_ballGroundState hn hb₁ hp hpn q₁)
  have hu₂_ne : u₂ ≠ 0 := fun h ↦ by simp [h] at hnorm₂
  have hform₂ : radialForm hn hb₂ hp hpn q₂ u₂ u₂ = radialFirstEig hn hb₁ hp hpn q₁ := by
    rw [show u₂ = ballExtendL (by omega) hb₁₂.le u₁ from rfl,
      radialForm_ballExtendL hn hb₁ hb₁₂.le hp hpn q₂ u₁ u₁,
      radialRestrictMeasure_trans hb₁₂.le hb₂R q]
    have h := radialForm_ballGroundState hn hb₁ hp hpn q₁ u₁
    rwa [real_inner_self_eq_norm_sq, norm_radialValL_ballGroundState hn hb₁ hp hpn q₁,
      one_pow, mul_one] at h
  have hle : radialFirstEig hn hb₂ hp hpn q₂ ≤ radialFirstEig hn hb₁ hp hpn q₁ := by
    have h := radialFirstEig_mul_norm_radialValL_sq_le hn hb₂ hp hpn q₂ u₂
    rwa [hnorm₂, one_pow, mul_one, hform₂] at h
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have heig := eq_mul_inner_of_rayleigh_eq (radialForm_symm hn hb₂ hp hpn q₂)
    (radialFirstEig_mul_norm_radialValL_sq_le hn hb₂ hp hpn q₂)
    (by rw [hform₂, ← heq, hnorm₂, one_pow, mul_one])
  have hmid : (b₁ + b₂) / 2 ∈ Ioo 0 b₂ := ⟨by linarith, by linarith⟩
  have hzero : radialRep n b₂ (by omega) u₂ ((b₁ + b₂) / 2) = 0 := by
    rw [show u₂ = ballExtendL (by omega) hb₁₂.le u₁ from rfl,
      radialRep_ballExtendL (by omega) hb₁ hb₁₂.le u₁]
    exact radialRep_of_notMem _ fun h ↦ by linarith [h.2]
  rcases ball_firstEig_strict_sign hn hb₂ hp hpn q₂ hu₂_ne heig with hpos | hneg
  · exact (hpos _ hmid).ne' hzero
  · exact (hneg _ hmid).ne hzero

private lemma annulusFirstEig_le_of_subset {n : ℕ} {a₁ a₂ b₁ b₂ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha₂ : 0 < a₂) (ha₂₁ : a₂ ≤ a₁) (hab₁ : a₁ < b₁) (hb₁₂ : b₁ ≤ b₂) (hb₂R : b₂ ≤ R)
    (q : Lp ℝ p (radialMeasure n R)) :
    annulusFirstEig ha₂ (ha₂₁.trans_lt (hab₁.trans_le hb₁₂)) (radialRestrictLp ha₂.le hb₂R q) ≤
      annulusFirstEig (ha₂.trans_le ha₂₁) hab₁
        (radialRestrictLp (ha₂.trans_le ha₂₁).le (hb₁₂.trans hb₂R) q) := by
  have ha₁ : 0 < a₁ := ha₂.trans_le ha₂₁
  have hab₂ : a₂ < b₂ := ha₂₁.trans_lt (hab₁.trans_le hb₁₂)
  set q₁ := radialRestrictLp ha₁.le (hb₁₂.trans hb₂R) q
  set q₂ := radialRestrictLp ha₂.le hb₂R q
  set u₁ := annulusGroundState ha₁ hab₁ q₁
  set u₂ : AnnulusH10 a₂ b₂ := TauCeti.W1p0.extendByZeroL (Ioo_subset_Ioo ha₂₁ hb₁₂ :
    (⟨Ioo a₁ b₁, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a₂ b₂, isOpen_Ioo⟩) u₁
  have hnorm₂ : ‖annulusValL n a₂ b₂ ha₂ hab₂ u₂‖ = 1 :=
    (norm_annulusValL_extendByZeroL ha₂ ha₂₁ hab₁ hb₁₂ u₁).trans
      (norm_annulusValL_annulusGroundState ha₁ hab₁ q₁)
  have hform₂ : annulusForm ha₂ hab₂ q₂ u₂ u₂ = annulusFirstEig ha₁ hab₁ q₁ := by
    rw [show q₂ = radialRestrictLp ha₂.le hb₂R q from rfl,
      show q₁ = radialRestrictLp ha₁.le (hb₁₂.trans hb₂R) q from rfl]
    rw [annulus_extendByZeroL_form ha₁ ha₂ ha₂₁ hab₁ hb₁₂ hab₂ (hb₁₂.trans hb₂R) hb₂R q u₁ u₂ rfl]
    have h := annulusForm_annulusGroundState ha₁ hab₁ q₁ u₁
    rwa [real_inner_self_eq_norm_sq, norm_annulusValL_annulusGroundState ha₁ hab₁ q₁,
      one_pow, mul_one] at h
  have hray := annulusFirstEig_mul_norm_annulusValL_sq_le ha₂ hab₂ q₂ u₂
  rwa [hnorm₂, one_pow, mul_one, hform₂] at hray

/-- **Strict domain monotonicity on annuli**: enlarging `(a₁, b₁)` strictly to `(a₂, b₂)` strictly
decreases `λ(q; a, b)`. -/
theorem annulusFirstEig_lt_of_ssubset {n : ℕ} {a₁ a₂ b₁ b₂ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha₂ : 0 < a₂) (ha₂₁ : a₂ ≤ a₁) (hab₁ : a₁ < b₁) (hb₁₂ : b₁ ≤ b₂) (hb₂R : b₂ ≤ R)
    (hstrict : a₂ < a₁ ∨ b₁ < b₂) (q : Lp ℝ p (radialMeasure n R)) :
    annulusFirstEig ha₂ (ha₂₁.trans_lt (hab₁.trans_le hb₁₂)) (radialRestrictLp ha₂.le hb₂R q) <
      annulusFirstEig (ha₂.trans_le ha₂₁) hab₁
        (radialRestrictLp (ha₂.trans_le ha₂₁).le (hb₁₂.trans hb₂R) q) := by
  have ha₁ : 0 < a₁ := ha₂.trans_le ha₂₁
  have hab₂ : a₂ < b₂ := ha₂₁.trans_lt (hab₁.trans_le hb₁₂)
  set q₁ := radialRestrictLp ha₁.le (hb₁₂.trans hb₂R) q
  set q₂ := radialRestrictLp ha₂.le hb₂R q
  set u₁ := annulusGroundState ha₁ hab₁ q₁
  set u₂ : AnnulusH10 a₂ b₂ := TauCeti.W1p0.extendByZeroL (Ioo_subset_Ioo ha₂₁ hb₁₂ :
    (⟨Ioo a₁ b₁, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a₂ b₂, isOpen_Ioo⟩) u₁
  have hrep : ∀ r, annulusRep hab₂ u₂ r = annulusRep hab₁ u₁ r :=
    annulusRep_extendByZeroL ha₂₁ hab₁ hb₁₂ u₁
  have hnorm₂ : ‖annulusValL n a₂ b₂ ha₂ hab₂ u₂‖ = 1 :=
    (norm_annulusValL_extendByZeroL ha₂ ha₂₁ hab₁ hb₁₂ u₁).trans
      (norm_annulusValL_annulusGroundState ha₁ hab₁ q₁)
  have hu₂_ne : u₂ ≠ 0 := fun h ↦ by simp [h] at hnorm₂
  have hform₂ : annulusForm ha₂ hab₂ q₂ u₂ u₂ = annulusFirstEig ha₁ hab₁ q₁ := by
    rw [show q₂ = radialRestrictLp ha₂.le hb₂R q from rfl,
      show q₁ = radialRestrictLp ha₁.le (hb₁₂.trans hb₂R) q from rfl]
    rw [annulus_extendByZeroL_form ha₁ ha₂ ha₂₁ hab₁ hb₁₂ hab₂ (hb₁₂.trans hb₂R) hb₂R q u₁ u₂ rfl]
    have h := annulusForm_annulusGroundState ha₁ hab₁ q₁ u₁
    rwa [real_inner_self_eq_norm_sq, norm_annulusValL_annulusGroundState ha₁ hab₁ q₁,
      one_pow, mul_one] at h
  refine lt_of_le_of_ne (annulusFirstEig_le_of_subset ha₂ ha₂₁ hab₁ hb₁₂ hb₂R q) fun heq ↦ ?_
  have heig : ∀ v : AnnulusH10 a₂ b₂, annulusForm ha₂ hab₂ q₂ u₂ v =
      annulusFirstEig ha₂ hab₂ q₂ *
        ⟪annulusValL n a₂ b₂ ha₂ hab₂ u₂, annulusValL n a₂ b₂ ha₂ hab₂ v⟫_ℝ :=
    eq_mul_inner_of_rayleigh_eq (annulusForm_symm ha₂ hab₂ q₂)
      (annulusFirstEig_mul_norm_annulusValL_sq_le ha₂ hab₂ q₂)
      (by rw [hform₂, ← heq, hnorm₂, one_pow, mul_one])
  have hcontra : ∀ {r₀ : ℝ}, r₀ ∈ Icc a₂ b₂ →
      (annulusRep hab₂ u₂ =ᶠ[𝓝 r₀] fun _ ↦ (0 : ℝ)) → False := fun {r₀} hr₀ hev ↦ by
    have hd0 : annulusEigDerivRep hab₂ u₂ r₀ = 0 := by
      have h1 := (annulus_eigfun_regularity ha₂ hab₂ q₂ heig).2.2.1 r₀ hr₀
      have h2 := ((hasDerivAt_const r₀ (0 : ℝ)).congr_of_eventuallyEq hev).hasDerivWithinAt
        (s := Icc a₂ b₂)
      exact (h1.derivWithin (uniqueDiffOn_Icc hab₂ r₀ hr₀)).symm.trans
        (h2.derivWithin (uniqueDiffOn_Icc hab₂ r₀ hr₀))
    exact annulusEigDerivRep_ne_zero_of_eq_zero ha₂ hab₂ q₂ hu₂_ne heig hr₀ hev.eq_of_nhds hd0
  rcases hstrict with ha_lt | hb_lt
  · exact hcontra (r₀ := (a₂ + a₁) / 2) ⟨by linarith, by linarith [hab₁.le, hb₁₂]⟩
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds (a := a₂) (b := a₁) (by linarith) (by linarith))
        fun s hs ↦ (hrep s).trans (annulusRep_eq_zero_of_le hab₁ u₁ hs.2.le))
  · exact hcontra (r₀ := (b₁ + b₂) / 2) ⟨by linarith [ha₂₁, hab₁.le], by linarith⟩
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds (a := b₁) (b := b₂) (by linarith) (by linarith))
        fun s hs ↦ (hrep s).trans (annulusRep_eq_zero_of_ge hab₁ u₁ hs.1.le))

/-- Moving the left endpoint inward strictly increases `annulusFirstEig`. -/
theorem annulusFirstEig_strictMono_left {n : ℕ} {a₁ a₂ b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) (ha₂b : a₂ < b) (hbR : b ≤ R)
    (q : Lp ℝ p (radialMeasure n R)) :
    annulusFirstEig ha₁ (ha₁₂.trans ha₂b) (radialRestrictLp ha₁.le hbR q) <
      annulusFirstEig (ha₁.trans ha₁₂) ha₂b (radialRestrictLp (ha₁.trans ha₁₂).le hbR q) :=
  annulusFirstEig_lt_of_ssubset ha₁ ha₁₂.le ha₂b le_rfl hbR (Or.inl ha₁₂) q

/-- Moving the right endpoint outward strictly decreases `annulusFirstEig`. -/
theorem annulusFirstEig_strictAnti_right {n : ℕ} {a b₁ b₂ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : 0 < a) (hab₁ : a < b₁) (hb₁₂ : b₁ < b₂) (hb₂R : b₂ ≤ R)
    (q : Lp ℝ p (radialMeasure n R)) :
    annulusFirstEig ha (hab₁.trans hb₁₂) (radialRestrictLp ha.le hb₂R q) <
      annulusFirstEig ha hab₁ (radialRestrictLp ha.le (hb₁₂.le.trans hb₂R) q) :=
  annulusFirstEig_lt_of_ssubset ha le_rfl hab₁ hb₁₂.le hb₂R (Or.inr hb₁₂) q

/-- **Ball-vs-annulus eigenvalue comparison**: `λ_L(q; b₂) < λ(q; a, b₁)` whenever
`0 < a < b₁ ≤ b₂ ≤ R`. -/
theorem radialFirstEig_lt_annulusFirstEig {n : ℕ} {a b₁ b₂ R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (ha : 0 < a) (hab₁ : a < b₁) (hb₁₂ : b₁ ≤ b₂) (hb₂R : b₂ ≤ R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    radialFirstEig hn (ha.trans (hab₁.trans_le hb₁₂)) hp hpn (radialRestrictMeasure hb₂R q) <
      annulusFirstEig ha hab₁ (radialRestrictLp ha.le (hb₁₂.trans hb₂R) q) := by
  intro _
  have hb₂ : 0 < b₂ := ha.trans (hab₁.trans_le hb₁₂)
  let q₁ := radialRestrictLp ha.le (hb₁₂.trans hb₂R) q
  let q₂ := radialRestrictMeasure hb₂R q
  let u₁ := annulusGroundState ha hab₁ q₁
  let u₂ : RadialH10 n b₂ := annulusExtendL (by omega) ha hab₁ hb₁₂ u₁
  have hnorm₂ : ‖radialValL n b₂ (by omega) u₂‖ = 1 :=
    (norm_radialValL_annulusExtendL (by omega) ha hab₁ hb₁₂ u₁).trans
      (norm_annulusValL_annulusGroundState ha hab₁ q₁)
  have hu₂_ne : u₂ ≠ 0 := fun h ↦ by simp [h] at hnorm₂
  have hform₂ : radialForm hn hb₂ hp hpn q₂ u₂ u₂ = annulusFirstEig ha hab₁ q₁ := by
    rw [show u₂ = annulusExtendL (by omega) ha hab₁ hb₁₂ u₁ from rfl,
      radialForm_annulusExtendL hn ha hab₁ hb₁₂ hp hpn q₂ u₁ u₁,
      radialRestrictLp_to_radialRestrictMeasure ha.le hb₁₂ hb₂R q]
    have h := annulusForm_annulusGroundState ha hab₁ q₁ u₁
    rwa [real_inner_self_eq_norm_sq, norm_annulusValL_annulusGroundState ha hab₁ q₁,
      one_pow, mul_one] at h
  have hle : radialFirstEig hn hb₂ hp hpn q₂ ≤ annulusFirstEig ha hab₁ q₁ := by
    have h := radialFirstEig_mul_norm_radialValL_sq_le hn hb₂ hp hpn q₂ u₂
    rwa [hnorm₂, one_pow, mul_one, hform₂] at h
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have heig := eq_mul_inner_of_rayleigh_eq (radialForm_symm hn hb₂ hp hpn q₂)
    (radialFirstEig_mul_norm_radialValL_sq_le hn hb₂ hp hpn q₂)
    (by rw [hform₂, ← heq, hnorm₂, one_pow, mul_one])
  have hzero : radialRep n b₂ (by omega) u₂ (a / 2) = 0 := by
    rw [show u₂ = annulusExtendL (by omega) ha hab₁ hb₁₂ u₁ from rfl,
      radialRep_annulusExtendL (by omega) ha hab₁ hb₁₂ u₁]
    exact annulusRep_eq_zero_of_le hab₁ u₁ (half_lt_self ha).le
  rcases ball_firstEig_strict_sign hn hb₂ hp hpn q₂ hu₂_ne heig with hpos | hneg
  · exact (hpos _ ⟨half_pos ha, by linarith [hab₁]⟩).ne' hzero
  · exact (hneg _ ⟨half_pos ha, by linarith [hab₁]⟩).ne hzero

private lemma norm_sq_radialValL_le_mul_radialDirichletForm {n : ℕ} (hn : 1 ≤ n) (b : ℝ)
    (u : RadialH10 n b) :
    ‖radialValL n b hn u‖ ^ 2 ≤ (2 * b) ^ 2 * radialDirichletForm n b u u := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hpoin := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball (n := m) (c := 0)
    (R := b) (p := 2) (fun _ hx ↦ hx) (u : TauCeti.W1p0 volume (radialBall (m + 1) b) 2).2
  rw [norm_value_eq_sqrt_sphereArea_mul_norm_radialValL (hn := hn) u,
    ← radialGradL_apply u] at hpoin
  have hsq := pow_le_pow_left₀ (by positivity) hpoin 2
  rw [mul_pow, Real.sq_sqrt (sphereArea_nonneg _), mul_pow,
    norm_grad_sq_eq_sphereArea_mul_radialDirichletForm hn u] at hsq
  exact le_of_mul_le_mul_left (by nlinarith [sphereArea_pos hn]) (sphereArea_pos hn)

private lemma radialFirstEig_gt_of_small {n : ℕ} {b R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hb : 0 < b) (hbR : b ≤ R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) {Λ C_form T : ℝ}
    (hC_eq : C_form = radialFormBoundConst n R p (1 / 2) ‖q‖)
    (hT_eq : T = max Λ 0 + C_form + 1) (hT : 0 < T)
    (hb_lt : b < (Real.sqrt (8 * T))⁻¹) :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    Λ < radialFirstEig hn hb hp hpn (radialRestrictMeasure hbR q) := by
  intro _
  have hR : 0 < R := hb.trans_le hbR
  obtain ⟨qb, hqb⟩ : ∃ qb, qb = radialRestrictMeasure hbR q := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = ballGroundState hn hb hp hpn qb := ⟨_, rfl⟩
  have hu_norm : ‖radialValL n b (by omega) u‖ = 1 :=
    hu ▸ norm_radialValL_ballGroundState hn hb hp hpn qb
  have hdir_lb : 1 ≤ (2 * b) ^ 2 * radialDirichletForm n b u u := by
    have h1 := norm_sq_radialValL_le_mul_radialDirichletForm (by omega) b u
    rwa [hu_norm, one_pow] at h1
  have hb_sq : 8 * b ^ 2 < T⁻¹ := by
    calc 8 * b ^ 2 < 8 * ((Real.sqrt (8 * T))⁻¹) ^ 2 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hb_lt hb.le two_ne_zero) (by norm_num)
      _ = T⁻¹ := by rw [inv_pow, Real.sq_sqrt (by positivity)]; field_simp
  have hdir_gt : 2 * T < radialDirichletForm n b u u := by
    have hb2_pos : 0 < 4 * b ^ 2 := by positivity
    have h4b : 4 * b ^ 2 < (2 * T)⁻¹ := by
      have : (2 * T)⁻¹ = T⁻¹ / 2 := by field_simp
      linarith
    calc 2 * T < (4 * b ^ 2)⁻¹ := (lt_inv_comm₀ (by positivity) hb2_pos).mpr h4b
      _ ≤ radialDirichletForm n b u u :=
          (inv_le_iff_one_le_mul₀' hb2_pos).mpr (by linarith [show (2 * b) ^ 2 = 4 * b ^ 2 by ring])
  obtain ⟨U, hU⟩ : ∃ U : RadialH10 n R, U = ballExtendL (by omega) hbR u := ⟨_, rfl⟩
  have hlow := radialForm_lower_bound hn hR hp hpn (le_refl ‖q‖) U
  have hU_norm : ‖radialValL n R (by omega) U‖ = 1 :=
    hU ▸ (norm_radialValL_ballExtendL (by omega) hbR u).trans hu_norm
  have hU_dir : radialDirichletForm n R U U = radialDirichletForm n b u u :=
    hU ▸ radialDirichletForm_ballExtendL (by omega) hbR u u
  have hU_form : radialForm hn hR hp hpn q U U = radialFirstEig hn hb hp hpn qb := by
    rw [hU, radialForm_ballExtendL hn hb hbR hp hpn q u u, ← hqb, hu]
    have h := radialForm_ballGroundState hn hb hp hpn qb (ballGroundState hn hb hp hpn qb)
    rwa [real_inner_self_eq_norm_sq, norm_radialValL_ballGroundState hn hb hp hpn qb,
      one_pow, mul_one] at h
  rw [hU_form, hU_dir, hU_norm, one_pow, mul_one, ← hC_eq] at hlow
  rw [← hqb]; linarith [le_max_left Λ 0]

/-- **Shrink-to-`+∞` on `(0, b)`**: `λ_L(q; b) → +∞` as `b → 0⁺`. -/
theorem tendsto_radialFirstEig_atTop_nhdsGT_zero {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (Λ : ℝ) :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    ∃ δ > 0, ∀ (b : ℝ) (hb : 0 < b) (hbR : b ≤ R), b < δ →
      Λ < radialFirstEig hn hb hp hpn (radialRestrictMeasure hbR q) := by
  intro _
  rcases le_or_gt R 0 with hR | hR
  · exact ⟨1, one_pos, fun b hb hbR _ ↦ absurd (hb.trans_le (hbR.trans hR)) (lt_irrefl 0)⟩
  obtain ⟨C_form, hC_eq⟩ : ∃ C, C = radialFormBoundConst n R p (1 / 2) ‖q‖ := ⟨_, rfl⟩
  have hC_nn : 0 ≤ C_form :=
    hC_eq ▸ radialFormBoundConst_nonneg hn hR hpn one_half_pos (norm_nonneg q)
  obtain ⟨T, hT_eq⟩ : ∃ T, T = max Λ 0 + C_form + 1 := ⟨_, rfl⟩
  have hT : 0 < T := by linarith [le_max_right Λ 0]
  exact ⟨(Real.sqrt (8 * T))⁻¹, by positivity, fun b hb hbR hb_lt ↦
    radialFirstEig_gt_of_small hn hb hbR hp hpn q hC_eq hT_eq hT hb_lt⟩

private lemma norm_sq_annulusValL_le_mul_annulusDirichletForm {n : ℕ} {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (u : AnnulusH10 a b) :
    ‖annulusValL n a b ha hab u‖ ^ 2 ≤
      b ^ (n - 1) / a ^ (n - 1) * (b - a) ^ 2 * annulusDirichletForm n a b u u := by
  let uw : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := u
  let g : Lp ℝ 2 (volume.restrict (Ioo a b)) := TauCeti.W1p.gradient uw
  have hrep_bd : ∀ r ∈ Ioo a b, (annulusRep hab u r) ^ 2 ≤ (b - a) * ‖g‖ ^ 2 := fun r hr ↦ by
    have hftc : annulusRep hab u r = ∫ s in a..r, (g : ℝ → ℝ) s := by
      have h := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hab uw
        ⟨a, left_mem_Icc.mpr hab.le⟩ ⟨r, Ioo_subset_Icc_self hr⟩
      have ha0' : TauCeti.W1p.intervalRepresentativeL hab uw ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 := by
        have hL := annulusRep_left hab u
        rwa [annulusRep_def, projIcc_of_mem hab.le (left_mem_Icc.mpr hab.le)] at hL
      rw [annulusRep_def, projIcc_of_mem hab.le (Ioo_subset_Icc_self hr)]
      change _ = ∫ s in a..r, TauCeti.W1p.gradient uw s
      rw [h, ha0', sub_zero]
    have hg_Ioc : IntegrableOn (fun s ↦ |(g : ℝ → ℝ) s|) (Ioc a b) volume := by
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact ((Lp.memLp g).integrable one_le_two).norm
    have habs : |annulusRep hab u r| ≤ ∫ s in Ioo a b, |(g : ℝ → ℝ) s| := by
      rw [hftc, intervalIntegral.integral_of_le hr.1.le]
      calc |∫ s in Ioc a r, (g : ℝ → ℝ) s|
          ≤ ∫ s in Ioc a r, |(g : ℝ → ℝ) s| := by
            simpa only [Real.norm_eq_abs] using
              (MeasureTheory.norm_integral_le_integral_norm (f := fun s ↦ (g : ℝ → ℝ) s)
                (μ := volume.restrict (Ioc a r)))
        _ ≤ ∫ s in Ioc a b, |(g : ℝ → ℝ) s| :=
            setIntegral_mono_set hg_Ioc (ae_of_all _ fun _ ↦ abs_nonneg _)
              (Ioc_subset_Ioc_right hr.2.le).eventuallySubset
        _ = ∫ s in Ioo a b, |(g : ℝ → ℝ) s| := by
            rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have hcs := sq_setIntegral_Ioo_abs_le hab.le (Lp.memLp g)
    have hgn : ‖g‖ ^ 2 = ∫ s in Ioo a b, (g s) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      exact MeasureTheory.integral_congr_ae (ae_of_all _ fun _ ↦ by
        dsimp only; rw [Real.norm_eq_abs, sq_abs])
    rw [← hgn] at hcs
    calc (annulusRep hab u r) ^ 2 = |annulusRep hab u r| ^ 2 := (sq_abs _).symm
      _ ≤ (∫ s in Ioo a b, |(g : ℝ → ℝ) s|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ ≤ (b - a) * ‖g‖ ^ 2 := hcs
  have hval_le : ‖annulusValL n a b ha hab u‖ ^ 2 ≤ b ^ (n - 1) * (b - a) ^ 2 * ‖g‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hae : (fun r ↦ ‖annulusValL n a b ha hab u r‖ ^ 2) =ᵐ[radialMeasureOn n a b]
        fun r ↦ (annulusRep hab u r) ^ 2 :=
      (annulusRep_ae ha hab u).symm.mono fun r hr ↦ by dsimp only; rw [hr, Real.norm_eq_abs, sq_abs]
    rw [MeasureTheory.integral_congr_ae hae, integral_radialMeasureOn ha.le]
    have hint_L : IntegrableOn (fun r ↦ r ^ (n - 1) • (annulusRep hab u r) ^ 2) (Ioo a b) volume :=
      by
        simpa using (integrable_radialMeasureOn_iff ha.le).mp
          (((Lp.memLp (annulusValL n a b ha hab u)).integrable_norm_pow two_ne_zero).congr
            (hae.mono fun r hr ↦ by dsimp only at hr ⊢; rw [hr]))
    have hle_const : ∫ r in Ioo a b, r ^ (n - 1) • (annulusRep hab u r) ^ 2 ≤
        ∫ _ in Ioo a b, b ^ (n - 1) * ((b - a) * ‖g‖ ^ 2) := by
      refine integral_mono_ae hint_L (integrableOn_const measure_Ioo_lt_top.ne) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [smul_eq_mul]
      exact mul_le_mul (pow_le_pow_left₀ (ha.trans hr.1).le hr.2.le _)
        (hrep_bd r hr) (sq_nonneg _) (pow_nonneg (ha.trans hab).le _)
    refine hle_const.trans_eq ?_
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_pos.mpr hab).le, smul_eq_mul]; ring
  have hgrad_dir : a ^ (n - 1) * ‖g‖ ^ 2 ≤ annulusDirichletForm n a b u u := by
    have hnorm_g : ‖g‖ ^ 2 = ∫ r in Ioo a b, g r * g r := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      exact MeasureTheory.integral_congr_ae (ae_of_all _ fun _ ↦ by
        dsimp only; rw [Real.norm_eq_abs, sq_abs, sq])
    rw [hnorm_g, ← MeasureTheory.integral_const_mul, annulusDirichletForm_apply]
    refine integral_mono_ae (((Lp.memLp g).integrable_mul (Lp.memLp g)).const_mul _) ?_ ?_
    · refine (((Lp.memLp g).integrable_mul (Lp.memLp g)).const_mul (b ^ (n - 1))).mono'
        (((Lp.aestronglyMeasurable g).mul (Lp.aestronglyMeasurable g)).mul
          (continuous_pow (n - 1)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_eq_abs, radialWeight_def, abs_mul, abs_of_nonneg (mul_self_nonneg _),
        abs_of_nonneg (pow_nonneg (ha.trans hr.1).le _), mul_comm (b ^ (n - 1))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha.trans hr.1).le hr.2.le _)
        (mul_self_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [radialWeight_def, mul_comm (a ^ (n - 1))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hr.1.le _) (mul_self_nonneg _)
  have ha_pos : 0 < a ^ (n - 1) := pow_pos ha _
  have hcoef_nn : 0 ≤ b ^ (n - 1) / a ^ (n - 1) * (b - a) ^ 2 :=
    mul_nonneg (div_nonneg (pow_nonneg (ha.trans hab).le _) ha_pos.le) (sq_nonneg _)
  calc ‖annulusValL n a b ha hab u‖ ^ 2 ≤ b ^ (n - 1) * (b - a) ^ 2 * ‖g‖ ^ 2 := hval_le
    _ = b ^ (n - 1) / a ^ (n - 1) * (b - a) ^ 2 * (a ^ (n - 1) * ‖g‖ ^ 2) := by
        field_simp [ha_pos.ne']
    _ ≤ b ^ (n - 1) / a ^ (n - 1) * (b - a) ^ 2 * annulusDirichletForm n a b u u :=
        mul_le_mul_of_nonneg_left hgrad_dir hcoef_nn

private lemma annulusFormBoundConst_le_of_le {n : ℕ} {a₀ a b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (hbR : b ≤ R) (hexp : 0 ≤ 1 - 1 / p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) :
    annulusFormBoundConst n a b p (1 / 2) ‖radialRestrictLp (ha₀.le.trans ha) hbR q‖ ≤
      (2 * (a₀ ^ (n - 1))⁻¹ * ((radialMeasure n R Set.univ) ^ (1 - 1 / p.toReal)).toReal *
        ‖q‖) ^ 2 / (4 * (1 / 2)) := by
  have ha' : 0 < a := lt_of_lt_of_le ha₀ ha
  have hinv : (a ^ (n - 1))⁻¹ ≤ (a₀ ^ (n - 1))⁻¹ :=
    inv_anti₀ (pow_pos ha₀ _) (pow_le_pow_left₀ ha₀.le ha _)
  have hmeas : ((radialMeasureOn n a b Set.univ) ^ (1 - 1 / p.toReal)).toReal ≤
      ((radialMeasure n R Set.univ) ^ (1 - 1 / p.toReal)).toReal :=
    ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top _ _))
      (ENNReal.rpow_le_rpow (radialMeasureOn_le_radialMeasure ha'.le hbR Set.univ) hexp)
  have hq_le : ‖radialRestrictLp ha'.le hbR q‖ ≤ ‖q‖ := norm_radialRestrictLp_le ha'.le hbR q
  rw [annulusFormBoundConst_def]; gcongr

private lemma half_annulusDirichletForm_annulusGroundState_le {n : ℕ} {a b : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (ha' : 0 < a) (hab : a < b) (q_ab : Lp ℝ p (radialMeasureOn n a b)) :
    let u := annulusGroundState ha' hab q_ab
    (1 / 2 : ℝ) * annulusDirichletForm n a b u u ≤
      annulusFirstEig ha' hab q_ab + annulusFormBoundConst n a b p (1 / 2) ‖q_ab‖ := by
  intro u
  have hu_norm : ‖annulusValL n a b ha' hab u‖ = 1 :=
    norm_annulusValL_annulusGroundState ha' hab q_ab
  have hlow := annulusForm_lower_bound ha' hab (le_refl ‖q_ab‖) u
  have heig : annulusForm ha' hab q_ab u u = annulusFirstEig ha' hab q_ab := by
    have h := annulusForm_annulusGroundState ha' hab q_ab u
    rw [real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one] at h
    exact h
  calc (1 / 2 : ℝ) * annulusDirichletForm n a b u u
      ≤ annulusForm ha' hab q_ab u u +
          annulusFormBoundConst n a b p (1 / 2) ‖q_ab‖ * ‖annulusValL n a b ha' hab u‖ ^ 2 := hlow
    _ = annulusFirstEig ha' hab q_ab + annulusFormBoundConst n a b p (1 / 2) ‖q_ab‖ := by
        rw [heig, hu_norm, one_pow, mul_one]

private lemma annulusFirstEig_gt_of_small {n : ℕ} {a₀ a b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (ha' : 0 < a) (hab : a < b) (hbR : b ≤ R)
    (q : Lp ℝ p (radialMeasure n R)) {Λ C_form K T : ℝ}
    (hC_bd : annulusFormBoundConst n a b p (1 / 2) ‖radialRestrictLp ha'.le hbR q‖ ≤ C_form)
    (hK_eq : K = R ^ (n - 1) / a₀ ^ (n - 1)) (hT_eq : T = max Λ 0 + C_form + 1)
    (hK : 0 < K) (hT : 0 < T) (hsub : b - a < Real.sqrt (2 * K * T)⁻¹) :
    Λ < annulusFirstEig ha' hab (radialRestrictLp ha'.le hbR q) := by
  have hR : 0 < R := ha'.trans (hab.trans_le hbR)
  let q_ab := radialRestrictLp ha'.le hbR q
  let u := annulusGroundState ha' hab q_ab
  have hu_norm : ‖annulusValL n a b ha' hab u‖ = 1 :=
    norm_annulusValL_annulusGroundState ha' hab q_ab
  have hK_le : b ^ (n - 1) / a ^ (n - 1) ≤ K := by
    rw [hK_eq]
    exact div_le_div₀ (pow_nonneg hR.le _) (pow_le_pow_left₀ (ha'.trans hab).le hbR _)
      (pow_pos ha₀ _) (pow_le_pow_left₀ ha₀.le ha _)
  have hdir_lb : 1 ≤ K * (b - a) ^ 2 * annulusDirichletForm n a b u u := by
    have h1 := norm_sq_annulusValL_le_mul_annulusDirichletForm (n := n) ha' hab u
    rw [hu_norm, one_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK_le (sq_nonneg _))
      (annulusDirichletForm_self_nonneg ha'.le u))
  have hsub_sq : K * (b - a) ^ 2 < (2 * T)⁻¹ := by
    have hlt2 : (b - a) ^ 2 < (2 * K * T)⁻¹ := by
      calc (b - a) ^ 2 < (Real.sqrt (2 * K * T)⁻¹) ^ 2 :=
            pow_lt_pow_left₀ hsub (sub_pos.mpr hab).le two_ne_zero
        _ = (2 * K * T)⁻¹ := Real.sq_sqrt (by positivity)
    calc K * (b - a) ^ 2 < K * (2 * K * T)⁻¹ := mul_lt_mul_of_pos_left hlt2 hK
      _ = (2 * T)⁻¹ := by field_simp [hK.ne']
  have hdir_gt : 2 * T < annulusDirichletForm n a b u u := by
    have hKb : 0 < K * (b - a) ^ 2 := mul_pos hK (sq_pos_of_pos (sub_pos.mpr hab))
    calc 2 * T < (K * (b - a) ^ 2)⁻¹ := (lt_inv_comm₀ (by positivity) hKb).mpr hsub_sq
      _ ≤ annulusDirichletForm n a b u u := (inv_le_iff_one_le_mul₀' hKb).mpr hdir_lb
  have hlow' := (half_annulusDirichletForm_annulusGroundState_le ha' hab q_ab).trans
    (add_le_add_right hC_bd (annulusFirstEig ha' hab q_ab))
  have hfinal : T < annulusFirstEig ha' hab q_ab + C_form :=
    lt_of_lt_of_le (by linarith only [hdir_gt]) hlow'
  have hT_lt : Λ + C_form < T := by linarith only [hT_eq, le_max_left Λ 0]
  exact lt_of_add_lt_add_right (a := C_form) (hT_lt.trans hfinal)

/-- **Shrink-to-`+∞` on `(a, b)` away from zero**: for `a₀ > 0`, `λ(q; a, b) → +∞` as
`b - a → 0⁺` uniformly over `a₀ ≤ a < b ≤ R`. -/
theorem annulusFirstEig_gt_of_sub_lt {n : ℕ} {a₀ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha₀ : 0 < a₀)
    (q : Lp ℝ p (radialMeasure n R)) (Λ : ℝ) :
    ∃ δ > 0, ∀ (a b : ℝ) (ha : a₀ ≤ a) (hab : a < b) (hbR : b ≤ R), b - a < δ →
      Λ < annulusFirstEig (lt_of_lt_of_le ha₀ ha) hab
        (radialRestrictLp (ha₀.le.trans ha) hbR q) := by
  rcases le_or_gt R a₀ with hRa | haR
  · exact ⟨1, one_pos, fun a b ha hab hbR _ ↦ absurd (ha.trans_lt (hab.trans_le hbR)) hRa.not_gt⟩
  have hR : 0 < R := ha₀.trans haR
  have hexp : 0 ≤ 1 - 1 / p.toReal := by
    by_cases hp : p = ⊤
    · simp [hp]
    · have hp1 : (1 : ℝ) ≤ p.toReal := by
        simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp).mpr Fact.out
      exact sub_nonneg.mpr (div_le_one_of_le₀ hp1 (by positivity))
  let C_form : ℝ := (2 * (a₀ ^ (n - 1))⁻¹ *
    ((radialMeasure n R Set.univ) ^ (1 - 1 / p.toReal)).toReal * ‖q‖) ^ 2 / (4 * (1 / 2))
  let K : ℝ := R ^ (n - 1) / a₀ ^ (n - 1)
  have hK : 0 < K := div_pos (pow_pos hR _) (pow_pos ha₀ _)
  let T : ℝ := max Λ 0 + C_form + 1
  have hT : 0 < T := by
    have hC_nn : 0 ≤ C_form := by positivity
    linarith [le_max_right Λ 0]
  exact ⟨Real.sqrt (2 * K * T)⁻¹, by positivity, fun a b ha hab hbR hsub ↦
    annulusFirstEig_gt_of_small ha₀ ha (lt_of_lt_of_le ha₀ ha) hab hbR q
      (annulusFormBoundConst_le_of_le ha₀ ha hbR hexp q) rfl rfl hK hT hsub⟩


end Papers.arxiv_2609_16481

end
