module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia, "Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching",
arXiv:2609.16481 (v2), https://arxiv.org/abs/2609.16481. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Spectral.CompactCoercive
public import Mathlib.Analysis.Distribution.TestFunction
public import Papers.arxiv_2609_16481.RadialSobolev
public import Papers.arxiv_2609_16481.RadialSpaces
public import Papers.arxiv_2609_16481.SubintervalSpaces
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.InnerProductSpace.Variational.Rayleigh
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weighted Annulus Sobolev Spaces, Principal Eigenvalues, and Zero-Extension (`arXiv:2609.16481`)

Away-from-origin weighted Sobolev spaces `AnnulusH10 a b = H¹₀(a, b)` ($0 < a < b \le R$),
quadratic forms, compact resolvents, principal Dirichlet eigenvalues ($\lambda_R$, $\lambda_k$),
Rayleigh variational characterizations, and isometric zero-extension `annulusExtendL` into
$H^1_{w,R}(0, R)$, from Zhibo Cheng, Yuchao He, Sunan Wang, and Yonghui Xia, *Finite inverse
nodal problems for singular weighted Sturm--Liouville equations: variational selection and
spectral matching* (`arXiv:2609.16481v2`).

## Main declarations

- **Annulus Sobolev space & forms**: `AnnulusH10`, `annulusValL`, `annulusDirichletForm`,
  `annulusFormBoundConst`, `annulusPotentialForm`, `annulusMassForm`, `annulusForm`,
  `annulusShiftedForm`, `isCoercive_annulusShiftedForm`, `annulusResolventOp`,
  `annulusForm_exists_spectral_sequence`.
- **Principal eigenvalue & extension**: `annulusFirstEig`,
  `isLeast_rayleighQuotient_annulusFirstEig`, `exists_annulusFirstEig_eigfun`,
  `annulusFirstEig_mul_norm_annulusValL_sq_le`, `annulusFirstEig_add_const`, `annulusExtendL`,
  `radialValL_annulusExtendL_ae`, `radialDirichletForm_annulusExtendL`, `radialForm_annulusExtendL`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16481

open Bornology Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma coeFn_add_ae {p : ℝ≥0∞} {μ : Measure ℝ} (f g : Lp ℝ p μ) :
    ∀ᵐ r ∂μ, (f + g : Lp ℝ p μ) r = f r + g r := Lp.coeFn_add f g

private lemma coeFn_smul_ae {p : ℝ≥0∞} {μ : Measure ℝ} (c : ℝ) (f : Lp ℝ p μ) :
    ∀ᵐ r ∂μ, (c • f : Lp ℝ p μ) r = c * f r := Lp.coeFn_smul c f

/-! ### 3. Away-from-Origin Annulus `(a, b)` (`AnnulusH10`, `annulusFirstEig`, `annulusExtendL`) -/

/-- The Sobolev space `H¹₀(a, b)` on an away-from-origin subinterval `(a, b)`. -/
abbrev AnnulusH10 (a b : ℝ) := TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2

private lemma integral_norm_mul_norm_le {μ : Measure ℝ} (f g : Lp ℝ 2 μ) :
    ∫ r, |f r| * |g r| ∂μ ≤ ‖f‖ * ‖g‖ := by
  let f₁ : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp (fun r ↦ ‖f r‖)
  let g₁ : Lp ℝ 2 μ := (Lp.memLp g).norm.toLp (fun r ↦ ‖g r‖)
  have hf₁ : ‖f₁‖ = ‖f‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable f), ← Lp.norm_def]
  have hg₁ : ‖g₁‖ = ‖g‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable g), ← Lp.norm_def]
  have hint : ∫ r, |f r| * |g r| ∂μ = ⟪f₁, g₁⟫_ℝ := by
    rw [L2.inner_def]; refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with r hf hg
    rw [hf, hg, RCLike.inner_apply, RCLike.conj_to_real, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_comm]
  rw [hint, ← hf₁, ← hg₁]; exact real_inner_le_norm f₁ g₁

private def weightedLpBilin {μ : Measure ℝ} {w : ℝ → ℝ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (L : V →L[ℝ] Lp ℝ 2 μ) (C : ℝ)
    (hint : ∀ u v, Integrable (fun r ↦ w r * (L u r * L v r)) μ)
    (hbd : ∀ u v, |∫ r, w r * (L u r * L v r) ∂μ| ≤ C * ‖u‖ * ‖v‖) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ ∫ r, w r * (L u r * L v r) ∂μ
          map_add' := fun v₁ v₂ ↦ by
            rw [← integral_add (hint u v₁) (hint u v₂), map_add]
            exact MeasureTheory.integral_congr_ae
              ((coeFn_add_ae (L v₁) (L v₂)).mono fun r hr ↦ by dsimp only; rw [hr]; ring)
          map_smul' := fun c v ↦ by
            rw [RingHom.id_apply, smul_eq_mul, map_smul, ← MeasureTheory.integral_const_mul]
            exact MeasureTheory.integral_congr_ae
              ((coeFn_smul_ae c (L v)).mono fun r hr ↦ by dsimp only; rw [hr]; ring) }
      map_add' := fun u₁ u₂ ↦ by
        ext v; dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← integral_add (hint u₁ v) (hint u₂ v), map_add]
        exact MeasureTheory.integral_congr_ae
          ((coeFn_add_ae (L u₁) (L u₂)).mono fun r hr ↦ by dsimp only; rw [hr]; ring)
      map_smul' := fun c u ↦ by
        ext v; dsimp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [smul_eq_mul, map_smul, ← MeasureTheory.integral_const_mul]
        exact MeasureTheory.integral_congr_ae
          ((coeFn_smul_ae c (L u)).mono fun r hr ↦ by dsimp only; rw [hr]; ring) }
    C (fun u v ↦ by rw [Real.norm_eq_abs]; exact hbd u v)

/-- The weighted value embedding `H¹₀(a, b) →L[ℝ] L²_w(a, b)` for `0 < a < b`. -/
def annulusValL (n : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    AnnulusH10 a b →L[ℝ] Lp ℝ 2 (radialMeasureOn n a b) :=
  let _ := hab
  (annulusLpEquiv n a b 2 ha).toContinuousLinearMap.comp TauCeti.W1p0.valueL

/-- Definitional formula for `annulusValL`. -/
theorem annulusValL_def (n : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    annulusValL n a b ha hab =
      (annulusLpEquiv n a b 2 ha).toContinuousLinearMap.comp TauCeti.W1p0.valueL := by
  rw [annulusValL]

/-- `annulusValL u` agrees `radialMeasureOn n a b`-a.e. with `W1p.value u`. -/
theorem annulusValL_ae {n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b) (u : AnnulusH10 a b) :
    (annulusValL n a b ha hab u : ℝ → ℝ) =ᵐ[radialMeasureOn n a b]
      TauCeti.W1p.value (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) := by
  rw [annulusValL_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  exact (annulusLpEquiv_ae ha _).trans (by rw [TauCeti.W1p0.valueL_apply])

/-- `annulusValL u` agrees `volume.restrict (Ioo a b)`-a.e. with `W1p.value u`. -/
theorem annulusValL_ae_volume {n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b) (u : AnnulusH10 a b) :
    (annulusValL n a b ha hab u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      TauCeti.W1p.value (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :=
  (Measure.absolutelyContinuous_of_le_smul (volume_le_smul_radialMeasureOn ha)).ae_eq
    (annulusValL_ae ha hab u)

/-- `annulusValL` is injective. -/
theorem annulusValL_injective {n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Function.Injective (annulusValL n a b ha hab) := by
  intro u v huv
  simp only [annulusValL_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe] at huv
  have h1 := (annulusLpEquiv n a b 2 ha).injective huv
  rw [TauCeti.W1p0.valueL_apply, TauCeti.W1p0.valueL_apply] at h1
  exact Subtype.ext (TauCeti.W1p.ext_value h1)

/-- Rellich--Kondrachov compactness of `annulusValL : H¹₀(a, b) →L[ℝ] L²_w(a, b)`. -/
theorem isCompactOperator_annulusValL (n : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    IsCompactOperator (annulusValL n a b ha hab) := by
  rw [annulusValL_def]
  exact (TauCeti.W1p0.isCompactOperator_valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
    (p := 2) (by simp) (Metric.isBounded_Ioo a b)).clm_comp _

/-- `annulusValL` has dense range in `L²_w(a, b)`. -/
theorem denseRange_annulusValL (n : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    DenseRange (annulusValL n a b ha hab) := by
  rw [annulusValL_def]
  exact (annulusLpEquiv n a b 2 ha).surjective.denseRange.comp
    TauCeti.W1p0.denseRange_valueL_two (annulusLpEquiv n a b 2 ha).continuous

/-- `annulusValL` is nonzero for `0 < a < b`. -/
theorem annulusValL_ne_zero (n : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    annulusValL n a b ha hab ≠ 0 := by
  intro h0
  apply TauCeti.W1p0.valueL_ne_zero (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2)
    ⟨(a + b) / 2, ⟨by linarith, by linarith⟩⟩
  ext1 u; apply (annulusLpEquiv n a b 2 ha).injective
  simpa [annulusValL_def] using DFunLike.congr_fun h0 u

private def annulusGradL (a b : ℝ) : AnnulusH10 a b →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
  TauCeti.W1p.gradientL.comp
    (TauCeti.w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2).toSubmodule.subtypeL

private lemma annulusGradL_apply (a b : ℝ) (u : AnnulusH10 a b) :
    annulusGradL a b u =
      TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) := by
  rw [annulusGradL, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    TauCeti.W1p.gradientL_apply]

private lemma ae_abs_radialWeight_le {n : ℕ} {a b : ℝ} :
    ∀ᵐ r ∂(volume.restrict (Ioo a b)), ‖radialWeight n r‖ ≤ (max |a| |b|) ^ (n - 1) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hrM : |r| ≤ max |a| |b| := abs_le.mpr
    ⟨(neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans hr.1.le),
      hr.2.le.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
  rw [radialWeight_def, Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg r) hrM _

private lemma annulus_grad_mul_integrable (n : ℕ) (a b : ℝ) (u v : AnnulusH10 a b) :
    Integrable (fun r ↦ radialWeight n r * (annulusGradL a b u r * annulusGradL a b v r))
      (volume.restrict (Ioo a b)) := by
  have hw_sm : AEStronglyMeasurable (radialWeight n) (volume.restrict (Ioo a b)) := by
    rw [show radialWeight n = fun r ↦ r ^ (n - 1) from funext (radialWeight_def n)]
    exact (continuous_pow (n - 1)).aestronglyMeasurable
  refine (((Lp.memLp (annulusGradL a b u)).integrable_mul
      (Lp.memLp (annulusGradL a b v))).norm.const_mul ((max |a| |b|) ^ (n - 1))).mono'
    (hw_sm.mul ((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _))) ?_
  filter_upwards [ae_abs_radialWeight_le (n := n) (a := a) (b := b)] with r hr
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)

private lemma annulus_grad_mul_bound (n : ℕ) (a b : ℝ) (u v : AnnulusH10 a b) :
    |∫ r in Ioo a b, radialWeight n r * (annulusGradL a b u r * annulusGradL a b v r)| ≤
      (max |a| |b|) ^ (n - 1) * ‖u‖ * ‖v‖ := by
  let g₁ := annulusGradL a b u; let g₂ := annulusGradL a b v
  let M : ℝ := (max |a| |b|) ^ (n - 1)
  have hM : 0 ≤ M := pow_nonneg (le_trans (abs_nonneg a) (le_max_left _ _)) _
  have hu_le : ‖g₁‖ ≤ ‖u‖ := by
    dsimp [g₁]; rw [annulusGradL_apply]; exact TauCeti.W1p.norm_gradient_le _
  have hv_le : ‖g₂‖ ≤ ‖v‖ := by
    dsimp [g₂]; rw [annulusGradL_apply]; exact TauCeti.W1p.norm_gradient_le _
  calc |∫ r in Ioo a b, radialWeight n r * (g₁ r * g₂ r)|
      ≤ ∫ r in Ioo a b, |radialWeight n r * (g₁ r * g₂ r)| := abs_integral_le_integral_abs
    _ ≤ ∫ r in Ioo a b, M * (|g₁ r| * |g₂ r|) := by
        refine integral_mono_ae (annulus_grad_mul_integrable n a b u v).norm
          (((Lp.memLp g₁).norm.integrable_mul (Lp.memLp g₂).norm).const_mul M) ?_
        filter_upwards [ae_abs_radialWeight_le (n := n) (a := a) (b := b)] with r hr
        rw [Real.norm_eq_abs] at hr
        change |radialWeight n r * (g₁ r * g₂ r)| ≤ M * (|g₁ r| * |g₂ r|)
        rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right hr (by positivity)
    _ = M * ∫ r in Ioo a b, |g₁ r| * |g₂ r| := MeasureTheory.integral_const_mul _ _
    _ ≤ M * (‖g₁‖ * ‖g₂‖) := mul_le_mul_of_nonneg_left (integral_norm_mul_norm_le g₁ g₂) hM
    _ ≤ M * ‖u‖ * ‖v‖ := by rw [mul_assoc]; gcongr

/-- Weighted Dirichlet bilinear form `∫_a^b u'(r) v'(r) w(r) dr` on `AnnulusH10 a b`. -/
def annulusDirichletForm (n : ℕ) (a b : ℝ) : AnnulusH10 a b →L[ℝ] AnnulusH10 a b →L[ℝ] ℝ :=
  weightedLpBilin (annulusGradL a b) ((max |a| |b|) ^ (n - 1))
    (annulus_grad_mul_integrable n a b) (annulus_grad_mul_bound n a b)

/-- Definitional formula for `annulusDirichletForm`. -/
theorem annulusDirichletForm_def (n : ℕ) (a b : ℝ) (u v : AnnulusH10 a b) :
    annulusDirichletForm n a b u v =
      ∫ r in Ioo a b,
        TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) r *
          TauCeti.W1p.gradient (v : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) r *
          radialWeight n r := by
  rw [annulusDirichletForm, weightedLpBilin]
  dsimp only [LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun r ↦ ?_)
  rw [annulusGradL_apply, annulusGradL_apply]; ring

/-- Evaluation formula for `annulusDirichletForm`. -/
@[grind =]
theorem annulusDirichletForm_apply (n : ℕ) (a b : ℝ) (u v : AnnulusH10 a b) :
    annulusDirichletForm n a b u v =
      ∫ r in Ioo a b,
        TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) r *
          TauCeti.W1p.gradient (v : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) r *
          radialWeight n r := annulusDirichletForm_def n a b u v

/-- `annulusDirichletForm` is symmetric. -/
theorem annulusDirichletForm_symm {n : ℕ} {a b : ℝ} (u v : AnnulusH10 a b) :
    annulusDirichletForm n a b u v = annulusDirichletForm n a b v u := by
  simp only [annulusDirichletForm_apply]
  exact MeasureTheory.integral_congr_ae (ae_of_all _ fun r ↦ by ring)

/-- `annulusDirichletForm u u` is nonnegative for `0 ≤ a`. -/
theorem annulusDirichletForm_self_nonneg {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (u : AnnulusH10 a b) :
    0 ≤ annulusDirichletForm n a b u u := by
  rw [annulusDirichletForm_apply]
  refine setIntegral_nonneg measurableSet_Ioo fun r hr ↦ ?_
  nlinarith [radialWeight_nonneg (n := n) (ha.trans hr.1.le),
    sq_nonneg (TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) r)]

private lemma mul_norm_gradient_sq_le_annulusDirichletForm {n : ℕ} {a b : ℝ} (ha : 0 < a)
    (u : AnnulusH10 a b) :
    a ^ (n - 1) * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 ≤
      annulusDirichletForm n a b u u := by
  let g := TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
  have hnorm : ‖g‖ ^ 2 = ∫ r in Ioo a b, g r * g r := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact MeasureTheory.integral_congr_ae (ae_of_all _ fun r ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs, sq])
  rw [hnorm, ← MeasureTheory.integral_const_mul, annulusDirichletForm_apply]
  refine integral_mono_ae (((Lp.memLp g).integrable_mul (Lp.memLp g)).const_mul _) ?_ ?_
  · rw [← annulusGradL_apply a b u]
    exact (annulus_grad_mul_integrable n a b u u).congr (ae_of_all _ fun r ↦ by dsimp only; ring)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    change a ^ (n - 1) * (g r * g r) ≤ g r * g r * radialWeight n r
    rw [mul_comm (a ^ (n - 1)), radialWeight_def]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hr.1.le _) (mul_self_nonneg (g r))

private lemma mul_norm_value_sq_le_norm_annulusValL_sq {n : ℕ} {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (u : AnnulusH10 a b) :
    a ^ (n - 1) * ‖TauCeti.W1p.value (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 ≤
      ‖annulusValL n a b ha hab u‖ ^ 2 := by
  let v := TauCeti.W1p.value (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
  let y := annulusValL n a b ha hab u
  have hv : ‖v‖ ^ 2 = ∫ r in Ioo a b, v r * v r := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact MeasureTheory.integral_congr_ae (ae_of_all _ fun r ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs, sq])
  have hy : ‖y‖ ^ 2 = ∫ r in Ioo a b, r ^ (n - 1) * (v r * v r) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hae : (fun r ↦ ‖y r‖ ^ 2) =ᵐ[radialMeasureOn n a b] fun r ↦ v r * v r :=
      (annulusValL_ae ha hab u).mono fun r hr ↦ by dsimp only; rw [hr, Real.norm_eq_abs, sq_abs, sq]
    rw [MeasureTheory.integral_congr_ae hae, integral_radialMeasureOn ha.le]; rfl
  have hint_y : Integrable (fun r ↦ r ^ (n - 1) * (v r * v r)) (volume.restrict (Ioo a b)) :=
    (integrable_radialMeasureOn_iff ha.le).mp (((Lp.memLp y).integrable_mul (Lp.memLp y)).congr
      ((annulusValL_ae ha hab u).mono fun r hr ↦ by dsimp only [y, v]; rw [Pi.mul_apply, hr]))
  rw [hv, hy, ← MeasureTheory.integral_const_mul]
  refine integral_mono_ae (((Lp.memLp v).integrable_mul (Lp.memLp v)).const_mul _) hint_y ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hr.1.le _) (mul_self_nonneg (v r))

/-- Weight-compensated `H¹₀(a, b)` norm bound:
`a^(n - 1) ‖u‖² ≤ annulusDirichletForm u u + ‖annulusValL u‖²`. -/
theorem norm_sq_annulusH10_le_mul_dirichlet_add_mass {n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (u : AnnulusH10 a b) :
    a ^ (n - 1) * ‖u‖ ^ 2 ≤
      annulusDirichletForm n a b u u + ‖annulusValL n a b ha hab u‖ ^ 2 := by
  have h1 : ‖u‖ ^ 2 =
      ‖TauCeti.W1p.value (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 +
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 := by
    change ‖(u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 = _
    exact TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq _
  rw [h1, mul_add]
  linarith [mul_norm_gradient_sq_le_annulusDirichletForm (n := n) ha u,
    mul_norm_value_sq_le_norm_annulusValL_sq (n := n) ha hab u]

/-- **1D Agmon / Sobolev sup-norm bound on `H¹₀(a, b)`**:
`U(t)² ≤ 2 ‖value u‖_{L²(a,b)} ‖gradient u‖_{L²(a,b)}` for all `t ∈ [a, b]`. -/
theorem intervalRepresentativeL_sq_le_two_mul_norm_value_mul_norm_gradient {a b : ℝ} (hab : a < b)
    (u : AnnulusH10 a b) (t : Icc a b) :
    (TauCeti.W1p.intervalRepresentativeL hab
        (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) t) ^ 2 ≤
      2 * ‖TauCeti.W1p.value (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ *
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ := by
  let uw : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := u
  let U := TauCeti.W1p.intervalRepresentativeL hab uw
  let F : ℝ → ℝ := fun s ↦ U (projIcc a b hab.le s)
  have hFa : F a = 0 := by
    simpa [F, TauCeti.W1p.intervalTraceL_apply, U] using
      congrArg Prod.fst (TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab u.2)
  have hAC : AbsolutelyContinuousOnInterval F a t.1 :=
    (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab uw).mono
      (by rw [uIcc_of_le t.2.1, uIcc_of_le hab.le]; exact Icc_subset_Icc_right t.2.2)
  have hd : ∀ᵐ s, s ∈ uIoc a t.1 → HasDerivAt F (TauCeti.W1p.gradient uw s) s :=
    (TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hab uw).mono fun s hs hst ↦ hs (by
      rw [uIoc_of_le t.2.1] at hst; rw [uIoc_of_le hab.le]; exact Ioc_subset_Ioc_right t.2.2 hst)
  have hibp := hAC.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hAC hd hd
  have hcomm : ∫ s in a..t.1, TauCeti.W1p.gradient uw s * F s =
      ∫ s in a..t.1, F s * TauCeti.W1p.gradient uw s :=
    intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _
  rw [hcomm, hFa, zero_mul, sub_zero] at hibp
  have hsq : U t ^ 2 = 2 * ∫ s in a..t.1, F s * TauCeti.W1p.gradient uw s := by
    have hFt : F t.1 = U t := by simp [F, projIcc_of_mem hab.le t.2]
    rw [← hFt]; linarith
  have hF_ae : (fun s ↦ F s * TauCeti.W1p.gradient uw s) =ᵐ[volume.restrict (Ioo a b)]
      fun s ↦ TauCeti.W1p.value uw s * TauCeti.W1p.gradient uw s :=
    (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab uw).mono fun s hs ↦ by
      dsimp only [F, U]; rw [hs]
  have hint_raw : IntegrableOn (fun s ↦ F s * TauCeti.W1p.gradient uw s) (Icc a b) := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact ((Lp.memLp (TauCeti.W1p.value uw)).integrable_mul
      (Lp.memLp (TauCeti.W1p.gradient uw))).congr hF_ae.symm
  have hint_abs : IntegrableOn (fun s ↦ |F s * TauCeti.W1p.gradient uw s|) (Icc a b) :=
    hint_raw.norm.congr (ae_of_all _ fun s ↦ Real.norm_eq_abs _)
  have hsub : Ioc a t.1 ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t.2.2)
  have hint_le : ∫ s in a..t.1, F s * TauCeti.W1p.gradient uw s ≤
      ∫ s in Ioo a b, |TauCeti.W1p.value uw s| * |TauCeti.W1p.gradient uw s| := by
    rw [intervalIntegral.integral_of_le t.2.1]
    calc ∫ s in Ioc a t.1, F s * TauCeti.W1p.gradient uw s
        ≤ ∫ s in Ioc a t.1, |F s * TauCeti.W1p.gradient uw s| :=
          integral_mono (hint_raw.mono_set hsub) (hint_abs.mono_set hsub) fun _ ↦ le_abs_self _
      _ ≤ ∫ s in Icc a b, |F s * TauCeti.W1p.gradient uw s| :=
          setIntegral_mono_set hint_abs (ae_of_all _ fun _ ↦ abs_nonneg _) hsub.eventuallySubset
      _ = ∫ s in Ioo a b, |TauCeti.W1p.value uw s| * |TauCeti.W1p.gradient uw s| := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
          exact MeasureTheory.integral_congr_ae
            (hF_ae.mono fun s hs ↦ by dsimp only at hs ⊢; rw [hs, abs_mul])
  calc U t ^ 2 = 2 * ∫ s in a..t.1, F s * TauCeti.W1p.gradient uw s := hsq
    _ ≤ 2 * (‖TauCeti.W1p.value uw‖ * ‖TauCeti.W1p.gradient uw‖) := by
        gcongr; exact hint_le.trans (integral_norm_mul_norm_le _ _)
    _ = 2 * ‖TauCeti.W1p.value uw‖ * ‖TauCeti.W1p.gradient uw‖ := by ring

private lemma ae_abs_annulusValL_le_norm {n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (u : AnnulusH10 a b) :
    ∀ᵐ r ∂(radialMeasureOn n a b), |annulusValL n a b ha hab u r| ≤ ‖u‖ := by
  have hrep := (Measure.absolutelyContinuous_of_le_smul
    (radialMeasureOn_le_smul_volume (n := n) ha)).ae_eq
      (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab
        (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2))
  filter_upwards [annulusValL_ae ha hab u, hrep] with r hr1 hr2
  rw [hr1, hr2]
  have hle := intervalRepresentativeL_sq_le_two_mul_norm_value_mul_norm_gradient hab u
    (projIcc a b hab.le r)
  have hnorm : ‖TauCeti.W1p.value (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 +
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 = ‖u‖ ^ 2 := by
    change _ = ‖(u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2
    exact (TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq _).symm
  have hsq : (TauCeti.W1p.intervalRepresentativeL hab
      (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (projIcc a b hab.le r)) ^ 2 ≤ ‖u‖ ^ 2 := by
    nlinarith [sq_nonneg (‖TauCeti.W1p.value (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ -
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖)]
  rw [← sq_abs] at hsq; exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg u) hsq

/-- Explicit uniform form-bound constant on the annulus `(a, b)` for `q ∈ Lᵖ_w(a, b)`. -/
def annulusFormBoundConst (n : ℕ) (a b : ℝ) (p : ℝ≥0∞) (ε M : ℝ) : ℝ :=
  (2 * (a ^ (n - 1))⁻¹ * ((radialMeasureOn n a b Set.univ) ^ (1 - 1 / p.toReal)).toReal * M) ^ 2 /
    (4 * ε)

/-- Definitional formula for `annulusFormBoundConst`. -/
theorem annulusFormBoundConst_def (n : ℕ) (a b : ℝ) (p : ℝ≥0∞) (ε M : ℝ) :
    annulusFormBoundConst n a b p ε M =
      (2 * (a ^ (n - 1))⁻¹ * ((radialMeasureOn n a b Set.univ) ^ (1 - 1 / p.toReal)).toReal *
        M) ^ 2 / (4 * ε) := by rw [annulusFormBoundConst]

/-- `annulusFormBoundConst` is nonnegative for `0 < ε`. -/
theorem annulusFormBoundConst_nonneg (n : ℕ) (a b : ℝ) (p : ℝ≥0∞) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    0 ≤ annulusFormBoundConst n a b p ε M := by rw [annulusFormBoundConst_def]; positivity

private lemma annulus_young_bound {a0 ε M d y : ℝ} (hd : 0 ≤ d) (hε : 0 < ε) :
    2 * a0⁻¹ * Real.sqrt d * y * M ≤ ε * d + (2 * a0⁻¹ * M) ^ 2 / (4 * ε) * y ^ 2 := by
  have h4 : 0 < 4 * ε := by positivity
  have hexp : 4 * ε * ((2 * a0⁻¹ * M) * Real.sqrt d * y) ≤
      4 * ε * (ε * d) + (2 * a0⁻¹ * M) ^ 2 * y ^ 2 := by
    have hsq : 0 ≤ (2 * ε * Real.sqrt d - (2 * a0⁻¹ * M) * y) ^ 2 := sq_nonneg _
    have hid : 4 * ε * (ε * d) + (2 * a0⁻¹ * M) ^ 2 * y ^ 2 -
        4 * ε * ((2 * a0⁻¹ * M) * Real.sqrt d * y) =
        (2 * ε * Real.sqrt d - (2 * a0⁻¹ * M) * y) ^ 2 +
          4 * ε ^ 2 * (d - Real.sqrt d ^ 2) := by ring
    rw [Real.sq_sqrt hd, sub_self, mul_zero, add_zero] at hid; linarith
  rw [show 2 * a0⁻¹ * Real.sqrt d * y * M = (2 * a0⁻¹ * M) * Real.sqrt d * y by ring]
  exact le_of_mul_le_mul_left (hexp.trans_eq (by field_simp [h4.ne'])) h4

private lemma two_mul_le_of_mul_sqrt_le {s v g d y : ℝ} (hs : 0 ≤ s) (hv : 0 ≤ v) (hg : 0 ≤ g)
    (h1 : v ≤ Real.sqrt s * y) (h2 : g ≤ Real.sqrt s * Real.sqrt d) :
    2 * v * g ≤ 2 * s * Real.sqrt d * y := by
  have h2sy : 0 ≤ 2 * (Real.sqrt s * y) := by linarith
  calc 2 * v * g ≤ 2 * (Real.sqrt s * y) * (Real.sqrt s * Real.sqrt d) := by gcongr
    _ = 2 * (Real.sqrt s * Real.sqrt s) * Real.sqrt d * y := by ring
    _ = 2 * s * Real.sqrt d * y := by rw [Real.mul_self_sqrt hs]

private lemma integral_abs_mul_sq_bound_of_ae_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure ℝ}
    [IsFiniteMeasure μ] {q : Lp ℝ p μ} {y : Lp ℝ 2 μ} {a0 d ε M : ℝ}
    (ha0 : 0 < a0) (hd0 : 0 ≤ d) (hε : 0 < ε) (hqM : ‖q‖ ≤ M)
    (hae : ∀ᵐ r ∂μ, (y r) ^ 2 ≤ 2 * a0⁻¹ * Real.sqrt d * ‖y‖) :
    ∫ r, |q r| * (y r) ^ 2 ∂μ ≤
      ε * d + (2 * a0⁻¹ * ((μ Set.univ) ^ (1 - 1 / p.toReal)).toReal * M) ^ 2 / (4 * ε) *
        ‖y‖ ^ 2 := by
  let K : ℝ := 2 * a0⁻¹ * Real.sqrt d * ‖y‖
  have hK0 : 0 ≤ K := by positivity
  have hint_q : Integrable (fun r ↦ |q r|) μ := ((Lp.memLp q).integrable Fact.out).norm
  have hint_lhs : Integrable (fun r ↦ |q r| * (y r) ^ 2) μ := by
    refine (hint_q.const_mul K).mono'
      (((Lp.aestronglyMeasurable q).norm).mul ((Lp.aestronglyMeasurable y).pow 2)) ?_
    filter_upwards [hae] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)), mul_comm K]
    exact mul_le_mul_of_nonneg_left hr (abs_nonneg _)
  have hint_le : ∫ r, |q r| * (y r) ^ 2 ∂μ ≤ K * ∫ r, |q r| ∂μ := by
    rw [← MeasureTheory.integral_const_mul K]
    refine integral_mono_ae hint_lhs (hint_q.const_mul K) (hae.mono fun r hr ↦ ?_)
    dsimp only; rw [mul_comm K]; exact mul_le_mul_of_nonneg_left hr (abs_nonneg _)
  have hL1a : ∫ r, |q r| ∂μ ≤ ((μ Set.univ) ^ (1 - 1 / p.toReal)).toReal * ‖q‖ := by
    simpa only [Real.norm_eq_abs] using Lp.integral_norm_le_mul_norm q
  have hL1 : ∫ r, |q r| ∂μ ≤ ((μ Set.univ) ^ (1 - 1 / p.toReal)).toReal * M :=
    hL1a.trans (mul_le_mul_of_nonneg_left hqM ENNReal.toReal_nonneg)
  have hy := annulus_young_bound (a0 := a0) (M := ((μ Set.univ) ^ (1 - 1 / p.toReal)).toReal * M)
    (y := ‖y‖) hd0 hε
  rw [← mul_assoc (2 * a0⁻¹)] at hy
  exact (hint_le.trans (mul_le_mul_of_nonneg_left hL1 hK0)).trans
    (hy.trans_eq (by ring))

/-- **Uniform infinitesimal form bound on `(a, b)`**: for `0 < a < b`, `[Fact (1 ≤ p)]`, `ε > 0`,
and `‖q‖ ≤ M`, every `u ∈ H¹₀(a, b)` satisfies
`∫_a^b |q| u² w dr ≤ ε annulusDirichletForm u u + annulusFormBoundConst ε M ‖annulusValL u‖²`. -/
theorem integral_abs_mul_annulusValL_sq_le_of_norm_le {n : ℕ} {a b : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (ha : 0 < a) (hab : a < b) {ε M : ℝ} (hε : 0 < ε)
    {q : Lp ℝ p (radialMeasureOn n a b)} (hqM : ‖q‖ ≤ M) (u : AnnulusH10 a b) :
    ∫ r, |q r| * (annulusValL n a b ha hab u r) ^ 2 ∂(radialMeasureOn n a b) ≤
      ε * annulusDirichletForm n a b u u +
        annulusFormBoundConst n a b p ε M * ‖annulusValL n a b ha hab u‖ ^ 2 := by
  have ha0 : 0 < a ^ (n - 1) := pow_pos ha _
  have hd0 : 0 ≤ annulusDirichletForm n a b u u := annulusDirichletForm_self_nonneg ha.le u
  have hval_bd : ‖TauCeti.W1p.value (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ≤
      Real.sqrt (a ^ (n - 1))⁻¹ * ‖annulusValL n a b ha hab u‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr ha0.le), inv_mul_eq_div, le_div_iff₀ ha0, mul_comm]
    exact mul_norm_value_sq_le_norm_annulusValL_sq (n := n) ha hab u
  have hgrad_bd : ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ≤
      Real.sqrt (a ^ (n - 1))⁻¹ * Real.sqrt (annulusDirichletForm n a b u u) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr ha0.le), Real.sq_sqrt hd0, inv_mul_eq_div,
      le_div_iff₀ ha0, mul_comm]
    exact mul_norm_gradient_sq_le_annulusDirichletForm (n := n) ha u
  have hae_sq : ∀ᵐ r ∂(radialMeasureOn n a b), (annulusValL n a b ha hab u r) ^ 2 ≤
      2 * (a ^ (n - 1))⁻¹ * Real.sqrt (annulusDirichletForm n a b u u) *
        ‖annulusValL n a b ha hab u‖ := by
    have hrep := (Measure.absolutelyContinuous_of_le_smul
      (radialMeasureOn_le_smul_volume (n := n) ha)).ae_eq
        (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab
          (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2))
    filter_upwards [annulusValL_ae ha hab u, hrep] with r hr1 hr2
    rw [hr1, hr2]
    exact (intervalRepresentativeL_sq_le_two_mul_norm_value_mul_norm_gradient hab u
      (projIcc a b hab.le r)).trans (two_mul_le_of_mul_sqrt_le (inv_nonneg.mpr ha0.le)
        (norm_nonneg _) (norm_nonneg _) hval_bd hgrad_bd)
  exact (integral_abs_mul_sq_bound_of_ae_le ha0 hd0 hε hqM hae_sq).trans_eq
    (congrArg (fun c ↦ ε * annulusDirichletForm n a b u u +
      c * ‖annulusValL n a b ha hab u‖ ^ 2) (annulusFormBoundConst_def n a b p ε M).symm)

/-- Single-potential infinitesimal form bound on `(a, b)`. -/
theorem integral_abs_mul_annulusValL_sq_le {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : 0 < a) (hab : a < b) {ε : ℝ} (hε : 0 < ε) (q : Lp ℝ p (radialMeasureOn n a b))
    (u : AnnulusH10 a b) :
    ∫ r, |q r| * (annulusValL n a b ha hab u r) ^ 2 ∂(radialMeasureOn n a b) ≤
      ε * annulusDirichletForm n a b u u +
        annulusFormBoundConst n a b p ε ‖q‖ * ‖annulusValL n a b ha hab u‖ ^ 2 :=
  integral_abs_mul_annulusValL_sq_le_of_norm_le ha hab hε le_rfl u

private lemma annulus_pot_mul_integrable {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : 0 < a) (hab : a < b) (q : Lp ℝ p (radialMeasureOn n a b)) (u v : AnnulusH10 a b) :
    Integrable (fun r ↦ q r * (annulusValL n a b ha hab u r * annulusValL n a b ha hab v r))
      (radialMeasureOn n a b) := by
  refine (((Lp.memLp q).integrable Fact.out).norm.const_mul (‖u‖ * ‖v‖)).mono'
    ((Lp.aestronglyMeasurable q).mul
      ((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _))) ?_
  filter_upwards [ae_abs_annulusValL_le_norm (n := n) ha hab u,
    ae_abs_annulusValL_le_norm (n := n) ha hab v] with r hu hv
  rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_comm (‖u‖ * ‖v‖), Real.norm_eq_abs]; gcongr

private lemma annulus_pot_mul_bound {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : 0 < a) (hab : a < b) (q : Lp ℝ p (radialMeasureOn n a b)) (u v : AnnulusH10 a b) :
    |∫ r, q r * (annulusValL n a b ha hab u r * annulusValL n a b ha hab v r)
        ∂(radialMeasureOn n a b)| ≤
      ((radialMeasureOn n a b Set.univ) ^ (1 - 1 / p.toReal)).toReal * ‖q‖ * ‖u‖ * ‖v‖ := by
  have h1 := Lp.norm_integral_le_of_ae_norm_le_mul (m := radialMeasureOn n a b) q
    (g := fun r ↦ q r * (annulusValL n a b ha hab u r * annulusValL n a b ha hab v r))
    (K := ‖u‖ * ‖v‖) ?_
  · rw [Real.norm_eq_abs] at h1; exact h1.trans_eq (by ring)
  · filter_upwards [ae_abs_annulusValL_le_norm (n := n) ha hab u,
      ae_abs_annulusValL_le_norm (n := n) ha hab v] with r hu hv
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_comm (‖u‖ * ‖v‖), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hu hv (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)

/-- Potential bilinear form `(u, v) ↦ ∫_a^b q(r) u(r) v(r) w(r) dr` on `AnnulusH10 a b`. -/
def annulusPotentialForm {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a) (hab : a < b)
    (q : Lp ℝ p (radialMeasureOn n a b)) : AnnulusH10 a b →L[ℝ] AnnulusH10 a b →L[ℝ] ℝ :=
  weightedLpBilin (annulusValL n a b ha hab)
    (((radialMeasureOn n a b Set.univ) ^ (1 - 1 / p.toReal)).toReal * ‖q‖)
    (annulus_pot_mul_integrable ha hab q) (annulus_pot_mul_bound ha hab q)

/-- Evaluation formula for `annulusPotentialForm`. -/
@[grind =]
theorem annulusPotentialForm_apply {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a)
    (hab : a < b) (q : Lp ℝ p (radialMeasureOn n a b)) (u v : AnnulusH10 a b) :
    annulusPotentialForm ha hab q u v =
      ∫ r, q r * (annulusValL n a b ha hab u r * annulusValL n a b ha hab v r)
        ∂(radialMeasureOn n a b) := by rw [annulusPotentialForm, weightedLpBilin]; rfl

/-- Additivity of `annulusPotentialForm` in the potential `q`. -/
theorem annulusPotentialForm_add {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a)
    (hab : a < b) (q₁ q₂ : Lp ℝ p (radialMeasureOn n a b)) (u v : AnnulusH10 a b) :
    annulusPotentialForm ha hab (q₁ + q₂) u v =
      annulusPotentialForm ha hab q₁ u v + annulusPotentialForm ha hab q₂ u v := by
  simp only [annulusPotentialForm_apply,
    ← integral_add (annulus_pot_mul_integrable ha hab q₁ u v)
      (annulus_pot_mul_integrable ha hab q₂ u v)]
  exact MeasureTheory.integral_congr_ae
    ((coeFn_add_ae q₁ q₂).mono fun r hr ↦ by dsimp only; rw [hr]; ring)

/-- Weighted `L²_w(a, b)` mass form `(u, v) ↦ ⟪annulusValL u, annulusValL v⟫_ℝ` on `AnnulusH10`. -/
def annulusMassForm (n : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    AnnulusH10 a b →L[ℝ] AnnulusH10 a b →L[ℝ] ℝ :=
  ((ContinuousLinearMap.toSesqForm (annulusValL n a b ha hab)).comp
    (annulusValL n a b ha hab) : AnnulusH10 a b →L[ℝ] AnnulusH10 a b →L[ℝ] ℝ)

/-- Evaluation formula for `annulusMassForm`. -/
@[grind =]
theorem annulusMassForm_apply {n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (u v : AnnulusH10 a b) :
    annulusMassForm n a b ha hab u v =
      ⟪annulusValL n a b ha hab u, annulusValL n a b ha hab v⟫_ℝ := by
  simp only [annulusMassForm, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSesqForm_apply_coe, innerSL_apply_apply]

/-- Weighted Schrödinger quadratic form on `AnnulusH10 a b`. -/
def annulusForm {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a) (hab : a < b)
    (q : Lp ℝ p (radialMeasureOn n a b)) : AnnulusH10 a b →L[ℝ] AnnulusH10 a b →L[ℝ] ℝ :=
  annulusDirichletForm n a b + annulusPotentialForm ha hab q

/-- Evaluation formula for `annulusForm`. -/
@[grind =]
theorem annulusForm_apply {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a) (hab : a < b)
    (q : Lp ℝ p (radialMeasureOn n a b)) (u v : AnnulusH10 a b) :
    annulusForm ha hab q u v =
      annulusDirichletForm n a b u v +
        ∫ r, q r * (annulusValL n a b ha hab u r * annulusValL n a b ha hab v r)
          ∂(radialMeasureOn n a b) := by
  simp only [annulusForm, add_apply, annulusPotentialForm_apply]

/-- `annulusForm` is symmetric. -/
theorem annulusForm_symm {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a) (hab : a < b)
    (q : Lp ℝ p (radialMeasureOn n a b)) (u v : AnnulusH10 a b) :
    annulusForm ha hab q u v = annulusForm ha hab q v u := by
  simp only [annulusForm_apply, annulusDirichletForm_symm u v]
  exact congrArg (_ + ·) (MeasureTheory.integral_congr_ae (ae_of_all _ fun r ↦ by ring))

/-- The shifted quadratic form `a_q + μ ⟪·, ·⟫_{L²_w(a,b)}` on `AnnulusH10 a b`. -/
def annulusShiftedForm {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a) (hab : a < b)
    (q : Lp ℝ p (radialMeasureOn n a b)) (μ : ℝ) :
    AnnulusH10 a b →L[ℝ] AnnulusH10 a b →L[ℝ] ℝ :=
  annulusForm ha hab q + μ • annulusMassForm n a b ha hab

/-- Evaluation formula for `annulusShiftedForm`. -/
@[grind =]
theorem annulusShiftedForm_apply {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a)
    (hab : a < b) (q : Lp ℝ p (radialMeasureOn n a b)) (μ : ℝ) (u v : AnnulusH10 a b) :
    annulusShiftedForm ha hab q μ u v =
      annulusForm ha hab q u v +
        μ * ⟪annulusValL n a b ha hab u, annulusValL n a b ha hab v⟫_ℝ := by
  simp only [annulusShiftedForm, add_apply, smul_apply, smul_eq_mul, annulusMassForm_apply]

/-- `annulusShiftedForm` is symmetric. -/
theorem annulusShiftedForm_symm {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a)
    (hab : a < b) (q : Lp ℝ p (radialMeasureOn n a b)) (μ : ℝ) (u v : AnnulusH10 a b) :
    annulusShiftedForm ha hab q μ u v = annulusShiftedForm ha hab q μ v u := by
  rw [annulusShiftedForm_apply, annulusShiftedForm_apply, annulusForm_symm ha hab q u v,
    real_inner_comm]

/-- **Lower semiboundedness and Gårding inequality on `(a, b)`** (uniform on `‖q‖ ≤ M`). -/
theorem annulusForm_lower_bound {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a)
    (hab : a < b) {M : ℝ} {q : Lp ℝ p (radialMeasureOn n a b)} (hqM : ‖q‖ ≤ M)
    (u : AnnulusH10 a b) :
    (1 / 2 : ℝ) * annulusDirichletForm n a b u u ≤
      annulusForm ha hab q u u +
        annulusFormBoundConst n a b p (1 / 2) M * ‖annulusValL n a b ha hab u‖ ^ 2 := by
  have hint := annulus_pot_mul_integrable ha hab q u u
  have hint_abs : Integrable (fun r ↦ |q r| * (annulusValL n a b ha hab u r) ^ 2)
      (radialMeasureOn n a b) :=
    hint.norm.congr (ae_of_all _ fun r ↦ by simp [Real.norm_eq_abs, sq])
  have hpot : -(∫ r, |q r| * (annulusValL n a b ha hab u r) ^ 2 ∂(radialMeasureOn n a b)) ≤
      ∫ r, q r * (annulusValL n a b ha hab u r * annulusValL n a b ha hab u r)
        ∂(radialMeasureOn n a b) := by
    rw [← MeasureTheory.integral_neg]
    refine integral_mono hint_abs.neg hint fun r ↦ ?_
    rw [← sq]; nlinarith [neg_abs_le (q r), sq_nonneg (annulusValL n a b ha hab u r)]
  have hinf := integral_abs_mul_annulusValL_sq_le_of_norm_le ha hab one_half_pos hqM u
  rw [annulusForm_apply]; linarith

/-- **Coercivity of the shifted annulus quadratic form**. -/
theorem isCoercive_annulusShiftedForm {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a)
    (hab : a < b) {M μ : ℝ} {q : Lp ℝ p (radialMeasureOn n a b)} (hqM : ‖q‖ ≤ M)
    (hμ : annulusFormBoundConst n a b p (1 / 2) M + 1 / 2 ≤ μ) :
    IsCoercive (annulusShiftedForm ha hab q μ) := by
  refine ⟨(2 : ℝ)⁻¹ * a ^ (n - 1), mul_pos (by norm_num) (pow_pos ha _), fun u ↦ ?_⟩
  have hlb := annulusForm_lower_bound ha hab hqM u
  have hnorm := norm_sq_annulusH10_le_mul_dirichlet_add_mass (n := n) ha hab u
  have hsh : (1 / 2 : ℝ) * (annulusDirichletForm n a b u u + ‖annulusValL n a b ha hab u‖ ^ 2) ≤
      annulusShiftedForm ha hab q μ u u := by
    rw [annulusShiftedForm_apply, real_inner_self_eq_norm_sq]
    nlinarith [mul_nonneg (show 0 ≤ μ - annulusFormBoundConst n a b p (1 / 2) M - 1 / 2 by
      linarith) (sq_nonneg ‖annulusValL n a b ha hab u‖)]
  calc (2 : ℝ)⁻¹ * a ^ (n - 1) * ‖u‖ * ‖u‖
      = (1 / 2 : ℝ) * (a ^ (n - 1) * ‖u‖ ^ 2) := by ring
    _ ≤ (1 / 2 : ℝ) * (annulusDirichletForm n a b u u + ‖annulusValL n a b ha hab u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _ ≤ annulusShiftedForm ha hab q μ u u := hsh

private def annulusResolventOpAux {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a)
    (hab : a < b) (q : Lp ℝ p (radialMeasureOn n a b)) (μ : ℝ)
    (hcoerc : IsCoercive (annulusShiftedForm ha hab q μ)) :
    Lp ℝ 2 (radialMeasureOn n a b) →L[ℝ] Lp ℝ 2 (radialMeasureOn n a b) :=
  hcoerc.formSolutionOperator (annulusValL n a b ha hab)

/-- The Lax--Milgram resolvent operator on `L²_w(a, b)` associated with `annulusShiftedForm`. -/
def annulusResolventOp {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a) (hab : a < b)
    {M μ : ℝ} {q : Lp ℝ p (radialMeasureOn n a b)} (hqM : ‖q‖ ≤ M)
    (hμ : annulusFormBoundConst n a b p (1 / 2) M + 1 / 2 ≤ μ) :
    Lp ℝ 2 (radialMeasureOn n a b) →L[ℝ] Lp ℝ 2 (radialMeasureOn n a b) :=
  annulusResolventOpAux ha hab q μ (isCoercive_annulusShiftedForm ha hab hqM hμ)

/-- Definitional formula for `annulusResolventOp`. -/
theorem annulusResolventOp_def {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a)
    (hab : a < b) {M μ : ℝ} {q : Lp ℝ p (radialMeasureOn n a b)} (hqM : ‖q‖ ≤ M)
    (hμ : annulusFormBoundConst n a b p (1 / 2) M + 1 / 2 ≤ μ) :
    annulusResolventOp ha hab hqM hμ =
      (isCoercive_annulusShiftedForm ha hab hqM hμ).formSolutionOperator
        (annulusValL n a b ha hab) := by rw [annulusResolventOp, annulusResolventOpAux]

/-- The shifted resolvent `annulusResolventOp` is compact on `L²_w(a, b)`. -/
theorem isCompactOperator_annulusResolventOp {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : 0 < a) (hab : a < b) {M μ : ℝ} {q : Lp ℝ p (radialMeasureOn n a b)} (hqM : ‖q‖ ≤ M)
    (hμ : annulusFormBoundConst n a b p (1 / 2) M + 1 / 2 ≤ μ) :
    IsCompactOperator (annulusResolventOp ha hab hqM hμ) := by
  rw [annulusResolventOp_def]
  exact (isCoercive_annulusShiftedForm ha hab hqM hμ).isCompactOperator_formSolutionOperator
    (isCompactOperator_annulusValL n a b ha hab)

/-- The shifted resolvent `annulusResolventOp` is symmetric (self-adjoint) on `L²_w(a, b)`. -/
theorem isSymmetric_annulusResolventOp {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a)
    (hab : a < b) {M μ : ℝ} {q : Lp ℝ p (radialMeasureOn n a b)} (hqM : ‖q‖ ≤ M)
    (hμ : annulusFormBoundConst n a b p (1 / 2) M + 1 / 2 ≤ μ) :
    LinearMap.IsSymmetric (annulusResolventOp ha hab hqM hμ :
      Lp ℝ 2 (radialMeasureOn n a b) →ₗ[ℝ] Lp ℝ 2 (radialMeasureOn n a b)) := by
  rw [annulusResolventOp_def]
  exact (isCoercive_annulusShiftedForm ha hab hqM hμ).isSymmetric_formSolutionOperator
    (annulusValL n a b ha hab) (annulusShiftedForm_symm ha hab q μ)

/-- **Discrete spectral sequence on `(a, b)`**. -/
theorem annulusForm_exists_spectral_sequence {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : 0 < a) (hab : a < b) {M : ℝ} {q : Lp ℝ p (radialMeasureOn n a b)} (hqM : ‖q‖ ≤ M) :
    let μ := annulusFormBoundConst n a b p (1 / 2) M + 1 / 2
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (radialMeasureOn n a b)))
      (eigval : ℕ → ℝ) (eigvec : ℕ → AnnulusH10 a b),
      Monotone eigval ∧ Tendsto eigval atTop atTop ∧ (∀ k, -μ < eigval k) ∧
      (∀ k, annulusValL n a b ha hab (eigvec k) = basis k) ∧
      (∀ (k : ℕ) (v : AnnulusH10 a b),
        annulusForm ha hab q (eigvec k) v =
          eigval k * ⟪annulusValL n a b ha hab (eigvec k), annulusValL n a b ha hab v⟫_ℝ) := by
  intro μ
  have hcoerc := isCoercive_annulusShiftedForm ha hab hqM (le_refl μ)
  obtain ⟨basis, kappa, eigvec, hk_pos, hk_mono, hk_tend, hval_eq, hEig, _⟩ :=
    hcoerc.exists_hilbertBasis_nat_forall_apply_eq_smul_inner
      (isCompactOperator_annulusValL n a b ha hab) (denseRange_annulusValL n a b ha hab)
      (annulusShiftedForm_symm ha hab q μ) (radialLpOn_not_finiteDimensional ha.le hab)
  refine ⟨basis, fun k ↦ kappa k - μ, eigvec, fun i j hij ↦ sub_le_sub_right (hk_mono hij) μ,
    hk_tend.atTop_add tendsto_const_nhds, fun k ↦ by linarith [hk_pos k], hval_eq, fun k v ↦ ?_⟩
  have heq := hEig k v; rw [annulusShiftedForm_apply] at heq; linarith

/-- Principal eigenvalue `λ_R(q; a, b)` of `-w⁻¹(w y')' + q y = λ y` on `(a, b)`. -/
def annulusFirstEig {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a) (hab : a < b)
    (q : Lp ℝ p (radialMeasureOn n a b)) : ℝ :=
  ‖(isCoercive_annulusShiftedForm ha hab (le_refl ‖q‖)
    (le_refl (annulusFormBoundConst n a b p (1 / 2) ‖q‖ + 1 / 2))).formSolutionOperator
      (annulusValL n a b ha hab)‖⁻¹ - (annulusFormBoundConst n a b p (1 / 2) ‖q‖ + 1 / 2)

/-- Definitional formula for `annulusFirstEig`. -/
theorem annulusFirstEig_def {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a)
    (hab : a < b) (q : Lp ℝ p (radialMeasureOn n a b)) :
    annulusFirstEig ha hab q =
      ‖(isCoercive_annulusShiftedForm ha hab (le_refl ‖q‖)
        (le_refl (annulusFormBoundConst n a b p (1 / 2) ‖q‖ + 1 / 2))).formSolutionOperator
          (annulusValL n a b ha hab)‖⁻¹ -
        (annulusFormBoundConst n a b p (1 / 2) ‖q‖ + 1 / 2) := by rw [annulusFirstEig]

/-- **Rayleigh principle for `annulusFirstEig`**: minimum of `a_q(v, v) / ‖v‖²_{L²_w(a,b)}`. -/
theorem isLeast_rayleighQuotient_annulusFirstEig {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : 0 < a) (hab : a < b) (q : Lp ℝ p (radialMeasureOn n a b)) :
    IsLeast {r : ℝ | ∃ v : AnnulusH10 a b, v ≠ 0 ∧
        annulusForm ha hab q v v / ‖annulusValL n a b ha hab v‖ ^ 2 = r}
      (annulusFirstEig ha hab q) := by
  rw [annulusFirstEig_def]
  exact shifted_isLeast_rayleigh (isCompactOperator_annulusValL n a b ha hab)
    (annulusValL_injective ha hab) (annulusValL_ne_zero n a b ha hab)
    (annulusShiftedForm_symm ha hab q _) (annulusShiftedForm_apply ha hab q _)
    (isCoercive_annulusShiftedForm ha hab (le_refl ‖q‖)
      (le_refl (annulusFormBoundConst n a b p (1 / 2) ‖q‖ + 1 / 2)))

/-- `annulusFirstEig` equals the infimum of the Rayleigh quotients on `AnnulusH10 a b \ {0}`. -/
theorem annulusFirstEig_eq_sInf {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a)
    (hab : a < b) (q : Lp ℝ p (radialMeasureOn n a b)) :
    annulusFirstEig ha hab q =
      sInf {r : ℝ | ∃ v : AnnulusH10 a b, v ≠ 0 ∧
        annulusForm ha hab q v v / ‖annulusValL n a b ha hab v‖ ^ 2 = r} :=
  (isLeast_rayleighQuotient_annulusFirstEig ha hab q).csInf_eq.symm

/-- Attainment of `annulusFirstEig` by a nonzero principal eigenfunction in `AnnulusH10 a b`. -/
theorem exists_annulusFirstEig_eigfun {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a)
    (hab : a < b) (q : Lp ℝ p (radialMeasureOn n a b)) :
    ∃ u : AnnulusH10 a b, u ≠ 0 ∧
      ∀ v : AnnulusH10 a b, annulusForm ha hab q u v =
        annulusFirstEig ha hab q *
          ⟪annulusValL n a b ha hab u, annulusValL n a b ha hab v⟫_ℝ := by
  rw [annulusFirstEig_def]
  exact shifted_exists_eigfun (isCompactOperator_annulusValL n a b ha hab)
    (annulusValL_ne_zero n a b ha hab) (annulusShiftedForm_symm ha hab q _)
    (annulusShiftedForm_apply ha hab q _)
    (isCoercive_annulusShiftedForm ha hab (le_refl ‖q‖)
      (le_refl (annulusFormBoundConst n a b p (1 / 2) ‖q‖ + 1 / 2)))

/-- **Rayleigh lower bound**: `λ_R(q; a, b) ‖v‖²_{L²_w(a,b)} ≤ a_q(v, v)` for all
`v ∈ H¹₀(a, b)`. -/
theorem annulusFirstEig_mul_norm_annulusValL_sq_le {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : 0 < a) (hab : a < b) (q : Lp ℝ p (radialMeasureOn n a b)) (v : AnnulusH10 a b) :
    annulusFirstEig ha hab q * ‖annulusValL n a b ha hab v‖ ^ 2 ≤
      annulusForm ha hab q v v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hpos : 0 < ‖annulusValL n a b ha hab v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h ↦
      hv (annulusValL_injective ha hab (h.trans (map_zero _).symm)))
    exact (le_div_iff₀ hpos).mp
      ((isLeast_rayleighQuotient_annulusFirstEig ha hab q).2 ⟨v, hv, rfl⟩)

/-- Translation invariance of `annulusFirstEig`: adding `c` to `q` shifts `λ_R(q; a, b)` by `c`. -/
theorem annulusFirstEig_add_const {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a)
    (hab : a < b) (q : Lp ℝ p (radialMeasureOn n a b)) (c : ℝ) :
    annulusFirstEig ha hab (q + Lp.const p (radialMeasureOn n a b) c) =
      annulusFirstEig ha hab q + c := by
  refine rayleigh_add_const_eq (a := annulusForm ha hab q)
    (a' := annulusForm ha hab (q + Lp.const p (radialMeasureOn n a b) c))
    (annulusValL_injective ha hab) (isLeast_rayleighQuotient_annulusFirstEig ha hab q)
    (isLeast_rayleighQuotient_annulusFirstEig ha hab (q + Lp.const p (radialMeasureOn n a b) c))
    fun v ↦ ?_
  have h1 : annulusForm ha hab (q + Lp.const p (radialMeasureOn n a b) c) v v =
      annulusForm ha hab q v v +
        annulusPotentialForm ha hab (Lp.const p (radialMeasureOn n a b) c) v v := by
    have hA : annulusForm ha hab (q + Lp.const p (radialMeasureOn n a b) c) v v =
        annulusDirichletForm n a b v v +
          annulusPotentialForm ha hab (q + Lp.const p (radialMeasureOn n a b) c) v v := by
      simp only [annulusForm, add_apply]
    have hB : annulusForm ha hab q v v =
        annulusDirichletForm n a b v v + annulusPotentialForm ha hab q v v := by
      simp only [annulusForm, add_apply]
    have hadd := annulusPotentialForm_add ha hab q (Lp.const p (radialMeasureOn n a b) c) v v
    exact (hA.trans (congrArg _ hadd)).trans
      ((add_assoc _ _ _).symm.trans (congrArg (· + _) hB.symm))
  have hp := annulusPotentialForm_apply ha hab (Lp.const p (radialMeasureOn n a b) c) v v
  have hint : ∫ r, (Lp.const p (radialMeasureOn n a b) c) r *
      (annulusValL n a b ha hab v r * annulusValL n a b ha hab v r) ∂(radialMeasureOn n a b) =
      c * ‖annulusValL n a b ha hab v‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_congr_ae
      ((Lp.coeFn_const p (radialMeasureOn n a b) c).mono fun r hc ↦ by
        dsimp only; rw [hc, Function.const_apply, Real.norm_eq_abs, sq_abs, sq])
  exact h1.trans (congrArg (annulusForm ha hab q v v + ·) (hp.trans hint))

private def annulusTestIncl (a b : ℝ) :
    𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ) →ₗ[ℝ] AnnulusH10 a b where
  toFun φ := ⟨TauCeti.W1p.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2 φ,
    TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  map_add' φ ψ := Subtype.ext (map_add _ φ ψ)
  map_smul' c φ := Subtype.ext (map_smul _ c φ)

private lemma denseRange_annulusTestIncl (a b : ℝ) : DenseRange (annulusTestIncl a b) := by
  intro u; rw [closure_subtype]
  have himg : ((↑) : AnnulusH10 a b → TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) ''
      Set.range (annulusTestIncl a b) =
      Set.range (TauCeti.W1p.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2) := by
    ext w; simp [annulusTestIncl]
  rw [himg, ← TauCeti.coe_w1p0Submodule]; exact u.2

private lemma radialTestFunc_add {n : ℕ} {R : ℝ} (hn : 1 ≤ n)
    (φ ψ : 𝓓((⟨Ioo 0 R, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    radialTestFunc n R hn (φ + ψ) = radialTestFunc n R hn φ + radialTestFunc n R hn ψ := by
  apply radialValL_injective hn; rw [map_add]; apply Lp.ext
  filter_upwards [radialValL_radialTestFunc_ae hn (φ + ψ),
    coeFn_add_ae (radialValL n R hn (radialTestFunc n R hn φ))
      (radialValL n R hn (radialTestFunc n R hn ψ)),
    radialValL_radialTestFunc_ae hn φ, radialValL_radialTestFunc_ae hn ψ] with r ha hc hφ hψ
  rw [ha, hc, hφ, hψ]; rfl

private lemma radialTestFunc_smul {n : ℕ} {R : ℝ} (hn : 1 ≤ n) (c : ℝ)
    (φ : 𝓓((⟨Ioo 0 R, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    radialTestFunc n R hn (c • φ) = c • radialTestFunc n R hn φ := by
  apply radialValL_injective hn; rw [map_smul]; apply Lp.ext
  filter_upwards [radialValL_radialTestFunc_ae hn (c • φ),
    coeFn_smul_ae c (radialValL n R hn (radialTestFunc n R hn φ)),
    radialValL_radialTestFunc_ae hn φ] with r hs hc hφ
  rw [hs, hc, hφ]; rfl

private def annulusTestLift (n : ℕ) (a b R : ℝ) (hn : 1 ≤ n) :
    𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ) →ₗ[ℝ] RadialH10 n R where
  toFun φ := radialTestFunc n R hn (TestFunction.monoCLM ℝ φ)
  map_add' φ ψ := by rw [map_add, radialTestFunc_add]
  map_smul' c φ := by rw [map_smul, RingHom.id_apply, radialTestFunc_smul]

private lemma testFunction_monoCLM_coe {a b R : ℝ} (hΩ : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤
    ⟨Ioo 0 R, isOpen_Ioo⟩) (φ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ((TestFunction.monoCLM ℝ φ : 𝓓((⟨Ioo 0 R, isOpen_Ioo⟩ : Opens ℝ), ℝ)) : ℝ → ℝ) = φ := by
  ext r; simp [TestFunction.monoCLM_apply, hΩ]

private lemma deriv_testFunction_eq_zero_of_notMem {a b : ℝ}
    (φ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ)) {r : ℝ} (hr : r ∉ Ioo a b) :
    deriv (φ : ℝ → ℝ) r = 0 := by
  have hnot : r ∉ tsupport (φ : ℝ → ℝ) := fun hmem ↦ hr (φ.tsupport_subset hmem)
  have hev : (φ : ℝ → ℝ) =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot) fun _ hx ↦
      image_eq_zero_of_notMem_tsupport hx
  exact ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev).deriv

private lemma setIntegral_Ioo_zero_R_eq_Ioo_a_b {n : ℕ} {a b R : ℝ} (ha : 0 ≤ a) (hbR : b ≤ R)
    {f : ℝ → ℝ} (hf : ∀ r, r ∉ Ioo a b → f r = 0) :
    ∫ r in Ioo 0 R, r ^ (n - 1) • f r = ∫ r in Ioo a b, r ^ (n - 1) * f r := by
  have hcongr : EqOn (fun r ↦ r ^ (n - 1) • f r)
      ((Ioo a b).indicator (fun r ↦ r ^ (n - 1) * f r)) (Ioo 0 R) := fun r _ ↦ by
    by_cases hr : r ∈ Ioo a b <;> simp [hr, hf]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
    MeasureTheory.integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Ioo ha hbR)]

private lemma setIntegral_radialWeight_le_const_mul {n : ℕ} {a b : ℝ} (ha : 0 < a)
    {f : ℝ → ℝ} (hf : Continuous f) (hfn : ∀ r, 0 ≤ f r) :
    ∫ r in Ioo a b, r ^ (n - 1) * f r ≤ b ^ (n - 1) * ∫ r in Ioo a b, f r := by
  rw [← MeasureTheory.integral_const_mul]
  exact setIntegral_mono_on
    (((continuous_pow (n - 1)).mul hf).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    ((hf.const_mul _).integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo
    fun r hr ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha.trans hr.1).le hr.2.le _) (hfn r)

private lemma annulusTestIncl_value_norm_sq {a b : ℝ}
    (φ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ‖TauCeti.W1p.value ((annulusTestIncl a b φ : AnnulusH10 a b) :
      TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 = ∫ r in Ioo a b, (φ r) ^ 2 := by
  rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
  exact MeasureTheory.integral_congr_ae
    ((TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
      (p := 2) φ).mono fun r hr ↦ congrArg (· ^ 2) hr)

private lemma annulusTestIncl_gradient_norm_sq {a b : ℝ}
    (φ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ‖TauCeti.W1p.gradient ((annulusTestIncl a b φ : AnnulusH10 a b) :
      TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 =
      ∫ r in Ioo a b, (deriv (φ : ℝ → ℝ) r) ^ 2 := by
  rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  have hae := TauCeti.gradientTestFunctionLp_apply_ae (mu := volume)
    (Omega := ⟨Ioo a b, isOpen_Ioo⟩) 2 φ
  dsimp [annulusTestIncl]; rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
  exact MeasureTheory.integral_congr_ae
    (hae.mono fun r hr ↦ by dsimp only; rw [hr, gradient_eq_deriv', sq_abs])

private lemma norm_annulusTestLift_le {n : ℕ} {a b R : ℝ} (hn : 1 ≤ n) (ha : 0 < a) (hab : a < b)
    (hbR : b ≤ R) (φ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ‖annulusTestLift n a b R hn φ‖ ≤
      Real.sqrt (sphereArea n * b ^ (n - 1)) * ‖annulusTestIncl a b φ‖ := by
  have hΩ : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo 0 R, isOpen_Ioo⟩ := Ioo_subset_Ioo ha.le hbR
  let ψ : 𝓓((⟨Ioo 0 R, isOpen_Ioo⟩ : Opens ℝ), ℝ) := TestFunction.monoCLM ℝ φ
  have hψ : (ψ : ℝ → ℝ) = φ := testFunction_monoCLM_coe hΩ φ
  have hdir_le : radialDirichletForm n R (annulusTestLift n a b R hn φ)
      (annulusTestLift n a b R hn φ) ≤
      b ^ (n - 1) * ‖TauCeti.W1p.gradient ((annulusTestIncl a b φ : AnnulusH10 a b) :
        TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 := by
    rw [annulusTestLift, LinearMap.coe_mk, AddHom.coe_mk, radialDirichletForm_radialTestFunc hn ψ ψ,
      integral_radialMeasure, annulusTestIncl_gradient_norm_sq φ]
    simp_rw [hψ, ← sq]
    rw [setIntegral_Ioo_zero_R_eq_Ioo_a_b ha.le hbR
      (fun r hr ↦ by rw [deriv_testFunction_eq_zero_of_notMem φ hr, zero_pow two_ne_zero])]
    exact setIntegral_radialWeight_le_const_mul ha ((φ.contDiff.continuous_deriv (by simp)).pow 2)
      fun _ ↦ sq_nonneg _
  have hval_le : ‖radialValL n R hn (annulusTestLift n a b R hn φ)‖ ^ 2 ≤
      b ^ (n - 1) * ‖TauCeti.W1p.value ((annulusTestIncl a b φ : AnnulusH10 a b) :
        TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 := by
    rw [annulusTestLift, LinearMap.coe_mk, AddHom.coe_mk, ← Lp.integral_norm_sq_eq_norm_sq]
    have hae : (fun r ↦ ‖radialValL n R hn (radialTestFunc n R hn ψ) r‖ ^ 2) =ᵐ[radialMeasure n R]
        fun r ↦ (φ r) ^ 2 := (radialValL_radialTestFunc_ae hn ψ).mono fun r hr ↦ by
      dsimp only; rw [hr, hψ, Real.norm_eq_abs, sq_abs]
    rw [MeasureTheory.integral_congr_ae hae, integral_radialMeasure,
      setIntegral_Ioo_zero_R_eq_Ioo_a_b ha.le hbR (fun r hr ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hr (φ.tsupport_subset h)),
          zero_pow two_ne_zero]),
      annulusTestIncl_value_norm_sq φ]
    exact setIntegral_radialWeight_le_const_mul ha (φ.continuous.pow 2) fun _ ↦ sq_nonneg _
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (sphereArea_nonneg n) (pow_nonneg (ha.trans hab).le _)),
    norm_sq_radialH10_eq (hn := hn)]
  have hnorm_u : ‖annulusTestIncl a b φ‖ ^ 2 =
      ‖TauCeti.W1p.value ((annulusTestIncl a b φ : AnnulusH10 a b) :
        TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 +
      ‖TauCeti.W1p.gradient ((annulusTestIncl a b φ : AnnulusH10 a b) :
        TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 := by
    change ‖((annulusTestIncl a b φ : AnnulusH10 a b) :
      TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 = _
    exact TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq _
  rw [hnorm_u]; nlinarith [sphereArea_nonneg n]

/-- Continuous zero-extension embedding `H¹₀(a, b) →L[ℝ] H¹_{w,R}(0, R)` for `1 ≤ n` and
`0 < a < b ≤ R`. -/
def annulusExtendL {n : ℕ} {a b R : ℝ} (hn : 1 ≤ n) (ha : 0 < a) (hab : a < b) (hbR : b ≤ R) :
    AnnulusH10 a b →L[ℝ] RadialH10 n R :=
  have _ := ha; have _ := hab; have _ := hbR
  (annulusTestLift n a b R hn).extendOfNorm (annulusTestIncl a b)

/-- Action of `annulusExtendL` on a 1D test function `φ ∈ C_c^∞((a, b))`. -/
theorem annulusExtendL_ofTestFunction {n : ℕ} {a b R : ℝ} (hn : 1 ≤ n) (ha : 0 < a)
    (hab : a < b) (hbR : b ≤ R) (φ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    annulusExtendL hn ha hab hbR
        ⟨TauCeti.W1p.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2 φ,
          TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ =
      radialTestFunc n R hn (TestFunction.monoCLM ℝ φ) := by
  rw [annulusExtendL]
  exact LinearMap.extendOfNorm_eq (denseRange_annulusTestIncl a b)
    ⟨Real.sqrt (sphereArea n * b ^ (n - 1)), norm_annulusTestLift_le hn ha hab hbR⟩ φ

/-- Explicit operator norm bound for `annulusExtendL`. -/
theorem norm_annulusExtendL_le {n : ℕ} {a b R : ℝ} (hn : 1 ≤ n) (ha : 0 < a) (hab : a < b)
    (hbR : b ≤ R) (u : AnnulusH10 a b) :
    ‖annulusExtendL hn ha hab hbR u‖ ≤ Real.sqrt (sphereArea n * b ^ (n - 1)) * ‖u‖ := by
  rw [annulusExtendL]
  exact LinearMap.norm_extendOfNorm_apply_le (denseRange_annulusTestIncl a b) _
    (norm_annulusTestLift_le hn ha hab hbR) u

/-- `radialValL (annulusExtendL hn ha hab hbR u)` equals `(Ioo a b).indicator (annulusValL u)`
`radialMeasure n R`-a.e. -/
theorem radialValL_annulusExtendL_ae {n : ℕ} {a b R : ℝ} (hn : 1 ≤ n) (ha : 0 < a) (hab : a < b)
    (hbR : b ≤ R) (u : AnnulusH10 a b) :
    (radialValL n R hn (annulusExtendL hn ha hab hbR u) : ℝ → ℝ) =ᵐ[radialMeasure n R]
      (Ioo a b).indicator (annulusValL n a b ha hab u : ℝ → ℝ) := by
  have hΩ : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo 0 R, isOpen_Ioo⟩ := Ioo_subset_Ioo ha.le hbR
  let L₁ : AnnulusH10 a b →L[ℝ] Lp ℝ 2 (radialMeasureOn n a b) :=
    (radialRestrictLp ha.le hbR).comp ((radialValL n R hn).comp (annulusExtendL hn ha hab hbR))
  have hL₁ : L₁ = annulusValL n a b ha hab := by
    refine ContinuousLinearMap.coeFn_injective ((denseRange_annulusTestIncl a b).equalizer
      L₁.continuous (annulusValL n a b ha hab).continuous (funext fun φ ↦ ?_))
    apply Lp.ext
    have h1 : (L₁ (annulusTestIncl a b φ) : ℝ → ℝ) =ᵐ[radialMeasureOn n a b] φ := by
      refine (radialRestrictLp_ae ha.le hbR _).trans ?_
      have hac := Measure.absolutelyContinuous_of_le
        (radialMeasureOn_le_radialMeasure (n := n) ha.le hbR)
      filter_upwards [hac.ae_eq (radialValL_radialTestFunc_ae hn (TestFunction.monoCLM ℝ φ))] with
          r hr
      change (radialValL n R hn (annulusExtendL hn ha hab hbR
        ⟨TauCeti.W1p.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2 φ,
          TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩) : ℝ → ℝ) r = φ r
      rw [annulusExtendL_ofTestFunction, hr, testFunction_monoCLM_coe hΩ φ]
    have h2 : (annulusValL n a b ha hab (annulusTestIncl a b φ) : ℝ → ℝ) =ᵐ[
        radialMeasureOn n a b] φ :=
      (annulusValL_ae ha hab _).trans ((Measure.absolutelyContinuous_of_le_smul
        (radialMeasureOn_le_smul_volume ha)).ae_eq (TauCeti.W1p.value_ofTestFunctionₗ_ae φ))
    exact h1.trans h2.symm
  let R_out : Lp ℝ 2 (radialMeasure n R) →L[ℝ]
      Lp ℝ 2 ((radialMeasure n R).restrict (Ioo a b)ᶜ) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
      (by simpa only [one_smul] using Measure.restrict_le_self)
  let L_out : AnnulusH10 a b →L[ℝ] Lp ℝ 2 ((radialMeasure n R).restrict (Ioo a b)ᶜ) :=
    R_out.comp ((radialValL n R hn).comp (annulusExtendL hn ha hab hbR))
  have hL_out : L_out = 0 := by
    refine ContinuousLinearMap.coeFn_injective ((denseRange_annulusTestIncl a b).equalizer
      L_out.continuous continuous_zero (funext fun φ ↦ ?_))
    change R_out (radialValL n R hn (annulusExtendL hn ha hab hbR
      ⟨TauCeti.W1p.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2 φ,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩)) = 0
    rw [annulusExtendL_ofTestFunction]; apply Lp.ext
    have hle : (radialMeasure n R).restrict (Ioo a b)ᶜ ≤ radialMeasure n R :=
      Measure.restrict_le_self
    have h1 := Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top
      (by simpa only [one_smul] using hle)
      (radialValL n R hn (radialTestFunc n R hn (TestFunction.monoCLM ℝ φ)))
    have h2 := (Measure.absolutelyContinuous_of_le hle).ae_eq
      (radialValL_radialTestFunc_ae hn (TestFunction.monoCLM ℝ φ))
    filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioo.compl,
      Lp.coeFn_zero ℝ 2 ((radialMeasure n R).restrict (Ioo a b)ᶜ)] with r hr1 hr2 hrnot hr0
    rw [hr1, hr2, testFunction_monoCLM_coe hΩ φ,
      image_eq_zero_of_notMem_tsupport (fun h ↦ hrnot (φ.tsupport_subset h)), hr0]; rfl
  have hmem : (radialValL n R hn (annulusExtendL hn ha hab hbR u) : ℝ → ℝ) =ᵐ[
      (radialMeasure n R).restrict (Ioo a b) + (radialMeasure n R).restrict (Ioo a b)ᶜ]
      (Ioo a b).indicator (annulusValL n a b ha hab u : ℝ → ℝ) := by
    rw [Filter.EventuallyEq, ae_add_measure_iff]; refine ⟨?_, ?_⟩
    · have h_on : (radialValL n R hn (annulusExtendL hn ha hab hbR u) : ℝ → ℝ) =ᵐ[
          radialMeasureOn n a b] annulusValL n a b ha hab u := by
        have hu := congrArg (fun T : AnnulusH10 a b →L[ℝ] Lp ℝ 2 (radialMeasureOn n a b) ↦ T u) hL₁
        exact (radialRestrictLp_ae ha.le hbR _).symm.trans (by rw [← hu]; rfl)
      have hle' : (radialMeasure n R).restrict (Ioo a b) ≤ radialMeasureOn n a b :=
        (radialMeasureOn_eq_restrict_radialMeasure ha.le hbR).symm.le
      exact EventuallyEq.trans (ae_mono hle' h_on)
        (indicator_ae_eq_restrict measurableSet_Ioo.nullMeasurableSet).symm
    · have hu_out : L_out u = 0 := by rw [hL_out]; rfl
      have h1 := Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top
        (by simpa only [one_smul] using
          (Measure.restrict_le_self : (radialMeasure n R).restrict (Ioo a b)ᶜ ≤ radialMeasure n R))
        (radialValL n R hn (annulusExtendL hn ha hab hbR u))
      have h0 : (L_out u : ℝ → ℝ) =ᵐ[(radialMeasure n R).restrict (Ioo a b)ᶜ] 0 :=
        hu_out ▸ Lp.coeFn_zero ℝ 2 ((radialMeasure n R).restrict (Ioo a b)ᶜ)
      filter_upwards [h1, h0, ae_restrict_mem measurableSet_Ioo.compl] with r hr1 hr0 hrnot
      have heq : (L_out u : ℝ → ℝ) r =
          (R_out (radialValL n R hn (annulusExtendL hn ha hab hbR u)) : ℝ → ℝ) r := rfl
      rw [← hr1, ← heq, hr0, Pi.zero_apply, indicator_of_notMem hrnot]
  rwa [Filter.EventuallyEq, Measure.restrict_add_restrict_compl measurableSet_Ioo] at hmem

/-- On `(a, b)`, `radialValL (annulusExtendL hn ha hab hbR u)` agrees a.e. with `annulusValL u`. -/
theorem radialValL_annulusExtendL_ae_on_Ioo {n : ℕ} {a b R : ℝ} (hn : 1 ≤ n) (ha : 0 < a)
    (hab : a < b) (hbR : b ≤ R) (u : AnnulusH10 a b) :
    (radialValL n R hn (annulusExtendL hn ha hab hbR u) : ℝ → ℝ) =ᵐ[radialMeasureOn n a b]
      annulusValL n a b ha hab u := by
  have h1 := ae_mono (radialMeasureOn_le_radialMeasure ha.le hbR)
    (radialValL_annulusExtendL_ae hn ha hab hbR u)
  have h2 : ∀ᵐ r ∂(radialMeasureOn n a b), r ∈ Ioo a b :=
    (ae_radialMeasureOn_iff ha.le).mpr (ae_of_all _ fun _ hr ↦ hr)
  filter_upwards [h1, h2] with r hr hrI; rw [hr, indicator_of_mem hrI]

/-- Outside `(a, b)`, `radialValL (annulusExtendL hn ha hab hbR u)` vanishes a.e. -/
theorem radialValL_annulusExtendL_ae_zero_notMem {n : ℕ} {a b R : ℝ} (hn : 1 ≤ n) (ha : 0 < a)
    (hab : a < b) (hbR : b ≤ R) (u : AnnulusH10 a b) :
    ∀ᵐ r ∂(radialMeasure n R), r ∉ Ioo a b →
      radialValL n R hn (annulusExtendL hn ha hab hbR u) r = 0 := by
  filter_upwards [radialValL_annulusExtendL_ae hn ha hab hbR u] with r hr hrn
  rw [hr, indicator_of_notMem hrn]

/-- `annulusExtendL` preserves `L²_w` inner products. -/
theorem inner_radialValL_annulusExtendL {n : ℕ} {a b R : ℝ} (hn : 1 ≤ n) (ha : 0 < a)
    (hab : a < b) (hbR : b ≤ R) (u v : AnnulusH10 a b) :
    ⟪radialValL n R hn (annulusExtendL hn ha hab hbR u),
      radialValL n R hn (annulusExtendL hn ha hab hbR v)⟫_ℝ =
      ⟪annulusValL n a b ha hab u, annulusValL n a b ha hab v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  have hae : ∀ᵐ r ∂(radialMeasure n R),
      ⟪radialValL n R hn (annulusExtendL hn ha hab hbR u) r,
        radialValL n R hn (annulusExtendL hn ha hab hbR v) r⟫_ℝ =
      (Ioo a b).indicator (fun r ↦ ⟪annulusValL n a b ha hab u r, annulusValL n a b ha hab v r⟫_ℝ)
        r := by
    filter_upwards [radialValL_annulusExtendL_ae hn ha hab hbR u,
      radialValL_annulusExtendL_ae hn ha hab hbR v] with r hu hv
    rw [hu, hv]; by_cases hr : r ∈ Ioo a b <;> simp [hr]
  rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_indicator measurableSet_Ioo,
    ← radialMeasureOn_eq_restrict_radialMeasure ha.le hbR]

/-- `annulusExtendL` preserves the `L²_w` norm of `annulusValL`. -/
theorem norm_radialValL_annulusExtendL {n : ℕ} {a b R : ℝ} (hn : 1 ≤ n) (ha : 0 < a)
    (hab : a < b) (hbR : b ≤ R) (u : AnnulusH10 a b) :
    ‖radialValL n R hn (annulusExtendL hn ha hab hbR u)‖ = ‖annulusValL n a b ha hab u‖ := by
  have hsq : ‖radialValL n R hn (annulusExtendL hn ha hab hbR u)‖ ^ 2 =
      ‖annulusValL n a b ha hab u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_radialValL_annulusExtendL hn ha hab hbR u u]
  nlinarith [norm_nonneg (radialValL n R hn (annulusExtendL hn ha hab hbR u)),
    norm_nonneg (annulusValL n a b ha hab u)]

/-- `annulusExtendL` preserves Dirichlet energy. -/
theorem radialDirichletForm_annulusExtendL {n : ℕ} {a b R : ℝ} (hn : 1 ≤ n) (ha : 0 < a)
    (hab : a < b) (hbR : b ≤ R) (u v : AnnulusH10 a b) :
    radialDirichletForm n R (annulusExtendL hn ha hab hbR u) (annulusExtendL hn ha hab hbR v) =
      annulusDirichletForm n a b u v := by
  have hΩ : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo 0 R, isOpen_Ioo⟩ := Ioo_subset_Ioo ha.le hbR
  have htest (φ ψ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
      radialDirichletForm n R (annulusExtendL hn ha hab hbR (annulusTestIncl a b φ))
        (annulusExtendL hn ha hab hbR (annulusTestIncl a b ψ)) =
      annulusDirichletForm n a b (annulusTestIncl a b φ) (annulusTestIncl a b ψ) := by
    dsimp only [annulusTestIncl, LinearMap.coe_mk, AddHom.coe_mk]
    rw [annulusExtendL_ofTestFunction, annulusExtendL_ofTestFunction,
      radialDirichletForm_radialTestFunc hn, integral_radialMeasure,
      testFunction_monoCLM_coe hΩ φ, testFunction_monoCLM_coe hΩ ψ,
      setIntegral_Ioo_zero_R_eq_Ioo_a_b ha.le hbR
        (fun r hr ↦ by rw [deriv_testFunction_eq_zero_of_notMem φ hr, zero_mul]),
      annulusDirichletForm_apply]
    have h1 := TauCeti.gradientTestFunctionLp_apply_ae (mu := volume)
      (Omega := ⟨Ioo a b, isOpen_Ioo⟩) 2 φ
    have h2 := TauCeti.gradientTestFunctionLp_apply_ae (mu := volume)
      (Omega := ⟨Ioo a b, isOpen_Ioo⟩) 2 ψ
    rw [← TauCeti.W1p.gradient_ofTestFunctionₗ] at h1 h2
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [h1, h2] with r hr1 hr2
    rw [hr1, hr2, gradient_eq_deriv', gradient_eq_deriv', radialWeight_def]; ring
  have h_right (φ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ)) (w : AnnulusH10 a b) :
      radialDirichletForm n R (annulusExtendL hn ha hab hbR (annulusTestIncl a b φ))
        (annulusExtendL hn ha hab hbR w) =
      annulusDirichletForm n a b (annulusTestIncl a b φ) w :=
    congrFun ((denseRange_annulusTestIncl a b).equalizer
      ((radialDirichletForm n R (annulusExtendL hn ha hab hbR (annulusTestIncl a b φ))).comp
        (annulusExtendL hn ha hab hbR)).continuous
      (annulusDirichletForm n a b (annulusTestIncl a b φ)).continuous (funext (htest φ))) w
  exact congrFun ((denseRange_annulusTestIncl a b).equalizer
    (((radialDirichletForm n R).flip (annulusExtendL hn ha hab hbR v)).comp
      (annulusExtendL hn ha hab hbR)).continuous
    ((annulusDirichletForm n a b).flip v).continuous (funext fun φ ↦ h_right φ v)) u

/-- Potential form identity for `annulusExtendL` via `radialRestrictLp`. -/
theorem radialPotentialForm_annulusExtendL {n : ℕ} {a b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 2 ≤ n) (ha : 0 < a) (hab : a < b) (hbR : b ≤ R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (u v : AnnulusH10 a b) :
    radialPotentialForm hn (ha.trans (hab.trans_le hbR)) hp hpn q
        (annulusExtendL (by omega) ha hab hbR u) (annulusExtendL (by omega) ha hab hbR v) =
      annulusPotentialForm ha hab (radialRestrictLp ha.le hbR q) u v := by
  rw [radialPotentialForm_apply, annulusPotentialForm_apply]
  have hae : ∀ᵐ r ∂(radialMeasure n R),
      q r * (radialValL n R (by omega) (annulusExtendL (by omega) ha hab hbR u) r *
        radialValL n R (by omega) (annulusExtendL (by omega) ha hab hbR v) r) =
      (Ioo a b).indicator (fun r ↦ q r * (annulusValL n a b ha hab u r *
        annulusValL n a b ha hab v r)) r := by
    filter_upwards [radialValL_annulusExtendL_ae (by omega) ha hab hbR u,
      radialValL_annulusExtendL_ae (by omega) ha hab hbR v] with r hu hv
    rw [hu, hv]; by_cases hr : r ∈ Ioo a b <;> simp [hr]
  rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_indicator measurableSet_Ioo,
    ← radialMeasureOn_eq_restrict_radialMeasure ha.le hbR]
  exact MeasureTheory.integral_congr_ae
    ((radialRestrictLp_ae ha.le hbR q).mono fun r hr ↦ congrArg (· * _) hr.symm)

/-- Quadratic form identity for `annulusExtendL` via `radialRestrictLp`. -/
theorem radialForm_annulusExtendL {n : ℕ} {a b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 2 ≤ n) (ha : 0 < a) (hab : a < b) (hbR : b ≤ R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (u v : AnnulusH10 a b) :
    radialForm hn (ha.trans (hab.trans_le hbR)) hp hpn q
        (annulusExtendL (by omega) ha hab hbR u) (annulusExtendL (by omega) ha hab hbR v) =
      annulusForm ha hab (radialRestrictLp ha.le hbR q) u v := by
  have hpot := radialPotentialForm_annulusExtendL hn ha hab hbR hp hpn q u v
  rw [radialPotentialForm_apply, annulusPotentialForm_apply] at hpot
  rw [radialForm_apply, annulusForm_apply,
    radialDirichletForm_annulusExtendL (by omega) ha hab hbR u v]
  exact congrArg (_ + ·) hpot

end Papers.arxiv_2609_16481

end
