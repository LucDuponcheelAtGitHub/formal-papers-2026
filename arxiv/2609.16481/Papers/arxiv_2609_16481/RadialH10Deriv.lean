module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia, "Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching",
arXiv:2609.16481 (v2), https://arxiv.org/abs/2609.16481. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2609_16481.RadialSobolev
public import Papers.arxiv_2609_16481.RadialSpaces
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Interval.Density
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# 1D Radial Weak Derivative, Continuous Representative, and Cutoff Operator (`arXiv:2609.16481`)

One-dimensional Sobolev calculus for the radial Sobolev space $H^1_{w,R}(0, R)$ (`RadialH10 n R`),
constructed under standard Lean axioms from Zhibo Cheng, Yuchao He, Sunan Wang, and Yonghui Xia,
*Finite inverse nodal problems for singular weighted Sturm--Liouville equations: variational
selection and spectral matching* (`arXiv:2609.16481v2`).

## Main declarations

- **1D radial weak derivative**: `radialDerivL`, `norm_radialDerivL_sq_le_radialDirichletForm`,
  `hasWeakLineDerivOn_radialValL`, `hasWeakLineDerivOn_radialValL_Ioo`, `radialGradL_ae`,
  `radialDirichletForm_eq_inner_radialDerivL`, `radialDirichletForm_eq_integral_radialDerivL`,
  `norm_sq_radialH10_eq_1d`, `radialDerivL_radialTestFunc_ae`.
- **Canonical continuous representative on `(0, R]`**: `radialRep`, `radialRep_ae_eq_radialValL`,
  `continuousOn_radialRep`, `absolutelyContinuousOnInterval_radialRep`, `ae_hasDerivAt_radialRep`,
  `abs_radialRep_le`, `radialEvalL`, `tendstoUniformlyOn_radialRep_of_tendsto_weakSpace`.
- **Smooth radial cutoff multiplication**: `radialCutoffMulL`, `radialValL_radialCutoffMulL_ae`,
  `radialRep_radialCutoffMulL`, `radialDerivL_radialCutoffMulL_ae`, `exists_smoothCutoff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16481

open Bornology Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### 1. 1D Radial Weak Derivative `radialDerivL` and Exact Gradient Identity -/

private lemma ae_ne_zero_euclidean {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [ae_iff]; simp [measure_singleton (0 : EuclideanSpace ℝ (Fin n))]

private lemma norm_smul_inv_norm_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (norm_smul_inv_norm hx).le

private lemma abs_inner_unit_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v x : E) : ‖⟪v, ‖x‖⁻¹ • x⟫_ℝ‖ ≤ ‖v‖ :=
  (abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_smul_inv_norm_le_one x))

/-- Radial component `x ↦ ⟪g x, ‖x‖⁻¹ • x⟫` belongs to `L²(B_R)` whenever `g ∈ L²(B_R; ℝⁿ)`. -/
theorem memLp_radialComp {n : ℕ} {R : ℝ} (g : Lp (EuclideanSpace ℝ (Fin n)) 2
    (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n))))) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪g x, ‖x‖⁻¹ • x⟫_ℝ) 2
      (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))) :=
  (Lp.memLp g).mono ((Lp.aestronglyMeasurable g).inner
    (continuous_norm.measurable.inv.smul measurable_id).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ abs_inner_unit_le (g x) x)

private lemma norm_toLp_radialComp_le {n : ℕ} {R : ℝ} (g : Lp (EuclideanSpace ℝ (Fin n)) 2
    (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n))))) :
    ‖(memLp_radialComp g).toLp (fun x ↦ ⟪g x, ‖x‖⁻¹ • x⟫_ℝ)‖ ≤ 1 * ‖g‖ := by
  rw [one_mul]; refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [(memLp_radialComp g).coeFn_toLp] with x hx
  rw [hx]; exact abs_inner_unit_le (g x) x

/-- The 1D radial weak derivative `u' ∈ L²_w(0, R)` of `u ∈ H¹_{w,R}(0, R)` (`1 ≤ n`),
constructed by projecting `x ↦ ⟪∇u(x), x / |x|⟫` onto `radialLpSubspace n R 2`. -/
def radialDerivL (n : ℕ) (R : ℝ) (hn : 1 ≤ n) :
    RadialH10 n R →L[ℝ] Lp ℝ 2 (radialMeasure n R) :=
  let radialComp : Lp (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))) :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ (memLp_radialComp g).toLp (fun x ↦ ⟪g x, ‖x‖⁻¹ • x⟫_ℝ)
        map_add' := fun g₁ g₂ ↦ by
          rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
          filter_upwards [Lp.coeFn_add g₁ g₂] with x hx; rw [hx, Pi.add_apply, inner_add_left]; rfl
        map_smul' := fun c g ↦ by
          rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
          filter_upwards [Lp.coeFn_smul c g] with x hx; simp [hx, real_inner_smul_left] }
      1 norm_toLp_radialComp_le
  ((radialLpEquiv n R 2 hn).symm.toContinuousLinearMap).comp
    (((radialLpSubspace n R 2).toSubmodule.orthogonalProjectionOnto).comp
      (radialComp.comp (radialGradL n R)))

/-- Definitional formula for `radialDerivL` via orthogonal projection onto `radialLpSubspace`. -/
theorem radialDerivL_def (n : ℕ) (R : ℝ) (hn : 1 ≤ n) (u : RadialH10 n R) :
    radialDerivL n R hn u = (radialLpEquiv n R 2 hn).symm
      ((radialLpSubspace n R 2).toSubmodule.orthogonalProjectionOnto
        ((memLp_radialComp (radialGradL n R u)).toLp
          (fun x ↦ ⟪radialGradL n R u x, ‖x‖⁻¹ • x⟫_ℝ))) := by
  rw [radialDerivL]; rfl

/-- Applying `radialLpEmbed` to `radialDerivL u` recovers the orthogonal projection of
`x ↦ ⟪radialGradL u x, ‖x‖⁻¹ • x⟫` onto `radialLpSubspace n R 2`. -/
theorem radialLpEmbed_radialDerivL {n : ℕ} {R : ℝ} (hn : 1 ≤ n) (u : RadialH10 n R) :
    radialLpEmbed n R 2 hn (radialDerivL n R hn u) =
      (radialLpSubspace n R 2).toSubmodule.starProjection
        ((memLp_radialComp (radialGradL n R u)).toLp
          (fun x ↦ ⟪radialGradL n R u x, ‖x‖⁻¹ • x⟫_ℝ)) := by
  rw [radialDerivL_def, radialLpEmbed_radialLpEquiv_symm, Submodule.starProjection_apply]

/-- A priori bound `‖radialDerivL u‖² ≤ radialDirichletForm u u`. -/
theorem norm_radialDerivL_sq_le_radialDirichletForm {n : ℕ} {R : ℝ} (hn : 1 ≤ n)
    (u : RadialH10 n R) : ‖radialDerivL n R hn u‖ ^ 2 ≤ radialDirichletForm n R u u := by
  have hspos : 0 < sphereArea n := sphereArea_pos hn
  have h1 : Real.sqrt (sphereArea n) * ‖radialDerivL n R hn u‖ ≤ ‖radialGradL n R u‖ := by
    calc Real.sqrt (sphereArea n) * ‖radialDerivL n R hn u‖
        = ‖radialLpEmbed n R 2 hn (radialDerivL n R hn u)‖ := by
          rw [norm_radialLpEmbed hn, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
      _ = ‖(radialLpSubspace n R 2).toSubmodule.orthogonalProjectionOnto
            ((memLp_radialComp (radialGradL n R u)).toLp
              (fun x ↦ ⟪radialGradL n R u x, ‖x‖⁻¹ • x⟫_ℝ))‖ := by
          rw [radialLpEmbed_radialDerivL, ← Submodule.coe_orthogonalProjectionOnto_apply]; rfl
      _ ≤ ‖(memLp_radialComp (radialGradL n R u)).toLp
            (fun x ↦ ⟪radialGradL n R u x, ‖x‖⁻¹ • x⟫_ℝ)‖ :=
          Submodule.norm_orthogonalProjectionOnto_apply_le _ _
      _ ≤ ‖radialGradL n R u‖ := by simpa using norm_toLp_radialComp_le (radialGradL n R u)
  have hsq := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, Real.sq_sqrt hspos.le, norm_grad_sq_eq_sphereArea_mul_radialDirichletForm hn] at hsq
  exact le_of_mul_le_mul_left hsq hspos

private lemma aestronglyMeasurable_Ioo_of_lp_radialMeasure {n : ℕ} {R a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ R) (f : Lp ℝ 2 (radialMeasure n R)) :
    AEStronglyMeasurable (f : ℝ → ℝ) (volume.restrict (Ioo a b)) := by
  obtain ⟨g, hg_sm, hg_ae⟩ := Lp.aestronglyMeasurable f
  refine ⟨g, hg_sm, (ae_restrict_iff' measurableSet_Ioo).mpr ?_⟩
  filter_upwards [ae_radialMeasure_iff.mp hg_ae] with r hr hrab
  exact hr ⟨lt_of_le_of_lt ha hrab.1, lt_of_lt_of_le hrab.2 hb⟩

private lemma memLp_Ioo_of_lp_radialMeasure {n : ℕ} {R a b : ℝ}
    (ha : 0 < a) (hb : b ≤ R) (f : Lp ℝ 2 (radialMeasure n R)) :
    MemLp (f : ℝ → ℝ) 2 (volume.restrict (Ioo a b)) := by
  have hsm := aestronglyMeasurable_Ioo_of_lp_radialMeasure ha.le hb f
  rw [memLp_two_iff_integrable_sq hsm]
  have hsq : IntegrableOn (fun r ↦ r ^ (n - 1) * (f r) ^ 2) (Ioo 0 R) := by
    simpa [smul_eq_mul, Real.norm_eq_abs, sq_abs] using
      (integrable_radialMeasureOn_iff (n := n) (a := 0) (b := R) le_rfl).mp
        (Lp.memLp f).integrable_sq
  have hap : 0 < a ^ (n - 1) := pow_pos ha _
  refine ((hsq.mono_set (Ioo_subset_Ioo ha.le hb)).const_mul (a ^ (n - 1))⁻¹).mono' (hsm.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_le_mul_iff_right₀ hap, ← mul_assoc,
    mul_inv_cancel₀ hap.ne', one_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hr.1.le _) (sq_nonneg _)

private lemma integrableOn_Ioo_of_lp_radialMeasure {n : ℕ} {R a b : ℝ}
    (ha : 0 < a) (hb : b ≤ R) (f : Lp ℝ 2 (radialMeasure n R)) :
    IntegrableOn (f : ℝ → ℝ) (Ioo a b) volume := by
  let _ : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  exact (memLp_Ioo_of_lp_radialMeasure ha hb f).integrable one_le_two

private lemma locallyIntegrableOn_Ioo_of_lp_radialMeasure {n : ℕ} {R : ℝ}
    (f : Lp ℝ 2 (radialMeasure n R)) : LocallyIntegrableOn (f : ℝ → ℝ) (Ioo 0 R) volume :=
  fun r hr ↦ ⟨Ioo (r / 2) R, nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith [hr.1]) hr.2),
    integrableOn_Ioo_of_lp_radialMeasure (by linarith [hr.1]) le_rfl f⟩

private lemma contDiff_comp_norm_of_const_near_zero {n : ℕ} {g : ℝ → ℝ} {δ : ℝ}
    (hg : ContDiff ℝ ∞ g) (hδ : 0 < δ) (hconst : ∀ r ∈ Metric.ball (0 : ℝ) δ, g r = g 0) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) := by
  rw [contDiff_iff_contDiffAt]; intro x
  rcases eq_or_ne x 0 with rfl | hx
  · refine (contDiffAt_const (c := g 0)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hδ] with y hy
    exact hconst ‖y‖ (by simpa [Metric.mem_ball, dist_zero_right] using mem_ball_zero_iff.mp hy)
  · exact hg.contDiffAt.comp x (contDiffAt_norm ℝ hx)

private lemma hasGradientAt_norm_of_ne_zero {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) (‖x‖⁻¹ • x) x := by
  have hnorm : ‖x‖ ≠ 0 := (norm_pos_iff.mpr hx).ne'
  have hcomp := (HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
    (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnorm))
    (by simpa using TauCeti.hasGradientAt_mul_norm_sq_add 2 0 x)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (Real.sqrt_sq (norm_nonneg y)).symm)
  rwa [Real.sqrt_sq (norm_nonneg x), smul_smul,
    show 1 / (2 * ‖x‖) * 2 = ‖x‖⁻¹ by field_simp [hnorm]] at hcomp

private lemma integrable_mul_of_integrableOn_ball {n : ℕ} {R : ℝ}
    {h k : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : IntegrableOn h (radialBall n R : Set (EuclideanSpace ℝ (Fin n))) volume)
    (hk : Continuous k)
    (hk_supp : tsupport k ⊆ (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))) :
    Integrable (fun x ↦ k x * h x) volume := by
  rw [← integrableOn_iff_integrable_of_support_subset
    (fun x hx ↦ hk_supp (subset_tsupport _ (fun h0 ↦ hx (by simp [h0]))))]
  have hk_cpt : HasCompactSupport k := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 (max R 0)) fun x hx ↦ mem_closedBall_zero_iff.mpr
      ((mem_radialBall_iff.mp (hk_supp (subset_tsupport _ hx))).le.trans (le_max_left _ _))
  obtain ⟨C, hC⟩ := hk.norm.bddAbove_range_of_hasCompactSupport hk_cpt.norm
  exact hh.bdd_mul hk.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC ⟨x, rfl⟩)

private lemma contDiff_inv_pow_mul_test {R : ℝ} (k : ℕ)
    (φ : 𝓓((⟨Ioo 0 R, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ContDiff ℝ ∞ (fun r : ℝ ↦ if 0 < r then (r ^ k)⁻¹ * (φ : ℝ → ℝ) r else 0) := by
  rw [contDiff_iff_contDiffAt]; intro r
  rcases lt_or_ge 0 r with hr | hr
  · refine ((ContDiffAt.inv (contDiffAt_id.pow k) (pow_ne_zero k hr.ne')).mul
      φ.contDiff.contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with s hs; exact ite_eq_left_iff.mpr fun h ↦ absurd hs h
  · have hr0 : r ∉ tsupport (φ : ℝ → ℝ) := fun h ↦ hr.not_gt (φ.tsupport_subset h).1
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport (φ : ℝ → ℝ)).isOpen_compl.mem_nhds hr0] with s hs
    rw [image_eq_zero_of_notMem_tsupport hs]; simp

private lemma lineDeriv_eq_zero_of_notMem_tsupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {x v : E} (hx : x ∉ tsupport f) :
    lineDeriv ℝ f x v = 0 := by
  have hloc : f =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem
    ((isClosed_tsupport f).isOpen_compl.mem_nhds hx) fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
  rw [(hf.differentiable (by simp) x).lineDeriv_eq_fderiv, hloc.fderiv_eq]; simp

/-- `radialDerivL u` is the 1D weak derivative of `radialValL u` on `(0, R)`. -/
theorem hasWeakLineDerivOn_radialValL {n : ℕ} {R : ℝ} (hn : 1 ≤ n) (u : RadialH10 n R) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 R, isOpen_Ioo⟩
      (radialValL n R hn u : ℝ → ℝ) (radialDerivL n R hn u : ℝ → ℝ) 1 := by
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, locallyIntegrableOn_Ioo_of_lp_radialMeasure _,
    locallyIntegrableOn_Ioo_of_lp_radialMeasure _, fun φ ↦ ?_⟩
  have h0_notMem : (0 : ℝ) ∉ tsupport (φ : ℝ → ℝ) := fun h ↦ (φ.tsupport_subset h).1.false
  obtain ⟨δ, hδ, hδ_ball⟩ :=
    Metric.isOpen_iff.mp (isClosed_tsupport (φ : ℝ → ℝ)).isOpen_compl 0 h0_notMem
  let f : ℝ → ℝ := fun r ↦ if 0 < r then (r ^ n)⁻¹ * (φ : ℝ → ℝ) r else 0
  let ψ : ℝ → ℝ := fun r ↦ if 0 < r then (r ^ (n - 1))⁻¹ * (φ : ℝ → ℝ) r else 0
  have hf_smooth : ContDiff ℝ ∞ f := contDiff_inv_pow_mul_test n φ
  have hf_deriv : ∀ r, 0 < r →
      deriv f r = -(n : ℝ) * (r ^ (n + 1))⁻¹ * φ r + (r ^ n)⁻¹ * deriv (φ : ℝ → ℝ) r := by
    intro r hr
    have hpow : HasDerivAt (fun s : ℝ ↦ (s ^ n)⁻¹) (-(n : ℝ) * (r ^ (n + 1))⁻¹) r := by
      refine ((hasDerivAt_pow n r).inv (pow_ne_zero n hr.ne')).congr_deriv ?_
      have hn1 : r ^ (n - 1) * r = r ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [pow_succ r n, pow_two]; field_simp [hr.ne']; rw [hn1]
    refine ((hpow.mul ((φ.contDiff.differentiable (by simp) r).hasDerivAt)).congr_of_eventuallyEq
      ?_).deriv
    filter_upwards [Ioi_mem_nhds hr] with s hs; exact ite_eq_left_iff.mpr fun h ↦ absurd hs h
  have hf_tsup : tsupport f ⊆ Ioo 0 R := by
    refine (closure_minimal (fun r hr ↦ ?_) (isClosed_tsupport (φ : ℝ → ℝ))).trans φ.tsupport_subset
    dsimp only [Function.mem_support, f] at hr
    by_contra hnot; simp [image_eq_zero_of_notMem_tsupport hnot] at hr
  have hf_norm_smooth : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖x‖) :=
    contDiff_comp_norm_of_const_near_zero hf_smooth hδ fun r hr ↦ by
      have hφr : (φ : ℝ → ℝ) r = 0 := image_eq_zero_of_notMem_tsupport (hδ_ball hr)
      have hφ0 : (φ : ℝ → ℝ) 0 = 0 := image_eq_zero_of_notMem_tsupport h0_notMem
      dsimp [f]; split_ifs <;> simp [hφr, hφ0]
  have hf_norm_tsup : tsupport (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖x‖) ⊆
      (radialBall n R : Set (EuclideanSpace ℝ (Fin n))) := by
    have hcl : tsupport (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖x‖) ⊆ norm ⁻¹' tsupport f :=
      closure_minimal (fun x hx ↦ subset_tsupport f (a := ‖x‖) hx)
        ((isClosed_tsupport f).preimage continuous_norm)
    exact fun x hx ↦ mem_radialBall_iff.mpr (hf_tsup (hcl hx)).2
  let X : Fin n → 𝓓(radialBall n R, ℝ) := fun i ↦
    { toFun := fun x ↦ f ‖x‖ * x.ofLp i
      contDiff' := hf_norm_smooth.mul (EuclideanSpace.proj (ι := Fin n) (𝕜 := ℝ) i).contDiff
      hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall 0 (max R 0)) fun x hx ↦ mem_closedBall_zero_iff.mpr
          ((mem_radialBall_iff.mp (hf_norm_tsup (tsupport_mul_subset_left
            (f := fun x ↦ f ‖x‖) (g := fun x ↦ x.ofLp i) (subset_tsupport _ hx)))).le.trans
            (le_max_left _ _))
      tsupport_subset' := (tsupport_mul_subset_left (f := fun x ↦ f ‖x‖)
        (g := fun x ↦ x.ofLp i)).trans hf_norm_tsup }
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let uv : TauCeti.W1p volume (radialBall n R) 2 := (u : TauCeti.W1p0 volume (radialBall n R) 2)
  have hsum : (∑ i : Fin n,
      ∫ x, lineDeriv ℝ (X i : EuclideanSpace ℝ (Fin n) → ℝ) x (b i) * TauCeti.W1p.value uv x) =
      -∑ i : Fin n,
        ∫ x, (X i : EuclideanSpace ℝ (Fin n) → ℝ) x * ⟪TauCeti.W1p.gradient uv x, b i⟫_ℝ := by
    simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [smul_eq_mul, innerSL_apply_apply] using
      ((TauCeti.W1p.hasWeakFDerivOn uv).hasWeakLineDerivOn
        (b i)).integral_lineDeriv_smul_eq_neg_integral_smul (X i)
  have hfin : IsFiniteMeasure (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by simpa using (isBounded_radialBall n R).measure_lt_top⟩
  have hIntL : ∀ i : Fin n, Integrable
      (fun x ↦ lineDeriv ℝ (X i : EuclideanSpace ℝ (Fin n) → ℝ) x (b i) * TauCeti.W1p.value uv x)
      volume := fun i ↦ by
    have hcont : Continuous (fun x ↦ lineDeriv ℝ (X i : EuclideanSpace ℝ (Fin n) → ℝ) x (b i)) :=
      (funext fun x ↦ ((X i).contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv) ▸
        ((X i).contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    have hts : tsupport (fun x ↦ lineDeriv ℝ (X i : EuclideanSpace ℝ (Fin n) → ℝ) x (b i)) ⊆
        (radialBall n R : Set (EuclideanSpace ℝ (Fin n))) :=
      (closure_minimal (fun x hx ↦ by
        by_contra hnot; exact hx (lineDeriv_eq_zero_of_notMem_tsupport (X i).contDiff hnot))
        (isClosed_tsupport _)).trans (X i).tsupport_subset
    exact integrable_mul_of_integrableOn_ball
      ((Lp.memLp (TauCeti.W1p.value uv)).integrable one_le_two) hcont hts
  have hIntR : ∀ i : Fin n, Integrable
      (fun x ↦ (X i : EuclideanSpace ℝ (Fin n) → ℝ) x * ⟪TauCeti.W1p.gradient uv x, b i⟫_ℝ)
      volume := fun i ↦ integrable_mul_of_integrableOn_ball
    (((Lp.memLp (TauCeti.W1p.gradient uv)).integrable one_le_two).inner_const (b i))
    (X i).continuous (X i).tsupport_subset
  rw [← integral_finsetSum _ (fun i _ ↦ hIntL i),
    ← integral_finsetSum _ (fun i _ ↦ hIntR i)] at hsum
  have hdiv_ae : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume,
      (∑ i : Fin n, lineDeriv ℝ (X i : EuclideanSpace ℝ (Fin n) → ℝ) x (b i)) =
        if 0 < ‖x‖ then (‖x‖ ^ (n - 1))⁻¹ * deriv (φ : ℝ → ℝ) ‖x‖ else 0 := by
    filter_upwards [ae_ne_zero_euclidean hn] with x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hnx h]
    have hf_fderiv := (((hf_smooth.differentiable (by simp) ‖x‖).hasDerivAt.comp_hasGradientAt
      (hasGradientAt_norm_of_ne_zero hx))).hasFDerivAt
    have hX_deriv : ∀ i : Fin n, lineDeriv ℝ (X i : EuclideanSpace ℝ (Fin n) → ℝ) x (b i) =
        f ‖x‖ + deriv f ‖x‖ * ‖x‖⁻¹ * x.ofLp i ^ 2 := fun i ↦ by
      have hX_eq : (X i : EuclideanSpace ℝ (Fin n) → ℝ) =
          (f ∘ norm) * ⇑(EuclideanSpace.proj (ι := Fin n) (𝕜 := ℝ) i) := rfl
      have hX_fderiv :=
        hf_fderiv.mul ((EuclideanSpace.proj (ι := Fin n) (𝕜 := ℝ) i).hasFDerivAt (x := x))
      rw [((X i).contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv (v := b i),
        hX_eq, hX_fderiv.fderiv]
      have hbi : (b i).ofLp i = 1 := by simp [b, EuclideanSpace.basisFun_apply]
      have hinner : ⟪‖x‖⁻¹ • x, b i⟫_ℝ = ‖x‖⁻¹ * x.ofLp i := by
        rw [real_inner_comm, real_inner_smul_right, EuclideanSpace.basisFun_inner]
      simp only [add_apply, smul_apply, EuclideanSpace.coe_proj,
        InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_eq_mul,
        Function.comp_apply, hbi, hinner]; ring
    simp_rw [hX_deriv, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hsq : ∑ i : Fin n, x.ofLp i ^ 2 = ‖x‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq x).symm
    have hpow1 : ‖x‖ ^ n = ‖x‖ ^ (n - 1) * ‖x‖ := by rw [← pow_succ, Nat.sub_add_cancel hn]
    have hpow2 : ‖x‖ ^ (n + 1) = ‖x‖ ^ (n - 1) * ‖x‖ * ‖x‖ := by rw [pow_succ, hpow1]
    rw [hsq, hf_deriv ‖x‖ hnx]; dsimp [f]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hnx h, hpow1, hpow2]
    field_simp [hnx.ne', pow_ne_zero (n - 1) hnx.ne']; ring
  let d : ℝ → ℝ := fun r ↦ if 0 < r then (r ^ (n - 1))⁻¹ * deriv (φ : ℝ → ℝ) r else 0
  have hline_eq : ∀ r, lineDeriv ℝ (φ : ℝ → ℝ) r 1 = deriv (φ : ℝ → ℝ) r := fun r ↦ by
    rw [((φ.contDiff.differentiable (by simp) r).lineDeriv_eq_fderiv),
      (φ.contDiff.differentiable (by simp) r).hasDerivAt.hasFDerivAt.fderiv]; simp
  have hLHS : (∫ x, ∑ i : Fin n,
      lineDeriv ℝ (X i : EuclideanSpace ℝ (Fin n) → ℝ) x (b i) * TauCeti.W1p.value uv x) =
      sphereArea n * ∫ r, lineDeriv ℝ (φ : ℝ → ℝ) r 1 • radialValL n R hn u r := by
    have hsupp : ∀ x ∉ (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
        (∑ i : Fin n, lineDeriv ℝ (X i : EuclideanSpace ℝ (Fin n) → ℝ) x (b i) *
          TauCeti.W1p.value uv x) = 0 := fun x hx ↦ Finset.sum_eq_zero fun i _ ↦ by
      rw [lineDeriv_eq_zero_of_notMem_tsupport (X i).contDiff
        (fun h ↦ hx ((X i).tsupport_subset h)), zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    have hball_eq : ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
        ∑ i : Fin n, lineDeriv ℝ (X i : EuclideanSpace ℝ (Fin n) → ℝ) x (b i) *
          TauCeti.W1p.value uv x =
        ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
          d ‖x‖ * radialValL n R hn u ‖x‖ := by
      refine setIntegral_congr_ae measurableSet_ball ?_
      filter_upwards [hdiv_ae,
        (ae_restrict_iff' measurableSet_ball).mp (radialValL_ae (hn := hn) u)] with x hdx hvx hxb
      dsimp only [uv]; simp_rw [← Finset.sum_mul, hdx, hvx hxb]; rfl
    rw [hball_eq, setIntegral_ball_comp_norm_eq hn R (fun r ↦ d r * radialValL n R hn u r),
      smul_eq_mul, integral_radialMeasure]
    congr 1; rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    by_cases hr : r ∈ Ioo 0 R
    · simp only [indicator_of_mem hr, smul_eq_mul, d, ite_eq_left_iff.mpr fun h ↦ absurd hr.1 h,
        hline_eq r]; field_simp [pow_ne_zero (n - 1) hr.1.ne']
    · have hφ'0 : deriv (φ : ℝ → ℝ) r = 0 :=
        Function.notMem_support.mp fun h ↦ hr (φ.tsupport_subset (support_deriv_subset h))
      simp [indicator_of_notMem hr, hline_eq r, hφ'0]
  have hψ_cpt : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun r hr ↦ by
      dsimp only [Function.mem_support, ψ] at hr
      by_contra h0; exact hr (by simp [image_eq_zero_of_notMem_tsupport h0])
  have hψ_mem : MemLp ψ 2 (radialMeasure n R) :=
    (contDiff_inv_pow_mul_test (n - 1) φ).continuous.memLp_of_hasCompactSupport hψ_cpt
  let ψLp : Lp ℝ 2 (radialMeasure n R) := hψ_mem.toLp ψ
  let compLp : Lp ℝ 2 (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))) :=
    (memLp_radialComp (radialGradL n R u)).toLp (fun y ↦ ⟪radialGradL n R u y, ‖y‖⁻¹ • y⟫_ℝ)
  have hRHS : (∫ x, ∑ i : Fin n,
      (X i : EuclideanSpace ℝ (Fin n) → ℝ) x * ⟪TauCeti.W1p.gradient uv x, b i⟫_ℝ) =
      sphereArea n * ∫ r, (φ : ℝ → ℝ) r • radialDerivL n R hn u r := by
    have hsupp : ∀ x ∉ (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
        (∑ i : Fin n, (X i : EuclideanSpace ℝ (Fin n) → ℝ) x *
          ⟪TauCeti.W1p.gradient uv x, b i⟫_ℝ) = 0 := fun x hx ↦ Finset.sum_eq_zero fun i _ ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx ((X i).tsupport_subset h)), zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    have hball_eq : ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
        ∑ i : Fin n, (X i : EuclideanSpace ℝ (Fin n) → ℝ) x * ⟪TauCeti.W1p.gradient uv x, b i⟫_ℝ =
        ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
          (radialLpEmbed n R 2 hn ψLp : EuclideanSpace ℝ (Fin n) → ℝ) x *
            (compLp : EuclideanSpace ℝ (Fin n) → ℝ) x := by
      refine setIntegral_congr_ae measurableSet_ball ?_
      have hψ_ae := (radialLpEmbed_ae hn ψLp).trans
        ((ae_comp_norm_ball_iff hn R (fun r ↦ ψLp r = ψ r)).mpr hψ_mem.coeFn_toLp)
      filter_upwards [ae_ne_zero_euclidean hn, (ae_restrict_iff' measurableSet_ball).mp hψ_ae,
        (ae_restrict_iff' measurableSet_ball).mp
          (memLp_radialComp (radialGradL n R u)).coeFn_toLp] with x hx hψx hcx hxb
      rw [hψx hxb, hcx hxb, ← radialGradL_apply u]
      have hsum_i : ∑ i : Fin n, (X i : EuclideanSpace ℝ (Fin n) → ℝ) x *
          ⟪radialGradL n R u x, b i⟫_ℝ = f ‖x‖ * ⟪radialGradL n R u x, x⟫_ℝ := by
        have hX_eq : ∀ i : Fin n, (X i : EuclideanSpace ℝ (Fin n) → ℝ) x = f ‖x‖ * x.ofLp i :=
          fun _ ↦ rfl
        simp_rw [hX_eq, mul_assoc, ← Finset.mul_sum]; congr 1
        have hrepr : ∑ i : Fin n, x.ofLp i • b i = x := by
          simpa [b, EuclideanSpace.basisFun_repr] using b.sum_repr x
        calc ∑ i : Fin n, x.ofLp i * ⟪radialGradL n R u x, b i⟫_ℝ
            = ∑ i : Fin n, ⟪radialGradL n R u x, x.ofLp i • b i⟫_ℝ :=
              Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_right _ _ _).symm
          _ = ⟪radialGradL n R u x, ∑ i : Fin n, x.ofLp i • b i⟫_ℝ := (inner_sum _ _ _).symm
          _ = ⟪radialGradL n R u x, x⟫_ℝ := by rw [hrepr]
      rw [hsum_i]
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hpow : ‖x‖ ^ n = ‖x‖ ^ (n - 1) * ‖x‖ := by rw [← pow_succ, Nat.sub_add_cancel hn]
      dsimp [f, ψ]
      simp only [ite_eq_left_iff.mpr fun h ↦ absurd hnx h, hpow, mul_inv, real_inner_smul_right]
      ring
    have hL2 : ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
        (radialLpEmbed n R 2 hn ψLp : EuclideanSpace ℝ (Fin n) → ℝ) x *
          (compLp : EuclideanSpace ℝ (Fin n) → ℝ) x = ⟪compLp, radialLpEmbed n R 2 hn ψLp⟫_ℝ := by
      rw [L2.inner_def]; exact setIntegral_congr_ae measurableSet_ball
        (ae_of_all _ fun x _ ↦ by rw [RCLike.inner_apply, conj_trivial])
    have hproj : ⟪compLp, radialLpEmbed n R 2 hn ψLp⟫_ℝ =
        ⟪radialLpEmbed n R 2 hn (radialDerivL n R hn u), radialLpEmbed n R 2 hn ψLp⟫_ℝ :=
      eq_of_sub_eq_zero <| by
        rw [← inner_sub_left, radialLpEmbed_radialDerivL]
        exact Submodule.starProjection_inner_eq_zero _ _ (radialLpEmbed_mem_radialLpSubspace hn ψLp)
    rw [hball_eq, hL2, hproj, inner_radialLpEmbed hn, L2.inner_def]; congr 1
    rw [MeasureTheory.integral_congr_ae (hψ_mem.coeFn_toLp.mono fun r hr ↦ by
        rw [hr, RCLike.inner_apply, conj_trivial, mul_comm]),
      integral_radialMeasure, ← MeasureTheory.integral_indicator measurableSet_Ioo]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    by_cases hr : r ∈ Ioo 0 R
    · simp only [indicator_of_mem hr, smul_eq_mul, ψ, ite_eq_left_iff.mpr fun h ↦ absurd hr.1 h]
      field_simp [pow_ne_zero (n - 1) hr.1.ne']
    · have hφ0 : (φ : ℝ → ℝ) r = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hr (φ.tsupport_subset h)
      simp [indicator_of_notMem hr, hφ0]
  rw [hLHS, hRHS, ← mul_neg] at hsum
  exact mul_left_cancel₀ (sphereArea_pos hn).ne' hsum

/-- Restriction of `hasWeakLineDerivOn_radialValL` to any subinterval `(a, b) ⊆ (0, R)`. -/
theorem hasWeakLineDerivOn_radialValL_Ioo {n : ℕ} {R a b : ℝ} (hn : 1 ≤ n)
    (ha : 0 ≤ a) (hb : b ≤ R) (u : RadialH10 n R) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (radialValL n R hn u : ℝ → ℝ) (radialDerivL n R hn u : ℝ → ℝ) 1 :=
  (hasWeakLineDerivOn_radialValL hn u).mono (Ioo_subset_Ioo ha hb)

private lemma integral_Ioo_mul_indicator {n : ℕ} {R a b : ℝ} (ha : 0 ≤ a) (hbR : b ≤ R)
    (h : ℝ → ℝ) :
    ∫ r in Ioo 0 R, r ^ (n - 1) • (Ioo a b).indicator h r =
      ∫ r in Ioo a b, r ^ (n - 1) * h r := by
  calc ∫ r in Ioo 0 R, r ^ (n - 1) • (Ioo a b).indicator h r
      = ∫ r in Ioo 0 R, (Ioo a b).indicator (fun s ↦ s ^ (n - 1) * h s) r :=
        setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
          by_cases hr : r ∈ Ioo a b <;> simp [hr, smul_eq_mul]
    _ = ∫ r in Ioo a b, r ^ (n - 1) * h r := by
        rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (Ioo_subset_Ioo ha hbR)]

private lemma setIntegral_norm_sq_annulus_le {n : ℕ} {R a b : ℝ} {F : Type*}
    [NormedAddCommGroup F] (hn : 1 ≤ n) (ha : 0 < a) (hbR : b ≤ R)
    (U : Opens (EuclideanSpace ℝ (Fin n)))
    (hU_eq : (U : Set (EuclideanSpace ℝ (Fin n))) = {x | a < ‖x‖ ∧ ‖x‖ < b})
    {h : EuclideanSpace ℝ (Fin n) → F} {g : ℝ → ℝ}
    (hh_sm : AEStronglyMeasurable h (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))))
    (hg_int : IntegrableOn (fun r ↦ g r ^ 2) (Ioo a b) volume)
    (hle : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))), ‖h x‖ ≤ |g ‖x‖|) :
    IntegrableOn (fun x ↦ ‖h x‖ ^ 2) (U : Set (EuclideanSpace ℝ (Fin n))) volume ∧
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))), ‖h x‖ ^ 2 ≤
        sphereArea n * max b 0 ^ (n - 1) * ∫ r in Ioo a b, g r ^ 2 := by
  have hU_sub : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (radialBall n R : Set (EuclideanSpace ℝ (Fin n))) := fun x hx ↦ by
    rw [hU_eq] at hx; exact mem_radialBall_iff.mpr (hx.2.trans_le hbR)
  let G : ℝ → ℝ := (Ioo a b).indicator (fun r ↦ g r ^ 2)
  have hpow_int : IntegrableOn (fun r ↦ r ^ (n - 1) * g r ^ 2) (Ioo a b) := by
    refine (hg_int.const_mul (max b 0 ^ (n - 1))).mono'
      (((continuousOn_pow (n - 1)).aestronglyMeasurable measurableSet_Ioo).mul
        hg_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (ha.le.trans hr.1.le) _)
      (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (ha.le.trans hr.1.le) (hr.2.le.trans (le_max_left b 0)) _) (sq_nonneg _)
  have hG_int_ball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ G ‖x‖)
      (radialBall n R : Set (EuclideanSpace ℝ (Fin n))) volume := by
    rw [integrableOn_ball_comp_norm_iff hn R G, radialMeasure_def,
      integrable_radialMeasureOn_iff le_rfl]
    refine (hpow_int.integrable_indicator measurableSet_Ioo).integrableOn.congr_fun
      (fun r _ ↦ ?_) measurableSet_Ioo
    by_cases hr : r ∈ Ioo a b <;> simp [G, hr, smul_eq_mul]
  have hG_int_U := hG_int_ball.mono_set hU_sub
  have hle_G : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))), ‖h x‖ ^ 2 ≤ G ‖x‖ := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet, hle] with x hx hle_x
    have hxI : ‖x‖ ∈ Ioo a b := by simpa [hU_eq] using hx
    simpa [G, hxI, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hle_x 2
  have hh_sq_int : IntegrableOn (fun x ↦ ‖h x‖ ^ 2)
      (U : Set (EuclideanSpace ℝ (Fin n))) volume :=
    hG_int_U.mono' (hh_sm.norm.pow 2) (hle_G.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hx)
  refine ⟨hh_sq_int, ?_⟩
  have h12 : ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))), ‖h x‖ ^ 2 ≤
      ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))), G ‖x‖ :=
    (integral_mono_ae hh_sq_int hG_int_U hle_G).trans (setIntegral_mono_set hG_int_ball
      (ae_of_all _ fun _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
      (Eventually.of_forall hU_sub))
  have h3 : ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))), G ‖x‖ =
      sphereArea n * ∫ r in Ioo a b, r ^ (n - 1) * g r ^ 2 := by
    rw [setIntegral_ball_comp_norm_eq hn R G, smul_eq_mul, integral_radialMeasure]
    exact congrArg (sphereArea n * ·) (integral_Ioo_mul_indicator ha.le hbR (fun s ↦ g s ^ 2))
  have h4 : ∫ r in Ioo a b, r ^ (n - 1) * g r ^ 2 ≤
      max b 0 ^ (n - 1) * ∫ r in Ioo a b, g r ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_mono_ae hpow_int (hg_int.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (ha.le.trans hr.1.le) (hr.2.le.trans (le_max_left b 0)) _) (sq_nonneg _)
  calc ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))), ‖h x‖ ^ 2
      ≤ ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))), G ‖x‖ := h12
    _ = sphereArea n * ∫ r in Ioo a b, r ^ (n - 1) * g r ^ 2 := h3
    _ ≤ sphereArea n * (max b 0 ^ (n - 1) * ∫ r in Ioo a b, g r ^ 2) :=
        mul_le_mul_of_nonneg_left h4 (sphereArea_nonneg n)
    _ = sphereArea n * max b 0 ^ (n - 1) * ∫ r in Ioo a b, g r ^ 2 := by ring

private lemma tendsto_annulus_of_tendsto_Ioo {n : ℕ} {R a b : ℝ} {F : Type}
    [NormedAddCommGroup F] (hn : 1 ≤ n) (ha : 0 < a) (hbR : b ≤ R)
    (U : Opens (EuclideanSpace ℝ (Fin n)))
    (hU_eq : (U : Set (EuclideanSpace ℝ (Fin n))) = {x | a < ‖x‖ ∧ ‖x‖ < b})
    (Fk : ℕ → Lp F 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))))
    (F₀ : Lp F 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))))
    (gk : ℕ → Lp ℝ 2 (volume.restrict (Ioo a b))) (g₀ : Lp ℝ 2 (volume.restrict (Ioo a b)))
    (fk : ℕ → ℝ → ℝ) (f₀ : ℝ → ℝ) (hg_tend : Tendsto gk atTop (𝓝 g₀))
    (hfk : ∀ k, (gk k : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fk k)
    (hf₀ : (g₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f₀)
    (hle : ∀ k, ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))),
      ‖(Fk k : EuclideanSpace ℝ (Fin n) → F) x - (F₀ : EuclideanSpace ℝ (Fin n) → F) x‖ ≤
        |fk k ‖x‖ - f₀ ‖x‖|) : Tendsto Fk atTop (𝓝 F₀) := by
  let C : ℝ := sphereArea n * max b 0 ^ (n - 1)
  have hC : 0 ≤ C := mul_nonneg (sphereArea_nonneg n) (pow_nonneg (le_max_right b 0) _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa [mul_zero] using
      (tendsto_const_nhds (x := Real.sqrt C)).mul (tendsto_iff_norm_sub_tendsto_zero.mp hg_tend))
  have hg_eq : (fun r ↦ ((gk k - g₀ : Lp ℝ 2 (volume.restrict (Ioo a b))) r) ^ 2) =ᵐ[
      volume.restrict (Ioo a b)] fun r ↦ (fk k r - f₀ r) ^ 2 := by
    filter_upwards [Lp.coeFn_sub (gk k) g₀, hfk k, hf₀] with r h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hint_eq : ∫ r in Ioo a b, (fk k r - f₀ r) ^ 2 = ‖gk k - g₀‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact (MeasureTheory.integral_congr_ae (hg_eq.mono fun r hr ↦ by
      dsimp only at hr; rw [Real.norm_eq_abs, sq_abs, hr])).symm
  have hann := (setIntegral_norm_sq_annulus_le hn ha hbR U hU_eq
    (Lp.aestronglyMeasurable (Fk k - F₀))
    (MeasureTheory.Integrable.congr ((Lp.memLp (gk k - g₀)).integrable_sq) hg_eq)
    (by filter_upwards [Lp.coeFn_sub (Fk k) F₀, hle k] with x hx1 hx2; rwa [hx1, Pi.sub_apply])).2
  rw [Lp.integral_norm_sq_eq_norm_sq] at hann
  calc ‖Fk k - F₀‖ = Real.sqrt (‖Fk k - F₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (C * ‖gk k - g₀‖ ^ 2) := Real.sqrt_le_sqrt (by rw [← hint_eq]; exact hann)
    _ = Real.sqrt C * ‖gk k - g₀‖ := by rw [Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg _)]

private lemma radialGradL_ae_annulus {n : ℕ} {R a b : ℝ} (hn : 1 ≤ n) (ha : 0 < a)
    (hbR : b < R) (u : RadialH10 n R) (U : Opens (EuclideanSpace ℝ (Fin n)))
    (hU_eq : (U : Set (EuclideanSpace ℝ (Fin n))) = {x | a < ‖x‖ ∧ ‖x‖ < b}) :
    (radialGradL n R u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ (radialDerivL n R hn u ‖x‖) • (‖x‖⁻¹ • x) := by
  have hU_sub : U ≤ radialBall n R := fun x hx ↦ by
    change x ∈ (U : Set (EuclideanSpace ℝ (Fin n))) at hx
    rw [hU_eq] at hx; exact mem_radialBall_iff.mpr (hx.2.trans hbR)
  have hv := memLp_Ioo_of_lp_radialMeasure ha hbR.le (radialValL n R hn u)
  have hg := memLp_Ioo_of_lp_radialMeasure ha hbR.le (radialDerivL n R hn u)
  have hw_fderiv : TauCeti.HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (hv.toLp (radialValL n R hn u)) (fun r ↦ innerSL ℝ (hg.toLp (radialDerivL n R hn u) r)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]; intro v
    have hline : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (radialValL n R hn u : ℝ → ℝ) (v • (radialDerivL n R hn u : ℝ → ℝ)) v := by
      simpa only [smul_eq_mul, mul_one] using
        (hasWeakLineDerivOn_radialValL_Ioo hn ha.le hbR.le u).smul_direction v
    refine (hline.congr_ae hv.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg.coeFn_toLp] with r hr
    rw [Pi.smul_apply, smul_eq_mul, hr, innerSL_apply_apply, RCLike.inner_apply, conj_trivial,
      mul_comm]
  let w : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
    TauCeti.W1p.mk (hv.toLp _) (hg.toLp _) hw_fderiv
  have hw_val : TauCeti.W1p.value w =ᵐ[volume.restrict (Ioo a b)] radialValL n R hn u := by
    rw [TauCeti.W1p.value_mk]; exact hv.coeFn_toLp
  have hw_grad : TauCeti.W1p.gradient w =ᵐ[volume.restrict (Ioo a b)] radialDerivL n R hn u := by
    rw [TauCeti.W1p.gradient_mk]; exact hg.coeFn_toLp
  have hdense := TauCeti.W1p.dense_contDiff_representatives_Ioo (a := a) (b := b) (p := 2)
    ENNReal.ofNat_ne_top
  choose wk hwk using fun k : ℕ ↦
    Metric.mem_closure_iff.mp (hdense w) (1 / ((k : ℝ) + 1)) (by positivity)
  let fk : ℕ → ℝ → ℝ := fun k ↦ (hwk k).1.choose
  have hfk_cd : ∀ k, ContDiff ℝ ∞ (fk k) := fun k ↦ (hwk k).1.choose_spec.1
  have hfk_val : ∀ k, TauCeti.W1p.value (wk k) =ᵐ[volume.restrict (Ioo a b)] fk k :=
    fun k ↦ (hwk k).1.choose_spec.2
  have hfk_grad : ∀ k, TauCeti.W1p.gradient (wk k) =ᵐ[volume.restrict (Ioo a b)]
      deriv (fk k) := fun k ↦ by
    obtain ⟨wk', hwk'v, hwk'g⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2) isOpen_univ
      ((hfk_cd k).of_le (by exact_mod_cast le_top)).contDiffOn isCompact_Icc
      Ioo_subset_Icc_self (subset_univ _)
    rw [TauCeti.W1p.ext_value (Lp.ext ((hfk_val k).trans hwk'v.symm))]
    filter_upwards [hwk'g] with r hr; rw [hr, gradient_eq_deriv']
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 b \ Metric.ball 0 a
  have hUK : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ K := fun x hx ↦ by
    rw [hU_eq] at hx
    exact ⟨mem_closedBall_zero_iff.mpr hx.2.le,
      by simpa [Metric.mem_ball, dist_zero_right] using hx.1.le⟩
  have hKUnz : K ⊆ ({0} : Set (EuclideanSpace ℝ (Fin n)))ᶜ := fun x hx h0 ↦
    hx.2 (by simpa [Metric.mem_ball, dist_zero_right, mem_singleton_iff.mp h0] using ha)
  have hFk_exists : ∀ k, ∃ Vk : TauCeti.W1p volume U 2,
      TauCeti.W1p.value Vk =ᵐ[volume.restrict U] (fun x ↦ fk k ‖x‖) ∧
      TauCeti.W1p.gradient Vk =ᵐ[volume.restrict U]
        (fun x ↦ deriv (fk k) ‖x‖ • (‖x‖⁻¹ • x)) := fun k ↦ by
    have hF_cd : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ fk k ‖x‖)
        ({0} : Set (EuclideanSpace ℝ (Fin n)))ᶜ := fun x hx ↦
      (((hfk_cd k).contDiffAt.comp x (contDiffAt_norm ℝ hx)).of_le
        (by exact_mod_cast le_top)).contDiffWithinAt
    obtain ⟨Vk, hVv, hVg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := U) (p := 2) isClosed_singleton.isOpen_compl hF_cd
      ((isCompact_closedBall 0 b).diff Metric.isOpen_ball) hUK hKUnz
    refine ⟨Vk, hVv, ?_⟩
    filter_upwards [hVg, ae_restrict_mem U.isOpen.measurableSet] with x hVx hxU
    exact hVx.trans (((hfk_cd k).differentiable (by simp) ‖x‖).hasDerivAt.comp_hasGradientAt
      (hasGradientAt_norm_of_ne_zero (hKUnz (hUK hxU)))).gradient
  choose Vk hVk_val hVk_grad using hFk_exists
  let uv : TauCeti.W1p volume (radialBall n R) 2 := (u : TauCeti.W1p0 volume (radialBall n R) 2)
  let valU := TauCeti.W1p.value (TauCeti.W1p.restrictL hU_sub uv)
  have hvalU_ae : (valU : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U]
      fun x ↦ radialValL n R hn u ‖x‖ :=
    (TauCeti.W1p.value_restrictL_ae hU_sub uv).trans
      (ae_restrict_of_ae_restrict_of_subset hU_sub (radialValL_ae (hn := hn) u))
  let gradFun : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ (radialDerivL n R hn u ‖x‖) • (‖x‖⁻¹ • x)
  have hgrad_sm : AEStronglyMeasurable gradFun (volume.restrict U) :=
    (((aestronglyMeasurable_comp_norm_ball_iff hn R (radialDerivL n R hn u : ℝ → ℝ)).mpr
      (Lp.aestronglyMeasurable _)).mono_measure (Measure.restrict_mono hU_sub le_rfl)).smul
      (continuous_norm.measurable.inv.smul measurable_id).aestronglyMeasurable
  have hgrad_mem : MemLp gradFun 2 (volume.restrict U) :=
    (memLp_two_iff_integrable_sq_norm hgrad_sm).mpr
      (setIntegral_norm_sq_annulus_le hn ha hbR.le U hU_eq hgrad_sm
        (memLp_Ioo_of_lp_radialMeasure ha hbR.le _).integrable_sq
        (ae_of_all _ fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (norm_smul_inv_norm_le_one x))).1
  let gradU : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict U) := hgrad_mem.toLp gradFun
  have hwk_tend : Tendsto wk atTop (𝓝 w) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hlt : 1 / ((k : ℝ) + 1) < ε := by
      rw [one_div, inv_lt_comm₀ (by positivity) hε]
      exact (by simpa [one_div] using hN : ε⁻¹ < (N : ℝ)).trans_le
        (by exact_mod_cast Nat.le_add_right_of_le hk)
    rw [dist_comm]; exact (hwk k).2.trans hlt
  obtain ⟨hwv_tend, hwg_tend⟩ := TauCeti.W1p.tendsto_iff_value_gradient.mp hwk_tend
  have hVal_tend : Tendsto (fun k ↦ TauCeti.W1p.value (Vk k)) atTop (𝓝 valU) := by
    refine tendsto_annulus_of_tendsto_Ioo hn ha hbR.le U hU_eq _ valU _ (TauCeti.W1p.value w)
      fk (radialValL n R hn u) hwv_tend hfk_val hw_val fun k ↦ ?_
    filter_upwards [hVk_val k, hvalU_ae] with x h1 h2; rw [h1, h2, Real.norm_eq_abs]
  have hGrad_tend : Tendsto (fun k ↦ TauCeti.W1p.gradient (Vk k)) atTop (𝓝 gradU) := by
    refine tendsto_annulus_of_tendsto_Ioo hn ha hbR.le U hU_eq _ gradU _ (TauCeti.W1p.gradient w)
      (fun k ↦ deriv (fk k)) (radialDerivL n R hn u) hwg_tend hfk_grad hw_grad fun k ↦ ?_
    filter_upwards [hVk_grad k, hgrad_mem.coeFn_toLp] with x h1 h2
    rw [h1, h2, ← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (norm_smul_inv_norm_le_one x)
  have hCauchy : CauchySeq Vk := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N1, hN1⟩ := Metric.cauchySeq_iff.mp hVal_tend.cauchySeq (ε / 2) (by linarith)
    obtain ⟨N2, hN2⟩ := Metric.cauchySeq_iff.mp hGrad_tend.cauchySeq (ε / 2) (by linarith)
    refine ⟨max N1 N2, fun k hk m hm ↦ ?_⟩
    have hv' := hN1 k ((le_max_left _ _).trans hk) m ((le_max_left _ _).trans hm)
    have hg' := hN2 k ((le_max_right _ _).trans hk) m ((le_max_right _ _).trans hm)
    rw [dist_eq_norm] at hv' hg' ⊢
    calc ‖Vk k - Vk m‖ ≤ ‖TauCeti.W1p.value (Vk k - Vk m)‖ +
          ‖TauCeti.W1p.gradient (Vk k - Vk m)‖ := TauCeti.W1p.norm_le_norm_value_add_norm_gradient _
      _ = ‖TauCeti.W1p.value (Vk k) - TauCeti.W1p.value (Vk m)‖ +
          ‖TauCeti.W1p.gradient (Vk k) - TauCeti.W1p.gradient (Vk m)‖ := by
          simp only [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.gradientL_apply, map_sub]
      _ < ε / 2 + ε / 2 := add_lt_add hv' hg'
      _ = ε := add_halves ε
  obtain ⟨V, hV⟩ := cauchySeq_tendsto_of_complete hCauchy
  obtain ⟨hVv, hVg⟩ := TauCeti.W1p.tendsto_iff_value_gradient.mp hV
  have hVg_eq : TauCeti.W1p.gradient (TauCeti.W1p.restrictL hU_sub uv) = gradU := by
    rw [← TauCeti.W1p.ext_value (tendsto_nhds_unique hVv hVal_tend)]
    exact tendsto_nhds_unique hVg hGrad_tend
  filter_upwards [TauCeti.W1p.gradient_restrictL_ae hU_sub uv, hgrad_mem.coeFn_toLp] with x hx1 hx2
  rw [radialGradL_apply u, ← hx1, hVg_eq, hx2]

private lemma exists_nat_div_add_lt {R r : ℝ} (hr : 0 < r) (m : ℕ) :
    ∃ k : ℕ, R / ((k : ℝ) + (m + 1)) < r := by
  obtain ⟨k, hk⟩ := exists_nat_gt (R / r)
  have hkm : (0 : ℝ) < (k : ℝ) + (m + 1) := by positivity
  refine ⟨k, ?_⟩
  rw [div_lt_iff₀ hkm, mul_comm, ← div_lt_iff₀ hr]; linarith [Nat.cast_nonneg (α := ℝ) m]

/-- **Exact 1D radial weak-gradient representation**: for `1 ≤ n` and `u ∈ RadialH10 n R`,
`radialGradL u x = (radialDerivL u ‖x‖) • (‖x‖⁻¹ • x)` almost everywhere on `B_R`. -/
theorem radialGradL_ae {n : ℕ} {R : ℝ} (hn : 1 ≤ n) (u : RadialH10 n R) :
    (radialGradL n R u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ (radialDerivL n R hn u ‖x‖) • (‖x‖⁻¹ • x) := by
  rcases le_or_gt R 0 with hR | hR
  · simp [show (radialBall n R : Set (EuclideanSpace ℝ (Fin n))) = ∅ by
      rw [coe_radialBall, Metric.ball_eq_empty.mpr hR], EventuallyEq]
  let a : ℕ → ℝ := fun k ↦ R / ((k : ℝ) + 3)
  let b : ℕ → ℝ := fun k ↦ R * ((k : ℝ) + 2) / ((k : ℝ) + 3)
  let U : ℕ → Opens (EuclideanSpace ℝ (Fin n)) := fun k ↦
    ⟨{x | a k < ‖x‖ ∧ ‖x‖ < b k}, isOpen_Ioo.preimage continuous_norm⟩
  have hUk : ∀ k : ℕ,
      (radialGradL n R u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
        volume.restrict (U k : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ (radialDerivL n R hn u ‖x‖) • (‖x‖⁻¹ • x) := fun k ↦ by
    have hk0 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    exact radialGradL_ae_annulus hn (div_pos hR hk0)
      (by dsimp only [b]; rw [div_lt_iff₀ hk0]; nlinarith) u (U k) rfl
  rw [Filter.EventuallyEq, ae_restrict_iff' (radialBall n R).isOpen.measurableSet]
  have hall := ae_all_iff.mpr fun k : ℕ ↦ (ae_restrict_iff' (U k).isOpen.measurableSet).mp (hUk k)
  filter_upwards [ae_ne_zero_euclidean hn, hall] with x hx0 hkx hxB
  obtain ⟨k, hlt_m⟩ := exists_nat_div_add_lt (R := R)
    (lt_min (norm_pos_iff.mpr hx0) (sub_pos.mpr (mem_radialBall_iff.mp hxB))) 2
  have hlt_m' : R / ((k : ℝ) + 3) < min ‖x‖ (R - ‖x‖) := by norm_num1 at hlt_m ⊢; exact hlt_m
  have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
  have hbk : ‖x‖ < b k := by
    have := hlt_m'.trans_le (min_le_right _ _)
    have : b k = R - R / ((k : ℝ) + 3) := by dsimp [b]; field_simp [hk3.ne']; ring
    linarith
  exact hkx k ⟨hlt_m'.trans_le (min_le_left _ _), hbk⟩

/-- Exact 1D weighted Dirichlet inner-product identity:
`radialDirichletForm u v = ⟪radialDerivL u, radialDerivL v⟫_ℝ`. -/
theorem radialDirichletForm_eq_inner_radialDerivL {n : ℕ} {R : ℝ} (hn : 1 ≤ n)
    (u v : RadialH10 n R) :
    radialDirichletForm n R u v = ⟪radialDerivL n R hn u, radialDerivL n R hn v⟫_ℝ := by
  rw [radialDirichletForm_def, L2.inner_def]
  have hball : ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
      ⟪radialGradL n R u x, radialGradL n R v x⟫_ℝ =
      ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
        radialDerivL n R hn u ‖x‖ * radialDerivL n R hn v ‖x‖ := by
    refine setIntegral_congr_ae measurableSet_ball ?_
    filter_upwards [ae_ne_zero_euclidean hn,
      (ae_restrict_iff' measurableSet_ball).mp (radialGradL_ae hn u),
      (ae_restrict_iff' measurableSet_ball).mp (radialGradL_ae hn v)] with x hx0 hxu hxv hxB
    rw [hxu hxB, hxv hxB, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0), one_pow, mul_one]
  rw [hball, setIntegral_ball_comp_norm_eq hn R
      (fun r ↦ radialDerivL n R hn u r * radialDerivL n R hn v r),
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (sphereArea_pos hn).ne', one_mul, L2.inner_def]
  exact MeasureTheory.integral_congr_ae (ae_of_all _ fun r ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

/-- Exact 1D weighted Dirichlet integral identity:
`radialDirichletForm u v = ∫ r, radialDerivL u r * radialDerivL v r ∂(radialMeasure n R)`. -/
theorem radialDirichletForm_eq_integral_radialDerivL {n : ℕ} {R : ℝ} (hn : 1 ≤ n)
    (u v : RadialH10 n R) :
    radialDirichletForm n R u v =
      ∫ r, radialDerivL n R hn u r * radialDerivL n R hn v r ∂(radialMeasure n R) := by
  rw [radialDirichletForm_eq_inner_radialDerivL hn, L2.inner_def]
  exact MeasureTheory.integral_congr_ae (ae_of_all _ fun r ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

/-- On the diagonal, `radialDirichletForm u u = ‖radialDerivL u‖²`. -/
theorem radialDirichletForm_self_eq_norm_sq {n : ℕ} {R : ℝ} (hn : 1 ≤ n)
    (u : RadialH10 n R) : radialDirichletForm n R u u = ‖radialDerivL n R hn u‖ ^ 2 := by
  rw [radialDirichletForm_eq_inner_radialDerivL hn, real_inner_self_eq_norm_sq]

/-- Exact 1D Hilbert norm decomposition `‖u‖² = |S^{n-1}| (‖u'‖²_{L²_w} + ‖u‖²_{L²_w})`. -/
theorem norm_sq_radialH10_eq_1d {n : ℕ} {R : ℝ} (hn : 1 ≤ n) (u : RadialH10 n R) :
    ‖u‖ ^ 2 = sphereArea n * (‖radialDerivL n R hn u‖ ^ 2 + ‖radialValL n R hn u‖ ^ 2) := by
  rw [norm_sq_radialH10_eq (hn := hn), radialDirichletForm_self_eq_norm_sq hn]

/-- The 1D radial weak derivative of `radialTestFunc φ` agrees `radialMeasure n R`-a.e. with
`deriv φ`. -/
theorem radialDerivL_radialTestFunc_ae {n : ℕ} {R : ℝ} (hn : 1 ≤ n)
    (φ : 𝓓((⟨Ioo 0 R, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    (radialDerivL n R hn (radialTestFunc n R hn φ) : ℝ → ℝ) =ᵐ[radialMeasure n R]
      deriv (φ : ℝ → ℝ) := by
  have h1 := (hasWeakLineDerivOn_radialValL hn (radialTestFunc n R hn φ)).congr_ae
    ((ae_restrict_iff' measurableSet_Ioo).mpr
      (ae_radialMeasure_iff.mp (radialValL_radialTestFunc_ae hn φ)))
  have h2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 R, isOpen_Ioo⟩
      (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ)) 1 :=
    ((TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume)
      (Ω := ⟨Ioo 0 R, isOpen_Ioo⟩)
      ((φ.contDiff.of_le (by exact_mod_cast le_top)).contDiffOn)).hasWeakLineDerivOn
        (1 : ℝ)).congr_ae_deriv (ae_of_all _ fun r ↦ by simp [gradient_eq_deriv'])
  exact ae_radialMeasure_iff.mpr ((ae_restrict_iff' measurableSet_Ioo).mp (h1.ae_eq h2))

/-! ### 2. Canonical Continuous Representative `radialRep` on `(0, R]` -/

private lemma intervalIntegrable_radialDerivL {n : ℕ} {R a b : ℝ} (hn : 1 ≤ n)
    (ha : 0 < a) (hab : a ≤ b) (hbR : b ≤ R) (u : RadialH10 n R) :
    IntervalIntegrable (radialDerivL n R hn u : ℝ → ℝ) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
    ((integrableOn_Ioo_of_lp_radialMeasure ha hbR _).mono_set le_rfl)

private lemma ae_uIoc_of_ae_radialMeasure {n : ℕ} {R a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hbR : b ≤ R) {f g : ℝ → ℝ} (h : f =ᵐ[radialMeasure n R] g) :
    ∀ᵐ s ∂volume, s ∈ uIoc a b → f s = g s := by
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ b := by rw [ae_iff]; simp [measure_singleton b]
  filter_upwards [ae_radialMeasure_iff.mp h, hne] with s hs hsb hmem
  rw [uIoc_of_le hab] at hmem
  exact hs ⟨ha.trans hmem.1, (lt_of_le_of_ne hmem.2 hsb).trans_le hbR⟩

private lemma norm_radialDerivL_le {n : ℕ} {R : ℝ} (hn : 1 ≤ n) (u : RadialH10 n R) :
    ‖radialDerivL n R hn u‖ ≤ (Real.sqrt (sphereArea n))⁻¹ * ‖u‖ := by
  have hspos : 0 < sphereArea n := sphereArea_pos hn
  have h1 : (Real.sqrt (sphereArea n) * ‖radialDerivL n R hn u‖) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hspos.le, norm_sq_radialH10_eq_1d hn u]
    nlinarith [sq_nonneg ‖radialValL n R hn u‖]
  simpa [← le_div_iff₀' (Real.sqrt_pos.mpr hspos), div_eq_inv_mul] using
    le_of_sq_le_sq h1 (norm_nonneg _)

/-- Canonical continuous representative of `u ∈ H¹_{w,R}(0, R)` on `(0, R]`, defined by
`u(r) = -∫_r^R u'(s) ds` for `r ∈ (0, R]` and `0` elsewhere. -/
def radialRep (n : ℕ) (R : ℝ) (hn : 1 ≤ n) (u : RadialH10 n R) (r : ℝ) : ℝ :=
  if 0 < r ∧ r ≤ R then -(∫ s in r..R, (radialDerivL n R hn u : ℝ → ℝ) s) else 0

/-- Definitional formula for `radialRep`. -/
theorem radialRep_def (n : ℕ) (R : ℝ) (hn : 1 ≤ n) (u : RadialH10 n R) (r : ℝ) :
    radialRep n R hn u r =
      if 0 < r ∧ r ≤ R then -(∫ s in r..R, (radialDerivL n R hn u : ℝ → ℝ) s) else 0 := by
  rw [radialRep]

/-- On `(0, R]`, `radialRep u r = -∫ s in r..R, radialDerivL u s`. -/
@[simp]
theorem radialRep_of_mem {n : ℕ} {R : ℝ} {hn : 1 ≤ n} (u : RadialH10 n R) {r : ℝ}
    (hr : r ∈ Ioc 0 R) :
    radialRep n R hn u r = -(∫ s in r..R, (radialDerivL n R hn u : ℝ → ℝ) s) := by
  rw [radialRep_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hr.1, hr.2⟩ h]

/-- Outside `(0, R]`, `radialRep u r = 0`. -/
theorem radialRep_of_notMem {n : ℕ} {R : ℝ} {hn : 1 ≤ n} (u : RadialH10 n R) {r : ℝ}
    (hr : r ∉ Ioc 0 R) : radialRep n R hn u r = 0 := by
  rw [radialRep_def, ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2⟩ hr]

/-- Boundary condition `radialRep u R = 0`. -/
@[simp]
theorem radialRep_R {n : ℕ} {R : ℝ} {hn : 1 ≤ n} (u : RadialH10 n R) :
    radialRep n R hn u R = 0 := by
  rw [radialRep_def]; split_ifs <;> simp

/-- Additivity of `radialRep`. -/
theorem radialRep_add {n : ℕ} {R : ℝ} {hn : 1 ≤ n} (u v : RadialH10 n R) (r : ℝ) :
    radialRep n R hn (u + v) r = radialRep n R hn u r + radialRep n R hn v r := by
  by_cases hr : r ∈ Ioc 0 R
  · simp only [radialRep_of_mem _ hr, map_add]
    rw [intervalIntegral.integral_congr_ae
        (ae_uIoc_of_ae_radialMeasure hr.1 hr.2 le_rfl (Lp.coeFn_add _ _))]
    simp only [Pi.add_apply]
    rw [intervalIntegral.integral_add (intervalIntegrable_radialDerivL hn hr.1 hr.2 le_rfl u)
      (intervalIntegrable_radialDerivL hn hr.1 hr.2 le_rfl v)]; ring
  · simp [radialRep_of_notMem _ hr]

/-- Scalar multiplication of `radialRep`. -/
theorem radialRep_smul {n : ℕ} {R : ℝ} {hn : 1 ≤ n} (c : ℝ) (u : RadialH10 n R) (r : ℝ) :
    radialRep n R hn (c • u) r = c * radialRep n R hn u r := by
  by_cases hr : r ∈ Ioc 0 R
  · simp only [radialRep_of_mem _ hr, map_smul]
    rw [intervalIntegral.integral_congr_ae
        (ae_uIoc_of_ae_radialMeasure hr.1 hr.2 le_rfl (Lp.coeFn_smul c _))]
    simp only [Pi.smul_apply, smul_eq_mul]; rw [intervalIntegral.integral_const_mul]; ring
  · simp [radialRep_of_notMem _ hr]

/-- `radialRep 0 r = 0`. -/
@[simp]
theorem radialRep_zero {n : ℕ} {R : ℝ} {hn : 1 ≤ n} (r : ℝ) : radialRep n R hn 0 r = 0 := by
  rw [← zero_smul ℝ (0 : RadialH10 n R), radialRep_smul, zero_mul]

/-- Negation of `radialRep`. -/
theorem radialRep_neg {n : ℕ} {R : ℝ} {hn : 1 ≤ n} (u : RadialH10 n R) (r : ℝ) :
    radialRep n R hn (-u) r = -radialRep n R hn u r := by
  rw [← neg_one_smul ℝ u, radialRep_smul, neg_one_mul]

/-- Subtraction of `radialRep`. -/
theorem radialRep_sub {n : ℕ} {R : ℝ} {hn : 1 ≤ n} (u v : RadialH10 n R) (r : ℝ) :
    radialRep n R hn (u - v) r = radialRep n R hn u r - radialRep n R hn v r := by
  rw [sub_eq_add_neg, radialRep_add, radialRep_neg, sub_eq_add_neg]

/-- `radialRep u` agrees `radialMeasure n R`-almost everywhere with `radialValL u`. -/
theorem radialRep_ae_eq_radialValL {n : ℕ} {R : ℝ} {hn : 1 ≤ n} (u : RadialH10 n R) :
    radialRep n R hn u =ᵐ[radialMeasure n R] radialValL n R hn u := by
  rcases le_or_gt R 0 with hR | hR
  · rw [Filter.EventuallyEq, ae_radialMeasure_iff]
    exact ae_of_all _ fun r hr ↦ absurd (hr.1.trans hr.2) hR.not_gt
  have hsub : radialBall n R ≤ radialBall n (R + 1) := fun x hx ↦
    mem_radialBall_iff.mpr ((mem_radialBall_iff.mp hx).trans (by linarith))
  let u0 : TauCeti.W1p0 volume (radialBall n R) 2 := u
  let uExt0 : TauCeti.W1p0 volume (radialBall n (R + 1)) 2 := TauCeti.W1p0.extendByZeroL hsub u0
  have hval_ext : (TauCeti.W1p.value (uExt0 : TauCeti.W1p volume (radialBall n (R + 1)) 2) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (radialBall n (R + 1) : Set (EuclideanSpace ℝ (Fin n)))]
      (radialBall n R : Set (EuclideanSpace ℝ (Fin n))).indicator
        (TauCeti.W1p.value (u0 : TauCeti.W1p volume (radialBall n R) 2)) := by
    rw [TauCeti.W1p0.value_extendByZeroL hsub u0]
    exact TauCeti.coeFn_extendByZeroLpₗᵢ ℝ (radialBall n R).isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hsub) _
  have huExt_mem : uExt0 ∈ radialH10Submodule n (R + 1) := by
    rw [radialH10Submodule_def, ClosedSubmodule.mem_comap, TauCeti.W1p0.valueL_apply,
      mem_radialLpSubspace_iff_exists_radial_ae hn]
    refine ⟨(Iio R).indicator (radialValL n R hn u), ?_⟩
    rw [Filter.EventuallyEq, ae_restrict_iff' (radialBall n (R + 1)).isOpen.measurableSet]
    filter_upwards [(ae_restrict_iff' (radialBall n (R + 1)).isOpen.measurableSet).mp hval_ext,
      (ae_restrict_iff' (radialBall n R).isOpen.measurableSet).mp (radialValL_ae (hn := hn) u)]
      with x h1 h2 hx1
    rw [h1 hx1]
    by_cases hxR : ‖x‖ < R
    · have hxB : x ∈ (radialBall n R : Set (EuclideanSpace ℝ (Fin n))) := mem_radialBall_iff.mpr hxR
      rw [indicator_of_mem hxB, indicator_of_mem hxR, h2 hxB]
    · have hxB : x ∉ (radialBall n R : Set (EuclideanSpace ℝ (Fin n))) :=
        fun h ↦ hxR (mem_radialBall_iff.mp h)
      rw [indicator_of_notMem hxB, indicator_of_notMem hxR]
  let uExt : RadialH10 n (R + 1) := ⟨uExt0, huExt_mem⟩
  have hval_res : (radialValL n (R + 1) hn uExt : ℝ → ℝ) =ᵐ[radialMeasure n R]
      radialValL n R hn u := by
    rw [Filter.EventuallyEq, ← ae_comp_norm_ball_iff hn R]
    have h2 : (TauCeti.W1p.value (uExt0 : TauCeti.W1p volume (radialBall n (R + 1)) 2) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
          volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))]
        TauCeti.W1p.value (u0 : TauCeti.W1p volume (radialBall n R) 2) := by
      rw [TauCeti.W1p0.value_extendByZeroL hsub u0]
      exact TauCeti.coeFn_extendByZeroLpₗᵢ_restrict ℝ (radialBall n R).isOpen.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hsub) _
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (radialValL_ae (hn := hn) uExt),
      h2, radialValL_ae (hn := hn) u] with x hx1 hx2 hx3
    exact hx1.symm.trans (hx2.trans hx3)
  have hval_zero : ∀ᵐ r ∂volume.restrict (Ioo R (R + 1)),
      (radialValL n (R + 1) hn uExt : ℝ → ℝ) r = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    have hball0 : ∀ᵐ x ∂volume.restrict (radialBall n (R + 1) : Set (EuclideanSpace ℝ (Fin n))),
        ‖x‖ ∈ Ioo R (R + 1) → radialValL n (R + 1) hn uExt ‖x‖ = 0 := by
      filter_upwards [radialValL_ae (hn := hn) uExt, hval_ext] with x hx1 hx2 hxI
      rw [← hx1, hx2, indicator_of_notMem fun h ↦ hxI.1.not_gt (mem_radialBall_iff.mp h)]
    filter_upwards [ae_radialMeasure_iff.mp ((ae_comp_norm_ball_iff hn (R + 1) fun r ↦
      r ∈ Ioo R (R + 1) → radialValL n (R + 1) hn uExt r = 0).mp hball0)] with r hr hrI
    exact hr ⟨hR.trans hrI.1, hrI.2⟩ hrI
  have hderiv_res : (radialDerivL n (R + 1) hn uExt : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 R)]
      radialDerivL n R hn u :=
    (hasWeakLineDerivOn_radialValL_Ioo hn le_rfl (by linarith) uExt).ae_eq
      ((hasWeakLineDerivOn_radialValL hn u).congr_ae
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_radialMeasure_iff.mp hval_res.symm)))
  have hae_sub : ∀ a, 0 < a → a < R →
      radialRep n R hn u =ᵐ[volume.restrict (Ioo a R)] radialValL n R hn u := by
    intro a ha haR
    have hweak := hasWeakLineDerivOn_radialValL_Ioo hn ha.le le_rfl uExt
    have hu'_int := integrableOn_Ioo_of_lp_radialMeasure (n := n) (R := R + 1) ha le_rfl
      (radialDerivL n (R + 1) hn uExt)
    obtain ⟨v, hv_cont, hv_ae⟩ := hweak.exists_continuousOn_ae_eq hu'_int
    have hv_eq0 : EqOn v 0 (Ioo R (R + 1)) := Measure.eqOn_open_of_ae_eq
      (by filter_upwards [ae_restrict_of_ae_restrict_of_subset
            (Ioo_subset_Ioo haR.le le_rfl) hv_ae, hval_zero] with r h1 h2; exact h1.symm.trans h2)
      isOpen_Ioo (hv_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left haR.le)))
      continuousOn_const
    have hvR : v R = 0 := (hv_eq0.of_subset_closure (hv_cont.mono (Icc_subset_Icc_left haR.le))
      continuousOn_const Ioo_subset_Icc_self (closure_Ioo (by linarith : R ≠ R + 1)).ge)
      ⟨le_rfl, by linarith⟩
    have hv_eq_rep : ∀ r ∈ Ioo a R, v r = radialRep n R hn u r := fun r hr ↦ by
      have hftc := hweak.integral_eq_sub hu'_int hv_cont hv_ae
        ⟨hr.1.le, hr.2.le.trans (by linarith)⟩ ⟨haR.le, by linarith⟩
      rw [hvR, zero_sub] at hftc
      have hint_eq : ∫ s in r..R, (radialDerivL n (R + 1) hn uExt : ℝ → ℝ) s =
          ∫ s in r..R, (radialDerivL n R hn u : ℝ → ℝ) s := by
        refine intervalIntegral.integral_congr_ae ?_
        have hneR : ∀ᵐ s : ℝ ∂volume, s ≠ R := by rw [ae_iff]; simp [measure_singleton R]
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hderiv_res, hneR]
          with s hs hsR hsmem
        rw [uIoc_of_le hr.2.le] at hsmem
        exact hs ⟨(ha.trans hr.1).trans hsmem.1, lt_of_le_of_ne hsmem.2 hsR⟩
      rw [radialRep_of_mem _ ⟨ha.trans hr.1, hr.2.le⟩, ← hint_eq, hftc, neg_neg]
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl (by linarith : R ≤ R + 1))
          hv_ae.symm),
      (ae_restrict_iff' measurableSet_Ioo).mp
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ha.le le_rfl)
          ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_radialMeasure_iff.mp hval_res)))]
      with r h1 h2 hr
    rw [← hv_eq_rep r hr, h1 hr, h2 hr]
  rw [Filter.EventuallyEq, ae_radialMeasure_iff]
  have hall := ae_all_iff.mpr fun k : ℕ ↦ (ae_restrict_iff' measurableSet_Ioo).mp
    (hae_sub (R / ((k : ℝ) + 2)) (by positivity)
      (div_lt_self hR (by linarith [Nat.cast_nonneg (α := ℝ) k])))
  filter_upwards [hall] with r hr hrI
  obtain ⟨k, hlt⟩ := exists_nat_div_add_lt (R := R) hrI.1 1
  exact hr k ⟨by norm_num1 at hlt ⊢; exact hlt, hrI.2⟩

/-- Continuity of `radialRep u` on `(0, R]`. -/
theorem continuousOn_radialRep {n : ℕ} {R : ℝ} {hn : 1 ≤ n} (u : RadialH10 n R) :
    ContinuousOn (radialRep n R hn u) (Ioc 0 R) := by
  rcases le_or_gt R 0 with hR | hR
  · rw [Ioc_eq_empty hR.not_gt]; exact continuousOn_empty _
  intro r₀ hr₀
  have ha : 0 < r₀ / 2 := half_pos hr₀.1
  have hlt : r₀ / 2 < r₀ := half_lt_self hr₀.1
  have hr₀_mem : r₀ ∈ Icc (r₀ / 2) R := ⟨hlt.le, hr₀.2⟩
  have hP : ContinuousOn (fun r ↦ ∫ s in R..r, (radialDerivL n R hn u : ℝ → ℝ) s)
      (Icc (r₀ / 2) R) := by
    simpa [uIcc_of_le (hlt.le.trans hr₀.2)] using
      intervalIntegral.continuousOn_primitive_interval'
        (intervalIntegrable_radialDerivL hn ha (hlt.le.trans hr₀.2) le_rfl u) right_mem_uIcc
  have hEq : Set.EqOn (radialRep n R hn u)
      (fun r ↦ ∫ s in R..r, (radialDerivL n R hn u : ℝ → ℝ) s) (Ioc (r₀ / 2) R) := fun r hr ↦ by
    rw [radialRep_of_mem _ ⟨ha.trans hr.1, hr.2⟩, intervalIntegral.integral_symm R r, neg_neg]
  have hnhds : Ioc (r₀ / 2) R ∈ 𝓝[Ioc 0 R] r₀ := mem_nhdsWithin.mpr
    ⟨Ioi (r₀ / 2), isOpen_Ioi, hlt, fun r hr ↦ ⟨hr.1, hr.2.2⟩⟩
  exact ((hP r₀ hr₀_mem).mono_of_mem_nhdsWithin
    (mem_of_superset hnhds Ioc_subset_Icc_self)).congr_of_eventuallyEq
      (Filter.Eventually.mono hnhds fun _ hr ↦ hEq hr) (hEq ⟨hlt, hr₀.2⟩)

/-- Fundamental theorem of calculus for `radialRep` on compact subintervals `[a, b] ⊆ (0, R]`. -/
theorem integral_radialDerivL_eq_radialRep_sub {n : ℕ} {R a b : ℝ} {hn : 1 ≤ n}
    (ha : 0 < a) (hab : a ≤ b) (hbR : b ≤ R) (u : RadialH10 n R) :
    ∫ s in a..b, (radialDerivL n R hn u : ℝ → ℝ) s =
      radialRep n R hn u b - radialRep n R hn u a := by
  rw [radialRep_of_mem _ ⟨ha.trans_le hab, hbR⟩, radialRep_of_mem _ ⟨ha, hab.trans hbR⟩]
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_radialDerivL hn ha hab hbR u)
    (intervalIntegrable_radialDerivL hn (ha.trans_le hab) hbR le_rfl u)]

/-- Absolute continuity of `radialRep u` on every compact subinterval `[a, b] ⊆ (0, R]`. -/
theorem absolutelyContinuousOnInterval_radialRep {n : ℕ} {R a b : ℝ} {hn : 1 ≤ n}
    (ha : 0 < a) (hab : a ≤ b) (hbR : b ≤ R) (u : RadialH10 n R) :
    AbsolutelyContinuousOnInterval (radialRep n R hn u) a b :=
  (hasWeakLineDerivOn_radialValL_Ioo hn ha.le hbR u).absolutelyContinuousOnInterval
    (integrableOn_Ioo_of_lp_radialMeasure ha hbR _)
    ((continuousOn_radialRep u).mono fun _ hr ↦ ⟨ha.trans_le hr.1, hr.2.trans hbR⟩)
    ((ae_restrict_iff' measurableSet_Ioo).mpr ((ae_radialMeasure_iff.mp
      (radialRep_ae_eq_radialValL u).symm).mono
        fun _ hr hrI ↦ hr ⟨ha.trans hrI.1, hrI.2.trans_le hbR⟩)) hab

/-- `radialRep u` is differentiable a.e. on `(0, R)` with classical derivative `radialDerivL u`. -/
theorem ae_hasDerivAt_radialRep {n : ℕ} {R : ℝ} {hn : 1 ≤ n} (u : RadialH10 n R) :
    ∀ᵐ r, r ∈ Ioo 0 R → HasDerivAt (radialRep n R hn u) (radialDerivL n R hn u r) r := by
  rcases le_or_gt R 0 with hR | hR
  · exact ae_of_all _ fun r hr ↦ absurd (hr.1.trans hr.2) hR.not_gt
  have hle : ∀ k : ℕ, R / ((k : ℝ) + 2) ≤ R := fun k ↦
    div_le_self hR.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hsub : ∀ k : ℕ, ∀ᵐ r, r ∈ uIoc (R / ((k : ℝ) + 2)) R →
      HasDerivAt (radialRep n R hn u) (radialDerivL n R hn u r) r := fun k ↦ by
    have ha : 0 < R / ((k : ℝ) + 2) := by positivity
    exact (hasWeakLineDerivOn_radialValL_Ioo hn ha.le le_rfl u).ae_hasDerivAt
      ((continuousOn_radialRep u).mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_left ha.le)))
      ((ae_restrict_iff' measurableSet_Ioo).mpr ((ae_radialMeasure_iff.mp
        (radialRep_ae_eq_radialValL u).symm).mono fun r hr hrI ↦ hr ⟨ha.trans hrI.1, hrI.2⟩))
      (hle k)
  filter_upwards [ae_all_iff.mpr hsub] with r hr hrI
  obtain ⟨k, hlt⟩ := exists_nat_div_add_lt (R := R) hrI.1 1
  exact hr k (uIoc_of_le (hle k) ▸ ⟨by norm_num1 at hlt ⊢; exact hlt, hrI.2.le⟩)

private lemma abs_integral_Icc_radialDerivL_le {n : ℕ} {R a b : ℝ} (hn : 1 ≤ n)
    (ha : 0 < a) (hab : a ≤ b) (hbR : b ≤ R) (u : RadialH10 n R) :
    |∫ s in a..b, (radialDerivL n R hn u : ℝ → ℝ) s| ≤
      Real.sqrt ((b - a) * (a ^ (n - 1))⁻¹) * ‖radialDerivL n R hn u‖ := by
  let g : ℝ → ℝ := (Ioo a b).indicator (fun s ↦ (s ^ (n - 1))⁻¹)
  have hap : 0 < a ^ (n - 1) := pow_pos ha _
  have hint_inv : IntegrableOn (fun s ↦ (s ^ (n - 1))⁻¹) (Ioo a b) := by
    refine (integrableOn_const (C := (a ^ (n - 1))⁻¹) measure_Ioo_lt_top.ne).mono'
      (measurable_id.pow_const (n - 1)).inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (ha.trans hs.1).le _))]
    exact inv_anti₀ hap (pow_le_pow_left₀ ha.le hs.1.le _)
  have hg_sm : AEStronglyMeasurable g (radialMeasure n R) :=
    ((measurable_id.pow_const (n - 1)).inv.indicator measurableSet_Ioo).aestronglyMeasurable
  have hg_mem : MemLp g 2 (radialMeasure n R) := by
    rw [memLp_two_iff_integrable_sq hg_sm, radialMeasure_def, integrable_radialMeasureOn_iff le_rfl]
    refine (hint_inv.integrable_indicator measurableSet_Ioo).integrableOn.congr_fun
      (fun s _ ↦ ?_) measurableSet_Ioo
    by_cases hs : s ∈ Ioo a b
    · simp only [g, indicator_of_mem hs, smul_eq_mul, sq, ← mul_assoc]
      rw [mul_inv_cancel₀ (pow_pos (ha.trans hs.1) _).ne', one_mul]
    · simp [g, hs]
  let gLp : Lp ℝ 2 (radialMeasure n R) := hg_mem.toLp g
  have hinner :
      ⟪gLp, radialDerivL n R hn u⟫_ℝ = ∫ s in a..b, (radialDerivL n R hn u : ℝ → ℝ) s := by
    have hcongr1 : ∫ s in Ioo 0 R, s ^ (n - 1) • (g s * (radialDerivL n R hn u : ℝ → ℝ) s) =
        ∫ s in Ioo 0 R, s ^ (n - 1) • (Ioo a b).indicator
          (fun s ↦ (s ^ (n - 1))⁻¹ * (radialDerivL n R hn u : ℝ → ℝ) s) s :=
      setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
        by_cases hs : s ∈ Ioo a b <;> simp [g, hs]
    rw [L2.inner_def, MeasureTheory.integral_congr_ae (hg_mem.coeFn_toLp.mono fun s hs ↦ by
        rw [hs, RCLike.inner_apply, conj_trivial, mul_comm]), integral_radialMeasure,
      hcongr1, integral_Ioo_mul_indicator ha.le hbR,
      setIntegral_congr_fun measurableSet_Ioo (fun s hs ↦ by
        rw [← mul_assoc, mul_inv_cancel₀ (pow_pos (ha.trans hs.1) _).ne', one_mul]),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have hnorm_sq : ‖gLp‖ ^ 2 ≤ (b - a) * (a ^ (n - 1))⁻¹ := by
    have hcongr2 : ∫ s in Ioo 0 R, s ^ (n - 1) • g s ^ 2 =
        ∫ s in Ioo 0 R, s ^ (n - 1) • (Ioo a b).indicator
          (fun s ↦ ((s ^ (n - 1))⁻¹) ^ 2) s :=
      setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
        by_cases hs : s ∈ Ioo a b <;> simp [g, hs]
    rw [← Lp.integral_norm_sq_eq_norm_sq, MeasureTheory.integral_congr_ae
        (hg_mem.coeFn_toLp.mono fun s hs ↦ by rw [hs, Real.norm_eq_abs, sq_abs]),
      integral_radialMeasure, hcongr2, integral_Ioo_mul_indicator ha.le hbR]
    have hsimp : ∀ s ∈ Ioo a b, s ^ (n - 1) * ((s ^ (n - 1))⁻¹) ^ 2 = (s ^ (n - 1))⁻¹ :=
      fun s hs ↦ by rw [sq, ← mul_assoc, mul_inv_cancel₀ (pow_pos (ha.trans hs.1) _).ne', one_mul]
    have h3 : ∫ s in Ioo a b, s ^ (n - 1) * ((s ^ (n - 1))⁻¹) ^ 2 ≤
        ∫ _ in Ioo a b, (a ^ (n - 1))⁻¹ := by
      refine integral_mono_ae (hint_inv.congr_fun (fun s hs ↦ (hsimp s hs).symm) measurableSet_Ioo)
        (integrableOn_const measure_Ioo_lt_top.ne) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [hsimp s hs]; exact inv_anti₀ hap (pow_le_pow_left₀ ha.le hs.1.le _)
    have hvol : volume.real (Ioo a b) = b - a := by simp [Measure.real, hab]
    simpa [setIntegral_const, hvol, smul_eq_mul] using h3
  calc |∫ s in a..b, (radialDerivL n R hn u : ℝ → ℝ) s|
      = |⟪gLp, radialDerivL n R hn u⟫_ℝ| := by rw [hinner]
    _ ≤ ‖gLp‖ * ‖radialDerivL n R hn u‖ := abs_real_inner_le_norm _ _
    _ ≤ Real.sqrt ((b - a) * (a ^ (n - 1))⁻¹) * ‖radialDerivL n R hn u‖ :=
        mul_le_mul_of_nonneg_right
          ((Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hnorm_sq))
          (norm_nonneg _)

/-- Explicit 1D trace constant `√((R - r) * r^{-(n-1)})` bounding `|u(r)|` on `(0, R]`. -/
def radialTraceConst (n : ℕ) (r R : ℝ) : ℝ := Real.sqrt ((R - r) * (r ^ (n - 1))⁻¹)

/-- Definitional formula for `radialTraceConst`. -/
theorem radialTraceConst_def (n : ℕ) (r R : ℝ) :
    radialTraceConst n r R = Real.sqrt ((R - r) * (r ^ (n - 1))⁻¹) := by
  rw [radialTraceConst]

/-- `radialTraceConst` is nonnegative. -/
theorem radialTraceConst_nonneg (n : ℕ) (r R : ℝ) : 0 ≤ radialTraceConst n r R := Real.sqrt_nonneg _

/-- Pointwise trace bound `|radialRep u r| ≤ radialTraceConst n r R * ‖radialDerivL u‖` for
`r ∈ (0, R]`. -/
theorem abs_radialRep_le {n : ℕ} {R r : ℝ} {hn : 1 ≤ n} (hr : r ∈ Ioc 0 R) (u : RadialH10 n R) :
    |radialRep n R hn u r| ≤ radialTraceConst n r R * ‖radialDerivL n R hn u‖ := by
  rw [radialRep_of_mem u hr, abs_neg, radialTraceConst_def]
  exact abs_integral_Icc_radialDerivL_le hn hr.1 hr.2 le_rfl u

/-- Quantitative `1/2`-Hölder equicontinuity estimate on `[a, R] ⊂ (0, R]`:
`|radialRep u s - radialRep u t| ≤ √(|s - t| * (a ^ (n - 1))⁻¹) * ‖radialDerivL u‖`. -/
theorem abs_radialRep_sub_le {n : ℕ} {R a s t : ℝ} {hn : 1 ≤ n} (ha : 0 < a)
    (hs : s ∈ Icc a R) (ht : t ∈ Icc a R) (u : RadialH10 n R) :
    |radialRep n R hn u s - radialRep n R hn u t| ≤
      Real.sqrt (|s - t| * (a ^ (n - 1))⁻¹) * ‖radialDerivL n R hn u‖ := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm (radialRep n R hn u s), abs_sub_comm s t]; exact this ht hs (le_of_not_ge hst)
  have h1 := abs_integral_Icc_radialDerivL_le hn (ha.trans_le hs.1) hst ht.2 u
  rw [integral_radialDerivL_eq_radialRep_sub (ha.trans_le hs.1) hst ht.2 u, abs_sub_comm] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (norm_nonneg _))
  rw [← abs_of_nonneg (sub_nonneg.mpr hst), abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos ha _) (pow_le_pow_left₀ ha.le hs.1 _))
    (abs_nonneg _)

private lemma norm_radialRep_le_op {n : ℕ} {R r : ℝ} (hn : 1 ≤ n) (hr : 0 < r ∧ r ≤ R)
    (u : RadialH10 n R) :
    ‖radialRep n R hn u r‖ ≤ radialTraceConst n r R * (Real.sqrt (sphereArea n))⁻¹ * ‖u‖ := by
  rw [Real.norm_eq_abs, mul_assoc]
  exact (abs_radialRep_le hr u).trans
    (mul_le_mul_of_nonneg_left (norm_radialDerivL_le hn u) (radialTraceConst_nonneg n r R))

/-- Continuous point evaluation functional `u ↦ radialRep u r` on `RadialH10 n R` for
`0 < r ≤ R`. -/
def radialEvalL (n : ℕ) (R : ℝ) (hn : 1 ≤ n) (r : ℝ) (hr : 0 < r ∧ r ≤ R) :
    RadialH10 n R →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ radialRep n R hn u r
      map_add' := fun u v ↦ radialRep_add u v r
      map_smul' := fun c u ↦ by simpa [smul_eq_mul] using radialRep_smul c u r }
    (radialTraceConst n r R * (Real.sqrt (sphereArea n))⁻¹) (norm_radialRep_le_op hn hr)

/-- Definitional formula for `radialEvalL`. -/
theorem radialEvalL_def (n : ℕ) (R : ℝ) (hn : 1 ≤ n) (r : ℝ) (hr : 0 < r ∧ r ≤ R)
    (u : RadialH10 n R) : radialEvalL n R hn r hr u = radialRep n R hn u r := by
  rw [radialEvalL, LinearMap.mkContinuous_apply]; rfl

/-- Pointwise evaluation formula for `radialEvalL`. -/
@[simp, grind =]
theorem radialEvalL_apply (n : ℕ) (R : ℝ) (hn : 1 ≤ n) (r : ℝ) (hr : 0 < r ∧ r ≤ R)
    (u : RadialH10 n R) : radialEvalL n R hn r hr u = radialRep n R hn u r :=
  radialEvalL_def n R hn r hr u

/-- Weak convergence in `RadialH10 n R` implies pointwise convergence of `radialRep` on
`(0, R]`. -/
theorem tendsto_radialRep_of_tendsto_weakSpace {α : Type*} {l : Filter α} {n : ℕ} {R : ℝ}
    {hn : 1 ≤ n} {u : α → RadialH10 n R} {u₀ : RadialH10 n R}
    (h : Tendsto (fun k ↦ toWeakSpace ℝ (RadialH10 n R) (u k)) l
      (𝓝 (toWeakSpace ℝ (RadialH10 n R) u₀))) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    Tendsto (fun k ↦ radialRep n R hn (u k) r) l (𝓝 (radialRep n R hn u₀ r)) :=
  (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp h) (radialEvalL n R hn r hr)

/-- Weak convergence of a sequence in `RadialH10 n R` implies uniform convergence of `radialRep`
on every compact subinterval `[a, R] ⊂ (0, R]`. -/
theorem tendstoUniformlyOn_radialRep_of_tendsto_weakSpace {n : ℕ} {R a : ℝ} {hn : 1 ≤ n}
    (ha : 0 < a) {u : ℕ → RadialH10 n R} {u₀ : RadialH10 n R}
    (h : Tendsto (fun k ↦ toWeakSpace ℝ (RadialH10 n R) (u k)) atTop
      (𝓝 (toWeakSpace ℝ (RadialH10 n R) u₀))) :
    TendstoUniformlyOn (fun k r ↦ radialRep n R hn (u k) r) (radialRep n R hn u₀) atTop
      (Icc a R) := by
  classical
  rcases lt_or_ge R a with hRa | haR
  · rw [Icc_eq_empty hRa.not_ge]; exact tendstoUniformlyOn_empty
  let g : ℕ → RadialH10 n R →L[ℝ] ℝ := fun k ↦
    (InnerProductSpace.toDual ℝ (RadialH10 n R) (u k) : RadialH10 n R →L[ℝ] ℝ)
  have hbdd : ∀ v : RadialH10 n R, ∃ C, ∀ k : ℕ, ‖g k v‖ ≤ C := fun v ↦ by
    let f : StrongDual ℝ (RadialH10 n R) := InnerProductSpace.toDual ℝ (RadialH10 n R) v
    have hlim : Tendsto (fun k ↦ g k v) atTop (𝓝 (f u₀)) := by
      simpa only [g, f, LinearIsometryEquiv.coe_coe, InnerProductSpace.toDual_apply_apply,
        real_inner_comm] using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp h) f
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).exists_norm_le
    exact ⟨C, fun k ↦ hC _ ⟨k, rfl⟩⟩
  obtain ⟨M, hM⟩ := banach_steinhaus hbdd
  have hu_bd : ∀ k : ℕ, ‖u k‖ ≤ M := fun k ↦ by simpa [g, LinearIsometryEquiv.norm_map] using hM k
  let C₀ : ℝ := (Real.sqrt (sphereArea n))⁻¹ * (M + ‖u₀‖) + 1
  have hC₀ : 0 < C₀ := by have := (norm_nonneg (u 0)).trans (hu_bd 0); positivity
  have hderiv_bd : ∀ k : ℕ, ‖radialDerivL n R hn (u k - u₀)‖ ≤ C₀ := fun k ↦
    calc ‖radialDerivL n R hn (u k - u₀)‖
        ≤ (Real.sqrt (sphereArea n))⁻¹ * ‖u k - u₀‖ := norm_radialDerivL_le hn _
      _ ≤ (Real.sqrt (sphereArea n))⁻¹ * (M + ‖u₀‖) := by
          gcongr; linarith [norm_sub_le (u k) u₀, hu_bd k]
      _ ≤ C₀ := by dsimp [C₀]; linarith
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let A : ℝ := C₀ * Real.sqrt (a ^ (n - 1))⁻¹ + 1
  have hA : 0 < A := by positivity
  let δ : ℝ := (ε / (2 * A)) ^ 2
  have hδ : 0 < δ := sq_pos_of_pos (div_pos hε (by positivity))
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ :=
    Metric.finite_approx_of_totallyBounded (isCompact_Icc (a := a) (b := R)).totallyBounded δ hδ
  have hpt : ∀ t ∈ F, ∃ N : ℕ, ∀ k ≥ N,
      |radialRep n R hn (u k) t - radialRep n R hn u₀ t| < ε / 2 := fun t ht ↦ by
    have htend := tendsto_radialRep_of_tendsto_weakSpace (hn := hn) h
      ⟨ha.trans_le (hF_sub ht).1, (hF_sub ht).2⟩
    simpa [Real.dist_eq] using (Metric.tendsto_atTop.mp htend) (ε / 2) (by linarith)
  choose Nf hNf using hpt
  let N : ℕ := hF_fin.toFinset.sup fun t ↦ if ht : t ∈ F then Nf t ht else 0
  rw [eventually_atTop]; refine ⟨N, fun k hk r hr ↦ ?_⟩
  obtain ⟨t, htF, hrt⟩ := Set.mem_iUnion₂.mp (hF_cov hr)
  have hleN : Nf t htF ≤ N := by
    simpa [htF] using Finset.le_sup (f := fun s ↦ if hs : s ∈ F then Nf s hs else 0)
      (hF_fin.mem_toFinset.mpr htF)
  have hkt := hNf t htF k (hleN.trans hk)
  have hequi : |radialRep n R hn (u k - u₀) r - radialRep n R hn (u k - u₀) t| < ε / 2 := by
    have hsqrt := Real.sqrt_lt_sqrt
      (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (pow_nonneg ha.le (n - 1))))
      (mul_lt_mul_of_pos_right (by simpa [Real.dist_eq] using hrt)
        (inv_pos.mpr (pow_pos ha (n - 1))))
    have hval : Real.sqrt (δ * (a ^ (n - 1))⁻¹) = (ε / (2 * A)) * Real.sqrt (a ^ (n - 1))⁻¹ := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_pos hε (by positivity)).le]
    calc |radialRep n R hn (u k - u₀) r - radialRep n R hn (u k - u₀) t|
        ≤ Real.sqrt (|r - t| * (a ^ (n - 1))⁻¹) * ‖radialDerivL n R hn (u k - u₀)‖ :=
          abs_radialRep_sub_le (hn := hn) ha hr (hF_sub htF) (u k - u₀)
      _ ≤ Real.sqrt (δ * (a ^ (n - 1))⁻¹) * C₀ :=
          mul_le_mul hsqrt.le (hderiv_bd k) (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = (ε / (2 * A)) * (C₀ * Real.sqrt (a ^ (n - 1))⁻¹) := by rw [hval]; ring
      _ < (ε / (2 * A)) * A :=
          mul_lt_mul_of_pos_left (by dsimp [A]; linarith) (div_pos hε (by positivity))
      _ = ε / 2 := by field_simp [hA.ne']
  rw [Real.dist_eq, abs_sub_comm]
  calc |radialRep n R hn (u k) r - radialRep n R hn u₀ r|
      = |(radialRep n R hn (u k - u₀) r - radialRep n R hn (u k - u₀) t) +
          (radialRep n R hn (u k) t - radialRep n R hn u₀ t)| := by simp [radialRep_sub]
    _ ≤ |radialRep n R hn (u k - u₀) r - radialRep n R hn (u k - u₀) t| +
          |radialRep n R hn (u k) t - radialRep n R hn u₀ t| := abs_add_le _ _
    _ < ε := by linarith [add_lt_add hequi hkt]

/-- Norm convergence in `RadialH10 n R` implies uniform convergence of `radialRep` on every
compact subinterval `[a, R] ⊂ (0, R]`. -/
theorem tendstoUniformlyOn_radialRep_of_tendsto {α : Type*} {l : Filter α} {n : ℕ} {R a : ℝ}
    {hn : 1 ≤ n} (ha : 0 < a) {u : α → RadialH10 n R} {u₀ : RadialH10 n R}
    (h : Tendsto u l (𝓝 u₀)) :
    TendstoUniformlyOn (fun k r ↦ radialRep n R hn (u k) r) (radialRep n R hn u₀) l
      (Icc a R) := by
  rcases lt_or_ge R a with hRa | haR
  · rw [Icc_eq_empty hRa.not_ge]; exact tendstoUniformlyOn_empty
  let C : ℝ := radialTraceConst n a R * (Real.sqrt (sphereArea n))⁻¹ + 1
  have hC : 0 < C := by have := radialTraceConst_nonneg n a R; positivity
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp h) (ε / C) (div_pos hε hC)] with k hk r hr
  rw [Real.dist_eq, abs_sub_comm, ← radialRep_sub]
  have htr : radialTraceConst n r R ≤ radialTraceConst n a R := by
    rw [radialTraceConst_def, radialTraceConst_def]
    exact Real.sqrt_le_sqrt (mul_le_mul (by linarith [hr.1])
      (inv_anti₀ (pow_pos ha _) (pow_le_pow_left₀ ha.le hr.1 _))
      (inv_nonneg.mpr (pow_nonneg (ha.trans_le hr.1).le _)) (sub_nonneg.mpr (hr.1.trans hr.2)))
  calc |radialRep n R hn (u k - u₀) r|
      ≤ radialTraceConst n r R * (Real.sqrt (sphereArea n))⁻¹ * ‖u k - u₀‖ := by
        simpa [Real.norm_eq_abs] using norm_radialRep_le_op hn ⟨ha.trans_le hr.1, hr.2⟩ (u k - u₀)
    _ ≤ C * ‖u k - u₀‖ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right htr (by positivity)).trans (by dsimp [C]; linarith))
        (norm_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hk) hC
    _ = ε := mul_div_cancel₀ _ hC.ne'

/-! ### 3. Smooth Radial Cutoff Multiplication `radialCutoffMulL` -/

private lemma gradient_comp_norm_of_ne_zero {n : ℕ} {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    {x : EuclideanSpace ℝ (Fin n)} (hx0 : x ≠ 0) :
    ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ η ‖y‖) x = deriv η ‖x‖ • (‖x‖⁻¹ • x) :=
  (((hη.differentiable (by simp) ‖x‖).hasDerivAt.comp_hasGradientAt
    (hasGradientAt_norm_of_ne_zero hx0))).gradient

private lemma contDiffSMul_norm_bound {n : ℕ} {R : ℝ} {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    {δ : ℝ} (hδ : 0 < δ) (hconst : ∀ r ∈ Metric.ball (0 : ℝ) δ, η r = η 0) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ x ∈ (radialBall n R : Set (EuclideanSpace ℝ (Fin n))), |η ‖x‖| ≤ M) ∧
      (∀ x ∈ (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
        ‖∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ η ‖y‖) x‖ ≤ M) := by
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image
    (hη.continuous.abs.continuousOn (s := Icc 0 (max R 0)))
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.bddAbove_image
    ((hη.continuous_deriv (by simp)).abs.continuousOn (s := Icc 0 (max R 0)))
  have hmem : ∀ x ∈ (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
      ‖x‖ ∈ Icc 0 (max R 0) := fun x hx ↦
    ⟨norm_nonneg x, (mem_radialBall_iff.mp hx).le.trans (le_max_left _ _)⟩
  refine ⟨max (max M₁ M₂) 0, le_max_right _ _,
    fun x hx ↦ (hM₁ ⟨‖x‖, hmem x hx, rfl⟩).trans ((le_max_left M₁ M₂).trans (le_max_left _ _)),
    fun x hx ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · have hloc : (fun y : EuclideanSpace ℝ (Fin n) ↦ η ‖y‖) =ᶠ[𝓝 0] fun _ ↦ η 0 :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun y hy ↦
        hconst ‖y‖ (by simpa [Metric.mem_ball, dist_zero_right] using mem_ball_zero_iff.mp hy)
    rw [((hasGradientAt_const (0 : EuclideanSpace ℝ (Fin n)) (η 0)).congr_of_eventuallyEq
      hloc).gradient, norm_zero]; exact le_max_right _ _
  · rw [gradient_comp_norm_of_ne_zero hη hx0, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (norm_smul_inv_norm_le_one x)).trans
      ((hM₂ ⟨‖x‖, hmem x hx, rfl⟩).trans ((le_max_right M₁ M₂).trans (le_max_left _ _)))

private def radialCutoffMulW1p (n : ℕ) (R : ℝ) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    {δ : ℝ} (hδ : 0 < δ) (hconst : ∀ r ∈ Metric.ball (0 : ℝ) δ, η r = η 0) :
    TauCeti.W1p volume (radialBall n R) 2 →L[ℝ] TauCeti.W1p volume (radialBall n R) 2 :=
  let hbd := contDiffSMul_norm_bound (n := n) (R := R) hη hδ hconst
  TauCeti.W1p.contDiffSMulL (fun x ↦ η ‖x‖) (contDiff_comp_norm_of_const_near_zero hη hδ hconst)
    hbd.choose_spec.1 hbd.choose_spec.2.1 hbd.choose_spec.2.2

private lemma radialCutoffMulW1p_value_ae (n : ℕ) (R : ℝ) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    {δ : ℝ} (hδ : 0 < δ) (hconst : ∀ r ∈ Metric.ball (0 : ℝ) δ, η r = η 0)
    (w : TauCeti.W1p volume (radialBall n R) 2) :
    (TauCeti.W1p.value (radialCutoffMulW1p n R η hη hδ hconst w) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ η ‖x‖ * TauCeti.W1p.value w x := by
  rw [radialCutoffMulW1p, TauCeti.W1p.contDiffSMulL_apply]
  exact (TauCeti.W1p.value_contDiffSMul_ae _ _ _ _ w).mono fun x hx ↦ by
    simpa [smul_eq_mul] using hx

private lemma radialCutoffMulW1p_mem_radialLpSubspace {n : ℕ} {R : ℝ} (η : ℝ → ℝ)
    (hη : ContDiff ℝ ∞ η) {δ : ℝ} (hδ : 0 < δ)
    (hconst : ∀ r ∈ Metric.ball (0 : ℝ) δ, η r = η 0) (u : RadialH10 n R) :
    TauCeti.W1p.value (radialCutoffMulW1p n R η hη hδ hconst
      ((u : TauCeti.W1p0 volume (radialBall n R) 2) : TauCeti.W1p volume (radialBall n R) 2)) ∈
      radialLpSubspace n R 2 := by
  have hval := radialCutoffMulW1p_value_ae n R η hη hδ hconst
    ((u : TauCeti.W1p0 volume (radialBall n R) 2) : TauCeti.W1p volume (radialBall n R) 2)
  by_cases hn : 1 ≤ n
  · rw [mem_radialLpSubspace_iff_exists_radial_ae hn]
    refine ⟨fun r ↦ η r * radialValL n R hn u r, ?_⟩
    filter_upwards [hval, radialValL_ae (hn := hn) u] with x hx1 hx2; rw [hx1, hx2]
  · have hnx0 : ∀ x : EuclideanSpace ℝ (Fin n), x = 0 := fun x ↦
      PiLp.ext fun i ↦ absurd i.isLt (by omega)
    let w : TauCeti.W1p0 volume (radialBall n R) 2 := u
    let f : Lp ℝ 2 (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))) :=
      TauCeti.W1p.value (w : TauCeti.W1p volume (radialBall n R) 2)
    have hf : f ∈ radialLpSubspace n R 2 := by
      have hu : w ∈ radialH10Submodule n R := u.2
      rwa [radialH10Submodule_def, ClosedSubmodule.mem_comap, TauCeti.W1p0.valueL_apply] at hu
    have heq : TauCeti.W1p.value (radialCutoffMulW1p n R η hη hδ hconst
        ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
          TauCeti.W1p volume (radialBall n R) 2)) = η 0 • f := by
      refine Lp.ext ?_
      filter_upwards [hval, Lp.coeFn_smul (η 0) f] with x hx1 hx2
      rw [hx1, hx2, hnx0 x, norm_zero, Pi.smul_apply, smul_eq_mul]
    rw [heq]; exact (radialLpSubspace n R 2).toSubmodule.smul_mem (η 0) hf

/-- Continuous linear multiplication operator `u ↦ η(|·|) u` on `RadialH10 n R` for any smooth
function `η : ℝ → ℝ` constant near `0`. -/
def radialCutoffMulL (n : ℕ) (R : ℝ) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    {δ : ℝ} (hδ : 0 < δ) (hconst : ∀ r ∈ Metric.ball (0 : ℝ) δ, η r = η 0) :
    RadialH10 n R →L[ℝ] RadialH10 n R :=
  let S : TauCeti.W1p0 volume (radialBall n R) 2 →L[ℝ]
      TauCeti.W1p0 volume (radialBall n R) 2 :=
    ((radialCutoffMulW1p n R η hη hδ hconst).comp
      (TauCeti.w1p0Submodule volume (radialBall n R) 2).toSubmodule.subtypeL).codRestrict
      (TauCeti.w1p0Submodule volume (radialBall n R) 2).toSubmodule fun u ↦ by
        change radialCutoffMulW1p n R η hη hδ hconst (u : TauCeti.W1p volume (radialBall n R) 2) ∈
          TauCeti.w1p0Submodule volume (radialBall n R) 2
        rw [radialCutoffMulW1p, TauCeti.W1p.contDiffSMulL_apply]
        exact TauCeti.W1p.contDiffSMul_mem_w1p0Submodule _ _ _ _ u.2
  (S.comp (RadialH10.subtypeL n R)).codRestrict (radialH10Submodule n R).toSubmodule fun u ↦ by
    rw [ClosedSubmodule.mem_toSubmodule_iff, radialH10Submodule_def, ClosedSubmodule.mem_comap,
      TauCeti.W1p0.valueL_apply]
    change TauCeti.W1p.value (radialCutoffMulW1p n R η hη hδ hconst
      ((RadialH10.subtypeL n R u : TauCeti.W1p0 volume (radialBall n R) 2) :
        TauCeti.W1p volume (radialBall n R) 2)) ∈ radialLpSubspace n R 2
    rw [RadialH10.subtypeL_apply]
    exact radialCutoffMulW1p_mem_radialLpSubspace η hη hδ hconst u
private lemma coe_radialCutoffMulL (n : ℕ) (R : ℝ) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    {δ : ℝ} (hδ : 0 < δ) (hconst : ∀ r ∈ Metric.ball (0 : ℝ) δ, η r = η 0) (u : RadialH10 n R) :
    ((radialCutoffMulL n R η hη hδ hconst u : TauCeti.W1p0 volume (radialBall n R) 2) :
      TauCeti.W1p volume (radialBall n R) 2) =
      radialCutoffMulW1p n R η hη hδ hconst
        ((u : TauCeti.W1p0 volume (radialBall n R) 2) : TauCeti.W1p volume (radialBall n R) 2) := by
  rw [radialCutoffMulL]; change radialCutoffMulW1p n R η hη hδ hconst
    ((RadialH10.subtypeL n R u : TauCeti.W1p0 volume (radialBall n R) 2) :
      TauCeti.W1p volume (radialBall n R) 2) = _; rw [RadialH10.subtypeL_apply]
/-- Almost-everywhere `W1p.value` formula for `radialCutoffMulL u` on `B_R`. -/
theorem value_radialCutoffMulL_ae {n : ℕ} {R : ℝ} (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    {δ : ℝ} (hδ : 0 < δ) (hconst : ∀ r ∈ Metric.ball (0 : ℝ) δ, η r = η 0) (u : RadialH10 n R) :
    (TauCeti.W1p.value ((radialCutoffMulL n R η hη hδ hconst u :
        TauCeti.W1p0 volume (radialBall n R) 2) :
      TauCeti.W1p volume (radialBall n R) 2) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ η ‖x‖ * TauCeti.W1p.value ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
        TauCeti.W1p volume (radialBall n R) 2) x := by
  rw [coe_radialCutoffMulL]; exact radialCutoffMulW1p_value_ae n R η hη hδ hconst _
/-- Almost-everywhere radial value formula
`radialValL (radialCutoffMulL u) r = η r * radialValL u r`. -/
theorem radialValL_radialCutoffMulL_ae {n : ℕ} {R : ℝ} (hn : 1 ≤ n) (η : ℝ → ℝ)
    (hη : ContDiff ℝ ∞ η) {δ : ℝ} (hδ : 0 < δ)
    (hconst : ∀ r ∈ Metric.ball (0 : ℝ) δ, η r = η 0) (u : RadialH10 n R) :
    (radialValL n R hn (radialCutoffMulL n R η hη hδ hconst u) : ℝ → ℝ) =ᵐ[radialMeasure n R]
      fun r ↦ η r * radialValL n R hn u r := by
  rw [Filter.EventuallyEq, ← ae_comp_norm_ball_iff hn R]
  filter_upwards [radialValL_ae (hn := hn) (radialCutoffMulL n R η hη hδ hconst u),
    value_radialCutoffMulL_ae η hη hδ hconst u, radialValL_ae (hn := hn) u] with x hx1 hx2 hx3
  rw [← hx1, hx2, hx3]
/-- Pointwise formula `radialRep (radialCutoffMulL u) r = η r * radialRep u r` on `(0, R]`. -/
theorem radialRep_radialCutoffMulL {n : ℕ} {R : ℝ} (hn : 1 ≤ n) (η : ℝ → ℝ)
    (hη : ContDiff ℝ ∞ η) {δ : ℝ} (hδ : 0 < δ)
    (hconst : ∀ r ∈ Metric.ball (0 : ℝ) δ, η r = η 0) (u : RadialH10 n R)
    {r : ℝ} (hr : r ∈ Ioc 0 R) :
    radialRep n R hn (radialCutoffMulL n R η hη hδ hconst u) r = η r * radialRep n R hn u r := by
  have hae : (radialRep n R hn (radialCutoffMulL n R η hη hδ hconst u)) =ᵐ[
      volume.restrict (Ioo 0 R)] fun s ↦ η s * radialRep n R hn u s := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [ae_radialMeasure_iff.mp
        (radialRep_ae_eq_radialValL (radialCutoffMulL n R η hη hδ hconst u)),
      ae_radialMeasure_iff.mp (radialValL_radialCutoffMulL_ae hn η hη hδ hconst u),
      ae_radialMeasure_iff.mp (radialRep_ae_eq_radialValL u)] with s h1 h2 h3 hs
    rw [h1 hs, h2 hs, h3 hs]
  have hcont1 := continuousOn_radialRep (hn := hn) (radialCutoffMulL n R η hη hδ hconst u)
  have hcont2 := hη.continuous.continuousOn.mul (continuousOn_radialRep (hn := hn) u)
  exact ((Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (hcont1.mono Ioo_subset_Ioc_self)
    (hcont2.mono Ioo_subset_Ioc_self)).of_subset_closure hcont1 hcont2 Ioo_subset_Ioc_self
      (Ioc_subset_Icc_self.trans (closure_Ioo (hr.1.trans_le hr.2).ne).ge)) hr
/-- Almost-everywhere product rule for the radial weak derivative:
`radialDerivL (radialCutoffMulL u) =ᵐ η * radialDerivL u + η' * radialValL u`. -/
theorem radialDerivL_radialCutoffMulL_ae {n : ℕ} {R : ℝ} (hn : 1 ≤ n) (η : ℝ → ℝ)
    (hη : ContDiff ℝ ∞ η) {δ : ℝ} (hδ : 0 < δ)
    (hconst : ∀ r ∈ Metric.ball (0 : ℝ) δ, η r = η 0) (u : RadialH10 n R) :
    (radialDerivL n R hn (radialCutoffMulL n R η hη hδ hconst u) : ℝ → ℝ) =ᵐ[radialMeasure n R]
      fun r ↦ η r * radialDerivL n R hn u r + deriv η r * radialValL n R hn u r := by
  rw [Filter.EventuallyEq, ← ae_comp_norm_ball_iff hn R]
  have hbd := contDiffSMul_norm_bound (n := n) (R := R) hη hδ hconst
  have hgrad := TauCeti.W1p.gradient_contDiffSMul_ae
    (contDiff_comp_norm_of_const_near_zero hη hδ hconst)
    hbd.choose_spec.1 hbd.choose_spec.2.1 hbd.choose_spec.2.2
    ((u : TauCeti.W1p0 volume (radialBall n R) 2) : TauCeti.W1p volume (radialBall n R) 2)
  filter_upwards [ae_restrict_of_ae (ae_ne_zero_euclidean hn),
    radialGradL_ae hn (radialCutoffMulL n R η hη hδ hconst u),
    hgrad, radialGradL_ae hn u, radialValL_ae (hn := hn) u] with x hx0 hglv hgr hglu hval
  have heq : (radialDerivL n R hn (radialCutoffMulL n R η hη hδ hconst u) ‖x‖) • (‖x‖⁻¹ • x) =
      η ‖x‖ • ((radialDerivL n R hn u ‖x‖) • (‖x‖⁻¹ • x)) +
        radialValL n R hn u ‖x‖ • ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ η ‖y‖) x := by
    rw [← hglv, radialGradL_apply, coe_radialCutoffMulL, radialCutoffMulW1p,
      TauCeti.W1p.contDiffSMulL_apply]
    exact hgr.trans (by rw [← radialGradL_apply u, hglu, hval])
  have hunit : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm hx0
  simpa [gradient_comp_norm_of_ne_zero hη hx0, inner_add_left, real_inner_smul_left,
    hunit, mul_comm] using
    congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, ‖x‖⁻¹ • x⟫_ℝ) heq
/-- Existence of a smooth cutoff `ρ ∈ C^∞(ℝ, [0, 1])` with `ρ = 0` on `(-∞, a]` and
`ρ = 1` on `[b, ∞)` whenever `a < b`. -/
theorem exists_smoothCutoff {a b : ℝ} (hab : a < b) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ r ≤ a, ρ r = 0) ∧ (∀ r ≥ b, ρ r = 1) ∧
      (∀ r, ρ r ∈ Icc 0 1) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨fun r ↦ Real.smoothTransition ((r - a) / (b - a)),
    Real.smoothTransition.contDiff.comp (by fun_prop),
    fun r hr ↦ Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hba.le),
    fun r hr ↦ Real.smoothTransition.one_of_one_le ((one_le_div hba).mpr (by linarith)),
    fun r ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩
end Papers.arxiv_2609_16481
end
