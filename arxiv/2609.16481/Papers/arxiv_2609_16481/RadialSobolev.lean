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
public import Papers.arxiv_2609_16481.RadialSpaces
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Weighted Radial Sobolev Space, Embeddings, and Form Boundedness (`arXiv:2609.16481`)

Radial Sobolev space $H^1_{w,R}(0, R)$ realized as the radial subspace of $H^1_0(B_R)$, compact
embedding $H^1_{w,R}(0, R) \hookrightarrow L^2_w(0, R)$ and subcritical radial Sobolev embeddings
$H^1_{w,R}(0, R) \hookrightarrow L^q_w(0, R)$ ($1/2 - 1/q < 1/n$), together with the quadratic form
$a_q$, its uniform-on-bounded-sets infinitesimal form bound in
$L^p_w(0, R)$ for $p > n/2$, lower semiboundedness, compact resolvent, and discrete spectral
sequence from Zhibo Cheng, Yuchao He, Sunan Wang, and
Yonghui Xia, *Finite inverse nodal problems for singular weighted Sturm--Liouville equations:
variational selection and spectral matching* (`arXiv:2609.16481v2`).

## Main declarations

- **Radial Sobolev space `H¹_{w,R}(0, R)`**: `radialH10Submodule`, `RadialH10`, `radialValL`,
  `radialValL_ae`, `isCompactOperator_radialValL`, `denseRange_radialValL`, `radialGradL`,
  `radialDirichletForm`, `norm_sq_radialH10_eq`, `radialTestFunLift`, `radialTestFunc`,
  `radialDirichletForm_radialTestFunc`.
- **Radial Sobolev embeddings**: `radialSobolevConst`, `eLpNorm_radialValL_le_of_subcritical`,
  `radialSobolevEmbed`, `isCompactOperator_radialSobolevEmbed`, `twoMulConjExp`,
  `radialValL_memLp_two_mul_conj`.
- **Quadratic form and infinitesimal form bound**:
  `integral_abs_mul_radialValL_sq_le_holder_sobolev`,
  `radialFormBoundConst`, `integral_abs_mul_radialValL_sq_le_of_norm_le`,
  `integral_abs_mul_radialValL_sq_le`, `radialPotentialForm`, `radialPotentialFormOp`,
  `radialForm`, `radialShiftedForm`, `radialForm_lower_bound`, `isCoercive_radialShiftedForm`,
  `radialResolventOp`, `isCompactOperator_radialResolventOp`, `radialForm_exists_spectral_sequence`.

## Source correspondence

Corresponds to `radial_inverse_nodal260916.tex`
(`arXiv:2609.16481v2`):
- Section 1 (lines 207--217): `RadialH10`, `radialDirichletForm`, `norm_sq_radialH10_eq`,
  `radialDirichletForm_radialTestFunc`.
- Section 2 (`\label{eq:quadratic-form}`, lines 594--613): `radialForm`.
- Section 2 (`\label{lem:form-bounded}`, lines 681--738, and uniform bound lines 812--820):
  `radialSobolevEmbed`, `isCompactOperator_radialSobolevEmbed`,
  `integral_abs_mul_radialValL_sq_le_of_norm_le`, `isCoercive_radialShiftedForm`,
  `isCompactOperator_radialResolventOp`, `radialForm_exists_spectral_sequence`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16481

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma nontrivial_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  inferInstance

/-! ### 1. Exact Radial Sobolev Space `H¹_{w,R}(0, R)` and Dirichlet Form -/

/-- The closed radial subspace `H¹_{w,R}(0, R)` inside `H¹₀(B_R)`, consisting of functions
`u ∈ H¹₀(B_R)` whose `L²(B_R)` value lies in the closed radial subspace `radialLpSubspace`. -/
def radialH10Submodule (n : ℕ) (R : ℝ) :
    ClosedSubmodule ℝ (TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (radialBall n R) 2) :=
  (radialLpSubspace n R 2).comap TauCeti.W1p0.valueL

/-- Definitional formula for `radialH10Submodule`. -/
theorem radialH10Submodule_def (n : ℕ) (R : ℝ) :
    radialH10Submodule n R = (radialLpSubspace n R 2).comap TauCeti.W1p0.valueL := by
  rw [radialH10Submodule]

/-- The radial Sobolev space `H¹_{w,R}(0, R)` realized as the closed radial subspace of
`H¹₀(B_R)`. -/
@[expose] def RadialH10 (n : ℕ) (R : ℝ) : Type :=
  (radialH10Submodule n R).toSubmodule

/-- Normed group structure on `RadialH10 n R` inherited from `H¹₀(B_R)`. -/
instance instNormedAddCommGroupRadialH10 (n : ℕ) (R : ℝ) :
    NormedAddCommGroup (RadialH10 n R) :=
  Submodule.normedAddCommGroup (radialH10Submodule n R).toSubmodule

/-- Hilbert inner product structure on `RadialH10 n R` inherited from `H¹₀(B_R)`. -/
instance instInnerProductSpaceRadialH10 (n : ℕ) (R : ℝ) :
    InnerProductSpace ℝ (RadialH10 n R) :=
  Submodule.innerProductSpace (radialH10Submodule n R).toSubmodule

/-- Completeness of `RadialH10` as a closed subspace of the Hilbert space `H¹₀(B_R)`. -/
instance instCompleteSpaceRadialH10 (n : ℕ) (R : ℝ) : CompleteSpace (RadialH10 n R) :=
  (radialH10Submodule n R).isClosed.completeSpace_coe

/-- Canonical coercion from `RadialH10 n R` into `H¹₀(B_R)`. -/
instance instCoeRadialH10 (n : ℕ) (R : ℝ) :
    CoeOut (RadialH10 n R)
      (TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2) :=
  ⟨Subtype.val⟩

/-- Two elements of `RadialH10 n R` are equal iff their underlying `H¹₀(B_R)` elements are
equal. -/
@[ext]
theorem RadialH10.ext {n : ℕ} {R : ℝ} {u v : RadialH10 n R}
    (h : (u : TauCeti.W1p0 volume (radialBall n R) 2) = v) : u = v :=
  Subtype.ext h

/-- Continuous linear inclusion `RadialH10 n R →L[ℝ] H¹₀(B_R)`. -/
def RadialH10.subtypeL (n : ℕ) (R : ℝ) :
    RadialH10 n R →L[ℝ]
      TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2 :=
  (radialH10Submodule n R).toSubmodule.subtypeL

@[simp, grind =]
theorem RadialH10.subtypeL_apply {n : ℕ} {R : ℝ} (u : RadialH10 n R) :
    RadialH10.subtypeL n R u = (u : TauCeti.W1p0 volume (radialBall n R) 2) := by
  rw [RadialH10.subtypeL]; rfl

private lemma valueL_mem_radialLpSubspace {n : ℕ} {R : ℝ} (u : RadialH10 n R) :
    TauCeti.W1p0.valueL (u : TauCeti.W1p0 volume (radialBall n R) 2) ∈
      radialLpSubspace n R 2 := by
  let w : TauCeti.W1p0 volume (radialBall n R) 2 := u
  have hu : w ∈ radialH10Submodule n R := u.2
  rwa [radialH10Submodule_def, ClosedSubmodule.mem_comap] at hu

/-- The canonical weighted radial value map `RadialH10 n R →L[ℝ] L²_w(0, R)` (`1 ≤ n`), sending `u`
to the radial profile `y ∈ L²_w(0, R)` such that `u(x) = y(|x|)` a.e. on `B_R`. -/
def radialValL (n : ℕ) (R : ℝ) (hn : 1 ≤ n) :
    RadialH10 n R →L[ℝ] Lp ℝ 2 (radialMeasure n R) :=
  (radialLpEquiv n R 2 hn).symm.toContinuousLinearMap.comp
    ((TauCeti.W1p0.valueL.comp (RadialH10.subtypeL n R)).codRestrict
      (radialLpSubspace n R 2).toSubmodule valueL_mem_radialLpSubspace)

/-- Applying `radialLpEmbed` to `radialValL u` recovers `W1p.value u` in `L²(B_R)`. -/
@[simp, grind =]
theorem radialLpEmbed_radialValL {n : ℕ} {R : ℝ} {hn : 1 ≤ n} (u : RadialH10 n R) :
    radialLpEmbed n R 2 hn (radialValL n R hn u) =
      TauCeti.W1p.value ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
        TauCeti.W1p volume (radialBall n R) 2) := by
  rw [radialValL]
  change radialLpEmbed n R 2 hn ((radialLpEquiv n R 2 hn).symm
    ⟨TauCeti.W1p0.valueL (u : TauCeti.W1p0 volume (radialBall n R) 2),
      valueL_mem_radialLpSubspace u⟩) = _
  exact (radialLpEmbed_radialLpEquiv_symm hn _).trans (TauCeti.W1p0.valueL_apply _)

/-- Almost-everywhere representation `W1p.value u x = (radialValL u) ‖x‖` on `B_R`. -/
theorem radialValL_ae {n : ℕ} {R : ℝ} {hn : 1 ≤ n} (u : RadialH10 n R) :
    (TauCeti.W1p.value ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
      TauCeti.W1p volume (radialBall n R) 2) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ radialValL n R hn u ‖x‖ := by
  rw [← radialLpEmbed_radialValL u]
  exact radialLpEmbed_ae hn (radialValL n R hn u)

/-- Exact polar norm relation `‖W1p.value u‖_{L²(B_R)} = |S^{n-1}|^{1/2} ‖radialValL u‖_{L²_w}`. -/
theorem norm_value_eq_sqrt_sphereArea_mul_norm_radialValL {n : ℕ} {R : ℝ} {hn : 1 ≤ n}
    (u : RadialH10 n R) :
    ‖TauCeti.W1p.value ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
      TauCeti.W1p volume (radialBall n R) 2)‖ =
      Real.sqrt (sphereArea n) * ‖radialValL n R hn u‖ := by
  rw [← radialLpEmbed_radialValL u, norm_radialLpEmbed hn, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]

/-- Exact polar inner-product relation on `L²(B_R)` vs `L²_w(0, R)`. -/
theorem inner_value_eq_sphereArea_mul_inner_radialValL {n : ℕ} {R : ℝ} {hn : 1 ≤ n}
    (u v : RadialH10 n R) :
    ⟪TauCeti.W1p.value ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
        TauCeti.W1p volume (radialBall n R) 2),
      TauCeti.W1p.value ((v : TauCeti.W1p0 volume (radialBall n R) 2) :
        TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ =
      sphereArea n * ⟪radialValL n R hn u, radialValL n R hn v⟫_ℝ := by
  rw [← radialLpEmbed_radialValL u, ← radialLpEmbed_radialValL v, inner_radialLpEmbed hn]

/-- `radialValL` is injective. -/
theorem radialValL_injective {n : ℕ} {R : ℝ} (hn : 1 ≤ n) :
    Function.Injective (radialValL n R hn) := by
  intro u v huv
  apply RadialH10.ext
  apply Subtype.ext
  apply TauCeti.W1p.ext_value
  rw [← radialLpEmbed_radialValL u, ← radialLpEmbed_radialValL v, huv]

/-- Rellich--Kondrachov compactness of `radialValL : RadialH10 n R →L[ℝ] L²_w(0, R)`. -/
theorem isCompactOperator_radialValL (n : ℕ) (R : ℝ) (hn : 1 ≤ n) :
    IsCompactOperator (radialValL n R hn) := by
  rw [radialValL]
  have hval : IsCompactOperator
      (TauCeti.W1p0.valueL (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (Omega := radialBall n R) (p := 2)) :=
    TauCeti.W1p0.isCompactOperator_valueL (by simp) (isBounded_radialBall n R)
  have hcomp : IsCompactOperator (TauCeti.W1p0.valueL.comp (RadialH10.subtypeL n R)) :=
    hval.comp_clm _
  have hcod : IsCompactOperator
      ((TauCeti.W1p0.valueL.comp (RadialH10.subtypeL n R)).codRestrict
        (radialLpSubspace n R 2).toSubmodule valueL_mem_radialLpSubspace) :=
    hcomp.codRestrict valueL_mem_radialLpSubspace (radialLpSubspace n R 2).isClosed
  exact hcod.clm_comp (radialLpEquiv n R 2 hn).symm.toContinuousLinearMap

/-- Weak gradient projection `RadialH10 n R →L[ℝ] L²(B_R; ℝⁿ)`. -/
def radialGradL (n : ℕ) (R : ℝ) :
    RadialH10 n R →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) 2
        (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))) :=
  TauCeti.W1p.gradientL.comp
    ((TauCeti.w1p0Submodule volume (radialBall n R) 2).toSubmodule.subtypeL.comp
      (RadialH10.subtypeL n R))

@[simp, grind =]
theorem radialGradL_apply {n : ℕ} {R : ℝ} (u : RadialH10 n R) :
    radialGradL n R u =
      TauCeti.W1p.gradient ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
        TauCeti.W1p volume (radialBall n R) 2) := by
  rw [radialGradL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, RadialH10.subtypeL_apply, TauCeti.W1p.gradientL_apply]

/-- The normalized radial Dirichlet bilinear form
`a₀(u, v) = |S^{n-1}|⁻¹ ∫_{B_R} ⟪∇u, ∇v⟫ dx = ∫₀ᴿ u'(r) v'(r) r^{n-1} dr`. -/
def radialDirichletForm (n : ℕ) (R : ℝ) :
    RadialH10 n R →L[ℝ] RadialH10 n R →L[ℝ] ℝ :=
  (sphereArea n)⁻¹ •
    ((ContinuousLinearMap.toSesqForm (radialGradL n R)).comp (radialGradL n R) :
      RadialH10 n R →L[ℝ] RadialH10 n R →L[ℝ] ℝ)

/-- Definitional formula for `radialDirichletForm`. -/
theorem radialDirichletForm_def (n : ℕ) (R : ℝ) (u v : RadialH10 n R) :
    radialDirichletForm n R u v =
      (sphereArea n)⁻¹ * ⟪radialGradL n R u, radialGradL n R v⟫_ℝ := by
  simp only [radialDirichletForm, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSesqForm_apply_coe, innerSL_apply_apply, smul_eq_mul]

/-- `radialDirichletForm` is symmetric. -/
theorem radialDirichletForm_symm {n : ℕ} {R : ℝ} (u v : RadialH10 n R) :
    radialDirichletForm n R u v = radialDirichletForm n R v u := by
  rw [radialDirichletForm_def, radialDirichletForm_def, real_inner_comm]

/-- On the diagonal, `radialDirichletForm u u = |S^{n-1}|⁻¹ ‖∇u‖²_{L²(B_R)}`. -/
@[simp, grind =]
theorem radialDirichletForm_self {n : ℕ} {R : ℝ} (u : RadialH10 n R) :
    radialDirichletForm n R u u = (sphereArea n)⁻¹ * ‖radialGradL n R u‖ ^ 2 := by
  rw [radialDirichletForm_def, real_inner_self_eq_norm_sq]

/-- `radialDirichletForm u u` is nonnegative. -/
theorem radialDirichletForm_self_nonneg {n : ℕ} {R : ℝ} (u : RadialH10 n R) :
    0 ≤ radialDirichletForm n R u u := by
  rw [radialDirichletForm_self]
  exact mul_nonneg (inv_nonneg.mpr (sphereArea_nonneg n)) (sq_nonneg _)

/-- Exact identity `‖∇u‖²_{L²(B_R)} = |S^{n-1}| * radialDirichletForm u u`. -/
theorem norm_grad_sq_eq_sphereArea_mul_radialDirichletForm {n : ℕ} {R : ℝ} (hn : 1 ≤ n)
    (u : RadialH10 n R) :
    ‖radialGradL n R u‖ ^ 2 = sphereArea n * radialDirichletForm n R u u := by
  rw [radialDirichletForm_self, ← mul_assoc, mul_inv_cancel₀ (sphereArea_pos hn).ne', one_mul]

/-- Exact polar Hilbert norm decomposition `‖u‖²_{H¹₀(B_R)} = |S^{n-1}| (a₀[u] + ‖y‖²_{L²_w})`. -/
theorem norm_sq_radialH10_eq {n : ℕ} {R : ℝ} {hn : 1 ≤ n} (u : RadialH10 n R) :
    ‖u‖ ^ 2 = sphereArea n * (radialDirichletForm n R u u + ‖radialValL n R hn u‖ ^ 2) := by
  have h1 : ‖u‖ =
      ‖((u : TauCeti.W1p0 volume (radialBall n R) 2) :
        TauCeti.W1p volume (radialBall n R) 2)‖ := rfl
  rw [h1, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    norm_value_eq_sqrt_sphereArea_mul_norm_radialValL (hn := hn), mul_pow,
    Real.sq_sqrt (sphereArea_nonneg n), ← radialGradL_apply,
    norm_grad_sq_eq_sphereArea_mul_radialDirichletForm hn]
  ring

/-- `radialDirichletForm u u` is bounded by `|S^{n-1}|⁻¹ ‖u‖²`. -/
theorem radialDirichletForm_self_le_inv_sphereArea_mul_norm_sq {n : ℕ} {R : ℝ} {hn : 1 ≤ n}
    (u : RadialH10 n R) :
    radialDirichletForm n R u u ≤ (sphereArea n)⁻¹ * ‖u‖ ^ 2 := by
  have hpos : 0 < sphereArea n := sphereArea_pos hn
  have hle : sphereArea n * radialDirichletForm n R u u ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_radialH10_eq (hn := hn)]
    nlinarith [sq_nonneg ‖radialValL n R hn u‖]
  rw [inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
  exact hle

private lemma sqrt_radialDirichletForm_le {n : ℕ} {R : ℝ} (hn : 1 ≤ n) (u : RadialH10 n R) :
    Real.sqrt (radialDirichletForm n R u u) ≤ (Real.sqrt (sphereArea n))⁻¹ * ‖u‖ := by
  rw [← Real.sqrt_inv, ← Real.sqrt_sq (norm_nonneg u),
    ← Real.sqrt_mul (inv_nonneg.mpr (sphereArea_nonneg n)),
    Real.sqrt_le_sqrt_iff (mul_nonneg (inv_nonneg.mpr (sphereArea_nonneg n)) (sq_nonneg _))]
  exact radialDirichletForm_self_le_inv_sphereArea_mul_norm_sq (hn := hn) u

private lemma hasGradientAt_norm_of_ne_zero {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) (‖x‖⁻¹ • x) x := by
  have hnorm : ‖x‖ ≠ 0 := (norm_pos_iff.mpr hx).ne'
  have hg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    simpa using TauCeti.hasGradientAt_mul_norm_sq_add 2 0 x
  have hcomp := (HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
    (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnorm)) hg).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (Real.sqrt_sq (norm_nonneg y)).symm)
  rwa [Real.sqrt_sq (norm_nonneg x), smul_smul,
    show 1 / (2 * ‖x‖) * 2 = ‖x‖⁻¹ by field_simp [hnorm]] at hcomp

private lemma contDiff_comp_norm_of_testFunction {n : ℕ} {R : ℝ}
    (φ : 𝓓((⟨Ioo 0 R, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ φ ‖x‖) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have hmem : (tsupport (φ : ℝ → ℝ))ᶜ ∈ 𝓝 ‖(0 : EuclideanSpace ℝ (Fin n))‖ := by
      rw [norm_zero]
      exact (isClosed_tsupport _).isOpen_compl.mem_nhds fun h0 ↦ (φ.tsupport_subset h0).1.false
    exact contDiffAt_const.congr_of_eventuallyEq
      ((continuous_norm.continuousAt.eventually hmem).mono fun y hy ↦
        image_eq_zero_of_notMem_tsupport hy)
  · exact φ.contDiff.contDiffAt.comp x (contDiffAt_norm ℝ hx)

private lemma tsupport_comp_norm_subset {n : ℕ} {R : ℝ}
    (φ : 𝓓((⟨Ioo 0 R, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    tsupport (fun x : EuclideanSpace ℝ (Fin n) ↦ φ ‖x‖) ⊆
      (radialBall n R : Set (EuclideanSpace ℝ (Fin n))) := by
  have hsub : Function.support (fun x : EuclideanSpace ℝ (Fin n) ↦ φ ‖x‖) ⊆
      norm ⁻¹' tsupport (φ : ℝ → ℝ) := fun x hx ↦
    subset_tsupport (φ : ℝ → ℝ) (by simpa [Function.mem_support] using hx)
  have hcl := closure_minimal hsub ((isClosed_tsupport (φ : ℝ → ℝ)).preimage continuous_norm)
  intro x hx
  exact mem_radialBall_iff.mpr (φ.tsupport_subset (hcl hx)).2

/-- Lift a radial 1D test function `φ ∈ C_c^∞((0, R))` to the radially symmetric test function
`x ↦ φ(‖x‖)` in `C_c^∞(B_R)`. -/
def radialTestFunLift (n : ℕ) (R : ℝ)
    (φ : 𝓓((⟨Ioo 0 R, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    𝓓(radialBall n R, ℝ) where
  toFun x := φ ‖x‖
  contDiff' := contDiff_comp_norm_of_testFunction φ
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) (max R 0)) ?_
    intro x hx
    rw [mem_closedBall_zero_iff]
    exact (mem_radialBall_iff.mp (tsupport_comp_norm_subset φ (subset_tsupport _ hx))).le.trans
      (le_max_left R 0)
  tsupport_subset' := tsupport_comp_norm_subset φ

@[simp, grind =]
theorem radialTestFunLift_apply {n : ℕ} {R : ℝ}
    (φ : 𝓓((⟨Ioo 0 R, isOpen_Ioo⟩ : Opens ℝ), ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    radialTestFunLift n R φ x = φ ‖x‖ := by
  rw [radialTestFunLift]; rfl

private lemma memLp_radialMeasure_of_testFunction {n : ℕ} {R : ℝ}
    (φ : 𝓓((⟨Ioo 0 R, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    MemLp (φ : ℝ → ℝ) 2 (radialMeasure n R) :=
  φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport

/-- Embed a 1D test function `φ ∈ C_c^∞((0, R))` as an element of `RadialH10 n R`. -/
def radialTestFunc (n : ℕ) (R : ℝ) (hn : 1 ≤ n)
    (φ : 𝓓((⟨Ioo 0 R, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    RadialH10 n R :=
  ⟨⟨TauCeti.W1p.ofTestFunctionₗ volume (radialBall n R) 2 (radialTestFunLift n R φ),
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (radialTestFunLift n R φ)⟩, by
    rw [ClosedSubmodule.mem_toSubmodule_iff, radialH10Submodule_def, ClosedSubmodule.mem_comap,
      TauCeti.W1p0.valueL_apply, TauCeti.W1p.value_ofTestFunctionₗ,
      mem_radialLpSubspace_iff hn]
    refine ⟨(memLp_radialMeasure_of_testFunction φ).toLp (φ : ℝ → ℝ), Lp.ext ?_⟩
    filter_upwards [radialLpEmbed_ae hn ((memLp_radialMeasure_of_testFunction φ).toLp φ),
      TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := radialBall n R) 2
        (radialTestFunLift n R φ),
      (ae_comp_norm_ball_iff hn R (fun r ↦
        (memLp_radialMeasure_of_testFunction φ).toLp (φ : ℝ → ℝ) r = φ r)).mpr
        (memLp_radialMeasure_of_testFunction φ).coeFn_toLp] with x hx1 hx2 hx3
    rw [hx1, hx3, hx2, radialTestFunLift_apply]⟩

/-- The `radialValL` image of `radialTestFunc φ` agrees `radialMeasure n R`-a.e. with `φ`. -/
theorem radialValL_radialTestFunc_ae {n : ℕ} {R : ℝ} (hn : 1 ≤ n)
    (φ : 𝓓((⟨Ioo 0 R, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    (radialValL n R hn (radialTestFunc n R hn φ) : ℝ → ℝ) =ᵐ[radialMeasure n R] φ := by
  have h1 : radialLpEmbed n R 2 hn (radialValL n R hn (radialTestFunc n R hn φ)) =
      radialLpEmbed n R 2 hn ((memLp_radialMeasure_of_testFunction φ).toLp φ) := by
    rw [radialLpEmbed_radialValL]
    apply Lp.ext
    filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := radialBall n R)
        (p := 2) (radialTestFunLift n R φ),
      radialLpEmbed_ae hn ((memLp_radialMeasure_of_testFunction φ).toLp φ),
      (ae_comp_norm_ball_iff hn R (fun r ↦
        (memLp_radialMeasure_of_testFunction φ).toLp (φ : ℝ → ℝ) r = φ r)).mpr
        (memLp_radialMeasure_of_testFunction φ).coeFn_toLp] with x hx1 hx2 hx3
    exact hx1.trans (hx3.symm.trans hx2.symm)
  exact (radialLpEmbed_injective hn h1 ▸ (memLp_radialMeasure_of_testFunction φ).coeFn_toLp)

private lemma radialGradL_radialTestFunc_ae {n : ℕ} {R : ℝ} (hn : 1 ≤ n)
    (φ : 𝓓((⟨Ioo 0 R, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ∀ᵐ x ∂volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
      x ≠ 0 ∧ radialGradL n R (radialTestFunc n R hn φ) x =
        deriv (φ : ℝ → ℝ) ‖x‖ • (‖x‖⁻¹ • x) := by
  have := nontrivial_euclideanSpace hn
  have hne : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 := by
    rw [ae_iff]; simp [measure_singleton (0 : EuclideanSpace ℝ (Fin n))]
  have hgrad : radialGradL n R (radialTestFunc n R hn φ) =
      TauCeti.gradientTestFunctionLp (mu := volume) (Omega := radialBall n R) 2
        (radialTestFunLift n R φ) := by
    rw [radialGradL_apply, radialTestFunc]
    exact TauCeti.W1p.gradient_ofTestFunctionₗ (radialTestFunLift n R φ)
  rw [hgrad]
  filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := radialBall n R)
      2 (radialTestFunLift n R φ),
    ae_restrict_of_ae (s := (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))) hne] with x hx1 hx0
  have hd : HasDerivAt (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ) ‖x‖) ‖x‖ :=
    (φ.contDiff.differentiable (by simp) ‖x‖).hasDerivAt
  exact ⟨hx0, hx1.trans ((hd.comp_hasGradientAt (hasGradientAt_norm_of_ne_zero hx0)).gradient)⟩

/-- Exact 1D weighted Dirichlet integral formula on radial test functions:
`radialDirichletForm (radialTestFunc φ) (radialTestFunc ψ) = ∫₀ᴿ φ'(r) ψ'(r) w(r) dr`. -/
theorem radialDirichletForm_radialTestFunc {n : ℕ} {R : ℝ} (hn : 1 ≤ n)
    (φ ψ : 𝓓((⟨Ioo 0 R, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    radialDirichletForm n R (radialTestFunc n R hn φ) (radialTestFunc n R hn ψ) =
      ∫ r, deriv (φ : ℝ → ℝ) r * deriv (ψ : ℝ → ℝ) r ∂(radialMeasure n R) := by
  rw [radialDirichletForm_def, L2.inner_def]
  have hball : ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
      ⟪radialGradL n R (radialTestFunc n R hn φ) x,
        radialGradL n R (radialTestFunc n R hn ψ) x⟫_ℝ =
      ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
        deriv (φ : ℝ → ℝ) ‖x‖ * deriv (ψ : ℝ → ℝ) ‖x‖ := by
    refine integral_congr_ae ?_
    filter_upwards [radialGradL_radialTestFunc_ae hn φ, radialGradL_radialTestFunc_ae hn ψ]
      with x ⟨hx0, hxφ⟩ ⟨_, hxψ⟩
    rw [hxφ, hxψ, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hnx : ‖x‖ ≠ 0 := (norm_pos_iff.mpr hx0).ne'
    field_simp [hnx]
  rw [hball, setIntegral_ball_comp_norm_eq hn R
      (fun r ↦ deriv (φ : ℝ → ℝ) r * deriv (ψ : ℝ → ℝ) r),
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (sphereArea_pos hn).ne', one_mul]

/-- The radial value map `radialValL : RadialH10 n R →L[ℝ] L²_w(0, R)` has dense range. -/
theorem denseRange_radialValL (n : ℕ) (R : ℝ) (hn : 1 ≤ n) :
    DenseRange (radialValL n R hn) := by
  have hcoe : (LinearMap.range (radialValL n R hn).toLinearMap :
      Set (Lp ℝ 2 (radialMeasure n R))) = Set.range (radialValL n R hn) := by
    rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  rw [DenseRange, ← hcoe, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro g hg
  apply Lp.ext
  have hg_loc : LocallyIntegrableOn (fun r ↦ r ^ (n - 1) * g r) (Ioo 0 R) volume :=
    ((integrable_radialMeasureOn_iff le_rfl).mp
      ((Lp.memLp g).integrable one_le_two)).locallyIntegrableOn
  have hzero_Ioo : ∀ᵐ r : ℝ ∂volume, r ∈ Ioo 0 R → r ^ (n - 1) * g r = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hg_loc fun φ hφ hφc hφs ↦ ?_
    let test : 𝓓((⟨Ioo 0 R, isOpen_Ioo⟩ : Opens ℝ), ℝ) := ⟨φ, hφ, hφc, hφs⟩
    have hinner : ⟪radialValL n R hn (radialTestFunc n R hn test), g⟫_ℝ = 0 :=
      hg _ ⟨radialTestFunc n R hn test, rfl⟩
    rw [L2.inner_def] at hinner
    have hint_eq : ∫ r, φ r • (r ^ (n - 1) * g r) ∂volume =
        ∫ r, φ r * g r ∂(radialMeasure n R) := by
      rw [integral_radialMeasure, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
      by_cases hr : r ∈ Ioo 0 R
      · simp only [indicator_of_mem hr, smul_eq_mul]; ring
      · have hφ0 : φ r = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hr (hφs hmem)
        simp [indicator_of_notMem hr, hφ0]
    have hae : ∀ᵐ r ∂(radialMeasure n R),
        (radialValL n R hn (radialTestFunc n R hn test) : ℝ → ℝ) r = φ r :=
      radialValL_radialTestFunc_ae hn test
    have hmeas : ∫ r, (radialValL n R hn (radialTestFunc n R hn test) : ℝ → ℝ) r * g r
        ∂(radialMeasure n R) = ∫ r, φ r * g r ∂(radialMeasure n R) :=
      integral_congr_ae (hae.mono fun r hr ↦ by dsimp only; rw [hr])
    rw [hint_eq, ← hmeas]
    simpa [RCLike.inner_apply, mul_comm] using hinner
  have hzero_rad : (g : ℝ → ℝ) =ᵐ[radialMeasure n R] (0 : ℝ → ℝ) := by
    rw [Filter.EventuallyEq, ae_radialMeasure_iff]
    filter_upwards [hzero_Ioo] with r hr hrI
    exact (mul_eq_zero.mp (hr hrI)).resolve_left (pow_pos hrI.1 _).ne'
  exact hzero_rad.trans (Lp.coeFn_zero ℝ 2 (radialMeasure n R)).symm

/-! ### 2. Radial Sobolev Embedding `H¹_{w,R}(0, R) ↪ L^q_w(0, R)` -/

/-- Explicit Sobolev embedding constant from `H¹_{w,R}(0, R)` into `L^q_w(0, R)` for subcritical
exponents `2 ≤ q` with `δ = 1/2 - 1/q < 1/n`. -/
def radialSobolevConst (n : ℕ) (R q : ℝ) : ℝ :=
  let δ : ℝ := (2 : ℝ)⁻¹ - q⁻¹
  sphereArea n ^ δ *
    ((n : ℝ)⁻¹ * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) ^ (-δ) *
      ((1 - δ) / ((n : ℝ)⁻¹ - δ)) ^ (1 - δ) * R ^ (1 - (n : ℝ) * δ))

/-- `radialSobolevConst n R q` is strictly positive for `1 ≤ n`, `0 < R`, `2 ≤ q`, and
`(2 : ℝ)⁻¹ - q⁻¹ < (n : ℝ)⁻¹`. -/
theorem radialSobolevConst_pos {n : ℕ} {R q : ℝ} (hn : 1 ≤ n) (hR : 0 < R)
    (hq2 : 2 ≤ q) (hqn : (2 : ℝ)⁻¹ - q⁻¹ < (n : ℝ)⁻¹) :
    0 < radialSobolevConst n R q := by
  have := nontrivial_euclideanSpace hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hball : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) :=
    Metric.measureReal_ball_pos volume 0 one_pos
  have h1δ : 0 < 1 - ((2 : ℝ)⁻¹ - q⁻¹) := by
    have : 0 < q⁻¹ := inv_pos.mpr (by linarith)
    linarith
  have hnδ : 0 < (n : ℝ)⁻¹ - ((2 : ℝ)⁻¹ - q⁻¹) := sub_pos.mpr hqn
  have hs : 0 < sphereArea n := sphereArea_pos hn
  unfold radialSobolevConst; dsimp only; positivity

/-- **Weighted radial Sobolev inequality**: for `1 ≤ n`, `0 < R`, and subcritical `2 ≤ q` with
`1/2 - 1/q < 1/n`, every `u ∈ RadialH10 n R` satisfies
`‖radialValL u‖_{L^q_w} ≤ C_S * √(radialDirichletForm u u)`. -/
theorem eLpNorm_radialValL_le_of_subcritical {n : ℕ} {R : ℝ} (hn : 1 ≤ n) (hR : 0 < R)
    {q : ℝ≥0} (hq2 : 2 ≤ q) (hqn : (2 : ℝ)⁻¹ - (q : ℝ)⁻¹ < (n : ℝ)⁻¹) (u : RadialH10 n R) :
    eLpNorm (radialValL n R hn u : ℝ → ℝ) q (radialMeasure n R) ≤
      ENNReal.ofReal (radialSobolevConst n R q) *
        ENNReal.ofReal (Real.sqrt (radialDirichletForm n R u u)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := nontrivial_euclideanSpace hn
  have hsob := TauCeti.W1p.eLpNorm_value_le_mul_rpow_mul_enorm_gradient_of_eq_ball
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (Omega := radialBall n R)
    (p := 2) ENNReal.ofNat_ne_top hR (coe_radialBall n R) (q := q)
    (by exact_mod_cast hq2) (δ := (2 : ℝ)⁻¹ - (q : ℝ)⁻¹)
    (by rw [ENNReal.toReal_ofNat]) (by simpa [finrank_euclideanSpace_fin] using hqn)
    (u : TauCeti.W1p0 volume (radialBall n R) 2).2
  rw [eLpNorm_congr_ae (radialValL_ae (hn := hn) u), eLpNorm_comp_norm_ball_eq hn R q,
    finrank_euclideanSpace_fin, ← radialGradL_apply, ← ofReal_norm] at hsob
  have hspos : 0 < sphereArea n := sphereArea_pos hn
  have hgrad : ‖radialGradL n R u‖ =
      Real.sqrt (sphereArea n) * Real.sqrt (radialDirichletForm n R u u) := by
    rw [← Real.sqrt_mul hspos.le, ← norm_grad_sq_eq_sphereArea_mul_radialDirichletForm hn,
      Real.sqrt_sq (norm_nonneg _)]
  have hcoeff1 : ENNReal.ofReal (sphereArea n) ^ (1 / (q : ℝ≥0∞).toReal) =
      ENNReal.ofReal (sphereArea n ^ ((q : ℝ)⁻¹)) := by
    rw [ENNReal.coe_toReal, one_div, ENNReal.ofReal_rpow_of_pos hspos]
  have hpow0 : ENNReal.ofReal (sphereArea n ^ ((q : ℝ)⁻¹)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hspos _)).ne'
  rw [hcoeff1] at hsob
  rw [← ENNReal.mul_le_mul_iff_right hpow0 ENNReal.ofReal_ne_top]
  refine hsob.trans_eq ?_
  rw [hgrad, ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul' (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hspos.le _)]
  congr 2
  have hsqrt : Real.sqrt (sphereArea n) = sphereArea n ^ (2 : ℝ)⁻¹ := by
    rw [Real.sqrt_eq_rpow, one_div]
  have hrpow : sphereArea n ^ ((q : ℝ)⁻¹) *
      (sphereArea n ^ ((2 : ℝ)⁻¹ - (q : ℝ)⁻¹)) = sphereArea n ^ (2 : ℝ)⁻¹ := by
    rw [← Real.rpow_add hspos]; congr 1; ring
  rw [radialSobolevConst, hsqrt]
  linear_combination
    (n : ℝ)⁻¹ * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) ^
      (-((2 : ℝ)⁻¹ - (q : ℝ)⁻¹)) *
      ((1 - ((2 : ℝ)⁻¹ - (q : ℝ)⁻¹)) / ((n : ℝ)⁻¹ - ((2 : ℝ)⁻¹ - (q : ℝ)⁻¹))) ^
        (1 - ((2 : ℝ)⁻¹ - (q : ℝ)⁻¹)) *
      R ^ (1 - (n : ℝ) * ((2 : ℝ)⁻¹ - (q : ℝ)⁻¹)) * hrpow.symm

/-- Every `u ∈ RadialH10 n R` has `radialValL u ∈ L^q_w(0, R)` when `2 ≤ q` and
`1/2 - 1/q < 1/n`. -/
theorem memLp_radialValL_of_subcritical {n : ℕ} {R : ℝ} (hn : 1 ≤ n) (hR : 0 < R)
    {q : ℝ≥0} (hq2 : 2 ≤ q) (hqn : (2 : ℝ)⁻¹ - (q : ℝ)⁻¹ < (n : ℝ)⁻¹) (u : RadialH10 n R) :
    MemLp (radialValL n R hn u : ℝ → ℝ) q (radialMeasure n R) := by
  rw [MemLp]
  exact (eLpNorm_radialValL_le_of_subcritical hn hR hq2 hqn u).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

private lemma toReal_eLpNorm_radialValL_le {n : ℕ} {R : ℝ} (hn : 1 ≤ n) (hR : 0 < R)
    {q : ℝ≥0} (hq2 : 2 ≤ q) (hqn : (2 : ℝ)⁻¹ - (q : ℝ)⁻¹ < (n : ℝ)⁻¹) (u : RadialH10 n R) :
    (eLpNorm (radialValL n R hn u : ℝ → ℝ) q (radialMeasure n R)).toReal ≤
      radialSobolevConst n R q * Real.sqrt (radialDirichletForm n R u u) := by
  have hle := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (eLpNorm_radialValL_le_of_subcritical hn hR hq2 hqn u)
  rwa [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (radialSobolevConst_pos hn hR (by exact_mod_cast hq2) hqn).le,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hle

/-- Continuous Sobolev embedding `H¹_{w,R}(0, R) →L[ℝ] L^q_w(0, R)` for subcritical `2 ≤ q`
(`1/2 - 1/q < 1/n`). -/
def radialSobolevEmbed (n : ℕ) (R : ℝ) (hn : 1 ≤ n) (hR : 0 < R) (q : ℝ≥0)
    [Fact (1 ≤ (q : ℝ≥0∞))] (hq2 : 2 ≤ q) (hqn : (2 : ℝ)⁻¹ - (q : ℝ)⁻¹ < (n : ℝ)⁻¹) :
    RadialH10 n R →L[ℝ] Lp ℝ q (radialMeasure n R) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_radialValL_of_subcritical hn hR hq2 hqn u).toLp (radialValL n R hn u)
      map_add' := fun u v ↦ by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        rw [map_add]
        exact Lp.coeFn_add (radialValL n R hn u) (radialValL n R hn v)
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        rw [map_smul]
        exact Lp.coeFn_smul c (radialValL n R hn u) }
    (radialSobolevConst n R q * (Real.sqrt (sphereArea n))⁻¹)
    (fun u ↦ by
      change ‖(memLp_radialValL_of_subcritical hn hR hq2 hqn u).toLp (radialValL n R hn u)‖ ≤ _
      rw [Lp.norm_toLp]
      calc (eLpNorm (radialValL n R hn u : ℝ → ℝ) q (radialMeasure n R)).toReal
          ≤ radialSobolevConst n R q * Real.sqrt (radialDirichletForm n R u u) :=
            toReal_eLpNorm_radialValL_le hn hR hq2 hqn u
        _ ≤ radialSobolevConst n R q * ((Real.sqrt (sphereArea n))⁻¹ * ‖u‖) :=
            mul_le_mul_of_nonneg_left (sqrt_radialDirichletForm_le hn u)
              (radialSobolevConst_pos hn hR (by exact_mod_cast hq2) hqn).le
        _ = radialSobolevConst n R q * (Real.sqrt (sphereArea n))⁻¹ * ‖u‖ := by ring)

/-- `radialSobolevEmbed` agrees `radialMeasure n R`-a.e. with `radialValL`. -/
theorem radialSobolevEmbed_ae {n : ℕ} {R : ℝ} {hn : 1 ≤ n} {hR : 0 < R} (q : ℝ≥0)
    [Fact (1 ≤ (q : ℝ≥0∞))] {hq2 : 2 ≤ q} {hqn : (2 : ℝ)⁻¹ - (q : ℝ)⁻¹ < (n : ℝ)⁻¹}
    (u : RadialH10 n R) :
    (radialSobolevEmbed n R hn hR q hq2 hqn u : ℝ → ℝ) =ᵐ[radialMeasure n R]
      radialValL n R hn u := by
  rw [radialSobolevEmbed, LinearMap.mkContinuous_apply]
  exact (memLp_radialValL_of_subcritical hn hR hq2 hqn u).coeFn_toLp

/-- Quantitative Dirichlet-gradient norm bound for `radialSobolevEmbed`. -/
theorem norm_radialSobolevEmbed_le_mul_sqrt_dirichlet {n : ℕ} {R : ℝ} {hn : 1 ≤ n}
    {hR : 0 < R} (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))] {hq2 : 2 ≤ q}
    {hqn : (2 : ℝ)⁻¹ - (q : ℝ)⁻¹ < (n : ℝ)⁻¹} (u : RadialH10 n R) :
    ‖radialSobolevEmbed n R hn hR q hq2 hqn u‖ ≤
      radialSobolevConst n R q * Real.sqrt (radialDirichletForm n R u u) := by
  rw [Lp.norm_def, eLpNorm_congr_ae (radialSobolevEmbed_ae q u)]
  exact toReal_eLpNorm_radialValL_le hn hR hq2 hqn u

/-- **Compact radial Sobolev embedding** `H¹_{w,R}(0, R) ↪ L^q_w(0, R)` for every subcritical
`2 ≤ q` with `1/2 - 1/q < 1/n`, obtained by interpolating `isCompactOperator_radialValL` with a
higher subcritical exponent `s > q`. -/
theorem isCompactOperator_radialSobolevEmbed (n : ℕ) (R : ℝ) (hn : 1 ≤ n) (hR : 0 < R)
    (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))] (hq2 : 2 ≤ q) (hqn : (2 : ℝ)⁻¹ - (q : ℝ)⁻¹ < (n : ℝ)⁻¹) :
    IsCompactOperator (radialSobolevEmbed n R hn hR q hq2 hqn) := by
  let T := radialSobolevEmbed n R hn hR q hq2 hqn
  change IsCompactOperator (T : RadialH10 n R →L[ℝ] Lp ℝ q (radialMeasure n R)).toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall _ zero_lt_one]
  suffices htb : TotallyBounded (T '' Metric.closedBall 0 1) from
    htb.closure.isCompact_of_isClosed isClosed_closure
  have htb2 : TotallyBounded (radialValL n R hn '' Metric.closedBall 0 1) :=
    ((isCompactOperator_radialValL n R hn).isCompact_closure_image_closedBall
      1).totallyBounded.subset subset_closure
  rcases hq2.eq_or_lt with rfl | hq2_lt
  · have himg : T '' Metric.closedBall 0 1 = radialValL n R hn '' Metric.closedBall 0 1 := by
      ext f
      simp only [Set.mem_image]
      exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, hu, Lp.ext (h ▸ (radialSobolevEmbed_ae 2 u).symm)⟩,
        fun ⟨u, hu, h⟩ ↦ ⟨u, hu, Lp.ext (h ▸ radialSobolevEmbed_ae 2 u)⟩⟩
    rwa [himg]
  · let δq : ℝ := (2 : ℝ)⁻¹ - (q : ℝ)⁻¹
    let δtop : ℝ := min (2 : ℝ)⁻¹ (n : ℝ)⁻¹
    let δs : ℝ := (δq + δtop) / 2
    have hq_pos : (0 : ℝ) < q := lt_of_lt_of_le two_pos (by exact_mod_cast hq2)
    have hδq_lt : δq < δtop := lt_min (by simp [δq, inv_pos.mpr hq_pos]) hqn
    have hδs_gt : δq < δs := by dsimp [δs]; linarith
    have hδs_lt : δs < δtop := by dsimp [δs]; linarith
    have hδs_pos : 0 < δs := lt_of_le_of_lt
      (sub_nonneg.mpr (inv_anti₀ two_pos (by exact_mod_cast hq2))) hδs_gt
    have hs_inv_pos : 0 < (2 : ℝ)⁻¹ - δs := by
      linarith [hδs_lt.trans_le (min_le_left (2 : ℝ)⁻¹ (n : ℝ)⁻¹)]
    let s : ℝ≥0 := Real.toNNReal ((2 : ℝ)⁻¹ - δs)⁻¹
    have hs_coe : (s : ℝ) = ((2 : ℝ)⁻¹ - δs)⁻¹ :=
      Real.coe_toNNReal _ (inv_nonneg.mpr hs_inv_pos.le)
    have hqs_lt : (q : ℝ) < s := by
      rw [hs_coe, ← inv_inv (q : ℝ)]
      exact inv_strictAnti₀ hs_inv_pos (by dsimp [δq] at hδs_gt; linarith)
    have hs2 : 2 ≤ s := by
      exact_mod_cast (show (2 : ℝ) ≤ q from by exact_mod_cast hq2).trans hqs_lt.le
    have hsfact : Fact (1 ≤ (s : ℝ≥0∞)) := ⟨by
      have : (1 : ℝ≥0) ≤ s := le_trans one_le_two hs2
      exact_mod_cast this⟩
    have hsn : (2 : ℝ)⁻¹ - (s : ℝ)⁻¹ < (n : ℝ)⁻¹ := by
      rw [hs_coe, inv_inv]
      linarith [hδs_lt.trans_le (min_le_right (2 : ℝ)⁻¹ (n : ℝ)⁻¹)]
    let S := radialSobolevEmbed n R hn hR s hs2 hsn
    let θ : ℝ := δq / δs
    have hθ0 : 0 < θ := div_pos (sub_pos.mpr (inv_strictAnti₀ two_pos (by exact_mod_cast hq2_lt)))
      hδs_pos
    have hθ1 : θ < 1 := (div_lt_one hδs_pos).mpr hδs_gt
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    have hexp : ((q : ℝ≥0∞))⁻¹ = ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ +
        ENNReal.ofReal θ * ((s : ℝ≥0∞))⁻¹ := by
      have hreal : (q : ℝ)⁻¹ = (1 - θ) * (2 : ℝ)⁻¹ + θ * (s : ℝ)⁻¹ := by
        rw [hs_coe, inv_inv]
        have hδs0 : δs ≠ 0 := hδs_pos.ne'
        dsimp [θ, δq]; field_simp [hδs0]; ring
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := s),
        ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_inv_of_pos hq_pos,
        ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_inv_of_pos (lt_trans hq_pos hqs_lt),
        ← ENNReal.ofReal_mul h1θ.le, ← ENNReal.ofReal_mul hθ0.le,
        ← ENNReal.ofReal_add (mul_nonneg h1θ.le (by positivity))
          (mul_nonneg hθ0.le (by positivity)), hreal]
    rw [Metric.totallyBounded_iff]
    intro ε hε
    let M : ℝ := 2 * ‖S‖ + 1
    have hM : 0 < M := by positivity
    let δ : ℝ := (ε / (M ^ θ)) ^ (1 - θ)⁻¹
    have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hε (Real.rpow_pos_of_pos hM _)) _
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := Metric.finite_approx_of_totallyBounded htb2 δ hδ
    have : Finite t := ht_fin.to_subtype
    have hpre : ∀ y : t, ∃ u : RadialH10 n R, u ∈ Metric.closedBall 0 1 ∧
        radialValL n R hn u = (y : Lp ℝ 2 (radialMeasure n R)) := fun y ↦ ht_sub y.2
    choose u_rep hu_ball hu_val using hpre
    refine ⟨Set.range (fun y : t ↦ T (u_rep y)), Set.finite_range _, fun f hf ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := hf
    obtain ⟨y, hy, hy_dist⟩ := Set.mem_iUnion₂.mp (ht_cov ⟨u, hu, rfl⟩)
    refine Set.mem_iUnion₂.mpr ⟨T (u_rep ⟨y, hy⟩), ⟨⟨y, hy⟩, rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, ← map_sub]
    have hnorm_le : ‖T (u - u_rep ⟨y, hy⟩)‖ ≤
        ‖radialValL n R hn (u - u_rep ⟨y, hy⟩)‖ ^ (1 - θ) * ‖S (u - u_rep ⟨y, hy⟩)‖ ^ θ :=
      MeasureTheory.Lp.norm_le_norm_rpow_mul_norm_rpow_of_ae_eq ⟨hθ0.le, hθ1.le⟩ hexp
        (radialSobolevEmbed_ae q _) ((radialSobolevEmbed_ae q _).trans
          (radialSobolevEmbed_ae s _).symm)
    have hS_bd : ‖S (u - u_rep ⟨y, hy⟩)‖ ≤ M := by
      have hu1 : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      have hu2 : ‖u_rep ⟨y, hy⟩‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hu_ball ⟨y, hy⟩
      calc ‖S (u - u_rep ⟨y, hy⟩)‖ ≤ ‖S‖ * ‖u - u_rep ⟨y, hy⟩‖ := S.le_opNorm _
        _ ≤ ‖S‖ * (‖u‖ + ‖u_rep ⟨y, hy⟩‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _)
            (norm_nonneg _)
        _ ≤ ‖S‖ * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add hu1 hu2) (norm_nonneg _)
        _ ≤ M := by dsimp [M]; linarith
    have h2_bd : ‖radialValL n R hn (u - u_rep ⟨y, hy⟩)‖ < δ := by
      rw [map_sub, hu_val ⟨y, hy⟩, ← dist_eq_norm]
      exact hy_dist
    calc ‖T (u - u_rep ⟨y, hy⟩)‖
        ≤ ‖radialValL n R hn (u - u_rep ⟨y, hy⟩)‖ ^ (1 - θ) * ‖S (u - u_rep ⟨y, hy⟩)‖ ^ θ :=
          hnorm_le
      _ < δ ^ (1 - θ) * M ^ θ := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
            (Real.rpow_lt_rpow (norm_nonneg _) h2_bd h1θ)
            (Real.rpow_le_rpow (norm_nonneg _) hS_bd hθ0.le)
            (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_pos_of_pos hM _)
      _ = ε := by
          dsimp [δ]
          rw [← Real.rpow_mul (div_pos hε (Real.rpow_pos_of_pos hM _)).le,
            inv_mul_cancel₀ h1θ.ne', Real.rpow_one,
            div_mul_cancel₀ _ (Real.rpow_pos_of_pos hM _).ne']

/-! ### 3. Quadratic Form `a_q`, Uniform Infinitesimal Bounds, and Discrete Spectrum -/

/-- Twice the conjugate exponent `2 p† = 2 p / (p - 1)` in `ℝ≥0`, when `1 < p < ∞`. -/
def twoMulConjExp (p : ℝ≥0∞) : ℝ≥0 :=
  2 * (ENNReal.conjExponent p).toNNReal

/-- Definitional formula for `twoMulConjExp`. -/
theorem twoMulConjExp_def (p : ℝ≥0∞) :
    twoMulConjExp p = 2 * (ENNReal.conjExponent p).toNNReal := by
  rw [twoMulConjExp]

private lemma one_lt_toReal_of_nat_div_two_lt {n : ℕ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hpn : (n : ℝ) / 2 < p.toReal) : 1 < p.toReal := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

private lemma one_lt_of_nat_div_two_lt {n : ℕ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) : 1 < p :=
  (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).mp
    (by simpa using one_lt_toReal_of_nat_div_two_lt hn hpn)

/-- When `2 ≤ n`, `p ≠ ∞`, and `n / 2 < p.toReal`, we have `Fact (1 ≤ p)`. -/
theorem fact_one_le_of_nat_div_two_lt {n : ℕ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) : Fact (1 ≤ p) :=
  ⟨(one_lt_of_nat_div_two_lt hn hp hpn).le⟩

private lemma coe_conjExponent_toNNReal {n : ℕ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) :
    ((ENNReal.conjExponent p).toNNReal : ℝ≥0∞) = ENNReal.conjExponent p := by
  have hp1 := one_lt_of_nat_div_two_lt hn hp hpn
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  exact ENNReal.coe_toNNReal
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt (ENNReal.conjExponent p) p).mpr hp1).ne

private lemma toReal_conjExponent_eq {n : ℕ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) :
    (ENNReal.conjExponent p).toReal = Real.conjExponent p.toReal := by
  have hp1 := one_lt_of_nat_div_two_lt hn hp hpn
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  have htop := ((ENNReal.HolderConjugate.lt_top_iff_one_lt (ENNReal.conjExponent p) p).mpr hp1).ne
  exact (ENNReal.HolderConjugate.toReal_of_ne_top hp htop).conjExponent_eq.symm

private lemma coe_twoMulConjExp_eq {n : ℕ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) :
    ((twoMulConjExp p : ℝ≥0) : ℝ) = 2 * Real.conjExponent p.toReal := by
  rw [twoMulConjExp, NNReal.coe_mul, NNReal.coe_ofNat]
  exact congrArg (2 * ·) (toReal_conjExponent_eq hn hp hpn)

private lemma inv_twoMulConjExp_eq {n : ℕ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) :
    ((twoMulConjExp p : ℝ≥0) : ℝ)⁻¹ = (2 : ℝ)⁻¹ - (2 * p.toReal)⁻¹ := by
  have hc := Real.HolderConjugate.conjExponent (one_lt_toReal_of_nat_div_two_lt hn hpn)
  rw [coe_twoMulConjExp_eq hn hp hpn, mul_inv, mul_inv]
  linarith [hc.inv_add_inv_eq_one]

/-- `2 ≤ twoMulConjExp p` whenever `p < ∞` and `n / 2 < p` (`n ≥ 2`). -/
theorem two_le_twoMulConjExp {n : ℕ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) : 2 ≤ twoMulConjExp p := by
  have hp1 := one_lt_of_nat_div_two_lt hn hp hpn
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hc1 := (ENNReal.HolderConjugate.lt_top_iff_one_lt p (ENNReal.conjExponent p)).mp hp.lt_top
  have h1c : (1 : ℝ≥0) ≤ (ENNReal.conjExponent p).toNNReal := by
    rw [← ENNReal.coe_le_coe, coe_conjExponent_toNNReal hn hp hpn, ENNReal.coe_one]
    exact hc1.le
  rw [twoMulConjExp]
  simpa using mul_le_mul_left h1c 2

/-- Subcriticality `1/2 - 1/(2p†) = 1/(2p) < 1/n` for `p > n / 2` (`n ≥ 2`). -/
theorem subcritical_twoMulConjExp {n : ℕ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) :
    (2 : ℝ)⁻¹ - ((twoMulConjExp p : ℝ≥0) : ℝ)⁻¹ < (n : ℝ)⁻¹ := by
  rw [inv_twoMulConjExp_eq hn hp hpn, sub_sub_cancel]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact inv_strictAnti₀ hn0 (by linarith)

/-- Every `u ∈ RadialH10 n R` has `radialValL u ∈ L^{2p†}_w(0, R)` when `p > n/2`. -/
theorem radialValL_memLp_two_mul_conj {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (u : RadialH10 n R) :
    MemLp (radialValL n R (by omega) u : ℝ → ℝ) (twoMulConjExp p) (radialMeasure n R) :=
  memLp_radialValL_of_subcritical (by omega) hR (two_le_twoMulConjExp hn hp hpn)
    (subcritical_twoMulConjExp hn hp hpn) u

private lemma holderTriple_twoMulConjExp {n : ℕ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) :
    ENNReal.HolderTriple (twoMulConjExp p : ℝ≥0∞) (twoMulConjExp p : ℝ≥0∞)
      (ENNReal.conjExponent p) := by
  refine ⟨?_⟩
  rw [twoMulConjExp, ENNReal.coe_mul, ENNReal.coe_ofNat, coe_conjExponent_toNNReal hn hp hpn]
  rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← two_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private lemma integrable_mul_radialValL_mul {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    (u v : RadialH10 n R) :
    Integrable (fun r ↦ q r * (radialValL n R (by omega) u r *
      radialValL n R (by omega) v r)) (radialMeasure n R) := by
  have := fact_one_le_of_nat_div_two_lt hn hp hpn
  have := holderTriple_twoMulConjExp hn hp hpn
  have huv := (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin (ENNReal.conjExponent p)
    (radialValL_memLp_two_mul_conj hn hR hp hpn u) (radialValL_memLp_two_mul_conj hn hR hp hpn v)
  exact memLp_one_iff_integrable.mp
    ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 (Lp.memLp q) huv)

private lemma integral_abs_mul_radialValL_mul_le {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    (u v : RadialH10 n R) :
    ∫ r, |q r| * (|radialValL n R (by omega) u r| * |radialValL n R (by omega) v r|)
        ∂(radialMeasure n R) ≤
      ‖q‖ * (eLpNorm (radialValL n R (by omega) u : ℝ → ℝ) (twoMulConjExp p)
          (radialMeasure n R)).toReal *
        (eLpNorm (radialValL n R (by omega) v : ℝ → ℝ) (twoMulConjExp p)
          (radialMeasure n R)).toReal := by
  have := fact_one_le_of_nat_div_two_lt hn hp hpn
  have := holderTriple_twoMulConjExp hn hp hpn
  let y₁ : ℝ → ℝ := radialValL n R (by omega) u
  let y₂ : ℝ → ℝ := radialValL n R (by omega) v
  have hy₁_sm : AEStronglyMeasurable y₁ (radialMeasure n R) := Lp.aestronglyMeasurable _
  have hy₂_sm : AEStronglyMeasurable y₂ (radialMeasure n R) := Lp.aestronglyMeasurable _
  have hq_sm : AEStronglyMeasurable (fun r ↦ ‖(q : ℝ → ℝ) r‖) (radialMeasure n R) :=
    (Lp.aestronglyMeasurable q).norm
  have hB : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by
    simp
  have h1 : eLpNorm (fun r ↦ ‖(q : ℝ → ℝ) r‖ * (‖y₁ r‖ * ‖y₂ r‖)) 1 (radialMeasure n R) ≤
      ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ *
        eLpNorm (fun r ↦ ‖(q : ℝ → ℝ) r‖) p (radialMeasure n R) *
        eLpNorm (fun r ↦ ‖y₁ r‖ * ‖y₂ r‖) (ENNReal.conjExponent p) (radialMeasure n R) :=
    MeasureTheory.eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm (ContinuousLinearMap.mul ℝ ℝ)
      (p := p) (q := ENNReal.conjExponent p) (r := 1) hq_sm (hy₁_sm.norm.mul hy₂_sm.norm)
  have h2 : eLpNorm (fun r ↦ ‖y₁ r‖ * ‖y₂ r‖) (ENNReal.conjExponent p) (radialMeasure n R) ≤
      ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ *
        eLpNorm (fun r ↦ ‖y₁ r‖) (twoMulConjExp p) (radialMeasure n R) *
        eLpNorm (fun r ↦ ‖y₂ r‖) (twoMulConjExp p) (radialMeasure n R) :=
    MeasureTheory.eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm (ContinuousLinearMap.mul ℝ ℝ)
      (p := twoMulConjExp p) (q := twoMulConjExp p) (r := ENNReal.conjExponent p)
      hy₁_sm.norm hy₂_sm.norm
  have hq_norm : eLpNorm (fun r ↦ ‖(q : ℝ → ℝ) r‖) p (radialMeasure n R) = ‖q‖ₑ :=
    (eLpNorm_norm (q : ℝ → ℝ) (Lp.aestronglyMeasurable q)).trans (Lp.eNorm_def q).symm
  have hy₁_norm := eLpNorm_norm (p := twoMulConjExp p) y₁ hy₁_sm
  have hy₂_norm := eLpNorm_norm (p := twoMulConjExp p) y₂ hy₂_sm
  have hcomb : eLpNorm (fun r ↦ ‖(q : ℝ → ℝ) r‖ * (‖y₁ r‖ * ‖y₂ r‖)) 1 (radialMeasure n R) ≤
      ‖q‖ₑ * (eLpNorm y₁ (twoMulConjExp p) (radialMeasure n R) *
        eLpNorm y₂ (twoMulConjExp p) (radialMeasure n R)) := by
    calc eLpNorm (fun r ↦ ‖(q : ℝ → ℝ) r‖ * (‖y₁ r‖ * ‖y₂ r‖)) 1 (radialMeasure n R)
        ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ *
            eLpNorm (fun r ↦ ‖(q : ℝ → ℝ) r‖) p (radialMeasure n R) *
            (‖ContinuousLinearMap.mul ℝ ℝ‖ₑ *
              eLpNorm (fun r ↦ ‖y₁ r‖) (twoMulConjExp p) (radialMeasure n R) *
              eLpNorm (fun r ↦ ‖y₂ r‖) (twoMulConjExp p) (radialMeasure n R)) :=
          h1.trans (by gcongr)
      _ ≤ 1 * ‖q‖ₑ * (1 * eLpNorm y₁ (twoMulConjExp p) (radialMeasure n R) *
            eLpNorm y₂ (twoMulConjExp p) (radialMeasure n R)) := by
          rw [hq_norm, hy₁_norm, hy₂_norm]; gcongr
      _ = _ := by ring
  have hint_eq : ∫ r, |q r| * (|y₁ r| * |y₂ r|) ∂(radialMeasure n R) =
      (eLpNorm (fun r ↦ ‖(q : ℝ → ℝ) r‖ * (‖y₁ r‖ * ‖y₂ r‖)) 1 (radialMeasure n R)).toReal := by
    have he := integral_norm_eq_lintegral_eNorm (μ := radialMeasure n R)
      (hq_sm.mul (hy₁_sm.norm.mul hy₂_sm.norm))
    rw [← eLpNorm_one_eq_lintegral_eNorm (hq_sm.mul (hy₁_sm.norm.mul hy₂_sm.norm))] at he
    refine (integral_congr_ae (ae_of_all _ fun r ↦ ?_)).trans he
    simp only [Pi.mul_apply, Real.norm_eq_abs]
    exact (abs_of_nonneg (by positivity)).symm
  have h1top := (radialValL_memLp_two_mul_conj hn hR hp hpn u).eLpNorm_ne_top
  have h2top := (radialValL_memLp_two_mul_conj hn hR hp hpn v).eLpNorm_ne_top
  rw [hint_eq]
  simpa [ENNReal.toReal_mul, toReal_eNorm, mul_assoc] using
    ENNReal.toReal_mono (by finiteness) hcomb

private lemma integral_abs_mul_radialValL_sq_le_holder_eLpNorm {n : ℕ} {R : ℝ} {p : ℝ≥0∞}
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) (u : RadialH10 n R) :
    ∫ r, |q r| * (radialValL n R (by omega) u r) ^ 2 ∂(radialMeasure n R) ≤
      ‖q‖ * (eLpNorm (radialValL n R (by omega) u : ℝ → ℝ) (twoMulConjExp p)
        (radialMeasure n R)).toReal ^ 2 := by
  have heq : (fun r ↦ |q r| * (radialValL n R (by omega) u r) ^ 2) =
      fun r ↦ |q r| * (|radialValL n R (by omega) u r| * |radialValL n R (by omega) u r|) := by
    ext r; rw [← sq, sq_abs]
  rw [heq]
  simpa [sq, mul_assoc] using integral_abs_mul_radialValL_mul_le hn hR hp hpn q u u

/-- **Hölder--Sobolev bound**: for `2 ≤ n`, `0 < R`, `p ≠ ∞`, and `n / 2 < p.toReal`,
`∫₀ᴿ |q(r)| y(r)² w(r) dr ≤ ‖q‖_{p, w} C_S² a₀[y]`. -/
theorem integral_abs_mul_radialValL_sq_le_holder_sobolev {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    (u : RadialH10 n R) :
    ∫ r, |q r| * (radialValL n R (by omega) u r) ^ 2 ∂(radialMeasure n R) ≤
      ‖q‖ * (radialSobolevConst n R (twoMulConjExp p)) ^ 2 *
        radialDirichletForm n R u u := by
  have := fact_one_le_of_nat_div_two_lt hn hp hpn
  have h1 := integral_abs_mul_radialValL_sq_le_holder_eLpNorm hn hR hp hpn q u
  have h2 := toReal_eLpNorm_radialValL_le (by omega) hR (two_le_twoMulConjExp hn hp hpn)
    (subcritical_twoMulConjExp hn hp hpn) u
  have hsq : (eLpNorm (radialValL n R (by omega) u : ℝ → ℝ) (twoMulConjExp p)
      (radialMeasure n R)).toReal ^ 2 ≤
      radialSobolevConst n R (twoMulConjExp p) ^ 2 * radialDirichletForm n R u u := by
    calc _ ≤ (radialSobolevConst n R (twoMulConjExp p) *
          Real.sqrt (radialDirichletForm n R u u)) ^ 2 :=
          pow_le_pow_left₀ ENNReal.toReal_nonneg h2 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt (radialDirichletForm_self_nonneg u)]
  exact (h1.trans (mul_le_mul_of_nonneg_left hsq (norm_nonneg q))).trans_eq (by ring)

/-- Intermediate subcritical exponent gap `δ_s = ((2p)⁻¹ + n⁻¹) / 2` for `L²`--`L^s`
interpolation. -/
def radialInterpGap (n : ℕ) (p : ℝ≥0∞) : ℝ :=
  ((2 * p.toReal)⁻¹ + (n : ℝ)⁻¹) / 2

private lemma radialInterpGap_bounds {n : ℕ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hpn : (n : ℝ) / 2 < p.toReal) :
    (2 * p.toReal)⁻¹ < radialInterpGap n p ∧ radialInterpGap n p < (n : ℝ)⁻¹ ∧
      radialInterpGap n p < (2 : ℝ)⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : (2 * p.toReal)⁻¹ < (n : ℝ)⁻¹ := inv_strictAnti₀ hn0 (by linarith)
  have h2 : (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ two_pos (by exact_mod_cast hn)
  dsimp [radialInterpGap]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Intermediate subcritical Sobolev exponent `s > 2 p†` for `p > n / 2` (`n ≥ 2`). -/
def radialInterpExp (n : ℕ) (p : ℝ≥0∞) : ℝ≥0 :=
  Real.toNNReal ((2 : ℝ)⁻¹ - radialInterpGap n p)⁻¹

private lemma radialInterpExp_spec {n : ℕ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hpn : (n : ℝ) / 2 < p.toReal) :
    (radialInterpExp n p : ℝ) = ((2 : ℝ)⁻¹ - radialInterpGap n p)⁻¹ ∧
      2 ≤ radialInterpExp n p ∧
      (2 : ℝ)⁻¹ - ((radialInterpExp n p : ℝ≥0) : ℝ)⁻¹ < (n : ℝ)⁻¹ := by
  have hp1 := one_lt_toReal_of_nat_div_two_lt hn hpn
  have hgap := radialInterpGap_bounds hn hpn
  have hδp : 0 < (2 * p.toReal)⁻¹ := by positivity
  have hs_inv : 0 < (2 : ℝ)⁻¹ - radialInterpGap n p := sub_pos.mpr hgap.2.2
  have hs_coe : (radialInterpExp n p : ℝ) = ((2 : ℝ)⁻¹ - radialInterpGap n p)⁻¹ :=
    Real.coe_toNNReal _ (inv_nonneg.mpr hs_inv.le)
  have hs2 : 2 ≤ radialInterpExp n p := by
    exact_mod_cast (show (2 : ℝ) ≤ radialInterpExp n p from
      hs_coe ▸ (le_inv_comm₀ two_pos hs_inv).mpr (by linarith [lt_trans hδp hgap.1]))
  have hsn : (2 : ℝ)⁻¹ - ((radialInterpExp n p : ℝ≥0) : ℝ)⁻¹ < (n : ℝ)⁻¹ := by
    rw [hs_coe, inv_inv, sub_sub_cancel]; exact hgap.2.1
  exact ⟨hs_coe, hs2, hsn⟩

/-- Interpolation weight `θ = (2p)⁻¹ / δ_s ∈ (0, 1)`. -/
def radialInterpWeight (n : ℕ) (p : ℝ≥0∞) : ℝ :=
  (2 * p.toReal)⁻¹ / radialInterpGap n p

/-- Exponent `β = (1 - θ)⁻¹ > 1` governing the `‖q‖^β` dependence in the uniform infinitesimal
form bound. -/
def radialFormYoungExponent (n : ℕ) (p : ℝ≥0∞) : ℝ :=
  (1 - radialInterpWeight n p)⁻¹

/-- Explicit uniform form-bound constant `C_ε(M)` depending only on `n, R, p, ε, M` (monotone in
`M` and uniform on bounded subsets `{q : ‖q‖ ≤ M}` of `L^p_w(0, R)`). -/
def radialFormBoundConst (n : ℕ) (R : ℝ) (p : ℝ≥0∞) (ε M : ℝ) : ℝ :=
  let θ := radialInterpWeight n p
  let Cs := radialSobolevConst n R (radialInterpExp n p)
  (1 - θ) * (θ / ε) ^ (θ / (1 - θ)) * (Cs ^ (2 * θ)) ^ (1 - θ)⁻¹ * M ^ (1 - θ)⁻¹

/-- `radialFormBoundConst n R p ε M` is nonnegative whenever `2 ≤ n`, `0 < R`, `n / 2 < p.toReal`,
`0 < ε`, and `0 ≤ M`. -/
theorem radialFormBoundConst_nonneg {n : ℕ} {R : ℝ} {p : ℝ≥0∞} {ε M : ℝ}
    (hn : 2 ≤ n) (hR : 0 < R) (hpn : (n : ℝ) / 2 < p.toReal)
    (hε : 0 < ε) (hM : 0 ≤ M) :
    0 ≤ radialFormBoundConst n R p ε M := by
  have hp1 := one_lt_toReal_of_nat_div_two_lt hn hpn
  have hgap := radialInterpGap_bounds hn hpn
  obtain ⟨_, hs2, hsn⟩ := radialInterpExp_spec hn hpn
  have hδp : 0 < (2 * p.toReal)⁻¹ := by positivity
  have hθ0 : 0 < radialInterpWeight n p := div_pos hδp (lt_trans hδp hgap.1)
  have hθ1 : radialInterpWeight n p < 1 := by
    unfold radialInterpWeight; exact (div_lt_one (lt_trans hδp hgap.1)).mpr hgap.1
  have hCs := radialSobolevConst_pos (by omega) hR (by exact_mod_cast hs2) hsn
  unfold radialFormBoundConst; dsimp only; positivity

private lemma eLpNorm_twoMulConjExp_sq_le_interp {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (u : RadialH10 n R) :
    let θ := radialInterpWeight n p
    let Cs := radialSobolevConst n R (radialInterpExp n p)
    (eLpNorm (radialValL n R (by omega) u : ℝ → ℝ) (twoMulConjExp p)
        (radialMeasure n R)).toReal ^ 2 ≤
      Cs ^ (2 * θ) * (radialDirichletForm n R u u) ^ θ *
        (‖radialValL n R (by omega) u‖ ^ 2) ^ (1 - θ) := by
  intro θ Cs
  have hp1_real := one_lt_toReal_of_nat_div_two_lt hn hpn
  have hgap := radialInterpGap_bounds hn hpn
  obtain ⟨hs_coe, hs2, hsn⟩ := radialInterpExp_spec hn hpn
  have hδp : 0 < (2 * p.toReal)⁻¹ := by positivity
  have hδs : 0 < radialInterpGap n p := lt_trans hδp hgap.1
  have hθ0 : 0 < θ := div_pos hδp hδs
  have hθ1 : θ < 1 := by dsimp [θ, radialInterpWeight]; exact (div_lt_one hδs).mpr hgap.1
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  let s := radialInterpExp n p
  have hsfact : Fact (1 ≤ (s : ℝ≥0∞)) := ⟨by
    have : (1 : ℝ≥0) ≤ s := le_trans one_le_two hs2; exact_mod_cast this⟩
  let q2 := twoMulConjExp p
  have hq2_le : 2 ≤ q2 := two_le_twoMulConjExp hn hp hpn
  have hq2_fact : Fact (1 ≤ (q2 : ℝ≥0∞)) := ⟨by
    have : (1 : ℝ≥0) ≤ q2 := le_trans one_le_two hq2_le; exact_mod_cast this⟩
  have hq2_n := subcritical_twoMulConjExp hn hp hpn
  have hq2_inv : (q2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ - (2 * p.toReal)⁻¹ := inv_twoMulConjExp_eq hn hp hpn
  have hq2_pos : (0 : ℝ) < q2 := lt_of_lt_of_le two_pos (by exact_mod_cast hq2_le)
  have hs_pos : (0 : ℝ) < s := lt_of_lt_of_le two_pos (by exact_mod_cast hs2)
  have hexp_real : (q2 : ℝ)⁻¹ = (1 - θ) * (2 : ℝ)⁻¹ + θ * (s : ℝ)⁻¹ := by
    rw [hq2_inv, show (s : ℝ) = ((2 : ℝ)⁻¹ - radialInterpGap n p)⁻¹ from hs_coe, inv_inv]
    dsimp [θ, radialInterpWeight]; field_simp [hδs.ne']; ring
  have hexp_enn : (q2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ +
      ENNReal.ofReal θ * (s : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal (p := q2), ← ENNReal.ofReal_coe_nnreal (p := s),
      ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_inv_of_pos hq2_pos,
      ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_inv_of_pos hs_pos,
      ← ENNReal.ofReal_mul h1θ.le, ← ENNReal.ofReal_mul hθ0.le,
      ← ENNReal.ofReal_add (mul_nonneg h1θ.le (by positivity))
        (mul_nonneg hθ0.le (by positivity)), hexp_real]
  let yq2 := radialSobolevEmbed n R (by omega) hR q2 hq2_le hq2_n u
  let ys := radialSobolevEmbed n R (by omega) hR s hs2 hsn u
  have hinterp : ‖yq2‖ ≤ ‖radialValL n R (by omega) u‖ ^ (1 - θ) * ‖ys‖ ^ θ :=
    MeasureTheory.Lp.norm_le_norm_rpow_mul_norm_rpow_of_ae_eq ⟨hθ0.le, hθ1.le⟩ hexp_enn
      (radialSobolevEmbed_ae q2 u)
      ((radialSobolevEmbed_ae q2 u).trans (radialSobolevEmbed_ae s u).symm)
  have hCs : 0 < Cs := radialSobolevConst_pos (by omega) hR (by exact_mod_cast hs2) hsn
  have hx0 : 0 ≤ radialDirichletForm n R u u := radialDirichletForm_self_nonneg u
  have hys_sq : ‖ys‖ ^ θ ≤ (Cs ^ 2 * radialDirichletForm n R u u) ^ (θ / 2) := by
    have h2 : ‖ys‖ ≤ (Cs ^ 2 * radialDirichletForm n R u u) ^ (2 : ℝ)⁻¹ := by
      rw [Real.mul_rpow (sq_nonneg _) hx0, ← Real.rpow_natCast Cs 2,
        ← Real.rpow_mul hCs.le, show ((2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, Real.rpow_one,
        ← one_div, ← Real.sqrt_eq_rpow]
      exact norm_radialSobolevEmbed_le_mul_sqrt_dirichlet s u
    exact (Real.rpow_le_rpow (norm_nonneg _) h2 hθ0.le).trans_eq
      (by rw [← Real.rpow_mul (mul_nonneg (sq_nonneg _) hx0), inv_mul_eq_div])
  rw [← eLpNorm_congr_ae (radialSobolevEmbed_ae (hn := by omega) (hR := hR)
    (q := q2) (hq2 := hq2_le) (hqn := hq2_n) u), ← Lp.norm_def, ← Real.rpow_two]
  refine (Real.rpow_le_rpow (norm_nonneg _)
    (hinterp.trans (mul_le_mul_of_nonneg_left hys_sq (Real.rpow_nonneg (norm_nonneg _) _)))
    two_pos.le).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (mul_nonneg (sq_nonneg _) hx0) _),
    ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (mul_nonneg (sq_nonneg _) hx0),
    show (θ / 2) * 2 = θ by ring, Real.mul_rpow (sq_nonneg _) hx0,
    ← Real.rpow_two Cs, ← Real.rpow_mul hCs.le, mul_comm (1 - θ) 2,
    Real.rpow_mul (norm_nonneg (radialValL n R (by omega) u)), Real.rpow_two]
  ring

/-- **Uniform infinitesimal form bound on norm-bounded sets**: for `n ≥ 2`, `R > 0`, `p ≠ ∞`,
`p > n/2`, `ε > 0`, and `M`, every `q ∈ L^p_w(0, R)` with `‖q‖ ≤ M` and every
`u ∈ H¹_{w,R}(0, R)` satisfy `∫₀ᴿ |q| y² w dr ≤ ε a₀[y] + C_ε(M) ‖y‖²_{L²_w}`. -/
theorem integral_abs_mul_radialValL_sq_le_of_norm_le {n : ℕ} {R : ℝ} {p : ℝ≥0∞}
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    {ε M : ℝ} (hε : 0 < ε) {q : Lp ℝ p (radialMeasure n R)} (hqM : ‖q‖ ≤ M)
    (u : RadialH10 n R) :
    ∫ r, |q r| * (radialValL n R (by omega) u r) ^ 2 ∂(radialMeasure n R) ≤
      ε * radialDirichletForm n R u u +
        radialFormBoundConst n R p ε M * ‖radialValL n R (by omega) u‖ ^ 2 := by
  have := fact_one_le_of_nat_div_two_lt hn hp hpn
  have hp1_real := one_lt_toReal_of_nat_div_two_lt hn hpn
  have hgap := radialInterpGap_bounds hn hpn
  obtain ⟨_, hs2, hsn⟩ := radialInterpExp_spec hn hpn
  have hδp : 0 < (2 * p.toReal)⁻¹ := by positivity
  have hδs : 0 < radialInterpGap n p := lt_trans hδp hgap.1
  let θ := radialInterpWeight n p
  have hθ0 : 0 < θ := div_pos hδp hδs
  have hθ1 : θ < 1 := by dsimp [θ, radialInterpWeight]; exact (div_lt_one hδs).mpr hgap.1
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  let Cs := radialSobolevConst n R (radialInterpExp n p)
  have hCs : 0 ≤ Cs := (radialSobolevConst_pos (by omega) hR (by exact_mod_cast hs2) hsn).le
  let x : ℝ := radialDirichletForm n R u u
  let y : ℝ := ‖radialValL n R (by omega) u‖ ^ 2
  have hx0 : 0 ≤ x := radialDirichletForm_self_nonneg u
  have hy0 : 0 ≤ y := sq_nonneg _
  let B : ℝ := (θ / ε) ^ (θ / (1 - θ)) * (‖q‖ * Cs ^ (2 * θ)) ^ (1 - θ)⁻¹
  have hB0 : 0 ≤ B := by positivity
  have hyoung := Real.geom_mean_le_arith_mean2_weighted hθ0.le h1θ.le
    (show 0 ≤ ε / θ * x by positivity) (mul_nonneg hB0 hy0) (by ring)
  have hgeom : ‖q‖ * (Cs ^ (2 * θ) * x ^ θ * y ^ (1 - θ)) =
      (ε / θ * x) ^ θ * (B * y) ^ (1 - θ) := by
    rw [Real.mul_rpow (by positivity) hx0, Real.mul_rpow hB0 hy0]
    have hcoeff : (ε / θ) ^ θ * B ^ (1 - θ) = ‖q‖ * Cs ^ (2 * θ) := by
      dsimp [B]
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (mul_nonneg (norm_nonneg q) (Real.rpow_nonneg hCs _)),
        inv_mul_cancel₀ h1θ.ne', Real.rpow_one,
        show (θ / (1 - θ)) * (1 - θ) = θ by field_simp [h1θ.ne'],
        show θ / ε = (ε / θ)⁻¹ by rw [inv_div],
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), ← mul_assoc,
        ← Real.rpow_add (div_pos hε hθ0), add_neg_cancel, Real.rpow_zero, one_mul]
    linear_combination x ^ θ * y ^ (1 - θ) * hcoeff.symm
  have harith : θ * (ε / θ * x) + (1 - θ) * (B * y) ≤
      ε * x + radialFormBoundConst n R p ε M * y := by
    have htx : θ * (ε / θ * x) = ε * x := by field_simp [hθ0.ne']
    have hBM : (1 - θ) * B ≤ radialFormBoundConst n R p ε M := by
      dsimp [B, radialFormBoundConst]
      rw [Real.mul_rpow (norm_nonneg q) (Real.rpow_nonneg hCs _)]
      have hqpow : ‖q‖ ^ (1 - θ)⁻¹ ≤ M ^ (1 - θ)⁻¹ :=
        Real.rpow_le_rpow (norm_nonneg q) hqM (inv_nonneg.mpr h1θ.le)
      exact (by gcongr : (1 - θ) * ((θ / ε) ^ (θ / (1 - θ)) *
            (‖q‖ ^ (1 - θ)⁻¹ * (Cs ^ (2 * θ)) ^ (1 - θ)⁻¹)) ≤
          (1 - θ) * ((θ / ε) ^ (θ / (1 - θ)) *
            (M ^ (1 - θ)⁻¹ * (Cs ^ (2 * θ)) ^ (1 - θ)⁻¹))).trans_eq (by ring)
    nlinarith
  exact ((integral_abs_mul_radialValL_sq_le_holder_eLpNorm hn hR hp hpn q u).trans
    (mul_le_mul_of_nonneg_left (eLpNorm_twoMulConjExp_sq_le_interp hn hR hp hpn u)
      (norm_nonneg q))).trans ((hgeom.trans_le hyoung).trans harith)

/-- **Single-potential infinitesimal form bound**: for any `q ∈ L^p_w(0, R)` and `ε > 0`,
`∫₀ᴿ |q| y² w dr ≤ ε a₀[y] + C_ε(‖q‖) ‖y‖²_{L²_w}`. -/
theorem integral_abs_mul_radialValL_sq_le {n : ℕ} {R : ℝ} {p : ℝ≥0∞}
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    {ε : ℝ} (hε : 0 < ε) (q : Lp ℝ p (radialMeasure n R)) (u : RadialH10 n R) :
    ∫ r, |q r| * (radialValL n R (by omega) u r) ^ 2 ∂(radialMeasure n R) ≤
      ε * radialDirichletForm n R u u +
        radialFormBoundConst n R p ε ‖q‖ * ‖radialValL n R (by omega) u‖ ^ 2 := by
  have := fact_one_le_of_nat_div_two_lt hn hp hpn
  exact integral_abs_mul_radialValL_sq_le_of_norm_le hn hR hp hpn hε le_rfl u

private lemma integral_mul_radialValL_sq_le_holder_norm {n : ℕ} {R : ℝ} {p : ℝ≥0∞}
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) (u v : RadialH10 n R) :
    |∫ r, q r * (radialValL n R (by omega) u r * radialValL n R (by omega) v r)
        ∂(radialMeasure n R)| ≤
      ‖q‖ * (radialSobolevConst n R (twoMulConjExp p)) ^ 2 * (sphereArea n)⁻¹ * ‖u‖ * ‖v‖ := by
  have := fact_one_le_of_nat_div_two_lt hn hp hpn
  have habs : |∫ r, q r * (radialValL n R (by omega) u r * radialValL n R (by omega) v r)
      ∂(radialMeasure n R)| ≤
      ∫ r, |q r| * (|radialValL n R (by omega) u r| * |radialValL n R (by omega) v r|)
        ∂(radialMeasure n R) := by
    refine (abs_integral_le_integral_abs (f := fun r ↦
      q r * (radialValL n R (by omega) u r * radialValL n R (by omega) v r))).trans_eq ?_
    simp only [abs_mul]
  have h1 := integral_abs_mul_radialValL_mul_le hn hR hp hpn q u v
  have hCs0 : 0 ≤ radialSobolevConst n R (twoMulConjExp p) :=
    (radialSobolevConst_pos (by omega) hR
      (by exact_mod_cast two_le_twoMulConjExp hn hp hpn)
      (subcritical_twoMulConjExp hn hp hpn)).le
  have hsob_u := (toReal_eLpNorm_radialValL_le (by omega) hR (two_le_twoMulConjExp hn hp hpn)
    (subcritical_twoMulConjExp hn hp hpn) u).trans
    (mul_le_mul_of_nonneg_left (sqrt_radialDirichletForm_le (by omega) u) hCs0)
  have hsob_v := (toReal_eLpNorm_radialValL_le (by omega) hR (two_le_twoMulConjExp hn hp hpn)
    (subcritical_twoMulConjExp hn hp hpn) v).trans
    (mul_le_mul_of_nonneg_left (sqrt_radialDirichletForm_le (by omega) v) hCs0)
  calc _ ≤ _ := habs.trans h1
    _ ≤ ‖q‖ * (radialSobolevConst n R (twoMulConjExp p) * ((Real.sqrt (sphereArea n))⁻¹ * ‖u‖)) *
          (radialSobolevConst n R (twoMulConjExp p) * ((Real.sqrt (sphereArea n))⁻¹ * ‖v‖)) := by
        gcongr
    _ = ‖q‖ * radialSobolevConst n R (twoMulConjExp p) ^ 2 * (sphereArea n)⁻¹ * ‖u‖ * ‖v‖ := by
        have hsq : (Real.sqrt (sphereArea n))⁻¹ * (Real.sqrt (sphereArea n))⁻¹ =
            (sphereArea n)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (sphereArea_nonneg n)]
        linear_combination ‖q‖ * radialSobolevConst n R (twoMulConjExp p) ^ 2 * ‖u‖ * ‖v‖ * hsq

private lemma coeFn_add_ae {p : ℝ≥0∞} {μ : Measure ℝ} (f g : Lp ℝ p μ) :
    ∀ᵐ r ∂μ, (f + g : Lp ℝ p μ) r = f r + g r :=
  Lp.coeFn_add f g

private lemma coeFn_smul_ae {p : ℝ≥0∞} {μ : Measure ℝ} (c : ℝ) (f : Lp ℝ p μ) :
    ∀ᵐ r ∂μ, (c • f : Lp ℝ p μ) r = c * f r :=
  Lp.coeFn_smul c f

private lemma integral_congr_ae_forall {μ : Measure ℝ} {f g : ℝ → ℝ}
    (h : ∀ᵐ r ∂μ, f r = g r) : ∫ r, f r ∂μ = ∫ r, g r ∂μ :=
  integral_congr_ae h

/-- Potential bilinear form `(u, v) ↦ ∫₀ᴿ q(r) u(r) v(r) w(r) dr` on `RadialH10 n R` for
`q ∈ L^p_w(0, R)` (`p > n / 2`). -/
def radialPotentialForm {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    RadialH10 n R →L[ℝ] RadialH10 n R →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦
            ∫ r, q r * (radialValL n R (by omega) u r * radialValL n R (by omega) v r)
              ∂(radialMeasure n R)
          map_add' := fun v₁ v₂ ↦ by
            rw [← integral_add (integrable_mul_radialValL_mul hn hR hp hpn q u v₁)
              (integrable_mul_radialValL_mul hn hR hp hpn q u v₂), map_add]
            exact integral_congr_ae_forall ((coeFn_add_ae _ _).mono fun r hr ↦ by rw [hr]; ring)
          map_smul' := fun c v ↦ by
            simp only [RingHom.id_apply, smul_eq_mul, map_smul, ← integral_const_mul]
            exact integral_congr_ae_forall ((coeFn_smul_ae c _).mono fun r hr ↦ by rw [hr]; ring) }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add,
          ← integral_add (integrable_mul_radialValL_mul hn hR hp hpn q u₁ v)
            (integrable_mul_radialValL_mul hn hR hp hpn q u₂ v)]
        exact integral_congr_ae_forall ((coeFn_add_ae _ _).mono fun r hr ↦ by rw [hr]; ring)
      map_smul' := fun c u ↦ by
        ext v
        simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
          smul_eq_mul, map_smul, ← integral_const_mul]
        exact integral_congr_ae_forall ((coeFn_smul_ae c _).mono fun r hr ↦ by rw [hr]; ring) }
    (‖q‖ * radialSobolevConst n R (twoMulConjExp p) ^ 2 * (sphereArea n)⁻¹)
    (fun u v ↦ by
      rw [Real.norm_eq_abs]
      exact integral_mul_radialValL_sq_le_holder_norm hn hR hp hpn q u v)

@[simp, grind =]
theorem radialPotentialForm_apply {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    (u v : RadialH10 n R) :
    radialPotentialForm hn hR hp hpn q u v =
      ∫ r, q r * (radialValL n R (by omega) u r * radialValL n R (by omega) v r)
        ∂(radialMeasure n R) := by
  rw [radialPotentialForm]; rfl

/-- `radialPotentialForm` bundled as a continuous linear map in the potential `q ∈ L^p_w(0, R)`. -/
def radialPotentialFormOp {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) :
    Lp ℝ p (radialMeasure n R) →L[ℝ] RadialH10 n R →L[ℝ] RadialH10 n R →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := radialPotentialForm hn hR hp hpn
      map_add' := fun q₁ q₂ ↦ by
        ext u v
        simp only [radialPotentialForm_apply, add_apply,
          ← integral_add (integrable_mul_radialValL_mul hn hR hp hpn q₁ u v)
            (integrable_mul_radialValL_mul hn hR hp hpn q₂ u v)]
        exact integral_congr_ae_forall ((coeFn_add_ae q₁ q₂).mono fun r hr ↦ by rw [hr]; ring)
      map_smul' := fun c q ↦ by
        ext u v
        simp only [RingHom.id_apply, radialPotentialForm_apply, smul_apply, smul_eq_mul,
          ← integral_const_mul]
        exact integral_congr_ae_forall ((coeFn_smul_ae c q).mono fun r hr ↦ by rw [hr]; ring) }
    (radialSobolevConst n R (twoMulConjExp p) ^ 2 * (sphereArea n)⁻¹)
    (fun q ↦ by
      have hc0 : 0 ≤ radialSobolevConst n R (twoMulConjExp p) ^ 2 * (sphereArea n)⁻¹ :=
        mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (sphereArea_nonneg n))
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc0 (norm_nonneg q)) fun u ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg hc0 (norm_nonneg q)) (norm_nonneg u)) fun v ↦ ?_
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Real.norm_eq_abs, radialPotentialForm_apply]
      exact (integral_mul_radialValL_sq_le_holder_norm hn hR hp hpn q u v).trans_eq (by ring))

@[simp, grind =]
theorem radialPotentialFormOp_apply {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) :
    radialPotentialFormOp hn hR hp hpn q = radialPotentialForm hn hR hp hpn q := by
  rw [radialPotentialFormOp, LinearMap.mkContinuous_apply]; rfl

/-- The radial Schrödinger quadratic form
`a_q(u, v) = ∫₀ᴿ u'(r) v'(r) w(r) dr + ∫₀ᴿ q(r) u(r) v(r) w(r) dr`. -/
def radialForm {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    RadialH10 n R →L[ℝ] RadialH10 n R →L[ℝ] ℝ :=
  radialDirichletForm n R + radialPotentialForm hn hR hp hpn q

@[simp, grind =]
theorem radialForm_apply {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    (u v : RadialH10 n R) :
    radialForm hn hR hp hpn q u v =
      radialDirichletForm n R u v +
        ∫ r, q r * (radialValL n R (by omega) u r * radialValL n R (by omega) v r)
          ∂(radialMeasure n R) := by
  simp only [radialForm, add_apply, radialPotentialForm_apply]

/-- `radialForm` is symmetric. -/
theorem radialForm_symm {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    (u v : RadialH10 n R) :
    radialForm hn hR hp hpn q u v = radialForm hn hR hp hpn q v u := by
  simp only [radialForm_apply, radialDirichletForm_symm u v]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun r ↦ by ring)

/-- The weighted `L²_w(0, R)` mass form `(u, v) ↦ ⟪radialValL u, radialValL v⟫_ℝ` on
`RadialH10`. -/
def radialMassForm (n : ℕ) (R : ℝ) (hn : 1 ≤ n) :
    RadialH10 n R →L[ℝ] RadialH10 n R →L[ℝ] ℝ :=
  ((ContinuousLinearMap.toSesqForm (radialValL n R hn)).comp (radialValL n R hn) :
    RadialH10 n R →L[ℝ] RadialH10 n R →L[ℝ] ℝ)

@[simp, grind =]
theorem radialMassForm_apply {n : ℕ} {R : ℝ} {hn : 1 ≤ n} (u v : RadialH10 n R) :
    radialMassForm n R hn u v = ⟪radialValL n R hn u, radialValL n R hn v⟫_ℝ := by
  simp only [radialMassForm, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSesqForm_apply_coe, innerSL_apply_apply]

/-- The shifted radial quadratic form `a_q + μ ⟪·, ·⟫_{L²_w}`. -/
def radialShiftedForm {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (μ : ℝ) :
    RadialH10 n R →L[ℝ] RadialH10 n R →L[ℝ] ℝ :=
  radialForm hn hR hp hpn q + μ • radialMassForm n R (by omega)

@[simp, grind =]
theorem radialShiftedForm_apply {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (μ : ℝ)
    (u v : RadialH10 n R) :
    radialShiftedForm hn hR hp hpn q μ u v =
      radialForm hn hR hp hpn q u v +
        μ * ⟪radialValL n R (by omega) u, radialValL n R (by omega) v⟫_ℝ := by
  simp only [radialShiftedForm, add_apply, smul_apply, smul_eq_mul, radialMassForm_apply]

/-- `radialShiftedForm` is symmetric. -/
theorem radialShiftedForm_symm {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (μ : ℝ)
    (u v : RadialH10 n R) :
    radialShiftedForm hn hR hp hpn q μ u v = radialShiftedForm hn hR hp hpn q μ v u := by
  rw [radialShiftedForm_apply, radialShiftedForm_apply, radialForm_symm hn hR hp hpn q u v,
    real_inner_comm]

/-- **Lower semiboundedness and Gårding inequality** (uniform on `‖q‖ ≤ M`):
`1/2 * a₀[u] ≤ a_q[u] + C_{1/2}(M) ‖u‖²_{L²_w}`. -/
theorem radialForm_lower_bound {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {M : ℝ}
    {q : Lp ℝ p (radialMeasure n R)} (hqM : ‖q‖ ≤ M) (u : RadialH10 n R) :
    (1 / 2 : ℝ) * radialDirichletForm n R u u ≤
      radialForm hn hR hp hpn q u u +
        radialFormBoundConst n R p (1 / 2) M * ‖radialValL n R (by omega) u‖ ^ 2 := by
  have hint := integrable_mul_radialValL_mul hn hR hp hpn q u u
  have hint_abs : Integrable (fun r ↦ |q r| * (radialValL n R (by omega) u r) ^ 2)
      (radialMeasure n R) :=
    hint.norm.congr (ae_of_all _ fun r ↦ by simp [Real.norm_eq_abs, sq])
  have hpot : -(∫ r, |q r| * (radialValL n R (by omega) u r) ^ 2 ∂(radialMeasure n R)) ≤
      ∫ r, q r * (radialValL n R (by omega) u r * radialValL n R (by omega) u r)
        ∂(radialMeasure n R) := by
    rw [← integral_neg]
    refine integral_mono hint_abs.neg hint fun r ↦ ?_
    rw [← sq]
    nlinarith [neg_abs_le (q r), sq_nonneg (radialValL n R (by omega) u r)]
  have hinf := integral_abs_mul_radialValL_sq_le_of_norm_le hn hR hp hpn one_half_pos hqM u
  rw [radialForm_apply]
  linarith

/-- **Coercivity of the shifted radial quadratic form**: whenever `‖q‖ ≤ M` and
`μ ≥ C_{1/2}(M) + 1/2`, `radialShiftedForm q μ` is `IsCoercive` on `RadialH10 n R` with explicit
uniform coercivity constant `(2 * sphereArea n)⁻¹`. -/
theorem isCoercive_radialShiftedForm {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {M μ : ℝ}
    {q : Lp ℝ p (radialMeasure n R)} (hqM : ‖q‖ ≤ M)
    (hμ : radialFormBoundConst n R p (1 / 2) M + 1 / 2 ≤ μ) :
    IsCoercive (radialShiftedForm hn hR hp hpn q μ) := by
  refine ⟨(2 * sphereArea n)⁻¹, inv_pos.mpr (mul_pos two_pos (sphereArea_pos (by omega))),
    fun u ↦ ?_⟩
  have hlb := radialForm_lower_bound hn hR hp hpn hqM u
  have hnorm := norm_sq_radialH10_eq (hn := (by omega : 1 ≤ n)) u
  have hspos : 0 < sphereArea n := sphereArea_pos (by omega)
  have hsh : (1 / 2 : ℝ) * (radialDirichletForm n R u u + ‖radialValL n R (by omega) u‖ ^ 2) ≤
      radialShiftedForm hn hR hp hpn q μ u u := by
    rw [radialShiftedForm_apply, real_inner_self_eq_norm_sq]
    nlinarith [mul_nonneg (show 0 ≤ μ - radialFormBoundConst n R p (1 / 2) M - 1 / 2 by linarith)
      (sq_nonneg ‖radialValL n R (by omega) u‖)]
  have heq : (2 * sphereArea n)⁻¹ * ‖u‖ * ‖u‖ =
      (1 / 2 : ℝ) * (radialDirichletForm n R u u + ‖radialValL n R (by omega) u‖ ^ 2) := by
    rw [mul_assoc, ← sq, hnorm]; field_simp [hspos.ne']
  linarith

/-- The Lax--Milgram resolvent operator on `L²_w(0, R)` associated with the shifted coercive
form `radialShiftedForm q μ`. -/
def radialResolventOp {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {M μ : ℝ}
    {q : Lp ℝ p (radialMeasure n R)} (hqM : ‖q‖ ≤ M)
    (hμ : radialFormBoundConst n R p (1 / 2) M + 1 / 2 ≤ μ) :
    Lp ℝ 2 (radialMeasure n R) →L[ℝ] Lp ℝ 2 (radialMeasure n R) :=
  (isCoercive_radialShiftedForm hn hR hp hpn hqM hμ).formSolutionOperator
    (radialValL n R (by omega))

/-- Definitional formula for `radialResolventOp`. -/
theorem radialResolventOp_def {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {M μ : ℝ}
    {q : Lp ℝ p (radialMeasure n R)} (hqM : ‖q‖ ≤ M)
    (hμ : radialFormBoundConst n R p (1 / 2) M + 1 / 2 ≤ μ) :
    radialResolventOp hn hR hp hpn hqM hμ =
      (isCoercive_radialShiftedForm hn hR hp hpn hqM hμ).formSolutionOperator
        (radialValL n R (by omega)) := by
  rw [radialResolventOp]

/-- The shifted resolvent `radialResolventOp` is compact on `L²_w(0, R)`. -/
theorem isCompactOperator_radialResolventOp {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {M μ : ℝ}
    {q : Lp ℝ p (radialMeasure n R)} (hqM : ‖q‖ ≤ M)
    (hμ : radialFormBoundConst n R p (1 / 2) M + 1 / 2 ≤ μ) :
    IsCompactOperator (radialResolventOp hn hR hp hpn hqM hμ) := by
  rw [radialResolventOp_def]
  exact (isCoercive_radialShiftedForm hn hR hp hpn hqM hμ).isCompactOperator_formSolutionOperator
    (isCompactOperator_radialValL n R (by omega))

/-- The shifted resolvent `radialResolventOp` is symmetric (self-adjoint) on `L²_w(0, R)`. -/
theorem isSymmetric_radialResolventOp {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {M μ : ℝ}
    {q : Lp ℝ p (radialMeasure n R)} (hqM : ‖q‖ ≤ M)
    (hμ : radialFormBoundConst n R p (1 / 2) M + 1 / 2 ≤ μ) :
    LinearMap.IsSymmetric (radialResolventOp hn hR hp hpn hqM hμ :
      Lp ℝ 2 (radialMeasure n R) →ₗ[ℝ] Lp ℝ 2 (radialMeasure n R)) := by
  rw [radialResolventOp_def]
  exact (isCoercive_radialShiftedForm hn hR hp hpn hqM hμ).isSymmetric_formSolutionOperator
    (radialValL n R (by omega)) (radialShiftedForm_symm hn hR hp hpn q μ)

/-- **Discrete radial spectral sequence**: for `n ≥ 2`, `R > 0`, `p ≠ ∞`, `p > n/2`, and
`q ∈ L^p_w(0, R)` with `‖q‖ ≤ M`, there exist an orthonormal basis `basis` of `L²_w(0, R)`, a
nondecreasing eigenvalue sequence `λ₀(q) ≤ λ₁(q) ≤ ⋯ → +∞` bounded below uniformly by
`-(radialFormBoundConst n R p (1 / 2) M + 1 / 2)`, and radial eigenfunctions
`eigvec k ∈ H¹_{w,R}(0, R)` with `radialValL (eigvec k) = basis k` and
`radialForm q (eigvec k) v = eigval k * ⟪radialValL (eigvec k), radialValL v⟫_ℝ` for all `v`. -/
theorem radialForm_exists_spectral_sequence {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {M : ℝ}
    {q : Lp ℝ p (radialMeasure n R)} (hqM : ‖q‖ ≤ M) :
    let μ := radialFormBoundConst n R p (1 / 2) M + 1 / 2
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (radialMeasure n R)))
      (eigval : ℕ → ℝ) (eigvec : ℕ → RadialH10 n R),
      Monotone eigval ∧
      Tendsto eigval atTop atTop ∧
      (∀ k, -μ < eigval k) ∧
      (∀ k, radialValL n R (by omega) (eigvec k) = basis k) ∧
      (∀ (k : ℕ) (v : RadialH10 n R),
        radialForm hn hR hp hpn q (eigvec k) v =
          eigval k * ⟪radialValL n R (by omega) (eigvec k),
            radialValL n R (by omega) v⟫_ℝ) := by
  intro μ
  have hcoerc := isCoercive_radialShiftedForm hn hR hp hpn hqM (le_refl μ)
  obtain ⟨basis, kappa, eigvec, hk_pos, hk_mono, hk_tend, hval_eq, hEig, _⟩ :=
    hcoerc.exists_hilbertBasis_nat_forall_apply_eq_smul_inner
      (isCompactOperator_radialValL n R (by omega))
      (denseRange_radialValL n R (by omega))
      (radialShiftedForm_symm hn hR hp hpn q μ)
      (radialLp_not_finiteDimensional hR)
  refine ⟨basis, fun k ↦ kappa k - μ, eigvec, fun i j hij ↦ sub_le_sub_right (hk_mono hij) μ,
    hk_tend.atTop_add tendsto_const_nhds, fun k ↦ by linarith [hk_pos k], hval_eq, fun k v ↦ ?_⟩
  have heq := hEig k v
  rw [radialShiftedForm_apply] at heq
  linarith

end Papers.arxiv_2609_16481

end
