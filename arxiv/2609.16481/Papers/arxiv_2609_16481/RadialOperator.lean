module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia, "Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching",
arXiv:2609.16481 (v2), https://arxiv.org/abs/2609.16481. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_16481.KLMN
public import Papers.arxiv_2609_16481.RadialOscillation
public import Papers.arxiv_2609_16481.RadialSobolev

/-!
# KLMN Self-Adjoint Radial Sturm--Liouville Operator (`arXiv:2609.16481`)

Bridges Section 2's abstract KLMN perturbation theory (`KLMN.lean`) with the weighted radial
quadratic form `radialForm` (`RadialSobolev.lean`) and Sturm spectral eigendata
(`RadialOscillation.lean`) for `\label{lem:form-bounded}` and `\label{thm:spectral}`.

## Main declarations

- `radialFormDomain`, `radialValEquiv`, `dense_radialFormDomain`, `radialDirichletClosedForm`,
  `radialFormSpaceEquiv`, `incl_radialDirichletClosedForm_eq`,
  `isCompactOperator_incl_radialDirichletClosedForm`.
- `radialPotentialBilin`, `radialFormClosedForm`, `radialSLOp`, `dense_radialSLOp_domain`,
  `isSelfAdjoint_radialSLOp`, `hasCompactResolvent_radialSLOp`, `radialSLOp_lower_bound`,
  `radialSLOp_domain_le`, `radialForm_eq_inner_radialSLOp`,
  `radialValL_mem_domain_radialSLOp_iff`, `mem_domain_radialSLOp_of_isWeakRadialEigenSol`,
  `radialSLOp_apply_of_isWeakRadialEigenSol`, `isWeakRadialEigenSol_of_mem_domain_radialSLOp`,
  `radialValL_radialEigFun_mem_domain_radialSLOp`, `radialSLOp_radialEigFun_eq`,
  `radialSLOp_isResolventAt`, `radialSLOp_resolvent_eq`, `lem_form_bounded`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16481

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace LinearPMap NNReal Topology

/-! ### 1. KLMN Closed Form, Self-Adjoint Operator `radialSLOp`, and Compact Resolvent -/

section RadialKLMN

/-- The dense form domain `range (radialValL : RadialH10 n R → L²_w(0, R))` inside `L²_w(0, R)`. -/
@[expose] def radialFormDomain (n : ℕ) (R : ℝ) (hn : 1 ≤ n) :
    Submodule ℝ (Lp ℝ 2 (radialMeasure n R)) :=
  LinearMap.range (radialValL n R hn).toLinearMap

/-- Membership in `radialFormDomain` characterizes elements coming from `RadialH10 n R`. -/
@[simp, grind =]
theorem mem_radialFormDomain_iff {n : ℕ} {R : ℝ} {hn : 1 ≤ n}
    {y : Lp ℝ 2 (radialMeasure n R)} :
    y ∈ radialFormDomain n R hn ↔ ∃ u : RadialH10 n R, radialValL n R hn u = y :=
  Iff.rfl

/-- `radialFormDomain n R hn` is dense in `L²_w(0, R)`. -/
theorem dense_radialFormDomain (n : ℕ) (R : ℝ) (hn : 1 ≤ n) :
    Dense (radialFormDomain n R hn : Set (Lp ℝ 2 (radialMeasure n R))) := by
  rw [radialFormDomain, LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  exact denseRange_radialValL n R hn

/-- Linear equivalence identifying `RadialH10 n R` with the form domain
`radialFormDomain n R hn`. -/
@[expose] def radialValEquiv (n : ℕ) (R : ℝ) (hn : 1 ≤ n) :
    RadialH10 n R ≃ₗ[ℝ] radialFormDomain n R hn :=
  LinearEquiv.ofInjective (radialValL n R hn).toLinearMap (radialValL_injective hn)

@[simp, grind =]
theorem coe_radialValEquiv_apply {n : ℕ} {R : ℝ} (hn : 1 ≤ n) (u : RadialH10 n R) :
    (radialValEquiv n R hn u : Lp ℝ 2 (radialMeasure n R)) = radialValL n R hn u :=
  rfl

@[simp, grind =]
theorem radialValL_symm_radialValEquiv {n : ℕ} {R : ℝ} (hn : 1 ≤ n)
    (y : radialFormDomain n R hn) :
    radialValL n R hn ((radialValEquiv n R hn).symm y) = (y : Lp ℝ 2 (radialMeasure n R)) :=
  congrArg Subtype.val ((radialValEquiv n R hn).apply_symm_apply y)

@[grind =]
theorem radialValEquiv_symm_radialValL {n : ℕ} {R : ℝ} (hn : 1 ≤ n) (u : RadialH10 n R) :
    (radialValEquiv n R hn).symm (radialValEquiv n R hn u) = u :=
  (radialValEquiv n R hn).symm_apply_apply u

/-- Underlying bilinear form of `radialDirichletForm` transported to `radialFormDomain n R hn`. -/
@[expose] def radialDirichletDomainBilin (n : ℕ) (R : ℝ) (hn : 1 ≤ n) :
    radialFormDomain n R hn →ₗ[ℝ] radialFormDomain n R hn →ₗ[ℝ] ℝ :=
  { toFun := fun x ↦
      { toFun := fun y ↦
          radialDirichletForm n R ((radialValEquiv n R hn).symm x)
            ((radialValEquiv n R hn).symm y)
        map_add' := fun y₁ y₂ ↦ by simp only [map_add]
        map_smul' := fun c y ↦ by simp only [map_smul, RingHom.id_apply] }
    map_add' := fun x₁ x₂ ↦ by
      ext y
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, add_apply, LinearMap.add_apply]
    map_smul' := fun c x ↦ by
      ext y
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_apply, LinearMap.smul_apply,
        smul_eq_mul, RingHom.id_apply] }

private lemma radialDirichletDomainBilin_apply (n : ℕ) (R : ℝ) (hn : 1 ≤ n)
    (x y : radialFormDomain n R hn) :
    radialDirichletDomainBilin n R hn x y =
      radialDirichletForm n R ((radialValEquiv n R hn).symm x)
        ((radialValEquiv n R hn).symm y) :=
  rfl

private lemma radialDirichletForm_normSq_eq (n : ℕ) (R : ℝ) (hn : 1 ≤ n)
    (x : radialFormDomain n R hn) :
    radialDirichletDomainBilin n R hn x x + (1 - 0) * ‖(x : Lp ℝ 2 (radialMeasure n R))‖ ^ 2 =
      (sphereArea n)⁻¹ * ‖(radialValEquiv n R hn).symm x‖ ^ 2 := by
  rw [sub_zero, one_mul, radialDirichletDomainBilin_apply]
  let u := (radialValEquiv n R hn).symm x
  have hx : (x : Lp ℝ 2 (radialMeasure n R)) = radialValL n R hn u :=
    (radialValL_symm_radialValEquiv hn x).symm
  rw [hx, norm_sq_radialH10_eq (hn := hn), ← mul_assoc,
    inv_mul_cancel₀ (sphereArea_pos hn).ne', one_mul]

/-- The radial Dirichlet form packaged as a `ClosedForm.RealClosedForm` on `L²_w(0, R)` with lower
bound `0` and form domain `radialFormDomain n R hn`. -/
@[expose] def radialDirichletClosedForm (n : ℕ) (R : ℝ) (hn : 1 ≤ n) :
    ClosedForm.RealClosedForm (Lp ℝ 2 (radialMeasure n R)) :=
  ClosedForm.ofReal (radialFormDomain n R hn) (radialDirichletDomainBilin n R hn)
    (fun _ _ ↦ radialDirichletForm_symm _ _)
    0
    (fun _ ↦ by rw [zero_mul]; exact radialDirichletForm_self_nonneg _)
    (fun seq hseq ↦ by
      let uSeq : ℕ → RadialH10 n R := fun k ↦ (radialValEquiv n R hn).symm (seq k)
      have hs_pos : 0 < sphereArea n := sphereArea_pos hn
      have hcauchy : CauchySeq uSeq := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := hseq (ε ^ 2 / sphereArea n) (div_pos (sq_pos_of_pos hε) hs_pos)
        refine ⟨N, fun j hj k hk ↦ ?_⟩
        have hdiff := hN j hj k hk
        rw [radialDirichletForm_normSq_eq n R hn (seq j - seq k), map_sub] at hdiff
        have hlt : ‖uSeq j - uSeq k‖ ^ 2 < ε ^ 2 := calc
          ‖uSeq j - uSeq k‖ ^ 2 = sphereArea n * ((sphereArea n)⁻¹ * ‖uSeq j - uSeq k‖ ^ 2) := by
            field_simp [hs_pos.ne']
          _ < sphereArea n * (ε ^ 2 / sphereArea n) := mul_lt_mul_of_pos_left hdiff hs_pos
          _ = ε ^ 2 := by field_simp [hs_pos.ne']
        exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rwa [dist_eq_norm])
      obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy
      refine ⟨radialValEquiv n R hn v, fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv (Real.sqrt (sphereArea n * ε))
        (Real.sqrt_pos.mpr (mul_pos hs_pos hε))
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [radialDirichletForm_normSq_eq n R hn (seq k - radialValEquiv n R hn v), map_sub,
        radialValEquiv_symm_radialValL]
      have hdist : ‖uSeq k - v‖ < Real.sqrt (sphereArea n * ε) := by
        simpa only [dist_eq_norm] using hN k hk
      have hsq : ‖uSeq k - v‖ ^ 2 < sphereArea n * ε :=
        (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hdist |>.trans_eq
          (Real.sq_sqrt (mul_pos hs_pos hε).le)
      calc (sphereArea n)⁻¹ * ‖uSeq k - v‖ ^ 2 < (sphereArea n)⁻¹ * (sphereArea n * ε) :=
            mul_lt_mul_of_pos_left hsq (inv_pos.mpr hs_pos)
        _ = ε := by field_simp [hs_pos.ne'])

/-- Evaluation of `radialDirichletClosedForm`'s bilinear form. -/
@[grind =]
theorem radialDirichletClosedForm_toFun_apply {n : ℕ} {R : ℝ} {hn : 1 ≤ n}
    (x y : (radialDirichletClosedForm n R hn).domain) :
    (radialDirichletClosedForm n R hn).toFun x y =
      radialDirichletForm n R ((radialValEquiv n R hn).symm x)
        ((radialValEquiv n R hn).symm y) :=
  rfl

/-- Lower bound of `radialDirichletClosedForm` is `0`. -/
@[simp, grind =]
theorem radialDirichletClosedForm_lowerBound (n : ℕ) (R : ℝ) (hn : 1 ≤ n) :
    (radialDirichletClosedForm n R hn).lowerBound = 0 :=
  rfl

/-- Domain of `radialDirichletClosedForm` equals `radialFormDomain`. -/
@[simp, grind =]
theorem radialDirichletClosedForm_domain (n : ℕ) (R : ℝ) (hn : 1 ≤ n) :
    (radialDirichletClosedForm n R hn).domain = radialFormDomain n R hn :=
  rfl

private lemma formSpace_norm_sq_radialDirichletClosedForm (n : ℕ) (R : ℝ) (hn : 1 ≤ n)
    (x : FormSpace (radialDirichletClosedForm n R hn)) :
    ‖x‖ ^ 2 = (sphereArea n)⁻¹ * ‖(radialValEquiv n R hn).symm x.val‖ ^ 2 := by
  let u := (radialValEquiv n R hn).symm x.val
  have hx : (x.val : Lp ℝ 2 (radialMeasure n R)) = radialValL n R hn u :=
    (radialValL_symm_radialValEquiv hn x.val).symm
  have hform : ‖x‖ ^ 2 =
      radialDirichletForm n R u u + ‖(x.val : Lp ℝ 2 (radialMeasure n R))‖ ^ 2 := by
    rw [FormSpace.norm_sq_eq_formNormSq, ClosedForm.formNormSq_def, RCLike.re_to_real,
      radialDirichletClosedForm_lowerBound, sub_zero, one_mul]
    rfl
  rw [hform, hx, norm_sq_radialH10_eq (hn := hn), ← mul_assoc,
    inv_mul_cancel₀ (sphereArea_pos hn).ne', one_mul]

/-- Continuous linear isomorphism `FormSpace (radialDirichletClosedForm n R hn) ≃L[ℝ] RadialH10 n R`
scaling the norm by `√|S^{n-1}|`. -/
def radialFormSpaceEquiv (n : ℕ) (R : ℝ) (hn : 1 ≤ n) :
    FormSpace (radialDirichletClosedForm n R hn) ≃L[ℝ] RadialH10 n R :=
  let hs_pos : 0 < sphereArea n := sphereArea_pos hn
  let fwd : FormSpace (radialDirichletClosedForm n R hn) →L[ℝ] RadialH10 n R :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ (radialValEquiv n R hn).symm x.val
        map_add' := fun _ _ ↦ map_add _ _ _
        map_smul' := fun _ _ ↦ map_smul _ _ _ }
      (Real.sqrt (sphereArea n))
      (fun x ↦ by
        refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
        change ‖(radialValEquiv n R hn).symm x.val‖ ^ 2 ≤
          (Real.sqrt (sphereArea n) * ‖x‖) ^ 2
        rw [mul_pow, Real.sq_sqrt hs_pos.le, formSpace_norm_sq_radialDirichletClosedForm,
          ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul])
  let inv : RadialH10 n R →L[ℝ] FormSpace (radialDirichletClosedForm n R hn) :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ ⟨radialValEquiv n R hn u⟩
        map_add' := fun u v ↦ FormSpace.ext (map_add _ u v)
        map_smul' := fun c u ↦ FormSpace.ext (map_smul _ c u) }
      (Real.sqrt (sphereArea n))⁻¹
      (fun u ↦ by
        refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
        change ‖(⟨radialValEquiv n R hn u⟩ : FormSpace (radialDirichletClosedForm n R hn))‖ ^ 2 ≤
          ((Real.sqrt (sphereArea n))⁻¹ * ‖u‖) ^ 2
        have hsym : (radialValEquiv n R hn).symm
            (⟨radialValEquiv n R hn u⟩ : FormSpace (radialDirichletClosedForm n R hn)).val = u :=
          radialValEquiv_symm_radialValL hn u
        rw [mul_pow, inv_pow, Real.sq_sqrt hs_pos.le,
          formSpace_norm_sq_radialDirichletClosedForm, hsym, inv_mul_eq_div, div_eq_inv_mul])
  { toLinearEquiv :=
      { toFun := fwd
        invFun := inv
        left_inv := fun x ↦ FormSpace.ext ((radialValEquiv n R hn).apply_symm_apply x.val)
        right_inv := fun u ↦ (radialValEquiv n R hn).symm_apply_apply u
        map_add' := fun _ _ ↦ map_add _ _ _
        map_smul' := fun _ _ ↦ map_smul _ _ _ }
    continuous_toFun := fwd.continuous
    continuous_invFun := inv.continuous }

/-- The inclusion `FormSpace.incl (radialDirichletClosedForm n R hn)` factors through
`radialValL n R hn`. -/
theorem incl_radialDirichletClosedForm_eq (n : ℕ) (R : ℝ) (hn : 1 ≤ n) :
    FormSpace.incl (radialDirichletClosedForm n R hn) =
      (radialValL n R hn).comp (radialFormSpaceEquiv n R hn :
        FormSpace (radialDirichletClosedForm n R hn) →L[ℝ] RadialH10 n R) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [FormSpace.incl_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  change (x.val : Lp ℝ 2 (radialMeasure n R)) =
    radialValL n R hn ((radialValEquiv n R hn).symm x.val)
  exact (radialValL_symm_radialValEquiv hn x.val).symm

/-- The form-space embedding `FormSpace.incl (radialDirichletClosedForm n R hn)` into `L²_w(0, R)`
is compact by Rellich--Kondrachov (`isCompactOperator_radialValL`). -/
theorem isCompactOperator_incl_radialDirichletClosedForm (n : ℕ) (R : ℝ) (hn : 1 ≤ n) :
    IsCompactOperator (FormSpace.incl (radialDirichletClosedForm n R hn)) := by
  rw [incl_radialDirichletClosedForm_eq n R hn]
  exact (isCompactOperator_radialValL n R hn).comp_clm _

private lemma symm_radialValEquiv_add {n : ℕ} {R : ℝ} (hn : 1 ≤ n)
    (x y : (radialDirichletClosedForm n R hn).domain) :
    (radialValEquiv n R hn).symm (x + y) =
      (radialValEquiv n R hn).symm x + (radialValEquiv n R hn).symm y :=
  (radialValEquiv n R hn).symm.map_add x y

private lemma symm_radialValEquiv_smul {n : ℕ} {R : ℝ} (hn : 1 ≤ n) (c : ℝ)
    (x : (radialDirichletClosedForm n R hn).domain) :
    (radialValEquiv n R hn).symm (c • x) = c • (radialValEquiv n R hn).symm x :=
  (radialValEquiv n R hn).symm.map_smul c x

/-- The potential bilinear form `v(x, y) = ∫₀ᴿ q(r) x(r) y(r) w(r) dr` on `radialFormDomain`. -/
@[expose] def radialPotentialBilin {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    (radialDirichletClosedForm n R (by omega)).domain →ₗ[ℝ]
      (radialDirichletClosedForm n R (by omega)).domain →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y ↦
        radialPotentialForm hn hR hp hpn q ((radialValEquiv n R (by omega)).symm x)
          ((radialValEquiv n R (by omega)).symm y)
      map_add' := fun y₁ y₂ ↦ by rw [symm_radialValEquiv_add, map_add]
      map_smul' := fun c y ↦ by
        rw [symm_radialValEquiv_smul, map_smul, RingHom.id_apply, smul_eq_mul] }
  map_add' x₁ x₂ := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [symm_radialValEquiv_add, map_add, add_apply]
  map_smul' c x := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    rw [symm_radialValEquiv_smul, map_smul, smul_apply, smul_eq_mul]

@[grind =]
theorem radialPotentialBilin_apply {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    (x y : (radialDirichletClosedForm n R (by omega)).domain) :
    radialPotentialBilin hn hR hp hpn q x y =
      radialPotentialForm hn hR hp hpn q ((radialValEquiv n R (by omega)).symm x)
        ((radialValEquiv n R (by omega)).symm y) := by
  rw [radialPotentialBilin]; rfl

/-- Symmetry of `radialPotentialBilin`. -/
theorem radialPotentialBilin_symm {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    (x y : (radialDirichletClosedForm n R (by omega)).domain) :
    radialPotentialBilin hn hR hp hpn q x y = radialPotentialBilin hn hR hp hpn q y x := by
  simp only [radialPotentialBilin_apply, radialPotentialForm_apply]
  exact integral_congr_ae (ae_of_all _ fun r ↦ by ring)

/-- Relative form bound `(ϑ = 1/2, ϰ = C_{1/2}(‖q‖))` of `radialPotentialBilin` with respect to
`radialDirichletClosedForm`. -/
theorem radialPotentialBilin_relBound {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    (x : (radialDirichletClosedForm n R (by omega)).domain) :
    |RCLike.re (radialPotentialBilin hn hR hp hpn q x x)| ≤
      (1 / 2 : ℝ) * RCLike.re ((radialDirichletClosedForm n R (by omega)).toFun x x) +
        radialFormBoundConst n R p (1 / 2) ‖q‖ * ‖(x : Lp ℝ 2 (radialMeasure n R))‖ ^ 2 := by
  let u := (radialValEquiv n R (by omega)).symm x
  have hx : (x : Lp ℝ 2 (radialMeasure n R)) = radialValL n R (by omega) u :=
    (radialValL_symm_radialValEquiv (by omega) x).symm
  have habs :
      |radialPotentialBilin hn hR hp hpn q x x| ≤
        ∫ r, |q r| * (radialValL n R (by omega) u r) ^ 2 ∂(radialMeasure n R) := by
    rw [radialPotentialBilin_apply, radialPotentialForm_apply]
    refine (abs_integral_le_integral_abs (f := fun r ↦ q r * (radialValL n R (by omega) u r *
      radialValL n R (by omega) u r))).trans_eq ?_
    exact integral_congr_ae (ae_of_all _ fun r ↦ by dsimp only; rw [← sq, abs_mul, abs_sq])
  simpa only [RCLike.re_to_real, hx, radialDirichletClosedForm_toFun_apply] using
    habs.trans (integral_abs_mul_radialValL_sq_le hn hR hp hpn one_half_pos q u)

/-- **KLMN closed radial Schrödinger form (`lem:form-bounded`)**: `a_q = a₀ + v_q` on
`radialFormDomain n R _`, closed and semi-bounded below by `-radialFormBoundConst n R p (1/2) ‖q‖`.
-/
@[expose] def radialFormClosedForm {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    ClosedForm.RealClosedForm (Lp ℝ 2 (radialMeasure n R)) :=
  have := fact_one_le_of_nat_div_two_lt hn hp hpn
  (radialDirichletClosedForm n R (by omega)).addRelBounded
    (radialPotentialBilin hn hR hp hpn q)
    (fun x y ↦ by simpa only [star_trivial] using radialPotentialBilin_symm hn hR hp hpn q x y)
    (by norm_num) (by norm_num)
    (radialFormBoundConst_nonneg hn hR hpn one_half_pos (norm_nonneg q))
    (radialPotentialBilin_relBound hn hR hp hpn q)

/-- Domain of `radialFormClosedForm` equals `radialFormDomain`. -/
@[simp, grind =]
theorem radialFormClosedForm_domain {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    (radialFormClosedForm hn hR hp hpn q).domain = radialFormDomain n R (by omega) :=
  rfl

/-- Lower bound of `radialFormClosedForm` equals `-radialFormBoundConst n R p (1 / 2) ‖q‖`. -/
@[simp, grind =]
theorem radialFormClosedForm_lowerBound {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    (radialFormClosedForm hn hR hp hpn q).lowerBound = -radialFormBoundConst n R p (1 / 2) ‖q‖ := by
  simp only [radialFormClosedForm, ClosedForm.addRelBounded_lowerBound,
    radialDirichletClosedForm_lowerBound, mul_zero, zero_sub]

/-- Evaluation of `radialFormClosedForm`'s bilinear form agrees with `radialForm`. -/
@[grind =]
theorem radialFormClosedForm_toFun_apply {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    (x y : (radialFormClosedForm hn hR hp hpn q).domain) :
    (radialFormClosedForm hn hR hp hpn q).toFun x y =
      radialForm hn hR hp hpn q ((radialValEquiv n R (by omega)).symm x)
        ((radialValEquiv n R (by omega)).symm y) := by
  rw [radialForm_apply, ← radialPotentialForm_apply hn hR hp hpn q]
  let x' : (radialDirichletClosedForm n R (by omega)).domain := x
  let y' : (radialDirichletClosedForm n R (by omega)).domain := y
  change (radialDirichletClosedForm n R (by omega)).toFun x' y' +
    radialPotentialBilin hn hR hp hpn q x' y' = _
  rw [radialDirichletClosedForm_toFun_apply, radialPotentialBilin_apply]

/-- Density of `radialFormClosedForm`'s domain in `L²_w(0, R)`. -/
theorem dense_radialFormClosedForm_domain {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    Dense ((radialFormClosedForm hn hR hp hpn q).domain : Set (Lp ℝ 2 (radialMeasure n R))) :=
  dense_radialFormDomain n R (by omega)

/-- **The unbounded self-adjoint radial Sturm--Liouville operator `A_q`** on `L²_w(0, R)`
associated via the KLMN First Representation Theorem (`ClosedForm.toLinearPMap`) with the
closed semi-bounded quadratic form `radialFormClosedForm`. -/
@[expose] def radialSLOp {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    Lp ℝ 2 (radialMeasure n R) →ₗ.[ℝ] Lp ℝ 2 (radialMeasure n R) :=
  (radialFormClosedForm hn hR hp hpn q).toLinearPMap
    (dense_radialFormClosedForm_domain hn hR hp hpn q)

/-- `radialSLOp` has dense domain in `L²_w(0, R)`. -/
theorem dense_radialSLOp_domain {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    Dense ((radialSLOp hn hR hp hpn q).domain : Set (Lp ℝ 2 (radialMeasure n R))) :=
  (radialFormClosedForm hn hR hp hpn q).dense_toLinearPMap_domain
    (dense_radialFormClosedForm_domain hn hR hp hpn q)

/-- `radialSLOp` is self-adjoint on `L²_w(0, R)`. -/
theorem isSelfAdjoint_radialSLOp {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    IsSelfAdjoint (radialSLOp hn hR hp hpn q) :=
  have := fact_one_le_of_nat_div_two_lt hn hp hpn
  (radialDirichletClosedForm n R (by omega)).isSelfAdjoint_addRelBounded
    (dense_radialFormClosedForm_domain hn hR hp hpn q) (radialPotentialBilin hn hR hp hpn q)
    (fun x y ↦ by simpa only [star_trivial] using radialPotentialBilin_symm hn hR hp hpn q x y)
    (by norm_num) (by norm_num)
    (radialFormBoundConst_nonneg hn hR hpn one_half_pos (norm_nonneg q))
    (radialPotentialBilin_relBound hn hR hp hpn q)

/-- `radialSLOp` has compact resolvent on `L²_w(0, R)`. -/
theorem hasCompactResolvent_radialSLOp {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    (radialSLOp hn hR hp hpn q).HasCompactResolvent :=
  have := fact_one_le_of_nat_div_two_lt hn hp hpn
  (radialDirichletClosedForm n R (by omega)).hasCompactResolvent_addRelBounded
    (dense_radialFormClosedForm_domain hn hR hp hpn q)
    (isCompactOperator_incl_radialDirichletClosedForm n R (by omega))
    (radialPotentialBilin hn hR hp hpn q)
    (fun x y ↦ by simpa only [star_trivial] using radialPotentialBilin_symm hn hR hp hpn q x y)
    (by norm_num) (by norm_num)
    (radialFormBoundConst_nonneg hn hR hpn one_half_pos (norm_nonneg q))
    (radialPotentialBilin_relBound hn hR hp hpn q)

/-- Lower semi-boundedness of `radialSLOp`:
`-radialFormBoundConst n R p (1/2) ‖q‖ * ‖u‖² ≤ ⟪radialSLOp u, u⟫_ℝ`. -/
theorem radialSLOp_lower_bound {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    (u : (radialSLOp hn hR hp hpn q).domain) :
    -radialFormBoundConst n R p (1 / 2) ‖q‖ * ‖(u : Lp ℝ 2 (radialMeasure n R))‖ ^ 2 ≤
      ⟪radialSLOp hn hR hp hpn q u, (u : Lp ℝ 2 (radialMeasure n R))⟫_ℝ := by
  simpa only [radialSLOp, radialFormClosedForm_lowerBound, RCLike.re_to_real] using
    (radialFormClosedForm hn hR hp hpn q).lowerBound_le_re_inner_toLinearPMap
      (dense_radialFormClosedForm_domain hn hR hp hpn q) u

/-- The domain of `radialSLOp` is contained in `radialFormDomain n R _`. -/
theorem radialSLOp_domain_le {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    (radialSLOp hn hR hp hpn q).domain ≤ radialFormDomain n R (by omega) :=
  (radialFormClosedForm hn hR hp hpn q).toLinearPMap_domain_le _

private lemma symm_radialValEquiv_closed_mk {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    (u : RadialH10 n R)
    (hx : radialValL n R (by omega) u ∈ (radialFormClosedForm hn hR hp hpn q).domain) :
    (radialValEquiv n R (by omega)).symm
      (⟨radialValL n R (by omega) u, hx⟩ : (radialFormClosedForm hn hR hp hpn q).domain) = u :=
  radialValEquiv_symm_radialValL (by omega) u

/-- Form representation identity `radialForm q u v = ⟪radialSLOp q u, radialValL v⟫_ℝ` for
`u ∈ dom(radialSLOp)` and `v ∈ RadialH10 n R`. -/
theorem radialForm_eq_inner_radialSLOp {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    (u : (radialSLOp hn hR hp hpn q).domain) (v : RadialH10 n R) :
    radialForm hn hR hp hpn q ((radialValEquiv n R (by omega)).symm
        ⟨(u : Lp ℝ 2 (radialMeasure n R)), radialSLOp_domain_le hn hR hp hpn q u.2⟩) v =
      ⟪radialSLOp hn hR hp hpn q u, radialValL n R (by omega) v⟫_ℝ := by
  let u₀ : ((radialFormClosedForm hn hR hp hpn q).toLinearPMap
      (dense_radialFormClosedForm_domain hn hR hp hpn q)).domain := u
  let yv : (radialFormClosedForm hn hR hp hpn q).domain := radialValEquiv n R (by omega) v
  have hrep := (radialFormClosedForm hn hR hp hpn q).toFun_eq_inner_toLinearPMap
    (dense_radialFormClosedForm_domain hn hR hp hpn q) u₀ yv
  rw [radialFormClosedForm_toFun_apply] at hrep
  have hsym : (radialValEquiv n R (by omega)).symm yv = v :=
    radialValEquiv_symm_radialValL (by omega) v
  have hcoe : (yv : Lp ℝ 2 (radialMeasure n R)) = radialValL n R (by omega) v := rfl
  have hop : (radialFormClosedForm hn hR hp hpn q).toLinearPMap
      (dense_radialFormClosedForm_domain hn hR hp hpn q) u₀ = radialSLOp hn hR hp hpn q u := rfl
  rw [hsym, hcoe, hop] at hrep
  exact hrep

/-- Characterization of `u ∈ RadialH10 n R` belonging to `(radialSLOp hn hR hp hpn q).domain` via
form boundedness. -/
theorem radialValL_mem_domain_radialSLOp_iff {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    (u : RadialH10 n R) :
    radialValL n R (by omega) u ∈ (radialSLOp hn hR hp hpn q).domain ↔
      ∃ f : Lp ℝ 2 (radialMeasure n R), ∀ v : RadialH10 n R,
        radialForm hn hR hp hpn q u v = ⟪f, radialValL n R (by omega) v⟫_ℝ := by
  rw [radialSLOp, ClosedForm.mem_toLinearPMap_domain_iff]
  constructor
  · rintro ⟨hx, f, hf⟩
    refine ⟨f, fun v ↦ ?_⟩
    let yv : (radialFormClosedForm hn hR hp hpn q).domain := radialValEquiv n R (by omega) v
    have hy := hf yv
    rw [radialFormClosedForm_toFun_apply, symm_radialValEquiv_closed_mk hn hR hp hpn q u hx] at hy
    have hsym : (radialValEquiv n R (by omega)).symm yv = v :=
      radialValEquiv_symm_radialValL (by omega) v
    have hcoe : (yv : Lp ℝ 2 (radialMeasure n R)) = radialValL n R (by omega) v := rfl
    rwa [hsym, hcoe] at hy
  · rintro ⟨f, hf⟩
    have hx : radialValL n R (by omega) u ∈ (radialFormClosedForm hn hR hp hpn q).domain :=
      ⟨u, rfl⟩
    refine ⟨hx, f, fun y ↦ ?_⟩
    rw [radialFormClosedForm_toFun_apply, symm_radialValEquiv_closed_mk hn hR hp hpn q u hx]
    have hy : (y : Lp ℝ 2 (radialMeasure n R)) =
        radialValL n R (by omega) ((radialValEquiv n R (by omega)).symm y) :=
      (radialValL_symm_radialValEquiv (by omega) y).symm
    rw [hy]
    exact hf ((radialValEquiv n R (by omega)).symm y)

/-- Any weak radial eigenfunction `u : RadialH10 n R` of `radialForm q` with eigenvalue `lam`
maps via `radialValL` into `dom(radialSLOp q)` with
`radialSLOp q (radialValL u) = lam • radialValL u`. -/
theorem mem_domain_radialSLOp_of_isWeakRadialEigenSol {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {q : Lp ℝ p (radialMeasure n R)}
    {lam : ℝ} {u : RadialH10 n R} (hu : IsWeakRadialEigenSol hn hR hp hpn q lam u) :
    radialValL n R (by omega) u ∈ (radialSLOp hn hR hp hpn q).domain :=
  (radialValL_mem_domain_radialSLOp_iff hn hR hp hpn q u).mpr
    ⟨lam • radialValL n R (by omega) u, fun v ↦ by
      rw [real_inner_smul_left]
      exact (isWeakRadialEigenSol_iff.mp hu) v⟩

/-- Action of `radialSLOp` on any weak radial eigenfunction:
`radialSLOp q (radialValL u) = lam • radialValL u`. -/
theorem radialSLOp_apply_of_isWeakRadialEigenSol {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {q : Lp ℝ p (radialMeasure n R)}
    {lam : ℝ} {u : RadialH10 n R} (hu : IsWeakRadialEigenSol hn hR hp hpn q lam u) :
    radialSLOp hn hR hp hpn q ⟨radialValL n R (by omega) u,
        mem_domain_radialSLOp_of_isWeakRadialEigenSol hn hR hp hpn hu⟩ =
      lam • radialValL n R (by omega) u := by
  let hmem : radialValL n R (by omega) u ∈ ((radialFormClosedForm hn hR hp hpn q).toLinearPMap
      (dense_radialFormClosedForm_domain hn hR hp hpn q)).domain :=
    mem_domain_radialSLOp_of_isWeakRadialEigenSol hn hR hp hpn hu
  change (radialFormClosedForm hn hR hp hpn q).toLinearPMap
    (dense_radialFormClosedForm_domain hn hR hp hpn q)
      ⟨radialValL n R (by omega) u, hmem⟩ = lam • radialValL n R (by omega) u
  refine (radialFormClosedForm hn hR hp hpn q).toLinearPMap_apply_eq
    (dense_radialFormClosedForm_domain hn hR hp hpn q) _ fun y ↦ ?_
  let v := (radialValEquiv n R (by omega)).symm y
  have heq := (isWeakRadialEigenSol_iff.mp hu) v
  have hy : (y : Lp ℝ 2 (radialMeasure n R)) = radialValL n R (by omega) v :=
    (radialValL_symm_radialValEquiv (by omega) y).symm
  rw [radialFormClosedForm_toFun_apply, symm_radialValEquiv_closed_mk hn hR hp hpn q u, hy,
    real_inner_smul_left]
  exact heq

/-- Converse: any eigenvector of `radialSLOp q` lifts to a weak radial eigenfunction
`u : RadialH10`. -/
theorem isWeakRadialEigenSol_of_mem_domain_radialSLOp {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {q : Lp ℝ p (radialMeasure n R)}
    {lam : ℝ} {y : Lp ℝ 2 (radialMeasure n R)}
    (hy : y ∈ (radialSLOp hn hR hp hpn q).domain)
    (heig : radialSLOp hn hR hp hpn q ⟨y, hy⟩ = lam • y) :
    IsWeakRadialEigenSol hn hR hp hpn q lam
      ((radialValEquiv n R (by omega)).symm ⟨y, radialSLOp_domain_le hn hR hp hpn q hy⟩) := by
  rw [isWeakRadialEigenSol_iff]
  intro v
  rw [radialForm_eq_inner_radialSLOp hn hR hp hpn q ⟨y, hy⟩ v, heig, real_inner_smul_left,
    radialValL_symm_radialValEquiv]

/-- Every canonical eigenfunction `E_m = radialEigFun q m` embeds into `(radialSLOp q).domain`. -/
theorem radialValL_radialEigFun_mem_domain_radialSLOp {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    (m : ℕ) :
    radialValL n R (by omega) (radialEigFun hn hR hp hpn q m) ∈
      (radialSLOp hn hR hp hpn q).domain :=
  mem_domain_radialSLOp_of_isWeakRadialEigenSol hn hR hp hpn
    (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q m)

/-- Exact eigenvector action `A_q E_m = λ_m(q) • E_m` of `radialSLOp` on the canonical eigenbasis.
-/
theorem radialSLOp_radialEigFun_eq {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ) :
    radialSLOp hn hR hp hpn q ⟨radialValL n R (by omega) (radialEigFun hn hR hp hpn q m),
        radialValL_radialEigFun_mem_domain_radialSLOp hn hR hp hpn q m⟩ =
      radialEigval hn hR hp hpn q m •
        radialValL n R (by omega) (radialEigFun hn hR hp hpn q m) :=
  radialSLOp_apply_of_isWeakRadialEigenSol hn hR hp hpn
    (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q m)

/-- **Resolvent identification**: for every `M` with `‖q‖ ≤ M` and every shift
`μ ≥ radialFormBoundConst n R p (1 / 2) M + 1 / 2`, `-μ` belongs to `(radialSLOp q).resolventSet`
and its unbounded resolvent coincides with `-radialResolventOp hn hR hp hpn hqM hμ`. -/
theorem radialSLOp_isResolventAt {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {M μ : ℝ}
    {q : Lp ℝ p (radialMeasure n R)} (hqM : ‖q‖ ≤ M)
    (hμ : radialFormBoundConst n R p (1 / 2) M + 1 / 2 ≤ μ) :
    (radialSLOp hn hR hp hpn q).IsResolventAt (-μ) (-radialResolventOp hn hR hp hpn hqM hμ) := by
  let S := radialResolventOp hn hR hp hpn hqM hμ
  let hcoerc := isCoercive_radialShiftedForm hn hR hp hpn hqM hμ
  let uMap : Lp ℝ 2 (radialMeasure n R) →L[ℝ] RadialH10 n R :=
    hcoerc.formSolutionMap (radialValL n R (by omega))
  have hS_def : ∀ f, S f = radialValL n R (by omega) (uMap f) := fun f ↦ by
    dsimp only [S, uMap]
    rw [radialResolventOp_def]
    exact hcoerc.formSolutionOperator_apply (radialValL n R (by omega)) f
  have hS_var : ∀ f (v : RadialH10 n R),
      radialForm hn hR hp hpn q (uMap f) v + μ * ⟪S f, radialValL n R (by omega) v⟫_ℝ =
        ⟪f, radialValL n R (by omega) v⟫_ℝ := fun f v ↦ by
    have hsol := hcoerc.apply_formSolutionMap (radialValL n R (by omega)) f v
    simpa only [uMap, radialShiftedForm_apply, hS_def f] using hsol
  have hS_dom : ∀ f, S f ∈ (radialSLOp hn hR hp hpn q).domain := fun f ↦ by
    rw [hS_def f, radialValL_mem_domain_radialSLOp_iff]
    refine ⟨f - μ • S f, fun v ↦ ?_⟩
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    exact eq_sub_of_add_eq (hS_var f v)
  have hS_apply : ∀ f,
      radialSLOp hn hR hp hpn q ⟨S f, hS_dom f⟩ = f - μ • S f := fun f ↦ by
    refine (radialFormClosedForm hn hR hp hpn q).toLinearPMap_apply_eq
      (dense_radialFormClosedForm_domain hn hR hp hpn q)
      ⟨S f, (hS_dom f : S f ∈ ((radialFormClosedForm hn hR hp hpn q).toLinearPMap
        (dense_radialFormClosedForm_domain hn hR hp hpn q)).domain)⟩ fun y ↦ ?_
    let v := (radialValEquiv n R (by omega)).symm y
    have hy : (y : Lp ℝ 2 (radialMeasure n R)) = radialValL n R (by omega) v :=
      (radialValL_symm_radialValEquiv (by omega) y).symm
    have hSf_mem : S f ∈ (radialFormClosedForm hn hR hp hpn q).domain :=
      (radialFormClosedForm hn hR hp hpn q).toLinearPMap_domain_le _ (hS_dom f)
    have hx : (radialValEquiv n R (by omega)).symm ⟨S f, hSf_mem⟩ = uMap f := by
      apply (radialValEquiv n R (by omega)).injective
      ext1
      calc ((radialValEquiv n R (by omega)
              ((radialValEquiv n R (by omega)).symm ⟨S f, hSf_mem⟩) :
            radialFormDomain n R (by omega)) : Lp ℝ 2 (radialMeasure n R))
          = S f := congrArg Subtype.val ((radialValEquiv n R (by omega)).apply_symm_apply _)
        _ = radialValL n R (by omega) (uMap f) := hS_def f
        _ = (radialValEquiv n R (by omega) (uMap f) : Lp ℝ 2 (radialMeasure n R)) := rfl
    rw [radialFormClosedForm_toFun_apply]
    change radialForm hn hR hp hpn q ((radialValEquiv n R (by omega)).symm ⟨S f, hSf_mem⟩) v =
      ⟪f - μ • S f, (y : Lp ℝ 2 (radialMeasure n R))⟫_ℝ
    rw [hx, hy, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    exact eq_sub_of_add_eq (hS_var f v)
  refine
    { mem_domain := fun f ↦ by
        rw [neg_apply]
        exact (radialSLOp hn hR hp hpn q).domain.neg_mem (hS_dom f)
      smul_sub_apply := fun f ↦ by
        have hneg : (⟨(-S) f, (radialSLOp hn hR hp hpn q).domain.neg_mem (hS_dom f)⟩ :
            (radialSLOp hn hR hp hpn q).domain) = -⟨S f, hS_dom f⟩ := Subtype.ext rfl
        rw [hneg, (radialSLOp hn hR hp hpn q).map_neg, neg_apply,
          neg_smul, smul_neg, neg_neg, sub_neg_eq_add, add_comm, hS_apply f, sub_add_cancel]
      apply_smul_sub := fun u ↦ by
        let f : Lp ℝ 2 (radialMeasure n R) := (-μ) • (u : Lp ℝ 2 (radialMeasure n R)) -
          radialSLOp hn hR hp hpn q u
        let uH : RadialH10 n R := (radialValEquiv n R (by omega)).symm
          ⟨(u : Lp ℝ 2 (radialMeasure n R)), radialSLOp_domain_le hn hR hp hpn q u.2⟩
        have hu_neg : -uH = uMap f := by
          refine hcoerc.eq_formSolutionMap (radialValL n R (by omega)) fun v ↦ ?_
          rw [radialShiftedForm_apply, map_neg, map_neg, neg_apply, inner_neg_left, mul_neg,
            radialForm_eq_inner_radialSLOp hn hR hp hpn q u v]
          dsimp only [f, uH]
          rw [radialValL_symm_radialValEquiv, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
          ring
        rw [neg_apply, hS_def f, ← hu_neg, map_neg, neg_neg,
          radialValL_symm_radialValEquiv] }

/-- `-μ ∈ (radialSLOp hn hR hp hpn q).resolventSet` and
`(radialSLOp hn hR hp hpn q).resolvent (-μ) = -radialResolventOp hn hR hp hpn hqM hμ`. -/
theorem radialSLOp_resolvent_eq {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {M μ : ℝ}
    {q : Lp ℝ p (radialMeasure n R)} (hqM : ‖q‖ ≤ M)
    (hμ : radialFormBoundConst n R p (1 / 2) M + 1 / 2 ≤ μ) :
    (-μ : ℝ) ∈ (radialSLOp hn hR hp hpn q).resolventSet ∧
      (radialSLOp hn hR hp hpn q).resolvent (-μ) = -radialResolventOp hn hR hp hpn hqM hμ :=
  ⟨(radialSLOp_isResolventAt hn hR hp hpn hqM hμ).mem_resolventSet,
    LinearPMap.resolvent_eq_of_isResolventAt (radialSLOp_isResolventAt hn hR hp hpn hqM hμ)⟩

/-- **KLMN self-adjointness and compact resolvent**:
for `n ≥ 2`, `R > 0`, `p > n/2` (`p ≠ ∞`), and `q ∈ L^p_w(0, R)`, `radialFormClosedForm`
realizes `radialForm q` as a closed lower-bounded quadratic form on `L²_w(0, R)`, and its
associated unbounded operator `radialSLOp q` is self-adjoint with compact resolvent, lower-bounded
by `-C_{1/2}(‖q‖)`, agreeing on shifted resolvents with `-radialResolventOp`. -/
theorem lem_form_bounded {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    (radialFormClosedForm hn hR hp hpn q).domain = radialFormDomain n R (by omega) ∧
    (radialFormClosedForm hn hR hp hpn q).lowerBound = -radialFormBoundConst n R p (1 / 2) ‖q‖ ∧
    IsSelfAdjoint (radialSLOp hn hR hp hpn q) ∧
    (radialSLOp hn hR hp hpn q).HasCompactResolvent ∧
    (∀ u : (radialSLOp hn hR hp hpn q).domain,
      -radialFormBoundConst n R p (1 / 2) ‖q‖ * ‖(u : Lp ℝ 2 (radialMeasure n R))‖ ^ 2 ≤
        ⟪radialSLOp hn hR hp hpn q u, (u : Lp ℝ 2 (radialMeasure n R))⟫_ℝ) ∧
    (∀ {M μ : ℝ} (hqM : ‖q‖ ≤ M) (hμ : radialFormBoundConst n R p (1 / 2) M + 1 / 2 ≤ μ),
      (-μ : ℝ) ∈ (radialSLOp hn hR hp hpn q).resolventSet ∧
      (radialSLOp hn hR hp hpn q).resolvent (-μ) = -radialResolventOp hn hR hp hpn hqM hμ) :=
  ⟨rfl, radialFormClosedForm_lowerBound hn hR hp hpn q,
    isSelfAdjoint_radialSLOp hn hR hp hpn q,
    hasCompactResolvent_radialSLOp hn hR hp hpn q,
    radialSLOp_lower_bound hn hR hp hpn q,
    fun hqM hμ ↦ radialSLOp_resolvent_eq hn hR hp hpn hqM hμ⟩

end RadialKLMN

end Papers.arxiv_2609_16481

end
