module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia, "Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching",
arXiv:2609.16481 (v2), https://arxiv.org/abs/2609.16481. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.CompactResolvent
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Closed Semi-Bounded Sesquilinear Forms, First Representation Theorem, and KLMN Theorem

This module formalizes the abstract Hilbert-space sesquilinear form theory supporting Section 2
of Zhibo Cheng, Yuchao He, Sunan Wang, and Yonghui Xia, *Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching*
(`arXiv:2609.16481v2`, `radial_inverse_nodal260916.tex`).

## Main declarations

* Forms and form Hilbert space: `ClosedForm`, `FormSpace`,
  `FormSpace.incl`, `ClosedForm.toContinuousBilin`,
  `ClosedForm.seqClosed`, `ClosedForm.ofSeqClosed`.
* First Representation Theorem and compact resolvent: `ClosedForm.resolventMap`,
  `ClosedForm.resolventOp`, `ClosedForm.toLinearPMap`,
  `ClosedForm.isSelfAdjoint_toLinearPMap`,
  `ClosedForm.eq_toLinearPMap_of_isSelfAdjoint`,
  `ClosedForm.spectrum_toLinearPMap_subset`,
  `ClosedForm.hasCompactResolvent_toLinearPMap`,
  `ClosedForm.exists_hilbertBasis_eigenvectors`.
* KLMN perturbation theorem: `ClosedForm.addRelBounded`,
  `ClosedForm.addRelBoundedEquiv`,
  `ClosedForm.isSelfAdjoint_addRelBounded`,
  `ClosedForm.hasCompactResolvent_addRelBounded`,
  `ClosedForm.klmn_add`.
* Real Hilbert space specialization: `RealClosedForm`,
  `ClosedForm.ofReal`, `ClosedForm.shiftedRealBilin`,
  `ClosedForm.resolventMap_real_eq_solutionOfFunctional`,
  `ClosedForm.klmn_add_real`.

## Source correspondence

* `radial_inverse_nodal260916.tex` (`arXiv:2609.16481v2`),
  Section 2:
  - KLMN theorem (lines 614--679): `ClosedForm.addRelBounded`,
    `ClosedForm.klmn_add`, `ClosedForm.klmn_add_real`.
  - `\label{lem:form-bounded}` (lines 681--738):
    `ClosedForm.isSelfAdjoint_toLinearPMap`,
    `ClosedForm.hasCompactResolvent_toLinearPMap`,
    `ClosedForm.hasCompactResolvent_addRelBounded`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace ComplexConjugate LinearPMap NNReal ENNReal

namespace Papers.arxiv_2609_16481

/-! ### Closed semi-bounded symmetric sesquilinear forms -/

/-- A closed, semi-bounded, symmetric sesquilinear form on a subspace `domain` of an inner product
space `H` over an `RCLike` field `𝕜` (covering both `ℝ` and `ℂ`).

In Mathlib's convention `⟪·, ·⟫_𝕜` is conjugate-linear in the first slot and linear in the second
slot, so `toFun : domain →ₗ⋆[𝕜] domain →ₗ[𝕜] 𝕜` matches `⟪A u, v⟫_𝕜` directly in both slots. -/
structure ClosedForm (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] where
  /-- The form domain `Q(a)`, a linear subspace of `H`. -/
  domain : Submodule 𝕜 H
  /-- The sesquilinear form `a : Q(a) →ₗ⋆[𝕜] Q(a) →ₗ[𝕜] 𝕜`. -/
  toFun : domain →ₗ⋆[𝕜] domain →ₗ[𝕜] 𝕜
  /-- Symmetry / Hermiticity: `a(u, v) = star (a(v, u))`. -/
  symm' : ∀ u v : domain, toFun u v = star (toFun v u)
  /-- Semi-boundedness lower bound `γ ∈ ℝ` satisfying `γ ‖u‖² ≤ Re a(u, u)`. -/
  lowerBound : ℝ
  /-- Semi-boundedness inequality `γ ‖u‖² ≤ Re a(u, u)` on `domain`. -/
  lowerBound_le' : ∀ u : domain, lowerBound * ‖(u : H)‖ ^ 2 ≤ RCLike.re (toFun u u)
  /-- Completeness of `domain` under the shifted form norm squared
  `‖u‖_a² = Re a(u, u) + (1 - γ) ‖u‖²`. -/
  complete' : ∀ u : ℕ → domain,
    (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      RCLike.re (toFun (u m - u n) (u m - u n)) +
        (1 - lowerBound) * ‖((u m - u n : domain) : H)‖ ^ 2 < ε) →
    ∃ v : domain, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      RCLike.re (toFun (u n - v) (u n - v)) +
        (1 - lowerBound) * ‖((u n - v : domain) : H)‖ ^ 2 < ε

namespace ClosedForm

section Basic

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Symmetry / Hermiticity of a closed form. -/
theorem symm (a : ClosedForm 𝕜 H) (u v : a.domain) : a.toFun u v = star (a.toFun v u) :=
  a.symm' u v

/-- The diagonal values of a symmetric sesquilinear form have zero imaginary part. -/
@[simp, grind =]
theorem im_self (a : ClosedForm 𝕜 H) (u : a.domain) : RCLike.im (a.toFun u u) = 0 :=
  RCLike.conj_eq_iff_im.mp (a.symm u u).symm

/-- The diagonal value `a(u, u)` equals the coercion of its real part. -/
theorem self_eq_re (a : ClosedForm 𝕜 H) (u : a.domain) :
    a.toFun u u = (RCLike.re (a.toFun u u) : 𝕜) :=
  (RCLike.conj_eq_iff_re.mp (a.symm u u).symm).symm

/-- Lower semi-boundedness of `a` on its form domain. -/
theorem lowerBound_le (a : ClosedForm 𝕜 H) (u : a.domain) :
    a.lowerBound * ‖(u : H)‖ ^ 2 ≤ RCLike.re (a.toFun u u) := a.lowerBound_le' u

/-- The squared form norm `‖u‖_a² = Re a(u, u) + (1 - γ) ‖u‖²` on `a.domain`. -/
def formNormSq (a : ClosedForm 𝕜 H) (u : a.domain) : ℝ :=
  RCLike.re (a.toFun u u) + (1 - a.lowerBound) * ‖(u : H)‖ ^ 2

/-- Unfolding formula for `ClosedForm.formNormSq`. -/
theorem formNormSq_def (a : ClosedForm 𝕜 H) (u : a.domain) :
    a.formNormSq u = RCLike.re (a.toFun u u) + (1 - a.lowerBound) * ‖(u : H)‖ ^ 2 := rfl

/-- The squared ambient Hilbert norm is bounded by `formNormSq`. -/
theorem norm_sq_le_formNormSq (a : ClosedForm 𝕜 H) (u : a.domain) :
    ‖(u : H)‖ ^ 2 ≤ a.formNormSq u := by rw [formNormSq_def]; linarith [a.lowerBound_le u]

/-- Nonnegativity of `formNormSq`. -/
theorem formNormSq_nonneg (a : ClosedForm 𝕜 H) (u : a.domain) : 0 ≤ a.formNormSq u :=
  (sq_nonneg _).trans (a.norm_sq_le_formNormSq u)

/-- The form norm `‖u‖_a = √(Re a(u, u) + (1 - γ) ‖u‖²)` on `a.domain`. -/
def formNorm (a : ClosedForm 𝕜 H) (u : a.domain) : ℝ := Real.sqrt (a.formNormSq u)

/-- Unfolding formula for `ClosedForm.formNorm`. -/
theorem formNorm_def (a : ClosedForm 𝕜 H) (u : a.domain) :
    a.formNorm u = Real.sqrt (a.formNormSq u) := rfl

/-- Nonnegativity of `formNorm`. -/
theorem formNorm_nonneg (a : ClosedForm 𝕜 H) (u : a.domain) : 0 ≤ a.formNorm u :=
  Real.sqrt_nonneg _

/-- Squaring `formNorm` recovers `formNormSq`. -/
@[simp, grind =]
theorem formNorm_sq (a : ClosedForm 𝕜 H) (u : a.domain) :
    a.formNorm u ^ 2 = a.formNormSq u := Real.sq_sqrt (a.formNormSq_nonneg u)

/-- The ambient Hilbert norm is bounded by the form norm. -/
theorem norm_le_formNorm (a : ClosedForm 𝕜 H) (u : a.domain) : ‖(u : H)‖ ≤ a.formNorm u := by
  have hsq : ‖(u : H)‖ ^ 2 ≤ a.formNorm u ^ 2 := a.formNorm_sq u ▸ a.norm_sq_le_formNormSq u
  nlinarith [norm_nonneg (u : H), a.formNorm_nonneg u]

end Basic

end ClosedForm

/-! ### The form Hilbert space `FormSpace a` -/

/-- Type wrapper equipping `a.domain` with the shifted inner product
`⟪u, v⟫_a = a(u, v) + (1 - γ) ⟪u, v⟫_H`, whose induced norm is `a.formNorm`. -/
@[ext]
structure FormSpace {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (a : ClosedForm 𝕜 H) where
  /-- The underlying vector in the form domain `a.domain`. -/
  val : a.domain

namespace FormSpace

section Instances

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {a : ClosedForm 𝕜 H}

instance instAddCommGroup : AddCommGroup (FormSpace a) where
  add u v := ⟨u.val + v.val⟩
  zero := ⟨0⟩
  neg u := ⟨-u.val⟩
  sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩
  zsmul n u := ⟨n • u.val⟩
  add_assoc _ _ _ := FormSpace.ext (add_assoc _ _ _)
  zero_add _ := FormSpace.ext (zero_add _)
  add_zero _ := FormSpace.ext (add_zero _)
  add_comm _ _ := FormSpace.ext (add_comm _ _)
  neg_add_cancel _ := FormSpace.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := FormSpace.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := FormSpace.ext (zero_nsmul _)
  nsmul_succ _ _ := FormSpace.ext (succ_nsmul _ _)
  zsmul_zero' _ := FormSpace.ext (zero_zsmul _)
  zsmul_succ' _ _ := FormSpace.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := FormSpace.ext (SubNegMonoid.zsmul_neg' _ _)

instance instModule : Module 𝕜 (FormSpace a) where
  smul c u := ⟨c • u.val⟩
  one_smul _ := FormSpace.ext (one_smul _ _)
  mul_smul _ _ _ := FormSpace.ext (mul_smul _ _ _)
  smul_zero _ := FormSpace.ext (smul_zero _)
  smul_add _ _ _ := FormSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := FormSpace.ext (add_smul _ _ _)
  zero_smul _ := FormSpace.ext (zero_smul _ _)

@[simp, grind =] theorem val_zero : (0 : FormSpace a).val = 0 := rfl
@[simp, grind =] theorem val_add (u v : FormSpace a) : (u + v).val = u.val + v.val := rfl
@[simp, grind =] theorem val_neg (u : FormSpace a) : (-u).val = -u.val := rfl
@[simp, grind =] theorem val_sub (u v : FormSpace a) : (u - v).val = u.val - v.val := rfl
@[simp, grind =] theorem val_smul (c : 𝕜) (u : FormSpace a) : (c • u).val = c • u.val := rfl

/-- The shifted inner product `a(u, v) + (1 - γ) ⟪u, v⟫_H` on `FormSpace a`. -/
def formInner (u v : FormSpace a) : 𝕜 :=
  a.toFun u.val v.val + ((1 - a.lowerBound : ℝ) : 𝕜) * ⟪(u.val : H), (v.val : H)⟫_𝕜

private theorem re_formInner_self (u : FormSpace a) :
    RCLike.re (formInner u u) = a.formNormSq u.val := by
  rw [formInner, ClosedForm.formNormSq_def, map_add, RCLike.re_ofReal_mul,
    ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)]

/-- The `InnerProductSpace.Core` structure inducing the norm and inner product on `FormSpace a`. -/
@[instance_reducible]
def formCore (a : ClosedForm 𝕜 H) : InnerProductSpace.Core 𝕜 (FormSpace a) where
  inner := formInner
  conj_inner_symm u v := by
    simp only [formInner, map_add, map_mul, RCLike.conj_ofReal, inner_conj_symm,
      ← RCLike.star_def, ← a.symm' u.val v.val]
  re_inner_nonneg u := by rw [re_formInner_self]; exact a.formNormSq_nonneg u.val
  add_left u v w := by
    simp only [formInner, val_add, map_add, LinearMap.add_apply, Submodule.coe_add,
      inner_add_left]; ring
  smul_left u v c := by
    simp only [formInner, val_smul, map_smulₛₗ, LinearMap.smul_apply, Submodule.coe_smul,
      inner_smul_left, smul_eq_mul]; ring
  definite u hu := by
    have hre : a.formNormSq u.val = 0 := by rw [← re_formInner_self, hu, map_zero]
    have hsq : ‖(u.val : H)‖ ^ 2 ≤ 0 := hre ▸ a.norm_sq_le_formNormSq u.val
    exact FormSpace.ext (Subtype.ext (norm_eq_zero.mp (le_antisymm
      (by nlinarith [norm_nonneg (u.val : H)]) (norm_nonneg _))))

instance instNormedAddCommGroup : NormedAddCommGroup (FormSpace a) :=
  (formCore a).toNormedAddCommGroup

instance instInnerProductSpace : InnerProductSpace 𝕜 (FormSpace a) :=
  let _ := formCore a
  { toInner := (formCore a).toInner
    norm_smul_le := (InnerProductSpace.Core.toNormedSpace (𝕜 := 𝕜)).norm_smul_le
    norm_sq_eq_re_inner u := by
      change (Real.sqrt (RCLike.re (formInner u u))) ^ 2 = RCLike.re (formInner u u)
      rw [re_formInner_self]; exact Real.sq_sqrt (a.formNormSq_nonneg u.val)
    conj_inner_symm := (formCore a).conj_inner_symm
    add_left := (formCore a).add_left
    smul_left := (formCore a).smul_left }

/-- Explicit formula for the inner product on `FormSpace a`. -/
@[simp, grind =]
theorem inner_def (u v : FormSpace a) :
    ⟪u, v⟫_𝕜 = a.toFun u.val v.val +
      ((1 - a.lowerBound : ℝ) : 𝕜) * ⟪(u.val : H), (v.val : H)⟫_𝕜 := rfl

/-- The norm on `FormSpace a` equals `a.formNorm`. -/
@[simp, grind =]
theorem norm_eq_formNorm (u : FormSpace a) : ‖u‖ = a.formNorm u.val := by
  change Real.sqrt (RCLike.re (formInner u u)) = Real.sqrt (a.formNormSq u.val)
  rw [re_formInner_self]

/-- The squared norm on `FormSpace a` equals `a.formNormSq`. -/
theorem norm_sq_eq_formNormSq (u : FormSpace a) : ‖u‖ ^ 2 = a.formNormSq u.val := by
  rw [norm_eq_formNorm, a.formNorm_sq]

/-- The ambient Hilbert norm is bounded by the `FormSpace` norm. -/
theorem norm_val_le (u : FormSpace a) : ‖(u.val : H)‖ ≤ ‖u‖ := by
  rw [norm_eq_formNorm]; exact a.norm_le_formNorm u.val

instance instCompleteSpace : CompleteSpace (FormSpace a) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hc : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      RCLike.re (a.toFun ((u m).val - (u n).val) ((u m).val - (u n).val)) +
        (1 - a.lowerBound) * ‖(((u m).val - (u n).val : a.domain) : H)‖ ^ 2 < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hsq : ‖u m - u n‖ ^ 2 < ε := ((sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr
      (by simpa [dist_eq_norm] using hN m hm n hn)).trans_eq (Real.sq_sqrt hε.le)
    simpa [norm_sq_eq_formNormSq, ClosedForm.formNormSq_def] using hsq
  obtain ⟨v, hv⟩ := a.complete' (fun n ↦ (u n).val) hc
  refine ⟨⟨v⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hv (ε ^ 2) (sq_pos_of_pos hε)
  exact ⟨N, fun n hn ↦ by
    rw [dist_eq_norm, norm_eq_formNorm, ClosedForm.formNorm_def]
    exact (Real.sqrt_lt' hε).mpr (hN n hn)⟩

/-- Continuous 1-Lipschitz inclusion `J : FormSpace a →L[𝕜] H`. -/
def incl (a : ClosedForm 𝕜 H) : FormSpace a →L[𝕜] H :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (u.val : H), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun u ↦ by simpa using u.norm_val_le)

/-- Evaluation of `FormSpace.incl`. -/
@[simp, grind =]
theorem incl_apply (u : FormSpace a) : incl a u = (u.val : H) := rfl

/-- `FormSpace.incl` is injective. -/
theorem incl_injective (a : ClosedForm 𝕜 H) : Function.Injective (incl a) :=
  fun _ _ h ↦ FormSpace.ext (Subtype.ext h)

/-- `‖FormSpace.incl a‖ ≤ 1`. -/
theorem norm_incl_le (a : ClosedForm 𝕜 H) : ‖incl a‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- If `a.domain` is dense in `H`, then `FormSpace.incl a` has dense range. -/
theorem denseRange_incl {a : ClosedForm 𝕜 H} (hdense : Dense (a.domain : Set H)) :
    DenseRange (incl a) := by
  have hrange : Set.range (incl a) = (a.domain : Set H) := by
    ext x; exact ⟨by rintro ⟨u, rfl⟩; exact u.val.2, fun hx ↦ ⟨⟨⟨x, hx⟩⟩, rfl⟩⟩
  rw [DenseRange, hrange]; exact hdense

end Instances

end FormSpace

namespace ClosedForm

section BoundedAndClosedness

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Every closed semi-bounded form is automatically continuous on `FormSpace a`, with operator
norm bound `1 + |1 - a.lowerBound|`. -/
def toContinuousBilin (a : ClosedForm 𝕜 H) : FormSpace a →L⋆[𝕜] FormSpace a →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ a.toFun u.val v.val
          map_add' := fun _ _ ↦ map_add (a.toFun u.val) _ _
          map_smul' := fun _ _ ↦ map_smul (a.toFun u.val) _ _ }
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp [smul_eq_mul] }
    (1 + |1 - a.lowerBound|) fun u v ↦ by
      have hid : a.toFun u.val v.val =
          ⟪u, v⟫_𝕜 - ((1 - a.lowerBound : ℝ) : 𝕜) * ⟪(u.val : H), (v.val : H)⟫_𝕜 := by
        rw [FormSpace.inner_def]; ring
      change ‖a.toFun u.val v.val‖ ≤ (1 + |1 - a.lowerBound|) * ‖u‖ * ‖v‖
      rw [hid]
      have h2 : ‖((1 - a.lowerBound : ℝ) : 𝕜) * ⟪(u.val : H), (v.val : H)⟫_𝕜‖ ≤
          |1 - a.lowerBound| * (‖u‖ * ‖v‖) := by
        rw [norm_mul, RCLike.norm_ofReal]
        exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
          (mul_le_mul u.norm_val_le v.norm_val_le (norm_nonneg _) (norm_nonneg _))) (abs_nonneg _)
      exact (norm_sub_le _ _).trans ((add_le_add (norm_inner_le_norm _ _) h2).trans_eq (by ring))

/-- Evaluation of `ClosedForm.toContinuousBilin`. -/
@[simp, grind =]
theorem toContinuousBilin_apply (a : ClosedForm 𝕜 H) (u v : FormSpace a) :
    a.toContinuousBilin u v = a.toFun u.val v.val := rfl

private lemma tendsto_norm_sq_diff {V : Type*} [SeminormedAddCommGroup V]
    {f : ℕ → V} {v : V} (hf : Tendsto f atTop (𝓝 v)) :
    Tendsto (fun p : ℕ × ℕ ↦ ‖f p.1 - f p.2‖ ^ 2) (atTop ×ˢ atTop) (𝓝 0) := by
  have h1 : Tendsto (fun p : ℕ × ℕ ↦ f p.1) (atTop ×ˢ atTop) (𝓝 v) := hf.comp tendsto_fst
  have h2 : Tendsto (fun p : ℕ × ℕ ↦ f p.2) (atTop ×ˢ atTop) (𝓝 v) := hf.comp tendsto_snd
  simpa only [sub_self, norm_zero, zero_pow two_ne_zero] using ((h1.sub h2).norm).pow 2

/-- Sequential closedness of a `ClosedForm`: if `u n ∈ a.domain` converges in `H` to `v` and
`Re a(u m - u n, u m - u n) → 0`, then `v ∈ a.domain`, `Re a(u n - v, u n - v) → 0`, and
`u n → v` in `FormSpace a`. -/
theorem seqClosed (a : ClosedForm 𝕜 H) {u : ℕ → a.domain} {v : H}
    (hv : Tendsto (fun n ↦ (u n : H)) atTop (𝓝 v))
    (hc : Tendsto (fun p : ℕ × ℕ ↦ RCLike.re (a.toFun (u p.1 - u p.2) (u p.1 - u p.2)))
      (atTop ×ˢ atTop) (𝓝 0)) :
    ∃ hv_mem : v ∈ a.domain,
      Tendsto (fun n ↦ RCLike.re (a.toFun (u n - ⟨v, hv_mem⟩) (u n - ⟨v, hv_mem⟩)))
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (⟨u n⟩ : FormSpace a)) atTop (𝓝 ⟨⟨v, hv_mem⟩⟩) := by
  have hdiffH : Tendsto (fun p : ℕ × ℕ ↦ ‖((u p.1 - u p.2 : a.domain) : H)‖ ^ 2)
      (atTop ×ˢ atTop) (𝓝 0) := by simp_rw [Submodule.coe_sub]; exact tendsto_norm_sq_diff hv
  have hc_form : CauchySeq (fun n ↦ (⟨u n⟩ : FormSpace a)) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have hsum : Tendsto (fun p : ℕ × ℕ ↦
        RCLike.re (a.toFun (u p.1 - u p.2) (u p.1 - u p.2)) +
          (1 - a.lowerBound) * ‖((u p.1 - u p.2 : a.domain) : H)‖ ^ 2)
        (atTop ×ˢ atTop) (𝓝 0) := by
      simpa only [add_zero, mul_zero] using hc.add (hdiffH.const_mul (1 - a.lowerBound))
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.mp
      (Metric.tendsto_nhds.mp hsum (ε ^ 2) (sq_pos_of_pos hε))
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hP
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hQ
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have hlt := hPQ (hN₁ m ((le_max_left _ _).trans hm)) (hN₂ n ((le_max_right _ _).trans hn))
    have hsq : ‖(⟨u m⟩ : FormSpace a) - ⟨u n⟩‖ ^ 2 < ε ^ 2 := by
      rw [FormSpace.norm_sq_eq_formNormSq, ClosedForm.formNormSq_def]
      exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hlt)
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by simpa [dist_eq_norm] using hsq)
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc_form
  have hwv : (w.val : H) = v :=
    tendsto_nhds_unique ((FormSpace.incl a).continuous.continuousAt.tendsto.comp hw) hv
  have hv_mem : v ∈ a.domain := hwv ▸ w.val.2
  have hw_eq : w = ⟨⟨v, hv_mem⟩⟩ := FormSpace.ext (Subtype.ext hwv)
  rw [hw_eq] at hw; refine ⟨hv_mem, ?_, hw⟩
  have hnorm_a : Tendsto (fun n ↦ ‖(⟨u n⟩ : FormSpace a) - ⟨⟨v, hv_mem⟩⟩‖ ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_pow two_ne_zero] using
      ((hw.sub_const ⟨⟨v, hv_mem⟩⟩).norm).pow 2
  have hnorm_H : Tendsto (fun n ↦ ‖((u n - ⟨v, hv_mem⟩ : a.domain) : H)‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [Submodule.coe_sub]
    simpa only [sub_self, norm_zero, zero_pow two_ne_zero] using ((hv.sub_const v).norm).pow 2
  have hsub := hnorm_a.sub (hnorm_H.const_mul (1 - a.lowerBound))
  simp only [mul_zero, sub_zero] at hsub
  refine hsub.congr fun n ↦ ?_
  rw [FormSpace.norm_sq_eq_formNormSq, ClosedForm.formNormSq_def]; exact add_sub_cancel_right _ _

/-- Construct a `ClosedForm` from sequential closedness on a complete ambient Hilbert space `H`. -/
def ofSeqClosed [CompleteSpace H] (domain : Submodule 𝕜 H)
    (toFun : domain →ₗ⋆[𝕜] domain →ₗ[𝕜] 𝕜)
    (symm' : ∀ u v : domain, toFun u v = star (toFun v u)) (lowerBound : ℝ)
    (lowerBound_le' : ∀ u : domain, lowerBound * ‖(u : H)‖ ^ 2 ≤ RCLike.re (toFun u u))
    (seqClosed' : ∀ (u : ℕ → domain) (v : H),
      Tendsto (fun n ↦ (u n : H)) atTop (𝓝 v) →
      Tendsto (fun p : ℕ × ℕ ↦ RCLike.re (toFun (u p.1 - u p.2) (u p.1 - u p.2)))
        (atTop ×ˢ atTop) (𝓝 0) →
      ∃ hv : v ∈ domain,
        Tendsto (fun n ↦ RCLike.re (toFun (u n - ⟨v, hv⟩) (u n - ⟨v, hv⟩))) atTop (𝓝 0)) :
    ClosedForm 𝕜 H where
  domain := domain; toFun := toFun; symm' := symm'
  lowerBound := lowerBound; lowerBound_le' := lowerBound_le'
  complete' u hu := by
    have hcH : CauchySeq (fun n ↦ (u n : H)) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N, hN⟩ := hu (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hsq : ‖((u m - u n : domain) : H)‖ ^ 2 < ε ^ 2 := by
        have hlt := hN m hm n hn; have hlb := lowerBound_le' (u m - u n); linarith
      rw [dist_eq_norm, ← Submodule.coe_sub]; exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcH
    have hdiffH : Tendsto (fun p : ℕ × ℕ ↦ ‖((u p.1 - u p.2 : domain) : H)‖ ^ 2)
        (atTop ×ˢ atTop) (𝓝 0) := by simp_rw [Submodule.coe_sub]; exact tendsto_norm_sq_diff hv
    have hs : Tendsto (fun p : ℕ × ℕ ↦
        RCLike.re (toFun (u p.1 - u p.2) (u p.1 - u p.2)) +
          (1 - lowerBound) * ‖((u p.1 - u p.2 : domain) : H)‖ ^ 2)
        (atTop ×ˢ atTop) (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨N, hN⟩ := hu ε hε
      refine Filter.eventually_prod_iff.mpr ⟨fun m ↦ N ≤ m, Filter.eventually_ge_atTop N,
        fun n ↦ N ≤ n, Filter.eventually_ge_atTop N, fun {m} hm {n} hn ↦ ?_⟩
      have hnn : 0 ≤ RCLike.re (toFun (u m - u n) (u m - u n)) +
          (1 - lowerBound) * ‖((u m - u n : domain) : H)‖ ^ 2 := by
        linarith [lowerBound_le' (u m - u n), sq_nonneg ‖((u m - u n : domain) : H)‖]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; exact hN m hm n hn
    have hc_re : Tendsto (fun p : ℕ × ℕ ↦ RCLike.re (toFun (u p.1 - u p.2) (u p.1 - u p.2)))
        (atTop ×ˢ atTop) (𝓝 0) := by
      simpa only [sub_zero, mul_zero, add_sub_cancel_right] using
        hs.sub (hdiffH.const_mul (1 - lowerBound))
    obtain ⟨hv_mem, hre_tend⟩ := seqClosed' u v hv hc_re
    refine ⟨⟨v, hv_mem⟩, fun ε hε ↦ ?_⟩
    have hH_tend : Tendsto (fun n ↦ ‖((u n - ⟨v, hv_mem⟩ : domain) : H)‖ ^ 2) atTop (𝓝 0) := by
      simp_rw [Submodule.coe_sub]
      simpa only [sub_self, norm_zero, zero_pow two_ne_zero] using ((hv.sub_const v).norm).pow 2
    have hsum : Tendsto (fun n ↦ RCLike.re (toFun (u n - ⟨v, hv_mem⟩) (u n - ⟨v, hv_mem⟩)) +
        (1 - lowerBound) * ‖((u n - ⟨v, hv_mem⟩ : domain) : H)‖ ^ 2) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using hre_tend.add (hH_tend.const_mul (1 - lowerBound))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hsum ε hε)
    exact ⟨N, fun n hn ↦ (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN n hn)⟩

end BoundedAndClosedness

/-! ### First Representation Theorem and compact resolvent corollaries -/

section FirstRepresentation

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Continuous linear map `H →L[𝕜] FormSpace a` sending `f` to the Riesz representative in
`FormSpace a` of `v ↦ ⟪f, (v : H)⟫_𝕜`, solving
`a(u, v) + (1 - γ) ⟪u, v⟫_H = ⟪f, v⟫_H` for all `v ∈ a.domain`. -/
def resolventMap (a : ClosedForm 𝕜 H) : H →L[𝕜] FormSpace a :=
  (InnerProductSpace.toDual 𝕜 (FormSpace a)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.toSesqForm (FormSpace.incl a))

/-- Bounded shifted resolvent `(A + (1 - γ) I)⁻¹ : H →L[𝕜] H` associated with `a`. -/
def resolventOp (a : ClosedForm 𝕜 H) : H →L[𝕜] H :=
  (FormSpace.incl a).comp a.resolventMap

/-- Defining inner-product identity of `ClosedForm.resolventMap` in `FormSpace a`. -/
theorem inner_resolventMap_eq (a : ClosedForm 𝕜 H) (f : H) (v : FormSpace a) :
    ⟪a.resolventMap f, v⟫_𝕜 = ⟪f, (v.val : H)⟫_𝕜 := by
  change ⟪(InnerProductSpace.toDual 𝕜 (FormSpace a)).symm
      ((ContinuousLinearMap.toSesqForm (FormSpace.incl a)) f), v⟫_𝕜 = _
  rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.toSesqForm_apply_coe,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, FormSpace.incl_apply]

/-- Evaluation of `ClosedForm.resolventOp`. -/
@[simp, grind =]
theorem resolventOp_apply (a : ClosedForm 𝕜 H) (f : H) :
    a.resolventOp f = ((a.resolventMap f).val : H) := rfl

/-- Every value `a.resolventOp f` lies in `a.domain`. -/
theorem resolventOp_mem_domain (a : ClosedForm 𝕜 H) (f : H) : a.resolventOp f ∈ a.domain :=
  (a.resolventMap f).val.2

/-- Shifted variational identity for `resolventMap`:
`a(resolventMap f, v) + (1 - γ) ⟪resolventOp f, v⟫_H = ⟪f, v⟫_H`. -/
theorem toFun_resolventMap_add_inner (a : ClosedForm 𝕜 H) (f : H) (v : a.domain) :
    a.toFun (a.resolventMap f).val v +
        ((1 - a.lowerBound : ℝ) : 𝕜) * ⟪a.resolventOp f, (v : H)⟫_𝕜 =
      ⟪f, (v : H)⟫_𝕜 := by
  simpa only [FormSpace.inner_def, resolventOp_apply] using a.inner_resolventMap_eq f ⟨v⟩

/-- Form-pairing representation for `resolventMap`:
`a(resolventMap f, v) = ⟪f - (1 - γ) • resolventOp f, v⟫_H`. -/
theorem toFun_resolventMap_eq (a : ClosedForm 𝕜 H) (f : H) (v : a.domain) :
    a.toFun (a.resolventMap f).val v =
      ⟪f - ((1 - a.lowerBound : ℝ) : 𝕜) • a.resolventOp f, (v : H)⟫_𝕜 := by
  rw [inner_sub_left, inner_smul_left, RCLike.conj_ofReal]
  exact eq_sub_of_add_eq (a.toFun_resolventMap_add_inner f v)

/-- Uniqueness characterization of `resolventMap f`. -/
theorem eq_resolventMap (a : ClosedForm 𝕜 H) {f : H} {u : FormSpace a}
    (hu : ∀ v : a.domain,
      a.toFun u.val v + ((1 - a.lowerBound : ℝ) : 𝕜) * ⟪(u.val : H), (v : H)⟫_𝕜 =
        ⟪f, (v : H)⟫_𝕜) :
    u = a.resolventMap f := by
  refine ext_inner_right 𝕜 fun v ↦ ?_
  rw [a.inner_resolventMap_eq, FormSpace.inner_def]; exact hu v.val

/-- Operator norm bound `‖a.resolventMap‖ ≤ 1`. -/
theorem norm_resolventMap_le (a : ClosedForm 𝕜 H) : ‖a.resolventMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  have hsq : ‖a.resolventMap f‖ ^ 2 ≤ ‖f‖ * ‖a.resolventMap f‖ := calc
    ‖a.resolventMap f‖ ^ 2 = RCLike.re ⟪a.resolventMap f, a.resolventMap f⟫_𝕜 :=
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜) _
    _ = RCLike.re ⟪f, ((a.resolventMap f).val : H)⟫_𝕜 := by rw [a.inner_resolventMap_eq]
    _ ≤ ‖f‖ * ‖a.resolventMap f‖ := (RCLike.re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (a.resolventMap f).norm_val_le
        (norm_nonneg f)))
  rcases eq_or_lt_of_le (norm_nonneg (a.resolventMap f)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg f
  · exact le_of_mul_le_mul_right (by nlinarith) hpos

/-- Operator norm bound `‖a.resolventOp‖ ≤ 1`. -/
theorem norm_resolventOp_le (a : ClosedForm 𝕜 H) : ‖a.resolventOp‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
    simpa only [one_mul] using mul_le_mul (FormSpace.norm_incl_le a) a.norm_resolventMap_le
      (norm_nonneg _) zero_le_one)

/-- `a.resolventOp` is symmetric on `H`. -/
theorem isSymmetric_resolventOp (a : ClosedForm 𝕜 H) :
    (a.resolventOp : H →ₗ[𝕜] H).IsSymmetric := fun f g ↦ by
  simp only [ContinuousLinearMap.coe_coe, resolventOp_apply]
  calc
    ⟪((a.resolventMap f).val : H), g⟫_𝕜
        = starRingEnd 𝕜 ⟪g, ((a.resolventMap f).val : H)⟫_𝕜 := (inner_conj_symm _ _).symm
    _ = starRingEnd 𝕜 ⟪a.resolventMap g, a.resolventMap f⟫_𝕜 := by rw [a.inner_resolventMap_eq]
    _ = ⟪a.resolventMap f, a.resolventMap g⟫_𝕜 := inner_conj_symm _ _
    _ = ⟪f, ((a.resolventMap g).val : H)⟫_𝕜 := a.inner_resolventMap_eq f (a.resolventMap g)

/-- `a.resolventOp` has nonnegative quadratic form on `H`. -/
theorem re_inner_resolventOp_nonneg (a : ClosedForm 𝕜 H) (f : H) :
    0 ≤ RCLike.re ⟪a.resolventOp f, f⟫_𝕜 := by
  rw [resolventOp_apply, ← inner_conj_symm, RCLike.conj_re, ← a.inner_resolventMap_eq,
    ← InnerProductSpace.norm_sq_eq_re_inner]
  exact sq_nonneg _

/-- Domain of the unbounded self-adjoint operator associated with `a`:
`u ∈ dom(A)` iff `u ∈ a.domain` and `∃ f : H, ∀ v ∈ a.domain, a(u, v) = ⟪f, v⟫_𝕜`. -/
def domainOp (a : ClosedForm 𝕜 H) : Submodule 𝕜 H where
  carrier := { u : H | ∃ hu : u ∈ a.domain, ∃ f : H,
    ∀ v : a.domain, a.toFun ⟨u, hu⟩ v = ⟪f, (v : H)⟫_𝕜 }
  zero_mem' := ⟨a.domain.zero_mem, 0, fun v ↦ by change a.toFun 0 v = ⟪(0 : H), (v : H)⟫_𝕜; simp⟩
  add_mem' := by
    rintro u₁ u₂ ⟨hu₁, f₁, hf₁⟩ ⟨hu₂, f₂, hf₂⟩
    exact ⟨a.domain.add_mem hu₁ hu₂, f₁ + f₂, fun v ↦ by
      have hadd : (⟨u₁ + u₂, a.domain.add_mem hu₁ hu₂⟩ : a.domain) = ⟨u₁, hu₁⟩ + ⟨u₂, hu₂⟩ := rfl
      rw [hadd, map_add, LinearMap.add_apply, hf₁ v, hf₂ v, inner_add_left]⟩
  smul_mem' := by
    rintro c u ⟨hu, f, hf⟩
    exact ⟨a.domain.smul_mem c hu, c • f, fun v ↦ by
      have hsmul : (⟨c • u, a.domain.smul_mem c hu⟩ : a.domain) = c • ⟨u, hu⟩ := rfl
      rw [hsmul, map_smulₛₗ, LinearMap.smul_apply, hf v, inner_smul_left, smul_eq_mul]⟩

/-- The unbounded operator `A : H →ₗ.[𝕜] H` associated with a densely defined closed form `a`
by the First Representation Theorem, characterized by `a(u, v) = ⟪A u, v⟫_𝕜` for all
`u ∈ dom(A)` and `v ∈ dom(a)`. -/
def toLinearPMap (a : ClosedForm 𝕜 H) (hdense : Dense (a.domain : Set H)) : H →ₗ.[𝕜] H where
  domain := a.domainOp
  toFun :=
    { toFun := fun u ↦ Classical.choose (Classical.choose_spec u.2)
      map_add' := fun u₁ u₂ ↦ hdense.eq_of_inner_left 𝕜 fun v hv ↦ by
        have hmk : (⟨((u₁ + u₂ : a.domainOp) : H), Classical.choose (u₁ + u₂).2⟩ : a.domain) =
            ⟨u₁.1, Classical.choose u₁.2⟩ + ⟨u₂.1, Classical.choose u₂.2⟩ :=
          Subtype.ext (Submodule.coe_add u₁ u₂)
        rw [← Classical.choose_spec (Classical.choose_spec (u₁ + u₂).2) ⟨v, hv⟩, hmk, map_add,
          LinearMap.add_apply, Classical.choose_spec (Classical.choose_spec u₁.2) ⟨v, hv⟩,
          Classical.choose_spec (Classical.choose_spec u₂.2) ⟨v, hv⟩, inner_add_left]
      map_smul' := fun c u ↦ hdense.eq_of_inner_left 𝕜 fun v hv ↦ by
        have hmk : (⟨((c • u : a.domainOp) : H), Classical.choose (c • u).2⟩ : a.domain) =
            c • ⟨u.1, Classical.choose u.2⟩ := Subtype.ext (Submodule.coe_smul c u)
        rw [← Classical.choose_spec (Classical.choose_spec (c • u).2) ⟨v, hv⟩, RingHom.id_apply,
          hmk, map_smulₛₗ, LinearMap.smul_apply,
          Classical.choose_spec (Classical.choose_spec u.2) ⟨v, hv⟩, inner_smul_left,
          smul_eq_mul] }

/-- Membership characterization for `(a.toLinearPMap hdense).domain`. -/
theorem mem_toLinearPMap_domain_iff (a : ClosedForm 𝕜 H) (hdense : Dense (a.domain : Set H))
    (u : H) :
    u ∈ (a.toLinearPMap hdense).domain ↔
      ∃ hu : u ∈ a.domain, ∃ f : H, ∀ v : a.domain, a.toFun ⟨u, hu⟩ v = ⟪f, (v : H)⟫_𝕜 := Iff.rfl

/-- The operator domain is contained in the form domain: `dom(A) ≤ dom(a)`. -/
theorem toLinearPMap_domain_le (a : ClosedForm 𝕜 H) (hdense : Dense (a.domain : Set H)) :
    (a.toLinearPMap hdense).domain ≤ a.domain := fun _ hu ↦ Classical.choose hu

/-- Defining representation identity: `a(u, v) = ⟪A u, v⟫_𝕜` for `u ∈ dom(A)` and `v ∈ dom(a)`. -/
theorem toFun_eq_inner_toLinearPMap (a : ClosedForm 𝕜 H) (hdense : Dense (a.domain : Set H))
    (u : (a.toLinearPMap hdense).domain) (v : a.domain) :
    a.toFun ⟨(u : H), a.toLinearPMap_domain_le hdense u.2⟩ v =
      ⟪a.toLinearPMap hdense u, (v : H)⟫_𝕜 :=
  Classical.choose_spec (Classical.choose_spec u.2) v

/-- Uniqueness of `a.toLinearPMap hdense` from its form pairing on `a.domain`. -/
theorem toLinearPMap_apply_eq (a : ClosedForm 𝕜 H) (hdense : Dense (a.domain : Set H))
    (u : (a.toLinearPMap hdense).domain) {f : H}
    (hf : ∀ v : a.domain,
      a.toFun ⟨(u : H), a.toLinearPMap_domain_le hdense u.2⟩ v = ⟪f, (v : H)⟫_𝕜) :
    a.toLinearPMap hdense u = f :=
  hdense.eq_of_inner_left 𝕜 fun v hv ↦
    (a.toFun_eq_inner_toLinearPMap hdense u ⟨v, hv⟩).symm.trans (hf ⟨v, hv⟩)

/-- Quadratic form identity on the operator domain: `⟪A u, u⟫_𝕜 = a(u, u)`. -/
theorem inner_toLinearPMap_self_eq (a : ClosedForm 𝕜 H) (hdense : Dense (a.domain : Set H))
    (u : (a.toLinearPMap hdense).domain) :
    ⟪a.toLinearPMap hdense u, (u : H)⟫_𝕜 =
      a.toFun ⟨(u : H), a.toLinearPMap_domain_le hdense u.2⟩
        ⟨(u : H), a.toLinearPMap_domain_le hdense u.2⟩ :=
  (a.toFun_eq_inner_toLinearPMap hdense u ⟨(u : H), a.toLinearPMap_domain_le hdense u.2⟩).symm

/-- `a.toLinearPMap hdense` is formally self-adjoint (symmetric). -/
theorem isFormalAdjoint_toLinearPMap (a : ClosedForm 𝕜 H) (hdense : Dense (a.domain : Set H)) :
    (a.toLinearPMap hdense).IsFormalAdjoint (a.toLinearPMap hdense) := fun u v ↦ by
  let u' : a.domain := ⟨(u : H), a.toLinearPMap_domain_le hdense u.2⟩
  let v' : a.domain := ⟨(v : H), a.toLinearPMap_domain_le hdense v.2⟩
  calc
    ⟪a.toLinearPMap hdense u, (v : H)⟫_𝕜 = a.toFun u' v' :=
      (a.toFun_eq_inner_toLinearPMap hdense u v').symm
    _ = star (a.toFun v' u') := a.symm u' v'
    _ = star ⟪a.toLinearPMap hdense v, (u : H)⟫_𝕜 := by
        rw [a.toFun_eq_inner_toLinearPMap hdense v u']
    _ = ⟪(u : H), a.toLinearPMap hdense v⟫_𝕜 := inner_conj_symm _ _

/-- Lower semi-boundedness of `a.toLinearPMap hdense`:
`a.lowerBound * ‖u‖² ≤ Re ⟪A u, u⟫_𝕜` for all `u ∈ dom(A)`. -/
theorem lowerBound_le_re_inner_toLinearPMap (a : ClosedForm 𝕜 H) (hdense : Dense (a.domain : Set H))
    (u : (a.toLinearPMap hdense).domain) :
    a.lowerBound * ‖(u : H)‖ ^ 2 ≤ RCLike.re ⟪a.toLinearPMap hdense u, (u : H)⟫_𝕜 := by
  rw [a.inner_toLinearPMap_self_eq hdense u]
  exact a.lowerBound_le ⟨(u : H), a.toLinearPMap_domain_le hdense u.2⟩

/-- Symmetric version of the lower bound: `a.lowerBound * ‖u‖² ≤ Re ⟪u, A u⟫_𝕜`. -/
theorem lowerBound_le_re_inner_self_toLinearPMap (a : ClosedForm 𝕜 H)
    (hdense : Dense (a.domain : Set H)) (u : (a.toLinearPMap hdense).domain) :
    a.lowerBound * ‖(u : H)‖ ^ 2 ≤ RCLike.re ⟪(u : H), a.toLinearPMap hdense u⟫_𝕜 := by
  rw [← inner_conj_symm, RCLike.conj_re]
  exact a.lowerBound_le_re_inner_toLinearPMap hdense u

/-- Every value `a.resolventOp f` lies in `(a.toLinearPMap hdense).domain`. -/
theorem resolventOp_mem_toLinearPMap_domain (a : ClosedForm 𝕜 H) (hdense : Dense (a.domain : Set H))
    (f : H) : a.resolventOp f ∈ (a.toLinearPMap hdense).domain :=
  ⟨a.resolventOp_mem_domain f, f - ((1 - a.lowerBound : ℝ) : 𝕜) • a.resolventOp f,
    a.toFun_resolventMap_eq f⟩

/-- Action of `a.toLinearPMap hdense` on `a.resolventOp f`: `A (S f) + (1 - γ) • S f = f`. -/
theorem toLinearPMap_resolventOp_add_smul (a : ClosedForm 𝕜 H) (hdense : Dense (a.domain : Set H))
    (f : H) :
    a.toLinearPMap hdense ⟨a.resolventOp f, a.resolventOp_mem_toLinearPMap_domain hdense f⟩ +
        ((1 - a.lowerBound : ℝ) : 𝕜) • a.resolventOp f = f := by
  rw [a.toLinearPMap_apply_eq hdense
    ⟨a.resolventOp f, a.resolventOp_mem_toLinearPMap_domain hdense f⟩ (a.toFun_resolventMap_eq f),
    sub_add_cancel]

/-- `-a.resolventOp` is the continuous two-sided resolvent of `a.toLinearPMap hdense` at
the real point `γ - 1`. -/
theorem isResolventAt_toLinearPMap (a : ClosedForm 𝕜 H) (hdense : Dense (a.domain : Set H)) :
    LinearPMap.IsResolventAt (a.toLinearPMap hdense) (((a.lowerBound - 1 : ℝ) : 𝕜))
      (-a.resolventOp) where
  mem_domain f := by
    rw [neg_apply]
    exact (a.toLinearPMap hdense).domain.neg_mem (a.resolventOp_mem_toLinearPMap_domain hdense f)
  smul_sub_apply f := by
    have hneg : (⟨(-a.resolventOp) f, (a.toLinearPMap hdense).domain.neg_mem
        (a.resolventOp_mem_toLinearPMap_domain hdense f)⟩ : (a.toLinearPMap hdense).domain) =
        -⟨a.resolventOp f, a.resolventOp_mem_toLinearPMap_domain hdense f⟩ := Subtype.ext rfl
    have hcoef : ((a.lowerBound - 1 : ℝ) : 𝕜) = -((1 - a.lowerBound : ℝ) : 𝕜) := by
      rw [← map_neg, neg_sub]
    rw [hneg, (a.toLinearPMap hdense).map_neg, neg_apply, hcoef, neg_smul, smul_neg, neg_neg,
      sub_neg_eq_add, add_comm]
    exact a.toLinearPMap_resolventOp_add_smul hdense f
  apply_smul_sub u := by
    have hcoef : ((a.lowerBound - 1 : ℝ) : 𝕜) = -((1 - a.lowerBound : ℝ) : 𝕜) := by
      rw [← map_neg, neg_sub]
    have hu_eq : ⟨u.1, a.toLinearPMap_domain_le hdense u.2⟩ =
        a.resolventMap (a.toLinearPMap hdense u + ((1 - a.lowerBound : ℝ) : 𝕜) • (u : H)) :=
      a.eq_resolventMap fun v ↦ by
        rw [a.toFun_eq_inner_toLinearPMap hdense u v, inner_add_left, inner_smul_left,
          RCLike.conj_ofReal]
    rw [neg_apply, hcoef, neg_smul, ← neg_add', map_neg, neg_neg, add_comm, resolventOp_apply,
      ← hu_eq]

/-- The resolvent of `a.toLinearPMap hdense` at `γ - 1` equals `-a.resolventOp`. -/
theorem resolvent_toLinearPMap_shift (a : ClosedForm 𝕜 H) (hdense : Dense (a.domain : Set H)) :
    (a.toLinearPMap hdense).resolvent (((a.lowerBound - 1 : ℝ) : 𝕜)) = -a.resolventOp :=
  LinearPMap.resolvent_eq_of_isResolventAt (a.isResolventAt_toLinearPMap hdense)

/-- **Density of the operator domain in `FormSpace a`** (form-core property). -/
theorem dense_toLinearPMap_domain_formSpace (a : ClosedForm 𝕜 H)
    (hdense : Dense (a.domain : Set H)) :
    Dense { u : FormSpace a | (u.val : H) ∈ (a.toLinearPMap hdense).domain } := by
  let M : Submodule 𝕜 (FormSpace a) :=
    { carrier := { u : FormSpace a | (u.val : H) ∈ (a.toLinearPMap hdense).domain }
      zero_mem' := (a.toLinearPMap hdense).domain.zero_mem
      add_mem' := fun hu hv ↦ (a.toLinearPMap hdense).domain.add_mem hu hv
      smul_mem' := fun c _ hu ↦ (a.toLinearPMap hdense).domain.smul_mem c hu }
  change Dense (M : Set (FormSpace a))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro w hw
  have h0 : ⟪a.resolventMap (w.val : H), w⟫_𝕜 = 0 :=
    (Submodule.mem_orthogonal M w).mp hw _ (a.resolventOp_mem_toLinearPMap_domain hdense _)
  rw [a.inner_resolventMap_eq, inner_self_eq_zero] at h0
  exact FormSpace.ext (Subtype.ext h0)

/-- Every operator `B` with domain in `a.domain` satisfying `a(u, v) = ⟪B u, v⟫_𝕜` is a
restriction of `a.toLinearPMap hdense`. -/
theorem le_toLinearPMap_of_forall_toFun_eq (a : ClosedForm 𝕜 H) (hdense : Dense (a.domain : Set H))
    {B : H →ₗ.[𝕜] H} (hdom : B.domain ≤ a.domain)
    (hrep : ∀ (u : B.domain) (v : a.domain), a.toFun ⟨(u : H), hdom u.2⟩ v = ⟪B u, (v : H)⟫_𝕜) :
    B ≤ a.toLinearPMap hdense := by
  refine ⟨fun x hx ↦ ⟨hdom hx, B ⟨x, hx⟩, hrep ⟨x, hx⟩⟩, fun {x y} hxy ↦ ?_⟩
  refine (a.toLinearPMap_apply_eq hdense y fun v ↦ ?_).symm
  rw [(Subtype.ext hxy.symm : (⟨(y : H), a.toLinearPMap_domain_le hdense y.2⟩ : a.domain) =
    ⟨(x : H), hdom x.2⟩)]
  exact hrep x v

/-- **Compact resolvent corollary**: if the embedding `FormSpace.incl a : FormSpace a →L[𝕜] H` is
compact, then `a.toLinearPMap hdense` has compact resolvent. -/
theorem hasCompactResolvent_toLinearPMap (a : ClosedForm 𝕜 H) (hdense : Dense (a.domain : Set H))
    (hcomp : IsCompactOperator (FormSpace.incl a)) :
    (a.toLinearPMap hdense).HasCompactResolvent := by
  have hres := a.isResolventAt_toLinearPMap hdense
  refine LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent hres.mem_resolventSet ?_
  rw [LinearPMap.resolvent_eq_of_isResolventAt hres, FunLike.coe_neg]
  exact (hcomp.comp_clm a.resolventMap).neg

private lemma mul_norm_le_norm_smul_sub_toLinearPMap (a : ClosedForm 𝕜 H)
    (hdense : Dense (a.domain : Set H)) (μ : ℝ) (u : (a.toLinearPMap hdense).domain) :
    (a.lowerBound - μ) * ‖(u : H)‖ ≤ ‖(μ : 𝕜) • (u : H) - a.toLinearPMap hdense u‖ := by
  have h1 : (a.lowerBound - μ) * ‖(u : H)‖ ^ 2 ≤
      RCLike.re ⟪(u : H), a.toLinearPMap hdense u - (μ : 𝕜) • (u : H)⟫_𝕜 := by
    rw [inner_sub_right, inner_smul_right, map_sub, RCLike.re_ofReal_mul,
      ← InnerProductSpace.norm_sq_eq_re_inner]
    linarith [a.lowerBound_le_re_inner_self_toLinearPMap hdense u]
  have h2 : RCLike.re ⟪(u : H), a.toLinearPMap hdense u - (μ : 𝕜) • (u : H)⟫_𝕜 ≤
      ‖(u : H)‖ * ‖(μ : 𝕜) • (u : H) - a.toLinearPMap hdense u‖ := by
    rw [norm_sub_rev]; exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  rcases eq_or_lt_of_le (norm_nonneg (u : H)) with h0 | hpos
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by nlinarith) hpos

section CompleteAmbient

variable [CompleteSpace H]

/-- `a.resolventOp` is a bounded self-adjoint operator on `H`. -/
theorem isSelfAdjoint_resolventOp (a : ClosedForm 𝕜 H) : IsSelfAdjoint a.resolventOp :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr a.isSymmetric_resolventOp

/-- **Density of the operator domain in `H`**: `dom(A)` is dense in `H`. -/
theorem dense_toLinearPMap_domain (a : ClosedForm 𝕜 H) (hdense : Dense (a.domain : Set H)) :
    Dense ((a.toLinearPMap hdense).domain : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  let x : (a.toLinearPMap hdense).domain :=
    ⟨a.resolventOp y, a.resolventOp_mem_toLinearPMap_domain hdense y⟩
  let u : (a.toLinearPMap hdense).domain :=
    ⟨a.resolventOp (x : H), a.resolventOp_mem_toLinearPMap_domain hdense (x : H)⟩
  have hx_eq := a.toLinearPMap_resolventOp_add_smul hdense y
  have hu_eq := a.toLinearPMap_resolventOp_add_smul hdense (x : H)
  have hxx : ⟪(x : H), (x : H)⟫_𝕜 = 0 := calc
    ⟪(x : H), (x : H)⟫_𝕜
        = ⟪(x : H), a.toLinearPMap hdense u + ((1 - a.lowerBound : ℝ) : 𝕜) • (u : H)⟫_𝕜 := by
        rw [hu_eq]
    _ = ⟪a.toLinearPMap hdense x + ((1 - a.lowerBound : ℝ) : 𝕜) • (x : H), (u : H)⟫_𝕜 := by
        rw [inner_add_right, inner_smul_right, inner_add_left, inner_smul_left,
          RCLike.conj_ofReal, a.isFormalAdjoint_toLinearPMap hdense x u]
    _ = ⟪y, (u : H)⟫_𝕜 := by rw [hx_eq]
    _ = 0 := (Submodule.mem_orthogonal' _ y).mp hy (u : H) u.2
  have hx0 : a.resolventOp y = 0 := inner_self_eq_zero.mp hxx
  have hAx0 : a.toLinearPMap hdense x = 0 := by
    have hx_sub : x = 0 := Subtype.ext hx0
    rw [hx_sub]; exact (a.toLinearPMap hdense).map_zero
  rw [hAx0, hx0, smul_zero, add_zero] at hx_eq
  exact hx_eq.symm

/-- **First Representation Theorem (self-adjointness)**: the unbounded operator `a.toLinearPMap`
associated with a densely defined closed semi-bounded symmetric form `a` over `𝕜` (`ℝ` or `ℂ`) is
self-adjoint. -/
theorem isSelfAdjoint_toLinearPMap (a : ClosedForm 𝕜 H) (hdense : Dense (a.domain : Set H)) :
    IsSelfAdjoint (a.toLinearPMap hdense) := by
  set A := a.toLinearPMap hdense
  have hdomA : Dense (A.domain : Set H) := a.dense_toLinearPMap_domain hdense
  have hsymA : A.IsFormalAdjoint A := a.isFormalAdjoint_toLinearPMap hdense
  have hle : A ≤ A† := hsymA.le_adjoint hdomA
  have hdom_eq : A.domain = A†.domain := by
    refine le_antisymm hle.1 fun y hy ↦ ?_
    let y' : A†.domain := ⟨y, hy⟩
    let f : H := A† y' + ((1 - a.lowerBound : ℝ) : 𝕜) • y
    let x : A.domain := ⟨a.resolventOp f, a.resolventOp_mem_toLinearPMap_domain hdense f⟩
    let u : A.domain := ⟨a.resolventOp (y - (x : H)),
      a.resolventOp_mem_toLinearPMap_domain hdense (y - (x : H))⟩
    have hx_eq := a.toLinearPMap_resolventOp_add_smul hdense f
    have hu_eq := a.toLinearPMap_resolventOp_add_smul hdense (y - (x : H))
    have hdiff : ⟪y - (x : H), y - (x : H)⟫_𝕜 = 0 := calc
      ⟪y - (x : H), y - (x : H)⟫_𝕜
          = ⟪y - (x : H), A u + ((1 - a.lowerBound : ℝ) : 𝕜) • (u : H)⟫_𝕜 := by rw [hu_eq]
      _ = (⟪y, A u⟫_𝕜 + ((1 - a.lowerBound : ℝ) : 𝕜) * ⟪y, (u : H)⟫_𝕜) -
            (⟪(x : H), A u⟫_𝕜 + ((1 - a.lowerBound : ℝ) : 𝕜) * ⟪(x : H), (u : H)⟫_𝕜) := by
          rw [inner_sub_left, inner_add_right, inner_add_right, inner_smul_right,
            inner_smul_right]
      _ = (⟪A† y', (u : H)⟫_𝕜 + ((1 - a.lowerBound : ℝ) : 𝕜) * ⟪y, (u : H)⟫_𝕜) -
            (⟪A x, (u : H)⟫_𝕜 + ((1 - a.lowerBound : ℝ) : 𝕜) * ⟪(x : H), (u : H)⟫_𝕜) := by
          rw [(LinearPMap.adjoint_isFormalAdjoint hdomA y' u).symm, hsymA x u]
      _ = ⟪f, (u : H)⟫_𝕜 - ⟪A x + ((1 - a.lowerBound : ℝ) : 𝕜) • (x : H), (u : H)⟫_𝕜 := by
          dsimp only [f]; rw [inner_add_left, inner_smul_left, RCLike.conj_ofReal,
            inner_add_left, inner_smul_left, RCLike.conj_ofReal]
      _ = 0 := by rw [hx_eq, sub_self]
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp hdiff)) ▸ x.2
  rw [LinearPMap.isSelfAdjoint_def]
  exact (LinearPMap.eq_of_le_of_domain_eq hle hdom_eq).symm

/-- **First Representation Theorem (uniqueness)**: a self-adjoint operator `B` with
`B.domain ≤ a.domain` satisfying `a(u, v) = ⟪B u, v⟫_𝕜` for all `u ∈ dom(B)` and `v ∈ dom(a)`
coincides with `a.toLinearPMap hdense`. -/
theorem eq_toLinearPMap_of_isSelfAdjoint (a : ClosedForm 𝕜 H) (hdense : Dense (a.domain : Set H))
    {B : H →ₗ.[𝕜] H} (hB : IsSelfAdjoint B) (hdom : B.domain ≤ a.domain)
    (hrep : ∀ (u : B.domain) (v : a.domain), a.toFun ⟨(u : H), hdom u.2⟩ v = ⟪B u, (v : H)⟫_𝕜) :
    B = a.toLinearPMap hdense := by
  set A := a.toLinearPMap hdense
  have hA : IsSelfAdjoint A := a.isSelfAdjoint_toLinearPMap hdense
  have hBA : B ≤ A := a.le_toLinearPMap_of_forall_toFun_eq hdense hdom hrep
  have hdom_eq : B.domain = A.domain := by
    refine le_antisymm hBA.1 fun x hx ↦ ?_
    have hmem : x ∈ B†.domain := LinearPMap.mem_adjoint_domain_of_exists x ⟨A ⟨x, hx⟩, fun y ↦ by
      have hyA : (y : H) ∈ A.domain := hBA.1 y.2
      rw [hA.isFormalAdjoint ⟨x, hx⟩ ⟨(y : H), hyA⟩]
      exact congrArg (inner 𝕜 (x : H)) (hBA.2 (x := y) (y := ⟨(y : H), hyA⟩) rfl).symm⟩
    rwa [LinearPMap.isSelfAdjoint_def.mp hB] at hmem
  exact LinearPMap.eq_of_le_of_domain_eq hBA hdom_eq

/-- Every real scalar `μ < a.lowerBound` lies in `(a.toLinearPMap hdense).resolventSet`. -/
theorem ofReal_mem_resolventSet_toLinearPMap (a : ClosedForm 𝕜 H)
    (hdense : Dense (a.domain : Set H)) {μ : ℝ} (hμ : μ < a.lowerBound) :
    (μ : 𝕜) ∈ (a.toLinearPMap hdense).resolventSet :=
  (a.isSelfAdjoint_toLinearPMap hdense).mem_resolventSet_of_norm_le (sub_pos.mpr hμ)
    (a.mul_norm_le_norm_smul_sub_toLinearPMap hdense μ)

/-- Resolvent norm bound below the lower bound: for `μ < a.lowerBound`,
`‖(a.toLinearPMap hdense).resolvent (μ : 𝕜)‖ ≤ (a.lowerBound - μ)⁻¹`. -/
theorem norm_resolvent_ofReal_le (a : ClosedForm 𝕜 H) (hdense : Dense (a.domain : Set H))
    {μ : ℝ} (hμ : μ < a.lowerBound) :
    ‖(a.toLinearPMap hdense).resolvent (μ : 𝕜)‖ ≤ (a.lowerBound - μ)⁻¹ :=
  (a.isSelfAdjoint_toLinearPMap hdense).norm_resolvent_le_of_norm_le (sub_pos.mpr hμ)
    (a.mul_norm_le_norm_smul_sub_toLinearPMap hdense μ)

/-- **Spectral localization**: the spectrum of `a.toLinearPMap hdense` is real and bounded below by
`a.lowerBound`. -/
theorem spectrum_toLinearPMap_subset (a : ClosedForm 𝕜 H) (hdense : Dense (a.domain : Set H)) :
    (a.toLinearPMap hdense).spectrum ⊆
      { z : 𝕜 | RCLike.im z = 0 ∧ a.lowerBound ≤ RCLike.re z } := by
  intro z hz
  have him : RCLike.im z = 0 :=
    (a.isSelfAdjoint_toLinearPMap hdense).spectrum_subset_im_eq_zero hz
  refine ⟨him, ?_⟩
  by_contra hlt; push Not at hlt
  have hz_eq : z = (RCLike.re z : 𝕜) := RCLike.ext (by simp) (by simp [him])
  exact ((a.toLinearPMap hdense).mem_spectrum_iff z).mp hz
    (hz_eq ▸ a.ofReal_mem_resolventSet_toLinearPMap hdense hlt)

/-- Every nonreal resolvent `(a.toLinearPMap hdense).resolvent z` (`im z ≠ 0`) is compact whenever
`FormSpace.incl a` is compact. -/
theorem isCompactOperator_resolvent_of_im_ne_zero (a : ClosedForm 𝕜 H)
    (hdense : Dense (a.domain : Set H)) (hcomp : IsCompactOperator (FormSpace.incl a))
    {z : 𝕜} (hz : RCLike.im z ≠ 0) :
    IsCompactOperator ((a.toLinearPMap hdense).resolvent z) :=
  ((a.isSelfAdjoint_toLinearPMap hdense).hasCompactResolvent_iff_isCompactOperator_resolvent hz).mp
    (a.hasCompactResolvent_toLinearPMap hdense hcomp)

end CompleteAmbient

end FirstRepresentation

section ComplexEigenbasis

/-- **Complex eigenbasis corollary**: on a complex Hilbert space `H`, if `FormSpace.incl a` is
compact, then `a.toLinearPMap hdense` admits an orthonormal Hilbert basis of eigenvectors in its
domain with real eigenvalues bounded below by `a.lowerBound`. -/
theorem exists_hilbertBasis_eigenvectors {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (a : ClosedForm ℂ H)
    (hdense : Dense (a.domain : Set H)) (hcomp : IsCompactOperator (FormSpace.incl a)) :
    ∃ (κ : Type) (b : HilbertBasis κ ℂ H) (lam : κ → ℝ),
      (∀ k, a.lowerBound ≤ lam k) ∧
      ∀ k, ∃ hk : b k ∈ (a.toLinearPMap hdense).domain,
        a.toLinearPMap hdense ⟨b k, hk⟩ = (lam k : ℂ) • b k := by
  have hsa := a.isSelfAdjoint_toLinearPMap hdense
  obtain ⟨κ, b, lam, hEig⟩ :=
    hsa.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent
      (a.hasCompactResolvent_toLinearPMap hdense hcomp)
  refine ⟨κ, b, lam, fun k ↦ ?_, hEig⟩
  obtain ⟨hk, heq⟩ := hEig k
  have hlb := a.lowerBound_le_re_inner_toLinearPMap hdense ⟨b k, hk⟩
  have hb_norm : ‖b k‖ = 1 := b.orthonormal.1 k
  rw [heq, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, hb_norm] at hlb
  simpa using hlb

end ComplexEigenbasis

/-! ### KLMN Perturbation Theorem -/

section KLMN

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma relBound_lower (a : ClosedForm 𝕜 H) (v : a.domain →ₗ⋆[𝕜] a.domain →ₗ[𝕜] 𝕜)
    {ϑ ϰ : ℝ} (hϑ₀ : 0 ≤ ϑ)
    (hbound : ∀ u, |RCLike.re (v u u)| ≤ ϑ * RCLike.re (a.toFun u u) + ϰ * ‖(u : H)‖ ^ 2)
    (x : a.domain) :
    (1 - ϑ) * a.formNormSq x ≤
      RCLike.re ((a.toFun + v) x x) + (1 - ((1 - ϑ) * a.lowerBound - ϰ)) * ‖(x : H)‖ ^ 2 := by
  have h1 := neg_le_of_abs_le (hbound x)
  have hsq : 0 ≤ ϑ * ‖(x : H)‖ ^ 2 := mul_nonneg hϑ₀ (sq_nonneg _)
  rw [ClosedForm.formNormSq_def]; simp only [LinearMap.add_apply, map_add]; nlinarith

private lemma relBound_upper (a : ClosedForm 𝕜 H) (v : a.domain →ₗ⋆[𝕜] a.domain →ₗ[𝕜] 𝕜)
    {ϑ ϰ : ℝ} (hϑ₀ : 0 ≤ ϑ) (hϰ : 0 ≤ ϰ)
    (hbound : ∀ u, |RCLike.re (v u u)| ≤ ϑ * RCLike.re (a.toFun u u) + ϰ * ‖(u : H)‖ ^ 2)
    (x : a.domain) :
    RCLike.re ((a.toFun + v) x x) + (1 - ((1 - ϑ) * a.lowerBound - ϰ)) * ‖(x : H)‖ ^ 2 ≤
      (1 + ϑ + 2 * ϑ * |a.lowerBound| + 2 * ϰ) * a.formNormSq x := by
  have h1 := le_of_abs_le (hbound x)
  have hcoef : 2 * ϑ * a.lowerBound - ϑ + 2 * ϰ ≤ 2 * ϑ * |a.lowerBound| + 2 * ϰ := by
    linarith [mul_le_mul_of_nonneg_left (le_abs_self a.lowerBound) (mul_nonneg zero_le_two hϑ₀)]
  have hterm := (mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖(x : H)‖)).trans
    (mul_le_mul_of_nonneg_left (a.norm_sq_le_formNormSq x)
      (by positivity : 0 ≤ 2 * ϑ * |a.lowerBound| + 2 * ϰ))
  rw [ClosedForm.formNormSq_def] at hterm ⊢; simp only [LinearMap.add_apply, map_add]; nlinarith

/-- **KLMN perturbed form (`ClosedForm.addRelBounded`)**: if `a : ClosedForm 𝕜 H` has lower bound
`γ`, `v` is a symmetric sesquilinear form on `a.domain` satisfying
`|Re v(u, u)| ≤ ϑ Re a(u, u) + ϰ ‖u‖²` with `0 ≤ ϑ < 1` and `0 ≤ ϰ`, then `a + v` on
`a.domain` is a closed semi-bounded symmetric form with lower bound `(1 - ϑ) * γ - ϰ`. -/
def addRelBounded (a : ClosedForm 𝕜 H) (v : a.domain →ₗ⋆[𝕜] a.domain →ₗ[𝕜] 𝕜)
    (hvsym : ∀ x y : a.domain, v x y = star (v y x))
    {ϑ ϰ : ℝ} (hϑ₀ : 0 ≤ ϑ) (hϑ₁ : ϑ < 1) (hϰ : 0 ≤ ϰ)
    (hbound : ∀ u, |RCLike.re (v u u)| ≤ ϑ * RCLike.re (a.toFun u u) + ϰ * ‖(u : H)‖ ^ 2) :
    ClosedForm 𝕜 H where
  domain := a.domain
  toFun := a.toFun + v
  symm' x y := by simp only [LinearMap.add_apply, star_add]; rw [a.symm x y, hvsym x y]
  lowerBound := (1 - ϑ) * a.lowerBound - ϰ
  lowerBound_le' u := by
    have h1 := neg_le_of_abs_le (hbound u)
    have h2 := mul_le_mul_of_nonneg_left (a.lowerBound_le u) (sub_nonneg.mpr hϑ₁.le)
    simp only [LinearMap.add_apply, map_add]; linarith
  complete' u hu := by
    have h1ϑ : 0 < 1 - ϑ := sub_pos.mpr hϑ₁
    obtain ⟨w, hw⟩ := a.complete' u fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hu ((1 - ϑ) * ε) (mul_pos h1ϑ hε)
      refine ⟨N, fun m hm n hn ↦ (mul_lt_mul_iff_right₀ h1ϑ).mp ?_⟩
      simpa [ClosedForm.formNormSq_def] using
        (a.relBound_lower v hϑ₀ hbound (u m - u n)).trans_lt (hN m hm n hn)
    set C : ℝ := 1 + ϑ + 2 * ϑ * |a.lowerBound| + 2 * ϰ
    have hC_pos : 0 < C := by positivity
    refine ⟨w, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := hw (ε / C) (div_pos hε hC_pos)
    exact ⟨N, fun n hn ↦ (a.relBound_upper v hϑ₀ hϰ hbound (u n - w)).trans_lt
      (by simpa [ClosedForm.formNormSq_def] using (lt_div_iff₀' hC_pos).mp (hN n hn))⟩

section KLMNAPI

variable (a : ClosedForm 𝕜 H) (v : a.domain →ₗ⋆[𝕜] a.domain →ₗ[𝕜] 𝕜)
  (hvsym : ∀ x y : a.domain, v x y = star (v y x)) {ϑ ϰ : ℝ} (hϑ₀ : 0 ≤ ϑ) (hϑ₁ : ϑ < 1)
  (hϰ : 0 ≤ ϰ)
  (hbound : ∀ u, |RCLike.re (v u u)| ≤ ϑ * RCLike.re (a.toFun u u) + ϰ * ‖(u : H)‖ ^ 2)

/-- The domain of `a.addRelBounded` equals `a.domain`. -/
@[simp, grind =]
theorem addRelBounded_domain :
    (a.addRelBounded v hvsym hϑ₀ hϑ₁ hϰ hbound).domain = a.domain := rfl

/-- Evaluation of `(a.addRelBounded ...).toFun`. -/
@[grind =]
theorem addRelBounded_toFun_apply (x y : a.domain) :
    (a.addRelBounded v hvsym hϑ₀ hϑ₁ hϰ hbound).toFun x y = a.toFun x y + v x y := rfl

/-- The lower bound of `a.addRelBounded` is `(1 - ϑ) * a.lowerBound - ϰ`. -/
@[simp, grind =]
theorem addRelBounded_lowerBound :
    (a.addRelBounded v hvsym hϑ₀ hϑ₁ hϰ hbound).lowerBound = (1 - ϑ) * a.lowerBound - ϰ := rfl

/-- Lower form-norm comparison for the KLMN perturbation: `(1 - ϑ) * ‖u‖_a² ≤ ‖u‖_{a+v}²`. -/
theorem le_addRelBounded_formNormSq (u : a.domain) :
    (1 - ϑ) * a.formNormSq u ≤ (a.addRelBounded v hvsym hϑ₀ hϑ₁ hϰ hbound).formNormSq u :=
  a.relBound_lower v hϑ₀ hbound u

/-- Upper form-norm comparison for the KLMN perturbation:
`‖u‖_{a+v}² ≤ (1 + ϑ + 2 * ϑ * |a.lowerBound| + 2 * ϰ) * ‖u‖_a²`. -/
theorem addRelBounded_formNormSq_le (u : a.domain) :
    (a.addRelBounded v hvsym hϑ₀ hϑ₁ hϰ hbound).formNormSq u ≤
      (1 + ϑ + 2 * ϑ * |a.lowerBound| + 2 * ϰ) * a.formNormSq u :=
  a.relBound_upper v hϑ₀ hϰ hbound u

/-- Continuous linear isomorphism `FormSpace (a.addRelBounded ...) ≃L[𝕜] FormSpace a`
reflecting equivalence of the two form norms. -/
def addRelBoundedEquiv :
    FormSpace (a.addRelBounded v hvsym hϑ₀ hϑ₁ hϰ hbound) ≃L[𝕜] FormSpace a :=
  let fwd : FormSpace (a.addRelBounded v hvsym hϑ₀ hϑ₁ hϰ hbound) →L[𝕜] FormSpace a :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ ⟨u.val⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (Real.sqrt (1 - ϑ)⁻¹) fun u ↦ by
        refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
        rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr (sub_pos.mpr hϑ₁).le),
          FormSpace.norm_sq_eq_formNormSq, FormSpace.norm_sq_eq_formNormSq]
        have hlow := mul_le_mul_of_nonneg_left
          (a.le_addRelBounded_formNormSq v hvsym hϑ₀ hϑ₁ hϰ hbound u.val)
          (inv_nonneg.mpr (sub_pos.mpr hϑ₁).le)
        rwa [← mul_assoc, inv_mul_cancel₀ (sub_pos.mpr hϑ₁).ne', one_mul] at hlow
  let inv : FormSpace a →L[𝕜] FormSpace (a.addRelBounded v hvsym hϑ₀ hϑ₁ hϰ hbound) :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ ⟨u.val⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (Real.sqrt (1 + ϑ + 2 * ϑ * |a.lowerBound| + 2 * ϰ)) fun u ↦ by
        refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
        rw [mul_pow, Real.sq_sqrt (by positivity), FormSpace.norm_sq_eq_formNormSq,
          FormSpace.norm_sq_eq_formNormSq]
        exact a.addRelBounded_formNormSq_le v hvsym hϑ₀ hϑ₁ hϰ hbound u.val
  { toLinearEquiv :=
      { toFun := fwd, invFun := inv, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    continuous_toFun := fwd.continuous, continuous_invFun := inv.continuous }

/-- Evaluation of `ClosedForm.addRelBoundedEquiv`. -/
@[simp, grind =]
theorem addRelBoundedEquiv_apply
    (u : FormSpace (a.addRelBounded v hvsym hϑ₀ hϑ₁ hϰ hbound)) :
    (a.addRelBoundedEquiv v hvsym hϑ₀ hϑ₁ hϰ hbound u).val = u.val := rfl

/-- Compatibility of `FormSpace.incl` with `addRelBoundedEquiv`. -/
theorem incl_addRelBounded_eq_comp :
    FormSpace.incl (a.addRelBounded v hvsym hϑ₀ hϑ₁ hϰ hbound) =
      (FormSpace.incl a).comp (a.addRelBoundedEquiv v hvsym hϑ₀ hϑ₁ hϰ hbound :
        FormSpace (a.addRelBounded v hvsym hϑ₀ hϑ₁ hϰ hbound) →L[𝕜] FormSpace a) := rfl

end KLMNAPI

/-- Self-adjointness of the operator associated with the KLMN perturbation `a + v`. -/
theorem isSelfAdjoint_addRelBounded [CompleteSpace H] (a : ClosedForm 𝕜 H)
    (hdense : Dense (a.domain : Set H)) (v : a.domain →ₗ⋆[𝕜] a.domain →ₗ[𝕜] 𝕜)
    (hvsym : ∀ x y : a.domain, v x y = star (v y x)) {ϑ ϰ : ℝ} (hϑ₀ : 0 ≤ ϑ) (hϑ₁ : ϑ < 1)
    (hϰ : 0 ≤ ϰ)
    (hbound : ∀ u, |RCLike.re (v u u)| ≤ ϑ * RCLike.re (a.toFun u u) + ϰ * ‖(u : H)‖ ^ 2) :
    IsSelfAdjoint ((a.addRelBounded v hvsym hϑ₀ hϑ₁ hϰ hbound).toLinearPMap hdense) :=
  (a.addRelBounded v hvsym hϑ₀ hϑ₁ hϰ hbound).isSelfAdjoint_toLinearPMap hdense

/-- Compact resolvent persists under KLMN-admissible form perturbations. -/
theorem hasCompactResolvent_addRelBounded (a : ClosedForm 𝕜 H)
    (hdense : Dense (a.domain : Set H)) (hcomp : IsCompactOperator (FormSpace.incl a))
    (v : a.domain →ₗ⋆[𝕜] a.domain →ₗ[𝕜] 𝕜)
    (hvsym : ∀ x y : a.domain, v x y = star (v y x)) {ϑ ϰ : ℝ} (hϑ₀ : 0 ≤ ϑ) (hϑ₁ : ϑ < 1)
    (hϰ : 0 ≤ ϰ)
    (hbound : ∀ u, |RCLike.re (v u u)| ≤ ϑ * RCLike.re (a.toFun u u) + ϰ * ‖(u : H)‖ ^ 2) :
    ((a.addRelBounded v hvsym hϑ₀ hϑ₁ hϰ hbound).toLinearPMap hdense).HasCompactResolvent := by
  refine (a.addRelBounded v hvsym hϑ₀ hϑ₁ hϰ hbound).hasCompactResolvent_toLinearPMap hdense ?_
  rw [a.incl_addRelBounded_eq_comp v hvsym hϑ₀ hϑ₁ hϰ hbound]; exact hcomp.comp_clm _

/-- **KLMN theorem**: let `a` be a closed semi-bounded symmetric form on a Hilbert space `H` with
dense domain `Q(a)` and lower bound `γ`, and let `v` be a symmetric sesquilinear form on `Q(a)`
satisfying `|Re v[u]| ≤ ϑ Re a[u] + ϰ ‖u‖²` for some `ϑ ∈ [0, 1)` and `ϰ ≥ 0`. Then `a + v`
on `Q(a)` is closed and semi-bounded below by `(1 - ϑ) * γ - ϰ`, and gives rise to a semi-bounded
self-adjoint operator `(a.addRelBounded ...).toLinearPMap hdense` in `H`. -/
theorem klmn_add [CompleteSpace H] (a : ClosedForm 𝕜 H) (hdense : Dense (a.domain : Set H))
    (v : a.domain →ₗ⋆[𝕜] a.domain →ₗ[𝕜] 𝕜)
    (hvsym : ∀ x y : a.domain, v x y = star (v y x)) {ϑ ϰ : ℝ} (hϑ₀ : 0 ≤ ϑ) (hϑ₁ : ϑ < 1)
    (hϰ : 0 ≤ ϰ)
    (hbound : ∀ u, |RCLike.re (v u u)| ≤ ϑ * RCLike.re (a.toFun u u) + ϰ * ‖(u : H)‖ ^ 2) :
    let b := a.addRelBounded v hvsym hϑ₀ hϑ₁ hϰ hbound
    b.domain = a.domain ∧ (∀ x y : b.domain, b.toFun x y = a.toFun x y + v x y) ∧
      b.lowerBound = (1 - ϑ) * a.lowerBound - ϰ ∧
      (∀ u : b.domain, ((1 - ϑ) * a.lowerBound - ϰ) * ‖(u : H)‖ ^ 2 ≤ RCLike.re (b.toFun u u)) ∧
      IsSelfAdjoint (b.toLinearPMap hdense) ∧
      (∀ u : (b.toLinearPMap hdense).domain,
        ((1 - ϑ) * a.lowerBound - ϰ) * ‖(u : H)‖ ^ 2 ≤
          RCLike.re ⟪b.toLinearPMap hdense u, (u : H)⟫_𝕜) := by
  let b := a.addRelBounded v hvsym hϑ₀ hϑ₁ hϰ hbound
  exact ⟨rfl, fun _ _ ↦ rfl, rfl, fun u ↦ b.lowerBound_le u,
    b.isSelfAdjoint_toLinearPMap hdense, fun u ↦ b.lowerBound_le_re_inner_toLinearPMap hdense u⟩

end KLMN

/-! ### Real Hilbert space specialization and Lax--Milgram bridge -/

section RealHilbert

/-- Real-Hilbert-space closed semi-bounded symmetric bilinear form (`ClosedForm ℝ H`). -/
abbrev RealClosedForm (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :=
  ClosedForm ℝ H

/-- Construct a `RealClosedForm H` from a symmetric real bilinear form without `RCLike.re` or
`star`. -/
def ofReal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (domain : Submodule ℝ H) (toFun : domain →ₗ[ℝ] domain →ₗ[ℝ] ℝ)
    (symm' : ∀ u v : domain, toFun u v = toFun v u) (lowerBound : ℝ)
    (lowerBound_le' : ∀ u : domain, lowerBound * ‖(u : H)‖ ^ 2 ≤ toFun u u)
    (complete' : ∀ u : ℕ → domain,
      (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        toFun (u m - u n) (u m - u n) +
          (1 - lowerBound) * ‖((u m - u n : domain) : H)‖ ^ 2 < ε) →
      ∃ v : domain, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        toFun (u n - v) (u n - v) +
          (1 - lowerBound) * ‖((u n - v : domain) : H)‖ ^ 2 < ε) :
    RealClosedForm H :=
  { domain, toFun, symm' := fun u v ↦ by simpa only [star_trivial] using symm' u v,
    lowerBound, lowerBound_le' := fun u ↦ by simpa only [RCLike.re_to_real] using lowerBound_le' u,
    complete' := fun u hu ↦ by simpa only [RCLike.re_to_real] using complete' u hu }

/-- The shifted continuous bilinear form `(u, v) ↦ a(u, v) + (1 - γ) ⟪u, v⟫_ℝ` on `FormSpace a`
for a real closed form `a : RealClosedForm H`. -/
def shiftedRealBilin {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : RealClosedForm H) : FormSpace a →L[ℝ] FormSpace a →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u : FormSpace a ↦
        ({ toFun := fun v : FormSpace a ↦ ⟪u, v⟫_ℝ
           map_add' := fun v₁ v₂ ↦ inner_add_right u v₁ v₂
           map_smul' := fun r v ↦ real_inner_smul_right u v r } : FormSpace a →ₗ[ℝ] ℝ)
      map_add' := fun u₁ u₂ ↦ by ext v; exact inner_add_left u₁ u₂ v
      map_smul' := fun r u ↦ by ext v; exact real_inner_smul_left u v r }
    1 fun u v ↦ by
      rw [one_mul]
      change ‖⟪u, v⟫_ℝ‖ ≤ ‖u‖ * ‖v‖
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm u v

/-- Evaluation of `ClosedForm.shiftedRealBilin`. -/
@[simp, grind =]
theorem shiftedRealBilin_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : RealClosedForm H) (u v : FormSpace a) :
    a.shiftedRealBilin u v =
      a.toFun u.val v.val + (1 - a.lowerBound) * ⟪(u.val : H), (v.val : H)⟫_ℝ := by
  change ⟪u, v⟫_ℝ = _; simp only [FormSpace.inner_def, RCLike.ofReal_real_eq_id, id_eq]

/-- Coercivity of `a.shiftedRealBilin` on `FormSpace a` with coercivity constant `1`. -/
theorem isCoercive_shiftedRealBilin {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : RealClosedForm H) : IsCoercive a.shiftedRealBilin :=
  ⟨1, zero_lt_one, fun u ↦ by
    change 1 * ‖u‖ * ‖u‖ ≤ ⟪u, u⟫_ℝ; rw [one_mul, ← sq, real_inner_self_eq_norm_sq]⟩

/-- In the real Hilbert space case, `ClosedForm.resolventMap` coincides with TauCeti's
Lax--Milgram variational solution map `IsCoercive.solutionOfFunctional`. -/
theorem resolventMap_real_eq_solutionOfFunctional {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : RealClosedForm H) (f : H) :
    a.resolventMap f =
      a.isCoercive_shiftedRealBilin.solutionOfFunctional ((innerSL ℝ f).comp (FormSpace.incl a)) :=
  a.isCoercive_shiftedRealBilin.eq_solutionOfFunctional fun v ↦ by
    rw [shiftedRealBilin_apply, ContinuousLinearMap.comp_apply, FormSpace.incl_apply,
      innerSL_apply_apply]
    simpa only [RCLike.ofReal_real_eq_id, id_eq, ClosedForm.resolventOp_apply] using
      a.toFun_resolventMap_add_inner f v.val

/-- Real Hilbert space specialization of the KLMN perturbation theorem without `RCLike.re` or
`star`. -/
theorem klmn_add_real {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (a : RealClosedForm H) (hdense : Dense (a.domain : Set H))
    (v : a.domain →ₗ[ℝ] a.domain →ₗ[ℝ] ℝ) (hvsym : ∀ x y : a.domain, v x y = v y x)
    {ϑ ϰ : ℝ} (hϑ₀ : 0 ≤ ϑ) (hϑ₁ : ϑ < 1) (hϰ : 0 ≤ ϰ)
    (hbound : ∀ u, |v u u| ≤ ϑ * a.toFun u u + ϰ * ‖(u : H)‖ ^ 2) :
    let hvsym' : ∀ x y : a.domain, v x y = star (v y x) := fun x y ↦ by
      simpa only [star_trivial] using hvsym x y
    let hbound' : ∀ u, |RCLike.re (v u u)| ≤ ϑ * RCLike.re (a.toFun u u) + ϰ * ‖(u : H)‖ ^ 2 :=
      fun u ↦ by simpa only [RCLike.re_to_real] using hbound u
    let b := a.addRelBounded v hvsym' hϑ₀ hϑ₁ hϰ hbound'
    b.domain = a.domain ∧ (∀ x y : b.domain, b.toFun x y = a.toFun x y + v x y) ∧
      b.lowerBound = (1 - ϑ) * a.lowerBound - ϰ ∧
      (∀ u : b.domain, ((1 - ϑ) * a.lowerBound - ϰ) * ‖(u : H)‖ ^ 2 ≤ b.toFun u u) ∧
      IsSelfAdjoint (b.toLinearPMap hdense) ∧
      (∀ u : (b.toLinearPMap hdense).domain,
        ((1 - ϑ) * a.lowerBound - ϰ) * ‖(u : H)‖ ^ 2 ≤ ⟪b.toLinearPMap hdense u, (u : H)⟫_ℝ) := by
  intro hvsym' hbound'
  simpa only [RCLike.re_to_real] using a.klmn_add hdense v hvsym' hϑ₀ hϑ₁ hϰ hbound'

end RealHilbert

end ClosedForm

end Papers.arxiv_2609_16481

end

end

