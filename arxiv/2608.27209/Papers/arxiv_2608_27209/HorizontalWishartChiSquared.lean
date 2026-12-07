/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Argyn Kuketayev, "Connecting Riemannian
   Geometry and Statistical Inference for Correlation Matrices", arXiv:2608.27209,
   https://arxiv.org/abs/2608.27209v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27209.JennrichIdentity
public import Papers.arxiv_2608_27209.GaussianSampleCorrelation
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Sym.Card

/-!
# Horizontal Fisher Decomposition and Wishart Chi-Squared Quadratic Form

This module under standard Lean axioms formalizes the Fisher orthogonal decomposition of
`p × p` symmetric matrices and the chi-squared limit law of the horizontal quadratic form under the
Gaussian Wishart limit from Section 4 of Argyn Kuketayev, *"Connecting Riemannian Geometry and
Statistical Inference for Correlation Matrices"*, `arXiv:2608.27209v1`
(`paper.tex`, lines 265–281):

* **Symmetric matrix subspace & vertical/horizontal decomposition**:
  `Papers.arxiv_2608_27209.symSubmodule` and `Papers.arxiv_2608_27209.FisherSym C` have
  dimension `p(p + 1) / 2` (`finrank_symSubmodule`, `finrank_fisherSym`), the vertical log-scale
  subspace `vertSubspace C` spanned by `{E_k(C) : k ∈ n}` has dimension `p`
  (`finrank_vertSubspace`), and its orthogonal complement `horizSubspace C = (vertSubspace C)ᗮ`
  with respect to the Gaussian Fisher inner product `I_C(U, V) = (1 / 2) tr(C⁻¹ U C⁻¹ V)` has
  dimension `d = p(p - 1) / 2` (`finrank_horizSubspace`).
* **Horizontal Parseval identity**:
  `Papers.arxiv_2608_27209.half_quotientAffineMetric_eq_sum_sq_inner` proves
  `(1 / 2) g^Q_C(U, U) = ∑ r, I_C(U, b_r)^2` for any orthonormal basis `b` of `horizSubspace C`.
* **Wishart chi-squared quadratic form law**:
  `Papers.arxiv_2608_27209.hasLaw_half_quotientAffineMetric_corrNormalizeFDeriv_wishart`
  proves that `(1 / 2) g^Q_C(DΦ(C)(vecToMat Z), DΦ(C)(vecToMat Z))` has law `chiSquaredMeasure d`
  when `C ∈ Cor_+(p)` and `Z ~ multivariateGaussian 0 (wishartCovMatrix C)`.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2608_27209

/-! ### 1. Symmetric Matrices, Fisher Inner Product, and Horizontal Parseval Identity -/

section HorizontalParseval

variable {n : Type*}

/-- The linear subspace of `n × n` real symmetric matrices. -/
def symSubmodule (n : Type*) : Submodule ℝ (Matrix n n ℝ) where
  carrier := {A : Matrix n n ℝ | A.IsSymm}
  zero_mem' := Matrix.isSymm_zero
  add_mem' hA hB := hA.add hB
  smul_mem' c _ hA := hA.smul c

/-- Linear equivalence between `n × n` real symmetric matrices and functions on unordered pairs
`Sym2 n`. -/
def sym2LinearEquiv : symSubmodule n ≃ₗ[ℝ] (Sym2 n → ℝ) where
  toFun A := Sym2.lift ⟨fun i j ↦ A.1 i j, fun i j ↦ A.2.apply j i⟩
  map_add' A B := by
    ext s; induction s using Sym2.ind; rfl
  map_smul' c A := by
    ext s; induction s using Sym2.ind; rfl
  invFun f := ⟨Matrix.of fun i j ↦ f s(i, j), by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, Sym2.eq_swap]⟩
  left_inv A := by
    ext i j; rfl
  right_inv f := by
    ext s; induction s using Sym2.ind; rfl

/-- Dimension of the space of `p × p` real symmetric matrices: `p(p + 1) / 2`. -/
theorem finrank_symSubmodule [Fintype n] :
    Module.finrank ℝ (symSubmodule n) = Fintype.card n * (Fintype.card n + 1) / 2 := by
  rw [sym2LinearEquiv.finrank_eq, Module.finrank_pi, Sym2.card, Nat.choose_two_right]
  simp only [Nat.add_sub_cancel]
  ring_nf

/-- Real symmetric `n × n` matrices equipped with the Gaussian Fisher information inner product
`I_C(U, V) = (1 / 2) tr(C⁻¹ U C⁻¹ V)` at `C ∈ SPD(n)`. -/
@[ext]
structure FisherSym (C : Matrix.PosDefMatrix n) where
  /-- Underlying symmetric matrix. -/
  val : Matrix n n ℝ
  /-- Proof of symmetry. -/
  isSymm : val.IsSymm

namespace FisherSym

variable {C : Matrix.PosDefMatrix n}

instance : Zero (FisherSym C) := ⟨⟨0, Matrix.isSymm_zero⟩⟩
instance : Add (FisherSym C) := ⟨fun A B ↦ ⟨A.1 + B.1, A.2.add B.2⟩⟩
instance : Neg (FisherSym C) := ⟨fun A ↦ ⟨-A.1, A.2.neg⟩⟩
instance : Sub (FisherSym C) := ⟨fun A B ↦ ⟨A.1 - B.1, A.2.sub B.2⟩⟩
instance : SMul ℝ (FisherSym C) := ⟨fun r A ↦ ⟨r • A.1, A.2.smul r⟩⟩

@[simp] lemma zero_val : (0 : FisherSym C).val = 0 := rfl
@[simp] lemma add_val (A B : FisherSym C) : (A + B).val = A.val + B.val := rfl
@[simp] lemma neg_val (A : FisherSym C) : (-A).val = -A.val := rfl
@[simp] lemma sub_val (A B : FisherSym C) : (A - B).val = A.val - B.val := rfl
@[simp] lemma smul_val (r : ℝ) (A : FisherSym C) : (r • A).val = r • A.val := rfl

instance : AddCommGroup (FisherSym C) where
  add_assoc A B D := by ext; exact add_assoc _ _ _
  zero_add A := by ext; exact zero_add _
  add_zero A := by ext; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel A := by apply FisherSym.ext; exact neg_add_cancel _
  add_comm A B := by apply FisherSym.ext; exact add_comm _ _
  sub_eq_add_neg A B := by apply FisherSym.ext; exact sub_eq_add_neg _ _

instance : Module ℝ (FisherSym C) where
  one_smul A := by apply FisherSym.ext; exact one_smul _ _
  mul_smul r s A := by apply FisherSym.ext; exact mul_smul _ _ _
  smul_zero r := by apply FisherSym.ext; exact smul_zero _
  smul_add r A B := by apply FisherSym.ext; exact smul_add _ _ _
  add_smul r s A := by apply FisherSym.ext; exact add_smul _ _ _
  zero_smul A := by apply FisherSym.ext; exact zero_smul _ _

/-- Linear equivalence between `FisherSym C` and `symSubmodule n`. -/
def toSymSubmodule (C : Matrix.PosDefMatrix n) : FisherSym C ≃ₗ[ℝ] symSubmodule n where
  toFun A := ⟨A.val, A.isSymm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun A := ⟨A.1, A.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma sum_val {ι : Type*} (s : Finset ι) (f : ι → FisherSym C) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

end FisherSym

theorem finrank_fisherSym [Fintype n] (C : Matrix.PosDefMatrix n) :
    Module.finrank ℝ (FisherSym C) = Fintype.card n * (Fintype.card n + 1) / 2 := by
  rw [(FisherSym.toSymSubmodule C).finrank_eq, finrank_symSubmodule]

instance [Finite n] (C : Matrix.PosDefMatrix n) : FiniteDimensional ℝ (FisherSym C) := by
  cases nonempty_fintype n
  exact LinearEquiv.finiteDimensional
    ((FisherSym.toSymSubmodule C).trans sym2LinearEquiv).symm

section FisherInner

variable [Fintype n] [DecidableEq n]

/-- Gaussian Fisher information inner-product core `I_C(U, V) = (1 / 2) tr(C⁻¹ U C⁻¹ V)` on
`FisherSym C`. -/
@[instance_reducible]
def gaussianFisherInnerCore (C : Matrix.PosDefMatrix n) :
    InnerProductSpace.Core ℝ (FisherSym C) where
  inner U V := gaussianFisherMetric C U.1 V.1
  conj_inner_symm U V := by
    simp only [starRingEnd_apply, star_trivial, gaussianFisherMetric_def]
    congr 1
    exact C.traceMetric_symm
      (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact V.2)
      (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact U.2)
  re_inner_nonneg U := by
    simp only [RCLike.re_to_real, gaussianFisherMetric_def]
    exact mul_nonneg (by norm_num) (C.traceMetric_self_nonneg U.2)
  definite U h := by
    simp only [gaussianFisherMetric_def, mul_eq_zero, one_div, inv_eq_zero,
      OfNat.ofNat_ne_zero, false_or] at h
    exact FisherSym.ext ((C.traceMetric_self_eq_zero_iff U.2).mp h)
  add_left U V W := by
    simp only [gaussianFisherMetric_def, Matrix.PosDefMatrix.traceMetric_def, FisherSym.add_val,
      Matrix.mul_add, Matrix.add_mul, trace_add]
    ring
  smul_left r U V := by
    simp only [starRingEnd_apply, star_trivial, gaussianFisherMetric_def,
      Matrix.PosDefMatrix.traceMetric_def, FisherSym.smul_val, Matrix.mul_smul, Matrix.smul_mul,
      trace_smul, smul_eq_mul]
    ring

instance (C : Matrix.PosDefMatrix n) : NormedAddCommGroup (FisherSym C) :=
  (gaussianFisherInnerCore C).toNormedAddCommGroup

instance (C : Matrix.PosDefMatrix n) : InnerProductSpace ℝ (FisherSym C) :=
  InnerProductSpace.ofCore (gaussianFisherInnerCore C).toCore

private lemma fisherSym_inner_eq (C : Matrix.PosDefMatrix n) (A B : FisherSym C) :
    ⟪A, B⟫ = gaussianFisherMetric C A.1 B.1 := rfl

/-- The vertical log-scale subspace `span {E_k(C) : k ∈ n}` inside `FisherSym C`. -/
def vertSubspace (C : Matrix.PosDefMatrix n) : Submodule ℝ (FisherSym C) :=
  Submodule.span ℝ (Set.range fun k : n ↦ ⟨C.verticalScaleDir k, C.isSymm_verticalScaleDir k⟩)

theorem linearIndependent_verticalScaleDir (C : Matrix.PosDefMatrix n) :
    LinearIndependent ℝ
      (fun k : n ↦ (⟨C.verticalScaleDir k, C.isSymm_verticalScaleDir k⟩ : FisherSym C)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmat : ∑ k : n, c k • C.verticalScaleDir k = 0 := by
    simpa using congrArg FisherSym.val hc
  have hquad : c ⬝ᵥ C.scaleInfoMatrix.mulVec c = 0 := by
    have htr : (1 / 2 : ℝ) * C.traceMetric (∑ k : n, c k • C.verticalScaleDir k)
        (∑ l : n, c l • C.verticalScaleDir l) = 0 := by
      simp [hmat, Matrix.PosDefMatrix.traceMetric_def]
    have hkl (k l : n) : (1 / 2 : ℝ) *
        (C.val⁻¹ * (c k • C.verticalScaleDir k) * C.val⁻¹ * (c l • C.verticalScaleDir l)).trace =
        c k * (C.scaleInfoMatrix k l * c l) := by
      have htv := C.traceMetric_verticalScaleDir k l
      simp only [Matrix.PosDefMatrix.traceMetric_def] at htv
      simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, ← mul_assoc]
      rw [htv]
      ring
    have hexp : (1 / 2 : ℝ) * C.traceMetric (∑ k : n, c k • C.verticalScaleDir k)
        (∑ l : n, c l • C.verticalScaleDir l) = c ⬝ᵥ C.scaleInfoMatrix.mulVec c := by
      simp only [Matrix.PosDefMatrix.traceMetric_def, Matrix.sum_mul,
        trace_sum, Finset.mul_sum, dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hkl l k, C.scaleInfoMatrix_posDef.isHermitian.isSymm.apply l k]
      ring
    linarith
  by_contra hc_ne
  have hpos := C.scaleInfoMatrix_posDef.2 (x := Finsupp.equivFunOnFinite.symm c)
    (fun h0 ↦ hc_ne fun i ↦ Finsupp.ext_iff.mp h0 i)
  have hdot : ((Finsupp.equivFunOnFinite.symm c).sum fun i xi ↦
      (Finsupp.equivFunOnFinite.symm c).sum fun j xj ↦
        star xi * C.scaleInfoMatrix i j * xj) = c ⬝ᵥ C.scaleInfoMatrix.mulVec c := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    have hinner (i : n) : ((Finsupp.equivFunOnFinite.symm c).sum fun j xj ↦
        star ((Finsupp.equivFunOnFinite.symm c) i) * C.scaleInfoMatrix i j * xj) =
        ∑ j : n, c i * (C.scaleInfoMatrix i j * c j) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change c i * C.scaleInfoMatrix i j * c j = c i * (C.scaleInfoMatrix i j * c j)
      ring
    simp_rw [hinner]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hdot, hquad] at hpos
  exact lt_irrefl 0 hpos

/-- Dimension of the vertical log-scale subspace: `p = Fintype.card n`. -/
theorem finrank_vertSubspace (C : Matrix.PosDefMatrix n) :
    Module.finrank ℝ (vertSubspace C) = Fintype.card n :=
  finrank_span_eq_card (linearIndependent_verticalScaleDir C)

/-- The horizontal subspace `(vertSubspace C)ᗮ` with respect to the Gaussian Fisher inner
product. -/
def horizSubspace (C : Matrix.PosDefMatrix n) : Submodule ℝ (FisherSym C) :=
  (vertSubspace C)ᗮ

/-- Dimension of the horizontal subspace: `d = p(p - 1) / 2`. -/
theorem finrank_horizSubspace (C : Matrix.PosDefMatrix n) :
    Module.finrank ℝ (horizSubspace C) = Fintype.card n * (Fintype.card n - 1) / 2 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (vertSubspace C)
  change Module.finrank ℝ (vertSubspace C) + Module.finrank ℝ (horizSubspace C) =
    Module.finrank ℝ (FisherSym C) at hsum
  rw [finrank_vertSubspace, finrank_fisherSym] at hsum
  rcases hcard : Fintype.card n with _ | m
  · rw [hcard] at hsum
    simpa using hsum
  · rw [hcard] at hsum
    simp only [Nat.add_sub_cancel] at hsum ⊢
    have h1 : (m + 1) * (m + 1 + 1) = 2 * (m + 1) + (m + 1) * m := by ring
    have h2 : (m + 1) * (m + 1 + 1) / 2 = (m + 1) + (m + 1) * m / 2 := by
      rw [h1, Nat.mul_add_div zero_lt_two]
    omega

private lemma horizontalLift_mem_horizSubspace (C : Matrix.PosDefMatrix n) (U : FisherSym C) :
    (⟨C.horizontalLift U.1, C.isSymm_horizontalLift U.2⟩ : FisherSym C) ∈ horizSubspace C := by
  rw [horizSubspace, Submodule.mem_orthogonal']
  intro w hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨k, rfl⟩
    rw [fisherSym_inner_eq]
    have hsym := C.traceMetric_symm
      (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
          exact C.isSymm_horizontalLift U.2)
      (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
          exact C.isSymm_verticalScaleDir k)
    rw [gaussianFisherMetric_def, hsym, C.traceMetric_verticalScaleDir_horizontalLift k U.2,
      mul_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]

private lemma gaussianFisherMetric_eq_zero_of_mem_vertSubspace_of_mem_horizSubspace
    (C : Matrix.PosDefMatrix n) {V H : FisherSym C}
    (hV : V ∈ vertSubspace C) (hH : H ∈ horizSubspace C) :
    gaussianFisherMetric C V.1 H.1 = 0 :=
  (Submodule.mem_orthogonal _ _).mp hH _ hV

private lemma inner_horizontalLift_eq_of_mem_horizSubspace (C : Matrix.PosDefMatrix n)
    (U : FisherSym C) {H : FisherSym C} (hH : H ∈ horizSubspace C) :
    gaussianFisherMetric C (C.horizontalLift U.1) H.1 = gaussianFisherMetric C U.1 H.1 := by
  let v : FisherSym C :=
    ∑ k : n, (((C.scaleInfoMatrix)⁻¹.mulVec (C.diagInvMul U.1)) k) •
      (⟨C.verticalScaleDir k, C.isSymm_verticalScaleDir k⟩ : FisherSym C)
  have hv_mem : v ∈ vertSubspace C :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have horth : gaussianFisherMetric C v.1 H.1 = 0 :=
    gaussianFisherMetric_eq_zero_of_mem_vertSubspace_of_mem_horizSubspace C hv_mem hH
  have hlhs : U.1 = C.horizontalLift U.1 + v.1 := by
    dsimp only [v]
    rw [C.horizontalLift_def, FisherSym.sum_val]
    simp only [FisherSym.smul_val, sub_add_cancel]
  have hinner_add : gaussianFisherMetric C U.1 H.1 =
      gaussianFisherMetric C (C.horizontalLift U.1) H.1 + gaussianFisherMetric C v.1 H.1 := by
    conv_lhs => rw [hlhs]
    exact (gaussianFisherInnerCore C).add_left
      ⟨C.horizontalLift U.1, C.isSymm_horizontalLift U.2⟩ v H
  rw [horth, add_zero] at hinner_add
  exact hinner_add.symm

/-- Parseval identity for `(1 / 2) g^Q_C(U, U)` in any orthonormal basis of `horizSubspace C`. -/
theorem half_quotientAffineMetric_eq_sum_sq_inner {ι : Type*} [Fintype ι]
    (C : Matrix.PosDefMatrix n)
    (b : OrthonormalBasis ι ℝ (horizSubspace C))
    (U : FisherSym C) :
    (1 / 2 : ℝ) * C.quotientAffineMetric U.1 U.1 =
      ∑ r : ι, gaussianFisherMetric C U.1 (b r : FisherSym C).val ^ 2 := by
  let uH : horizSubspace C := ⟨⟨C.horizontalLift U.1, C.isSymm_horizontalLift U.2⟩,
    horizontalLift_mem_horizSubspace C U⟩
  have hparseval := b.sum_sq_inner_left uH
  have hnorm_sq : ‖uH‖ ^ 2 = (1 / 2 : ℝ) * C.quotientAffineMetric U.1 U.1 := by
    rw [← real_inner_self_eq_norm_sq]
    change gaussianFisherMetric C (C.horizontalLift U.1) (C.horizontalLift U.1) = _
    rw [gaussianFisherMetric_def, C.quotientAffineMetric_eq_traceMetric_horizontalLift U.2 U.2]
  have hterm (r : ι) :
      ⟪uH, b r⟫ = gaussianFisherMetric C U.1 (b r : FisherSym C).val :=
    inner_horizontalLift_eq_of_mem_horizSubspace C U (b r).2
  simp_rw [hterm] at hparseval
  linarith

end FisherInner

end HorizontalParseval

/-! ### 2. Wishart Chi-Squared Law of `(1 / 2) g^Q_C(DΦ(C)(Z), DΦ(C)(Z))` -/

section WishartChiSquared

variable {n Ω' : Type*} [Fintype n] [DecidableEq n]
  [MeasurableSpace Ω'] {P' : Measure Ω'}

/-- A Wishart Gaussian limit vector `Z ~ multivariateGaussian 0 (wishartCovMatrix C)` is
almost surely a symmetric matrix when reshaped via `vecToMat`. -/
theorem ae_isSymm_vecToMat_wishart {C : Matrix n n ℝ} (hC : C.PosSemidef)
    {Z : Ω' → EuclideanSpace ℝ (n × n)}
    (hZ : HasLaw Z (multivariateGaussian 0 (wishartCovMatrix C)) P') :
    ∀ᵐ ω' ∂P', (vecToMat (Z ω')).IsSymm := by
  have hCsym : C.IsSymm := hC.isHermitian.isSymm
  have hpair (i j : n) : ∀ᵐ ω' ∂P', (Z ω').ofLp (i, j) = (Z ω').ofLp (j, i) := by
    let u : EuclideanSpace ℝ (n × n) :=
      WithLp.toLp 2 (fun p : n × n ↦
        (if p = (i, j) then (1 : ℝ) else 0) - (if p = (j, i) then 1 else 0))
    have hlaw_u := hasLaw_inner_right_multivariateGaussian (posSemidef_wishartCovMatrix hC) hZ u
    have hvar_zero : (⟨u.ofLp ⬝ᵥ (wishartCovMatrix C).mulVec u.ofLp,
        (posSemidef_wishartCovMatrix hC).dotProduct_mulVec_nonneg u.ofLp⟩ : ℝ≥0) = 0 := by
      apply NNReal.coe_injective
      change u.ofLp ⬝ᵥ (wishartCovMatrix C).mulVec u.ofLp = 0
      simp only [u, dotProduct, Matrix.mulVec, wishartCovMatrix_apply,
        sub_mul, mul_sub, Finset.sum_sub_distrib,
        ite_mul, zero_mul, one_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hCsym.apply j i]
      ring
    have hgauss0 : gaussianReal ⟪0, u⟫
        (⟨u.ofLp ⬝ᵥ (wishartCovMatrix C).mulVec u.ofLp,
          (posSemidef_wishartCovMatrix hC).dotProduct_mulVec_nonneg u.ofLp⟩ : ℝ≥0) =
        Measure.dirac ⟪0, u⟫ :=
      (congrArg (gaussianReal ⟪0, u⟫) hvar_zero).trans (gaussianReal_zero_var ⟪0, u⟫)
    rw [hgauss0] at hlaw_u
    have hae_zero : ∀ᵐ ω' ∂P', ⟪Z ω', u⟫ = 0 := by
      rcases hlaw_u.aemeasurable with ⟨g, hg_meas, hg_ae⟩
      have hdirac : (P'.map g) {0}ᶜ = 0 := by
        rw [← Measure.map_congr hg_ae, hlaw_u.map_eq,
          Measure.dirac_apply' _ (measurableSet_singleton 0).compl]
        simp
      rw [Measure.map_apply hg_meas (measurableSet_singleton 0).compl] at hdirac
      have hg_zero : ∀ᵐ ω' ∂P', g ω' = 0 := by
        rw [ae_iff]
        exact hdirac
      filter_upwards [hg_ae, hg_zero] with ω' h1 h2
      exact h1.trans h2
    filter_upwards [hae_zero] with ω' hω'
    have hval : ⟪Z ω', u⟫ = (Z ω').ofLp (i, j) - (Z ω').ofLp (j, i) := by
      simp only [u, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        sub_mul, Finset.sum_sub_distrib,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith
  have hall : ∀ᵐ ω' ∂P', ∀ p : n × n, (Z ω').ofLp p = (Z ω').ofLp (p.2, p.1) :=
    ae_all_iff.mpr fun p ↦ hpair p.1 p.2
  filter_upwards [hall] with ω' hω'
  ext i j
  exact hω' (j, i)

/-- Under the Gaussian Wishart limit `Z ~ multivariateGaussian 0 (wishartCovMatrix C)` for
`C ∈ Cor_+(p)`, the quadratic form `(1 / 2) g^Q_C(DΦ(C)(vecToMat Z), DΦ(C)(vecToMat Z))` has the
chi-squared distribution with `d = p(p - 1) / 2` degrees of freedom. -/
theorem hasLaw_half_quotientAffineMetric_corrNormalizeFDeriv_wishart
    (C : Matrix.PosDefCorrMatrix n) {Z : Ω' → EuclideanSpace ℝ (n × n)}
    (hZ : HasLaw Z (multivariateGaussian 0 (wishartCovMatrix (C.val : Matrix n n ℝ))) P') :
    HasLaw
      (fun ω' ↦ (1 / 2 : ℝ) * C.val.quotientAffineMetric
        (corrNormalizeFDeriv (C.val : Matrix n n ℝ) (vecToMat (Z ω')))
        (corrNormalizeFDeriv (C.val : Matrix n n ℝ) (vecToMat (Z ω'))))
      (TauCeti.Probability.chiSquaredMeasure (Fintype.card n * (Fintype.card n - 1) / 2)) P' := by
  let b := stdOrthonormalBasis ℝ (horizSubspace C.val)
  let L : Matrix (Fin (Module.finrank ℝ (horizSubspace C.val))) (n × n) ℝ :=
    Matrix.of fun r (p : n × n) ↦
      ((1 / 2 : ℝ) • ((C.val : Matrix n n ℝ)⁻¹ * (b r : FisherSym C.val).val *
        (C.val : Matrix n n ℝ)⁻¹)) p.2 p.1
  have hL_symm (r : Fin (Module.finrank ℝ (horizSubspace C.val)))
      (v : EuclideanSpace ℝ (n × n)) :
      L.toEuclideanLin v r =
        gaussianFisherMetric C.val (vecToMat v) (b r : FisherSym C.val).val := by
    have hinner : gaussianFisherMetric C.val (vecToMat v) (b r : FisherSym C.val).val =
        (1 / 2 : ℝ) * (((C.val : Matrix n n ℝ)⁻¹ * (b r : FisherSym C.val).val *
          (C.val : Matrix n n ℝ)⁻¹) * vecToMat v).trace := by
      simp only [gaussianFisherMetric_def, Matrix.PosDefMatrix.traceMetric_def]
      congr 1
      rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
      simp only [mul_assoc]
    rw [hinner]
    simp only [L, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, vecToMat_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]
    ring
  have hcov_id : L * wishartCovMatrix (C.val : Matrix n n ℝ) * Lᵀ = 1 := by
    ext r s
    have hCsym : (C.val : Matrix n n ℝ)ᵀ = (C.val : Matrix n n ℝ) := C.val.prop.isHermitian.isSymm
    have hCinv_sym : ((C.val : Matrix n n ℝ)⁻¹)ᵀ = (C.val : Matrix n n ℝ)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hCsym]
    have hBsym (t : Fin (Module.finrank ℝ (horizSubspace C.val))) :
        (b t : FisherSym C.val).valᵀ = (b t : FisherSym C.val).val :=
      (b t).1.2
    let M (t : Fin (Module.finrank ℝ (horizSubspace C.val))) : Matrix n n ℝ :=
      (1 / 2 : ℝ) • ((C.val : Matrix n n ℝ)⁻¹ * (b t : FisherSym C.val).val *
        (C.val : Matrix n n ℝ)⁻¹)
    have hMsym (t : Fin (Module.finrank ℝ (horizSubspace C.val))) : (M t)ᵀ = M t := by
      simp only [M, Matrix.transpose_smul, Matrix.transpose_mul, hCinv_sym, hBsym, mul_assoc]
    have hentry : (L * wishartCovMatrix (C.val : Matrix n n ℝ) * Lᵀ) r s =
        ∑ i : n, ∑ j : n, ∑ u : n, ∑ v : n,
          M r i j * ((C.val : Matrix n n ℝ) i u * (C.val : Matrix n n ℝ) j v +
            (C.val : Matrix n n ℝ) i v * (C.val : Matrix n n ℝ) j u) * M s u v := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, L, Matrix.of_apply,
        wishartCovMatrix_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      have hr_ij : M r j i = M r i j := by
        have := congr_fun (congr_fun (hMsym r) i) j
        simpa [Matrix.transpose_apply] using this
      have hs_uv : M s v u = M s u v := by
        have := congr_fun (congr_fun (hMsym s) u) v
        simpa [Matrix.transpose_apply] using this
      change M r j i * _ * M s v u = M r i j * _ * M s u v
      rw [hr_ij, hs_uv]
    have hsum_tr : (∑ i : n, ∑ j : n, ∑ u : n, ∑ v : n,
          M r i j * ((C.val : Matrix n n ℝ) i u * (C.val : Matrix n n ℝ) j v +
            (C.val : Matrix n n ℝ) i v * (C.val : Matrix n n ℝ) j u) * M s u v) =
        2 * (M r * (C.val : Matrix n n ℝ) * M s * (C.val : Matrix n n ℝ)).trace := by
      have hterm1 : (∑ i : n, ∑ j : n, ∑ u : n, ∑ v : n,
            M r i j * ((C.val : Matrix n n ℝ) i u * (C.val : Matrix n n ℝ) j v) * M s u v) =
          (M r * (C.val : Matrix n n ℝ) * M s * (C.val : Matrix n n ℝ)).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hCs : (C.val : Matrix n n ℝ) i u = (C.val : Matrix n n ℝ) u i := by
          have := congr_fun (congr_fun hCsym u) i
          simpa [Matrix.transpose_apply] using this
        have hMs : M s v u = M s u v := by
          have := congr_fun (congr_fun (hMsym s) u) v
          simpa [Matrix.transpose_apply] using this
        rw [hCs, hMs]
        ring
      have hterm2 : (∑ i : n, ∑ j : n, ∑ u : n, ∑ v : n,
            M r i j * ((C.val : Matrix n n ℝ) i v * (C.val : Matrix n n ℝ) j u) * M s u v) =
          (M r * (C.val : Matrix n n ℝ) * M s * (C.val : Matrix n n ℝ)).trace := by
        have htr_exp : (M r * (C.val : Matrix n n ℝ) * M s * (C.val : Matrix n n ℝ)).trace =
            ∑ i : n, ∑ v : n, ∑ u : n, ∑ j : n,
              M r i j * (C.val : Matrix n n ℝ) j u * M s u v * (C.val : Matrix n n ℝ) v i := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
        rw [htr_exp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hCs : (C.val : Matrix n n ℝ) i v = (C.val : Matrix n n ℝ) v i := by
          have := congr_fun (congr_fun hCsym v) i
          simpa [Matrix.transpose_apply] using this
        rw [hCs]
        ring
      simp only [mul_add, add_mul, Finset.sum_add_distrib]
      rw [hterm1, hterm2]
      ring
    have htr_inner : 2 * (M r * (C.val : Matrix n n ℝ) * M s * (C.val : Matrix n n ℝ)).trace =
        ⟪(b r : FisherSym C.val), (b s : FisherSym C.val)⟫ := by
      have hunit := (Matrix.isUnit_iff_isUnit_det _).mp C.val.prop.isUnit
      have hmul_inv : (C.val : Matrix n n ℝ)⁻¹ * (C.val : Matrix n n ℝ) = 1 :=
        Matrix.nonsing_inv_mul _ hunit
      have hsimp : M r * (C.val : Matrix n n ℝ) * M s * (C.val : Matrix n n ℝ) =
          (1 / 4 : ℝ) • ((C.val : Matrix n n ℝ)⁻¹ * (b r : FisherSym C.val).val *
            (C.val : Matrix n n ℝ)⁻¹ * (b s : FisherSym C.val).val) := by
        simp only [M, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_assoc]
        congr 1
        · norm_num
        · calc
            (C.val : Matrix n n ℝ)⁻¹ * ((b r : FisherSym C.val).val *
                ((C.val : Matrix n n ℝ)⁻¹ * ((C.val : Matrix n n ℝ) *
                  ((C.val : Matrix n n ℝ)⁻¹ * ((b s : FisherSym C.val).val *
                    ((C.val : Matrix n n ℝ)⁻¹ * (C.val : Matrix n n ℝ)))))))
                = (C.val : Matrix n n ℝ)⁻¹ * ((b r : FisherSym C.val).val *
                    (((C.val : Matrix n n ℝ)⁻¹ * (C.val : Matrix n n ℝ)) *
                      ((C.val : Matrix n n ℝ)⁻¹ * ((b s : FisherSym C.val).val *
                        ((C.val : Matrix n n ℝ)⁻¹ * (C.val : Matrix n n ℝ)))))) := by
                  simp only [mul_assoc]
            _ = _ := by simp only [hmul_inv, Matrix.one_mul, Matrix.mul_one]
      rw [hsimp, trace_smul, smul_eq_mul]
      change _ = gaussianFisherMetric C.val (b r : FisherSym C.val).val (b s : FisherSym C.val).val
      rw [gaussianFisherMetric_def, Matrix.PosDefMatrix.traceMetric_def]
      ring
    rw [hentry, hsum_tr, htr_inner]
    have hortho := b.orthonormal
    by_cases hrs : r = s
    · subst hrs
      have h1 : ‖b r‖ = 1 := hortho.1 r
      have h2 : ⟪(b r : FisherSym C.val), (b r : FisherSym C.val)⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, Submodule.norm_coe, h1, one_pow]
      rw [Matrix.one_apply_eq]
      exact h2
    · rw [Matrix.one_apply_ne hrs]
      exact hortho.2 hrs
  have hLZ : HasLaw (fun ω' ↦ L.toEuclideanLin (Z ω'))
      (multivariateGaussian 0
        (1 : Matrix (Fin (Module.finrank ℝ (horizSubspace C.val)))
          (Fin (Module.finrank ℝ (horizSubspace C.val))) ℝ)) P' := by
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (n × n))
      (posSemidef_wishartCovMatrix C.val.prop.posSemidef) L 0
    simp only [map_zero, add_zero, hcov_id] at hmap
    refine ⟨L.toEuclideanLin.toContinuousLinearMap.measurable.comp_aemeasurable
      hZ.aemeasurable, ?_⟩
    have hcomp : (fun ω' ↦ L.toEuclideanLin (Z ω')) =
        (L.toEuclideanLin.toContinuousLinearMap :
          EuclideanSpace ℝ (n × n) → EuclideanSpace ℝ _) ∘ Z := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
      L.toEuclideanLin.toContinuousLinearMap.measurable.aemeasurable hZ.aemeasurable,
      hZ.map_eq]
    exact hmap
  have hsq_law : HasLaw
      (fun ω' ↦ ∑ r : Fin (Module.finrank ℝ (horizSubspace C.val)), (L.toEuclideanLin (Z ω') r) ^ 2)
      (TauCeti.Probability.chiSquaredMeasure (Fintype.card n * (Fintype.card n - 1) / 2)) P' := by
    have hmeas_sq : Measurable
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ (horizSubspace C.val))) ↦
          ∑ r, y r ^ 2) := by
      refine Finset.measurable_sum Finset.univ fun r _ ↦ ?_
      exact (EuclideanSpace.proj (𝕜 := ℝ) r).measurable.pow_const 2
    have hcard : (Fintype.card (Fin (Module.finrank ℝ (horizSubspace C.val))) : ℝ) =
        ((Fintype.card n : ℝ) * ((Fintype.card n : ℝ) - 1) / 2) := by
      simp only [Fintype.card_fin, finrank_horizSubspace]
      set p := Fintype.card n
      cases p with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        have h2 : 2 ∣ (m + 1) * m :=
          Nat.dvd_iff_mod_eq_zero.mpr
            (Nat.even_iff.mp (by simpa using Nat.even_mul_pred_self (m + 1)))
        have h2eq : ((m + 1) * m : ℕ) = 2 * ((m + 1) * m / 2) :=
          (Nat.mul_div_cancel' h2).symm
        have h2r : (((m + 1) * m : ℕ) : ℝ) = 2 * (((m + 1) * m / 2 : ℕ) : ℝ) := by
          exact_mod_cast h2eq
        push_cast at h2r
        linarith
    rw [← hcard]
    refine ⟨hmeas_sq.comp_aemeasurable hLZ.aemeasurable, ?_⟩
    change P'.map ((fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ (horizSubspace C.val))) ↦
      ∑ r, y r ^ 2) ∘ fun ω' ↦ L.toEuclideanLin (Z ω')) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hmeas_sq.aemeasurable hLZ.aemeasurable,
      hLZ.map_eq, TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
      Measure.map_map (by fun_prop) (by fun_prop)]
    have hfn : ((fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ (horizSubspace C.val))) ↦
        ∑ r, y r ^ 2) ∘ WithLp.toLp 2) = fun x ↦ ∑ r, x r ^ 2 := rfl
    have hzero : (fun i : Fin (Module.finrank ℝ (horizSubspace C.val)) ↦
        gaussianReal ((0 : EuclideanSpace ℝ _).ofLp i) 1) = fun _ ↦ gaussianReal 0 1 := rfl
    rw [hfn, hzero, TauCeti.Probability.map_sum_sq_pi_gaussianReal 1]
    simp
  have hae_symm := ae_isSymm_vecToMat_wishart C.val.prop.posSemidef hZ
  refine hsq_law.congr ?_
  filter_upwards [hae_symm] with ω' hω'
  rw [quotientAffineMetric_corrNormalizeFDeriv C hω',
    half_quotientAffineMetric_eq_sum_sq_inner C.val b ⟨vecToMat (Z ω'), hω'⟩]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hL_symm r (Z ω')]

end WishartChiSquared

end Papers.arxiv_2608_27209
