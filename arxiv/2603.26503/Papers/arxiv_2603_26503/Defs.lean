module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Bolte, Edouard Pauwels, Cheik
   Traoré, "The adjoint state method for parametric definable optimization without smoothness
   or uniqueness", arXiv:2603.26503, https://arxiv.org/abs/2603.26503. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Basic
public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Core Definitions for Parametric Definable Adjoint State Method

Defines the canonical Euclidean carriers, nonlinear and conic parametric optimization problems,
constraint qualifications (MFCQ and RCQ), primal/dual solution maps, conservative set-valued
fields, the adjoint state method output set, and standing assumptions for
`arXiv:2603.26503` (2026-04-22 snapshot).

## Main declarations

- `JointSpace`, `toJoint`, `euclToFin`, `euclAddIso`, `jointToFin`: canonical Euclidean `L^2`
  product carriers and linear homeomorphisms / isometries for o-minimal definability.
- `nonposOrthant`, `coneOrthantEq`: proper cones $\mathbb{R}^m_-$ and
  $\mathbb{R}^m_- \times \{0\}^p$.
- `IsDefinableIn`, `IsDefinableFunIn`, `IsDefinableMapIn`, `IsDefinableSetValuedIn`:
  o-minimal definability predicates transported via continuous linear equivalences.
- `IsLocallyBoundedMap`, `HasClosedGraphMap`, `IsInnerSemicontinuousMap`,
  `IsPaperConservativeField`: set-valued regularity and conservative gradient fields.
- `ParamNLP`, `ParamConicProgram`, `ParamNLP.toConic`: parametric optimization problems, active
  sets, Lagrangians, MFCQ/RCQ, primal/dual solution sets, and adjoint state operators.
- `StandingAssumptions`, `SmoothStandingAssumptionsGen`, `SmoothStandingAssumptions`:
  standing hypotheses for the nonsmooth conic and smooth semialgebraic cases.

## Source correspondence

- `paper.tex` (`arXiv:2603.26503`, 2026-04-22 snapshot):
  - Problem (2.1) (`paper.tex:378–384`), Definition 2.1 (`paper.tex:396–402`), Remark 2.2
    (`paper.tex:404–412`), Assumptions 2.3 (`paper.tex:414–428`), Equations (2.5)–(2.6)
    (`paper.tex:430–438`), Method ASM (`paper.tex:449–461`).
  - Definition 3.2 (`paper.tex:603–608`), Definition 3.4 (`paper.tex:639–643`).
  - Problem (4.1) (`paper.tex:668–670`), Definition 4.1 (`paper.tex:678–683`), Assumptions 4.4
    (`paper.tex:715–725`), Equation (4.2) (`paper.tex:736–739`), Equation (4.7)
    (`paper.tex:822–824`), Theorem 4.9 (`paper.tex:833–845`).

## Formalization notes

- Remark 2.2 (`paper.tex:404–412`) omits the complementarity restriction $\lambda_i = 0$ for
  inactive indices $i \notin I(x, \theta)$; `UnrepairedJointMFCQ` records the literal statement
  and `JointMFCQRepaired` records the corrected condition (verified and separated in `ConicKKT`).
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology InnerProductSpace ContDiff BigOperators Pointwise

namespace Papers.arxiv_2603_26503

section EuclideanBridges

/-- Canonical Hilbert product space $\mathbb{R}^n \times \mathbb{R}^q$ endowed with the `L^2`
norm and inner product. -/
abbrev JointSpace (n q : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin q))

/-- Construct an element of `JointSpace n q` from `(x, θ)`. -/
@[expose] def toJoint {n q : ℕ} (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) :
    JointSpace n q :=
  WithLp.toLp 2 (x, θ)

lemma toJoint_def {n q : ℕ} (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) :
    toJoint x θ = WithLp.toLp 2 (x, θ) := by rfl

@[simp, grind =] lemma toJoint_fst {n q : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin q)) : (toJoint x θ).fst = x := by rfl

@[simp, grind =] lemma toJoint_snd {n q : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin q)) : (toJoint x θ).snd = θ := by rfl

@[simp] lemma toJoint_fst_snd {n q : ℕ} (z : JointSpace n q) :
    toJoint z.fst z.snd = z := by rfl

@[simp] lemma toJoint_zero {n q : ℕ} :
    toJoint (0 : EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin q)) = 0 := by rfl

@[simp] lemma toJoint_add {n q : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin q)) :
    toJoint (x₁ + x₂) (θ₁ + θ₂) = toJoint x₁ θ₁ + toJoint x₂ θ₂ := by rfl

@[simp] lemma toJoint_sub {n q : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin q)) :
    toJoint (x₁ - x₂) (θ₁ - θ₂) = toJoint x₁ θ₁ - toJoint x₂ θ₂ := by rfl

@[simp] lemma toJoint_neg {n q : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin q)) :
    toJoint (-x) (-θ) = -toJoint x θ := by rfl

@[simp] lemma toJoint_smul {n q : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin q)) :
    toJoint (c • x) (c • θ) = c • toJoint x θ := by rfl

@[simp] lemma toJoint_inj {n q : ℕ} {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin q)} :
    toJoint x₁ θ₁ = toJoint x₂ θ₂ ↔ x₁ = x₂ ∧ θ₁ = θ₂ := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst (congrArg WithLp.ofLp h), congrArg Prod.snd (congrArg WithLp.ofLp h)⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma toJoint_inner {n q : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin q)) :
    ⟪toJoint x₁ θ₁, toJoint x₂ θ₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪θ₁, θ₂⟫_ℝ :=
  WithLp.prod_inner_apply (toJoint x₁ θ₁) (toJoint x₂ θ₂)

lemma norm_toJoint_sq {n q : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin q)) :
    ‖toJoint x θ‖ ^ 2 = ‖x‖ ^ 2 + ‖θ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, toJoint_inner,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Canonical continuous linear equivalence between `EuclideanSpace ℝ (Fin n)` and
`Fin n → ℝ`. -/
noncomputable def euclToFin (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
  (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearEquiv

lemma euclToFin_def (n : ℕ) :
    euclToFin n = (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearEquiv := by rfl

@[simp, grind =] lemma euclToFin_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    euclToFin n x i = x.ofLp i := by rfl

@[simp, grind =] lemma euclToFin_symm_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    ((euclToFin n).symm v).ofLp i = v i := by rfl

/-- Canonical linear isometry equivalence identifying `WithLp 2 (ℝ^m × ℝ^p)` with
`EuclideanSpace ℝ (Fin (m + p))`. -/
noncomputable def euclAddIso (m p : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (m + p)) :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun (_ : Fin m ⊕ Fin p) ↦ ℝ))).symm

lemma euclAddIso_def (m p : ℕ) :
    euclAddIso m p =
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
        (PiLp.sumPiLpEquivProdLpPiLp 2 (fun (_ : Fin m ⊕ Fin p) ↦ ℝ))).symm := by rfl

@[simp, grind =] lemma euclAddIso_symm_fst {m p : ℕ}
    (z : EuclideanSpace ℝ (Fin (m + p))) (i : Fin m) :
    ((euclAddIso m p).symm z).fst.ofLp i = z.ofLp (Fin.castAdd p i) := by
  rw [euclAddIso_def, LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.trans_apply]
  change ((PiLp.sumPiLpEquivProdLpPiLp 2 (fun (_ : Fin m ⊕ Fin p) ↦ ℝ))
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm) z)).fst.ofLp i =
    z.ofLp (Fin.castAdd p i)
  rfl

@[simp, grind =] lemma euclAddIso_symm_snd {m p : ℕ}
    (z : EuclideanSpace ℝ (Fin (m + p))) (j : Fin p) :
    ((euclAddIso m p).symm z).snd.ofLp j = z.ofLp (Fin.natAdd m j) := by
  rw [euclAddIso_def, LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.trans_apply]
  change ((PiLp.sumPiLpEquivProdLpPiLp 2 (fun (_ : Fin m ⊕ Fin p) ↦ ℝ))
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm) z)).snd.ofLp j =
    z.ofLp (Fin.natAdd m j)
  rfl

@[simp, grind =] lemma euclAddIso_apply_castAdd {m p : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p))) (i : Fin m) :
    (euclAddIso m p z).ofLp (Fin.castAdd p i) = z.fst.ofLp i := by
  have h := euclAddIso_symm_fst (euclAddIso m p z) i
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact h.symm

@[simp, grind =] lemma euclAddIso_apply_natAdd {m p : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p))) (j : Fin p) :
    (euclAddIso m p z).ofLp (Fin.natAdd m j) = z.snd.ofLp j := by
  have h := euclAddIso_symm_snd (euclAddIso m p z) j
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact h.symm

/-- Canonical continuous linear equivalence between `JointSpace n q` and `Fin (n + q) → ℝ`. -/
noncomputable def jointToFin (n q : ℕ) : JointSpace n q ≃L[ℝ] (Fin (n + q) → ℝ) :=
  (euclAddIso n q).toContinuousLinearEquiv.trans (euclToFin (n + q))

lemma jointToFin_def (n q : ℕ) :
    jointToFin n q = (euclAddIso n q).toContinuousLinearEquiv.trans (euclToFin (n + q)) := by rfl

@[simp, grind =] lemma jointToFin_toJoint {n q : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin q)) :
    jointToFin n q (toJoint x θ) = Fin.append x.ofLp θ.ofLp := by
  ext k
  rw [jointToFin_def]
  simp only [ContinuousLinearEquiv.trans_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    euclToFin_apply]
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · rw [euclAddIso_apply_castAdd, toJoint_fst, Fin.append_left]
  · rw [euclAddIso_apply_natAdd, toJoint_snd, Fin.append_right]

@[simp, grind =] lemma jointToFin_symm_append {n q : ℕ} (u : Fin n → ℝ) (v : Fin q → ℝ) :
    (jointToFin n q).symm (Fin.append u v) =
      toJoint ((euclToFin n).symm u) ((euclToFin q).symm v) := by
  apply (jointToFin n q).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, jointToFin_toJoint]
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- Left canonical injection `x ↦ (x, 0)` into `JointSpace n q` as a continuous linear map. -/
noncomputable def inlJoint (n q : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] JointSpace n q :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin q))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin q)))

/-- Right canonical injection `θ ↦ (0, θ)` into `JointSpace n q` as a continuous linear map. -/
noncomputable def inrJoint (n q : ℕ) : EuclideanSpace ℝ (Fin q) →L[ℝ] JointSpace n q :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin q))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin q)))

lemma inlJoint_def (n q : ℕ) :
    inlJoint n q =
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin q))).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin q))) := by rfl

lemma inrJoint_def (n q : ℕ) :
    inrJoint n q =
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin q))).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin q))) := by rfl

@[simp, grind =] lemma inlJoint_apply {n q : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    inlJoint n q x = toJoint x 0 := by rfl

@[simp, grind =] lemma inrJoint_apply {n q : ℕ} (θ : EuclideanSpace ℝ (Fin q)) :
    inrJoint n q θ = toJoint 0 θ := by rfl

lemma hasFDerivAt_toJoint_left {n q : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin q)) :
    HasFDerivAt (fun x' ↦ toJoint x' θ) (inlJoint n q) x := by
  have hEq : (fun x' ↦ toJoint x' θ) = (fun x' ↦ toJoint 0 θ + inlJoint n q x') := by
    funext x'; rw [inlJoint_apply, ← toJoint_add, zero_add, add_zero]
  rw [hEq]
  exact (inlJoint n q).hasFDerivAt.const_add (toJoint 0 θ)

lemma hasFDerivAt_toJoint_right {n q : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin q)) :
    HasFDerivAt (fun θ' ↦ toJoint x θ') (inrJoint n q) θ := by
  have hEq : (fun θ' ↦ toJoint x θ') = (fun θ' ↦ toJoint x 0 + inrJoint n q θ') := by
    funext θ'; rw [inrJoint_apply, ← toJoint_add, add_zero, zero_add]
  rw [hEq]
  exact (inrJoint n q).hasFDerivAt.const_add (toJoint x 0)

/-- Partial Fréchet derivative with respect to `x` of `C : JointSpace n q → E`. -/
noncomputable def partialFDerivX {n q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : JointSpace n q → E) (x : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] E :=
  fderiv ℝ (fun x' ↦ C (toJoint x' θ)) x

/-- Partial Fréchet derivative with respect to `θ` of `C : JointSpace n q → E`. -/
noncomputable def partialFDerivTheta {n q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : JointSpace n q → E) (x : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] E :=
  fderiv ℝ (fun θ' ↦ C (toJoint x θ')) θ

/-- Partial Euclidean gradient with respect to `x` of `F : JointSpace n q → ℝ`. -/
noncomputable def partialGradX {n q : ℕ} (F : JointSpace n q → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin n) :=
  gradient (fun x' ↦ F (toJoint x' θ)) x

/-- Partial Euclidean gradient with respect to `θ` of `F : JointSpace n q → ℝ`. -/
noncomputable def partialGradTheta {n q : ℕ} (F : JointSpace n q → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin q) :=
  gradient (fun θ' ↦ F (toJoint x θ')) θ

/-- Clarke partial subdifferential of `F : JointSpace n q → ℝ` with respect to `x` at `(x, θ)`. -/
noncomputable def partialClarkeSubdiff {n q : ℕ} (F : JointSpace n q → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  VariationalAnalysis.clarkeGradSubdiff (fun x' ↦ F (toJoint x' θ)) x

lemma partialFDerivX_def {n q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : JointSpace n q → E) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) :
    partialFDerivX C x θ = fderiv ℝ (fun x' ↦ C (toJoint x' θ)) x := by rfl

lemma partialFDerivTheta_def {n q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : JointSpace n q → E) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) :
    partialFDerivTheta C x θ = fderiv ℝ (fun θ' ↦ C (toJoint x θ')) θ := by rfl

lemma partialGradX_def {n q : ℕ} (F : JointSpace n q → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) :
    partialGradX F x θ = gradient (fun x' ↦ F (toJoint x' θ)) x := by rfl

lemma partialGradTheta_def {n q : ℕ} (F : JointSpace n q → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) :
    partialGradTheta F x θ = gradient (fun θ' ↦ F (toJoint x θ')) θ := by rfl

lemma partialClarkeSubdiff_def {n q : ℕ} (F : JointSpace n q → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) :
    partialClarkeSubdiff F x θ =
      VariationalAnalysis.clarkeGradSubdiff (fun x' ↦ F (toJoint x' θ)) x := by rfl

@[simp, grind =] lemma mem_partialClarkeSubdiff_iff {n q : ℕ} {F : JointSpace n q → ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} {θ : EuclideanSpace ℝ (Fin q)} :
    v ∈ partialClarkeSubdiff F x θ ↔
      v ∈ VariationalAnalysis.clarkeGradSubdiff (fun x' ↦ F (toJoint x' θ)) x :=
  by rfl

lemma partialFDerivX_eq_comp {n q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : JointSpace n q → E} {x : EuclideanSpace ℝ (Fin n)} {θ : EuclideanSpace ℝ (Fin q)}
    (hC : DifferentiableAt ℝ C (toJoint x θ)) :
    partialFDerivX C x θ = (fderiv ℝ C (toJoint x θ)).comp (inlJoint n q) :=
  (hC.hasFDerivAt.comp x (hasFDerivAt_toJoint_left x θ)).fderiv

lemma partialFDerivTheta_eq_comp {n q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : JointSpace n q → E} {x : EuclideanSpace ℝ (Fin n)} {θ : EuclideanSpace ℝ (Fin q)}
    (hC : DifferentiableAt ℝ C (toJoint x θ)) :
    partialFDerivTheta C x θ = (fderiv ℝ C (toJoint x θ)).comp (inrJoint n q) :=
  (hC.hasFDerivAt.comp θ (hasFDerivAt_toJoint_right x θ)).fderiv

/-- Adjoint of the joint Fréchet derivative splits into the `L^2` pair of the partial adjoints
when `C` is differentiable at `(x, θ)`. -/
theorem fderiv_adjoint_eq_toJoint {n q m : ℕ}
    {C : JointSpace n q → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {θ : EuclideanSpace ℝ (Fin q)}
    (hC : DifferentiableAt ℝ C (toJoint x θ)) (lam : EuclideanSpace ℝ (Fin m)) :
    (fderiv ℝ C (toJoint x θ)).adjoint lam =
      toJoint ((partialFDerivX C x θ).adjoint lam)
        ((partialFDerivTheta C x θ).adjoint lam) := by
  have hpx := partialFDerivX_eq_comp hC
  have hpθ := partialFDerivTheta_eq_comp hC
  apply ext_inner_right ℝ
  intro u
  have hu : u = inlJoint n q u.fst + inrJoint n q u.snd := by
    rw [inlJoint_apply, inrJoint_apply, ← toJoint_add, add_zero, zero_add, toJoint_fst_snd]
  rw [ContinuousLinearMap.adjoint_inner_left, WithLp.prod_inner_apply]
  change ⟪lam, (fderiv ℝ C (toJoint x θ)) u⟫_ℝ =
    ⟪(partialFDerivX C x θ).adjoint lam, u.fst⟫_ℝ +
      ⟪(partialFDerivTheta C x θ).adjoint lam, u.snd⟫_ℝ
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, hpx, hpθ]
  simp only [ContinuousLinearMap.comp_apply]
  conv_lhs => rw [hu, map_add, inner_add_right]

/-- The joint Euclidean gradient of `F` at `(x, θ)` splits into
`(partialGradX F, partialGradTheta F)`. -/
theorem gradient_eq_toJoint {n q : ℕ} {F : JointSpace n q → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {θ : EuclideanSpace ℝ (Fin q)}
    (hF : DifferentiableAt ℝ F (toJoint x θ)) :
    gradient F (toJoint x θ) = toJoint (partialGradX F x θ) (partialGradTheta F x θ) := by
  have hpx : fderiv ℝ (fun x' ↦ F (toJoint x' θ)) x =
      (fderiv ℝ F (toJoint x θ)).comp (inlJoint n q) :=
    (hF.hasFDerivAt.comp x (hasFDerivAt_toJoint_left x θ)).fderiv
  have hpθ : fderiv ℝ (fun θ' ↦ F (toJoint x θ')) θ =
      (fderiv ℝ F (toJoint x θ)).comp (inrJoint n q) :=
    (hF.hasFDerivAt.comp θ (hasFDerivAt_toJoint_right x θ)).fderiv
  apply ext_inner_right ℝ
  intro u
  have hu : u = inlJoint n q u.fst + inrJoint n q u.snd := by
    rw [inlJoint_apply, inrJoint_apply, ← toJoint_add, add_zero, zero_add, toJoint_fst_snd]
  rw [inner_gradient_left, WithLp.prod_inner_apply]
  change (fderiv ℝ F (toJoint x θ)) u =
    ⟪partialGradX F x θ, u.fst⟫_ℝ + ⟪partialGradTheta F x θ, u.snd⟫_ℝ
  rw [partialGradX_def, partialGradTheta_def, inner_gradient_left, inner_gradient_left, hpx, hpθ]
  simp only [ContinuousLinearMap.comp_apply]
  conv_lhs => rw [hu, map_add]

end EuclideanBridges

section ConesAndDefinability

/-- The nonpositive orthant proper cone $\mathbb{R}^m_- \subset \mathbb{R}^m$. -/
noncomputable def nonposOrthant (m : ℕ) : ProperCone ℝ (EuclideanSpace ℝ (Fin m)) :=
  (ProperCone.nonnegOrthant (Fin m)).comap (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))

lemma nonposOrthant_def (m : ℕ) :
    nonposOrthant m =
      (ProperCone.nonnegOrthant (Fin m)).comap
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) := by rfl

@[simp, grind =] lemma mem_nonposOrthant_iff {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ nonposOrthant m ↔ ∀ i, x.ofLp i ≤ 0 := by
  rw [nonposOrthant_def, ProperCone.mem_comap]
  simp only [neg_apply, ContinuousLinearMap.id_apply,
    ProperCone.mem_nonnegOrthant_iff, PiLp.neg_apply, Left.nonneg_neg_iff]

lemma mem_nonposOrthant_polar_iff {m : ℕ} {lam : EuclideanSpace ℝ (Fin m)} :
    lam ∈ (nonposOrthant m).polar ↔ ∀ i, 0 ≤ lam.ofLp i := by
  rw [ProperCone.mem_polar_iff]
  constructor
  · intro h i
    have hx : -(EuclideanSpace.single i (1 : ℝ)) ∈ nonposOrthant m := by
      rw [mem_nonposOrthant_iff]
      intro j
      simp only [PiLp.neg_apply, PiLp.single_apply]
      split_ifs <;> norm_num
    have hle := h _ hx
    rw [inner_neg_left, real_inner_comm, EuclideanSpace.inner_single_right] at hle
    simpa using hle
  · intro hlam x hx
    rw [mem_nonposOrthant_iff] at hx
    rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    exact mul_nonpos_of_nonneg_of_nonpos (hlam i) (hx i)

/-- The closed convex cone $\mathbb{R}^m_- \times \{0\}^p$ embedded in
`EuclideanSpace ℝ (Fin (m + p))`. -/
noncomputable def coneOrthantEq (m p : ℕ) : ProperCone ℝ (EuclideanSpace ℝ (Fin (m + p))) :=
  ((nonposOrthant m).prodLp (⊥ : ProperCone ℝ (EuclideanSpace ℝ (Fin p)))).comap
    (euclAddIso m p).symm.toContinuousLinearMap

lemma coneOrthantEq_def (m p : ℕ) :
    coneOrthantEq m p =
      ((nonposOrthant m).prodLp (⊥ : ProperCone ℝ (EuclideanSpace ℝ (Fin p)))).comap
        (euclAddIso m p).symm.toContinuousLinearMap := by rfl

@[simp, grind =] lemma mem_coneOrthantEq_iff {m p : ℕ} {z : EuclideanSpace ℝ (Fin (m + p))} :
    z ∈ coneOrthantEq m p ↔
      (∀ i : Fin m, z.ofLp (Fin.castAdd p i) ≤ 0) ∧
        (∀ j : Fin p, z.ofLp (Fin.natAdd m j) = 0) := by
  rw [coneOrthantEq_def, ProperCone.mem_comap]
  change ((euclAddIso m p).symm z).fst ∈ nonposOrthant m ∧
      ((euclAddIso m p).symm z).snd ∈ (⊥ : ProperCone ℝ (EuclideanSpace ℝ (Fin p))) ↔ _
  rw [mem_nonposOrthant_iff, ProperCone.mem_bot, PiLp.ext_iff]
  simp only [euclAddIso_symm_fst, euclAddIso_symm_snd, PiLp.zero_apply]

lemma mem_coneOrthantEq_polar_iff {m p : ℕ} {lam : EuclideanSpace ℝ (Fin (m + p))} :
    lam ∈ (coneOrthantEq m p).polar ↔ ∀ i : Fin m, 0 ≤ lam.ofLp (Fin.castAdd p i) := by
  rw [ProperCone.mem_polar_iff]
  constructor
  · intro h i
    have hmem : euclAddIso m p (WithLp.toLp 2 (-(EuclideanSpace.single i (1 : ℝ)), 0)) ∈
        coneOrthantEq m p := by
      rw [mem_coneOrthantEq_iff]
      refine ⟨fun i' ↦ ?_, fun j ↦ by simp⟩
      rw [euclAddIso_apply_castAdd]
      change (-EuclideanSpace.single i (1 : ℝ)).ofLp i' ≤ 0
      simp only [PiLp.neg_apply, PiLp.single_apply]
      split_ifs <;> norm_num
    have hle := h _ hmem
    have heq : euclAddIso m p (WithLp.toLp 2 (-(EuclideanSpace.single i (1 : ℝ)), 0)) =
        -(EuclideanSpace.single (Fin.castAdd p i) (1 : ℝ)) := by
      ext k
      refine Fin.addCases (fun i' ↦ ?_) (fun j ↦ ?_) k
      · simp [Fin.castAdd_inj]
      · have hne : Fin.natAdd m j ≠ Fin.castAdd p i := by
          intro hcon
          have hv := congrArg Fin.val hcon
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
          omega
        simp [hne]
    rw [heq, inner_neg_left, real_inner_comm, EuclideanSpace.inner_single_right] at hle
    simpa using hle
  · intro hlam z hz
    rw [mem_coneOrthantEq_iff] at hz
    rw [PiLp.inner_apply]
    have hsplit := Fin.sum_univ_add (fun k : Fin (m + p) ↦ ⟪z.ofLp k, lam.ofLp k⟫_ℝ)
    rw [hsplit]
    have h1 : ∑ i : Fin m, ⟪z.ofLp (Fin.castAdd p i), lam.ofLp (Fin.castAdd p i)⟫_ℝ ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial]
        exact mul_nonpos_of_nonneg_of_nonpos (hlam i) (hz.1 i)
    have h2 : ∑ j : Fin p, ⟪z.ofLp (Fin.natAdd m j), lam.ofLp (Fin.natAdd m j)⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hz.2 j]
    linarith

/-- Definability of a subset `S ⊆ E` in an o-minimal structure `O` relative to a coordinate
identification `e : E ≃L[ℝ] (Fin d → ℝ)`. -/
def IsDefinableIn {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (O : Real.OMinimalStructure) {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (S : Set E) : Prop :=
  O.IsDefinable (e '' S)

lemma isDefinableIn_def {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (O : Real.OMinimalStructure) {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (S : Set E) :
    IsDefinableIn O e S = O.IsDefinable (e '' S) := by rfl

@[simp, grind =] lemma isDefinableIn_iff {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] {O : Real.OMinimalStructure} {d : ℕ}
    {e : E ≃L[ℝ] (Fin d → ℝ)} {S : Set E} :
    IsDefinableIn O e S ↔ O.IsDefinable (e '' S) :=
  by rfl

/-- Definability of a scalar function `f : E → ℝ` in an o-minimal structure `O`. -/
def IsDefinableFunIn {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (O : Real.OMinimalStructure) {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (f : E → ℝ) : Prop :=
  O.IsDefinableFun Set.univ (fun v ↦ f (e.symm v))

lemma isDefinableFunIn_def {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (O : Real.OMinimalStructure) {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (f : E → ℝ) :
    IsDefinableFunIn O e f = O.IsDefinableFun Set.univ (fun v ↦ f (e.symm v)) := by rfl

@[simp, grind =] lemma isDefinableFunIn_iff {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] {O : Real.OMinimalStructure} {d : ℕ}
    {e : E ≃L[ℝ] (Fin d → ℝ)} {f : E → ℝ} :
    IsDefinableFunIn O e f ↔ O.IsDefinableFun Set.univ (fun v ↦ f (e.symm v)) :=
  by rfl

/-- Definability of a vector-valued map `f : E → F` in an o-minimal structure `O`. -/
def IsDefinableMapIn {E F : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    (O : Real.OMinimalStructure) {d₁ d₂ : ℕ}
    (e₁ : E ≃L[ℝ] (Fin d₁ → ℝ)) (e₂ : F ≃L[ℝ] (Fin d₂ → ℝ)) (f : E → F) : Prop :=
  O.IsDefinableMap Set.univ (fun v ↦ e₂ (f (e₁.symm v)))

lemma isDefinableMapIn_def {E F : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    (O : Real.OMinimalStructure) {d₁ d₂ : ℕ}
    (e₁ : E ≃L[ℝ] (Fin d₁ → ℝ)) (e₂ : F ≃L[ℝ] (Fin d₂ → ℝ)) (f : E → F) :
    IsDefinableMapIn O e₁ e₂ f = O.IsDefinableMap Set.univ (fun v ↦ e₂ (f (e₁.symm v))) := by rfl

@[simp, grind =] lemma isDefinableMapIn_iff {E F : Type*} [TopologicalSpace E]
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    {O : Real.OMinimalStructure} {d₁ d₂ : ℕ} {e₁ : E ≃L[ℝ] (Fin d₁ → ℝ)}
    {e₂ : F ≃L[ℝ] (Fin d₂ → ℝ)} {f : E → F} :
    IsDefinableMapIn O e₁ e₂ f ↔ O.IsDefinableMap Set.univ (fun v ↦ e₂ (f (e₁.symm v))) :=
  by rfl

/-- Definability of a set-valued map `S : E → Set F` in an o-minimal structure `O` via its
graph in `Fin (d₁ + d₂) → ℝ`. -/
def IsDefinableSetValuedIn {E F : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    (O : Real.OMinimalStructure) {d₁ d₂ : ℕ}
    (e₁ : E ≃L[ℝ] (Fin d₁ → ℝ)) (e₂ : F ≃L[ℝ] (Fin d₂ → ℝ)) (S : E → Set F) : Prop :=
  O.IsDefinable {z : Fin (d₁ + d₂) → ℝ |
    e₂.symm (fun j : Fin d₂ ↦ z (Fin.natAdd d₁ j)) ∈
      S (e₁.symm (fun i : Fin d₁ ↦ z (Fin.castAdd d₂ i)))}

lemma isDefinableSetValuedIn_def {E F : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    (O : Real.OMinimalStructure) {d₁ d₂ : ℕ}
    (e₁ : E ≃L[ℝ] (Fin d₁ → ℝ)) (e₂ : F ≃L[ℝ] (Fin d₂ → ℝ)) (S : E → Set F) :
    IsDefinableSetValuedIn O e₁ e₂ S =
      O.IsDefinable {z : Fin (d₁ + d₂) → ℝ |
        e₂.symm (fun j : Fin d₂ ↦ z (Fin.natAdd d₁ j)) ∈
          S (e₁.symm (fun i : Fin d₁ ↦ z (Fin.castAdd d₂ i)))} := by rfl

@[simp, grind =] lemma isDefinableSetValuedIn_iff {E F : Type*} [TopologicalSpace E]
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    {O : Real.OMinimalStructure} {d₁ d₂ : ℕ} {e₁ : E ≃L[ℝ] (Fin d₁ → ℝ)}
    {e₂ : F ≃L[ℝ] (Fin d₂ → ℝ)} {S : E → Set F} :
    IsDefinableSetValuedIn O e₁ e₂ S ↔
      O.IsDefinable {z : Fin (d₁ + d₂) → ℝ |
        e₂.symm (fun j : Fin d₂ ↦ z (Fin.natAdd d₁ j)) ∈
          S (e₁.symm (fun i : Fin d₁ ↦ z (Fin.castAdd d₂ i)))} :=
  by rfl

end ConesAndDefinability

section SetValuedAndConservative

/-- A set-valued map `S : E → Set F` is locally bounded if every point admits a neighborhood
on which all output elements have uniformly bounded norm. -/
def IsLocallyBoundedMap {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F]
    (S : E → Set F) : Prop :=
  ∀ x : E, ∃ U ∈ 𝓝 x, ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ U, ∀ v ∈ S y, ‖v‖ ≤ M

lemma isLocallyBoundedMap_def {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F]
    (S : E → Set F) :
    IsLocallyBoundedMap S =
      ∀ x : E, ∃ U ∈ 𝓝 x, ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ U, ∀ v ∈ S y, ‖v‖ ≤ M := by rfl

@[simp, grind =] lemma isLocallyBoundedMap_iff {E F : Type*} [TopologicalSpace E]
    [NormedAddCommGroup F] {S : E → Set F} :
    IsLocallyBoundedMap S ↔
      ∀ x : E, ∃ U ∈ 𝓝 x, ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ U, ∀ v ∈ S y, ‖v‖ ≤ M :=
  by rfl

/-- A set-valued map `S : E → Set F` has a closed graph in `E × F`. -/
def HasClosedGraphMap {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (S : E → Set F) : Prop :=
  IsClosed {p : E × F | p.2 ∈ S p.1}

lemma hasClosedGraphMap_def {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (S : E → Set F) :
    HasClosedGraphMap S = IsClosed {p : E × F | p.2 ∈ S p.1} := by rfl

@[simp, grind =] lemma hasClosedGraphMap_iff {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] {S : E → Set F} :
    HasClosedGraphMap S ↔ IsClosed {p : E × F | p.2 ∈ S p.1} :=
  by rfl

/-- Sequential inner semicontinuity of a set-valued map `S : E → Set F`. -/
def IsInnerSemicontinuousMap {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (S : E → Set F) : Prop :=
  ∀ (xStar : E) (yStar : F) (xSeq : ℕ → E),
    yStar ∈ S xStar → Tendsto xSeq atTop (𝓝 xStar) →
      ∃ ySeq : ℕ → F, Tendsto ySeq atTop (𝓝 yStar) ∧ ∀ k : ℕ, ySeq k ∈ S (xSeq k)

lemma isInnerSemicontinuousMap_def {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (S : E → Set F) :
    IsInnerSemicontinuousMap S =
      ∀ (xStar : E) (yStar : F) (xSeq : ℕ → E),
        yStar ∈ S xStar → Tendsto xSeq atTop (𝓝 xStar) →
          ∃ ySeq : ℕ → F, Tendsto ySeq atTop (𝓝 yStar) ∧ ∀ k : ℕ, ySeq k ∈ S (xSeq k) := by rfl

@[simp, grind =] lemma isInnerSemicontinuousMap_iff {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] {S : E → Set F} :
    IsInnerSemicontinuousMap S ↔
      ∀ (xStar : E) (yStar : F) (xSeq : ℕ → E),
        yStar ∈ S xStar → Tendsto xSeq atTop (𝓝 xStar) →
          ∃ ySeq : ℕ → F, Tendsto ySeq atTop (𝓝 yStar) ∧ ∀ k : ℕ, ySeq k ∈ S (xSeq k) :=
  by rfl

/-- Conservative set-valued field in the sense of Bolte–Pauwels (Definition 3.2,
`paper.tex:603–608`): `f` is locally Lipschitz, `D` is locally bounded, graph-closed, and
nonempty-valued, and along every Bochner absolutely continuous curve `u : [0, 1] → E`, `f ∘ u`
satisfies the chain rule with `D(u(t))` almost everywhere on `[0, 1]`. -/
def IsPaperConservativeField {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (D : E → Set E) : Prop :=
  LocallyLipschitz f ∧ IsLocallyBoundedMap D ∧ HasClosedGraphMap D ∧
    (∀ x : E, (D x).Nonempty) ∧
    ∀ (u v : ℝ → E), IntervalIntegrable v volume 0 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, u t = u 0 + ∫ s in (0 : ℝ)..t, v s) →
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∀ d ∈ D (u t),
        HasDerivAt (f ∘ u) ⟪v t, d⟫_ℝ t

lemma isPaperConservativeField_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (D : E → Set E) :
    IsPaperConservativeField f D =
      (LocallyLipschitz f ∧ IsLocallyBoundedMap D ∧ HasClosedGraphMap D ∧
        (∀ x : E, (D x).Nonempty) ∧
        ∀ (u v : ℝ → E), IntervalIntegrable v volume 0 1 →
          (∀ t ∈ Set.Icc (0 : ℝ) 1, u t = u 0 + ∫ s in (0 : ℝ)..t, v s) →
          ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∀ d ∈ D (u t),
            HasDerivAt (f ∘ u) ⟪v t, d⟫_ℝ t) := by rfl

@[simp, grind =] lemma isPaperConservativeField_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {D : E → Set E} :
    IsPaperConservativeField f D ↔
      LocallyLipschitz f ∧ IsLocallyBoundedMap D ∧ HasClosedGraphMap D ∧
        (∀ x : E, (D x).Nonempty) ∧
        ∀ (u v : ℝ → E), IntervalIntegrable v volume 0 1 →
          (∀ t ∈ Set.Icc (0 : ℝ) 1, u t = u 0 + ∫ s in (0 : ℝ)..t, v s) →
          ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∀ d ∈ D (u t),
            HasDerivAt (f ∘ u) ⟪v t, d⟫_ℝ t :=
  by rfl

end SetValuedAndConservative

section ParametricPrograms

/-- Parametric nonlinear programming problem with objective `F`, inequality constraints `G ≤ 0`,
and equality constraints `H = 0`. -/
@[ext] structure ParamNLP (n q m p : ℕ) where
  /-- Objective function `F(x, θ)`. -/
  objF : JointSpace n q → ℝ
  /-- Inequality constraint function `G(x, θ) ≤ 0`. -/
  ineqG : JointSpace n q → EuclideanSpace ℝ (Fin m)
  /-- Equality constraint function `H(x, θ) = 0`. -/
  eqH : JointSpace n q → EuclideanSpace ℝ (Fin p)

/-- Active inequality index set `I(x, θ) = {i | g_i(x, θ) = 0}`. -/
def ParamNLP.activeSet {n q m p : ℕ} (P : ParamNLP n q m p)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) : Set (Fin m) :=
  {i : Fin m | (P.ineqG (toJoint x θ)).ofLp i = 0}

lemma ParamNLP.activeSet_def {n q m p : ℕ} (P : ParamNLP n q m p)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) :
    P.activeSet x θ = {i : Fin m | (P.ineqG (toJoint x θ)).ofLp i = 0} := by rfl

@[simp, grind =] lemma ParamNLP.mem_activeSet_iff {n q m p : ℕ} {P : ParamNLP n q m p}
    {x : EuclideanSpace ℝ (Fin n)} {θ : EuclideanSpace ℝ (Fin q)} {i : Fin m} :
    i ∈ P.activeSet x θ ↔ (P.ineqG (toJoint x θ)).ofLp i = 0 :=
  by rfl

/-- Feasibility of `(x, θ)` for `ParamNLP`. -/
def ParamNLP.IsFeasible {n q m p : ℕ} (P : ParamNLP n q m p)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) : Prop :=
  (∀ i : Fin m, (P.ineqG (toJoint x θ)).ofLp i ≤ 0) ∧ P.eqH (toJoint x θ) = 0

lemma ParamNLP.isFeasible_def {n q m p : ℕ} (P : ParamNLP n q m p)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) :
    P.IsFeasible x θ =
      ((∀ i : Fin m, (P.ineqG (toJoint x θ)).ofLp i ≤ 0) ∧ P.eqH (toJoint x θ) = 0) := by rfl

@[simp, grind =] lemma ParamNLP.isFeasible_iff {n q m p : ℕ} {P : ParamNLP n q m p}
    {x : EuclideanSpace ℝ (Fin n)} {θ : EuclideanSpace ℝ (Fin q)} :
    P.IsFeasible x θ ↔
      (∀ i : Fin m, (P.ineqG (toJoint x θ)).ofLp i ≤ 0) ∧ P.eqH (toJoint x θ) = 0 :=
  by rfl

/-- Feasible set-valued map `θ ↦ {x | P.IsFeasible x θ}`. -/
def ParamNLP.feasibleSet {n q m p : ℕ} (P : ParamNLP n q m p)
    (θ : EuclideanSpace ℝ (Fin q)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | P.IsFeasible x θ}

lemma ParamNLP.feasibleSet_def {n q m p : ℕ} (P : ParamNLP n q m p)
    (θ : EuclideanSpace ℝ (Fin q)) : P.feasibleSet θ = {x | P.IsFeasible x θ} := by rfl

@[simp, grind =] lemma ParamNLP.mem_feasibleSet_iff {n q m p : ℕ} {P : ParamNLP n q m p}
    {θ : EuclideanSpace ℝ (Fin q)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.feasibleSet θ ↔ P.IsFeasible x θ :=
  by rfl

/-- Lagrangian `L(x, λ, μ, θ) = F(x, θ) + ⟨λ, G(x, θ)⟩ + ⟨μ, H(x, θ)⟩`. -/
noncomputable def ParamNLP.lagrangian {n q m p : ℕ} (P : ParamNLP n q m p)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (θ : EuclideanSpace ℝ (Fin q)) : ℝ :=
  P.objF (toJoint x θ) + ⟪lam, P.ineqG (toJoint x θ)⟫_ℝ + ⟪mu, P.eqH (toJoint x θ)⟫_ℝ

lemma ParamNLP.lagrangian_def {n q m p : ℕ} (P : ParamNLP n q m p)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (θ : EuclideanSpace ℝ (Fin q)) :
    P.lagrangian x lam mu θ =
      P.objF (toJoint x θ) + ⟪lam, P.ineqG (toJoint x θ)⟫_ℝ + ⟪mu, P.eqH (toJoint x θ)⟫_ℝ := by rfl

/-- Primal solution set `Sol_p(θ)` for `ParamNLP`. -/
def ParamNLP.primalSol {n q m p : ℕ} (P : ParamNLP n q m p)
    (θ : EuclideanSpace ℝ (Fin q)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ P.feasibleSet θ | ∀ x' ∈ P.feasibleSet θ, P.objF (toJoint x θ) ≤ P.objF (toJoint x' θ)}

lemma ParamNLP.primalSol_def {n q m p : ℕ} (P : ParamNLP n q m p)
    (θ : EuclideanSpace ℝ (Fin q)) :
    P.primalSol θ =
      {x ∈ P.feasibleSet θ |
        ∀ x' ∈ P.feasibleSet θ, P.objF (toJoint x θ) ≤ P.objF (toJoint x' θ)} := by rfl

@[simp, grind =] lemma ParamNLP.mem_primalSol_iff {n q m p : ℕ} {P : ParamNLP n q m p}
    {θ : EuclideanSpace ℝ (Fin q)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.primalSol θ ↔
      P.IsFeasible x θ ∧ ∀ x' ∈ P.feasibleSet θ, P.objF (toJoint x θ) ≤ P.objF (toJoint x' θ) :=
  by rfl

/-- Value function `f(θ) = inf {F(x, θ) | P.IsFeasible x θ}` for `ParamNLP`. -/
noncomputable def ParamNLP.valueFun {n q m p : ℕ} (P : ParamNLP n q m p)
    (θ : EuclideanSpace ℝ (Fin q)) : ℝ :=
  sInf ((fun x ↦ P.objF (toJoint x θ)) '' P.feasibleSet θ)

lemma ParamNLP.valueFun_def {n q m p : ℕ} (P : ParamNLP n q m p)
    (θ : EuclideanSpace ℝ (Fin q)) :
    P.valueFun θ = sInf ((fun x ↦ P.objF (toJoint x θ)) '' P.feasibleSet θ) := by rfl

lemma ParamNLP.valueFun_eq_of_mem_primalSol {n q m p : ℕ} {P : ParamNLP n q m p}
    {θ : EuclideanSpace ℝ (Fin q)} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.primalSol θ) :
    P.valueFun θ = P.objF (toJoint x θ) := by
  rw [ParamNLP.valueFun_def]
  have hleast : IsLeast ((fun x' ↦ P.objF (toJoint x' θ)) '' P.feasibleSet θ)
      (P.objF (toJoint x θ)) := by
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    rintro y ⟨x', hx', rfl⟩
    exact hx.2 x' hx'
  exact hleast.csInf_eq

/-- Mangasarian–Fromovitz Constraint Qualification (MFCQ) at `(x, θ)` (Definition 2.1,
`paper.tex:396–402`). -/
def ParamNLP.HasMFCQ {n q m p : ℕ} (P : ParamNLP n q m p)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) : Prop :=
  P.IsFeasible x θ ∧
    ∀ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p)),
      (∀ i ∈ P.activeSet x θ, 0 ≤ lam.ofLp i) →
      (∑ i : Fin m, by
        classical
        exact if i ∈ P.activeSet x θ then
          lam.ofLp i • partialGradX (fun z ↦ (P.ineqG z).ofLp i) x θ
        else 0) + (partialFDerivX P.eqH x θ).adjoint mu = 0 →
      mu = 0 ∧ ∀ i ∈ P.activeSet x θ, lam.ofLp i = 0

lemma ParamNLP.hasMFCQ_def {n q m p : ℕ} (P : ParamNLP n q m p)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) :
    P.HasMFCQ x θ =
      (P.IsFeasible x θ ∧
        ∀ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p)),
          (∀ i ∈ P.activeSet x θ, 0 ≤ lam.ofLp i) →
          (∑ i : Fin m, by
            classical
            exact if i ∈ P.activeSet x θ then
              lam.ofLp i • partialGradX (fun z ↦ (P.ineqG z).ofLp i) x θ
            else 0) + (partialFDerivX P.eqH x θ).adjoint mu = 0 →
          mu = 0 ∧ ∀ i ∈ P.activeSet x θ, lam.ofLp i = 0) := by rfl

@[simp, grind =] lemma ParamNLP.hasMFCQ_iff {n q m p : ℕ} {P : ParamNLP n q m p}
    {x : EuclideanSpace ℝ (Fin n)} {θ : EuclideanSpace ℝ (Fin q)} :
    P.HasMFCQ x θ ↔
      P.IsFeasible x θ ∧
        ∀ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p)),
          (∀ i ∈ P.activeSet x θ, 0 ≤ lam.ofLp i) →
          (∑ i : Fin m, by
            classical
            exact if i ∈ P.activeSet x θ then
              lam.ofLp i • partialGradX (fun z ↦ (P.ineqG z).ofLp i) x θ
            else 0) + (partialFDerivX P.eqH x θ).adjoint mu = 0 →
          mu = 0 ∧ ∀ i ∈ P.activeSet x θ, lam.ofLp i = 0 :=
  by rfl

/-- Literal statement of Remark 2.2 (`paper.tex:404–412`), omitting `λ_i = 0` for inactive
indices. -/
def ParamNLP.UnrepairedJointMFCQ {n q m p : ℕ} (P : ParamNLP n q m p)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) : Prop :=
  ∀ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p)),
    (∀ i ∈ P.activeSet x θ, 0 ≤ lam.ofLp i) →
    (fderiv ℝ P.ineqG (toJoint x θ)).adjoint lam +
      (fderiv ℝ P.eqH (toJoint x θ)).adjoint mu = 0 →
    mu = 0 ∧ ∀ i ∈ P.activeSet x θ, lam.ofLp i = 0

lemma ParamNLP.unrepairedJointMFCQ_def {n q m p : ℕ} (P : ParamNLP n q m p)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) :
    P.UnrepairedJointMFCQ x θ =
      (∀ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p)),
        (∀ i ∈ P.activeSet x θ, 0 ≤ lam.ofLp i) →
        (fderiv ℝ P.ineqG (toJoint x θ)).adjoint lam +
          (fderiv ℝ P.eqH (toJoint x θ)).adjoint mu = 0 →
        mu = 0 ∧ ∀ i ∈ P.activeSet x θ, lam.ofLp i = 0) := by rfl

/-- Repaired joint MFCQ (Remark 2.2, `paper.tex:404–412`) with the complementarity condition
`λ_i = 0` for inactive indices `i ∉ P.activeSet x θ`. -/
def ParamNLP.JointMFCQRepaired {n q m p : ℕ} (P : ParamNLP n q m p)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) : Prop :=
  ∀ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p)),
    (∀ i ∈ P.activeSet x θ, 0 ≤ lam.ofLp i) →
    (∀ i, i ∉ P.activeSet x θ → lam.ofLp i = 0) →
    (fderiv ℝ P.ineqG (toJoint x θ)).adjoint lam +
      (fderiv ℝ P.eqH (toJoint x θ)).adjoint mu = 0 →
    mu = 0 ∧ lam = 0

lemma ParamNLP.jointMFCQRepaired_def {n q m p : ℕ} (P : ParamNLP n q m p)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) :
    P.JointMFCQRepaired x θ =
      (∀ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p)),
        (∀ i ∈ P.activeSet x θ, 0 ≤ lam.ofLp i) →
        (∀ i, i ∉ P.activeSet x θ → lam.ofLp i = 0) →
        (fderiv ℝ P.ineqG (toJoint x θ)).adjoint lam +
          (fderiv ℝ P.eqH (toJoint x θ)).adjoint mu = 0 →
        mu = 0 ∧ lam = 0) := by rfl

/-- Primal-dual KKT solution set `Sol_{pd}(θ)` for smooth `ParamNLP` (Equation (2.6),
`paper.tex:436–440`). -/
def ParamNLP.primalDualSol {n q m p : ℕ} (P : ParamNLP n q m p)
    (θ : EuclideanSpace ℝ (Fin q)) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p)) :=
  {z | z.1 ∈ P.primalSol θ ∧ (∀ i : Fin m, 0 ≤ z.2.1.ofLp i) ∧
    ⟪P.ineqG (toJoint z.1 θ), z.2.1⟫_ℝ = 0 ∧
    partialGradX P.objF z.1 θ + (partialFDerivX P.ineqG z.1 θ).adjoint z.2.1 +
      (partialFDerivX P.eqH z.1 θ).adjoint z.2.2 = 0}

lemma ParamNLP.primalDualSol_def {n q m p : ℕ} (P : ParamNLP n q m p)
    (θ : EuclideanSpace ℝ (Fin q)) :
    P.primalDualSol θ =
      {z | z.1 ∈ P.primalSol θ ∧ (∀ i : Fin m, 0 ≤ z.2.1.ofLp i) ∧
        ⟪P.ineqG (toJoint z.1 θ), z.2.1⟫_ℝ = 0 ∧
        partialGradX P.objF z.1 θ + (partialFDerivX P.ineqG z.1 θ).adjoint z.2.1 +
          (partialFDerivX P.eqH z.1 θ).adjoint z.2.2 = 0} := by rfl

@[simp, grind =] lemma ParamNLP.mem_primalDualSol_iff {n q m p : ℕ} {P : ParamNLP n q m p}
    {θ : EuclideanSpace ℝ (Fin q)} {x : EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin m)} {mu : EuclideanSpace ℝ (Fin p)} :
    (x, lam, mu) ∈ P.primalDualSol θ ↔
      x ∈ P.primalSol θ ∧ (∀ i : Fin m, 0 ≤ lam.ofLp i) ∧
        ⟪P.ineqG (toJoint x θ), lam⟫_ℝ = 0 ∧
        partialGradX P.objF x θ + (partialFDerivX P.ineqG x θ).adjoint lam +
          (partialFDerivX P.eqH x θ).adjoint mu = 0 :=
  by rfl

/-- Adjoint state vector computed by Method ASM (`paper.tex:449–461`) from a primal-dual tuple
`(x, λ, μ)`. -/
noncomputable def ParamNLP.asmMap {n q m p : ℕ} (P : ParamNLP n q m p)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (θ : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin q) :=
  partialGradTheta P.objF x θ + (partialFDerivTheta P.ineqG x θ).adjoint lam +
    (partialFDerivTheta P.eqH x θ).adjoint mu

lemma ParamNLP.asmMap_def {n q m p : ℕ} (P : ParamNLP n q m p)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (θ : EuclideanSpace ℝ (Fin q)) :
    P.asmMap x lam mu θ =
      partialGradTheta P.objF x θ + (partialFDerivTheta P.ineqG x θ).adjoint lam +
        (partialFDerivTheta P.eqH x θ).adjoint mu := by rfl

/-- Set of all possible Method ASM (`paper.tex:449–461`) outputs for `ParamNLP` at parameter
`θ`. -/
def ParamNLP.asmOutputSet {n q m p : ℕ} (P : ParamNLP n q m p)
    (θ : EuclideanSpace ℝ (Fin q)) : Set (EuclideanSpace ℝ (Fin q)) :=
  {u | ∃ (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)),
    (x, lam, mu) ∈ P.primalDualSol θ ∧ u = P.asmMap x lam mu θ}

lemma ParamNLP.asmOutputSet_def {n q m p : ℕ} (P : ParamNLP n q m p)
    (θ : EuclideanSpace ℝ (Fin q)) :
    P.asmOutputSet θ =
      {u | ∃ (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
        (mu : EuclideanSpace ℝ (Fin p)),
        (x, lam, mu) ∈ P.primalDualSol θ ∧ u = P.asmMap x lam mu θ} := by rfl

@[simp, grind =] lemma ParamNLP.mem_asmOutputSet_iff {n q m p : ℕ} {P : ParamNLP n q m p}
    {θ u : EuclideanSpace ℝ (Fin q)} :
    u ∈ P.asmOutputSet θ ↔
      ∃ x lam mu, (x, lam, mu) ∈ P.primalDualSol θ ∧ u = P.asmMap x lam mu θ :=
  by rfl

/-- Parametric conic optimization problem $\inf_{x \in \mathbb{R}^n} \{F(x, \theta) :
C(x, \theta) \in K\}$ (Problem (4.1), `paper.tex:668–670`). -/
@[ext] structure ParamConicProgram (n q m : ℕ) where
  /-- Objective function `F(x, θ)`. -/
  objF : JointSpace n q → ℝ
  /-- Constraint mapping `C(x, θ)`. -/
  conC : JointSpace n q → EuclideanSpace ℝ (Fin m)
  /-- Closed convex cone `K`. -/
  coneK : ProperCone ℝ (EuclideanSpace ℝ (Fin m))

/-- Cast a smooth NLP `ParamNLP n q m p` to a `ParamConicProgram n q (m + p)` with cone
$\mathbb{R}^m_- \times \{0\}^p$ (Lemma 4.3, `paper.tex:697–699`). -/
noncomputable def ParamNLP.toConic {n q m p : ℕ} (P : ParamNLP n q m p) :
    ParamConicProgram n q (m + p) where
  objF := P.objF
  conC := fun z ↦ euclAddIso m p (WithLp.toLp 2 (P.ineqG z, P.eqH z))
  coneK := coneOrthantEq m p

lemma ParamNLP.toConic_objF {n q m p : ℕ} (P : ParamNLP n q m p) :
    P.toConic.objF = P.objF := by rfl

lemma ParamNLP.toConic_conC {n q m p : ℕ} (P : ParamNLP n q m p) :
    P.toConic.conC = fun z ↦ euclAddIso m p (WithLp.toLp 2 (P.ineqG z, P.eqH z)) := by rfl

lemma ParamNLP.toConic_coneK {n q m p : ℕ} (P : ParamNLP n q m p) :
    P.toConic.coneK = coneOrthantEq m p := by rfl

/-- Feasible set `R(θ) = {x | C(x, θ) ∈ K}` of a parametric conic program. -/
def ParamConicProgram.feasibleSet {n q m : ℕ} (P : ParamConicProgram n q m)
    (θ : EuclideanSpace ℝ (Fin q)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | P.conC (toJoint x θ) ∈ P.coneK}

lemma ParamConicProgram.feasibleSet_def {n q m : ℕ} (P : ParamConicProgram n q m)
    (θ : EuclideanSpace ℝ (Fin q)) :
    P.feasibleSet θ = {x | P.conC (toJoint x θ) ∈ P.coneK} := by rfl

@[simp, grind =] lemma ParamConicProgram.mem_feasibleSet_iff {n q m : ℕ}
    {P : ParamConicProgram n q m} {θ : EuclideanSpace ℝ (Fin q)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.feasibleSet θ ↔ P.conC (toJoint x θ) ∈ P.coneK :=
  by rfl

/-- Robinson's Constraint Qualification (RCQ) at `(x, θ)` (Definition 4.1, `paper.tex:678–683`).
-/
def ParamConicProgram.HasRCQ {n q m : ℕ} (P : ParamConicProgram n q m)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) : Prop :=
  P.conC (toJoint x θ) ∈ P.coneK ∧
    ∀ lam : EuclideanSpace ℝ (Fin m), lam ∈ P.coneK.polar →
      ⟪P.conC (toJoint x θ), lam⟫_ℝ = 0 →
      (partialFDerivX P.conC x θ).adjoint lam = 0 → lam = 0

lemma ParamConicProgram.hasRCQ_def {n q m : ℕ} (P : ParamConicProgram n q m)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) :
    P.HasRCQ x θ =
      (P.conC (toJoint x θ) ∈ P.coneK ∧
        ∀ lam : EuclideanSpace ℝ (Fin m), lam ∈ P.coneK.polar →
          ⟪P.conC (toJoint x θ), lam⟫_ℝ = 0 →
          (partialFDerivX P.conC x θ).adjoint lam = 0 → lam = 0) := by rfl

@[simp, grind =] lemma ParamConicProgram.hasRCQ_iff {n q m : ℕ}
    {P : ParamConicProgram n q m} {x : EuclideanSpace ℝ (Fin n)}
    {θ : EuclideanSpace ℝ (Fin q)} :
    P.HasRCQ x θ ↔
      P.conC (toJoint x θ) ∈ P.coneK ∧
        ∀ lam : EuclideanSpace ℝ (Fin m), lam ∈ P.coneK.polar →
          ⟪P.conC (toJoint x θ), lam⟫_ℝ = 0 →
          (partialFDerivX P.conC x θ).adjoint lam = 0 → lam = 0 :=
  by rfl

/-- Conic Lagrangian `L(x, λ, θ) = F(x, θ) + ⟨λ, C(x, θ)⟩`. -/
noncomputable def ParamConicProgram.lagrangian {n q m : ℕ} (P : ParamConicProgram n q m)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin q)) : ℝ :=
  P.objF (toJoint x θ) + ⟪lam, P.conC (toJoint x θ)⟫_ℝ

lemma ParamConicProgram.lagrangian_def {n q m : ℕ} (P : ParamConicProgram n q m)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin q)) :
    P.lagrangian x lam θ = P.objF (toJoint x θ) + ⟪lam, P.conC (toJoint x θ)⟫_ℝ := by rfl

/-- Primal solution map `Sol_p(θ)` for `ParamConicProgram`. -/
def ParamConicProgram.primalSol {n q m : ℕ} (P : ParamConicProgram n q m)
    (θ : EuclideanSpace ℝ (Fin q)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ P.feasibleSet θ | ∀ x' ∈ P.feasibleSet θ, P.objF (toJoint x θ) ≤ P.objF (toJoint x' θ)}

lemma ParamConicProgram.primalSol_def {n q m : ℕ} (P : ParamConicProgram n q m)
    (θ : EuclideanSpace ℝ (Fin q)) :
    P.primalSol θ =
      {x ∈ P.feasibleSet θ |
        ∀ x' ∈ P.feasibleSet θ, P.objF (toJoint x θ) ≤ P.objF (toJoint x' θ)} := by rfl

@[simp, grind =] lemma ParamConicProgram.mem_primalSol_iff {n q m : ℕ}
    {P : ParamConicProgram n q m} {θ : EuclideanSpace ℝ (Fin q)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.primalSol θ ↔
      x ∈ P.feasibleSet θ ∧ ∀ x' ∈ P.feasibleSet θ, P.objF (toJoint x θ) ≤ P.objF (toJoint x' θ) :=
  by rfl

/-- Value function `f(θ) = inf {F(x, θ) | C(x, θ) ∈ K}` of a parametric conic program. -/
noncomputable def ParamConicProgram.valueFun {n q m : ℕ} (P : ParamConicProgram n q m)
    (θ : EuclideanSpace ℝ (Fin q)) : ℝ :=
  sInf ((fun x ↦ P.objF (toJoint x θ)) '' P.feasibleSet θ)

lemma ParamConicProgram.valueFun_def {n q m : ℕ} (P : ParamConicProgram n q m)
    (θ : EuclideanSpace ℝ (Fin q)) :
    P.valueFun θ = sInf ((fun x ↦ P.objF (toJoint x θ)) '' P.feasibleSet θ) := by rfl

lemma ParamConicProgram.valueFun_eq_of_mem_primalSol {n q m : ℕ}
    {P : ParamConicProgram n q m} {θ : EuclideanSpace ℝ (Fin q)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.primalSol θ) :
    P.valueFun θ = P.objF (toJoint x θ) := by
  rw [ParamConicProgram.valueFun_def]
  have hleast : IsLeast ((fun x' ↦ P.objF (toJoint x' θ)) '' P.feasibleSet θ)
      (P.objF (toJoint x θ)) := by
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    rintro y ⟨x', hx', rfl⟩
    exact hx.2 x' hx'
  exact hleast.csInf_eq

lemma ParamConicProgram.valueFun_le_of_mem_feasibleSet {n q m : ℕ}
    {P : ParamConicProgram n q m} {θ : EuclideanSpace ℝ (Fin q)}
    (hne : (P.primalSol θ).Nonempty) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ P.feasibleSet θ) : P.valueFun θ ≤ P.objF (toJoint x θ) := by
  obtain ⟨x₀, hx₀⟩ := hne
  rw [P.valueFun_eq_of_mem_primalSol hx₀]
  exact hx₀.2 x hx

lemma ParamConicProgram.mem_primalSol_iff_eq_valueFun {n q m : ℕ}
    {P : ParamConicProgram n q m} {θ : EuclideanSpace ℝ (Fin q)}
    (hne : (P.primalSol θ).Nonempty) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.primalSol θ ↔ x ∈ P.feasibleSet θ ∧ P.objF (toJoint x θ) = P.valueFun θ := by
  constructor
  · intro hx
    exact ⟨hx.1, (P.valueFun_eq_of_mem_primalSol hx).symm⟩
  · rintro ⟨hx, heq⟩
    exact ⟨hx, fun x' hx' ↦ heq.trans_le (P.valueFun_le_of_mem_feasibleSet hne hx')⟩

lemma ParamNLP.valueFun_le_of_mem_feasibleSet {n q m p : ℕ}
    {P : ParamNLP n q m p} {θ : EuclideanSpace ℝ (Fin q)}
    (hne : (P.primalSol θ).Nonempty) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ P.feasibleSet θ) : P.valueFun θ ≤ P.objF (toJoint x θ) := by
  obtain ⟨x₀, hx₀⟩ := hne
  rw [P.valueFun_eq_of_mem_primalSol hx₀]
  exact hx₀.2 x hx

lemma ParamNLP.mem_primalSol_iff_eq_valueFun {n q m p : ℕ}
    {P : ParamNLP n q m p} {θ : EuclideanSpace ℝ (Fin q)}
    (hne : (P.primalSol θ).Nonempty) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.primalSol θ ↔ P.IsFeasible x θ ∧ P.objF (toJoint x θ) = P.valueFun θ := by
  constructor
  · intro hx
    exact ⟨hx.1, (P.valueFun_eq_of_mem_primalSol hx).symm⟩
  · rintro ⟨hx, heq⟩
    exact ⟨hx, fun x' hx' ↦ heq.trans_le (P.valueFun_le_of_mem_feasibleSet hne hx')⟩

@[simp] lemma ParamNLP.toConic_feasibleSet {n q m p : ℕ} (P : ParamNLP n q m p)
    (θ : EuclideanSpace ℝ (Fin q)) : P.toConic.feasibleSet θ = P.feasibleSet θ := by
  ext x
  simp only [ParamConicProgram.mem_feasibleSet_iff, ParamNLP.toConic_conC, ParamNLP.toConic_coneK,
    mem_coneOrthantEq_iff, euclAddIso_apply_castAdd, euclAddIso_apply_natAdd,
    ParamNLP.mem_feasibleSet_iff, ParamNLP.isFeasible_iff, PiLp.ext_iff, PiLp.zero_apply]
  rfl

@[simp] lemma ParamNLP.toConic_primalSol {n q m p : ℕ} (P : ParamNLP n q m p)
    (θ : EuclideanSpace ℝ (Fin q)) : P.toConic.primalSol θ = P.primalSol θ := by
  ext x
  simp [ParamConicProgram.mem_primalSol_iff, ParamNLP.mem_primalSol_iff, ParamNLP.toConic_objF]

@[simp] lemma ParamNLP.toConic_valueFun {n q m p : ℕ} (P : ParamNLP n q m p)
    (θ : EuclideanSpace ℝ (Fin q)) : P.toConic.valueFun θ = P.valueFun θ := by
  simp [ParamConicProgram.valueFun_def, ParamNLP.valueFun_def, ParamNLP.toConic_objF]

/-- Projection of a joint set-valued field `D_F : JointSpace n q → Set (JointSpace n q)` onto
the primal `x` component. -/
def partialField {n q : ℕ} (D_F : JointSpace n q → Set (JointSpace n q))
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∃ w : EuclideanSpace ℝ (Fin q), toJoint v w ∈ D_F (toJoint x θ)}

lemma partialField_def {n q : ℕ} (D_F : JointSpace n q → Set (JointSpace n q))
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) :
    partialField D_F x θ =
      {v | ∃ w : EuclideanSpace ℝ (Fin q), toJoint v w ∈ D_F (toJoint x θ)} := by rfl

@[simp, grind =] lemma mem_partialField_iff {n q : ℕ}
    {D_F : JointSpace n q → Set (JointSpace n q)}
    {x v : EuclideanSpace ℝ (Fin n)} {θ : EuclideanSpace ℝ (Fin q)} :
    v ∈ partialField D_F x θ ↔ ∃ w : EuclideanSpace ℝ (Fin q), toJoint v w ∈ D_F (toJoint x θ) :=
  by rfl

/-- Set of conic KKT Lagrange multipliers `Mult(x, θ)` relative to conservative field `D_F`
(Equation (4.2)). -/
def ParamConicProgram.multMap {n q m : ℕ} (P : ParamConicProgram n q m)
    (D_F : JointSpace n q → Set (JointSpace n q))
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {lam ∈ P.coneK.polar | ⟪lam, P.conC (toJoint x θ)⟫_ℝ = 0 ∧
    (0 : EuclideanSpace ℝ (Fin n)) ∈
      convexHull ℝ (partialField D_F x θ) +
        ({(partialFDerivX P.conC x θ).adjoint lam} : Set (EuclideanSpace ℝ (Fin n)))}

lemma ParamConicProgram.multMap_def {n q m : ℕ} (P : ParamConicProgram n q m)
    (D_F : JointSpace n q → Set (JointSpace n q))
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) :
    P.multMap D_F x θ =
      {lam ∈ P.coneK.polar | ⟪lam, P.conC (toJoint x θ)⟫_ℝ = 0 ∧
        (0 : EuclideanSpace ℝ (Fin n)) ∈
          convexHull ℝ (partialField D_F x θ) +
            ({(partialFDerivX P.conC x θ).adjoint lam} : Set (EuclideanSpace ℝ (Fin n)))} := by rfl

@[simp, grind =] lemma ParamConicProgram.mem_multMap_iff {n q m : ℕ}
    {P : ParamConicProgram n q m} {D_F : JointSpace n q → Set (JointSpace n q)}
    {x : EuclideanSpace ℝ (Fin n)} {θ : EuclideanSpace ℝ (Fin q)}
    {lam : EuclideanSpace ℝ (Fin m)} :
    lam ∈ P.multMap D_F x θ ↔
      lam ∈ P.coneK.polar ∧ ⟪lam, P.conC (toJoint x θ)⟫_ℝ = 0 ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈
        convexHull ℝ (partialField D_F x θ) +
          ({(partialFDerivX P.conC x θ).adjoint lam} : Set (EuclideanSpace ℝ (Fin n))) :=
  by rfl

/-- Primal-dual solution map `Sol_{pd}(θ)` relative to `D_F`. -/
def ParamConicProgram.primalDualSol {n q m : ℕ} (P : ParamConicProgram n q m)
    (D_F : JointSpace n q → Set (JointSpace n q)) (θ : EuclideanSpace ℝ (Fin q)) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :=
  {p | p.fst ∈ P.primalSol θ ∧ p.snd ∈ P.multMap D_F p.fst θ}

lemma ParamConicProgram.primalDualSol_def {n q m : ℕ} (P : ParamConicProgram n q m)
    (D_F : JointSpace n q → Set (JointSpace n q)) (θ : EuclideanSpace ℝ (Fin q)) :
    P.primalDualSol D_F θ = {p | p.fst ∈ P.primalSol θ ∧ p.snd ∈ P.multMap D_F p.fst θ} := by rfl

@[simp, grind =] lemma ParamConicProgram.mem_primalDualSol_iff {n q m : ℕ}
    {P : ParamConicProgram n q m} {D_F : JointSpace n q → Set (JointSpace n q)}
    {θ : EuclideanSpace ℝ (Fin q)}
    {p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))} :
    p ∈ P.primalDualSol D_F θ ↔ p.fst ∈ P.primalSol θ ∧ p.snd ∈ P.multMap D_F p.fst θ :=
  by rfl

/-- Adjoint state output set `D_f(θ)` (Theorem 4.9, generalized with `D_F`). -/
def ParamConicProgram.asmOutputSet {n q m : ℕ} (P : ParamConicProgram n q m)
    (D_F : JointSpace n q → Set (JointSpace n q)) (θ : EuclideanSpace ℝ (Fin q)) :
    Set (EuclideanSpace ℝ (Fin q)) :=
  {u | ∃ (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)),
    WithLp.toLp 2 (x, lam) ∈ P.primalDualSol D_F θ ∧
    toJoint (0 : EuclideanSpace ℝ (Fin n)) u ∈
      convexHull ℝ (D_F (toJoint x θ)) +
        ({(fderiv ℝ P.conC (toJoint x θ)).adjoint lam} : Set (JointSpace n q))}

lemma ParamConicProgram.asmOutputSet_def {n q m : ℕ} (P : ParamConicProgram n q m)
    (D_F : JointSpace n q → Set (JointSpace n q)) (θ : EuclideanSpace ℝ (Fin q)) :
    P.asmOutputSet D_F θ =
      {u | ∃ (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)),
        WithLp.toLp 2 (x, lam) ∈ P.primalDualSol D_F θ ∧
        toJoint (0 : EuclideanSpace ℝ (Fin n)) u ∈
          convexHull ℝ (D_F (toJoint x θ)) +
            ({(fderiv ℝ P.conC (toJoint x θ)).adjoint lam} : Set (JointSpace n q))} := by rfl

@[simp, grind =] lemma ParamConicProgram.mem_asmOutputSet_iff {n q m : ℕ}
    {P : ParamConicProgram n q m} {D_F : JointSpace n q → Set (JointSpace n q)}
    {θ u : EuclideanSpace ℝ (Fin q)} :
    u ∈ P.asmOutputSet D_F θ ↔
      ∃ (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)),
        WithLp.toLp 2 (x, lam) ∈ P.primalDualSol D_F θ ∧
        toJoint (0 : EuclideanSpace ℝ (Fin n)) u ∈
          convexHull ℝ (D_F (toJoint x θ)) +
            ({(fderiv ℝ P.conC (toJoint x θ)).adjoint lam} : Set (JointSpace n q)) :=
  by rfl

/-- Standing assumptions for the general definable conic adjoint state theorem (Assumptions 4.4). -/
def StandingAssumptions {n q m : ℕ} (P : ParamConicProgram n q m)
    (O : Real.OMinimalStructure) (D_F : JointSpace n q → Set (JointSpace n q)) : Prop :=
  IsPaperConservativeField P.objF D_F ∧
    IsDefinableFunIn O (jointToFin n q) P.objF ∧
    IsDefinableSetValuedIn O (jointToFin n q) (jointToFin n q) D_F ∧
    ContDiff ℝ 1 P.conC ∧
    IsDefinableMapIn O (jointToFin n q) (euclToFin m) P.conC ∧
    IsDefinableIn O (euclToFin m) (P.coneK : Set (EuclideanSpace ℝ (Fin m))) ∧
    (∀ θ x, x ∈ P.feasibleSet θ → P.HasRCQ x θ) ∧
    (∀ θ, (P.primalSol θ).Nonempty) ∧
    IsLocallyBoundedMap P.primalSol

lemma standingAssumptions_def {n q m : ℕ} (P : ParamConicProgram n q m)
    (O : Real.OMinimalStructure) (D_F : JointSpace n q → Set (JointSpace n q)) :
    StandingAssumptions P O D_F =
      (IsPaperConservativeField P.objF D_F ∧
        IsDefinableFunIn O (jointToFin n q) P.objF ∧
        IsDefinableSetValuedIn O (jointToFin n q) (jointToFin n q) D_F ∧
        ContDiff ℝ 1 P.conC ∧
        IsDefinableMapIn O (jointToFin n q) (euclToFin m) P.conC ∧
        IsDefinableIn O (euclToFin m) (P.coneK : Set (EuclideanSpace ℝ (Fin m))) ∧
        (∀ θ x, x ∈ P.feasibleSet θ → P.HasRCQ x θ) ∧
        (∀ θ, (P.primalSol θ).Nonempty) ∧
        IsLocallyBoundedMap P.primalSol) := by rfl

@[simp, grind =] lemma standingAssumptions_iff {n q m : ℕ} {P : ParamConicProgram n q m}
    {O : Real.OMinimalStructure} {D_F : JointSpace n q → Set (JointSpace n q)} :
    StandingAssumptions P O D_F ↔
      IsPaperConservativeField P.objF D_F ∧
        IsDefinableFunIn O (jointToFin n q) P.objF ∧
        IsDefinableSetValuedIn O (jointToFin n q) (jointToFin n q) D_F ∧
        ContDiff ℝ 1 P.conC ∧
        IsDefinableMapIn O (jointToFin n q) (euclToFin m) P.conC ∧
        IsDefinableIn O (euclToFin m) (P.coneK : Set (EuclideanSpace ℝ (Fin m))) ∧
        (∀ θ x, x ∈ P.feasibleSet θ → P.HasRCQ x θ) ∧
        (∀ θ, (P.primalSol θ).Nonempty) ∧
        IsLocallyBoundedMap P.primalSol :=
  by rfl

/-- Smooth definable standing assumptions for `ParamNLP` over an arbitrary o-minimal structure `O`.
-/
def SmoothStandingAssumptionsGen {n q m p : ℕ} (P : ParamNLP n q m p)
    (O : Real.OMinimalStructure) : Prop :=
  ContDiff ℝ 1 P.objF ∧
    ContDiff ℝ 1 P.ineqG ∧
    ContDiff ℝ 1 P.eqH ∧
    IsDefinableFunIn O (jointToFin n q) P.objF ∧
    IsDefinableMapIn O (jointToFin n q) (euclToFin m) P.ineqG ∧
    IsDefinableMapIn O (jointToFin n q) (euclToFin p) P.eqH ∧
    (∀ θ x, P.IsFeasible x θ → P.HasMFCQ x θ) ∧
    (∀ θ, (P.primalSol θ).Nonempty) ∧
    IsLocallyBoundedMap P.primalSol

lemma smoothStandingAssumptionsGen_def {n q m p : ℕ} (P : ParamNLP n q m p)
    (O : Real.OMinimalStructure) :
    SmoothStandingAssumptionsGen P O =
      (ContDiff ℝ 1 P.objF ∧
        ContDiff ℝ 1 P.ineqG ∧
        ContDiff ℝ 1 P.eqH ∧
        IsDefinableFunIn O (jointToFin n q) P.objF ∧
        IsDefinableMapIn O (jointToFin n q) (euclToFin m) P.ineqG ∧
        IsDefinableMapIn O (jointToFin n q) (euclToFin p) P.eqH ∧
        (∀ θ x, P.IsFeasible x θ → P.HasMFCQ x θ) ∧
        (∀ θ, (P.primalSol θ).Nonempty) ∧
        IsLocallyBoundedMap P.primalSol) := by rfl

@[simp, grind =] lemma smoothStandingAssumptionsGen_iff {n q m p : ℕ} {P : ParamNLP n q m p}
    {O : Real.OMinimalStructure} :
    SmoothStandingAssumptionsGen P O ↔
      ContDiff ℝ 1 P.objF ∧
        ContDiff ℝ 1 P.ineqG ∧
        ContDiff ℝ 1 P.eqH ∧
        IsDefinableFunIn O (jointToFin n q) P.objF ∧
        IsDefinableMapIn O (jointToFin n q) (euclToFin m) P.ineqG ∧
        IsDefinableMapIn O (jointToFin n q) (euclToFin p) P.eqH ∧
        (∀ θ x, P.IsFeasible x θ → P.HasMFCQ x θ) ∧
        (∀ θ, (P.primalSol θ).Nonempty) ∧
        IsLocallyBoundedMap P.primalSol :=
  by rfl

/-- Standing assumptions for the smooth semialgebraic case (Assumptions 2.3). -/
def SmoothStandingAssumptions {n q m p : ℕ} (P : ParamNLP n q m p) : Prop :=
  SmoothStandingAssumptionsGen P Real.semialgebraicOMinimalStructure

lemma smoothStandingAssumptions_def {n q m p : ℕ} (P : ParamNLP n q m p) :
    SmoothStandingAssumptions P =
      SmoothStandingAssumptionsGen P Real.semialgebraicOMinimalStructure := by rfl

@[simp, grind =] lemma smoothStandingAssumptions_iff {n q m p : ℕ} {P : ParamNLP n q m p} :
    SmoothStandingAssumptions P ↔
      SmoothStandingAssumptionsGen P Real.semialgebraicOMinimalStructure :=
  by rfl

end ParametricPrograms

end Papers.arxiv_2603_26503
