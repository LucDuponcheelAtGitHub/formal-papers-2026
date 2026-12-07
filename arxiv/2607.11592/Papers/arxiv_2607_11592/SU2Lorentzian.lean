module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Z. Ali, Yu. L. Sachkov, "The Lorentzian
   Problem on the Group $SU(2)$", arXiv:2607.11592, https://arxiv.org/abs/2607.11592. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.Lorentzian.LipschitzCausal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2607_11592.SU2Manifold
public import TauCeti.Geometry.Lie.Exponential.Basic
public import TauCeti.Geometry.Lie.Tangent.LeftInvariantDerivation
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Exponential
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Lie.IntegralCurve
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature

/-!
# The Lorentzian Problem on $SU(2)$: Pauli Frame, Metric, and Controls

Left-invariant Lorentzian geometry and control system on $\mathrm{SU}(2)$ (`TauCeti.SU2`),
building on `Papers.«arxiv-2607.11592».SU2Manifold`:
1. Left-invariant Pauli frame `pauliFrame` ($X_1, X_2, X_3$), commutation relations, matrix
   exponential formulas, and entry/real-coordinate ODE bridge (`hasDerivAt_su2_realCoords_iff`).
2. Left-invariant Lorentzian metric `su2LorentzianMetric` of signature $(2, 1)$, time orientation
   `su2TimeOrientation`, and Levi-Civita connection `su2LeviCivita`.
3. Admissible controls (`IsAdmissibleControlVec`), controlled trajectories
   (`IsSmoothControlledCurveOn`, `IsControlledCurveOn`), Lorentzian arc length
   (`su2LorentzianLength`), and local coordinate chart `su2RealChartCoord`.

## Main declarations

* `Papers.«arxiv-2607.11592».pauliFrame`, `Papers.«arxiv-2607.11592».pauliVectorField`
* `Papers.«arxiv-2607.11592».su2LorentzianMetric`,
  `Papers.«arxiv-2607.11592».isLorentzianMetric_su2`
* `Papers.«arxiv-2607.11592».su2TimeOrientation`, `Papers.«arxiv-2607.11592».su2LeviCivita`,
  `Papers.«arxiv-2607.11592».isLeviCivitaConnection_su2`
* `Papers.«arxiv-2607.11592».IsAdmissibleControlVec`,
  `Papers.«arxiv-2607.11592».IsSmoothControlledCurveOn`,
  `Papers.«arxiv-2607.11592».IsControlledCurveOn`,
  `Papers.«arxiv-2607.11592».su2LorentzianLength`,
  `Papers.«arxiv-2607.11592».su2RealChartCoord`

## Source correspondence

* `main.tex` (`arXiv:2607.11592v1`), Section 1
  (Equations (1)--(4), `main.tex:124--128`).

## Formalization notes

None.
-/

public section

open Bundle FiberBundle Filter MeasureTheory Metric Set Topology VectorField
open scoped ContDiff Manifold Matrix

noncomputable section

namespace Papers.arxiv_2607_11592

open TauCeti TauCeti.Lie TauCeti.Manifold
open scoped Papers.arxiv_2607_11592

/-! ### 1. Matrix Topology Bridge for Exponential Calculations -/

section MatrixTopBridge
open scoped Matrix.Norms.Operator
private abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ
private abbrev piMatTop : TopologicalSpace M₂ := inferInstance
private abbrev piMatTopRing : @IsTopologicalRing M₂ piMatTop _ := inferInstance
private theorem matrix_linftyOpTopologicalSpace_eq_pi :
    Matrix.linftyOpTopologicalSpace (m := Fin 2) (n := Fin 2) (α := ℂ) = piMatTop := by
  let e : (Fin 2 → Fin 2 → ℂ) ≃ₗ[ℝ] M₂ :=
    ⟨⟨⟨Matrix.of, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun A i j ↦ A i j, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let T₁ := Matrix.linftyOpTopologicalSpace (m := Fin 2) (n := Fin 2) (α := ℂ)
  have hc1 : @Continuous M₂ M₂ T₁ piMatTop id := by
    let _ : TopologicalSpace M₂ := T₁
    let _ : NormedAddCommGroup M₂ := Matrix.linftyOpNormedAddCommGroup
    let _ : NormedSpace ℝ M₂ := Matrix.linftyOpNormedSpace; let _ := Module.Finite.equiv e
    exact continuous_pi fun i ↦ continuous_pi fun j ↦ LinearMap.continuous_of_finiteDimensional
      ({ toFun := fun A : M₂ ↦ A i j, map_add' := fun _ _ ↦ rfl,
         map_smul' := fun _ _ ↦ rfl } : M₂ →ₗ[ℝ] ℂ)
  have hc2 : @Continuous M₂ M₂ piMatTop T₁ id := by
    let _ : TopologicalSpace M₂ := T₁
    let _ : NormedAddCommGroup M₂ := Matrix.linftyOpNormedAddCommGroup
    let _ : NormedSpace ℝ M₂ := Matrix.linftyOpNormedSpace
    exact LinearMap.continuous_of_finiteDimensional (e.toLinearMap : (Fin 2 → Fin 2 → ℂ) →ₗ[ℝ] M₂)
  exact TopologicalSpace.ext_iff.mpr fun s ↦
    ⟨fun hs ↦ hc2.isOpen_preimage s hs, fun hs ↦ hc1.isOpen_preimage s hs⟩
private theorem matrix_exp_of_top_eq {T₁ T₂ : TopologicalSpace M₂} (hT : T₁ = T₂)
    (hR₁ : @IsTopologicalRing M₂ T₁ _) (hR₂ : @IsTopologicalRing M₂ T₂ _) (A : M₂) :
    @NormedSpace.exp M₂ _ T₁ hR₁ A = @NormedSpace.exp M₂ _ T₂ hR₂ A := by subst hT; rfl
private theorem matrix_exp_linfty_eq_pi (A : M₂) :
    @NormedSpace.exp M₂ _ (Matrix.linftyOpTopologicalSpace (m := Fin 2) (n := Fin 2) (α := ℂ)) _ A =
      @NormedSpace.exp M₂ _ piMatTop piMatTopRing A :=
  matrix_exp_of_top_eq matrix_linftyOpTopologicalSpace_eq_pi
    (by let _ := Matrix.linftyOpTopologicalSpace (m := Fin 2) (n := Fin 2) (α := ℂ)
        let _ : NormedRing M₂ := Matrix.linftyOpNormedRing; infer_instance) piMatTopRing A
end MatrixTopBridge

/-! ### 2. Left-Invariant Pauli Frame, Exponential, and Matrix ODE Bridge -/

/-- Left-invariant derivation `pauliDeriv (Pi.single j 1)` on `SU2` corresponding to the
$j$-th Pauli basis element ($X_1, X_2, X_3$ indexed by `0, 1, 2 : Fin 3`). -/
def pauliFrameDeriv (j : Fin 3) : LeftInvariantDerivation 𝓘(ℝ, Fin 3 → ℝ) SU2 :=
  pauliDeriv (Pi.single j 1)

/-- Cyclic bracket relation $\lbrack X_1, X_2 \rbrack = X_3$ on Pauli derivations. -/
@[simp] theorem lie_pauliFrameDeriv_zero_one :
    ⁅pauliFrameDeriv 0, pauliFrameDeriv 1⁆ = pauliFrameDeriv 2 := by
  simp only [pauliFrameDeriv, pauliDeriv_lie]; congr 1; ext i; fin_cases i <;> simp [cross_apply]

/-- Cyclic bracket relation $\lbrack X_3, X_1 \rbrack = X_2$ on Pauli derivations. -/
@[simp] theorem lie_pauliFrameDeriv_two_zero :
    ⁅pauliFrameDeriv 2, pauliFrameDeriv 0⁆ = pauliFrameDeriv 1 := by
  simp only [pauliFrameDeriv, pauliDeriv_lie]; congr 1; ext i; fin_cases i <;> simp [cross_apply]

/-- Cyclic bracket relation $\lbrack X_2, X_3 \rbrack = X_1$ on Pauli derivations. -/
@[simp] theorem lie_pauliFrameDeriv_one_two :
    ⁅pauliFrameDeriv 1, pauliFrameDeriv 2⁆ = pauliFrameDeriv 0 := by
  simp only [pauliFrameDeriv, pauliDeriv_lie]; congr 1; ext i; fin_cases i <;> simp [cross_apply]

/-- Linear equivalence from $\mathbb{R}^3$ to the group Lie algebra $T_1 \mathrm{SU}(2)$
induced by `pauliDeriv`. -/
def pauliTangentEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ, Fin 3 → ℝ) SU2 :=
  pauliDeriv.trans (leftInvariantDerivationEquivGroupLieAlgebra
    (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, Fin 3 → ℝ)) (n := ∞) (by simp) (1 : SU2)))

/-- The tangent vector at `1 : SU2` corresponding to `x : Fin 3 → ℝ`. -/
def pauliTangent (x : Fin 3 → ℝ) : GroupLieAlgebra 𝓘(ℝ, Fin 3 → ℝ) SU2 := pauliTangentEquiv x

/-- The Lie bracket on `pauliTangent` agrees with the cross product on $\mathbb{R}^3$. -/
@[simp] theorem pauliTangent_lie (x y : Fin 3 → ℝ) :
    ⁅pauliTangent x, pauliTangent y⁆ = pauliTangent (x ⨯₃ y) := by
  simp only [pauliTangent, pauliTangentEquiv, LinearEquiv.trans_apply]
  let h1 := ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, Fin 3 → ℝ)) (n := ∞) (by simp) (1 : SU2)
  have hm := (leftInvariantDerivationLieEquivGroupLieAlgebra h1).map_lie
    (pauliDeriv x) (pauliDeriv y)
  simpa only [leftInvariantDerivationLieEquivGroupLieAlgebra_apply, pauliDeriv_lie] using hm.symm

/-- Left-invariant vector field on `SU2` generated by `x : Fin 3 → ℝ`. -/
def pauliVectorField (x : Fin 3 → ℝ) (q : SU2) : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q :=
  mulInvariantVectorField (pauliTangent x) q

/-- The $j$-th left-invariant Pauli frame vector field ($X_1, X_2, X_3$ for `j = 0, 1, 2`). -/
def pauliFrame (j : Fin 3) (q : SU2) : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q :=
  pauliVectorField (Pi.single j 1) q

/-- Evaluating `pauliVectorField` at `0` yields the zero tangent vector. -/
@[simp] theorem pauliVectorField_zero (q : SU2) : pauliVectorField 0 q = 0 := by
  have h : pauliVectorField (0 : Fin 3 → ℝ) = 0 := by
    unfold pauliVectorField pauliTangent; rw [map_zero]; ext g; simp [mulInvariantVectorField]; rfl
  exact congrFun h q

/-- Additivity of `pauliVectorField x q` in `x`. -/
@[simp] theorem pauliVectorField_add (x y : Fin 3 → ℝ) (q : SU2) :
    pauliVectorField (x + y) q = pauliVectorField x q + pauliVectorField y q := by
  have h : pauliVectorField (x + y) = pauliVectorField x + pauliVectorField y := by
    unfold pauliVectorField pauliTangent; rw [map_add, mulInvariantVectorField_add]
  exact congrFun h q

/-- Real homogeneity of `pauliVectorField x q` in `x`. -/
@[simp] theorem pauliVectorField_smul (c : ℝ) (x : Fin 3 → ℝ) (q : SU2) :
    pauliVectorField (c • x) q = c • pauliVectorField x q := by
  have h : pauliVectorField (c • x) = c • pauliVectorField x := by
    unfold pauliVectorField pauliTangent; rw [map_smul, mulInvariantVectorField_smul]
  exact congrFun h q

/-- Expansion of `pauliVectorField x q` in the left-invariant frame `pauliFrame`. -/
theorem pauliVectorField_eq_sum (x : Fin 3 → ℝ) (q : SU2) :
    pauliVectorField x q = ∑ j : Fin 3, x j • pauliFrame j q := by
  have hx : x = ∑ j : Fin 3, x j • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  let φ : (Fin 3 → ℝ) →ₗ[ℝ] TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q :=
    { toFun := fun v ↦ pauliVectorField v q, map_add' := fun v w ↦ pauliVectorField_add v w q,
      map_smul' := fun c v ↦ pauliVectorField_smul c v q }
  conv_lhs => rw [hx]
  simpa only [φ, pauliFrame, map_smul, LinearMap.coe_mk, AddHom.coe_mk] using
    map_sum φ (fun j ↦ x j • Pi.single j (1 : ℝ)) Finset.univ

/-- Smoothness of `pauliVectorField x` as a section of the tangent bundle of `SU2`. -/
theorem contMDiff_pauliVectorField (x : Fin 3 → ℝ) :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓘(ℝ, Fin 3 → ℝ)).tangent ∞ (T% (pauliVectorField x)) :=
  contMDiff_mulInvariantVectorField_infty (pauliTangent x)

/-- Smoothness of each frame vector field `pauliFrame j`. -/
theorem contMDiff_pauliFrame (j : Fin 3) :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓘(ℝ, Fin 3 → ℝ)).tangent ∞ (T% (pauliFrame j)) :=
  contMDiff_pauliVectorField (Pi.single j 1)

/-- Manifold Lie bracket of `pauliVectorField x` and `pauliVectorField y`. -/
@[simp] theorem mlieBracket_pauliVectorField (x y : Fin 3 → ℝ) :
    mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (pauliVectorField x) (pauliVectorField y) =
      pauliVectorField (x ⨯₃ y) := by
  have hfun (z : Fin 3 → ℝ) : pauliVectorField z = mulInvariantVectorField (pauliTangent z) := rfl
  rw [hfun x, hfun y, hfun (x ⨯₃ y), ← mulInvariantVector_mlieBracket,
    ← GroupLieAlgebra.bracket_def, pauliTangent_lie]

/-- Manifold Lie bracket relation $\lbrack X_1, X_2 \rbrack = X_3$ on `pauliFrame`. -/
@[simp] theorem mlieBracket_pauliFrame_zero_one :
    mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (pauliFrame 0) (pauliFrame 1) = pauliFrame 2 := by
  have hf (j : Fin 3) : pauliFrame j = pauliVectorField (Pi.single j 1) := rfl
  rw [hf 0, hf 1, hf 2, mlieBracket_pauliVectorField]; congr 1; ext i
  fin_cases i <;> simp [cross_apply]

/-- Manifold Lie bracket relation $\lbrack X_3, X_1 \rbrack = X_2$ on `pauliFrame`. -/
@[simp] theorem mlieBracket_pauliFrame_two_zero :
    mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (pauliFrame 2) (pauliFrame 0) = pauliFrame 1 := by
  have hf (j : Fin 3) : pauliFrame j = pauliVectorField (Pi.single j 1) := rfl
  rw [hf 2, hf 0, hf 1, mlieBracket_pauliVectorField]; congr 1; ext i
  fin_cases i <;> simp [cross_apply]

/-- Manifold Lie bracket relation $\lbrack X_2, X_3 \rbrack = X_1$ on `pauliFrame`. -/
@[simp] theorem mlieBracket_pauliFrame_one_two :
    mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (pauliFrame 1) (pauliFrame 2) = pauliFrame 0 := by
  have hf (j : Fin 3) : pauliFrame j = pauliVectorField (Pi.single j 1) := rfl
  rw [hf 1, hf 2, hf 0, mlieBracket_pauliVectorField]; congr 1; ext i
  fin_cases i <;> simp [cross_apply]

private theorem tangentSpaceCast_mfderiv_eq {a b : SU2} (hab : a = b) (f : SU2 → SU2)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) a) :
    tangentSpaceCast 𝓘(ℝ, Fin 3 → ℝ) (f a) (f b) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) f a v) =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) f b (tangentSpaceCast 𝓘(ℝ, Fin 3 → ℝ) a b v) := by
  subst hab; rfl
private theorem tangentSpaceCast_comp_congr {a b c d : SU2} (h1 : a = b) (h2 : b = c)
    (hd : d = b) {f g : SU2 → SU2} (hfg : f = g) (x : SU2) (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    tangentSpaceCast 𝓘(ℝ, Fin 3 → ℝ) b c (tangentSpaceCast 𝓘(ℝ, Fin 3 → ℝ) a b
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) f x v)) =
      tangentSpaceCast 𝓘(ℝ, Fin 3 → ℝ) d c (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) g x v) := by
  subst hfg; subst h1; subst hd; subst h2; rfl
private theorem tangentSpaceCast_mfderiv_congr_id {f : SU2 → SU2} (hf : f = id)
    (a : SU2) (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) a) :
    tangentSpaceCast 𝓘(ℝ, Fin 3 → ℝ) (f a) a (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) f a v) =
      v := by subst hf; simp; rfl
private def tangentPullToOne (q : SU2) (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q) :
    GroupLieAlgebra 𝓘(ℝ, Fin 3 → ℝ) SU2 :=
  tangentSpaceCast 𝓘(ℝ, Fin 3 → ℝ) (q⁻¹ * q) 1
    (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (q⁻¹ * ·) q v)
private theorem tangentPullToOne_mulInvariant (q : SU2) (w : GroupLieAlgebra 𝓘(ℝ, Fin 3 → ℝ) SU2) :
    tangentPullToOne q (mulInvariantVectorField w q) = w := by
  have hc := tangentSpaceCast_mfderiv_eq (mul_one q) (q⁻¹ * ·)
    (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (q * ·) 1 w)
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, Fin 3 → ℝ)) (I' := 𝓘(ℝ, Fin 3 → ℝ))
    (I'' := 𝓘(ℝ, Fin 3 → ℝ)) (1 : SU2) (mdifferentiableAt_mul_left (a := q⁻¹) (b := q * 1))
    (mdifferentiableAt_mul_left (a := q) (b := 1))
  have h1 : tangentPullToOne q (tangentSpaceCast 𝓘(ℝ, Fin 3 → ℝ) (q * 1) q
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (q * ·) 1 w)) =
      tangentSpaceCast 𝓘(ℝ, Fin 3 → ℝ) (q⁻¹ * q) 1
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ((q⁻¹ * ·) ∘ (q * ·)) 1 w) := by
    change tangentSpaceCast 𝓘(ℝ, Fin 3 → ℝ) (q⁻¹ * q) 1 (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
      (q⁻¹ * ·) q (tangentSpaceCast 𝓘(ℝ, Fin 3 → ℝ) (q * 1) q
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (q * ·) 1 w))) = _
    rw [← hc, ← ContinuousLinearMap.comp_apply, ← hcomp]
    exact tangentSpaceCast_comp_congr (congrArg (q⁻¹ * ·) (mul_one q))
      (inv_mul_cancel q) rfl rfl 1 w
  change tangentPullToOne q (tangentSpaceCast 𝓘(ℝ, Fin 3 → ℝ) (q * 1) q
    (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (q * ·) 1 w)) = w
  rw [h1]; exact tangentSpaceCast_mfderiv_congr_id (funext fun y ↦ inv_mul_cancel_left q y) 1 w

/-- Linear isomorphism identifying $\mathbb{R}^3$ with `TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q` via
the left-invariant Pauli frame at `q`. -/
def pauliTangentAtEquiv (q : SU2) : (Fin 3 → ℝ) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q where
  toFun x := pauliVectorField x q
  invFun v := pauliTangentEquiv.symm (tangentPullToOne q v)
  map_add' x y := pauliVectorField_add x y q; map_smul' c x := pauliVectorField_smul c x q
  left_inv x := by
    change pauliTangentEquiv.symm
      (tangentPullToOne q (mulInvariantVectorField (pauliTangent x) q)) = x
    rw [tangentPullToOne_mulInvariant]; exact pauliTangentEquiv.symm_apply_apply x
  right_inv v := by
    change mulInvariantVectorField (pauliTangentEquiv (pauliTangentEquiv.symm
      (tangentPullToOne q v))) q = v
    rw [pauliTangentEquiv.apply_symm_apply]
    have h1 : mulInvariantVectorField (tangentPullToOne q v) q =
        tangentSpaceCast 𝓘(ℝ, Fin 3 → ℝ) (q * 1) q
          (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ((q * ·) ∘ (q⁻¹ * ·)) q v) := by
      have hc := tangentSpaceCast_mfderiv_eq (inv_mul_cancel q) (q * ·)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (q⁻¹ * ·) q v)
      have hcomp := mfderiv_comp (I := 𝓘(ℝ, Fin 3 → ℝ)) (I' := 𝓘(ℝ, Fin 3 → ℝ))
        (I'' := 𝓘(ℝ, Fin 3 → ℝ)) q (mdifferentiableAt_mul_left (a := q) (b := q⁻¹ * q))
        (mdifferentiableAt_mul_left (a := q⁻¹) (b := q))
      change tangentSpaceCast 𝓘(ℝ, Fin 3 → ℝ) (q * 1) q (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
        (q * ·) 1 (tangentSpaceCast 𝓘(ℝ, Fin 3 → ℝ) (q⁻¹ * q) 1
          (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (q⁻¹ * ·) q v))) = _
      rw [← hc, ← ContinuousLinearMap.comp_apply, ← hcomp]
      exact tangentSpaceCast_comp_congr (congrArg (q * ·) (inv_mul_cancel q))
        (mul_one q) rfl rfl q v
    rw [h1]; exact tangentSpaceCast_mfderiv_congr_id (funext fun y ↦ mul_inv_cancel_left q y) q v

/-- Continuous linear map extracting the Pauli-frame coordinates in $\mathbb{R}^3$ of a
tangent vector at `q : SU2`. -/
def pauliCoordAt (q : SU2) : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q →L[ℝ] (Fin 3 → ℝ) :=
  (pauliTangentAtEquiv q).symm.toContinuousLinearMap

/-- Applying `pauliCoordAt q` to `pauliVectorField x q` recovers `x`. -/
@[simp] theorem pauliCoordAt_pauliVectorField (q : SU2) (x : Fin 3 → ℝ) :
    pauliCoordAt q (pauliVectorField x q) = x := (pauliTangentAtEquiv q).left_inv x

/-- Applying `pauliCoordAt q` to `pauliFrame j q` gives the standard basis vector
`Pi.single j 1`. -/
@[simp] theorem pauliCoordAt_pauliFrame (q : SU2) (j : Fin 3) :
    pauliCoordAt q (pauliFrame j q) = Pi.single j 1 :=
  pauliCoordAt_pauliVectorField q (Pi.single j 1)

/-- Expanding a tangent vector in `pauliVectorField` via its `pauliCoordAt` coordinates. -/
@[simp] theorem pauliVectorField_pauliCoordAt (q : SU2) (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q) :
    pauliVectorField (pauliCoordAt q v) q = v := (pauliTangentAtEquiv q).right_inv v

/-- Left translation preserves `pauliCoordAt` coordinates. -/
@[simp] theorem pauliCoordAt_mfderiv_mul_left (q₀ q : SU2) (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q) :
    pauliCoordAt (q₀ * q) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (q₀ * ·) q v) =
      pauliCoordAt q v := by
  conv_lhs => rw [← pauliVectorField_pauliCoordAt q v]
  have hc := tangentSpaceCast_mfderiv_eq (mul_one q) (q₀ * ·)
    (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (q * ·) 1 (pauliTangent (pauliCoordAt q v)))
  have hmf := mfderiv_comp (I := 𝓘(ℝ, Fin 3 → ℝ)) (I' := 𝓘(ℝ, Fin 3 → ℝ))
    (I'' := 𝓘(ℝ, Fin 3 → ℝ)) (1 : SU2) (mdifferentiableAt_mul_left (a := q₀) (b := q * 1))
    (mdifferentiableAt_mul_left (a := q) (b := 1))
  have hmul : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (q₀ * ·) q
      (pauliVectorField (pauliCoordAt q v) q) = pauliVectorField (pauliCoordAt q v) (q₀ * q) := by
    change mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (q₀ * ·) q (tangentSpaceCast 𝓘(ℝ, Fin 3 → ℝ)
        (q * 1) q (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (q * ·) 1
          (pauliTangent (pauliCoordAt q v)))) =
      tangentSpaceCast 𝓘(ℝ, Fin 3 → ℝ) ((q₀ * q) * 1) (q₀ * q) (mfderiv 𝓘(ℝ, Fin 3 → ℝ)
        𝓘(ℝ, Fin 3 → ℝ) ((q₀ * q) * ·) 1 (pauliTangent (pauliCoordAt q v)))
    rw [← hc, ← ContinuousLinearMap.comp_apply, ← hmf]
    exact tangentSpaceCast_comp_congr (mul_assoc q₀ q 1).symm (mul_one _) rfl
      (funext fun y ↦ (mul_assoc _ _ _).symm) 1 _
  rw [hmul, pauliCoordAt_pauliVectorField]

/-- Matrix exponential formula for `lieExp (t • pauliDeriv x)`. -/
theorem coe_lieExp_smul_pauliDeriv (t : ℝ) (x : Fin 3 → ℝ) :
    ((lieExp (t • pauliDeriv x) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      NormedSpace.exp (t • ((-Complex.I / 2) • pauli x)) := by
  rw [show t • pauliDeriv x = pauliDeriv (t • x) from (pauliDeriv.map_smul t x).symm,
    coe_lieExp_pauliDeriv, map_smul, smul_comm]

section MatrixExponentialFormula
open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance 2000] TauCeti.normedAlgebraRatOfReal
private def mulEntryCLM (Q : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ where
  toFun B := (Q * B) i j; map_add' X Y := by rw [mul_add]; rfl
  map_smul' c X := by rw [Matrix.mul_smul]; rfl
  cont := by
    rw [matrix_linftyOpTopologicalSpace_eq_pi]
    change Continuous (fun B : Fin 2 → Fin 2 → ℂ ↦ (Q * Matrix.of B) i j)
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]; fun_prop
private theorem exp_pauli_zero_eq_pi (t : ℝ) :
    @NormedSpace.exp M₂ _ piMatTop piMatTopRing (t • ((-Complex.I / 2) • pauli (Pi.single 0 1))) =
      Matrix.of ![![(Real.cos (t / 2) : ℂ), -Complex.I * Real.sin (t / 2)],
        ![-Complex.I * Real.sin (t / 2), (Real.cos (t / 2) : ℂ)]] := by
  rw [← matrix_exp_linfty_eq_pi]
  let _ : NormedAddCommGroup M₂ := Matrix.linftyOpNormedAddCommGroup
  let _ : NormedSpace ℝ M₂ := Matrix.linftyOpNormedSpace
  let M : ℝ → M₂ := fun s ↦ Matrix.of ![![(Real.cos (s / 2) : ℂ), -Complex.I * Real.sin (s / 2)],
    ![-Complex.I * Real.sin (s / 2), (Real.cos (s / 2) : ℂ)]]
  let A : M₂ := (-Complex.I / 2) • pauli (Pi.single 0 1)
  have hM_mul (s₁ s₂ : ℝ) : M s₁ * M s₂ = M (s₁ + s₂) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, add_div, Real.cos_add, Real.sin_add,
        Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul] <;>
      (apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring)
  have hM_zero : M 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  let matrixToEntries : M₂ ≃L[ℝ] (Fin 2 → Fin 2 → ℂ) :=
    { toFun := fun B i j ↦ B i j, invFun := Matrix.of, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      continuous_toFun := by
        rw [matrix_linftyOpTopologicalSpace_eq_pi]
        exact continuous_pi fun _ ↦ continuous_pi fun _ ↦
          (continuous_apply _).comp (continuous_apply _),
      continuous_invFun := by
        rw [matrix_linftyOpTopologicalSpace_eq_pi]
        exact continuous_matrix fun _ _ ↦ (continuous_apply _).comp (continuous_apply _) }
  have hM_deriv (s : ℝ) : HasDerivAt M (M s * A) s := by
    have hcos0 := (Real.hasDerivAt_cos (s / 2)).comp s ((hasDerivAt_id s).div_const 2)
    have hcos : HasDerivAt (fun u : ℝ ↦ (Real.cos (u / 2) : ℂ))
        (-((Real.sin (s / 2) : ℂ) / 2)) s :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hcos0).congr_deriv
        (by simp only [Complex.ofRealCLM_apply]; push_cast; ring)
    have hsin0 := (Real.hasDerivAt_sin (s / 2)).comp s ((hasDerivAt_id s).div_const 2)
    have hsin : HasDerivAt (fun u : ℝ ↦ -Complex.I * (Real.sin (u / 2) : ℂ))
        (-Complex.I * ((Real.cos (s / 2) : ℂ) / 2)) s :=
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hsin0).const_mul (-Complex.I)).congr_deriv
        (by simp only [Complex.ofRealCLM_apply]; push_cast; ring)
    have hM_entry (i j : Fin 2) : HasDerivAt (fun u ↦ M u i j) ((M s * A) i j) s := by
      fin_cases i <;> fin_cases j <;>
        [exact hcos.congr_deriv (by apply Complex.ext <;> simp [M, A, Matrix.mul_apply,
          Fin.sum_univ_two, pauli_apply, Complex.mul_re, Complex.mul_im] <;> ring);
        exact hsin.congr_deriv (by apply Complex.ext <;> simp [M, A, Matrix.mul_apply,
          Fin.sum_univ_two, pauli_apply, Complex.mul_re, Complex.mul_im] <;> ring);
        exact hsin.congr_deriv (by apply Complex.ext <;> simp [M, A, Matrix.mul_apply,
          Fin.sum_univ_two, pauli_apply, Complex.mul_re, Complex.mul_im] <;> ring);
        exact hcos.congr_deriv (by apply Complex.ext <;> simp [M, A, Matrix.mul_apply,
          Fin.sum_univ_two, pauli_apply, Complex.mul_re, Complex.mul_im] <;> ring)]
    exact matrixToEntries.symm.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hM_entry i j)
  let F : ℝ → M₂ := fun s ↦ NormedSpace.exp (s • A) * M (-s)
  have hF_deriv (s : ℝ) : HasDerivAt F 0 s := by
    have hcomm : M (-s) * A = A * M (-s) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, A, Matrix.mul_apply, Fin.sum_univ_two, pauli_apply] <;> ring
    refine ((hasDerivAt_exp_smul_const A s).mul ((hM_deriv (-s)).scomp s
      (hasDerivAt_neg s))).congr_deriv ?_
    simp only [neg_one_smul, Function.comp_apply, hcomm]; noncomm_ring
  have hFt : NormedSpace.exp (t • A) * M (-t) = 1 :=
    (is_const_of_deriv_eq_zero (fun s ↦ (hF_deriv s).differentiableAt)
      (fun s ↦ (hF_deriv s).deriv) t 0).trans (by simp [F, hM_zero])
  calc NormedSpace.exp (t • A) = NormedSpace.exp (t • A) * 1 := (mul_one _).symm
    _ = (NormedSpace.exp (t • A) * M (-t)) * M t := by
      rw [mul_assoc, hM_mul, neg_add_cancel, hM_zero]
    _ = M t := by rw [hFt, one_mul]
private theorem contDiff_mul_exp_entry (Q A : M₂) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ (Q * @NormedSpace.exp M₂ _ piMatTop piMatTopRing (t • A)) i j) := by
  have hfun : (fun t : ℝ ↦ (Q * @NormedSpace.exp M₂ _ piMatTop piMatTopRing (t • A)) i j) =
      (mulEntryCLM Q i j) ∘ fun t : ℝ ↦ NormedSpace.exp (t • A) := by
    funext t; change (Q * @NormedSpace.exp M₂ _ piMatTop piMatTopRing (t • A)) i j =
      (Q * NormedSpace.exp (t • A)) i j; rw [matrix_exp_linfty_eq_pi]
  rw [hfun]; exact ((mulEntryCLM Q i j).contDiff (n := ∞)).comp
    ((TauCeti.contDiff_exp_smul A).of_le (by simp))
private theorem hasDerivAt_mul_exp_entry (Q A : M₂) (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s : ℝ ↦ (Q * @NormedSpace.exp M₂ _ piMatTop piMatTopRing (s • A)) i j)
      (((Q * @NormedSpace.exp M₂ _ piMatTop piMatTopRing (t • A)) * A) i j) t := by
  have hfun : (fun s : ℝ ↦ (Q * @NormedSpace.exp M₂ _ piMatTop piMatTopRing (s • A)) i j) =
      (mulEntryCLM Q i j) ∘ fun s : ℝ ↦ NormedSpace.exp (s • A) := by
    funext s; change (Q * @NormedSpace.exp M₂ _ piMatTop piMatTopRing (s • A)) i j =
      (Q * NormedSpace.exp (s • A)) i j; rw [matrix_exp_linfty_eq_pi]
  rw [hfun]; convert (mulEntryCLM Q i j).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const A t) using 1
  change ((Q * @NormedSpace.exp M₂ _ piMatTop piMatTopRing (t • A)) * A) i j =
    (Q * (NormedSpace.exp (t • A) * A)) i j; rw [matrix_exp_linfty_eq_pi, mul_assoc]
end MatrixExponentialFormula

/-- Explicit $2 \times 2$ matrix formula for $\exp(t X_1)$. -/
theorem coe_lieExp_smul_pauliFrameDeriv_zero (t : ℝ) :
    ((lieExp (t • pauliFrameDeriv 0) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![(Real.cos (t / 2) : ℂ), -Complex.I * Real.sin (t / 2)],
        ![-Complex.I * Real.sin (t / 2), (Real.cos (t / 2) : ℂ)]] := by
  rw [pauliFrameDeriv, coe_lieExp_smul_pauliDeriv]; exact exp_pauli_zero_eq_pi t

/-- Differential at `q : SU2` of the entry embedding along `pauliVectorField x q`. -/
theorem mfderiv_entries_pauliVectorField (q : SU2) (x : Fin 3 → ℝ) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ)
      (fun g : SU2 ↦ fun i j : Fin 2 ↦ g.1 i j) q (pauliVectorField x q) =
      fun i j : Fin 2 ↦ (q.1 * ((-Complex.I / 2) • pauli x)) i j := by
  let ι : SU2 → (Fin 2 → Fin 2 → ℂ) := fun g i j ↦ g.1 i j
  let Lq : (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 2 → Fin 2 → ℂ) :=
    { toFun := fun B i j ↦ (q.1 * Matrix.of B) i j
      map_add' := fun A B ↦ by
        ext i j; change (q.1 * (Matrix.of A + Matrix.of B)) i j = _; rw [mul_add]; rfl
      map_smul' := fun c A ↦ by
        ext i j; change (q.1 * ((c : ℂ) • Matrix.of A)) i j = _; rw [Matrix.mul_smul]; rfl
      cont := continuous_pi fun i ↦ continuous_pi fun j ↦ by
        simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]; fun_prop }
  have hcomp : ι ∘ (q * · : SU2 → SU2) = Lq ∘ ι := by funext g; ext i j; rfl
  have hmf := mfderiv_comp (I := 𝓘(ℝ, Fin 3 → ℝ)) (I' := 𝓘(ℝ, Fin 3 → ℝ))
    (I'' := 𝓘(ℝ, Fin 2 → Fin 2 → ℂ)) (1 : SU2)
    ((isSmoothEmbedding_su2Entries.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
      (x := q * 1)) (mdifferentiableAt_mul_left (a := q) (b := (1 : SU2)))
  have hmf2 := mfderiv_comp (I := 𝓘(ℝ, Fin 3 → ℝ)) (I' := 𝓘(ℝ, Fin 2 → Fin 2 → ℂ))
    (I'' := 𝓘(ℝ, Fin 2 → Fin 2 → ℂ)) (1 : SU2)
    ((Lq.contDiff.contMDiff (n := ∞)).mdifferentiable (by simp)).mdifferentiableAt
    ((isSmoothEmbedding_su2Entries.contMDiff.mdifferentiable (by simp)).mdifferentiableAt)
  rw [hcomp, hmf2, mfderiv_eq_fderiv, Lq.fderiv] at hmf
  have hval : Lq (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ι 1 (pauliTangent x)) =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ι (q * 1)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (q * ·) 1 (pauliTangent x)) :=
    congrArg (fun M : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) 1 →L[ℝ] (Fin 2 → Fin 2 → ℂ) ↦
      M (pauliTangent x)) hmf
  have hcast_eq {a b : SU2} (hab : a = b) (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) a) :
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ι b
          (tangentSpaceCast 𝓘(ℝ, Fin 3 → ℝ) a b v) =
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ι a v := by subst hab; rfl
  have hcast : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ι q (pauliVectorField x q) =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ι (q * 1)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (q * ·) 1 (pauliTangent x)) :=
    hcast_eq (mul_one q) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (q * ·) 1 (pauliTangent x))
  have hm1 := mfderiv_entries_pauliDeriv_one x
  change mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ι 1 (pauliTangent x) = _ at hm1
  rw [hcast, ← hval, hm1]; rfl

/-- Characterization of the curve velocity ODE $\dot\gamma(t) = \sum u_k X_k(\gamma(t))$ in
terms of entrywise derivatives of the $2 \times 2$ matrix curve. -/
theorem curveVelocity_eq_pauliVectorField_iff_hasDerivAt_entries
    {γ : ℝ → SU2} {u : Fin 3 → ℝ} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) γ t) :
    curveVelocity 𝓘(ℝ, Fin 3 → ℝ) γ t = pauliVectorField u (γ t) ↔
      ∀ i j : Fin 2, HasDerivAt (fun s ↦ (γ s).1 i j)
        (((γ t).1 * ((-Complex.I / 2) • pauli u)) i j) t := by
  let ι : SU2 → (Fin 2 → Fin 2 → ℂ) := fun g i j ↦ g.1 i j
  let πij (i j : Fin 2) : (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℂ :=
    { toFun := fun B ↦ B i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply j).comp (continuous_apply i) }
  have hmd_ι := (isSmoothEmbedding_su2Entries.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (x := γ t)
  have hinj := isSmoothEmbedding_su2Entries.isImmersion.mfderiv_injective (by simp) (γ t)
  have hdiff_ij (i j : Fin 2) : DifferentiableAt ℝ (fun s ↦ (γ s).1 i j) t :=
    (((contMDiff_su2_entry i j).mdifferentiable (by simp)).mdifferentiableAt.comp t
      hγ).differentiableAt
  have hderiv_ij (i j : Fin 2) : deriv (fun s ↦ (γ s).1 i j) t =
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ι (γ t)
        (curveVelocity 𝓘(ℝ, Fin 3 → ℝ) γ t)) i j := by
    have hc1 := curveVelocityWithin_map (J := 𝓘(ℝ, ℂ)) (f := fun g : SU2 ↦ g.1 i j)
      (γ := γ) (s := univ) (t := t)
      (((contMDiff_su2_entry i j).mdifferentiable (by simp)).mdifferentiableAt (x := γ t))
      uniqueDiffWithinAt_univ hγ.mdifferentiableWithinAt
    rw [curveVelocityWithin_univ, curveVelocityWithin_univ, curveVelocity_eq_deriv] at hc1
    have hc2 := mfderiv_comp (I := 𝓘(ℝ, Fin 3 → ℝ)) (I' := 𝓘(ℝ, Fin 2 → Fin 2 → ℂ))
      (I'' := 𝓘(ℝ, ℂ)) (γ t)
      (((πij i j).contDiff.contMDiff (n := ∞)).mdifferentiable (by simp)).mdifferentiableAt hmd_ι
    rw [show (fun g : SU2 ↦ g.1 i j) = πij i j ∘ ι from rfl, hc2, ContinuousLinearMap.comp_apply,
      mfderiv_eq_fderiv, (πij i j).fderiv] at hc1
    exact hc1
  constructor
  · intro hv i j; have hd := (hdiff_ij i j).hasDerivAt
    rw [hderiv_ij i j, hv, mfderiv_entries_pauliVectorField] at hd; exact hd
  · intro hent; refine hinj (funext fun i ↦ funext fun j ↦ ?_)
    change (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ι (γ t)
      (curveVelocity 𝓘(ℝ, Fin 3 → ℝ) γ t)) i j =
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ι (γ t) (pauliVectorField u (γ t))) i j
    rw [← hderiv_ij i j, (hent i j).deriv, mfderiv_entries_pauliVectorField]

/-- Equivalence between the $2 \times 2$ complex matrix ODE and the 4 real coordinate ODEs
$(\dot x_1, \dot y_1, \dot x_2, \dot y_2)$ of `SU(2)`. -/
theorem hasDerivAt_su2_realCoords_iff {γ : ℝ → SU2} {u : Fin 3 → ℝ} {t : ℝ} :
    (∀ i j : Fin 2, HasDerivAt (fun s ↦ (γ s).1 i j)
      (((γ t).1 * ((-Complex.I / 2) • pauli u)) i j) t) ↔
      HasDerivAt (fun s ↦ ((γ s).1 0 0).re)
        ((u 2 * ((γ t).1 0 0).im + u 1 * ((γ t).1 0 1).re + u 0 * ((γ t).1 0 1).im) / 2) t ∧
      HasDerivAt (fun s ↦ ((γ s).1 0 0).im)
        ((-u 2 * ((γ t).1 0 0).re - u 0 * ((γ t).1 0 1).re + u 1 * ((γ t).1 0 1).im) / 2) t ∧
      HasDerivAt (fun s ↦ ((γ s).1 0 1).re)
        ((-u 1 * ((γ t).1 0 0).re + u 0 * ((γ t).1 0 0).im - u 2 * ((γ t).1 0 1).im) / 2) t ∧
      HasDerivAt (fun s ↦ ((γ s).1 0 1).im)
        ((-u 0 * ((γ t).1 0 0).re - u 1 * ((γ t).1 0 0).im + u 2 * ((γ t).1 0 1).re) / 2) t := by
  have h10 (s : ℝ) : (γ s).1 1 0 = -star ((γ s).1 0 1) :=
    (mem_specialUnitaryGroup_iff_entries.mp (γ s).2).1
  have h11 (s : ℝ) : (γ s).1 1 1 = star ((γ s).1 0 0) :=
    (mem_specialUnitaryGroup_iff_entries.mp (γ s).2).2.1
  have hre_im {f : ℝ → ℂ} {a b : ℝ} :
      HasDerivAt f ⟨a, b⟩ t ↔
        HasDerivAt (fun s ↦ (f s).re) a t ∧ HasDerivAt (fun s ↦ (f s).im) b t :=
    ⟨fun hf ↦ ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf,
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf⟩,
      fun ⟨hr, hi⟩ ↦ by
        convert (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr).add
          ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hi).smul_const Complex.I) using 1
        · funext s; exact (Complex.re_add_im (f s)).symm
        · exact Complex.ext (by simp) (by simp)⟩
  have hm00 : (((γ t).1 * ((-Complex.I / 2) • pauli u)) 0 0) =
      ⟨(u 2 * ((γ t).1 0 0).im + u 1 * ((γ t).1 0 1).re + u 0 * ((γ t).1 0 1).im) / 2,
        (-u 2 * ((γ t).1 0 0).re - u 0 * ((γ t).1 0 1).re + u 1 * ((γ t).1 0 1).im) / 2⟩ := by
    apply Complex.ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pauli_apply,
      Complex.mul_re, Complex.mul_im] <;> ring
  have hm01 : (((γ t).1 * ((-Complex.I / 2) • pauli u)) 0 1) =
      ⟨(-u 1 * ((γ t).1 0 0).re + u 0 * ((γ t).1 0 0).im - u 2 * ((γ t).1 0 1).im) / 2,
        (-u 0 * ((γ t).1 0 0).re - u 1 * ((γ t).1 0 0).im + u 2 * ((γ t).1 0 1).re) / 2⟩ := by
    apply Complex.ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pauli_apply,
      Complex.mul_re, Complex.mul_im] <;> ring
  refine ⟨fun h ↦ let h0 := hre_im.mp (hm00 ▸ h 0 0); let h1 := hre_im.mp (hm01 ▸ h 0 1);
    ⟨h0.1, h0.2, h1.1, h1.2⟩, fun ⟨hx1, hy1, hx2, hy2⟩ i j ↦ ?_⟩
  have h00 : HasDerivAt (fun s ↦ (γ s).1 0 0)
      (((γ t).1 * ((-Complex.I / 2) • pauli u)) 0 0) t := hm00 ▸ hre_im.mpr ⟨hx1, hy1⟩
  have h01 : HasDerivAt (fun s ↦ (γ s).1 0 1)
      (((γ t).1 * ((-Complex.I / 2) • pauli u)) 0 1) t := hm01 ▸ hre_im.mpr ⟨hx2, hy2⟩
  fin_cases i <;> fin_cases j <;> [exact h00; exact h01;
    (convert (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h01).neg using 1
     · funext s; exact h10 s
     · apply Complex.ext <;> simp [h10 t, h11 t, Matrix.mul_apply, Fin.sum_univ_two,
        pauli_apply, Complex.mul_re, Complex.mul_im, Complex.conj_ofNat] <;> ring);
    (convert Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h00 using 1
     · funext s; exact h11 s
     · apply Complex.ext <;> simp [h10 t, h11 t, Matrix.mul_apply, Fin.sum_univ_two,
        pauli_apply, Complex.mul_re, Complex.mul_im, Complex.conj_ofNat] <;> ring)]

/-! ### 3. Left-Invariant Lorentzian Metric, Time Orientation, and Levi-Civita Connection -/

/-- The Lorentzian bilinear form $-x_0 y_0 + x_1 y_1 + x_2 y_2$ on $\mathbb{R}^3$. -/
def su2LorForm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousBilinearMap (LinearMap.mk₂ ℝ
    (fun x y : Fin 3 → ℝ ↦ -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))

/-- Evaluation of `su2LorForm x y` in coordinates. -/
@[simp] theorem su2LorForm_apply (x y : Fin 3 → ℝ) :
    su2LorForm x y = -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 := by rw [su2LorForm]; rfl

private theorem su2LorForm_symm (x y : Fin 3 → ℝ) : su2LorForm x y = su2LorForm y x := by
  simp only [su2LorForm_apply]; ring

private theorem su2LorForm_nondegenerate : su2LorForm.toBilinForm.Nondegenerate := by
  refine LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr (LinearMap.ker_eq_bot.mpr ?_)
  intro x y hxy; ext i
  have h0 := congrArg (fun L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ ↦ L (Pi.single i 1)) hxy
  fin_cases i <;> simpa [su2LorForm_apply] using h0

private theorem contMDiffOn_pauliCoordAt_localFrame (q₀ : SU2) (j : Fin 3) :
    let e := trivializationAt (Fin 3 → ℝ) (TangentSpace 𝓘(ℝ, Fin 3 → ℝ)) q₀
    ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun q ↦ pauliCoordAt q (e.localFrame (Pi.basisFun ℝ (Fin 3)) j q)) e.baseSet := by
  intro e; let I := 𝓘(ℝ, Fin 3 → ℝ)
  let s : Π q : SU2, TangentSpace I q := e.localFrame (Pi.basisFun ℝ (Fin 3)) j
  have hs := e.contMDiffOn_localFrame_baseSet (I := I) ∞ (Pi.basisFun ℝ (Fin 3)) j
  have hinv : ContMDiffOn I I.tangent ∞
      (fun q : SU2 ↦ TotalSpace.mk' (Fin 3 → ℝ) q⁻¹ (0 : TangentSpace I q⁻¹)) e.baseSet :=
    ((contMDiff_zeroSection ℝ (TangentSpace I)).comp (contMDiff_inv I ∞)).contMDiffOn
  have hmul : ContMDiff (I.prod I) I ∞ (fun p : SU2 × SU2 ↦ p.1 * p.2) := contMDiff_mul I ∞
  let tanMap : SU2 → TangentBundle I SU2 := fun q ↦
    tangentMap (I.prod I) I (fun p : SU2 × SU2 ↦ p.1 * p.2)
      ((equivTangentBundleProd I SU2 I SU2).symm
        (TotalSpace.mk' (Fin 3 → ℝ) q⁻¹ 0, TotalSpace.mk' (Fin 3 → ℝ) q (s q)))
  have htan : ContMDiffOn I I.tangent ∞ tanMap e.baseSet :=
    (hmul.contMDiff_tangentMap (m := ∞) le_rfl).comp_contMDiffOn
      (contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn (hinv.prodMk hs))
  let e₁ := trivializationAt (Fin 3 → ℝ) (TangentSpace I) (1 : SU2)
  have he₁_mem : (1 : SU2) ∈ e₁.baseSet := mem_baseSet_trivializationAt _ _ 1
  have hmaps : MapsTo (fun q : SU2 ↦ (tanMap q).proj) e.baseSet e₁.baseSet := fun q _ ↦ by
    change q⁻¹ * q ∈ e₁.baseSet; rwa [inv_mul_cancel]
  have htriv : ContMDiffOn I I ∞ (fun q ↦ (e₁ (tanMap q)).2) e.baseSet :=
    ((e₁.contMDiffOn_iff (s := e.baseSet) (f := tanMap)
      (fun q hq ↦ e₁.mem_source.mpr (hmaps hq))).mp htan).2
  have hlin : (pauliTangentEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (e₁.symmL ℝ (1 : SU2)) ∘ (fun q ↦ (e₁ (tanMap q)).2) = fun q ↦ pauliCoordAt q (s q) := by
    funext q
    have hfib : (tanMap q).2 = mfderiv I I (fun p : SU2 ↦ q⁻¹ * p) q (s q) := by
      have hmd_mul := (hmul.mdifferentiable (by simp)).mdifferentiableAt (x := (q⁻¹, q))
      have hcomp := mfderiv_comp (I := I) (I' := I.prod I) (I'' := I) q hmd_mul
        ((mdifferentiableAt_const (c := q⁻¹)).prodMk mdifferentiableAt_id)
      have h0 : mfderiv I (I.prod I) (Prod.mk q⁻¹) q (s q) = ((0 : TangentSpace I q⁻¹), s q) := by
        change mfderiv I (I.prod I) (fun p : SU2 ↦ (q⁻¹, id p)) q (s q) = _
        rw [mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id,
          mfderiv_const, mfderiv_id]; rfl
      exact (congrArg (mfderiv (I.prod I) I (fun p : SU2 × SU2 ↦ p.1 * p.2) (q⁻¹, q))
        h0).symm.trans (by rw [← ContinuousLinearMap.comp_apply, ← hcomp]; rfl)
    have heq_tan : tanMap q = TotalSpace.mk' (Fin 3 → ℝ) (q⁻¹ * q)
        (mfderiv I I (fun p : SU2 ↦ q⁻¹ * p) q (s q)) := TotalSpace.ext rfl (heq_of_eq hfib)
    have hsymm : e₁.symmL ℝ (1 : SU2) (e₁ (tanMap q)).2 = tangentPullToOne q (s q) := by
      rw [heq_tan]
      have hcast {a b : SU2} (hab : a = b) (ha : a ∈ e₁.baseSet) (w : TangentSpace I a) :
          e₁.symmL ℝ b (e₁ (TotalSpace.mk' (Fin 3 → ℝ) a w)).2 = tangentSpaceCast I a b w := by
        subst hab; rw [e₁.symmL_apply ha, e₁.symm_apply_apply_mk ha w]; rfl
      exact hcast (inv_mul_cancel q) (by simpa [inv_mul_cancel] using he₁_mem) _
    change pauliTangentEquiv.symm (e₁.symmL ℝ (1 : SU2) (e₁ (tanMap q)).2) = _
    rw [hsymm]; rfl
  rw [← hlin]
  exact (((pauliTangentEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (e₁.symmL ℝ (1 : SU2))).contDiff.contMDiff.comp_contMDiffOn htriv)

private def su2LorentzianBilin (q : SU2) :
    TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q →L[ℝ] ℝ :=
  let _ : IsNormableSpace ℝ (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q) :=
    (VectorBundle.continuousLinearEquivAt ℝ (Fin 3 → ℝ)
      (fun y : SU2 ↦ TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y) q).isNormableSpace
  su2LorForm.bilinearComp (pauliCoordAt q) (pauliCoordAt q)

private theorem su2LorentzianBilin_apply (q : SU2) (v w : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q) :
    su2LorentzianBilin q v w = su2LorForm (pauliCoordAt q v) (pauliCoordAt q w) := by
  rw [su2LorentzianBilin]; rfl

private theorem contMDiff_su2LorentzianBilin :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ)
      (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ)) ∞
      (fun q : SU2 ↦ TotalSpace.mk' ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ) q
        (su2LorentzianBilin q)) := by
  let I := 𝓘(ℝ, Fin 3 → ℝ); let b := Pi.basisFun ℝ (Fin 3); intro q₀
  let e := trivializationAt (Fin 3 → ℝ) (TangentSpace I) q₀
  let e' := trivializationAt ((Fin 3 → ℝ) →L[ℝ] ℝ) (fun x : SU2 ↦ TangentSpace I x →L[ℝ] ℝ) q₀
  let eR := trivializationAt ℝ (Bundle.Trivial SU2 ℝ) q₀; let u := e.baseSet ∩ e'.baseSet
  have hon : ContMDiffOn I (I.prod 𝓘(ℝ, (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ)) ∞
      (fun q : SU2 ↦ TotalSpace.mk' ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ) q
        (su2LorentzianBilin q)) u := by
    refine contMDiffOn_hom_of_localFrame (e := e) (e' := e') (b := b) (f := id) (u := u)
      contMDiffOn_id (fun _ hq ↦ hq) fun j ↦ ?_
    refine contMDiffOn_hom_of_localFrame (e := e) (e' := eR) (b := b) (f := id) (u := u)
      contMDiffOn_id (fun _ hq ↦ ⟨hq.1, by simp [eR]⟩) fun i ↦ ?_
    have hscalar : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
        (fun q : SU2 ↦ su2LorentzianBilin q (e.localFrame b j q) (e.localFrame b i q)) u := by
      have hfun : (fun q : SU2 ↦ su2LorentzianBilin q (e.localFrame b j q) (e.localFrame b i q)) =
          fun q ↦ su2LorForm (pauliCoordAt q (e.localFrame b j q))
            (pauliCoordAt q (e.localFrame b i q)) := funext fun q ↦ su2LorentzianBilin_apply q _ _
      rw [hfun]
      exact (su2LorForm.isBoundedBilinearMap.contDiff.contMDiff).comp_contMDiffOn
        (((contMDiffOn_pauliCoordAt_localFrame q₀ j).mono Set.inter_subset_left).prodMk_space
          ((contMDiffOn_pauliCoordAt_localFrame q₀ i).mono Set.inter_subset_left))
    intro q hq; dsimp only [id_eq]; rw [contMDiffWithinAt_section_iff]; exact hscalar q hq
  exact hon.contMDiffAt ((e.open_baseSet.inter e'.open_baseSet).mem_nhds
    ⟨mem_baseSet_trivializationAt _ _ q₀, mem_baseSet_trivializationAt _ _ q₀⟩)

/-- Left-invariant smooth Lorentzian metric $g = -(\omega_1)^2 + (\omega_2)^2 + (\omega_3)^2$ on
`SU2` for which the Pauli frame `pauliFrame` is pseudo-orthonormal. -/
def su2LorentzianMetric : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 3 → ℝ)) (M := SU2) where
  toContMDiffSection := ⟨fun q ↦ su2LorentzianBilin q, contMDiff_su2LorentzianBilin⟩
  symm q := ⟨fun v w ↦ by
    change su2LorentzianBilin q v w = su2LorentzianBilin q w v
    simp only [su2LorentzianBilin_apply, su2LorForm_symm]⟩
  nondegenerate q := by
    let e := pauliTangentAtEquiv q
    have hcongr : (su2LorentzianBilin q).toBilinForm =
        LinearMap.BilinForm.congr e su2LorForm.toBilinForm := by
      ext v w; rw [LinearMap.BilinForm.congr_apply]; exact su2LorentzianBilin_apply q v w
    change (su2LorentzianBilin q).toBilinForm.Nondegenerate; rw [hcongr]
    exact su2LorForm_nondegenerate.congr e

/-- Evaluation of `su2LorentzianMetric` in `pauliCoordAt` coordinates. -/
@[simp] theorem su2LorentzianMetric_apply (q : SU2) (v w : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q) :
    su2LorentzianMetric q v w = su2LorForm (pauliCoordAt q v) (pauliCoordAt q w) :=
  su2LorentzianBilin_apply q v w

/-- Evaluation of `su2LorentzianMetric` on two left-invariant Pauli vector fields. -/
theorem su2LorentzianMetric_pauliVectorField (q : SU2) (x y : Fin 3 → ℝ) :
    su2LorentzianMetric q (pauliVectorField x q) (pauliVectorField y q) =
      -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 := by simp [su2LorentzianMetric_apply]

/-- Pseudo-orthonormality of `pauliFrame` with respect to `su2LorentzianMetric`. -/
theorem su2LorentzianMetric_pauliFrame (q : SU2) (i j : Fin 3) :
    su2LorentzianMetric q (pauliFrame i q) (pauliFrame j q) =
      if i = j then (if i = 0 then -1 else 1) else 0 := by
  rw [pauliFrame, pauliFrame, su2LorentzianMetric_pauliVectorField]
  fin_cases i <;> fin_cases j <;> simp

/-- Left-invariance of `su2LorentzianMetric` under left multiplication on `SU2`. -/
theorem su2LorentzianMetric_mul_left (q₀ q : SU2) (v w : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q) :
    su2LorentzianMetric (q₀ * q) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (q₀ * ·) q v)
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (q₀ * ·) q w) = su2LorentzianMetric q v w := by
  simp [su2LorentzianMetric_apply]

/-- `su2LorentzianMetric` has Lorentzian signature $(2, 1)$ at every point of `SU2`. -/
theorem isLorentzianMetric_su2 : IsLorentzianMetric 2 su2LorentzianMetric := by
  rw [isLorentzianMetric_iff]; intro q
  let Q₀ : QuadraticForm ℝ ((ℝ × ℝ) × ℝ) :=
    ((QuadraticMap.sq (R := ℝ)).prod (QuadraticMap.sq (R := ℝ))).prod (-(QuadraticMap.sq (R := ℝ)))
  let L : (Fin 3 → ℝ) ≃ₗ[ℝ] ((ℝ × ℝ) × ℝ) :=
    { toFun := fun x ↦ ((x 1, x 2), x 0), invFun := fun p ↦ ![p.2, p.1.1, p.1.2]
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl, right_inv := fun _ ↦ rfl }
  let e : (su2LorentzianMetric q).toBilinForm.toQuadraticMap.IsometryEquiv Q₀ :=
    { toLinearEquiv := (pauliTangentAtEquiv q).symm.trans L
      map_app' := fun v ↦ by
        simp only [LinearMap.BilinMap.toQuadraticMap_apply, QuadraticMap.prod_apply,
          neg_apply, QuadraticMap.sq_apply, L, Q₀]
        change (pauliCoordAt q v 1 * pauliCoordAt q v 1 + pauliCoordAt q v 2 * pauliCoordAt q v 2) +
            -(pauliCoordAt q v 0 * pauliCoordAt q v 0) = su2LorentzianMetric q v v
        rw [su2LorentzianMetric_apply, su2LorForm_apply]; ring }
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  have hpd : Qsq.PosDef := fun r hr ↦ mul_self_pos.mpr hr
  have hneg1 : sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).1
  have hpos1 : sigPos Qsq = 1 := by
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq
      (QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
        ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).2)
    rw [hneg1, Module.finrank_self] at hsum; omega
  exact Prod.ext
    (by rw [ContMDiffNondegenerateMetric.signature_fst, QuadraticMap.Equivalent.sigPos_eq ⟨e⟩,
          QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod, sigPos_neg, hpos1, hneg1])
    (by rw [ContMDiffNondegenerateMetric.signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩,
          QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_prod, sigNeg_neg, hpos1, hneg1])

/-- Time orientation on `SU2` defined by the global future-timelike vector field `X_1 =
pauliFrame 0`. -/
def su2TimeOrientation : TimeOrientation su2LorentzianMetric where
  timeField := ⟨pauliFrame 0, contMDiff_pauliFrame 0⟩
  timelike q := by
    change su2LorentzianMetric q (pauliFrame 0 q) (pauliFrame 0 q) < 0
    rw [su2LorentzianMetric_pauliFrame]; norm_num

/-- Unfolding of `su2TimeOrientation q` as `pauliFrame 0 q`. -/
@[simp] theorem su2TimeOrientation_apply (q : SU2) : su2TimeOrientation q = pauliFrame 0 q := by
  rw [su2TimeOrientation]; rfl

/-- Coordinate characterization of future-timelike tangent vectors on `SU2`. -/
theorem isFutureTimelikeVector_pauliVectorField_iff (q : SU2) (u : Fin 3 → ℝ) :
    IsFutureTimelikeVector su2TimeOrientation q (pauliVectorField u q) ↔
      0 < u 0 ∧ u 1 ^ 2 + u 2 ^ 2 < u 0 ^ 2 := by
  rw [isFutureTimelikeVector_iff, su2LorentzianMetric_pauliVectorField,
    su2TimeOrientation_apply, pauliFrame, su2LorentzianMetric_pauliVectorField]
  simp only [Fin.isValue, Pi.single_eq_same, one_mul, ne_eq, one_ne_zero, not_false_eq_true,
    Pi.single_eq_of_ne, zero_mul, add_zero, Fin.reduceEq, Left.neg_neg_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, h0⟩⟩

/-- Coordinate characterization of future-causal tangent vectors on `SU2`. -/
theorem isFutureCausalVector_pauliVectorField_iff (q : SU2) (u : Fin 3 → ℝ) :
    IsFutureCausalVector su2TimeOrientation q (pauliVectorField u q) ↔
      0 < u 0 ∧ u 1 ^ 2 + u 2 ^ 2 ≤ u 0 ^ 2 := by
  rw [isFutureCausalVector_iff, su2LorentzianMetric_pauliVectorField,
    su2TimeOrientation_apply, pauliFrame, su2LorentzianMetric_pauliVectorField]
  simp only [Fin.isValue, Pi.single_eq_same, one_mul, ne_eq, one_ne_zero, not_false_eq_true,
    Pi.single_eq_of_ne, zero_mul, add_zero, Fin.reduceEq, Left.neg_neg_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, h0⟩⟩

/-- Levi-Civita covariant derivative of `su2LorentzianMetric` on `SU2`. -/
def su2LeviCivita : CovariantDerivative 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)
    (fun q : SU2 ↦ TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q) :=
  su2LorentzianMetric.leviCivitaConnection

/-- `su2LeviCivita` satisfies the metric-compatibility and torsion-free Levi-Civita axioms. -/
theorem isLeviCivitaConnection_su2 : su2LorentzianMetric.IsLeviCivitaConnection su2LeviCivita :=
  su2LorentzianMetric.isLeviCivitaConnection_leviCivitaConnection

/-! ### 4. Admissible Controls, Controlled Trajectories, Arc Length, and Local Chart -/

/-- Admissible control constraint $\sqrt{u_2^2 + u_3^2} \le u_1$ in Pauli coordinates
`(u 0, u 1, u 2)`. -/
def IsAdmissibleControlVec (u : Fin 3 → ℝ) : Prop := √((u 1) ^ 2 + (u 2) ^ 2) ≤ u 0

/-- Definitional unfolding of `IsAdmissibleControlVec`. -/
theorem isAdmissibleControlVec_def (u : Fin 3 → ℝ) :
    IsAdmissibleControlVec u ↔ √((u 1) ^ 2 + (u 2) ^ 2) ≤ u 0 := Iff.rfl

/-- `simp` / `grind` characterization of `IsAdmissibleControlVec`. -/
@[simp, grind =] theorem isAdmissibleControlVec_iff (u : Fin 3 → ℝ) :
    IsAdmissibleControlVec u ↔ √((u 1) ^ 2 + (u 2) ^ 2) ≤ u 0 := Iff.rfl

/-- Polynomial characterization $u_1 \ge 0 \land u_2^2 + u_3^2 \le u_1^2$ of admissible
controls. -/
theorem isAdmissibleControlVec_iff_nonneg_and_sq (u : Fin 3 → ℝ) :
    IsAdmissibleControlVec u ↔ 0 ≤ u 0 ∧ (u 1) ^ 2 + (u 2) ^ 2 ≤ (u 0) ^ 2 := by
  rw [isAdmissibleControlVec_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h0, hsq⟩ ↦ Real.sqrt_le_iff.mpr ⟨h0, hsq⟩⟩
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2; rw [Real.sq_sqrt (by positivity)] at hsq
  exact ⟨(Real.sqrt_nonneg _).trans h, hsq⟩

/-- A nonzero control vector `u` is admissible iff `pauliVectorField u q` is future-causal. -/
theorem isAdmissibleControlVec_iff_isFutureCausal (q : SU2) {u : Fin 3 → ℝ} (hu : u ≠ 0) :
    IsAdmissibleControlVec u ↔
      IsFutureCausalVector su2TimeOrientation q (pauliVectorField u q) := by
  rw [isAdmissibleControlVec_iff_nonneg_and_sq, isFutureCausalVector_pauliVectorField_iff q u]
  refine ⟨fun ⟨h0, hsq⟩ ↦ ⟨lt_of_le_of_ne h0 fun hzero ↦ ?_, hsq⟩, fun ⟨h0, hsq⟩ ↦ ⟨h0.le, hsq⟩⟩
  have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
  have hu2 : u 2 = 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
  apply hu; ext i; fin_cases i <;> simp [hzero.symm, hu1, hu2]

/-- A $C^1$ curve `q : ℝ → SU2` on `[a, b]` driven by admissible control `u : ℝ → Fin 3 → ℝ`.
-/
def IsSmoothControlledCurveOn (q : ℝ → SU2) (u : ℝ → Fin 3 → ℝ) (a b : ℝ) : Prop :=
  a ≤ b ∧ ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) 1 q (Icc a b) ∧
    ∀ t ∈ Icc a b,
      curveVelocityWithin 𝓘(ℝ, Fin 3 → ℝ) q (Icc a b) t = pauliVectorField (u t) (q t) ∧
        IsAdmissibleControlVec (u t)

/-- Definitional unfolding of `IsSmoothControlledCurveOn`. -/
theorem isSmoothControlledCurveOn_def (q : ℝ → SU2) (u : ℝ → Fin 3 → ℝ) (a b : ℝ) :
    IsSmoothControlledCurveOn q u a b ↔
      a ≤ b ∧ ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) 1 q (Icc a b) ∧
        ∀ t ∈ Icc a b,
          curveVelocityWithin 𝓘(ℝ, Fin 3 → ℝ) q (Icc a b) t = pauliVectorField (u t) (q t) ∧
            IsAdmissibleControlVec (u t) := by
  rw [IsSmoothControlledCurveOn]

/-- A locally Lipschitz curve `q : ℝ → SU2` on `[a, b]` satisfying $\dot q(t) =
\sum u_k(t) X_k(q(t))$ almost everywhere with admissible control `u`. -/
def IsControlledCurveOn (q : ℝ → SU2) (u : ℝ → Fin 3 → ℝ) (a b : ℝ) : Prop :=
  a ≤ b ∧ IsLocalLipschitzCurveOn 𝓘(ℝ, Fin 3 → ℝ) q (Icc a b) ∧
    (∀ᵐ t ∂(MeasureTheory.volume.restrict (Icc a b)),
      curveVelocity 𝓘(ℝ, Fin 3 → ℝ) q t = pauliVectorField (u t) (q t)) ∧
    (∀ t ∈ Icc a b, IsAdmissibleControlVec (u t))

/-- Definitional unfolding of `IsControlledCurveOn`. -/
theorem isControlledCurveOn_def (q : ℝ → SU2) (u : ℝ → Fin 3 → ℝ) (a b : ℝ) :
    IsControlledCurveOn q u a b ↔
      a ≤ b ∧ IsLocalLipschitzCurveOn 𝓘(ℝ, Fin 3 → ℝ) q (Icc a b) ∧
        (∀ᵐ t ∂(MeasureTheory.volume.restrict (Icc a b)),
          curveVelocity 𝓘(ℝ, Fin 3 → ℝ) q t = pauliVectorField (u t) (q t)) ∧
        (∀ t ∈ Icc a b, IsAdmissibleControlVec (u t)) := by
  rw [IsControlledCurveOn]

/-- Every $C^1$ controlled trajectory is a locally Lipschitz controlled trajectory. -/
theorem IsSmoothControlledCurveOn.isControlledCurveOn {q : ℝ → SU2} {u : ℝ → Fin 3 → ℝ} {a b : ℝ}
    (h : IsSmoothControlledCurveOn q u a b) : IsControlledCurveOn q u a b := by
  refine ⟨h.1, h.2.1.isLocalLipschitzCurveOn (convex_Icc a b), ?_, fun t ht ↦ (h.2.2 t ht).2⟩
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [← curveVelocityWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  exact (h.2.2 t (Ioo_subset_Icc_self ht)).1

/-- A $C^1$ controlled trajectory with nowhere-vanishing control is a locally Lipschitz
future-causal curve. -/
theorem IsSmoothControlledCurveOn.isLipFutureCausalCurveOn {q : ℝ → SU2} {u : ℝ → Fin 3 → ℝ}
    {a b : ℝ} (hab : a < b) (h : IsSmoothControlledCurveOn q u a b)
    (hu : ∀ t ∈ Icc a b, u t ≠ 0) : IsLipFutureCausalCurveOn su2TimeOrientation q a b := by
  have hc := h.isControlledCurveOn; rw [isLipFutureCausalCurveOn_iff]; refine ⟨hab, hc.2.1, ?_⟩
  filter_upwards [hc.2.1.ae_mdifferentiableAt_Icc, hc.2.2.1,
    ae_restrict_mem measurableSet_Icc] with t hmd hvel ht
  refine ⟨hmd, ?_⟩; rw [hvel, ← isAdmissibleControlVec_iff_isFutureCausal (q t) (hu t ht)]
  exact hc.2.2.2 t ht

/-- Control-coordinate Lorentzian arc-length functional $\int_a^b \sqrt{u_1^2 - u_2^2 - u_3^2}\,
dt$. -/
def controlLorentzianLength (u : ℝ → Fin 3 → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, √((u t 0) ^ 2 - (u t 1) ^ 2 - (u t 2) ^ 2)

/-- Definitional unfolding of `controlLorentzianLength`. -/
theorem controlLorentzianLength_def (u : ℝ → Fin 3 → ℝ) (a b : ℝ) :
    controlLorentzianLength u a b =
      ∫ t in a..b, √((u t 0) ^ 2 - (u t 1) ^ 2 - (u t 2) ^ 2) := by
  rw [controlLorentzianLength]

/-- Intrinsic Lorentzian arc-length functional $\int_a^b \sqrt{-g(\dot q, \dot q)}\,dt$ on
`SU2`. -/
def su2LorentzianLength (q : ℝ → SU2) (a b : ℝ) : ℝ :=
  ∫ t in a..b, √(-su2LorentzianMetric (q t)
    (curveVelocity 𝓘(ℝ, Fin 3 → ℝ) q t) (curveVelocity 𝓘(ℝ, Fin 3 → ℝ) q t))

/-- Definitional unfolding of `su2LorentzianLength`. -/
theorem su2LorentzianLength_def (q : ℝ → SU2) (a b : ℝ) :
    su2LorentzianLength q a b =
      ∫ t in a..b, √(-su2LorentzianMetric (q t)
        (curveVelocity 𝓘(ℝ, Fin 3 → ℝ) q t) (curveVelocity 𝓘(ℝ, Fin 3 → ℝ) q t)) := by
  rw [su2LorentzianLength]

/-- Along a controlled trajectory, `su2LorentzianLength` equals `controlLorentzianLength`. -/
theorem su2LorentzianLength_eq_controlLorentzianLength {q : ℝ → SU2} {u : ℝ → Fin 3 → ℝ}
    {a b : ℝ} (h : IsControlledCurveOn q u a b) :
    su2LorentzianLength q a b = controlLorentzianLength u a b := by
  rw [su2LorentzianLength, controlLorentzianLength]; refine intervalIntegral.integral_congr_ae ?_
  have hsub : Set.uIoc a b ⊆ Icc a b := by rw [Set.uIoc_of_le h.1]; exact Set.Ioc_subset_Icc_self
  filter_upwards [(ae_restrict_iff' measurableSet_uIoc).mp
    (ae_mono (Measure.restrict_mono hsub le_rfl) h.2.2.1)] with t ht hmem
  rw [ht hmem, su2LorentzianMetric_pauliVectorField]; congr 1; ring

/-- Left-invariance of `su2LorentzianLength` for almost-everywhere differentiable curves. -/
theorem su2LorentzianLength_mul_left (q₀ : SU2) (q : ℝ → SU2) (a b : ℝ)
    (hdiff : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.uIoc a b)),
      MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) q t) :
    su2LorentzianLength (fun t ↦ q₀ * q t) a b = su2LorentzianLength q a b := by
  rw [su2LorentzianLength, su2LorentzianLength]; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_uIoc).mp hdiff] with t ht hmem
  have hvel : curveVelocity 𝓘(ℝ, Fin 3 → ℝ) (fun s ↦ q₀ * q s) t =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (q₀ * ·) (q t)
        (curveVelocity 𝓘(ℝ, Fin 3 → ℝ) q t) := by
    rw [curveVelocity_apply, curveVelocity_apply]
    exact congrArg (fun M : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (q₀ * q t) ↦
      M 1) (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Fin 3 → ℝ)) (I'' := 𝓘(ℝ, Fin 3 → ℝ)) t
        (mdifferentiableAt_mul_left (a := q₀) (b := q t)) (ht hmem))
  rw [hvel, su2LorentzianMetric_mul_left]

/-- Smoothness of the one-parameter coset curve `t ↦ q₀ * exp(t • pauliDeriv u)`. -/
theorem contMDiff_mul_lieExp_pauli (q₀ : SU2) (u : Fin 3 → ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun t : ℝ ↦ q₀ * lieExp (t • pauliDeriv u)) :=
  (contMDiff_su2_iff_entries le_rfl).mpr fun i j ↦
    ((contDiff_mul_exp_entry q₀.1 ((-Complex.I / 2) • pauli u) i j).contMDiff).congr
      fun (t : ℝ) ↦ congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (q₀.1 * M) i j)
        (coe_lieExp_smul_pauliDeriv t u)
/-- Velocity of the one-parameter coset curve `t ↦ q₀ * exp(t • pauliDeriv u)`. -/
theorem curveVelocity_mul_lieExp_pauli (q₀ : SU2) (u : Fin 3 → ℝ) (t : ℝ) :
    curveVelocity 𝓘(ℝ, Fin 3 → ℝ) (fun s ↦ q₀ * lieExp (s • pauliDeriv u)) t =
      pauliVectorField u (q₀ * lieExp (t • pauliDeriv u)) := by
  let γ : ℝ → SU2 := fun s ↦ q₀ * lieExp (s • pauliDeriv u)
  let A : Matrix (Fin 2) (Fin 2) ℂ := (-Complex.I / 2) • pauli u
  have hγ_coe (s : ℝ) : (γ s).1 = q₀.1 * NormedSpace.exp (s • A) := by
    change q₀.1 * ((lieExp (s • pauliDeriv u) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [coe_lieExp_smul_pauliDeriv]
  rw [curveVelocity_eq_pauliVectorField_iff_hasDerivAt_entries
    (((contMDiff_mul_lieExp_pauli q₀ u).mdifferentiable (by simp)).mdifferentiableAt)]
  intro i j; refine ((hasDerivAt_mul_exp_entry q₀.1 A t i j).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by rw [hγ_coe s])).congr_deriv (by rw [← hγ_coe t])

/-- Lorentzian arc length of the one-parameter coset curve `t ↦ q₀ * exp(t • pauliDeriv u)`. -/
theorem su2LorentzianLength_exp_pauliDeriv (q₀ : SU2) (u : Fin 3 → ℝ) {a b : ℝ} :
    su2LorentzianLength (fun t ↦ q₀ * lieExp (t • pauliDeriv u)) a b =
      (b - a) * √((u 0) ^ 2 - (u 1) ^ 2 - (u 2) ^ 2) := by
  have hint : (fun t ↦ √(-su2LorentzianMetric (q₀ * lieExp (t • pauliDeriv u))
      (curveVelocity 𝓘(ℝ, Fin 3 → ℝ) (fun s ↦ q₀ * lieExp (s • pauliDeriv u)) t)
      (curveVelocity 𝓘(ℝ, Fin 3 → ℝ) (fun s ↦ q₀ * lieExp (s • pauliDeriv u)) t))) =
      fun _ ↦ √((u 0) ^ 2 - (u 1) ^ 2 - (u 2) ^ 2) := by
    funext t
    rw [curveVelocity_mul_lieExp_pauli, su2LorentzianMetric_pauliVectorField]; congr 1; ring
  change ∫ t in a..b, _ = _; rw [hint, intervalIntegral.integral_const, smul_eq_mul]

/-- Local coordinate chart $q \mapsto (y_1, x_2, y_2)$ on the open hemisphere $x_1 \ne 0$
of `SU2`. -/
def su2RealChartCoord (q : SU2) : Fin 3 → ℝ := ![(q.1 0 0).im, (q.1 0 1).re, (q.1 0 1).im]

/-- Definitional unfolding of `su2RealChartCoord`. -/
theorem su2RealChartCoord_def (q : SU2) :
    su2RealChartCoord q = ![(q.1 0 0).im, (q.1 0 1).re, (q.1 0 1).im] := by
  rw [su2RealChartCoord]

/-- Smoothness of `su2RealChartCoord` on `SU2`. -/
theorem contMDiff_su2RealChartCoord :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ su2RealChartCoord := by
  refine contMDiff_pi_module_iff.mpr fun i ↦ ?_
  fin_cases i <;> [exact Complex.imCLM.contDiff.contMDiff.comp (contMDiff_su2_entry 0 0);
    exact Complex.reCLM.contDiff.contMDiff.comp (contMDiff_su2_entry 0 1);
    exact Complex.imCLM.contDiff.contMDiff.comp (contMDiff_su2_entry 0 1)]

/-- `su2RealChartCoord` is a local diffeomorphism at every point with `(q.1 0 0).re ≠ 0`. -/
theorem isLocalDiffeomorphAt_su2RealChartCoord_of_re_ne_zero {q : SU2} (hq : (q.1 0 0).re ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ su2RealChartCoord q := by
  refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv contMDiff_su2RealChartCoord.contMDiffOn
    isOpen_univ (mem_univ q) BoundarylessManifold.isInteriorPoint (by simp) (fun v₁ v₂ hv ↦ ?_) rfl
  have hsub : (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) su2RealChartCoord q) (v₁ - v₂) = 0 := by
    rw [map_sub, hv, sub_self]
  set u : Fin 3 → ℝ := pauliCoordAt q (v₁ - v₂)
  have hvu : v₁ - v₂ = pauliVectorField u q := (pauliVectorField_pauliCoordAt q (v₁ - v₂)).symm
  let γ : ℝ → SU2 := fun t ↦ q * lieExp (t • pauliDeriv u)
  have hγ0 : γ 0 = q := by simp [γ]
  have hγ_vel : curveVelocity 𝓘(ℝ, Fin 3 → ℝ) γ 0 = pauliVectorField u (γ 0) :=
    curveVelocity_mul_lieExp_pauli q u 0
  have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) γ 0 :=
    ((contMDiff_mul_lieExp_pauli q u).mdifferentiable (by simp)).mdifferentiableAt
  have hmap := curveVelocityWithin_map (J := 𝓘(ℝ, Fin 3 → ℝ)) (f := su2RealChartCoord)
    (γ := γ) (s := univ) (t := 0)
    ((contMDiff_su2RealChartCoord.mdifferentiable (by simp)).mdifferentiableAt (x := γ 0))
    uniqueDiffWithinAt_univ hγ_md.mdifferentiableWithinAt
  rw [curveVelocityWithin_univ, curveVelocityWithin_univ, curveVelocity_eq_deriv, hγ_vel,
    hγ0, ← hvu, hsub] at hmap
  have hderiv_coord (i : Fin 3) : deriv (fun t ↦ su2RealChartCoord (γ t) i) 0 = 0 := by
    have hcd : DifferentiableAt ℝ (su2RealChartCoord ∘ γ) 0 :=
      (((contMDiff_su2RealChartCoord.comp (contMDiff_mul_lieExp_pauli q u)).mdifferentiable
        (by simp)).mdifferentiableAt (x := 0)).differentiableAt
    have hi := (hasDerivAt_pi.mp hcd.hasDerivAt i).deriv
    change deriv (fun t ↦ su2RealChartCoord (γ t) i) 0 = (deriv (su2RealChartCoord ∘ γ) 0) i at hi
    rw [hmap] at hi; exact hi
  have hre := hasDerivAt_su2_realCoords_iff.mp
    ((curveVelocity_eq_pauliVectorField_iff_hasDerivAt_entries hγ_md).mp hγ_vel)
  rw [hγ0] at hre
  set x₁ := (q.1 0 0).re; set y₁ := (q.1 0 0).im; set x₂ := (q.1 0 1).re; set y₂ := (q.1 0 1).im
  have hnorm : x₁ ^ 2 + y₁ ^ 2 + x₂ ^ 2 + y₂ ^ 2 = 1 := by
    simpa [x₁, y₁, x₂, y₂, Complex.normSq_apply, pow_two, add_assoc] using
      (mem_specialUnitaryGroup_iff_entries.mp q.2).2.2
  have hr0 : (-u 2 * x₁ - u 0 * x₂ + u 1 * y₂) / 2 = 0 := by
    have h0 := hre.2.1.deriv; change deriv (fun t ↦ su2RealChartCoord (γ t) 0) 0 = _ at h0
    rw [hderiv_coord 0] at h0; exact h0.symm
  have hr1 : (-u 1 * x₁ + u 0 * y₁ - u 2 * y₂) / 2 = 0 := by
    have h1 := hre.2.2.1.deriv; change deriv (fun t ↦ su2RealChartCoord (γ t) 1) 0 = _ at h1
    rw [hderiv_coord 1] at h1; exact h1.symm
  have hr2 : (-u 0 * x₁ - u 1 * y₁ + u 2 * x₂) / 2 = 0 := by
    have h2 := hre.2.2.2.deriv; change deriv (fun t ↦ su2RealChartCoord (γ t) 2) 0 = _ at h2
    rw [hderiv_coord 2] at h2; exact h2.symm
  have hdot : y₁ * u 2 + x₂ * u 1 + y₂ * u 0 = 0 := (mul_eq_zero.mp (show
    x₁ * (y₁ * u 2 + x₂ * u 1 + y₂ * u 0) = 0 by
    linear_combination -2 * y₁ * hr0 - 2 * x₂ * hr1 - 2 * y₂ * hr2)).resolve_left hq
  have hu0 : u 0 = 0 := by
    have h : (x₁ ^ 2 + y₁ ^ 2 + x₂ ^ 2 + y₂ ^ 2) * u 0 = 0 := by
      linear_combination -2 * x₁ * hr2 + 2 * y₁ * hr1 - 2 * x₂ * hr0 + y₂ * hdot
    rw [hnorm, one_mul] at h; exact h
  have hu1 : u 1 = 0 := (mul_eq_zero.mp (show (x₁ ^ 2 + y₂ ^ 2) * u 1 = 0 by
    linear_combination -2 * x₁ * hr1 + 2 * y₂ * hr0 + (x₁ * y₁ + x₂ * y₂) * hu0)).resolve_left
    (ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hq) (sq_nonneg y₂)))
  have hu2 : u 2 = 0 := (mul_eq_zero.mp (show x₁ * u 2 = 0 by
    linear_combination -2 * hr0 - x₂ * hu0 + y₂ * hu1)).resolve_left hq
  have hu_zero : u = 0 := by ext i; fin_cases i <;> assumption
  rw [hu_zero, pauliVectorField_zero] at hvu; exact sub_eq_zero.mp hvu

/-- `su2RealChartCoord` is a local diffeomorphism at the identity `1 : SU2`. -/
theorem isLocalDiffeomorphAt_su2RealChartCoord_one :
    IsLocalDiffeomorphAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ su2RealChartCoord (1 : SU2) :=
  isLocalDiffeomorphAt_su2RealChartCoord_of_re_ne_zero (by simp)

end Papers.arxiv_2607_11592

end
