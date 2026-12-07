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

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import Papers.arxiv_2607_11592.SU2Lorentzian
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.LocalIsometry
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The Lorentzian Problem on $SU(2)$: Sectional Curvature and Non-Isometry Obstructions

Sectional curvature of the left-invariant Lorentzian manifold $(\mathrm{SU}(2), g)$ and general
non-isometry obstructions to spaces of constant sectional curvature:
1. Explicit Koszul Levi-Civita connection `su2LeviCivita` on the Pauli frame `pauliFrame`
   ($X_1, X_2, X_3$) and exact `(1, 3)` Riemann curvature tensor `su2CurvCoord`.
2. Sharp sectional curvature formula `su2LorentzianMetric_sectionalCurvature_pauliVectorField`
   with plane symmetry (`su2LorentzianMetric_sectionalCurvature_comm`) and non-degeneracy
   characterization (`isNonDegeneratePlane_pauliVectorField_iff`), plus the sharp basis-plane
   curvatures $K(X_1, X_2) = K(X_1, X_3) = -1/4$ and $K(X_2, X_3) = 7/4$.
3. Explicit Lean refutations of the literal sectional curvature numerator equation and Examples 1–2
   (as well as the inconsistency with Example 3 and the $D_{v,1}$ connection table) in the source,
   and an explicit degenerate linearly independent plane omitted from the source guard.
4. Naturality of the curvature tensor and sectional curvature under local isometries of
   nondegenerate metrics (`isLocalIsometry_sectionalCurvature`), together with general
   non-isometry obstructions between $(\mathrm{SU}(2), g)$ and any constant-sectional-curvature
   manifold (`not_isLocalIsometry_su2_of_constantSectionalCurvature`,
   `not_isLocalIsometry_of_constantSectionalCurvature_to_su2`; concrete 3D Minkowski, de Sitter,
   and anti-de Sitter instantiations are in `Papers.«arxiv-2607.11592».ConstantCurvatureModels`).

## Main declarations

* `Papers.«arxiv-2607.11592».su2NablaCoord`,
  `Papers.«arxiv-2607.11592».su2LeviCivita_pauliVectorField`
* `Papers.«arxiv-2607.11592».su2CurvCoord`,
  `Papers.«arxiv-2607.11592».su2LeviCivita_curvatureTensor_pauliVectorField`
* `Papers.«arxiv-2607.11592».su2LorentzianMetric_sectionalCurvature_pauliVectorField`,
  `Papers.«arxiv-2607.11592».su2LorentzianMetric_sectionalCurvature_pauliFrame_zero_one`,
  `Papers.«arxiv-2607.11592».su2LorentzianMetric_sectionalCurvature_pauliFrame_zero_two`,
  `Papers.«arxiv-2607.11592».su2LorentzianMetric_sectionalCurvature_pauliFrame_one_two`
* `Papers.«arxiv-2607.11592».exists_disproof_paperSectionalFormula`,
  `Papers.«arxiv-2607.11592».exists_linearIndependent_degenerate_plane`
* `Papers.«arxiv-2607.11592».isLocalIsometry_sectionalCurvature`,
  `Papers.«arxiv-2607.11592».not_isLocalIsometry_su2_of_constantSectionalCurvature`,
  `Papers.«arxiv-2607.11592».not_isLocalIsometry_of_constantSectionalCurvature_to_su2`

## Source correspondence

* `main.tex` (`arXiv:2607.11592v1`), Section 5
  (Theorem 4, Eq. (34), Examples 1--3, and Corollary 4).

## Formalization notes

* In Eq. (34) (Theorem 4, `main.tex:2284--2291`, `arXiv:2607.11592v1`), intermediate sign and
  coefficient slips in $D_{v,1}^2$, $D_{w,v,l,m}^k$, and $R_{v,w,v}^k$ (`main.tex:2342--2398`) lead
  to an asymmetric sectional-curvature numerator that evaluates to `1/4` on `(X_1, X_2)` (Example 1,
  `main.tex:2296`), `1/4` on `(X_1, X_3)` and `(X_3, X_1)` (Example 2, `main.tex:2307, 2311`), and
  `3/4` on `(X_3, X_2)` vs `7/4` on `(X_2, X_3)` (Example 3, `main.tex:2322`), while omitting the
  non-degenerate plane condition $Q(v, w) \ne 0$. See `exists_disproof_paperSectionalFormula`,
  `exists_linearIndependent_degenerate_plane`, and
  `su2LorentzianMetric_sectionalCurvature_pauliVectorField`.
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Metric Set TopologicalSpace
  VectorField
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2607_11592

open TauCeti TauCeti.Lie TauCeti.Manifold
open scoped Papers.arxiv_2607_11592

/-! ### 1. Koszul Levi-Civita Connection and Curvature Tensor on `SU(2)` -/

/-- Smoothness instance for the Levi-Civita covariant derivative `su2LeviCivita`. -/
scoped instance instContMDiffCovariantDerivativeSU2LeviCivita :
    ContMDiffCovariantDerivative su2LeviCivita ∞ :=
  isLeviCivitaConnection_su2.contMDiffCovariantDerivative le_rfl

private lemma pauliFrame_eq_pauliVectorField (j : Fin 3) (q : SU2) :
    pauliFrame j q = pauliVectorField (Pi.single j 1) q := by
  rw [← pauliCoordAt_pauliFrame q j, pauliVectorField_pauliCoordAt]

private lemma pauliFrame_eq (j : Fin 3) :
    pauliFrame j = pauliVectorField (Pi.single j 1) :=
  funext (pauliFrame_eq_pauliVectorField j)

/-- Algebraic Levi-Civita connection coordinates for left-invariant vector fields on `SU2`,
representing $\nabla_{X_x} X_y$ in the Pauli frame `(X_1, X_2, X_3)`. -/
def su2NablaCoord (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(1 / 2 : ℝ) * (x 1 * y 2 - x 2 * y 1),
    -(1 / 2 : ℝ) * x 2 * y 0 - (3 / 2 : ℝ) * x 0 * y 2,
    (3 / 2 : ℝ) * x 0 * y 1 + (1 / 2 : ℝ) * x 1 * y 0]

/-- Coordinate evaluation of `su2NablaCoord` at index `0`. -/
@[simp] theorem su2NablaCoord_apply_zero (x y : Fin 3 → ℝ) :
    su2NablaCoord x y 0 = (1 / 2 : ℝ) * (x 1 * y 2 - x 2 * y 1) := by rw [su2NablaCoord]; rfl

/-- Coordinate evaluation of `su2NablaCoord` at index `1`. -/
@[simp] theorem su2NablaCoord_apply_one (x y : Fin 3 → ℝ) :
    su2NablaCoord x y 1 = -(1 / 2 : ℝ) * x 2 * y 0 - (3 / 2 : ℝ) * x 0 * y 2 := by
  rw [su2NablaCoord]; rfl

/-- Coordinate evaluation of `su2NablaCoord` at index `2`. -/
@[simp] theorem su2NablaCoord_apply_two (x y : Fin 3 → ℝ) :
    su2NablaCoord x y 2 = (3 / 2 : ℝ) * x 0 * y 1 + (1 / 2 : ℝ) * x 1 * y 0 := by
  rw [su2NablaCoord]; rfl

private lemma pauliVectorField_sub (x y : Fin 3 → ℝ) (q : SU2) :
    pauliVectorField (x - y) q = pauliVectorField x q - pauliVectorField y q := by
  have h : x - y = x + (-1 : ℝ) • y := by ext i; simp [sub_eq_add_neg]
  rw [h, pauliVectorField_add, pauliVectorField_smul, neg_one_smul, ← sub_eq_add_neg]

private lemma su2_eq_of_metric_pauliFrame (q : SU2)
    {u v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q}
    (h : ∀ i : Fin 3, su2LorentzianMetric q u (pauliFrame i q) =
      su2LorentzianMetric q v (pauliFrame i q)) : u = v := by
  rw [← sub_eq_zero]
  refine (su2LorentzianMetric.nondegenerate q).1 _ fun w ↦ ?_
  rw [← pauliVectorField_pauliCoordAt q w, pauliVectorField_eq_sum]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hsub : (su2LorentzianMetric q (u - v)) (pauliFrame i q) =
      su2LorentzianMetric q u (pauliFrame i q) - su2LorentzianMetric q v (pauliFrame i q) := by
    rw [map_sub, sub_apply]
  change pauliCoordAt q w i * (su2LorentzianMetric q (u - v)) (pauliFrame i q) = 0
  rw [hsub, h i, sub_self, mul_zero]

/-- Explicit Levi-Civita covariant derivative $\nabla_{X_x} X_y = X_{\mathrm{su2NablaCoord}\ x\ y}$
for left-invariant Pauli vector fields on `SU2`. -/
theorem su2LeviCivita_pauliVectorField (x y : Fin 3 → ℝ) (q : SU2) :
    su2LeviCivita (pauliVectorField y) q (pauliVectorField x q) =
      pauliVectorField (su2NablaCoord x y) q := by
  refine su2_eq_of_metric_pauliFrame q fun i ↦ ?_
  have hX := (contMDiff_pauliVectorField x q).mdifferentiableAt (by simp)
  have hY := (contMDiff_pauliVectorField y q).mdifferentiableAt (by simp)
  have hZ := (contMDiff_pauliFrame i q).mdifferentiableAt (by simp)
  have hkos := isLeviCivitaConnection_su2.two_apply_eq_koszul hX hY hZ
  rw [ContMDiffNondegenerateMetric.koszul_apply] at hkos
  have hconst (a b : Fin 3 → ℝ) :
      (fun r : SU2 ↦ su2LorentzianMetric r (pauliVectorField a r) (pauliVectorField b r)) =
        fun _ ↦ -(a 0 * b 0) + a 1 * b 1 + a 2 * b 2 :=
    funext fun r ↦ su2LorentzianMetric_pauliVectorField r a b
  rw [pauliFrame_eq, hconst, hconst, hconst, mvfderiv_const, mvfderiv_const, mvfderiv_const,
    zero_apply, zero_apply, zero_apply, mlieBracket_pauliVectorField,
    mlieBracket_pauliVectorField, mlieBracket_pauliVectorField,
    su2LorentzianMetric_pauliVectorField, su2LorentzianMetric_pauliVectorField,
    su2LorentzianMetric_pauliVectorField] at hkos
  rw [pauliFrame_eq_pauliVectorField, su2LorentzianMetric_pauliVectorField]
  fin_cases i <;> simp [cross_apply] at hkos ⊢ <;> linarith

private lemma su2LeviCivita_pauliFrame_eq (i j : Fin 3) (c : ℝ) (k : Fin 3)
    (h : su2NablaCoord (Pi.single j 1) (Pi.single i 1) = c • Pi.single k 1) (q : SU2) :
    su2LeviCivita (pauliFrame i) q (pauliFrame j q) = c • pauliFrame k q := by
  simp only [pauliFrame_eq]; rw [su2LeviCivita_pauliVectorField, h, pauliVectorField_smul]

/-- $\nabla_{X_1} X_1 = 0$ on `SU2`. -/
@[simp] theorem su2LeviCivita_pauliFrame_zero_zero (q : SU2) :
    su2LeviCivita (pauliFrame 0) q (pauliFrame 0 q) = 0 := by
  simpa using su2LeviCivita_pauliFrame_eq 0 0 0 0 (by ext i; fin_cases i <;> simp) q

/-- $\nabla_{X_1} X_2 = \frac{3}{2} X_3$ on `SU2`. -/
@[simp] theorem su2LeviCivita_pauliFrame_zero_one (q : SU2) :
    su2LeviCivita (pauliFrame 1) q (pauliFrame 0 q) = (3 / 2 : ℝ) • pauliFrame 2 q :=
  su2LeviCivita_pauliFrame_eq 1 0 (3 / 2) 2 (by ext i; fin_cases i <;> simp) q

/-- $\nabla_{X_1} X_3 = -\frac{3}{2} X_2$ on `SU2`. -/
@[simp] theorem su2LeviCivita_pauliFrame_zero_two (q : SU2) :
    su2LeviCivita (pauliFrame 2) q (pauliFrame 0 q) = -(3 / 2 : ℝ) • pauliFrame 1 q :=
  su2LeviCivita_pauliFrame_eq 2 0 (-(3 / 2)) 1 (by ext i; fin_cases i <;> simp) q

/-- $\nabla_{X_2} X_1 = \frac{1}{2} X_3$ on `SU2`. -/
@[simp] theorem su2LeviCivita_pauliFrame_one_zero (q : SU2) :
    su2LeviCivita (pauliFrame 0) q (pauliFrame 1 q) = (1 / 2 : ℝ) • pauliFrame 2 q :=
  su2LeviCivita_pauliFrame_eq 0 1 (1 / 2) 2 (by ext i; fin_cases i <;> simp) q

/-- $\nabla_{X_2} X_2 = 0$ on `SU2`. -/
@[simp] theorem su2LeviCivita_pauliFrame_one_one (q : SU2) :
    su2LeviCivita (pauliFrame 1) q (pauliFrame 1 q) = 0 := by
  simpa using su2LeviCivita_pauliFrame_eq 1 1 0 0 (by ext i; fin_cases i <;> simp) q

/-- $\nabla_{X_2} X_3 = \frac{1}{2} X_1$ on `SU2`. -/
@[simp] theorem su2LeviCivita_pauliFrame_one_two (q : SU2) :
    su2LeviCivita (pauliFrame 2) q (pauliFrame 1 q) = (1 / 2 : ℝ) • pauliFrame 0 q :=
  su2LeviCivita_pauliFrame_eq 2 1 (1 / 2) 0 (by ext i; fin_cases i <;> simp) q

/-- $\nabla_{X_3} X_1 = -\frac{1}{2} X_2$ on `SU2`. -/
@[simp] theorem su2LeviCivita_pauliFrame_two_zero (q : SU2) :
    su2LeviCivita (pauliFrame 0) q (pauliFrame 2 q) = -(1 / 2 : ℝ) • pauliFrame 1 q :=
  su2LeviCivita_pauliFrame_eq 0 2 (-(1 / 2)) 1 (by ext i; fin_cases i <;> simp) q

/-- $\nabla_{X_3} X_2 = -\frac{1}{2} X_1$ on `SU2`. -/
@[simp] theorem su2LeviCivita_pauliFrame_two_one (q : SU2) :
    su2LeviCivita (pauliFrame 1) q (pauliFrame 2 q) = -(1 / 2 : ℝ) • pauliFrame 0 q :=
  su2LeviCivita_pauliFrame_eq 1 2 (-(1 / 2)) 0 (by ext i; fin_cases i <;> simp) q

/-- $\nabla_{X_3} X_3 = 0$ on `SU2`. -/
@[simp] theorem su2LeviCivita_pauliFrame_two_two (q : SU2) :
    su2LeviCivita (pauliFrame 2) q (pauliFrame 2 q) = 0 := by
  simpa using su2LeviCivita_pauliFrame_eq 2 2 0 0 (by ext i; fin_cases i <;> simp) q

/-- Coordinate expression of the Riemann curvature tensor $R(X_v, X_w) X_z$ on `SU2` in the
Pauli frame. -/
def su2CurvCoord (v w z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(1 / 4 : ℝ) * (v 0 * w 1 - v 1 * w 0) * z 1 -
      (1 / 4 : ℝ) * (v 0 * w 2 - v 2 * w 0) * z 2,
    -(1 / 4 : ℝ) * (v 0 * w 1 - v 1 * w 0) * z 0 +
      (7 / 4 : ℝ) * (v 1 * w 2 - v 2 * w 1) * z 2,
    -(1 / 4 : ℝ) * (v 0 * w 2 - v 2 * w 0) * z 0 -
      (7 / 4 : ℝ) * (v 1 * w 2 - v 2 * w 1) * z 1]

/-- Exact `(1, 3)` curvature tensor $R(X_v, X_w) X_z = X_{\mathrm{su2CurvCoord}\ v\ w\ z}$ on
`SU2`. -/
theorem su2LeviCivita_curvatureTensor_pauliVectorField (q : SU2) (v w z : Fin 3 → ℝ) :
    su2LeviCivita.curvatureTensor q (pauliVectorField v q) (pauliVectorField w q)
        (pauliVectorField z q) =
      pauliVectorField (su2CurvCoord v w z) q := by
  rw [su2LeviCivita.curvatureTensor_apply q (contMDiff_pauliVectorField v)
      (contMDiff_pauliVectorField w) (contMDiff_pauliVectorField z),
    CovariantDerivative.curvatureOperator_apply]
  have h1 : (fun y ↦ su2LeviCivita (pauliVectorField z) y (pauliVectorField w y)) =
      pauliVectorField (su2NablaCoord w z) := funext (su2LeviCivita_pauliVectorField w z)
  have h2 : (fun y ↦ su2LeviCivita (pauliVectorField z) y (pauliVectorField v y)) =
      pauliVectorField (su2NablaCoord v z) := funext (su2LeviCivita_pauliVectorField v z)
  rw [h1, h2, mlieBracket_pauliVectorField, su2LeviCivita_pauliVectorField,
    su2LeviCivita_pauliVectorField, su2LeviCivita_pauliVectorField,
    ← pauliVectorField_sub, ← pauliVectorField_sub]
  congr 1; ext i; rw [su2CurvCoord]
  simp only [Pi.sub_apply, su2NablaCoord, cross_apply]
  fin_cases i <;> simp <;> ring

/-- Exact curvature numerator $g(R(X_v, X_w) X_w, X_v)$ on `SU2`:
$$\frac{7}{4}(v_2 w_3 - v_3 w_2)^2 + \frac{1}{4}(v_3 w_1 - v_1 w_3)^2 +
\frac{1}{4}(v_1 w_2 - v_2 w_1)^2.$$ -/
theorem su2LorentzianMetric_curvatureTensor_pauliVectorField_numerator
    (q : SU2) (v w : Fin 3 → ℝ) :
    su2LorentzianMetric q
        (su2LeviCivita.curvatureTensor q (pauliVectorField v q) (pauliVectorField w q)
          (pauliVectorField w q)) (pauliVectorField v q) =
      (7 / 4 : ℝ) * (v 1 * w 2 - v 2 * w 1) ^ 2 +
        (1 / 4 : ℝ) * (v 2 * w 0 - v 0 * w 2) ^ 2 +
        (1 / 4 : ℝ) * (v 0 * w 1 - v 1 * w 0) ^ 2 := by
  rw [su2LeviCivita_curvatureTensor_pauliVectorField, su2LorentzianMetric_pauliVectorField,
    su2CurvCoord]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]; ring

/-- Exact Gram discriminant `planeDisc` on `SU2`:
$$Q(X_v, X_w) = (v_2 w_3 - v_3 w_2)^2 - (v_3 w_1 - v_1 w_3)^2 - (v_1 w_2 - v_2 w_1)^2.$$ -/
theorem su2LorentzianMetric_planeDisc_pauliVectorField (q : SU2) (v w : Fin 3 → ℝ) :
    su2LorentzianMetric.planeDisc q (pauliVectorField v q) (pauliVectorField w q) =
      (v 1 * w 2 - v 2 * w 1) ^ 2 - (v 2 * w 0 - v 0 * w 2) ^ 2 -
        (v 0 * w 1 - v 1 * w 0) ^ 2 := by
  rw [ContMDiffNondegenerateMetric.planeDisc_def, su2LorentzianMetric_pauliVectorField,
    su2LorentzianMetric_pauliVectorField, su2LorentzianMetric_pauliVectorField]; ring

/-- Characterization of non-degenerate 2-planes on `SU2` in Pauli coordinates. -/
theorem isNonDegeneratePlane_pauliVectorField_iff (q : SU2) (v w : Fin 3 → ℝ) :
    su2LorentzianMetric.IsNonDegeneratePlane q (pauliVectorField v q) (pauliVectorField w q) ↔
      (v 1 * w 2 - v 2 * w 1) ^ 2 - (v 2 * w 0 - v 0 * w 2) ^ 2 -
        (v 0 * w 1 - v 1 * w 0) ^ 2 ≠ 0 := by
  rw [ContMDiffNondegenerateMetric.isNonDegeneratePlane_iff,
    su2LorentzianMetric_planeDisc_pauliVectorField]

/-! ### 2. Sharp Sectional Curvature Formula, Examples, and Source Discrepancies -/

/-- Explicit sectional curvature of Lorentzian `SU2` in Pauli coordinates `(v, w)`:
$$K(X_v, X_w) = \frac{\frac{7}{4}(v_2 w_3 - v_3 w_2)^2 + \frac{1}{4}(v_3 w_1 - v_1 w_3)^2 +
\frac{1}{4}(v_1 w_2 - v_2 w_1)^2}{(v_2 w_3 - v_3 w_2)^2 - (v_3 w_1 - v_1 w_3)^2 -
(v_1 w_2 - v_2 w_1)^2}.$$ -/
theorem su2LorentzianMetric_sectionalCurvature_pauliVectorField (q : SU2) (v w : Fin 3 → ℝ) :
    su2LorentzianMetric.sectionalCurvature su2LeviCivita q
        (pauliVectorField v q) (pauliVectorField w q) =
      ((7 / 4 : ℝ) * (v 1 * w 2 - v 2 * w 1) ^ 2 +
        (1 / 4 : ℝ) * (v 2 * w 0 - v 0 * w 2) ^ 2 +
        (1 / 4 : ℝ) * (v 0 * w 1 - v 1 * w 0) ^ 2) /
      ((v 1 * w 2 - v 2 * w 1) ^ 2 - (v 2 * w 0 - v 0 * w 2) ^ 2 -
        (v 0 * w 1 - v 1 * w 0) ^ 2) := by
  rw [ContMDiffNondegenerateMetric.sectionalCurvature_def,
    su2LorentzianMetric_curvatureTensor_pauliVectorField_numerator,
    su2LorentzianMetric_planeDisc_pauliVectorField]

/-- On any non-degenerate 2-plane in `SU2`, clearing the denominator yields the exact curvature
numerator polynomial. -/
theorem su2LorentzianMetric_sectionalCurvature_mul_planeDisc_of_isNonDegeneratePlane
    (q : SU2) (v w : Fin 3 → ℝ)
    (hnd : su2LorentzianMetric.IsNonDegeneratePlane q
      (pauliVectorField v q) (pauliVectorField w q)) :
    su2LorentzianMetric.sectionalCurvature su2LeviCivita q
        (pauliVectorField v q) (pauliVectorField w q) *
      su2LorentzianMetric.planeDisc q (pauliVectorField v q) (pauliVectorField w q) =
      (7 / 4 : ℝ) * (v 1 * w 2 - v 2 * w 1) ^ 2 +
        (1 / 4 : ℝ) * (v 2 * w 0 - v 0 * w 2) ^ 2 +
        (1 / 4 : ℝ) * (v 0 * w 1 - v 1 * w 0) ^ 2 := by
  rw [ContMDiffNondegenerateMetric.isNonDegeneratePlane_iff] at hnd
  rw [ContMDiffNondegenerateMetric.sectionalCurvature_def, div_mul_cancel₀ _ hnd,
    su2LorentzianMetric_curvatureTensor_pauliVectorField_numerator]

/-- Plane-swap symmetry $K(u, v) = K(v, u)$ of Lorentzian sectional curvature on `SU2`. -/
theorem su2LorentzianMetric_sectionalCurvature_comm (q : SU2)
    (u v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q) :
    su2LorentzianMetric.sectionalCurvature su2LeviCivita q u v =
      su2LorentzianMetric.sectionalCurvature su2LeviCivita q v u :=
  isLeviCivitaConnection_su2.isMetricCompatible.sectionalCurvature_comm q u v

/-- Non-degeneracy of the `span(X_1, X_2)` plane on `SU2`. -/
theorem isNonDegeneratePlane_pauliFrame_zero_one (q : SU2) :
    su2LorentzianMetric.IsNonDegeneratePlane q (pauliFrame 0 q) (pauliFrame 1 q) := by
  simp only [pauliFrame_eq_pauliVectorField, isNonDegeneratePlane_pauliVectorField_iff]; norm_num

/-- Non-degeneracy of the `span(X_1, X_3)` plane on `SU2`. -/
theorem isNonDegeneratePlane_pauliFrame_zero_two (q : SU2) :
    su2LorentzianMetric.IsNonDegeneratePlane q (pauliFrame 0 q) (pauliFrame 2 q) := by
  simp only [pauliFrame_eq_pauliVectorField, isNonDegeneratePlane_pauliVectorField_iff]; norm_num

/-- Non-degeneracy of the `span(X_2, X_3)` plane on `SU2`. -/
theorem isNonDegeneratePlane_pauliFrame_one_two (q : SU2) :
    su2LorentzianMetric.IsNonDegeneratePlane q (pauliFrame 1 q) (pauliFrame 2 q) := by
  simp only [pauliFrame_eq_pauliVectorField, isNonDegeneratePlane_pauliVectorField_iff]; norm_num

/-- Sectional curvature $K(X_1, X_2) = -1/4$ on `SU2`. -/
theorem su2LorentzianMetric_sectionalCurvature_pauliFrame_zero_one (q : SU2) :
    su2LorentzianMetric.sectionalCurvature su2LeviCivita q (pauliFrame 0 q) (pauliFrame 1 q) =
      -(1 / 4 : ℝ) := by
  simp only [pauliFrame_eq]; rw [su2LorentzianMetric_sectionalCurvature_pauliVectorField]; norm_num

/-- Sectional curvature $K(X_2, X_1) = -1/4$ on `SU2`. -/
theorem su2LorentzianMetric_sectionalCurvature_pauliFrame_one_zero (q : SU2) :
    su2LorentzianMetric.sectionalCurvature su2LeviCivita q (pauliFrame 1 q) (pauliFrame 0 q) =
      -(1 / 4 : ℝ) := by
  rw [su2LorentzianMetric_sectionalCurvature_comm,
    su2LorentzianMetric_sectionalCurvature_pauliFrame_zero_one]

/-- Sectional curvature $K(X_1, X_3) = -1/4$ on `SU2`. -/
theorem su2LorentzianMetric_sectionalCurvature_pauliFrame_zero_two (q : SU2) :
    su2LorentzianMetric.sectionalCurvature su2LeviCivita q (pauliFrame 0 q) (pauliFrame 2 q) =
      -(1 / 4 : ℝ) := by
  simp only [pauliFrame_eq]; rw [su2LorentzianMetric_sectionalCurvature_pauliVectorField]; norm_num

/-- Sectional curvature $K(X_3, X_1) = -1/4$ on `SU2`. -/
theorem su2LorentzianMetric_sectionalCurvature_pauliFrame_two_zero (q : SU2) :
    su2LorentzianMetric.sectionalCurvature su2LeviCivita q (pauliFrame 2 q) (pauliFrame 0 q) =
      -(1 / 4 : ℝ) := by
  rw [su2LorentzianMetric_sectionalCurvature_comm,
    su2LorentzianMetric_sectionalCurvature_pauliFrame_zero_two]

/-- Sectional curvature $K(X_2, X_3) = 7/4$ on `SU2`. -/
theorem su2LorentzianMetric_sectionalCurvature_pauliFrame_one_two (q : SU2) :
    su2LorentzianMetric.sectionalCurvature su2LeviCivita q (pauliFrame 1 q) (pauliFrame 2 q) =
      (7 / 4 : ℝ) := by
  simp only [pauliFrame_eq]; rw [su2LorentzianMetric_sectionalCurvature_pauliVectorField]; norm_num

/-- Sectional curvature $K(X_3, X_2) = 7/4$ on `SU2`. -/
theorem su2LorentzianMetric_sectionalCurvature_pauliFrame_two_one (q : SU2) :
    su2LorentzianMetric.sectionalCurvature su2LeviCivita q (pauliFrame 2 q) (pauliFrame 1 q) =
      (7 / 4 : ℝ) := by
  rw [su2LorentzianMetric_sectionalCurvature_comm,
    su2LorentzianMetric_sectionalCurvature_pauliFrame_one_two]

/-- Asymmetric numerator polynomial `paperSectionalNumerator` in Pauli coordinates `(v, w)` tested
against the sectional curvature of `SU2`. -/
def paperSectionalNumerator (v w : Fin 3 → ℝ) : ℝ :=
  w 0 * w 0 * (v 1 * v 1 / 4 - v 2 * v 2 / 4) +
    w 1 * w 1 * (-(v 0 * v 0 / 4) + 3 * v 2 * v 2 / 4) +
    w 2 * w 2 * (-(v 0 * v 0 / 4) + 7 * v 1 * v 1 / 4) -
    w 0 * w 2 * (v 0 * v 2 / 2) - w 1 * w 2 * (5 * v 1 * v 2 / 2)

/-- Gram denominator polynomial `paperSectionalDenominator` in Pauli coordinates `(v, w)`. -/
def paperSectionalDenominator (v w : Fin 3 → ℝ) : ℝ :=
  (-(v 0 ^ 2) + (v 1 ^ 2 + v 2 ^ 2)) * (-(w 0 ^ 2) + (w 1 ^ 2 + w 2 ^ 2)) -
    (-v 0 * w 0 + v 1 * w 1 + v 2 * w 2) ^ 2

/-- Quotient `paperSectionalNumerator v w / paperSectionalDenominator v w` in Pauli coordinates. -/
def paperSectionalFormula (v w : Fin 3 → ℝ) : ℝ :=
  paperSectionalNumerator v w / paperSectionalDenominator v w

/-- `paperSectionalDenominator` agrees with `su2LorentzianMetric.planeDisc`. -/
theorem paperSectionalDenominator_eq_planeDisc (q : SU2) (v w : Fin 3 → ℝ) :
    paperSectionalDenominator v w =
      su2LorentzianMetric.planeDisc q (pauliVectorField v q) (pauliVectorField w q) := by
  rw [paperSectionalDenominator, su2LorentzianMetric_planeDisc_pauliVectorField]; ring

/-- Counterexample showing that `paperSectionalFormula` disagrees with the sectional curvature of
Lorentzian `SU2` on `(X_1, X_2)` (`1/4` vs `-1/4`), on `(X_1, X_3)` and `(X_3, X_1)` (`1/4` vs
`-1/4`), and on `(X_3, X_2)` (`3/4` vs `7/4`), fails plane symmetry (`1/4 ≠ -1/4`), has nonzero
numerator on the identical pair `(X_1 + X_3, X_1 + X_3)` (`-1 ≠ 0`), and that $\nabla_{X_1} X_3$
has $X_2$-component `-3/2 ≠ -1/2`. -/
theorem exists_disproof_paperSectionalFormula (q : SU2) :
    ¬ (∀ (v w : Fin 3 → ℝ),
        su2LorentzianMetric.IsNonDegeneratePlane q (pauliVectorField v q) (pauliVectorField w q) →
        su2LorentzianMetric.sectionalCurvature su2LeviCivita q
          (pauliVectorField v q) (pauliVectorField w q) = paperSectionalFormula v w) ∧
    paperSectionalFormula (Pi.single 0 1) (Pi.single 1 1) = (1 / 4 : ℝ) ∧
    paperSectionalFormula (Pi.single 1 1) (Pi.single 0 1) = -(1 / 4 : ℝ) ∧
    paperSectionalFormula (Pi.single 0 1) (Pi.single 2 1) = (1 / 4 : ℝ) ∧
    paperSectionalFormula (Pi.single 2 1) (Pi.single 0 1) = (1 / 4 : ℝ) ∧
    paperSectionalFormula (Pi.single 2 1) (Pi.single 1 1) = (3 / 4 : ℝ) ∧
    paperSectionalNumerator ![1, 0, 1] ![1, 0, 1] = (-1 : ℝ) ∧
    pauliCoordAt q (su2LeviCivita (pauliVectorField (Pi.single 2 1)) q (pauliFrame 0 q)) 1 ≠
      -(1 / 2 : ℝ) := by
  have h01 : paperSectionalFormula (Pi.single 0 1) (Pi.single 1 1) = (1 / 4 : ℝ) := by
    simp [paperSectionalFormula, paperSectionalNumerator, paperSectionalDenominator]
  have h10 : paperSectionalFormula (Pi.single 1 1) (Pi.single 0 1) = -(1 / 4 : ℝ) := by
    simp [paperSectionalFormula, paperSectionalNumerator, paperSectionalDenominator]; norm_num
  have h02 : paperSectionalFormula (Pi.single 0 1) (Pi.single 2 1) = (1 / 4 : ℝ) := by
    simp [paperSectionalFormula, paperSectionalNumerator, paperSectionalDenominator]
  have h20 : paperSectionalFormula (Pi.single 2 1) (Pi.single 0 1) = (1 / 4 : ℝ) := by
    simp [paperSectionalFormula, paperSectionalNumerator, paperSectionalDenominator]
  have h21 : paperSectionalFormula (Pi.single 2 1) (Pi.single 1 1) = (3 / 4 : ℝ) := by
    simp [paperSectionalFormula, paperSectionalNumerator, paperSectionalDenominator]
  have hself : paperSectionalNumerator ![1, 0, 1] ![1, 0, 1] = (-1 : ℝ) := by
    simp [paperSectionalNumerator]; norm_num
  have hDv1 : pauliCoordAt q
      (su2LeviCivita (pauliVectorField (Pi.single 2 1)) q (pauliFrame 0 q)) 1 ≠ -(1 / 2 : ℝ) := by
    rw [pauliFrame_eq_pauliVectorField, su2LeviCivita_pauliVectorField,
      pauliCoordAt_pauliVectorField, su2NablaCoord_apply_one]; norm_num
  refine ⟨fun h ↦ ?_, h01, h10, h02, h20, h21, hself, hDv1⟩
  have hnd := isNonDegeneratePlane_pauliFrame_zero_one q
  rw [pauliFrame_eq_pauliVectorField, pauliFrame_eq_pauliVectorField] at hnd
  have heq := h (Pi.single 0 1) (Pi.single 1 1) hnd
  rw [← pauliFrame_eq_pauliVectorField, ← pauliFrame_eq_pauliVectorField,
    su2LorentzianMetric_sectionalCurvature_pauliFrame_zero_one, h01] at heq
  norm_num at heq

/-- Omitted non-degeneracy guard witness: the linearly independent pair `(X_1 + X_2, X_3)` spans
a degenerate null 2-plane ($Q = 0$). -/
theorem exists_linearIndependent_degenerate_plane (q : SU2) :
    LinearIndependent ℝ ![pauliVectorField ![1, 1, 0] q, pauliVectorField ![0, 0, 1] q] ∧
      ¬ su2LorentzianMetric.IsNonDegeneratePlane q
        (pauliVectorField ![1, 1, 0] q) (pauliVectorField ![0, 0, 1] q) := by
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]; intro c hc i
    have hcoord := congrArg (pauliCoordAt q) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      pauliCoordAt_pauliVectorField, map_zero] at hcoord
    have h0 := congrFun hcoord 0; have h2 := congrFun hcoord 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h2
    fin_cases i; exacts [by simpa using h0, by simpa using h2]
  · rw [isNonDegeneratePlane_pauliVectorField_iff]; norm_num

/-! ### 3. Naturality of Curvature under Local Isometries -/

section LocalIsometryCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {g' : ContMDiffNondegenerateMetric (I := J) (M := N)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {cov' : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
  [ContMDiffCovariantDerivative cov ∞] [ContMDiffCovariantDerivative cov' ∞]
  {f : M → N}

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] [T2Space N] in
/-- A local isometry preserves the Gram discriminant `planeDisc`. -/
theorem isLocalIsometry_planeDisc (hf : g.IsLocalIsometry g' f)
    (x : M) (u v : TangentSpace I x) :
    g'.planeDisc (f x) (mfderiv I J f x u) (mfderiv I J f x v) = g.planeDisc x u v := by
  simp only [ContMDiffNondegenerateMetric.planeDisc_def, hf.apply_mfderiv]

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] [T2Space N] in
/-- A local isometry preserves non-degeneracy of tangent 2-planes. -/
theorem isLocalIsometry_isNonDegeneratePlane_iff (hf : g.IsLocalIsometry g' f)
    (x : M) (u v : TangentSpace I x) :
    g'.IsNonDegeneratePlane (f x) (mfderiv I J f x u) (mfderiv I J f x v) ↔
      g.IsNonDegeneratePlane x u v := by
  simp only [ContMDiffNondegenerateMetric.isNonDegeneratePlane_iff, isLocalIsometry_planeDisc hf]

omit [T2Space M] [T2Space N] [ContMDiffCovariantDerivative cov ∞] in
private lemma isLocalIsometry_mfderiv_curvatureOperator_mpullback
    (hf : g.IsLocalIsometry g' f)
    (hcov : g.IsLeviCivitaConnection cov) (hcov' : g'.IsLeviCivitaConnection cov')
    {X Y Z : Π y : N, TangentSpace J y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    mfderiv I J f x (cov.curvatureOperator
        (mpullback I J f X) (mpullback I J f Y) (mpullback I J f Z) x) =
      cov'.curvatureOperator X Y Z (f x) := by
  have hZd : MDiff (T% Z) := hZ.mdifferentiable (by simp)
  have hpull : ∀ {W : Π y : N, TangentSpace J y},
      (fun y ↦ cov (mpullback I J f Z) y (mpullback I J f W y)) =
        mpullback I J f (fun y ↦ cov' Z y (W y)) := fun {W} ↦
    funext fun y ↦ hf.mpullback_apply_mpullback_of_isLeviCivitaConnection hcov hcov' (hZd (f y))
  have hsmooth : ∀ {W : Π y : N, TangentSpace J y}, CMDiff ∞ (T% W) →
      MDiff (T% (fun y ↦ cov' Z y (W y))) := fun hW ↦
    ((cov'.contMDiff_apply hW (by simpa using hZ)).mdifferentiable (by simp))
  have hbracket : mlieBracket I (mpullback I J f X) (mpullback I J f Y) x =
      mpullback I J f (mlieBracket J X Y) x := by
    let _ : IsManifold I (minSmoothness ℝ 2) M := by
      rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
    let _ : IsManifold J (minSmoothness ℝ 2) N := by
      rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
    exact (mpullback_mlieBracket (hX.mdifferentiable (by simp) (f x))
      (hY.mdifferentiable (by simp) (f x)) hf.contMDiff.contMDiffAt (by simp)).symm
  rw [curvatureOperator_apply, curvatureOperator_apply, hpull, hpull, hbracket, map_sub, map_sub,
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection hcov hcov' (hsmooth hY (f x)),
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection hcov hcov' (hsmooth hX (f x)),
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection hcov hcov' (hZd (f x)),
    hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback]

/-- **Naturality of the Riemann curvature tensor** under local isometries of nondegenerate metrics:
`df_x (R(u, v) w) = R'(df_x u, df_x v) (df_x w)`. -/
theorem isLocalIsometry_mfderiv_curvatureTensor (hf : g.IsLocalIsometry g' f)
    (hcov : g.IsLeviCivitaConnection cov) (hcov' : g'.IsLeviCivitaConnection cov')
    (x : M) (u v w : TangentSpace I x) :
    mfderiv I J f x (cov.curvatureTensor x u v w) =
      cov'.curvatureTensor (f x) (mfderiv I J f x u)
        (mfderiv I J f x v) (mfderiv I J f x w) := by
  have exists_pull (a : TangentSpace I x) : ∃ X : Π y : N, TangentSpace J y,
      CMDiff ∞ (T% X) ∧ mpullback I J f X x = a ∧ X (f x) = mfderiv I J f x a := by
    obtain ⟨X, hX, hXa⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ (mfderiv I J f x a)
    refine ⟨X, hX, ?_, hXa⟩
    apply (hf.isInvertible_mfderiv x).injective; rw [hf.mfderiv_apply_mpullback, hXa]
  obtain ⟨X, hX, hXu, hXf⟩ := exists_pull u; obtain ⟨Y, hY, hYv, hYf⟩ := exists_pull v
  obtain ⟨Z, hZ, hZw, hZf⟩ := exists_pull w
  have hc_mp {W : Π y : N, TangentSpace J y} (hW : CMDiff ∞ (T% W)) :
      CMDiff ∞ (T% (mpullback I J f W)) :=
    hW.mpullback_vectorField hf.contMDiff hf.isInvertible_mfderiv (by simp)
  rw [← hXf, ← hYf, ← hZf, cov'.curvatureTensor_apply _ hX hY hZ, ← hXu, ← hYv, ← hZw,
    cov.curvatureTensor_apply _ (hc_mp hX) (hc_mp hY) (hc_mp hZ)]
  exact isLocalIsometry_mfderiv_curvatureOperator_mpullback hf hcov hcov' hX hY hZ x

/-- **Naturality of sectional curvature** under local isometries of nondegenerate metrics:
$$K_{g'}(df_x u, df_x v) = K_g(u, v).$$ -/
theorem isLocalIsometry_sectionalCurvature (hf : g.IsLocalIsometry g' f)
    (hcov : g.IsLeviCivitaConnection cov) (hcov' : g'.IsLeviCivitaConnection cov')
    (x : M) (u v : TangentSpace I x) :
    g'.sectionalCurvature cov' (f x) (mfderiv I J f x u) (mfderiv I J f x v) =
      g.sectionalCurvature cov x u v := by
  rw [ContMDiffNondegenerateMetric.sectionalCurvature_def,
    ContMDiffNondegenerateMetric.sectionalCurvature_def, isLocalIsometry_planeDisc hf,
    ← isLocalIsometry_mfderiv_curvatureTensor hf hcov hcov', hf.apply_mfderiv]

end LocalIsometryCurvature

/-! ### 4. Non-Isometry to Constant-Curvature Spacetimes (Corollary 4) -/

/-- **General non-isometry obstruction**: `SU2` admits no local isometry into any smooth
manifold `(N, g')` whose non-degenerate tangent 2-planes all have constant sectional curvature
`c : ℝ`. -/
theorem not_isLocalIsometry_su2_of_constantSectionalCurvature
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {cov' : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    [ContMDiffCovariantDerivative cov' ∞]
    (hcov' : g'.IsLeviCivitaConnection cov') (c : ℝ)
    (hconst : ∀ (y : N) (u v : TangentSpace J y),
      g'.IsNonDegeneratePlane y u v → g'.sectionalCurvature cov' y u v = c)
    (φ : SU2 → N) : ¬ su2LorentzianMetric.IsLocalIsometry g' φ := by
  intro hφ
  have h1 := isLocalIsometry_sectionalCurvature hφ isLeviCivitaConnection_su2 hcov'
    (1 : SU2) (pauliFrame 0 1) (pauliFrame 1 1)
  have h2 := isLocalIsometry_sectionalCurvature hφ isLeviCivitaConnection_su2 hcov'
    (1 : SU2) (pauliFrame 1 1) (pauliFrame 2 1)
  have hnd1 := (isLocalIsometry_isNonDegeneratePlane_iff hφ (1 : SU2)
    (pauliFrame 0 1) (pauliFrame 1 1)).2 (isNonDegeneratePlane_pauliFrame_zero_one 1)
  have hnd2 := (isLocalIsometry_isNonDegeneratePlane_iff hφ (1 : SU2)
    (pauliFrame 1 1) (pauliFrame 2 1)).2 (isNonDegeneratePlane_pauliFrame_one_two 1)
  rw [hconst _ _ _ hnd1, su2LorentzianMetric_sectionalCurvature_pauliFrame_zero_one] at h1
  rw [hconst _ _ _ hnd2, su2LorentzianMetric_sectionalCurvature_pauliFrame_one_two] at h2
  linarith

/-- **Reverse non-isometry obstruction**: no nonempty smooth manifold `(N, g')` of constant
sectional curvature `c : ℝ` admits a local isometry into `SU2`. -/
theorem not_isLocalIsometry_of_constantSectionalCurvature_to_su2
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
    [Nonempty N]
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {cov' : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    [ContMDiffCovariantDerivative cov' ∞]
    (hcov' : g'.IsLeviCivitaConnection cov') (c : ℝ)
    (hconst : ∀ (y : N) (u v : TangentSpace J y),
      g'.IsNonDegeneratePlane y u v → g'.sectionalCurvature cov' y u v = c)
    (φ : N → SU2) : ¬ g'.IsLocalIsometry su2LorentzianMetric φ := by
  intro hφ
  obtain ⟨y₀⟩ := ‹Nonempty N›
  have hsurj := (hφ.isInvertible_mfderiv y₀).bijective.2
  obtain ⟨u0, hu0⟩ := hsurj (pauliFrame 0 (φ y₀)); obtain ⟨u1, hu1⟩ := hsurj (pauliFrame 1 (φ y₀))
  obtain ⟨u2, hu2⟩ := hsurj (pauliFrame 2 (φ y₀))
  have h1 := isLocalIsometry_sectionalCurvature hφ hcov' isLeviCivitaConnection_su2 y₀ u0 u1
  have h2 := isLocalIsometry_sectionalCurvature hφ hcov' isLeviCivitaConnection_su2 y₀ u1 u2
  have hnd1 := (isLocalIsometry_isNonDegeneratePlane_iff hφ y₀ u0 u1).1
    (by rw [hu0, hu1]; exact isNonDegeneratePlane_pauliFrame_zero_one (φ y₀))
  have hnd2 := (isLocalIsometry_isNonDegeneratePlane_iff hφ y₀ u1 u2).1
    (by rw [hu1, hu2]; exact isNonDegeneratePlane_pauliFrame_one_two (φ y₀))
  rw [hu0, hu1, su2LorentzianMetric_sectionalCurvature_pauliFrame_zero_one, hconst _ _ _ hnd1] at h1
  rw [hu1, hu2, su2LorentzianMetric_sectionalCurvature_pauliFrame_one_two, hconst _ _ _ hnd2] at h2
  linarith

/-- **Open-neighborhood non-isometry obstruction**: no nonempty open neighborhood `U ⊆ SU2`
admits a local isometry into any smooth manifold `(N, g')` whose non-degenerate tangent 2-planes
all have constant sectional curvature `c : ℝ`. -/
theorem not_isLocalIsometry_open_su2_of_constantSectionalCurvature
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {cov' : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    [ContMDiffCovariantDerivative cov' ∞]
    (hcov' : g'.IsLeviCivitaConnection cov') (c : ℝ)
    (hconst : ∀ (y : N) (u v : TangentSpace J y),
      g'.IsNonDegeneratePlane y u v → g'.sectionalCurvature cov' y u v = c)
    (U : Opens SU2) [Nonempty U] (φ : U → N) :
    ¬ (su2LorentzianMetric.restrictOpenTangentSpace U).IsLocalIsometry g' φ := by
  intro hφ
  let gU := su2LorentzianMetric.restrictOpenTangentSpace U
  let covU := gU.leviCivitaConnection
  have hcovU : gU.IsLeviCivitaConnection covU := gU.isLeviCivitaConnection_leviCivitaConnection
  let _ : ContMDiffCovariantDerivative covU ∞ := hcovU.contMDiffCovariantDerivative le_rfl
  have hι : gU.IsLocalIsometry su2LorentzianMetric (Subtype.val : U → SU2) :=
    su2LorentzianMetric.isLocalIsometry_subtype_val U
  obtain ⟨q₀⟩ := ‹Nonempty U›
  have hsurj := (hι.isInvertible_mfderiv q₀).bijective.2
  obtain ⟨u0, hu0⟩ := hsurj (pauliFrame 0 (q₀ : SU2))
  obtain ⟨u1, hu1⟩ := hsurj (pauliFrame 1 (q₀ : SU2))
  obtain ⟨u2, hu2⟩ := hsurj (pauliFrame 2 (q₀ : SU2))
  have h1 := isLocalIsometry_sectionalCurvature hι hcovU isLeviCivitaConnection_su2 q₀ u0 u1
  have h2 := isLocalIsometry_sectionalCurvature hι hcovU isLeviCivitaConnection_su2 q₀ u1 u2
  have h1' := isLocalIsometry_sectionalCurvature hφ hcovU hcov' q₀ u0 u1
  have h2' := isLocalIsometry_sectionalCurvature hφ hcovU hcov' q₀ u1 u2
  have hnd1U : gU.IsNonDegeneratePlane q₀ u0 u1 :=
    (isLocalIsometry_isNonDegeneratePlane_iff hι q₀ u0 u1).1
      (by rw [hu0, hu1]; exact isNonDegeneratePlane_pauliFrame_zero_one (q₀ : SU2))
  have hnd2U : gU.IsNonDegeneratePlane q₀ u1 u2 :=
    (isLocalIsometry_isNonDegeneratePlane_iff hι q₀ u1 u2).1
      (by rw [hu1, hu2]; exact isNonDegeneratePlane_pauliFrame_one_two (q₀ : SU2))
  have hnd1 := (isLocalIsometry_isNonDegeneratePlane_iff hφ q₀ u0 u1).2 hnd1U
  have hnd2 := (isLocalIsometry_isNonDegeneratePlane_iff hφ q₀ u1 u2).2 hnd2U
  rw [hu0, hu1, su2LorentzianMetric_sectionalCurvature_pauliFrame_zero_one] at h1
  rw [hu1, hu2, su2LorentzianMetric_sectionalCurvature_pauliFrame_one_two] at h2
  rw [hconst _ _ _ hnd1] at h1'
  rw [hconst _ _ _ hnd2] at h2'
  linarith

/-- Restricting a manifold `(N, g')` of constant sectional curvature `c` to any open subset
`V : Opens N` yields constant sectional curvature `c` on `V`. -/
theorem sectionalCurvature_restrictOpen_eq_const
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {cov' : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    [ContMDiffCovariantDerivative cov' ∞]
    (hcov' : g'.IsLeviCivitaConnection cov') (c : ℝ)
    (hconst : ∀ (y : N) (u v : TangentSpace J y),
      g'.IsNonDegeneratePlane y u v → g'.sectionalCurvature cov' y u v = c)
    (V : Opens N)
    {covV : CovariantDerivative J F (fun y : V ↦ TangentSpace J y)}
    [ContMDiffCovariantDerivative covV ∞]
    (hcovV : (g'.restrictOpenTangentSpace V).IsLeviCivitaConnection covV)
    (y : V) (u v : TangentSpace J y)
    (hnd : (g'.restrictOpenTangentSpace V).IsNonDegeneratePlane y u v) :
    (g'.restrictOpenTangentSpace V).sectionalCurvature covV y u v = c := by
  have hι : (g'.restrictOpenTangentSpace V).IsLocalIsometry g' (Subtype.val : V → N) :=
    g'.isLocalIsometry_subtype_val V
  rw [← isLocalIsometry_sectionalCurvature hι hcovV hcov' y u v]
  exact hconst _ _ _ ((isLocalIsometry_isNonDegeneratePlane_iff hι y u v).2 hnd)

/-- **Reverse open-neighborhood non-isometry obstruction**: no nonempty open neighborhood
`V ⊆ N` of a smooth manifold `(N, g')` of constant sectional curvature `c : ℝ` admits a local
isometry into `SU2`. -/
theorem not_isLocalIsometry_open_of_constantSectionalCurvature_to_su2
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {cov' : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    [ContMDiffCovariantDerivative cov' ∞]
    (hcov' : g'.IsLeviCivitaConnection cov') (c : ℝ)
    (hconst : ∀ (y : N) (u v : TangentSpace J y),
      g'.IsNonDegeneratePlane y u v → g'.sectionalCurvature cov' y u v = c)
    (V : Opens N) [Nonempty V] (φ : V → SU2) :
    ¬ (g'.restrictOpenTangentSpace V).IsLocalIsometry su2LorentzianMetric φ := by
  let gV := g'.restrictOpenTangentSpace V
  let covV := gV.leviCivitaConnection
  have hcovV : gV.IsLeviCivitaConnection covV := gV.isLeviCivitaConnection_leviCivitaConnection
  let _ : ContMDiffCovariantDerivative covV ∞ := hcovV.contMDiffCovariantDerivative le_rfl
  exact not_isLocalIsometry_of_constantSectionalCurvature_to_su2 hcovV c
    (sectionalCurvature_restrictOpen_eq_const hcov' c hconst V hcovV) φ

/-- No nonempty open neighborhood `U ⊆ SU2` admits a local isometry into an open neighborhood
`V ⊆ N` of a smooth manifold `(N, g')` of constant sectional curvature `c : ℝ`. -/
theorem not_isLocalIsometry_open_su2_to_open
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {cov' : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    [ContMDiffCovariantDerivative cov' ∞]
    (hcov' : g'.IsLeviCivitaConnection cov') (c : ℝ)
    (hconst : ∀ (y : N) (u v : TangentSpace J y),
      g'.IsNonDegeneratePlane y u v → g'.sectionalCurvature cov' y u v = c)
    (U : Opens SU2) [Nonempty U] (V : Opens N) (φ : U → V) :
    ¬ (su2LorentzianMetric.restrictOpenTangentSpace U).IsLocalIsometry
        (g'.restrictOpenTangentSpace V) φ := fun hφ ↦
  not_isLocalIsometry_open_su2_of_constantSectionalCurvature hcov' c hconst U
    ((Subtype.val : V → N) ∘ φ) ((g'.isLocalIsometry_subtype_val V).comp hφ)

/-- No nonempty open neighborhood `V ⊆ N` of a smooth manifold `(N, g')` of constant sectional
curvature `c : ℝ` admits a local isometry into an open neighborhood `U ⊆ SU2`. -/
theorem not_isLocalIsometry_open_to_open_su2
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {cov' : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    [ContMDiffCovariantDerivative cov' ∞]
    (hcov' : g'.IsLeviCivitaConnection cov') (c : ℝ)
    (hconst : ∀ (y : N) (u v : TangentSpace J y),
      g'.IsNonDegeneratePlane y u v → g'.sectionalCurvature cov' y u v = c)
    (V : Opens N) [Nonempty V] (U : Opens SU2) (φ : V → U) :
    ¬ (g'.restrictOpenTangentSpace V).IsLocalIsometry
        (su2LorentzianMetric.restrictOpenTangentSpace U) φ := fun hφ ↦
  not_isLocalIsometry_open_of_constantSectionalCurvature_to_su2 hcov' c hconst V
    ((Subtype.val : U → SU2) ∘ φ) ((su2LorentzianMetric.isLocalIsometry_subtype_val U).comp hφ)

end Papers.arxiv_2607_11592

end
