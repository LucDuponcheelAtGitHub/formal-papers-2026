module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Ugail, Alfonso Carriazo, "A
   Heisenberg Subdivision Scheme with Central Smoothness Loss", arXiv:2607.05446 (v1),
   https://arxiv.org/abs/2607.05446. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Papers.arxiv_2607_05446.FourPointScheme
public import TauCeti.Algebra.Lie.Heisenberg.Basic
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases

/-!
# The Heisenberg Group in Exponential Coordinates and Its Four-Point Subdivision Operator

This module formalizes the three-dimensional Heisenberg group $\mathrm{Heis}_3$ in exponential
coordinates, its group isomorphism with `TauCeti.HeisenbergGroup ℝ`, the exponential map from
`TauCeti.heisenberg ℝ` and truncated Baker–Campbell–Hausdorff law, the nonlinear Heisenberg
four-point subdivision operator $S_H(\omega)$, its non-left-equivariance and central equivariance,
the explicit coordinate formula for odd insertions, the $3 \times 3$ block Jacobian and
block-triangular structure, and the global $\ell^\infty$ correction bounds at $\omega = 1/16$.

## Main declarations

* `Papers.arxiv_2607_05446.ExpHeis3`: $\mathrm{Heis}_3$ in exponential coordinates $(x, y, z)$
  with group law $(x, y, z) \cdot (x', y', z') = (x + x', y + y', z + z' + \frac{1}{2}(xy' - yx'))$,
  group isomorphism `expHeis3MulEquiv : ExpHeis3 ≃* TauCeti.HeisenbergGroup ℝ`, and exponential
  map `expHeisenberg : TauCeti.heisenberg ℝ → ExpHeis3`.
* `Papers.arxiv_2607_05446.leftEdgeIncrement`: left-invariant edge increment
  $P_i^{-1} \cdot P_{i+1}$.
* `Papers.arxiv_2607_05446.pointNorm`, `Papers.arxiv_2607_05446.isBoundedPolygon`,
  `Papers.arxiv_2607_05446.horizDiffBound`, `Papers.arxiv_2607_05446.horizSecondDiffBound`:
  polygon semi-norms on bi-infinite control sequences.
* `Papers.arxiv_2607_05446.heisSubdivOp`, `Papers.arxiv_2607_05446.horizOffsetX`,
  `Papers.arxiv_2607_05446.horizOffsetY`, `Papers.arxiv_2607_05446.heisCorrection`: the
  Heisenberg four-point subdivision operator $S_H(\omega)$ and its central correction.
* `Papers.arxiv_2607_05446.localInsertMap`,
  `Papers.arxiv_2607_05446.hasFDerivAt_localInsertMap`,
  `Papers.arxiv_2607_05446.localInsertMap_xy_independent_of_z`: four-point local insertion map,
  block Jacobian, and horizontal independence from central data.

## Source correspondence

* `UgaileatlHeisenbergSubdivision.tex` (`arXiv:2607.05446v1`, Sections 3 and 4):
  Eq. (1), Eq. (10), Definition 3.1, Remark 3.2, Lemma 4.1, Proposition 4.2, Proposition 4.3,
  Corollary 4.4, and Proposition 4.5.
-/

public section

namespace Papers.arxiv_2607_05446

open Filter Topology ContinuousLinearMap
open scoped commutatorElement

noncomputable section

/-! ### The Heisenberg group in exponential coordinates -/

/-- The three-dimensional Heisenberg group $\mathrm{Heis}_3$ in exponential coordinates
$(x, y, z) \in \mathbb{R}^3$. -/
@[ext]
structure ExpHeis3 where
  /-- First horizontal coordinate. -/
  x : ℝ
  /-- Second horizontal coordinate. -/
  y : ℝ
  /-- Central vertical coordinate. -/
  z : ℝ

namespace ExpHeis3

instance : Mul ExpHeis3 where
  mul p q := ⟨p.x + q.x, p.y + q.y, p.z + q.z + (1 / 2) * (p.x * q.y - p.y * q.x)⟩

instance : One ExpHeis3 where
  one := ⟨0, 0, 0⟩

instance : Inv ExpHeis3 where
  inv p := ⟨-p.x, -p.y, -p.z⟩

/-- First coordinate of a product in `ExpHeis3`. -/
@[simp] theorem mul_x (p q : ExpHeis3) : (p * q).x = p.x + q.x := by rfl

/-- Second coordinate of a product in `ExpHeis3`. -/
@[simp] theorem mul_y (p q : ExpHeis3) : (p * q).y = p.y + q.y := by rfl

/-- Central coordinate of a product in `ExpHeis3`. -/
@[simp] theorem mul_z (p q : ExpHeis3) :
    (p * q).z = p.z + q.z + (1 / 2) * (p.x * q.y - p.y * q.x) := by rfl

/-- First coordinate of the identity in `ExpHeis3`. -/
@[simp] theorem one_x : (1 : ExpHeis3).x = 0 := by rfl

/-- Second coordinate of the identity in `ExpHeis3`. -/
@[simp] theorem one_y : (1 : ExpHeis3).y = 0 := by rfl

/-- Central coordinate of the identity in `ExpHeis3`. -/
@[simp] theorem one_z : (1 : ExpHeis3).z = 0 := by rfl

/-- First coordinate of an inverse in `ExpHeis3`. -/
@[simp] theorem inv_x (p : ExpHeis3) : p⁻¹.x = -p.x := by rfl

/-- Second coordinate of an inverse in `ExpHeis3`. -/
@[simp] theorem inv_y (p : ExpHeis3) : p⁻¹.y = -p.y := by rfl

/-- Central coordinate of an inverse in `ExpHeis3`. -/
@[simp] theorem inv_z (p : ExpHeis3) : p⁻¹.z = -p.z := by rfl

instance : Group ExpHeis3 where
  mul_assoc p q r := by ext <;> simp <;> ring
  one_mul p := by ext <;> simp
  mul_one p := by ext <;> simp
  inv_mul_cancel p := by ext <;> simp; ring

/-- Group commutator in `ExpHeis3`. -/
theorem commutatorElement_eq (p q : ExpHeis3) :
    ⁅p, q⁆ = ⟨0, 0, p.x * q.y - p.y * q.x⟩ := by
  ext <;> simp [commutatorElement_def]; ring

/-- Horizontal projection `(p.x, p.y)` of an element of `ExpHeis3`. -/
def horiz (p : ExpHeis3) : ℝ × ℝ := (p.x, p.y)

/-- Evaluation of `ExpHeis3.horiz`. -/
@[simp] theorem horiz_apply (p : ExpHeis3) : p.horiz = (p.x, p.y) := by rfl

end ExpHeis3

/-- Canonical group isomorphism between exponential coordinates `ExpHeis3` and upper-triangular
coordinates `TauCeti.HeisenbergGroup ℝ`. -/
def expHeis3MulEquiv : ExpHeis3 ≃* TauCeti.HeisenbergGroup ℝ where
  toFun p := ⟨p.x, p.y, p.z + (1 / 2) * p.x * p.y⟩
  invFun g := ⟨g.x, g.y, g.z - (1 / 2) * g.x * g.y⟩
  left_inv p := by ext <;> simp
  right_inv g := by ext <;> simp
  map_mul' p q := by ext <;> simp; ring

/-- Forward evaluation of `expHeis3MulEquiv`. -/
@[simp]
theorem expHeis3MulEquiv_apply (p : ExpHeis3) :
    expHeis3MulEquiv p = ⟨p.x, p.y, p.z + (1 / 2) * p.x * p.y⟩ := by rfl

/-- Inverse evaluation of `expHeis3MulEquiv`. -/
@[simp]
theorem expHeis3MulEquiv_symm_apply (g : TauCeti.HeisenbergGroup ℝ) :
    expHeis3MulEquiv.symm g = ⟨g.x, g.y, g.z - (1 / 2) * g.x * g.y⟩ := by rfl

/-- Exponential map from the Heisenberg Lie algebra `TauCeti.heisenberg ℝ` into `ExpHeis3`. -/
def expHeisenberg (A : TauCeti.heisenberg ℝ) : ExpHeis3 where
  x := (A : Matrix (Fin 3) (Fin 3) ℝ) 0 1
  y := (A : Matrix (Fin 3) (Fin 3) ℝ) 1 2
  z := (A : Matrix (Fin 3) (Fin 3) ℝ) 0 2

/-- Logarithm map from `ExpHeis3` into the Heisenberg Lie algebra `TauCeti.heisenberg ℝ`. -/
def logHeisenberg (p : ExpHeis3) : TauCeti.heisenberg ℝ :=
  p.x • TauCeti.heisenbergX ℝ + p.y • TauCeti.heisenbergY ℝ + p.z • TauCeti.heisenbergZ ℝ

/-- `expHeisenberg` is a right inverse to `logHeisenberg`. -/
@[simp]
theorem expHeisenberg_logHeisenberg (p : ExpHeis3) : expHeisenberg (logHeisenberg p) = p := by
  ext <;> simp [expHeisenberg, logHeisenberg]

/-- `logHeisenberg` is a left inverse to `expHeisenberg`. -/
@[simp]
theorem logHeisenberg_expHeisenberg (A : TauCeti.heisenberg ℝ) :
    logHeisenberg (expHeisenberg A) = A := by
  simpa [expHeisenberg, logHeisenberg] using
    (TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A).symm

/-- The exponential of `0` in `TauCeti.heisenberg ℝ` is the group identity in `ExpHeis3`. -/
@[simp]
theorem expHeisenberg_zero : expHeisenberg 0 = 1 := by
  ext <;> simp [expHeisenberg]

/-- Truncated Baker–Campbell–Hausdorff identity on the two-step nilpotent Heisenberg group:
$\exp(A + B + \frac{1}{2}[A, B]) = \exp(A)\exp(B)$. -/
theorem expHeisenberg_bch (A B : TauCeti.heisenberg ℝ) :
    expHeisenberg (A + B + (1 / 2 : ℝ) • ⁅A, B⁆) = expHeisenberg A * expHeisenberg B := by
  have hbr := TauCeti.lie_eq_smul_heisenbergZ A B
  ext <;> simp [expHeisenberg, hbr]; ring

/-! ### Vector and normed space structure on exponential coordinates -/

namespace ExpHeis3

instance : Add ExpHeis3 where add p q := ⟨p.x + q.x, p.y + q.y, p.z + q.z⟩
instance : Zero ExpHeis3 where zero := ⟨0, 0, 0⟩
instance : Neg ExpHeis3 where neg p := ⟨-p.x, -p.y, -p.z⟩
instance : Sub ExpHeis3 where sub p q := ⟨p.x - q.x, p.y - q.y, p.z - q.z⟩
instance : SMul ℕ ExpHeis3 where smul n p := ⟨(n : ℝ) * p.x, (n : ℝ) * p.y, (n : ℝ) * p.z⟩
instance : SMul ℤ ExpHeis3 where smul n p := ⟨(n : ℝ) * p.x, (n : ℝ) * p.y, (n : ℝ) * p.z⟩
instance : SMul ℝ ExpHeis3 where smul c p := ⟨c * p.x, c * p.y, c * p.z⟩

@[simp] theorem add_x (p q : ExpHeis3) : (p + q).x = p.x + q.x := by rfl
@[simp] theorem add_y (p q : ExpHeis3) : (p + q).y = p.y + q.y := by rfl
@[simp] theorem add_z (p q : ExpHeis3) : (p + q).z = p.z + q.z := by rfl
@[simp] theorem zero_x : (0 : ExpHeis3).x = 0 := by rfl
@[simp] theorem zero_y : (0 : ExpHeis3).y = 0 := by rfl
@[simp] theorem zero_z : (0 : ExpHeis3).z = 0 := by rfl
@[simp] theorem neg_x (p : ExpHeis3) : (-p).x = -p.x := by rfl
@[simp] theorem neg_y (p : ExpHeis3) : (-p).y = -p.y := by rfl
@[simp] theorem neg_z (p : ExpHeis3) : (-p).z = -p.z := by rfl
@[simp] theorem sub_x (p q : ExpHeis3) : (p - q).x = p.x - q.x := by rfl
@[simp] theorem sub_y (p q : ExpHeis3) : (p - q).y = p.y - q.y := by rfl
@[simp] theorem sub_z (p q : ExpHeis3) : (p - q).z = p.z - q.z := by rfl
@[simp] theorem smul_x (c : ℝ) (p : ExpHeis3) : (c • p).x = c * p.x := by rfl
@[simp] theorem smul_y (c : ℝ) (p : ExpHeis3) : (c • p).y = c * p.y := by rfl
@[simp] theorem smul_z (c : ℝ) (p : ExpHeis3) : (c • p).z = c * p.z := by rfl

instance : AddCommGroup ExpHeis3 where
  add_assoc p q r := by ext <;> simp [add_assoc]
  zero_add p := by ext <;> simp
  add_zero p := by ext <;> simp
  nsmul n p := n • p
  nsmul_zero p := by ext <;> simp [HSMul.hSMul, SMul.smul]
  nsmul_succ n p := by ext <;> simp [HSMul.hSMul, SMul.smul] <;> ring
  zsmul n p := n • p
  zsmul_zero' p := by ext <;> simp [HSMul.hSMul, SMul.smul]
  zsmul_succ' n p := by ext <;> simp [HSMul.hSMul, SMul.smul] <;> ring
  zsmul_neg' n p := by ext <;> simp [HSMul.hSMul, SMul.smul] <;> ring
  neg_add_cancel p := by ext <;> simp
  add_comm p q := by ext <;> simp [add_comm]
  sub_eq_add_neg p q := by ext <;> simp [sub_eq_add_neg]

instance : Module ℝ ExpHeis3 where
  one_smul p := by ext <;> simp
  mul_smul a b p := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a p q := by ext <;> simp [mul_add]
  add_smul a b p := by ext <;> simp [add_mul]
  zero_smul p := by ext <;> simp

/-- Linear equivalence identifying `ExpHeis3` with
$\mathbb{R} \times \mathbb{R} \times \mathbb{R}$. -/
def toProdLinearEquiv : ExpHeis3 ≃ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun p := (p.x, p.y, p.z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨v.1, v.2.1, v.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instNormedAddCommGroup : NormedAddCommGroup ExpHeis3 :=
  NormedAddCommGroup.induced ExpHeis3 (ℝ × ℝ × ℝ) toProdLinearEquiv toProdLinearEquiv.injective

instance instNormedSpace : NormedSpace ℝ ExpHeis3 :=
  NormedSpace.induced ℝ ExpHeis3 (ℝ × ℝ × ℝ) toProdLinearEquiv

/-- Continuous linear equivalence between `ExpHeis3` and
$\mathbb{R} \times \mathbb{R} \times \mathbb{R}$. -/
def toProdCLE : ExpHeis3 ≃L[ℝ] ℝ × ℝ × ℝ where
  toLinearEquiv := toProdLinearEquiv
  continuous_toFun := (Isometry.of_dist_eq (f := toProdLinearEquiv.toFun) fun _ _ ↦ rfl).continuous
  continuous_invFun :=
    (Isometry.of_dist_eq (f := toProdLinearEquiv.invFun) fun _ _ ↦ rfl).continuous

@[simp] theorem toProdCLE_apply (p : ExpHeis3) : toProdCLE p = (p.x, p.y, p.z) := by rfl
@[simp] theorem toProdCLE_symm_apply (v : ℝ × ℝ × ℝ) :
    toProdCLE.symm v = ⟨v.1, v.2.1, v.2.2⟩ := by rfl

/-- Continuous linear projection onto the `x`-coordinate of `ExpHeis3`. -/
def coordXCLM : ExpHeis3 →L[ℝ] ℝ :=
  (fst ℝ ℝ (ℝ × ℝ)).comp (toProdCLE : ExpHeis3 →L[ℝ] ℝ × ℝ × ℝ)

/-- Continuous linear projection onto the `y`-coordinate of `ExpHeis3`. -/
def coordYCLM : ExpHeis3 →L[ℝ] ℝ :=
  (fst ℝ ℝ ℝ).comp ((snd ℝ ℝ (ℝ × ℝ)).comp (toProdCLE : ExpHeis3 →L[ℝ] ℝ × ℝ × ℝ))

/-- Continuous linear projection onto the `z`-coordinate of `ExpHeis3`. -/
def coordZCLM : ExpHeis3 →L[ℝ] ℝ :=
  (snd ℝ ℝ ℝ).comp ((snd ℝ ℝ (ℝ × ℝ)).comp (toProdCLE : ExpHeis3 →L[ℝ] ℝ × ℝ × ℝ))

@[simp] theorem coordXCLM_apply (p : ExpHeis3) : coordXCLM p = p.x := by
  simp [coordXCLM, toProdCLE, toProdLinearEquiv]

@[simp] theorem coordYCLM_apply (p : ExpHeis3) : coordYCLM p = p.y := by
  simp [coordYCLM, toProdCLE, toProdLinearEquiv]

@[simp] theorem coordZCLM_apply (p : ExpHeis3) : coordZCLM p = p.z := by
  simp [coordZCLM, toProdCLE, toProdLinearEquiv]

/-- Constructor for continuous linear maps into `ExpHeis3` from three coordinate functionals. -/
def mkCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fx fy fz : E →L[ℝ] ℝ) : E →L[ℝ] ExpHeis3 :=
  (toProdCLE.symm : (ℝ × ℝ × ℝ) →L[ℝ] ExpHeis3).comp (fx.prod (fy.prod fz))

@[simp] theorem mkCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fx fy fz : E →L[ℝ] ℝ) (v : E) : mkCLM fx fy fz v = ⟨fx v, fy v, fz v⟩ := by
  simp [mkCLM, ContinuousLinearEquiv.coe_coe]

end ExpHeis3

/-! ### Left-invariant edge increments and polygon semi-norms -/

/-- Left-invariant edge increment $P_i^{-1} \cdot P_{i+1}$ of a control polygon in `ExpHeis3`. -/
def leftEdgeIncrement (P : ℤ → ExpHeis3) (i : ℤ) : ExpHeis3 :=
  (P i)⁻¹ * P (i + 1)

/-- Horizontal `x`-component of the left-invariant edge increment. -/
@[simp]
theorem leftEdgeIncrement_x (P : ℤ → ExpHeis3) (i : ℤ) :
    (leftEdgeIncrement P i).x = fwdDiff (fun j ↦ (P j).x) i := by
  simp [leftEdgeIncrement, fwdDiff_apply, sub_eq_add_neg, add_comm]

/-- Horizontal `y`-component of the left-invariant edge increment. -/
@[simp]
theorem leftEdgeIncrement_y (P : ℤ → ExpHeis3) (i : ℤ) :
    (leftEdgeIncrement P i).y = fwdDiff (fun j ↦ (P j).y) i := by
  simp [leftEdgeIncrement, fwdDiff_apply, sub_eq_add_neg, add_comm]

/-- Central coordinate of the left-invariant edge increment:
$\delta_{z,i}^H = z_{i+1} - z_i + \frac{1}{2}(y_i \delta_{x,i} - x_i \delta_{y,i})$. -/
theorem leftEdgeIncrement_z (P : ℤ → ExpHeis3) (i : ℤ) :
    (leftEdgeIncrement P i).z =
      fwdDiff (fun j ↦ (P j).z) i +
        (1 / 2) * ((P i).y * fwdDiff (fun j ↦ (P j).x) i -
          (P i).x * fwdDiff (fun j ↦ (P j).y) i) := by
  simp only [leftEdgeIncrement, ExpHeis3.mul_z, ExpHeis3.inv_x, ExpHeis3.inv_y,
    ExpHeis3.inv_z, fwdDiff_apply]
  ring

/-- $\ell^1$ coordinate norm $|x| + |y| + |z|$ of a point in `ExpHeis3`. -/
def pointNorm (p : ExpHeis3) : ℝ :=
  |p.x| + |p.y| + |p.z|

/-- Definitional unfolding of `pointNorm`. -/
theorem pointNorm_def (p : ExpHeis3) : pointNorm p = |p.x| + |p.y| + |p.z| := by rfl

/-- Nonnegativity of `pointNorm`. -/
theorem pointNorm_nonneg (p : ExpHeis3) : 0 ≤ pointNorm p := by
  dsimp [pointNorm]
  positivity

/-- Boundedness predicate for a bi-infinite control polygon in `ExpHeis3`. -/
@[expose]
def isBoundedPolygon (P : ℤ → ExpHeis3) : Prop :=
  ∃ C : ℝ, ∀ i : ℤ, pointNorm (P i) ≤ C

/-- Supremum horizontal first-difference semi-norm
$\|\Delta_h P\|_\infty = \sup_i (|x_{i+1} - x_i| + |y_{i+1} - y_i|)$. -/
def horizDiffBound (P : ℤ → ExpHeis3) : ℝ :=
  ⨆ i : ℤ, (|fwdDiff (fun j ↦ (P j).x) i| + |fwdDiff (fun j ↦ (P j).y) i|)

/-- Definitional unfolding of `horizDiffBound`. -/
theorem horizDiffBound_def (P : ℤ → ExpHeis3) :
    horizDiffBound P =
      ⨆ i : ℤ, (|fwdDiff (fun j ↦ (P j).x) i| + |fwdDiff (fun j ↦ (P j).y) i|) := by rfl

/-- Supremum horizontal second-difference semi-norm
$\|\Delta_h^2 P\|_\infty = \sup_i (|x_{i+1} - 2 x_i + x_{i-1}| + |y_{i+1} - 2 y_i + y_{i-1}|)$. -/
def horizSecondDiffBound (P : ℤ → ExpHeis3) : ℝ :=
  ⨆ i : ℤ, (|sndDiff (fun j ↦ (P j).x) (i - 1)| + |sndDiff (fun j ↦ (P j).y) (i - 1)|)

/-- Definitional unfolding of `horizSecondDiffBound`. -/
theorem horizSecondDiffBound_def (P : ℤ → ExpHeis3) :
    horizSecondDiffBound P =
      ⨆ i : ℤ, (|sndDiff (fun j ↦ (P j).x) (i - 1)| + |sndDiff (fun j ↦ (P j).y) (i - 1)|) := by
  rfl

/-- A bounded polygon has bounded horizontal first differences. -/
theorem bddAbove_horizDiff_of_isBoundedPolygon {P : ℤ → ExpHeis3} (hP : isBoundedPolygon P) :
    BddAbove (Set.range fun i : ℤ ↦
      |fwdDiff (fun j ↦ (P j).x) i| + |fwdDiff (fun j ↦ (P j).y) i|) := by
  obtain ⟨C, hC⟩ := hP
  refine ⟨2 * C, ?_⟩
  rintro _ ⟨i, rfl⟩
  have h1 := hC i
  have h2 := hC (i + 1)
  have hx : |fwdDiff (fun j ↦ (P j).x) i| ≤ |(P (i + 1)).x| + |(P i).x| := by
    rw [fwdDiff_apply]; exact abs_sub _ _
  have hy : |fwdDiff (fun j ↦ (P j).y) i| ≤ |(P (i + 1)).y| + |(P i).y| := by
    rw [fwdDiff_apply]; exact abs_sub _ _
  dsimp [pointNorm] at h1 h2
  linarith [abs_nonneg (P i).z, abs_nonneg (P (i + 1)).z]

/-- Pointwise bound on horizontal `x`-differences by `horizDiffBound`. -/
theorem abs_fwdDiff_x_le_horizDiffBound {P : ℤ → ExpHeis3}
    (hb : BddAbove (Set.range fun i : ℤ ↦
      |fwdDiff (fun j ↦ (P j).x) i| + |fwdDiff (fun j ↦ (P j).y) i|)) (i : ℤ) :
    |fwdDiff (fun j ↦ (P j).x) i| ≤ horizDiffBound P := by
  have hle : |fwdDiff (fun j ↦ (P j).x) i| + |fwdDiff (fun j ↦ (P j).y) i| ≤ horizDiffBound P :=
    le_ciSup hb i
  linarith [abs_nonneg (fwdDiff (fun j ↦ (P j).y) i)]

/-- Pointwise bound on horizontal `y`-differences by `horizDiffBound`. -/
theorem abs_fwdDiff_y_le_horizDiffBound {P : ℤ → ExpHeis3}
    (hb : BddAbove (Set.range fun i : ℤ ↦
      |fwdDiff (fun j ↦ (P j).x) i| + |fwdDiff (fun j ↦ (P j).y) i|)) (i : ℤ) :
    |fwdDiff (fun j ↦ (P j).y) i| ≤ horizDiffBound P := by
  have hle : |fwdDiff (fun j ↦ (P j).x) i| + |fwdDiff (fun j ↦ (P j).y) i| ≤ horizDiffBound P :=
    le_ciSup hb i
  linarith [abs_nonneg (fwdDiff (fun j ↦ (P j).x) i)]

/-! ### The Heisenberg four-point subdivision operator -/

/-- Horizontal `x`-offset $a_i = (L_4(\omega) x)_{2i+1} - x_i$ at odd insertion $2i + 1$. -/
def horizOffsetX (ω : ℝ) (P : ℤ → ExpHeis3) (i : ℤ) : ℝ :=
  fourPointOp ω (fun j ↦ (P j).x) (2 * i + 1) - (P i).x

/-- Horizontal `y`-offset $b_i = (L_4(\omega) y)_{2i+1} - y_i$ at odd insertion $2i + 1$. -/
def horizOffsetY (ω : ℝ) (P : ℤ → ExpHeis3) (i : ℤ) : ℝ :=
  fourPointOp ω (fun j ↦ (P j).y) (2 * i + 1) - (P i).y

/-- Central Heisenberg correction $R_i = \frac{1}{2}(x_i b_i - y_i a_i)$ at odd insertion
$2i + 1$. -/
def heisCorrection (ω : ℝ) (P : ℤ → ExpHeis3) (i : ℤ) : ℝ :=
  (1 / 2) * ((P i).x * horizOffsetY ω P i - (P i).y * horizOffsetX ω P i)

/-- Definitional unfolding of `heisCorrection`. -/
theorem heisCorrection_def (ω : ℝ) (P : ℤ → ExpHeis3) (i : ℤ) :
    heisCorrection ω P i =
      (1 / 2) * ((P i).x * horizOffsetY ω P i - (P i).y * horizOffsetX ω P i) := by rfl

/-- Symplectic $2 \times 2$ determinant expansion of `heisCorrection`. -/
theorem heisCorrection_eq_sympArea (ω : ℝ) (P : ℤ → ExpHeis3) (i : ℤ) :
    heisCorrection ω P i =
      -(ω / 2) * ((P i).x * (P (i - 1)).y - (P i).y * (P (i - 1)).x) +
        (1 / 2) * (1 / 2 + ω) * ((P i).x * (P (i + 1)).y - (P i).y * (P (i + 1)).x) -
        (ω / 2) * ((P i).x * (P (i + 2)).y - (P i).y * (P (i + 2)).x) := by
  simp only [heisCorrection, horizOffsetX, horizOffsetY, fourPointOp_odd]
  ring

/-- The Heisenberg four-point subdivision operator $S_H(\omega)$ on bi-infinite control polygons
in `ExpHeis3`. -/
def heisSubdivOp (ω : ℝ) (P : ℤ → ExpHeis3) (n : ℤ) : ExpHeis3 :=
  if Even n then
    P (n / 2)
  else
    let i := (n - 1) / 2
    ⟨fourPointOp ω (fun j ↦ (P j).x) (2 * i + 1),
     fourPointOp ω (fun j ↦ (P j).y) (2 * i + 1),
     fourPointOp ω (fun j ↦ (P j).z) (2 * i + 1) + heisCorrection ω P i⟩

/-- Even-node interpolation $(S_H(\omega) P)_{2i} = P_i$. -/
@[simp, grind =]
theorem heisSubdivOp_even (ω : ℝ) (P : ℤ → ExpHeis3) (i : ℤ) :
    heisSubdivOp ω P (2 * i) = P i := by
  have hev : Even (2 * i) := even_two_mul i
  simp [heisSubdivOp, hev]

/-- Odd-node insertion formula for $(S_H(\omega) P)_{2i+1}$. -/
@[simp, grind =]
theorem heisSubdivOp_odd (ω : ℝ) (P : ℤ → ExpHeis3) (i : ℤ) :
    heisSubdivOp ω P (2 * i + 1) =
      ⟨fourPointOp ω (fun j ↦ (P j).x) (2 * i + 1),
       fourPointOp ω (fun j ↦ (P j).y) (2 * i + 1),
       fourPointOp ω (fun j ↦ (P j).z) (2 * i + 1) + heisCorrection ω P i⟩ := by
  have hodd : ¬ Even (2 * i + 1) := by
    rw [Int.not_even_iff_odd]
    exact odd_two_mul_add_one i
  simp [heisSubdivOp, hodd]

/-- The `x`-coordinate evolves exactly by the linear four-point operator $L_4(\omega)$. -/
@[simp]
theorem heisSubdivOp_x (ω : ℝ) (P : ℤ → ExpHeis3) (n : ℤ) :
    (heisSubdivOp ω P n).x = fourPointOp ω (fun j ↦ (P j).x) n := by
  rcases Int.even_or_odd' n with ⟨i, rfl | rfl⟩ <;> simp

/-- The `y`-coordinate evolves exactly by the linear four-point operator $L_4(\omega)$. -/
@[simp]
theorem heisSubdivOp_y (ω : ℝ) (P : ℤ → ExpHeis3) (n : ℤ) :
    (heisSubdivOp ω P n).y = fourPointOp ω (fun j ↦ (P j).y) n := by
  rcases Int.even_or_odd' n with ⟨i, rfl | rfl⟩ <;> simp

/-- Even-index `z`-coordinate of $S_H(\omega) P$. -/
theorem heisSubdivOp_z_even (ω : ℝ) (P : ℤ → ExpHeis3) (i : ℤ) :
    (heisSubdivOp ω P (2 * i)).z = (P i).z := by
  simp

/-- Odd-index `z`-coordinate of $S_H(\omega) P$. -/
theorem heisSubdivOp_z_odd (ω : ℝ) (P : ℤ → ExpHeis3) (i : ℤ) :
    (heisSubdivOp ω P (2 * i + 1)).z =
      fourPointOp ω (fun j ↦ (P j).z) (2 * i + 1) + heisCorrection ω P i := by
  simp

/-- Iterated `heisSubdivOp` evolves the `x`-coordinate by iterated `fourPointOp`. -/
theorem iterate_heisSubdivOp_x (ω : ℝ) (k : ℕ) (P : ℤ → ExpHeis3) (n : ℤ) :
    ((heisSubdivOp ω)^[k] P n).x = ((fourPointOp ω)^[k] (fun j ↦ (P j).x)) n := by
  induction k generalizing P n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heisSubdivOp_x]
    exact congrArg (fun f ↦ fourPointOp ω f n) (funext (ih P))

/-- Iterated `heisSubdivOp` evolves the `y`-coordinate by iterated `fourPointOp`. -/
theorem iterate_heisSubdivOp_y (ω : ℝ) (k : ℕ) (P : ℤ → ExpHeis3) (n : ℤ) :
    ((heisSubdivOp ω)^[k] P n).y = ((fourPointOp ω)^[k] (fun j ↦ (P j).y)) n := by
  induction k generalizing P n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heisSubdivOp_y]
    exact congrArg (fun f ↦ fourPointOp ω f n) (funext (ih P))

/-! ### Left-translate representation, non-equivariance, and central equivariance -/

/-- Left-translate representation of odd insertion:
$(S_H(\omega) P)_{2i+1} = P_i \cdot (a_i, b_i, (L_4(\omega) z)_{2i+1} - z_i)$. -/
theorem heisSubdivOp_odd_eq_leftMul (ω : ℝ) (P : ℤ → ExpHeis3) (i : ℤ) :
    heisSubdivOp ω P (2 * i + 1) =
      P i * ⟨horizOffsetX ω P i, horizOffsetY ω P i,
        fourPointOp ω (fun j ↦ (P j).z) (2 * i + 1) - (P i).z⟩ := by
  ext <;> simp [horizOffsetX, horizOffsetY, heisCorrection]

/-- Effect of left translation $P \mapsto g \cdot P$ on odd insertions of $S_H(\omega)$:
$(S_H(\omega)(g \cdot P))_{2i+1} =
(g \cdot (S_H(\omega) P)_{2i+1}) \cdot (0, 0, \frac{1}{2}(g_x b_i - g_y a_i))$. -/
theorem heisSubdivOp_leftMul_odd (ω : ℝ) (g : ExpHeis3) (P : ℤ → ExpHeis3) (i : ℤ) :
    heisSubdivOp ω (fun j ↦ g * P j) (2 * i + 1) =
      (g * heisSubdivOp ω P (2 * i + 1)) *
        ⟨0, 0, (1 / 2) * (g.x * horizOffsetY ω P i - g.y * horizOffsetX ω P i)⟩ := by
  ext <;>
    simp [horizOffsetX, horizOffsetY, heisCorrection, fourPointOp_odd] <;>
    ring

/-- The coordinate-defined operator $S_H(\omega)$ is not left-equivariant for any
$\omega \in \mathbb{R}$. -/
theorem not_leftEquivariant_heisSubdivOp (ω : ℝ) :
    ¬ ∀ (g : ExpHeis3) (P : ℤ → ExpHeis3),
      heisSubdivOp ω (fun j ↦ g * P j) = fun n ↦ g * heisSubdivOp ω P n := by
  intro h
  let g : ExpHeis3 := ⟨1, 0, 0⟩
  let P : ℤ → ExpHeis3 := fun j ↦ ⟨0, (j : ℝ), 0⟩
  have h1 := congrArg (fun Q ↦ (Q 1).z) (h g P)
  have hodd : (1 : ℤ) = 2 * 0 + 1 := by norm_num
  rw [hodd, heisSubdivOp_leftMul_odd] at h1
  simp only [ExpHeis3.mul_z, ExpHeis3.mul_x, ExpHeis3.mul_y, heisSubdivOp_odd,
    fourPointOp_odd, horizOffsetX, horizOffsetY, heisCorrection, g, P] at h1
  push_cast at h1
  linarith

/-- $S_H(\omega)$ is equivariant under left multiplication by elements $(0, 0, w)$ of the center. -/
theorem heisSubdivOp_central_leftMul (ω w : ℝ) (P : ℤ → ExpHeis3) (n : ℤ) :
    heisSubdivOp ω (fun j ↦ (⟨0, 0, w⟩ : ExpHeis3) * P j) n =
      (⟨0, 0, w⟩ : ExpHeis3) * heisSubdivOp ω P n := by
  rcases Int.even_or_odd' n with ⟨i, rfl | rfl⟩
  · simp
  · rw [heisSubdivOp_leftMul_odd]
    ext <;> simp

/-- When all central corrections $R_i$ vanish, $S_H(\omega)$ reduces to componentwise
$L_4(\omega)$. -/
theorem heisSubdivOp_eq_diag_of_correction_zero {ω : ℝ} {P : ℤ → ExpHeis3}
    (hR : ∀ i : ℤ, heisCorrection ω P i = 0) (n : ℤ) :
    heisSubdivOp ω P n =
      ⟨fourPointOp ω (fun j ↦ (P j).x) n,
       fourPointOp ω (fun j ↦ (P j).y) n,
       fourPointOp ω (fun j ↦ (P j).z) n⟩ := by
  rcases Int.even_or_odd' n with ⟨i, rfl | rfl⟩
  · simp
  · simp [hR i]

/-! ### Difference form of offsets and explicit coordinate formula -/

/-- Difference form of the horizontal `x`-offset:
$a_i = \frac{1}{2}\delta_{x,i} - \omega \delta_{x,i+1} + \omega \delta_{x,i-1}$. -/
theorem horizOffsetX_eq_diff (ω : ℝ) (P : ℤ → ExpHeis3) (i : ℤ) :
    horizOffsetX ω P i =
      (1 / 2) * fwdDiff (fun j ↦ (P j).x) i -
        ω * fwdDiff (fun j ↦ (P j).x) (i + 1) +
        ω * fwdDiff (fun j ↦ (P j).x) (i - 1) := by
  have hi1 : i - 1 + 1 = i := by ring
  have hi2 : i + 1 + 1 = i + 2 := by ring
  simp only [horizOffsetX, fourPointOp_odd, fwdDiff_apply, hi1, hi2]
  ring

/-- Difference form of the horizontal `y`-offset:
$b_i = \frac{1}{2}\delta_{y,i} - \omega \delta_{y,i+1} + \omega \delta_{y,i-1}$. -/
theorem horizOffsetY_eq_diff (ω : ℝ) (P : ℤ → ExpHeis3) (i : ℤ) :
    horizOffsetY ω P i =
      (1 / 2) * fwdDiff (fun j ↦ (P j).y) i -
        ω * fwdDiff (fun j ↦ (P j).y) (i + 1) +
        ω * fwdDiff (fun j ↦ (P j).y) (i - 1) := by
  have hi1 : i - 1 + 1 = i := by ring
  have hi2 : i + 1 + 1 = i + 2 := by ring
  simp only [horizOffsetY, fourPointOp_odd, fwdDiff_apply, hi1, hi2]
  ring

/-- Standard symplectic area form $\Omega(p, q) = p_1 q_2 - p_2 q_1$ on $\mathbb{R}^2$. -/
def sympArea (p q : ℝ × ℝ) : ℝ :=
  p.1 * q.2 - p.2 * q.1

/-- Pointwise evaluation of `sympArea`. -/
@[grind =]
theorem sympArea_apply (p q : ℝ × ℝ) : sympArea p q = p.1 * q.2 - p.2 * q.1 := by rfl

/-- Explicit closed-form coordinate formula for the odd-indexed central update $Z_{2i+1}$. -/
theorem odd_point_z_formula (ω : ℝ) (P : ℤ → ExpHeis3) (i : ℤ) :
    (heisSubdivOp ω P (2 * i + 1)).z =
      (-ω) * (P (i - 1)).z + (1 / 2 + ω) * (P i).z +
        (1 / 2 + ω) * (P (i + 1)).z - ω * (P (i + 2)).z -
        (ω / 2) * sympArea (P i).horiz (P (i - 1)).horiz +
        (1 / 2) * (1 / 2 + ω) * sympArea (P i).horiz (P (i + 1)).horiz -
        (ω / 2) * sympArea (P i).horiz (P (i + 2)).horiz := by
  simp only [heisSubdivOp_z_odd, fourPointOp_odd, heisCorrection, horizOffsetX, horizOffsetY,
    sympArea_apply, ExpHeis3.horiz_apply]
  ring

/-- Explicit central update $Z_{2i+1}$ at the canonical tension parameter $\omega = 1/16$. -/
theorem odd_point_z_one_sixteenth (P : ℤ → ExpHeis3) (i : ℤ) :
    (heisSubdivOp (1 / 16) P (2 * i + 1)).z =
      -(1 / 16) * (P (i - 1)).z + (9 / 16) * (P i).z +
        (9 / 16) * (P (i + 1)).z - (1 / 16) * (P (i + 2)).z +
        (1 / 32) * ((P i).y * (P (i - 1)).x - (P i).x * (P (i - 1)).y) +
        (9 / 32) * ((P i).x * (P (i + 1)).y - (P i).y * (P (i + 1)).x) +
        (1 / 32) * ((P i).y * (P (i + 2)).x - (P i).x * (P (i + 2)).y) := by
  rw [odd_point_z_formula]
  simp only [sympArea_apply, ExpHeis3.horiz_apply]
  ring

/-! ### Local four-point insertion map, block Jacobian, and block-triangular structure -/

/-- Four-point local insertion map $F_\omega : \mathrm{Heis}_3^4 \to \mathrm{Heis}_3$ mapping
$(P_{i-1}, P_i, P_{i+1}, P_{i+2}) \mapsto P_{2i+1}$. -/
def localInsertMap (ω : ℝ) (q : ExpHeis3 × ExpHeis3 × ExpHeis3 × ExpHeis3) : ExpHeis3 :=
  let hx := (-ω) * q.1.x + (1 / 2 + ω) * q.2.1.x + (1 / 2 + ω) * q.2.2.1.x - ω * q.2.2.2.x
  let hy := (-ω) * q.1.y + (1 / 2 + ω) * q.2.1.y + (1 / 2 + ω) * q.2.2.1.y - ω * q.2.2.2.y
  let hz := (-ω) * q.1.z + (1 / 2 + ω) * q.2.1.z + (1 / 2 + ω) * q.2.2.1.z - ω * q.2.2.2.z +
    (1 / 2) * (q.2.1.x * (hy - q.2.1.y) - q.2.1.y * (hx - q.2.1.x))
  ⟨hx, hy, hz⟩

/-- Odd-node subdivision agrees with applying `localInsertMap ω` to the four-point stencil. -/
theorem heisSubdivOp_odd_eq_localInsertMap (ω : ℝ) (P : ℤ → ExpHeis3) (i : ℤ) :
    heisSubdivOp ω P (2 * i + 1) =
      localInsertMap ω (P (i - 1), P i, P (i + 1), P (i + 2)) := by
  ext <;>
    simp [localInsertMap, fourPointOp_odd, heisCorrection, horizOffsetX, horizOffsetY]

/-- Outer $3 \times 3$ Jacobian block $J_{i-1} = J_{i+2}$ at central point $P_0$. -/
def jacobianOuterMat (ω : ℝ) (p0 : ExpHeis3) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-ω, 0, 0;
     0, -ω, 0;
     (ω / 2) * p0.y, -(ω / 2) * p0.x, -ω]

/-- Right-inner $3 \times 3$ Jacobian block $J_{i+1}$ at central point $P_0$. -/
def jacobianRightMat (ω : ℝ) (p0 : ExpHeis3) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2 + ω, 0, 0;
     0, 1 / 2 + ω, 0;
     -(1 / 2) * (1 / 2 + ω) * p0.y, (1 / 2) * (1 / 2 + ω) * p0.x, 1 / 2 + ω]

/-- Bottom-left entry $A_i = -\frac{\omega}{2} y_{i-1} + \frac{1}{2}(\frac{1}{2} + \omega) y_{i+1}
- \frac{\omega}{2} y_{i+2}$ of the center Jacobian block $J_i$. -/
def jacobianCenterCoeffX (ω : ℝ) (pm1 p1 p2 : ExpHeis3) : ℝ :=
  -(ω / 2) * pm1.y + (1 / 2) * (1 / 2 + ω) * p1.y - (ω / 2) * p2.y

/-- Bottom-middle entry $B_i = \frac{\omega}{2} x_{i-1} - \frac{1}{2}(\frac{1}{2} + \omega) x_{i+1}
+ \frac{\omega}{2} x_{i+2}$ of the center Jacobian block $J_i$. -/
def jacobianCenterCoeffY (ω : ℝ) (pm1 p1 p2 : ExpHeis3) : ℝ :=
  (ω / 2) * pm1.x - (1 / 2) * (1 / 2 + ω) * p1.x + (ω / 2) * p2.x

/-- Center $3 \times 3$ Jacobian block $J_i$ at $(P_{i-1}, P_{i+1}, P_{i+2})$. -/
def jacobianCenterMat (ω : ℝ) (pm1 p1 p2 : ExpHeis3) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2 + ω, 0, 0;
     0, 1 / 2 + ω, 0;
     jacobianCenterCoeffX ω pm1 p1 p2, jacobianCenterCoeffY ω pm1 p1 p2, 1 / 2 + ω]

/-- Continuous linear endomorphism of `ExpHeis3` induced by a $3 \times 3$ real matrix. -/
def jacobianBlockCLM (M : Matrix (Fin 3) (Fin 3) ℝ) : ExpHeis3 →L[ℝ] ExpHeis3 :=
  ExpHeis3.mkCLM
    (M 0 0 • ExpHeis3.coordXCLM + M 0 1 • ExpHeis3.coordYCLM + M 0 2 • ExpHeis3.coordZCLM)
    (M 1 0 • ExpHeis3.coordXCLM + M 1 1 • ExpHeis3.coordYCLM + M 1 2 • ExpHeis3.coordZCLM)
    (M 2 0 • ExpHeis3.coordXCLM + M 2 1 • ExpHeis3.coordYCLM + M 2 2 • ExpHeis3.coordZCLM)

/-- Evaluation of `jacobianBlockCLM` on `v : ExpHeis3`. -/
@[simp]
theorem jacobianBlockCLM_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (v : ExpHeis3) :
    jacobianBlockCLM M v =
      ⟨M 0 0 * v.x + M 0 1 * v.y + M 0 2 * v.z,
       M 1 0 * v.x + M 1 1 * v.y + M 1 2 * v.z,
       M 2 0 * v.x + M 2 1 * v.y + M 2 2 * v.z⟩ := by
  simp [jacobianBlockCLM]

/-- Four-point stencil product space $\mathrm{Heis}_3^4$. -/
abbrev Stencil4 := ExpHeis3 × ExpHeis3 × ExpHeis3 × ExpHeis3

/-- Projection onto the first stencil entry $P_{i-1}$. -/
def stencilProj₀ : Stencil4 →L[ℝ] ExpHeis3 :=
  fst ℝ ExpHeis3 (ExpHeis3 × ExpHeis3 × ExpHeis3)

/-- Projection onto the second stencil entry $P_i$. -/
def stencilProj₁ : Stencil4 →L[ℝ] ExpHeis3 :=
  (fst ℝ ExpHeis3 (ExpHeis3 × ExpHeis3)).comp (snd ℝ ExpHeis3 (ExpHeis3 × ExpHeis3 × ExpHeis3))

/-- Projection onto the third stencil entry $P_{i+1}$. -/
def stencilProj₂ : Stencil4 →L[ℝ] ExpHeis3 :=
  (fst ℝ ExpHeis3 ExpHeis3).comp
    ((snd ℝ ExpHeis3 (ExpHeis3 × ExpHeis3)).comp (snd ℝ ExpHeis3 (ExpHeis3 × ExpHeis3 × ExpHeis3)))

/-- Projection onto the fourth stencil entry $P_{i+2}$. -/
def stencilProj₃ : Stencil4 →L[ℝ] ExpHeis3 :=
  (snd ℝ ExpHeis3 ExpHeis3).comp
    ((snd ℝ ExpHeis3 (ExpHeis3 × ExpHeis3)).comp (snd ℝ ExpHeis3 (ExpHeis3 × ExpHeis3 × ExpHeis3)))

/-- Total Fréchet derivative $[J_{i-1}\; J_i\; J_{i+1}\; J_{i+2}]$ of `localInsertMap ω` at
$q = (p_{-1}, p_0, p_1, p_2)$. -/
def localInsertFDeriv (ω : ℝ) (q : Stencil4) : Stencil4 →L[ℝ] ExpHeis3 :=
  (jacobianBlockCLM (jacobianOuterMat ω q.2.1)).comp stencilProj₀ +
    (jacobianBlockCLM (jacobianCenterMat ω q.1 q.2.2.1 q.2.2.2)).comp stencilProj₁ +
    (jacobianBlockCLM (jacobianRightMat ω q.2.1)).comp stencilProj₂ +
    (jacobianBlockCLM (jacobianOuterMat ω q.2.1)).comp stencilProj₃

/-- Fréchet differentiability of `localInsertMap ω` with explicit $3 \times 3$ block Jacobian
$[J_{i-1}\; J_i\; J_{i+1}\; J_{i+2}]$. -/
theorem hasFDerivAt_localInsertMap (ω : ℝ) (q : Stencil4) :
    HasFDerivAt (localInsertMap ω) (localInsertFDeriv ω q) q := by
  let x₀ := ExpHeis3.coordXCLM.comp stencilProj₀
  let y₀ := ExpHeis3.coordYCLM.comp stencilProj₀
  let z₀ := ExpHeis3.coordZCLM.comp stencilProj₀
  let x₁ := ExpHeis3.coordXCLM.comp stencilProj₁
  let y₁ := ExpHeis3.coordYCLM.comp stencilProj₁
  let z₁ := ExpHeis3.coordZCLM.comp stencilProj₁
  let x₂ := ExpHeis3.coordXCLM.comp stencilProj₂
  let y₂ := ExpHeis3.coordYCLM.comp stencilProj₂
  let z₂ := ExpHeis3.coordZCLM.comp stencilProj₂
  let x₃ := ExpHeis3.coordXCLM.comp stencilProj₃
  let y₃ := ExpHeis3.coordYCLM.comp stencilProj₃
  let z₃ := ExpHeis3.coordZCLM.comp stencilProj₃
  let fx : Stencil4 →L[ℝ] ℝ := (-ω) • x₀ + (1 / 2 + ω) • x₁ + (1 / 2 + ω) • x₂ - ω • x₃
  let fy : Stencil4 →L[ℝ] ℝ := (-ω) • y₀ + (1 / 2 + ω) • y₁ + (1 / 2 + ω) • y₂ - ω • y₃
  let fzLin : Stencil4 →L[ℝ] ℝ := (-ω) • z₀ + (1 / 2 + ω) • z₁ + (1 / 2 + ω) • z₂ - ω • z₃
  have h01 : HasFDerivAt (fun r : Stencil4 ↦ x₁ r * y₀ r - y₁ r * x₀ r)
      ((x₁ q • y₀ + y₀ q • x₁) - (y₁ q • x₀ + x₀ q • y₁)) q :=
    (x₁.hasFDerivAt.mul y₀.hasFDerivAt).sub (y₁.hasFDerivAt.mul x₀.hasFDerivAt)
  have h12 : HasFDerivAt (fun r : Stencil4 ↦ x₁ r * y₂ r - y₁ r * x₂ r)
      ((x₁ q • y₂ + y₂ q • x₁) - (y₁ q • x₂ + x₂ q • y₁)) q :=
    (x₁.hasFDerivAt.mul y₂.hasFDerivAt).sub (y₁.hasFDerivAt.mul x₂.hasFDerivAt)
  have h13 : HasFDerivAt (fun r : Stencil4 ↦ x₁ r * y₃ r - y₁ r * x₃ r)
      ((x₁ q • y₃ + y₃ q • x₁) - (y₁ q • x₃ + x₃ q • y₁)) q :=
    (x₁.hasFDerivAt.mul y₃.hasFDerivAt).sub (y₁.hasFDerivAt.mul x₃.hasFDerivAt)
  have hfz := ((fzLin.hasFDerivAt.sub (h01.const_mul (ω / 2))).add
    (h12.const_mul ((1 / 2) * (1 / 2 + ω)))).sub (h13.const_mul (ω / 2))
  have hprod := (ExpHeis3.toProdCLE.symm : (ℝ × ℝ × ℝ) →L[ℝ] ExpHeis3).hasFDerivAt.comp q
    (fx.hasFDerivAt.prodMk (fy.hasFDerivAt.prodMk hfz))
  have hfun : (fun r : Stencil4 ↦ (ExpHeis3.toProdCLE.symm : (ℝ × ℝ × ℝ) →L[ℝ] ExpHeis3)
      (fx r, fy r, fzLin r - (ω / 2) * (x₁ r * y₀ r - y₁ r * x₀ r) +
        (1 / 2) * (1 / 2 + ω) * (x₁ r * y₂ r - y₁ r * x₂ r) -
        (ω / 2) * (x₁ r * y₃ r - y₁ r * x₃ r))) = localInsertMap ω := by
    (refine funext fun ⟨pm1, p0, p1, p2⟩ ↦ ExpHeis3.ext ?_ ?_ ?_) <;>
      simp [ContinuousLinearEquiv.coe_coe, localInsertMap, fx, fy, fzLin,
        x₀, y₀, z₀, x₁, y₁, z₁, x₂, y₂, z₂, x₃, y₃, z₃,
        stencilProj₀, stencilProj₁, stencilProj₂, stencilProj₃];
      ring
  have hlin : (ExpHeis3.toProdCLE.symm : (ℝ × ℝ × ℝ) →L[ℝ] ExpHeis3).comp
      (fx.prod (fy.prod (fzLin - (ω / 2) • ((x₁ q • y₀ + y₀ q • x₁) - (y₁ q • x₀ + x₀ q • y₁)) +
        ((1 / 2) * (1 / 2 + ω)) • ((x₁ q • y₂ + y₂ q • x₁) - (y₁ q • x₂ + x₂ q • y₁)) -
        (ω / 2) • ((x₁ q • y₃ + y₃ q • x₁) - (y₁ q • x₃ + x₃ q • y₁))))) =
      localInsertFDeriv ω q := by
    (refine ContinuousLinearMap.ext fun ⟨dm1, d0, d1, d2⟩ ↦ ExpHeis3.ext ?_ ?_ ?_) <;>
      simp [ContinuousLinearEquiv.coe_coe, localInsertFDeriv, jacobianBlockCLM, jacobianOuterMat,
        jacobianRightMat, jacobianCenterMat, jacobianCenterCoeffX, jacobianCenterCoeffY,
        fx, fy, fzLin, x₀, y₀, z₀, x₁, y₁, z₁, x₂, y₂, z₂, x₃, y₃, z₃,
        stencilProj₀, stencilProj₁, stencilProj₂, stencilProj₃] <;>
      ring
  have hprod' : HasFDerivAt
      (fun r : Stencil4 ↦ (ExpHeis3.toProdCLE.symm : (ℝ × ℝ × ℝ) →L[ℝ] ExpHeis3)
        (fx r, fy r, fzLin r - (ω / 2) * (x₁ r * y₀ r - y₁ r * x₀ r) +
          (1 / 2) * (1 / 2 + ω) * (x₁ r * y₂ r - y₁ r * x₂ r) -
          (ω / 2) * (x₁ r * y₃ r - y₁ r * x₃ r)))
      ((ExpHeis3.toProdCLE.symm : (ℝ × ℝ × ℝ) →L[ℝ] ExpHeis3).comp
        (fx.prod (fy.prod (fzLin - (ω / 2) • ((x₁ q • y₀ + y₀ q • x₁) - (y₁ q • x₀ + x₀ q • y₁)) +
          ((1 / 2) * (1 / 2 + ω)) • ((x₁ q • y₂ + y₂ q • x₁) - (y₁ q • x₂ + x₂ q • y₁)) -
          (ω / 2) • ((x₁ q • y₃ + y₃ q • x₁) - (y₁ q • x₃ + x₃ q • y₁)))))) q := hprod
  rwa [hfun, hlin] at hprod'

/-- The sub-blocks $\partial(F_x, F_y)/\partial z_{i+r}$ vanish identically across all four
$3 \times 3$ Jacobian blocks. -/
theorem jacobianBlock_z_col_xy_zero (ω : ℝ) (q : ExpHeis3 × ExpHeis3 × ExpHeis3 × ExpHeis3) :
    (jacobianOuterMat ω q.2.1 0 2 = 0 ∧ jacobianOuterMat ω q.2.1 1 2 = 0) ∧
    (jacobianCenterMat ω q.1 q.2.2.1 q.2.2.2 0 2 = 0 ∧
      jacobianCenterMat ω q.1 q.2.2.1 q.2.2.2 1 2 = 0) ∧
    (jacobianRightMat ω q.2.1 0 2 = 0 ∧ jacobianRightMat ω q.2.1 1 2 = 0) := by
  simp [jacobianOuterMat, jacobianCenterMat, jacobianRightMat]

/-- The horizontal $2 \times 2$ diagonal sub-blocks reproduce the four-point mask
$(-\omega, \frac{1}{2} + \omega, \frac{1}{2} + \omega, -\omega) \otimes I_2$. -/
theorem jacobianBlock_xy_subblock (ω : ℝ) (q : ExpHeis3 × ExpHeis3 × ExpHeis3 × ExpHeis3) :
    (jacobianOuterMat ω q.2.1 0 0 = -ω ∧ jacobianOuterMat ω q.2.1 0 1 = 0 ∧
      jacobianOuterMat ω q.2.1 1 0 = 0 ∧ jacobianOuterMat ω q.2.1 1 1 = -ω) ∧
    (jacobianCenterMat ω q.1 q.2.2.1 q.2.2.2 0 0 = 1 / 2 + ω ∧
      jacobianCenterMat ω q.1 q.2.2.1 q.2.2.2 0 1 = 0 ∧
      jacobianCenterMat ω q.1 q.2.2.1 q.2.2.2 1 0 = 0 ∧
      jacobianCenterMat ω q.1 q.2.2.1 q.2.2.2 1 1 = 1 / 2 + ω) ∧
    (jacobianRightMat ω q.2.1 0 0 = 1 / 2 + ω ∧ jacobianRightMat ω q.2.1 0 1 = 0 ∧
      jacobianRightMat ω q.2.1 1 0 = 0 ∧ jacobianRightMat ω q.2.1 1 1 = 1 / 2 + ω) := by
  simp [jacobianOuterMat, jacobianCenterMat, jacobianRightMat]

/-- Perturbations of the central $z$-data do not affect the horizontal $(x, y)$ output of
`localInsertMap ω`. -/
theorem localInsertMap_xy_independent_of_z (ω : ℝ)
    (q q' : ExpHeis3 × ExpHeis3 × ExpHeis3 × ExpHeis3)
    (hx0 : q.1.x = q'.1.x) (hy0 : q.1.y = q'.1.y)
    (hx1 : q.2.1.x = q'.2.1.x) (hy1 : q.2.1.y = q'.2.1.y)
    (hx2 : q.2.2.1.x = q'.2.2.1.x) (hy2 : q.2.2.1.y = q'.2.2.1.y)
    (hx3 : q.2.2.2.x = q'.2.2.2.x) (hy3 : q.2.2.2.y = q'.2.2.2.y) :
    (localInsertMap ω q).x = (localInsertMap ω q').x ∧
      (localInsertMap ω q).y = (localInsertMap ω q').y := by
  rcases q with ⟨pm1, p0, p1, p2⟩
  rcases q' with ⟨pm1', p0', p1', p2'⟩
  dsimp only at hx0 hy0 hx1 hy1 hx2 hy2 hx3 hy3
  simp only [localInsertMap, hx0, hy0, hx1, hy1, hx2, hy2, hx3, hy3, and_self]

/-! ### Global bounds on horizontal offsets and central correction at $\omega = 1/16$ -/

/-- Global bound $|a_i| \le \frac{5}{8} \|\Delta_h P\|_\infty$ at $\omega = 1/16$. -/
theorem abs_horizOffsetX_le {P : ℤ → ExpHeis3}
    (hb : BddAbove (Set.range fun j : ℤ ↦
      |fwdDiff (fun l ↦ (P l).x) j| + |fwdDiff (fun l ↦ (P l).y) j|)) (i : ℤ) :
    |horizOffsetX (1 / 16) P i| ≤ (5 / 8) * horizDiffBound P := by
  rw [horizOffsetX_eq_diff]
  set dx := fwdDiff (fun l ↦ (P l).x)
  have h1 := abs_fwdDiff_x_le_horizDiffBound hb i
  have h2 := abs_fwdDiff_x_le_horizDiffBound hb (i + 1)
  have h3 := abs_fwdDiff_x_le_horizDiffBound hb (i - 1)
  have htri : |(1 / 2 : ℝ) * dx i - (1 / 16) * dx (i + 1) + (1 / 16) * dx (i - 1)| ≤
      (1 / 2) * |dx i| + (1 / 16) * |dx (i + 1)| + (1 / 16) * |dx (i - 1)| := by
    have ha := abs_add_le ((1 / 2 : ℝ) * dx i - (1 / 16) * dx (i + 1)) ((1 / 16 : ℝ) * dx (i - 1))
    have hs := abs_sub ((1 / 2 : ℝ) * dx i) ((1 / 16 : ℝ) * dx (i + 1))
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)] at ha hs
    linarith
  linarith

/-- Global bound $|b_i| \le \frac{5}{8} \|\Delta_h P\|_\infty$ at $\omega = 1/16$. -/
theorem abs_horizOffsetY_le {P : ℤ → ExpHeis3}
    (hb : BddAbove (Set.range fun j : ℤ ↦
      |fwdDiff (fun l ↦ (P l).x) j| + |fwdDiff (fun l ↦ (P l).y) j|)) (i : ℤ) :
    |horizOffsetY (1 / 16) P i| ≤ (5 / 8) * horizDiffBound P := by
  rw [horizOffsetY_eq_diff]
  set dy := fwdDiff (fun l ↦ (P l).y)
  have h1 := abs_fwdDiff_y_le_horizDiffBound hb i
  have h2 := abs_fwdDiff_y_le_horizDiffBound hb (i + 1)
  have h3 := abs_fwdDiff_y_le_horizDiffBound hb (i - 1)
  have htri : |(1 / 2 : ℝ) * dy i - (1 / 16) * dy (i + 1) + (1 / 16) * dy (i - 1)| ≤
      (1 / 2) * |dy i| + (1 / 16) * |dy (i + 1)| + (1 / 16) * |dy (i - 1)| := by
    have ha := abs_add_le ((1 / 2 : ℝ) * dy i - (1 / 16) * dy (i + 1)) ((1 / 16 : ℝ) * dy (i - 1))
    have hs := abs_sub ((1 / 2 : ℝ) * dy i) ((1 / 16 : ℝ) * dy (i + 1))
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)] at ha hs
    linarith
  linarith

/-- Global bound $|R_i| \le \frac{5}{8} C_0 \|\Delta_h P\|_\infty$ on the central correction at
$\omega = 1/16$ whenever $|x_i| + |y_i| \le C_0$. -/
theorem abs_heisCorrection_le {P : ℤ → ExpHeis3} {C₀ : ℝ}
    (hb : BddAbove (Set.range fun j : ℤ ↦
      |fwdDiff (fun l ↦ (P l).x) j| + |fwdDiff (fun l ↦ (P l).y) j|))
    (hC₀ : ∀ j : ℤ, |(P j).x| + |(P j).y| ≤ C₀) (i : ℤ) :
    |heisCorrection (1 / 16) P i| ≤ (5 / 8) * C₀ * horizDiffBound P := by
  have ha := abs_horizOffsetX_le hb i
  have hb' := abs_horizOffsetY_le hb i
  have hxy := hC₀ i
  have hD : 0 ≤ horizDiffBound P := by linarith [abs_nonneg (horizOffsetX (1 / 16) P i)]
  have hC₀_nonneg : 0 ≤ C₀ := le_trans (by positivity) hxy
  have hmul :
      |(P i).x| * |horizOffsetY (1 / 16) P i| + |(P i).y| * |horizOffsetX (1 / 16) P i| ≤
        C₀ * ((5 / 8) * horizDiffBound P) := by
    have h1 : |(P i).x| * |horizOffsetY (1 / 16) P i| ≤ |(P i).x| * ((5 / 8) * horizDiffBound P) :=
      mul_le_mul_of_nonneg_left hb' (abs_nonneg _)
    have h2 : |(P i).y| * |horizOffsetX (1 / 16) P i| ≤ |(P i).y| * ((5 / 8) * horizDiffBound P) :=
      mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    have h3 : (|(P i).x| + |(P i).y|) * ((5 / 8) * horizDiffBound P) ≤
        C₀ * ((5 / 8) * horizDiffBound P) :=
      mul_le_mul_of_nonneg_right hxy (by positivity)
    linarith
  have hsub := abs_sub ((P i).x * horizOffsetY (1 / 16) P i) ((P i).y * horizOffsetX (1 / 16) P i)
  simp only [abs_mul] at hsub
  simp only [heisCorrection, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  nlinarith

/-- Global bound $|a_i| \le (\frac{1}{2} + 2\omega) \|\Delta_h P\|_\infty$ for $\omega \ge 0$. -/
theorem abs_horizOffsetX_le_of_nonneg {ω : ℝ} (hω : 0 ≤ ω) {P : ℤ → ExpHeis3}
    (hb : BddAbove (Set.range fun j : ℤ ↦
      |fwdDiff (fun l ↦ (P l).x) j| + |fwdDiff (fun l ↦ (P l).y) j|)) (i : ℤ) :
    |horizOffsetX ω P i| ≤ (1 / 2 + 2 * ω) * horizDiffBound P := by
  rw [horizOffsetX_eq_diff]
  set dx := fwdDiff (fun l ↦ (P l).x)
  have h1 := abs_fwdDiff_x_le_horizDiffBound hb i
  have h2 := abs_fwdDiff_x_le_horizDiffBound hb (i + 1)
  have h3 := abs_fwdDiff_x_le_horizDiffBound hb (i - 1)
  have htri : |(1 / 2 : ℝ) * dx i - ω * dx (i + 1) + ω * dx (i - 1)| ≤
      (1 / 2) * |dx i| + ω * |dx (i + 1)| + ω * |dx (i - 1)| := by
    have ha := abs_add_le ((1 / 2 : ℝ) * dx i - ω * dx (i + 1)) (ω * dx (i - 1))
    have hs := abs_sub ((1 / 2 : ℝ) * dx i) (ω * dx (i + 1))
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hω] at ha hs
    linarith
  nlinarith

/-- Global bound $|b_i| \le (\frac{1}{2} + 2\omega) \|\Delta_h P\|_\infty$ for $\omega \ge 0$. -/
theorem abs_horizOffsetY_le_of_nonneg {ω : ℝ} (hω : 0 ≤ ω) {P : ℤ → ExpHeis3}
    (hb : BddAbove (Set.range fun j : ℤ ↦
      |fwdDiff (fun l ↦ (P l).x) j| + |fwdDiff (fun l ↦ (P l).y) j|)) (i : ℤ) :
    |horizOffsetY ω P i| ≤ (1 / 2 + 2 * ω) * horizDiffBound P := by
  rw [horizOffsetY_eq_diff]
  set dy := fwdDiff (fun l ↦ (P l).y)
  have h1 := abs_fwdDiff_y_le_horizDiffBound hb i
  have h2 := abs_fwdDiff_y_le_horizDiffBound hb (i + 1)
  have h3 := abs_fwdDiff_y_le_horizDiffBound hb (i - 1)
  have htri : |(1 / 2 : ℝ) * dy i - ω * dy (i + 1) + ω * dy (i - 1)| ≤
      (1 / 2) * |dy i| + ω * |dy (i + 1)| + ω * |dy (i - 1)| := by
    have ha := abs_add_le ((1 / 2 : ℝ) * dy i - ω * dy (i + 1)) (ω * dy (i - 1))
    have hs := abs_sub ((1 / 2 : ℝ) * dy i) (ω * dy (i + 1))
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hω] at ha hs
    linarith
  nlinarith

/-- Global bound $|R_i| \le \frac{1}{2} C_0 (\frac{1}{2} + 2\omega) \|\Delta_h P\|_\infty$ on
the central correction for $\omega \ge 0$ whenever $|x_i| + |y_i| \le C_0$. -/
theorem abs_heisCorrection_le_of_nonneg {ω : ℝ} (hω : 0 ≤ ω) {P : ℤ → ExpHeis3} {C₀ : ℝ}
    (hb : BddAbove (Set.range fun j : ℤ ↦
      |fwdDiff (fun l ↦ (P l).x) j| + |fwdDiff (fun l ↦ (P l).y) j|))
    (hC₀ : ∀ j : ℤ, |(P j).x| + |(P j).y| ≤ C₀) (i : ℤ) :
    |heisCorrection ω P i| ≤ (1 / 2) * C₀ * ((1 / 2 + 2 * ω) * horizDiffBound P) := by
  have ha := abs_horizOffsetX_le_of_nonneg hω hb i
  have hb' := abs_horizOffsetY_le_of_nonneg hω hb i
  have hxy := hC₀ i
  have hD : 0 ≤ horizDiffBound P := by
    have h0 := abs_nonneg (horizOffsetX ω P i)
    have hpos : (0 : ℝ) < 1 / 2 + 2 * ω := by linarith
    nlinarith
  have hmul :
      |(P i).x| * |horizOffsetY ω P i| + |(P i).y| * |horizOffsetX ω P i| ≤
        C₀ * ((1 / 2 + 2 * ω) * horizDiffBound P) := by
    have h1 : |(P i).x| * |horizOffsetY ω P i| ≤
        |(P i).x| * ((1 / 2 + 2 * ω) * horizDiffBound P) :=
      mul_le_mul_of_nonneg_left hb' (abs_nonneg _)
    have h2 : |(P i).y| * |horizOffsetX ω P i| ≤
        |(P i).y| * ((1 / 2 + 2 * ω) * horizDiffBound P) :=
      mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    have h3 : (|(P i).x| + |(P i).y|) * ((1 / 2 + 2 * ω) * horizDiffBound P) ≤
        C₀ * ((1 / 2 + 2 * ω) * horizDiffBound P) :=
      mul_le_mul_of_nonneg_right hxy (by positivity)
    linarith
  have hsub := abs_sub ((P i).x * horizOffsetY ω P i) ((P i).y * horizOffsetX ω P i)
  simp only [abs_mul] at hsub
  simp only [heisCorrection, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  nlinarith

end

end Papers.arxiv_2607_05446
