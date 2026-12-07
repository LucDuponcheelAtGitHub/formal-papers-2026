module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Semenov, Alexander Fradkov, "A
   Priori Integral Persistent Excitation in Conservative Polynomial ODEs with Higher-Order
   Interactions", arXiv:2607.00091, https://arxiv.org/abs/2607.00091. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AutonomousJet
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Foundations for A Priori Affine Integral Persistent Excitation in Polynomial ODEs

This module defines affine integral persistent excitation (IPE), its scalar quadratic-form
characterization, polynomial vector fields, the observability/Lie-derivative matrix $M(x)$ and
determinant $Q(x) = \det M(x)$, the standing assumptions on conservative polynomial ODEs on a
compact invariant set $K \subset \mathbb{R}^n$, and the singular sublevel sets $Z$, $W_\delta$, and
hyperplane neighborhoods $U_\varepsilon(H)$. It also proves the equivalence between the matrix and
scalar formulations of affine IPE.

## Main declarations

- `Papers.arxiv_2607_00091.affineRegressor`: augmented affine regressor $\phi_z(t) = (z(t), 1)$.
- `Papers.arxiv_2607_00091.gramTimeAverage`: finite-horizon Gram matrix average
  $\frac{1}{T}\int_0^T \phi_z(t)\phi_z(t)^\top\,\mathrm{d}t$.
- `Papers.arxiv_2607_00091.IsAffinelyIntegrallyExciting`: matrix quadratic-form affine IPE.
- `Papers.arxiv_2607_00091.IsScalarAffinelyIntegrallyExciting`: scalar hyperplane-projection
  form of affine IPE.
- `Papers.arxiv_2607_00091.scalar_ipe_equivalence`: equivalence of matrix and scalar affine IPE.
- `Papers.arxiv_2607_00091.polyVecFieldEval`: evaluation of a polynomial vector field on
  $\mathbb{R}^n$.
- `Papers.arxiv_2607_00091.observabilityMatrix`, `Papers.arxiv_2607_00091.observabilityDet`:
  Lie-derivative matrix $M(x) = [f(x) \mid L_f f(x) \mid \dots \mid L_f^{n-1} f(x)]$ and
  $Q(x) = \det M(x)$.
- `Papers.arxiv_2607_00091.ConservativePolyODESystem`: bundled standing hypotheses `(A1)`–`(A3)`
  on a conservative polynomial ODE on a compact invariant set $K \subset \mathbb{R}^n$.
- `Papers.arxiv_2607_00091.singularSet`, `Papers.arxiv_2607_00091.singularSublevel`,
  `Papers.arxiv_2607_00091.hyperplaneNbhd`: sets $Z$, $W_\delta$, and $U_\varepsilon(H)$.

## Source correspondence

Corresponds to `main_34_.tex`:

- Eq. (1): `affineRegressor`, `gramTimeAverage`,
  `IsAffinelyIntegrallyExciting`.
- Lemma 1 (Eq. (2)), Appendix A:
  `IsScalarAffinelyIntegrallyExciting`, `scalar_ipe_equivalence`.
- Eq. (3), Assumption 2: `polyVecFieldEval`,
  `observabilityMatrix`, `observabilityDet`, `ConservativePolyODESystem`.
- Theorem 4 (Eq. (5)), Appendix C: `singularSet`,
  `singularSublevel`, `affineHyperplane`, `hyperplaneNbhd`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2607_00091

section AffineIPE

variable {n : ℕ}

/-- Augmented affine regressor $\phi_z(t) = (z(t), 1) \in \mathbb{R}^{n+1}$ associated with a
trajectory $z : \mathbb{R} \to \mathbb{R}^n$. -/
@[expose]
def affineRegressor (z : ℝ → Fin n → ℝ) (t : ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc (z t) 1

lemma affineRegressor_def (z : ℝ → Fin n → ℝ) (t : ℝ) :
    affineRegressor z t = Fin.snoc (z t) 1 := rfl

@[simp, grind =]
lemma affineRegressor_castSucc (z : ℝ → Fin n → ℝ) (t : ℝ) (i : Fin n) :
    affineRegressor z t i.castSucc = z t i :=
  Fin.snoc_castSucc _ _ _

@[simp, grind =]
lemma affineRegressor_last (z : ℝ → Fin n → ℝ) (t : ℝ) :
    affineRegressor z t (Fin.last n) = 1 :=
  Fin.snoc_last _ _

/-- Outer-product matrix $\phi_z(t)\phi_z(t)^\top \in \mathbb{R}^{(n+1)\times(n+1)}$. -/
@[expose]
def regressorOuterProd (z : ℝ → Fin n → ℝ) (t : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.vecMulVec (affineRegressor z t) (affineRegressor z t)

lemma regressorOuterProd_def (z : ℝ → Fin n → ℝ) (t : ℝ) :
    regressorOuterProd z t = Matrix.vecMulVec (affineRegressor z t) (affineRegressor z t) := rfl

@[simp, grind =]
lemma regressorOuterProd_apply (z : ℝ → Fin n → ℝ) (t : ℝ) (i j : Fin (n + 1)) :
    regressorOuterProd z t i j = affineRegressor z t i * affineRegressor z t j := rfl

/-- Finite-horizon Gram matrix average
$G_T = \frac{1}{T}\int_0^T \phi_z(t)\phi_z(t)^\top\,\mathrm{d}t$, defined entrywise via the
Bochner interval integral. -/
@[expose]
noncomputable def gramTimeAverage (z : ℝ → Fin n → ℝ) (T : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, regressorOuterProd z t i j

lemma gramTimeAverage_def (z : ℝ → Fin n → ℝ) (T : ℝ) :
    gramTimeAverage z T =
      Matrix.of fun i j ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, regressorOuterProd z t i j := rfl

@[simp, grind =]
lemma gramTimeAverage_apply (z : ℝ → Fin n → ℝ) (T : ℝ) (i j : Fin (n + 1)) :
    gramTimeAverage z T i j = T⁻¹ * ∫ t in (0 : ℝ)..T, regressorOuterProd z t i j := rfl

/-- **Affine integral persistent excitation** (`eq:ipe_definition_2`): there exists $\alpha > 0$
such that $\liminf_{T \to \infty} u^\top G_T u > \alpha$ for every unit vector
$u = (a, b) \in \mathbb{R}^{n+1}$ with $\|a\|^2 + b^2 = 1$. -/
@[expose]
def IsAffinelyIntegrallyExciting (z : ℝ → Fin n → ℝ) : Prop :=
  ∃ α > 0, ∀ (a : Fin n → ℝ) (b : ℝ), (∑ i : Fin n, a i ^ 2) + b ^ 2 = 1 →
    α < Filter.liminf
      (fun T : ℝ ↦ dotProduct (Fin.snoc a b) (gramTimeAverage z T *ᵥ Fin.snoc a b)) atTop

lemma isAffinelyIntegrallyExciting_def (z : ℝ → Fin n → ℝ) :
    IsAffinelyIntegrallyExciting z ↔
      ∃ α > 0, ∀ (a : Fin n → ℝ) (b : ℝ), (∑ i : Fin n, a i ^ 2) + b ^ 2 = 1 →
        α < Filter.liminf
          (fun T : ℝ ↦ dotProduct (Fin.snoc a b) (gramTimeAverage z T *ᵥ Fin.snoc a b)) atTop :=
  Iff.rfl

/-- **Scalar form of affine integral persistent excitation** (`eq:ipe_scalar_2`): there exists
$\alpha > 0$ such that for every normalized affine functional $x \mapsto a \cdot x + b$ with
$\|a\|^2 + b^2 = 1$, $\liminf_{T \to \infty} \frac{1}{T}\int_0^T |a \cdot z(t) + b|^2\,\mathrm{d}t
> \alpha$. -/
@[expose]
def IsScalarAffinelyIntegrallyExciting (z : ℝ → Fin n → ℝ) : Prop :=
  ∃ α > 0, ∀ (a : Fin n → ℝ) (b : ℝ), (∑ i : Fin n, a i ^ 2) + b ^ 2 = 1 →
    α < Filter.liminf
      (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, (dotProduct a (z t) + b) ^ 2) atTop

lemma isScalarAffinelyIntegrallyExciting_def (z : ℝ → Fin n → ℝ) :
    IsScalarAffinelyIntegrallyExciting z ↔
      ∃ α > 0, ∀ (a : Fin n → ℝ) (b : ℝ), (∑ i : Fin n, a i ^ 2) + b ^ 2 = 1 →
        α < Filter.liminf
          (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, (dotProduct a (z t) + b) ^ 2) atTop :=
  Iff.rfl

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hi_int : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hs_int : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) volume a b :=
      intervalIntegrable_finset_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add hi_int hs_int,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma quadForm_regressorOuterProd (z : ℝ → Fin n → ℝ) (t : ℝ)
    (a : Fin n → ℝ) (b : ℝ) :
    dotProduct (Fin.snoc a b) (regressorOuterProd z t *ᵥ Fin.snoc a b) =
      (dotProduct a (z t) + b) ^ 2 := by
  let u : Fin (n + 1) → ℝ := Fin.snoc a b
  have hdot : dotProduct u (affineRegressor z t) = dotProduct a (z t) + b := by
    simp [u, dotProduct, Fin.sum_univ_castSucc, affineRegressor]
  calc
    dotProduct u (regressorOuterProd z t *ᵥ u)
        = ∑ i : Fin (n + 1), u i *
            ∑ j : Fin (n + 1), (affineRegressor z t i * affineRegressor z t j) * u j := by
          simp only [dotProduct, Matrix.mulVec, regressorOuterProd, Matrix.vecMulVec_apply]
    _ = (dotProduct u (affineRegressor z t)) ^ 2 := by
          simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = (dotProduct a (z t) + b) ^ 2 := by rw [hdot]

private lemma quadForm_gramTimeAverage (z : ℝ → Fin n → ℝ)
    (hint : ∀ (i j : Fin (n + 1)) (T : ℝ),
      0 ≤ T → IntervalIntegrable (fun t ↦ regressorOuterProd z t i j) volume 0 T)
    (a : Fin n → ℝ) (b : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    dotProduct (Fin.snoc a b) (gramTimeAverage z T *ᵥ Fin.snoc a b) =
      T⁻¹ * ∫ t in (0 : ℝ)..T, (dotProduct a (z t) + b) ^ 2 := by
  let u : Fin (n + 1) → ℝ := Fin.snoc a b
  have hrow : ∀ i : Fin (n + 1),
      ∑ j : Fin (n + 1), (∫ t in (0 : ℝ)..T, regressorOuterProd z t i j) * u j =
        ∫ t in (0 : ℝ)..T, ∑ j : Fin (n + 1), regressorOuterProd z t i j * u j := by
    intro i
    symm
    calc
      (∫ t in (0 : ℝ)..T, ∑ j : Fin (n + 1), regressorOuterProd z t i j * u j)
          = ∑ j : Fin (n + 1), ∫ t in (0 : ℝ)..T, regressorOuterProd z t i j * u j :=
            intervalIntegral_finset_sum Finset.univ fun j _ ↦ (hint i j T hT).mul_const (u j)
      _ = ∑ j : Fin (n + 1), (∫ t in (0 : ℝ)..T, regressorOuterProd z t i j) * u j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            exact intervalIntegral.integral_mul_const (u j) _
  have houter :
      ∑ i : Fin (n + 1),
        u i * (∫ t in (0 : ℝ)..T, ∑ j : Fin (n + 1), regressorOuterProd z t i j * u j) =
      ∫ t in (0 : ℝ)..T,
        ∑ i : Fin (n + 1), u i * ∑ j : Fin (n + 1), regressorOuterProd z t i j * u j := by
    symm
    calc
      (∫ t in (0 : ℝ)..T,
          ∑ i : Fin (n + 1), u i * ∑ j : Fin (n + 1), regressorOuterProd z t i j * u j)
          = ∑ i : Fin (n + 1),
              ∫ t in (0 : ℝ)..T, u i * ∑ j : Fin (n + 1), regressorOuterProd z t i j * u j := by
            refine intervalIntegral_finset_sum Finset.univ fun i _ ↦ ?_
            refine IntervalIntegrable.const_mul ?_ (u i)
            exact intervalIntegrable_finset_sum Finset.univ fun j _ ↦
              (hint i j T hT).mul_const (u j)
      _ = ∑ i : Fin (n + 1),
            u i * (∫ t in (0 : ℝ)..T, ∑ j : Fin (n + 1), regressorOuterProd z t i j * u j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact intervalIntegral.integral_const_mul (u i) _
  calc
    dotProduct u (gramTimeAverage z T *ᵥ u)
        = ∑ i : Fin (n + 1), u i * ∑ j : Fin (n + 1),
            (T⁻¹ * ∫ t in (0 : ℝ)..T, regressorOuterProd z t i j) * u j := by
          simp [dotProduct, Matrix.mulVec, gramTimeAverage]
    _ = T⁻¹ * ∑ i : Fin (n + 1), u i * ∑ j : Fin (n + 1),
          (∫ t in (0 : ℝ)..T, regressorOuterProd z t i j) * u j := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = T⁻¹ * ∫ t in (0 : ℝ)..T,
          ∑ i : Fin (n + 1), u i * ∑ j : Fin (n + 1), regressorOuterProd z t i j * u j := by
          simp_rw [hrow, houter]
    _ = T⁻¹ * ∫ t in (0 : ℝ)..T, (dotProduct a (z t) + b) ^ 2 := by
          congr 1
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          exact quadForm_regressorOuterProd z t a b

/-- **Equivalence of matrix and scalar affine integral persistent excitation**
(`lem:scalar_ipe_equivalence_2`): for any trajectory $z : \mathbb{R} \to \mathbb{R}^n$ whose
outer-product entries $\phi_z(t)_i \phi_z(t)_j$ are interval-integrable on $[0, T]$ for all
$T \ge 0$, `IsAffinelyIntegrallyExciting z` is equivalent to
`IsScalarAffinelyIntegrallyExciting z`. -/
theorem scalar_ipe_equivalence (z : ℝ → Fin n → ℝ)
    (hint : ∀ (i j : Fin (n + 1)) (T : ℝ),
      0 ≤ T → IntervalIntegrable (fun t ↦ regressorOuterProd z t i j) volume 0 T) :
    IsAffinelyIntegrallyExciting z ↔ IsScalarAffinelyIntegrallyExciting z := by
  constructor
  · rintro ⟨α, hα, h⟩
    refine ⟨α, hα, fun a b hab ↦ ?_⟩
    have hcongr :
        (fun T : ℝ ↦ dotProduct (Fin.snoc a b) (gramTimeAverage z T *ᵥ Fin.snoc a b)) =ᶠ[atTop]
          (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, (dotProduct a (z t) + b) ^ 2) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      exact quadForm_gramTimeAverage z hint a b hT
    rw [← Filter.liminf_congr hcongr]
    exact h a b hab
  · rintro ⟨α, hα, h⟩
    refine ⟨α, hα, fun a b hab ↦ ?_⟩
    have hcongr :
        (fun T : ℝ ↦ dotProduct (Fin.snoc a b) (gramTimeAverage z T *ᵥ Fin.snoc a b)) =ᶠ[atTop]
          (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, (dotProduct a (z t) + b) ^ 2) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      exact quadForm_gramTimeAverage z hint a b hT
    rw [Filter.liminf_congr hcongr]
    exact h a b hab

end AffineIPE

section PolynomialODESystem

variable {n : ℕ}

/-- Evaluation of a polynomial vector field
$P : \mathrm{Fin} n \to \mathbb{R}[X_0,\dots,X_{n-1}]$ at $x \in \mathbb{R}^n$. -/
@[expose]
noncomputable def polyVecFieldEval (P : Fin n → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i ↦ MvPolynomial.eval x (P i)

lemma polyVecFieldEval_def (P : Fin n → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    polyVecFieldEval P x = fun i ↦ MvPolynomial.eval x (P i) := rfl

@[simp, grind =]
lemma polyVecFieldEval_apply (P : Fin n → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
    polyVecFieldEval P x i = MvPolynomial.eval x (P i) := rfl

/-- Observability / Lie-derivative matrix
$M(x) = [f(x) \mid L_f f(x) \mid \dots \mid L_f^{n-1} f(x)] \in \mathbb{R}^{n \times n}$,
whose $k$-th column ($0 \le k < n$) is `ODE.autonomousJet (polyVecFieldEval P) (k + 1) x`. -/
@[expose]
noncomputable def observabilityMatrix (P : Fin n → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦ ODE.autonomousJet (polyVecFieldEval P) (k.1 + 1) x i

lemma observabilityMatrix_def (P : Fin n → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    observabilityMatrix P x =
      Matrix.of fun i k ↦ ODE.autonomousJet (polyVecFieldEval P) (k.1 + 1) x i := rfl

@[simp, grind =]
lemma observabilityMatrix_apply (P : Fin n → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ)
    (i k : Fin n) :
    observabilityMatrix P x i k = ODE.autonomousJet (polyVecFieldEval P) (k.1 + 1) x i := rfl

/-- Nondegeneracy determinant $Q(x) = \det M(x)$. -/
@[expose]
noncomputable def observabilityDet (P : Fin n → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  (observabilityMatrix P x).det

lemma observabilityDet_def (P : Fin n → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    observabilityDet P x = (observabilityMatrix P x).det := rfl

/-- Singular locus $Z = \{x \in K : Q(x) = 0\}$ inside $K$. -/
@[expose]
def singularSet (P : Fin n → MvPolynomial (Fin n) ℝ) (K : Set (Fin n → ℝ)) :
    Set (Fin n → ℝ) :=
  {x ∈ K | observabilityDet P x = 0}

lemma singularSet_def (P : Fin n → MvPolynomial (Fin n) ℝ) (K : Set (Fin n → ℝ)) :
    singularSet P K = {x ∈ K | observabilityDet P x = 0} := rfl

@[simp, grind =]
lemma mem_singularSet_iff (P : Fin n → MvPolynomial (Fin n) ℝ) (K : Set (Fin n → ℝ))
    (x : Fin n → ℝ) :
    x ∈ singularSet P K ↔ x ∈ K ∧ observabilityDet P x = 0 := Iff.rfl

/-- Sublevel neighborhood $W_\delta = \{x \in K : |Q(x)| < \delta\}$ of the singular set. -/
@[expose]
def singularSublevel (P : Fin n → MvPolynomial (Fin n) ℝ) (K : Set (Fin n → ℝ)) (δ : ℝ) :
    Set (Fin n → ℝ) :=
  {x ∈ K | |observabilityDet P x| < δ}

lemma singularSublevel_def (P : Fin n → MvPolynomial (Fin n) ℝ) (K : Set (Fin n → ℝ)) (δ : ℝ) :
    singularSublevel P K δ = {x ∈ K | |observabilityDet P x| < δ} := rfl

@[simp, grind =]
lemma mem_singularSublevel_iff (P : Fin n → MvPolynomial (Fin n) ℝ) (K : Set (Fin n → ℝ))
    (δ : ℝ) (x : Fin n → ℝ) :
    x ∈ singularSublevel P K δ ↔ x ∈ K ∧ |observabilityDet P x| < δ := Iff.rfl

/-- Affine hyperplane $H(a, b) = \{y \in \mathbb{R}^n : a \cdot y + b = 0\}$. -/
@[expose]
def affineHyperplane (a : Fin n → ℝ) (b : ℝ) : Set (Fin n → ℝ) :=
  {y : Fin n → ℝ | dotProduct a y + b = 0}

lemma affineHyperplane_def (a : Fin n → ℝ) (b : ℝ) :
    affineHyperplane a b = {y : Fin n → ℝ | dotProduct a y + b = 0} := rfl

@[simp, grind =]
lemma mem_affineHyperplane_iff (a : Fin n → ℝ) (b : ℝ) (y : Fin n → ℝ) :
    y ∈ affineHyperplane a b ↔ dotProduct a y + b = 0 := Iff.rfl

/-- Euclidean $\varepsilon$-neighborhood $U_\varepsilon(H) = \{y \in K : |a \cdot y + b| <
\varepsilon\}$ of a unit-normal affine hyperplane $H(a, b)$ inside $K$ (for unit normal
$\sum_i a_i^2 = 1$, $\mathrm{dist}_2(y, H) = |a \cdot y + b|$). -/
@[expose]
def hyperplaneNbhd (K : Set (Fin n → ℝ)) (a : Fin n → ℝ) (b ε : ℝ) : Set (Fin n → ℝ) :=
  {y ∈ K | |dotProduct a y + b| < ε}

lemma hyperplaneNbhd_def (K : Set (Fin n → ℝ)) (a : Fin n → ℝ) (b ε : ℝ) :
    hyperplaneNbhd K a b ε = {y ∈ K | |dotProduct a y + b| < ε} := rfl

@[simp, grind =]
lemma mem_hyperplaneNbhd_iff (K : Set (Fin n → ℝ)) (a : Fin n → ℝ) (b ε : ℝ) (y : Fin n → ℝ) :
    y ∈ hyperplaneNbhd K a b ε ↔ y ∈ K ∧ |dotProduct a y + b| < ε := Iff.rfl

/-- Standing hypotheses (`ass:main_2`) for a conservative polynomial ODE $\dot{x} = f(x)$ on a
compact invariant set $K \subset \mathbb{R}^n$:
1. `(A1)` $\Phi^t(K) \subseteq K$ for all $t \in \mathbb{R}$.
2. `(A2)` $\mu$ is a $\Phi$-invariant probability measure supported on $K$ with Lebesgue density
   $0 < c \le \rho(x) \le C < \infty$ on $K$.
3. `(A3)` There exists $x_* \in K$ with $Q(x_*) = \det M(x_*) \ne 0$. -/
structure ConservativePolyODESystem (n : ℕ) where
  /-- Polynomial components of the autonomous vector field $f : \mathbb{R}^n \to \mathbb{R}^n$. -/
  polyField : Fin n → MvPolynomial (Fin n) ℝ
  /-- Compact invariant domain $K \subset \mathbb{R}^n$. -/
  domain : Set (Fin n → ℝ)
  /-- Flow map $\Phi : \mathbb{R} \to \mathbb{R}^n \to \mathbb{R}^n$. -/
  flow : ℝ → (Fin n → ℝ) → (Fin n → ℝ)
  /-- Invariant probability measure $\mu$ on $\mathbb{R}^n$ concentrated on $K$. -/
  measure : Measure (Fin n → ℝ)
  /-- Lebesgue density $\rho : \mathbb{R}^n \to \mathbb{R}$ of $\mu$ on $K$. -/
  density : (Fin n → ℝ) → ℝ
  /-- Positive lower density bound $c > 0$. -/
  densityLower : ℝ
  /-- Upper density bound $C \ge c$. -/
  densityUpper : ℝ
  /-- Compactness of $K$. -/
  isCompact_domain : IsCompact domain
  /-- Group identity $\Phi^0(x) = x$. -/
  flow_zero : ∀ x, flow 0 x = x
  /-- Group additivity $\Phi^{s+t}(x) = \Phi^t(\Phi^s(x))$. -/
  flow_add : ∀ s t x, flow (s + t) x = flow t (flow s x)
  /-- Joint continuity of the flow $(t, x) \mapsto \Phi^t(x)$. -/
  continuous_flow : Continuous (Function.uncurry flow)
  /-- Trajectory ODE $\frac{d}{dt}\Phi^t(x) = f(\Phi^t(x))$ for $x \in K$. -/
  hasDerivAt_flow : ∀ x ∈ domain, ∀ t : ℝ,
    HasDerivAt (fun s ↦ flow s x) (polyVecFieldEval polyField (flow t x)) t
  /-- `(A1)` Forward and backward invariance $\Phi^t(K) \subseteq K$ for all $t \in \mathbb{R}$. -/
  mapsTo_flow : ∀ t : ℝ, MapsTo (flow t) domain domain
  /-- $\mu$ is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure measure
  /-- $\mu$ is concentrated on $K$. -/
  measure_compl_domain : measure domainᶜ = 0
  /-- `(A2)` $\Phi^t$ preserves $\mu$ for every $t \in \mathbb{R}$. -/
  measurePreserving_flow : ∀ t : ℝ, MeasurePreserving (flow t) measure measure
  /-- Positivity of the lower density bound $c$. -/
  densityLower_pos : 0 < densityLower
  /-- Ordering $c \le C$. -/
  densityLower_le_upper : densityLower ≤ densityUpper
  /-- Measurability of the density $\rho$. -/
  measurable_density : Measurable density
  /-- Density bounds $c \le \rho(x) \le C$ on $K$. -/
  density_bounds : ∀ x ∈ domain, densityLower ≤ density x ∧ density x ≤ densityUpper
  /-- Absolute continuity representation $\mathrm{d}\mu = \rho(x)\,\mathrm{d}x$ on $K$. -/
  measure_eq_withDensity :
    measure = (volume.restrict domain).withDensity (fun x ↦ ENNReal.ofReal (density x))
  /-- `(A3)` Nondegeneracy: $\exists x_* \in K$ with $Q(x_*) \ne 0$. -/
  exists_nondegenerate : ∃ xstar ∈ domain, observabilityDet polyField xstar ≠ 0

end PolynomialODESystem

end Papers.arxiv_2607_00091
