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

public import Papers.arxiv_2607_00091.Basic

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Generic Parametric Nondegeneracy for Linearly Parameterized Polynomial ODEs

This module formalizes Proposition `prop:param_nondegeneracy_2` of
`main_34_.tex`: for an autonomous polynomial ODE
$\dot{x} = f_\xi(x)$ whose right-hand side depends linearly on parameters $\xi \in \Xi \subseteq
\mathbb{R}^m$,
$$f_{\xi, i}(x) = \sum_{j=0}^{m-1} \xi_j P_{i, j}(x),$$
each iterated Lie derivative $L_{f_\xi}^k f_\xi(x)$ is polynomial in $(x, \xi)$, so for any fixed
$x_* \in \mathbb{R}^n$ the nondegeneracy determinant $Q_\xi(x_*) = \det M_\xi(x_*)$ is the
evaluation at $\xi$ of a multivariate polynomial $R \in \mathbb{R}[\xi_0, \dots, \xi_{m-1}]$.
Consequently, if $Q_{\xi^0}(x_*) \ne 0$ for at least one $\xi^0 \in \Xi$, then the degenerate
parameter locus $\Sigma_{x_*} = \{\xi \in \Xi : Q_\xi(x_*) = 0\}$ has Lebesgue measure zero in
$\mathbb{R}^m$.

## Main declarations

- `Papers.arxiv_2607_00091.paramPolyField`: linearly parameterized polynomial vector field
  $f_\xi(x)$ with components $\sum_{j=0}^{m-1} \xi_j P_{i, j}(x)$.
- `Papers.arxiv_2607_00091.exists_poly_observabilityDet`: polynomial dependence of
  $Q_\xi(x_*)$ on the parameter vector $\xi \in \mathbb{R}^m$ for fixed $x_* \in \mathbb{R}^n$.
- `Papers.arxiv_2607_00091.param_nondegeneracy`: Lebesgue measure zero of
  $\Sigma_{x_*} = \{\xi \in \Xi : Q_\xi(x_*) = 0\}$ whenever $Q_{\xi^0}(x_*) \ne 0$ for some
  $\xi^0 \in \Xi$.

## Source correspondence

Corresponds to `main_34_.tex`:

- Eq. (4): `paramPolyField`.
- Proposition 3, Appendix B:
  `exists_poly_observabilityDet`, `param_nondegeneracy`.

## Formalization Notes

None.
-/

public section

open MeasureTheory

namespace Papers.arxiv_2607_00091

/-- Linearly parameterized polynomial vector field $f_\xi(x)$ with components
$f_{\xi, i}(x) = \sum_{j=0}^{m-1} \xi_j P_{i, j}(x)$ (`eq:linear_parameterization_2`). -/
@[expose] noncomputable def paramPolyField {n m : ℕ} (P : Fin n → Fin m → MvPolynomial (Fin n) ℝ)
    (ξ : Fin m → ℝ) : Fin n → MvPolynomial (Fin n) ℝ :=
  fun i ↦ ∑ j : Fin m, MvPolynomial.C (ξ j) * P i j

lemma paramPolyField_def {n m : ℕ} (P : Fin n → Fin m → MvPolynomial (Fin n) ℝ)
    (ξ : Fin m → ℝ) :
    paramPolyField P ξ = fun i ↦ ∑ j : Fin m, MvPolynomial.C (ξ j) * P i j := rfl

@[simp, grind =]
lemma paramPolyField_apply {n m : ℕ} (P : Fin n → Fin m → MvPolynomial (Fin n) ℝ)
    (ξ : Fin m → ℝ) (i : Fin n) :
    paramPolyField P ξ i = ∑ j : Fin m, MvPolynomial.C (ξ j) * P i j := rfl

private noncomputable def liftParamPolyField {n m : ℕ}
    (P : Fin n → Fin m → MvPolynomial (Fin n) ℝ) :
    Fin n → MvPolynomial (Fin n) (MvPolynomial (Fin m) ℝ) :=
  fun i ↦ ∑ j : Fin m, MvPolynomial.C (MvPolynomial.X j) * MvPolynomial.map MvPolynomial.C (P i j)

private lemma map_eval_liftParamPolyField {n m : ℕ}
    (P : Fin n → Fin m → MvPolynomial (Fin n) ℝ) (ξ : Fin m → ℝ) (i : Fin n) :
    MvPolynomial.map (MvPolynomial.eval ξ) (liftParamPolyField P i) = paramPolyField P ξ i := by
  simp only [liftParamPolyField, paramPolyField, map_sum, map_mul, MvPolynomial.map_C,
    MvPolynomial.eval_X, MvPolynomial.map_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomp : (MvPolynomial.eval ξ).comp MvPolynomial.C = RingHom.id ℝ := by
    ext r; simp
  rw [hcomp, MvPolynomial.map_id]

private noncomputable def polyJet {n m : ℕ} (P : Fin n → Fin m → MvPolynomial (Fin n) ℝ) :
    ℕ → Fin n → MvPolynomial (Fin n) (MvPolynomial (Fin m) ℝ)
  | 0 => liftParamPolyField P
  | k + 1 => fun i ↦ ∑ j : Fin n, MvPolynomial.pderiv j (polyJet P k i) * liftParamPolyField P j

private lemma fderiv_polyVecFieldEval_apply {n : ℕ} (q : Fin n → MvPolynomial (Fin n) ℝ)
    (x w : Fin n → ℝ) (i : Fin n) :
    fderiv ℝ (polyVecFieldEval q) x w i =
      ∑ j : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv j (q i)) * w j := by
  have hf : polyVecFieldEval q = fun y i ↦ MvPolynomial.eval y (q i) := rfl
  rw [hf, (TauCeti.hasFDerivAt_eval_family q x).fderiv]
  simp [ContinuousLinearMap.pi_apply, smul_eq_mul]

private lemma eval_map_polyJet {n m : ℕ} (P : Fin n → Fin m → MvPolynomial (Fin n) ℝ)
    (k : ℕ) (ξ : Fin m → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    MvPolynomial.eval x (MvPolynomial.map (MvPolynomial.eval ξ) (polyJet P k i)) =
      ODE.autonomousJet (polyVecFieldEval (paramPolyField P ξ)) (k + 1) x i := by
  induction k generalizing x i with
  | zero =>
    rw [polyJet, map_eval_liftParamPolyField, ODE.autonomousJet_one]
    rfl
  | succ k ih =>
    have ih_fun : ODE.autonomousJet (polyVecFieldEval (paramPolyField P ξ)) (k + 1) =
        polyVecFieldEval fun r ↦ MvPolynomial.map (MvPolynomial.eval ξ) (polyJet P k r) := by
      ext y r
      exact (ih y r).symm
    rw [ODE.autonomousJet_succ, ih_fun, fderiv_polyVecFieldEval_apply]
    simp only [polyJet, map_sum, map_mul, MvPolynomial.pderiv_map, map_eval_liftParamPolyField,
      polyVecFieldEval_apply]

private noncomputable def evalStateAt {n m : ℕ} (xstar : Fin n → ℝ)
    (F : MvPolynomial (Fin n) (MvPolynomial (Fin m) ℝ)) : MvPolynomial (Fin m) ℝ :=
  MvPolynomial.eval (fun r ↦ MvPolynomial.C (xstar r)) F

private lemma eval_evalStateAt {n m : ℕ} (xstar : Fin n → ℝ)
    (F : MvPolynomial (Fin n) (MvPolynomial (Fin m) ℝ)) (ξ : Fin m → ℝ) :
    MvPolynomial.eval ξ (evalStateAt xstar F) =
      MvPolynomial.eval xstar (MvPolynomial.map (MvPolynomial.eval ξ) F) := by
  change MvPolynomial.eval ξ
    (MvPolynomial.eval₂ (RingHom.id _) (fun r ↦ MvPolynomial.C (xstar r)) F) = _
  rw [MvPolynomial.eval_eval₂, MvPolynomial.eval_map]
  congr 1
  ext r
  simp

/-- For any linearly parameterized polynomial vector field $f_\xi$ and fixed point
$x_* \in \mathbb{R}^n$, there exists a parameter polynomial
$R \in \mathbb{R}[\xi_0,\dots,\xi_{m-1}]$ whose evaluation at every $\xi \in \mathbb{R}^m$ equals
the nondegeneracy determinant $Q_\xi(x_*) = \det M_\xi(x_*)$. -/
theorem exists_poly_observabilityDet {n m : ℕ} (P : Fin n → Fin m → MvPolynomial (Fin n) ℝ)
    (xstar : Fin n → ℝ) :
    ∃ R : MvPolynomial (Fin m) ℝ,
      ∀ ξ : Fin m → ℝ, MvPolynomial.eval ξ R = observabilityDet (paramPolyField P ξ) xstar := by
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin m) ℝ) :=
    Matrix.of fun i k ↦ evalStateAt xstar (polyJet P k.1 i)
  refine ⟨M.det, fun ξ ↦ ?_⟩
  have hmat : (MvPolynomial.eval ξ).mapMatrix M =
      observabilityMatrix (paramPolyField P ξ) xstar := by
    ext i k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply, eval_evalStateAt,
      eval_map_polyJet, observabilityMatrix_apply]
  rw [RingHom.map_det, hmat, observabilityDet_def]

/-- **Parametric nondegeneracy** (`prop:param_nondegeneracy_2`): for a linearly parameterized
polynomial vector field $f_\xi(x) = \sum_{j=0}^{m-1} \xi_j P_{\cdot, j}(x)$ and a fixed point
$x_* \in \mathbb{R}^n$, if $Q_{\xi^0}(x_*) \ne 0$ for some $\xi^0 \in \Xi$, then the degenerate
parameter locus $\Sigma_{x_*} = \{\xi \in \Xi : Q_\xi(x_*) = 0\}$ has Lebesgue measure zero in
$\mathbb{R}^m$. -/
theorem param_nondegeneracy {n m : ℕ} (P : Fin n → Fin m → MvPolynomial (Fin n) ℝ)
    (xstar : Fin n → ℝ) (Ξ : Set (Fin m → ℝ))
    (hnondeg : ∃ ξ₀ ∈ Ξ, observabilityDet (paramPolyField P ξ₀) xstar ≠ 0) :
    volume {ξ ∈ Ξ | observabilityDet (paramPolyField P ξ) xstar = 0} = 0 := by
  obtain ⟨ξ₀, _, hξ₀⟩ := hnondeg
  obtain ⟨R, hR⟩ := exists_poly_observabilityDet P xstar
  have hR_ne : R ≠ 0 := by
    intro hzero
    apply hξ₀
    rw [← hR ξ₀, hzero]
    simp
  have hsub : {ξ ∈ Ξ | observabilityDet (paramPolyField P ξ) xstar = 0} ⊆
      {ξ : Fin m → ℝ | MvPolynomial.eval ξ R = 0} := by
    intro ξ hξ
    change MvPolynomial.eval ξ R = 0
    rw [hR ξ]
    exact hξ.2
  exact measure_mono_null hsub (MvPolynomial.volume_setOfPred_eval_eq_zero R hR_ne)

end Papers.arxiv_2607_00091
