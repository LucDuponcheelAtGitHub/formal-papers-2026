module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "First integrals of dense
   hard-ball gases", arXiv:2608.29694v1, https://arxiv.org/abs/2608.29694v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.RingTheory.MvPolynomial.Evaluation.Finite

/-!
# Kozlov's Polynomial Continuation Lemma and Multivariate Polynomial Rigidity

This module establishes the multivariate polynomial evaluation interfaces, polynomial identity and
rigidity lemmas on open sets, boxes, spheres, and lines, and Kozlov's polynomial continuation
lemma with its global free-flight extension for functions that are polynomial in momentum and
invariant along free-flight segments. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.29694».evalCoordPoly`, `Papers.«arxiv-2608.29694».evalEuclidPoly`,
  `Papers.«arxiv-2608.29694».evalJointEuclidPoly`, `Papers.«arxiv-2608.29694».IsPolyInMomentum`:
  multivariate polynomial evaluation on coordinate space `Fin n → ℝ`, Euclidean space
  `EuclideanSpace ℝ (Fin d)`, and position-momentum space, together with uniform-degree
  polynomiality in momentum.
* `Papers.«arxiv-2608.29694».mvPolynomial_eq_zero_of_eqOn_box`,
  `Papers.«arxiv-2608.29694».mvPolynomial_eq_of_eqOn_open`,
  `Papers.«arxiv-2608.29694».evalEuclidPoly_eq_of_eqOn_open`,
  `Papers.«arxiv-2608.29694».evalJointEuclidPoly_eq_of_eqOn_open`: uniqueness and vanishing of
  multivariate polynomials on nonempty open boxes and nonempty open sets.
* `Papers.«arxiv-2608.29694».mvPolynomial_eq_C_of_bdd`,
  `Papers.«arxiv-2608.29694».evalEuclidPoly_eq_const_of_bdd`,
  `Papers.«arxiv-2608.29694».univariate_poly_eq_const_of_periodic`: constancy of globally bounded
  multivariate polynomials and periodic univariate real polynomials.
* `Papers.«arxiv-2608.29694».evalEuclidPoly_eq_zero_on_sphere_of_nhds`: spherical polynomial
  rigidity via rational stereographic projection in dimension `d ≥ 2`.
* `Papers.«arxiv-2608.29694».SatisfiesFreeFlightOn`,
  `Papers.«arxiv-2608.29694».kozlov_polynomial_continuation`,
  `Papers.«arxiv-2608.29694».kozlov_polynomial_continuation_of_isClopen`,
  `Papers.«arxiv-2608.29694».kozlov_polynomial_continuation_of_isConnected`,
  `Papers.«arxiv-2608.29694».global_free_flight_of_extension`,
  `Papers.«arxiv-2608.29694».global_free_flight_of_connectedComponentIn`: Kozlov's polynomial
  continuation lemma on connected components of open sets and global free-flight invariance of the
  continued polynomial.

## Source correspondence

* `main.tex` (`arXiv:2608.29694`):
  - Section 2, Eq. (2.1): `SatisfiesFreeFlightOn`.
  - Section 2, Lemma 1: `kozlov_polynomial_continuation`,
    `kozlov_polynomial_continuation_of_isClopen`, `kozlov_polynomial_continuation_of_isConnected`.
  - Section 3 (Eq. (3.1) setup) and Section 4:
    `global_free_flight_of_extension`, `global_free_flight_of_connectedComponentIn`,
    `mvPolynomial_eq_C_of_bdd`, `evalEuclidPoly_eq_const_of_bdd`,
    `univariate_poly_eq_const_of_periodic`, `evalEuclidPoly_eq_zero_on_sphere_of_nhds`.
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2608_29694

/-! ### 1. Multivariate Polynomial Evaluation on Coordinate and Euclidean Spaces -/

section Evaluation

/-- Evaluation of a real multivariate polynomial in `n` variables at `x : Fin n → ℝ`. -/
@[expose]
noncomputable def evalCoordPoly {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  MvPolynomial.eval x P

/-- Definitional unfolding of `evalCoordPoly`. -/
theorem evalCoordPoly_def {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    evalCoordPoly P x = MvPolynomial.eval x P :=
  rfl

@[simp]
theorem evalCoordPoly_C {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    evalCoordPoly (MvPolynomial.C c) x = c :=
  MvPolynomial.eval_C c

@[simp]
theorem evalCoordPoly_X {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    evalCoordPoly (MvPolynomial.X i) x = x i :=
  MvPolynomial.eval_X i

@[simp]
theorem evalCoordPoly_zero {n : ℕ} (x : Fin n → ℝ) :
    evalCoordPoly 0 x = 0 :=
  map_zero _

@[simp]
theorem evalCoordPoly_add {n : ℕ} (P Q : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    evalCoordPoly (P + Q) x = evalCoordPoly P x + evalCoordPoly Q x :=
  map_add _ P Q

@[simp]
theorem evalCoordPoly_sub {n : ℕ} (P Q : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    evalCoordPoly (P - Q) x = evalCoordPoly P x - evalCoordPoly Q x :=
  map_sub _ P Q

@[simp]
theorem evalCoordPoly_neg {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    evalCoordPoly (-P) x = -evalCoordPoly P x :=
  map_neg _ P

@[simp]
theorem evalCoordPoly_mul {n : ℕ} (P Q : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    evalCoordPoly (P * Q) x = evalCoordPoly P x * evalCoordPoly Q x :=
  map_mul _ P Q

@[simp]
theorem evalCoordPoly_smul {n : ℕ} (c : ℝ) (P : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    evalCoordPoly (c • P) x = c * evalCoordPoly P x := by
  rw [evalCoordPoly_def, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
    evalCoordPoly_def]

@[simp]
theorem evalCoordPoly_pow {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (k : ℕ) (x : Fin n → ℝ) :
    evalCoordPoly (P ^ k) x = evalCoordPoly P x ^ k :=
  map_pow _ P k

/-- Evaluation of a real multivariate polynomial on `Fin n → ℝ` is continuous. -/
theorem continuous_evalCoordPoly {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    Continuous (evalCoordPoly P) :=
  MvPolynomial.continuous_eval P

/-- Evaluation of a real multivariate polynomial in `d` variables on `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
noncomputable def evalEuclidPoly {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  MvPolynomial.eval x.ofLp P

/-- Definitional unfolding of `evalEuclidPoly`. -/
theorem evalEuclidPoly_def {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalEuclidPoly P x = MvPolynomial.eval x.ofLp P :=
  rfl

/-- Bridge between `evalEuclidPoly` and `evalCoordPoly`. -/
theorem evalEuclidPoly_eq_evalCoordPoly {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalEuclidPoly P x = evalCoordPoly P x.ofLp :=
  rfl

@[simp]
theorem evalEuclidPoly_C {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    evalEuclidPoly (MvPolynomial.C c) x = c :=
  MvPolynomial.eval_C c

@[simp]
theorem evalEuclidPoly_X {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    evalEuclidPoly (MvPolynomial.X i) x = x i :=
  MvPolynomial.eval_X i

@[simp]
theorem evalEuclidPoly_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    evalEuclidPoly 0 x = 0 :=
  map_zero _

@[simp]
theorem evalEuclidPoly_add {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalEuclidPoly (P + Q) x = evalEuclidPoly P x + evalEuclidPoly Q x :=
  map_add _ P Q

@[simp]
theorem evalEuclidPoly_sub {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalEuclidPoly (P - Q) x = evalEuclidPoly P x - evalEuclidPoly Q x :=
  map_sub _ P Q

@[simp]
theorem evalEuclidPoly_neg {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalEuclidPoly (-P) x = -evalEuclidPoly P x :=
  map_neg _ P

@[simp]
theorem evalEuclidPoly_mul {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalEuclidPoly (P * Q) x = evalEuclidPoly P x * evalEuclidPoly Q x :=
  map_mul _ P Q

@[simp]
theorem evalEuclidPoly_smul {d : ℕ} (c : ℝ) (P : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalEuclidPoly (c • P) x = c * evalEuclidPoly P x := by
  rw [evalEuclidPoly_def, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
    evalEuclidPoly_def]

@[simp]
theorem evalEuclidPoly_pow {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalEuclidPoly (P ^ k) x = evalEuclidPoly P x ^ k :=
  map_pow _ P k

/-- Evaluation of a real multivariate polynomial on `EuclideanSpace ℝ (Fin d)` is continuous. -/
theorem continuous_evalEuclidPoly {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    Continuous (evalEuclidPoly P) :=
  (MvPolynomial.continuous_eval P).comp (PiLp.continuous_ofLp 2 _)

/-- Joint evaluation of a real multivariate polynomial in `d + d` variables at a position-momentum
pair `(q, p)` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
noncomputable def evalJointEuclidPoly {d : ℕ} (P : MvPolynomial (Fin d ⊕ Fin d) ℝ)
    (q p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  MvPolynomial.eval (Sum.elim q.ofLp p.ofLp) P

/-- Definitional unfolding of `evalJointEuclidPoly`. -/
theorem evalJointEuclidPoly_def {d : ℕ} (P : MvPolynomial (Fin d ⊕ Fin d) ℝ)
    (q p : EuclideanSpace ℝ (Fin d)) :
    evalJointEuclidPoly P q p = MvPolynomial.eval (Sum.elim q.ofLp p.ofLp) P :=
  rfl

@[simp]
theorem evalJointEuclidPoly_C {d : ℕ} (c : ℝ) (q p : EuclideanSpace ℝ (Fin d)) :
    evalJointEuclidPoly (MvPolynomial.C c) q p = c :=
  MvPolynomial.eval_C c

@[simp]
theorem evalJointEuclidPoly_X_inl {d : ℕ} (i : Fin d) (q p : EuclideanSpace ℝ (Fin d)) :
    evalJointEuclidPoly (MvPolynomial.X (.inl i)) q p = q i := by
  simp [evalJointEuclidPoly_def]

@[simp]
theorem evalJointEuclidPoly_X_inr {d : ℕ} (i : Fin d) (q p : EuclideanSpace ℝ (Fin d)) :
    evalJointEuclidPoly (MvPolynomial.X (.inr i)) q p = p i := by
  simp [evalJointEuclidPoly_def]

@[simp]
theorem evalJointEuclidPoly_zero {d : ℕ} (q p : EuclideanSpace ℝ (Fin d)) :
    evalJointEuclidPoly 0 q p = 0 :=
  map_zero _

@[simp]
theorem evalJointEuclidPoly_add {d : ℕ} (P Q : MvPolynomial (Fin d ⊕ Fin d) ℝ)
    (q p : EuclideanSpace ℝ (Fin d)) :
    evalJointEuclidPoly (P + Q) q p = evalJointEuclidPoly P q p + evalJointEuclidPoly Q q p :=
  map_add _ P Q

@[simp]
theorem evalJointEuclidPoly_sub {d : ℕ} (P Q : MvPolynomial (Fin d ⊕ Fin d) ℝ)
    (q p : EuclideanSpace ℝ (Fin d)) :
    evalJointEuclidPoly (P - Q) q p = evalJointEuclidPoly P q p - evalJointEuclidPoly Q q p :=
  map_sub _ P Q

@[simp]
theorem evalJointEuclidPoly_neg {d : ℕ} (P : MvPolynomial (Fin d ⊕ Fin d) ℝ)
    (q p : EuclideanSpace ℝ (Fin d)) :
    evalJointEuclidPoly (-P) q p = -evalJointEuclidPoly P q p :=
  map_neg _ P

@[simp]
theorem evalJointEuclidPoly_mul {d : ℕ} (P Q : MvPolynomial (Fin d ⊕ Fin d) ℝ)
    (q p : EuclideanSpace ℝ (Fin d)) :
    evalJointEuclidPoly (P * Q) q p = evalJointEuclidPoly P q p * evalJointEuclidPoly Q q p :=
  map_mul _ P Q

@[simp]
theorem evalJointEuclidPoly_smul {d : ℕ} (c : ℝ) (P : MvPolynomial (Fin d ⊕ Fin d) ℝ)
    (q p : EuclideanSpace ℝ (Fin d)) :
    evalJointEuclidPoly (c • P) q p = c * evalJointEuclidPoly P q p := by
  rw [evalJointEuclidPoly_def, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
    evalJointEuclidPoly_def]

@[simp]
theorem evalJointEuclidPoly_pow {d : ℕ} (P : MvPolynomial (Fin d ⊕ Fin d) ℝ) (k : ℕ)
    (q p : EuclideanSpace ℝ (Fin d)) :
    evalJointEuclidPoly (P ^ k) q p = evalJointEuclidPoly P q p ^ k :=
  map_pow _ P k

/-- Joint polynomial evaluation is continuous on
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_evalJointEuclidPoly {d : ℕ} (P : MvPolynomial (Fin d ⊕ Fin d) ℝ) :
    Continuous (fun qp : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      evalJointEuclidPoly P qp.1 qp.2) := by
  refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun s => ?_)
  cases s with
  | inl i => exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
  | inr i => exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)

/-- A function `f(q, p)` on `U × EuclideanSpace ℝ (Fin d)` is polynomial in momentum `p` (with
uniformly bounded degree on `U` and arbitrary dependence on `q`) if there exist `r : ℕ` and
polynomials `P q` of total degree at most `r` representing `f q` for every `q ∈ U`. -/
@[expose]
def IsPolyInMomentum {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ (r : ℕ) (P : EuclideanSpace ℝ (Fin d) → MvPolynomial (Fin d) ℝ),
    (∀ q ∈ U, (P q).totalDegree ≤ r) ∧ ∀ q ∈ U, ∀ p, f q p = evalEuclidPoly (P q) p

/-- Definitional unfolding of `IsPolyInMomentum`. -/
theorem isPolyInMomentum_def {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPolyInMomentum U f ↔
      ∃ (r : ℕ) (P : EuclideanSpace ℝ (Fin d) → MvPolynomial (Fin d) ℝ),
        (∀ q ∈ U, (P q).totalDegree ≤ r) ∧ ∀ q ∈ U, ∀ p, f q p = evalEuclidPoly (P q) p :=
  Iff.rfl

/-- Characterization of `IsPolyInMomentum` by existence of a degree-bounded polynomial family. -/
theorem isPolyInMomentum_iff {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPolyInMomentum U f ↔
      ∃ (r : ℕ) (P : EuclideanSpace ℝ (Fin d) → MvPolynomial (Fin d) ℝ),
        (∀ q ∈ U, (P q).totalDegree ≤ r) ∧ ∀ q ∈ U, ∀ p, f q p = evalEuclidPoly (P q) p :=
  Iff.rfl

end Evaluation

/-! ### 2. Multivariate and Univariate Polynomial Rigidity Lemmas -/

section Rigidity

private lemma eval_aeval_real {σ τ : Type*} (g : σ → MvPolynomial τ ℝ)
    (P : MvPolynomial σ ℝ) (x : τ → ℝ) :
    MvPolynomial.eval x (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun s => MvPolynomial.eval x (g s)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma norm_basisFun_fin {d : ℕ} (i : Fin d) :
    ‖EuclideanSpace.basisFun (Fin d) ℝ i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i

/-- A multivariate polynomial in `n` real variables vanishing on a nonempty open coordinate box
is identically zero. -/
theorem mvPolynomial_eq_zero_of_eqOn_box {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    {P : MvPolynomial (Fin n) ℝ}
    (hP : ∀ x : Fin n → ℝ, (∀ i, x i ∈ Set.Ioo (a i) (b i)) → MvPolynomial.eval x P = 0) :
    P = 0 := by
  induction n with
  | zero =>
    have h0 := hP 0 finZeroElim
    rw [MvPolynomial.eval_eq] at h0
    have hcoeff : P.coeff 0 = 0 := by
      rcases Finset.eq_empty_or_nonempty P.support with hempty | hne
      · exact MvPolynomial.notMem_support_iff.mp (by simp [hempty])
      · have hsupp : P.support = {0} := by
          ext m
          simp only [Finset.mem_singleton]
          refine ⟨fun _ => Subsingleton.elim m 0, fun _ => ?_⟩
          obtain ⟨m₀, hm₀⟩ := hne
          rwa [Subsingleton.elim m₀ m] at hm₀
        rw [hsupp, Finset.sum_singleton] at h0
        have hm0 : (0 : Fin 0 →₀ ℕ).support = ∅ := by
          ext i; exact Fin.elim0 i
        simpa [hm0] using h0
    apply (MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)).injective
    rw [map_zero, MvPolynomial.isEmptyRingEquiv_eq_coeff_zero, hcoeff]
  | succ n ih =>
    apply (MvPolynomial.finSuccEquiv ℝ n).injective
    rw [map_zero]
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply ((Set.Ioo_infinite (hab 0)).image (MvPolynomial.C_injective ..).injOn).mono
    rintro _ ⟨r, hr, rfl⟩
    refine ih (fun i => hab i.succ) fun x hx => ?_
    rw [MvPolynomial.eval_polynomial_eval_finSuccEquiv]
    exact hP _ fun i => i.cases (by simpa [MvPolynomial.eval_C] using hr) (by simpa using hx)

/-- Two real multivariate polynomials agreeing on a nonempty open subset of `Fin n → ℝ` are
identical. -/
theorem mvPolynomial_eq_of_eqOn_open {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hne : U.Nonempty) {P Q : MvPolynomial (Fin n) ℝ}
    (hPQ : ∀ x ∈ U, MvPolynomial.eval x P = MvPolynomial.eval x Q) :
    P = Q := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  rw [← sub_eq_zero]
  refine mvPolynomial_eq_zero_of_eqOn_box (a := fun i => x₀ i - r) (b := fun i => x₀ i + r)
    (fun i => by linarith) fun x hx => ?_
  have hxU : x ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  rw [map_sub, hPQ x hxU, sub_self]

/-- Two real multivariate polynomials agreeing on a nonempty open subset of
`EuclideanSpace ℝ (Fin d)` are identical. -/
theorem evalEuclidPoly_eq_of_eqOn_open {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hne : U.Nonempty) {P Q : MvPolynomial (Fin d) ℝ}
    (hPQ : ∀ x ∈ U, evalEuclidPoly P x = evalEuclidPoly Q x) :
    P = Q := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine mvPolynomial_eq_of_eqOn_open (hU.preimage (PiLp.continuous_toLp 2 _))
    ⟨x₀.ofLp, by simpa using hx₀⟩ fun y hy => ?_
  simpa [evalEuclidPoly_def] using hPQ (WithLp.toLp 2 y) hy

/-- Two real multivariate polynomials in `d + d` variables agreeing on the product of two nonempty
open subsets of `EuclideanSpace ℝ (Fin d)` are identical. -/
theorem evalJointEuclidPoly_eq_of_eqOn_open {d : ℕ} {U V : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hV : IsOpen V) (hneU : U.Nonempty) (hneV : V.Nonempty)
    {P Q : MvPolynomial (Fin d ⊕ Fin d) ℝ}
    (hPQ : ∀ q ∈ U, ∀ p ∈ V, evalJointEuclidPoly P q p = evalJointEuclidPoly Q q p) :
    P = Q := by
  let e := finSumFinEquiv (m := d) (n := d)
  let φ : (Fin (d + d) → ℝ) → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun x => (WithLp.toLp 2 (fun i => x (e (.inl i))), WithLp.toLp 2 (fun i => x (e (.inr i))))
  have hφ : Continuous φ :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_apply _)).prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_apply _))
  obtain ⟨q₀, hq₀⟩ := hneU
  obtain ⟨p₀, hp₀⟩ := hneV
  let x₀ : Fin (d + d) → ℝ := fun k => Sum.elim q₀.ofLp p₀.ofLp (e.symm k)
  have hx₀ : φ x₀ ∈ U ×ˢ V := by
    have h1 : (φ x₀).1 = q₀ := by ext i; simp [φ, x₀]
    have h2 : (φ x₀).2 = p₀ := by ext i; simp [φ, x₀]
    exact ⟨h1.symm ▸ hq₀, h2.symm ▸ hp₀⟩
  have hren : MvPolynomial.rename e P = MvPolynomial.rename e Q := by
    refine mvPolynomial_eq_of_eqOn_open ((hU.prod hV).preimage hφ) ⟨x₀, hx₀⟩ fun x hx => ?_
    have heq : (fun s => x (e s)) = Sum.elim (φ x).1.ofLp (φ x).2.ofLp := by
      funext s; cases s <;> rfl
    have hP_eq : MvPolynomial.eval (x ∘ e) P = evalJointEuclidPoly P (φ x).1 (φ x).2 := by
      rw [evalJointEuclidPoly_def, ← heq]; rfl
    have hQ_eq : MvPolynomial.eval (x ∘ e) Q = evalJointEuclidPoly Q (φ x).1 (φ x).2 := by
      rw [evalJointEuclidPoly_def, ← heq]; rfl
    rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename, hP_eq, hQ_eq]
    exact hPQ (φ x).1 hx.1 (φ x).2 hx.2
  exact (MvPolynomial.rename_injective e e.injective) hren

private lemma univariate_poly_eq_const_of_bdd (q : Polynomial ℝ)
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, |q.eval t| ≤ M) (t : ℝ) :
    q.eval t = q.eval 0 := by
  obtain ⟨M, hM⟩ := hbdd
  have hdeg : ¬ 0 < q.degree := by
    intro hpos
    have htend : Tendsto (fun s : ℝ => |q.eval s|) atTop atTop :=
      q.tendsto_abv_atTop abs hpos (tendsto_abs_atTop_atTop.comp tendsto_id)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp htend (M + 1))
    have h1 := hN (max N 0) (le_max_left N 0)
    have h2 := hM (max N 0)
    linarith
  rw [Polynomial.eq_C_of_degree_le_zero (not_lt.mp hdeg)]
  simp

/-- A real multivariate polynomial bounded on `Set.univ` is constant. -/
theorem mvPolynomial_eq_C_of_bdd {n : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hbdd : ∃ M : ℝ, ∀ x : Fin n → ℝ, |MvPolynomial.eval x P| ≤ M) :
    ∃ c : ℝ, P = MvPolynomial.C c := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨MvPolynomial.eval 0 P, MvPolynomial.funext fun y => ?_⟩
  have hq_eval (P' : MvPolynomial (Fin n) ℝ) (t : ℝ) :
      (MvPolynomial.aeval (fun i => Polynomial.C (y i) * Polynomial.X) P').eval t =
        MvPolynomial.eval (fun i => t * y i) P' := by
    induction P' using MvPolynomial.induction_on with
    | C a => simp
    | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
    | mul_X p₁ i hp₁ =>
      simp only [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, hp₁, MvPolynomial.eval_X]
      ring
  let q : Polynomial ℝ := MvPolynomial.aeval (fun i => Polynomial.C (y i) * Polynomial.X) P
  have hconst := univariate_poly_eq_const_of_bdd q
    ⟨M, fun t => by dsimp [q]; rw [hq_eval]; exact hM _⟩ 1
  dsimp [q] at hconst
  rw [hq_eval P 1, hq_eval P 0] at hconst
  simpa using hconst

/-- A real multivariate polynomial on `EuclideanSpace ℝ (Fin d)` bounded everywhere is constant. -/
theorem evalEuclidPoly_eq_const_of_bdd {d : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hbdd : ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), |evalEuclidPoly P x| ≤ M) :
    ∃ c : ℝ, P = MvPolynomial.C c := by
  obtain ⟨M, hM⟩ := hbdd
  refine mvPolynomial_eq_C_of_bdd ⟨M, fun x => ?_⟩
  simpa [evalEuclidPoly_def] using hM (WithLp.toLp 2 x)

/-- A univariate real polynomial with a nonzero period `T > 0` is constant. -/
theorem univariate_poly_eq_const_of_periodic (p : Polynomial ℝ) {T : ℝ} (hT : 0 < T)
    (hper : ∀ s : ℝ, p.eval (s + T) = p.eval s) (s : ℝ) :
    p.eval s = p.eval 0 := by
  have hnat : ∀ n : ℕ, p.eval ((n : ℝ) * T) = p.eval 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [add_mul, one_mul, hper, ih]
  have hinj : Function.Injective (fun n : ℕ => (n : ℝ) * T) :=
    fun m n hmn => Nat.cast_injective (mul_right_cancel₀ hT.ne' hmn)
  have hpC : p = Polynomial.C (p.eval 0) := by
    refine Polynomial.eq_of_infinite_eval_eq p (Polynomial.C (p.eval 0)) ?_
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨n, rfl⟩
    simp [hnat n]
  rw [hpC]
  simp

private noncomputable def stereoMap {d : ℕ} (a : ℝ) (e₁ u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  a • (((a ^ 2 - ‖u‖ ^ 2) / (a ^ 2 + ‖u‖ ^ 2)) • e₁ + ((2 * a) / (a ^ 2 + ‖u‖ ^ 2)) • u)

private lemma continuous_stereoMap {d : ℕ} {a : ℝ} (ha : 0 < a)
    (e₁ : EuclideanSpace ℝ (Fin d)) :
    Continuous (stereoMap a e₁) := by
  have hden : ∀ u : EuclideanSpace ℝ (Fin d), a ^ 2 + ‖u‖ ^ 2 ≠ 0 :=
    fun u => by positivity
  have hc₁ : Continuous (fun u : EuclideanSpace ℝ (Fin d) =>
      (a ^ 2 - ‖u‖ ^ 2) / (a ^ 2 + ‖u‖ ^ 2)) :=
    (continuous_const.sub (continuous_norm.pow 2)).div
      (continuous_const.add (continuous_norm.pow 2)) hden
  have hc₂ : Continuous (fun u : EuclideanSpace ℝ (Fin d) =>
      (2 * a) / (a ^ 2 + ‖u‖ ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_norm.pow 2)) hden
  exact (continuous_const (y := a)).smul
    ((hc₁.smul (continuous_const (y := e₁))).add (hc₂.smul continuous_id))

private lemma stereoMap_mem_sphere {d : ℕ} {a : ℝ} (ha : 0 < a)
    {e₁ u : EuclideanSpace ℝ (Fin d)} (he₁ : ‖e₁‖ = 1) (hu : ⟪u, e₁⟫ = 0) :
    stereoMap a e₁ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) a := by
  rw [mem_sphere_zero_iff_norm, stereoMap, norm_smul, Real.norm_of_nonneg ha.le]
  set c₁ := (a ^ 2 - ‖u‖ ^ 2) / (a ^ 2 + ‖u‖ ^ 2)
  set c₂ := (2 * a) / (a ^ 2 + ‖u‖ ^ 2)
  have horth : ⟪c₁ • e₁, c₂ • u⟫ = 0 := by
    rw [inner_smul_left, inner_smul_right, real_inner_comm, hu]
    simp
  have hsq : ‖c₁ • e₁ + c₂ • u‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, horth, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      he₁, mul_one, mul_zero, add_zero, mul_pow, sq_abs, sq_abs]
    have hden : a ^ 2 + ‖u‖ ^ 2 ≠ 0 := by positivity
    dsimp [c₁, c₂]
    field_simp
    ring
  have hnorm1 : ‖c₁ • e₁ + c₂ • u‖ = 1 :=
    (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (c₁ • e₁ + c₂ • u)])
  rw [hnorm1, mul_one]

private lemma stereoMap_surj_of_ne {d : ℕ} {a : ℝ} (ha : 0 < a)
    {e₁ x : EuclideanSpace ℝ (Fin d)} (he₁ : ‖e₁‖ = 1) (hx : ‖x‖ = a) (hne : x ≠ -a • e₁) :
    ∃ u : EuclideanSpace ℝ (Fin d), ⟪u, e₁⟫ = 0 ∧ stereoMap a e₁ u = x := by
  set t := ⟪x, e₁⟫
  set w := x - t • e₁
  have hw_orth : ⟪w, e₁⟫ = 0 := by
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he₁]
    simp [t]
  have hx_decomp : x = t • e₁ + w := by simp [w]
  have hpyth : t ^ 2 + ‖w‖ ^ 2 = a ^ 2 := by
    have horth : ⟪t • e₁, w⟫ = 0 := by
      rw [inner_smul_left, real_inner_comm, hw_orth]
      simp
    have h := norm_add_sq_real (t • e₁) w
    rw [← hx_decomp, hx, horth, norm_smul, Real.norm_eq_abs, he₁, mul_one, sq_abs] at h
    linarith
  have ht_abs : |t| ≤ a := by
    simpa [t, hx, he₁] using abs_real_inner_le_norm x e₁
  have ht_ne : t ≠ -a := by
    intro hta
    have hw0 : ‖w‖ ^ 2 = 0 := by rw [hta] at hpyth; linarith
    have hw_zero : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hw0)
    apply hne
    rw [hx_decomp, hta, hw_zero, add_zero, neg_smul]
  have hle : -a ≤ t := (abs_le.mp ht_abs).1
  have hat_pos : 0 < a + t :=
    lt_of_le_of_ne (by linarith) (fun h => ht_ne (by linarith))
  refine ⟨(a / (a + t)) • w, ?_, ?_⟩
  · rw [inner_smul_left, starRingEnd_apply, star_trivial, hw_orth, mul_zero]
  · have hu_sq : ‖(a / (a + t)) • w‖ ^ 2 = (a / (a + t)) ^ 2 * (a ^ 2 - t ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      congr 1
      linarith
    have hden_eq : a ^ 2 + (a / (a + t)) ^ 2 * (a ^ 2 - t ^ 2) = 2 * a ^ 3 / (a + t) := by
      field_simp [ha.ne', hat_pos.ne']
      ring
    rw [stereoMap, hu_sq, hden_eq]
    have hc1 : (a ^ 2 - (a / (a + t)) ^ 2 * (a ^ 2 - t ^ 2)) / (2 * a ^ 3 / (a + t)) = t / a := by
      field_simp [ha.ne', hat_pos.ne']
      ring
    have hc2 : (2 * a) / (2 * a ^ 3 / (a + t)) = (a + t) / a ^ 2 := by
      field_simp [ha.ne', hat_pos.ne']
    rw [hc1, hc2, smul_add]
    simp only [smul_smul]
    have ha1 : a * (t / a) = t := by field_simp [ha.ne']
    have ha2 : a * ((a + t) / a ^ 2 * (a / (a + t))) = 1 := by
      field_simp [ha.ne', hat_pos.ne']
    rw [ha1, ha2, one_smul, ← hx_decomp]

private lemma tendsto_stereoMap_atTop {d : ℕ} {a : ℝ} (ha : 0 < a)
    {e₁ w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : ‖w₀‖ = 1) :
    Tendsto (fun n : ℕ => stereoMap a e₁ ((n : ℝ) • w₀)) atTop (𝓝 (-a • e₁)) := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv2 : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa [inv_pow] using hinv.pow 2
  have hc1 : Tendsto (fun n : ℕ =>
      (a ^ 2 - ‖(n : ℝ) • w₀‖ ^ 2) / (a ^ 2 + ‖(n : ℝ) • w₀‖ ^ 2)) atTop (𝓝 (-1)) := by
    have hev : ∀ᶠ n : ℕ in atTop,
        (a ^ 2 - ‖(n : ℝ) • w₀‖ ^ 2) / (a ^ 2 + ‖(n : ℝ) • w₀‖ ^ 2) =
          (a ^ 2 * ((n : ℝ) ^ 2)⁻¹ - 1) / (a ^ 2 * ((n : ℝ) ^ 2)⁻¹ + 1) := by
      refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hden1 : a ^ 2 + (n : ℝ) ^ 2 ≠ 0 := by positivity
      have hden2 : a ^ 2 * ((n : ℝ) ^ 2)⁻¹ + 1 ≠ 0 := by positivity
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n), hw₀, mul_one]
      field_simp [hn0, hden1, hden2]
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    have hval : (a ^ 2 * 0 - 1) / (a ^ 2 * 0 + 1) = -1 := by norm_num
    rw [← hval]
    exact ((tendsto_const_nhds (x := a ^ 2)).mul hinv2 |>.sub
      (tendsto_const_nhds (x := (1 : ℝ)))).div
      ((tendsto_const_nhds (x := a ^ 2)).mul hinv2 |>.add
      (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)
  have hterm2 : Tendsto (fun n : ℕ =>
      ((2 * a) / (a ^ 2 + ‖(n : ℝ) • w₀‖ ^ 2)) • ((n : ℝ) • w₀)) atTop (𝓝 0) := by
    have hev : ∀ᶠ n : ℕ in atTop,
        ((2 * a) / (a ^ 2 + ‖(n : ℝ) • w₀‖ ^ 2)) • ((n : ℝ) • w₀) =
          ((2 * a * (n : ℝ)⁻¹) / (a ^ 2 * ((n : ℝ) ^ 2)⁻¹ + 1)) • w₀ := by
      refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hden1 : a ^ 2 + (n : ℝ) ^ 2 ≠ 0 := by positivity
      have hden2 : a ^ 2 * ((n : ℝ) ^ 2)⁻¹ + 1 ≠ 0 := by positivity
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n), hw₀, mul_one, smul_smul]
      congr 1
      field_simp [hn0, hden1, hden2]
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    have hcoeff : Tendsto (fun n : ℕ =>
        (2 * a * (n : ℝ)⁻¹) / (a ^ 2 * ((n : ℝ) ^ 2)⁻¹ + 1)) atTop (𝓝 0) := by
      have hval : (2 * a * 0) / (a ^ 2 * 0 + 1) = 0 := by norm_num
      rw [← hval]
      exact ((tendsto_const_nhds (x := 2 * a)).mul hinv).div
        ((tendsto_const_nhds (x := a ^ 2)).mul hinv2 |>.add
        (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)
    simpa only [zero_smul] using hcoeff.smul (tendsto_const_nhds (x := w₀))
  have hlim : a • ((-1 : ℝ) • e₁ + 0) = -a • e₁ := by
    rw [add_zero, smul_smul, mul_neg_one, neg_smul]
  rw [← hlim]
  exact (tendsto_const_nhds (x := a)).smul
    ((hc1.smul (tendsto_const_nhds (x := e₁))).add hterm2)

/-- A real multivariate polynomial on `EuclideanSpace ℝ (Fin d)` (`d ≥ 2`) vanishing on a
nonempty open neighborhood of a point on the sphere `Metric.sphere 0 a` (`a > 0`) vanishes on
the entire sphere. -/
theorem evalEuclidPoly_eq_zero_on_sphere_of_nhds {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V)
    (hne : (V ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) a).Nonempty)
    {P : MvPolynomial (Fin d) ℝ}
    (hP : ∀ x ∈ V ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) a, evalEuclidPoly P x = 0)
    (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = a) :
    evalEuclidPoly P x = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  obtain ⟨x₀, hx₀V, hx₀S⟩ := hne
  rw [mem_sphere_zero_iff_norm] at hx₀S
  set e₁ : EuclideanSpace ℝ (Fin (m + 2)) := a⁻¹ • x₀
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), hx₀S, inv_mul_cancel₀ ha.ne']
  have he₁_ne : e₁ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at he₁_norm; exact zero_ne_one he₁_norm
  have hae₁ : a • e₁ = x₀ := by
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hstereo0 : stereoMap a e₁ 0 = x₀ := by
    simp [stereoMap, div_self (pow_ne_zero 2 ha.ne'), hae₁]
  have hfin : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = (m + 1) + 1) :=
    ⟨by simp⟩
  let b : OrthonormalBasis (Fin (m + 1)) ℝ (ℝ ∙ e₁)ᗮ :=
    OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin (m + 2))) (m + 1) he₁_ne
  let φ : EuclideanSpace ℝ (Fin (m + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 2)) :=
    (ℝ ∙ e₁)ᗮ.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  have hφ_orth : ∀ z : EuclideanSpace ℝ (Fin (m + 1)), ⟪φ z, e₁⟫ = 0 := fun z =>
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b.repr.symm z).2
  have hφ_coord : ∀ (z : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin (m + 2)),
      (φ z) i = ∑ j : Fin (m + 1), z j * (φ (EuclideanSpace.basisFun (Fin (m + 1)) ℝ j)) i := by
    intro z i
    have hz : z = ∑ j : Fin (m + 1), z j • EuclideanSpace.basisFun (Fin (m + 1)) ℝ j := by
      simpa using ((EuclideanSpace.basisFun (Fin (m + 1)) ℝ).sum_repr z).symm
    conv_lhs => rw [hz]
    rw [map_sum]
    simp [Finset.sum_apply, map_smul]
  let normSqPoly : MvPolynomial (Fin (m + 1)) ℝ :=
    ∑ j : Fin (m + 1), MvPolynomial.X j ^ 2
  let denomPoly : MvPolynomial (Fin (m + 1)) ℝ :=
    MvPolynomial.C (a ^ 2) + normSqPoly
  let coordPoly (i : Fin (m + 2)) : MvPolynomial (Fin (m + 1)) ℝ :=
    MvPolynomial.C (a * e₁ i) * (MvPolynomial.C (a ^ 2) - normSqPoly) +
      MvPolynomial.C (2 * a ^ 2) *
        ∑ j : Fin (m + 1), MvPolynomial.C ((φ (EuclideanSpace.basisFun (Fin (m + 1)) ℝ j)) i) *
          MvPolynomial.X j
  let clearedPoly : MvPolynomial (Fin (m + 1)) ℝ :=
    ∑ μ ∈ P.support, MvPolynomial.C (P.coeff μ) * denomPoly ^ (P.totalDegree - μ.degree) *
      ∏ i ∈ μ.support, coordPoly i ^ μ i
  have hcleared_eval : ∀ y : Fin (m + 1) → ℝ,
      MvPolynomial.eval y clearedPoly =
        (a ^ 2 + ∑ j : Fin (m + 1), y j ^ 2) ^ P.totalDegree *
          evalEuclidPoly P (stereoMap a e₁ (φ (WithLp.toLp 2 y))) := by
    intro y
    set z : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 y
    set D : ℝ := a ^ 2 + ∑ j : Fin (m + 1), y j ^ 2
    have hD_pos : 0 < D := by positivity
    have hnorm_sq : ‖φ z‖ ^ 2 = ∑ j : Fin (m + 1), y j ^ 2 := by
      rw [φ.norm_map, EuclideanSpace.real_norm_sq_eq]
    have hcoord_eval (i : Fin (m + 2)) :
        MvPolynomial.eval y (coordPoly i) = D * (stereoMap a e₁ (φ z)) i := by
      have hsum : MvPolynomial.eval y normSqPoly = ∑ j : Fin (m + 1), y j ^ 2 := by
        simp [normSqPoly]
      have hlin : MvPolynomial.eval y (∑ j : Fin (m + 1),
          MvPolynomial.C ((φ (EuclideanSpace.basisFun (Fin (m + 1)) ℝ j)) i) *
            MvPolynomial.X j) = (φ z) i := by
        rw [hφ_coord z i, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [z, mul_comm]
      have hden_eq : a ^ 2 + ‖φ z‖ ^ 2 = D := by rw [hnorm_sq]
      simp only [coordPoly, map_add, map_mul, map_sub, MvPolynomial.eval_C, hsum, hlin,
        stereoMap, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hnorm_sq]
      change a * e₁ i * (a ^ 2 - ∑ j, y j ^ 2) + 2 * a ^ 2 * (φ z) i =
        D * (a * ((a ^ 2 - ∑ j, y j ^ 2) / D * e₁ i + 2 * a / D * (φ z) i))
      field_simp [hD_pos.ne']
    have hdenom_eval : MvPolynomial.eval y denomPoly = D := by
      simp [denomPoly, normSqPoly, D]
    rw [evalEuclidPoly_def]
    conv_rhs => rw [MvPolynomial.eval_eq]
    rw [Finset.mul_sum]
    simp only [clearedPoly, map_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hdeg_le : μ.degree ≤ P.totalDegree := MvPolynomial.le_totalDegree hμ
    have hdeg_sum : μ.degree = ∑ i ∈ μ.support, μ i := rfl
    simp only [map_mul, map_pow, map_prod, MvPolynomial.eval_C, hdenom_eval, hcoord_eval, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hdeg_sum]
    calc
      P.coeff μ * D ^ (P.totalDegree - μ.degree) *
          (D ^ μ.degree * ∏ i ∈ μ.support, (stereoMap a e₁ (φ z)) i ^ μ i)
        = P.coeff μ * (D ^ (P.totalDegree - μ.degree) * D ^ μ.degree) *
            ∏ i ∈ μ.support, (stereoMap a e₁ (φ z)) i ^ μ i := by ring
      _ = D ^ P.totalDegree *
            (P.coeff μ * ∏ i ∈ μ.support, (stereoMap a e₁ (φ z)).ofLp i ^ μ i) := by
          rw [← pow_add, Nat.sub_add_cancel hdeg_le]
          ring
  have hW_open : IsOpen ((fun y : Fin (m + 1) → ℝ =>
      stereoMap a e₁ (φ (WithLp.toLp 2 y))) ⁻¹' V) :=
    hV.preimage ((continuous_stereoMap ha e₁).comp
      (φ.continuous.comp (PiLp.continuous_toLp 2 _)))
  have h0_mem : (0 : Fin (m + 1) → ℝ) ∈
      (fun y : Fin (m + 1) → ℝ => stereoMap a e₁ (φ (WithLp.toLp 2 y))) ⁻¹' V := by
    have htoLp0 : (WithLp.toLp 2 (0 : Fin (m + 1) → ℝ) : EuclideanSpace ℝ (Fin (m + 1))) = 0 := by
      ext j; simp
    simpa [htoLp0, hstereo0] using hx₀V
  have hcleared_zero : clearedPoly = 0 := by
    refine mvPolynomial_eq_of_eqOn_open hW_open ⟨0, h0_mem⟩ fun y hy => ?_
    rw [hcleared_eval y, map_zero, mul_eq_zero]
    right
    exact hP _ ⟨hy, stereoMap_mem_sphere ha he₁_norm (hφ_orth _)⟩
  have hstereo_orth_zero : ∀ u ∈ (ℝ ∙ e₁)ᗮ, evalEuclidPoly P (stereoMap a e₁ u) = 0 := by
    intro u hu
    let z := b.repr ⟨u, hu⟩
    have hφz : φ z = u := by
      change ((b.repr.symm (b.repr ⟨u, hu⟩) : (ℝ ∙ e₁)ᗮ) : EuclideanSpace ℝ (Fin (m + 2))) = u
      simp
    have hy := hcleared_eval z.ofLp
    rw [hcleared_zero, map_zero, WithLp.toLp_ofLp, hφz] at hy
    have hD_ne : (a ^ 2 + ∑ j : Fin (m + 1), z.ofLp j ^ 2) ^ P.totalDegree ≠ 0 := by positivity
    exact (mul_eq_zero.mp hy.symm).resolve_left hD_ne
  by_cases hanti : x = -a • e₁
  · subst hanti
    let j₀ : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
    let w₀ : EuclideanSpace ℝ (Fin (m + 2)) := φ (EuclideanSpace.basisFun (Fin (m + 1)) ℝ j₀)
    have hw₀_mem : w₀ ∈ (ℝ ∙ e₁)ᗮ := (b.repr.symm _).2
    have hw₀_norm : ‖w₀‖ = 1 := by
      rw [φ.norm_map, norm_basisFun_fin]
    have hlim_val : Tendsto (fun n : ℕ => evalEuclidPoly P (stereoMap a e₁ ((n : ℝ) • w₀)))
        atTop (𝓝 (evalEuclidPoly P (-a • e₁))) :=
      ((continuous_evalEuclidPoly P).tendsto (-a • e₁)).comp (tendsto_stereoMap_atTop ha hw₀_norm)
    have hconst_val : (fun n : ℕ => evalEuclidPoly P (stereoMap a e₁ ((n : ℝ) • w₀))) =
        fun _ => 0 := by
      funext n
      exact hstereo_orth_zero ((n : ℝ) • w₀) (Submodule.smul_mem _ _ hw₀_mem)
    rw [hconst_val] at hlim_val
    exact tendsto_nhds_unique hlim_val tendsto_const_nhds
  · obtain ⟨u, hu_orth, rfl⟩ := stereoMap_surj_of_ne ha he₁_norm hx hanti
    exact hstereo_orth_zero u (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hu_orth)

end Rigidity

/-! ### 3. Kozlov's Polynomial Continuation Lemma and Global Free-Flight Extension -/

section KozlovContinuation

/-- A function `f(q, p)` satisfies the free-flight equation on `U` if `f(q + t • p, p) = f(q, p)`
whenever `q ∈ U` and the closed segment `{q + (s * t) • p | s ∈ [0, 1]}` lies in `U`. -/
@[expose]
def SatisfiesFreeFlightOn {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ q ∈ U, ∀ p : EuclideanSpace ℝ (Fin d), ∀ t : ℝ,
    (∀ s ∈ Set.Icc (0 : ℝ) 1, q + (s * t) • p ∈ U) → f (q + t • p) p = f q p

/-- Definitional unfolding of `SatisfiesFreeFlightOn`. -/
theorem satisfiesFreeFlightOn_def {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesFreeFlightOn U f ↔
      ∀ q ∈ U, ∀ p : EuclideanSpace ℝ (Fin d), ∀ t : ℝ,
        (∀ s ∈ Set.Icc (0 : ℝ) 1, q + (s * t) • p ∈ U) → f (q + t • p) p = f q p :=
  Iff.rfl

/-- Characterization of `SatisfiesFreeFlightOn` by invariance along segments contained in `U`. -/
theorem satisfiesFreeFlightOn_iff {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesFreeFlightOn U f ↔
      ∀ q ∈ U, ∀ p : EuclideanSpace ℝ (Fin d), ∀ t : ℝ,
        (∀ s ∈ Set.Icc (0 : ℝ) 1, q + (s * t) • p ∈ U) → f (q + t • p) p = f q p :=
  Iff.rfl

private lemma totalDegree_aeval_le_of_le_one {σ τ : Type*} (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial σ ℝ) :
    (MvPolynomial.aeval f P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum P.support _).trans (Finset.sup_le fun m hm => ?_)
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add, Finsupp.prod, map_prod]
  refine (MvPolynomial.totalDegree_finsetProd m.support _).trans ?_
  calc
    ∑ i ∈ m.support, (MvPolynomial.aeval f (MvPolynomial.X i ^ m i)).totalDegree
      = ∑ i ∈ m.support, (f i ^ m i).totalDegree := by simp
    _ ≤ ∑ i ∈ m.support, m i * (f i).totalDegree :=
        Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_pow _ _
    _ ≤ ∑ i ∈ m.support, m i * 1 :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left (m i) (hf i)
    _ ≤ P.totalDegree := by
        simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hm

private noncomputable def evalLeftPoly {d : ℕ} (P : MvPolynomial (Fin d ⊕ Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.eval₂ MvPolynomial.C
    (Sum.elim (fun i => MvPolynomial.C (q i)) MvPolynomial.X) P

private lemma evalEuclidPoly_evalLeftPoly {d : ℕ} (P : MvPolynomial (Fin d ⊕ Fin d) ℝ)
    (q p : EuclideanSpace ℝ (Fin d)) :
    evalEuclidPoly (evalLeftPoly P q) p = evalJointEuclidPoly P q p := by
  dsimp [evalLeftPoly]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P₁ P₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X P₁ s h₁ =>
    cases s with
    | inl i => simp [h₁]
    | inr i => simp [h₁]

private lemma kozlov_local_ball {d : ℕ} {U B : Set (EuclideanSpace ℝ (Fin d))}
    (hB_open : IsOpen B) (hB_conv : Convex ℝ B) (hB_ne : B.Nonempty) (hBU : B ⊆ U)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_poly : IsPolyInMomentum U f) (hf_ff : SatisfiesFreeFlightOn U f) :
    ∃ P : MvPolynomial (Fin d ⊕ Fin d) ℝ, ∀ q ∈ B, ∀ p, f q p = evalJointEuclidPoly P q p := by
  classical
  obtain ⟨r, P_mom, hdeg, heval⟩ := hf_poly
  obtain ⟨x₀, hx₀⟩ := hB_ne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hB_open x₀ hx₀
  let side : Fin d → Set ℝ := fun i => Set.Ioo (x₀ i - ε / (d + 1 : ℝ)) (x₀ i + ε / (d + 1 : ℝ))
  have hside_inf : ∀ i, (side i).Infinite := fun i => by
    have hpos : (0 : ℝ) < ε / (d + 1 : ℝ) := by positivity
    exact Set.Ioo_infinite (by linarith)
  have hside_sub : ∀ y : Fin d → ℝ, (∀ i, y i ∈ side i) → WithLp.toLp 2 y ∈ B := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hdecomp : WithLp.toLp 2 y - x₀ =
        ∑ i : Fin d, (y i - x₀ i) • EuclideanSpace.basisFun (Fin d) ℝ i := by
      have h1 := ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (WithLp.toLp 2 y - x₀)).symm
      simpa using h1
    rw [hdecomp]
    calc
      ‖∑ i : Fin d, (y i - x₀ i) • EuclideanSpace.basisFun (Fin d) ℝ i‖
        ≤ ∑ i : Fin d, ‖(y i - x₀ i) • EuclideanSpace.basisFun (Fin d) ℝ i‖ :=
          norm_sum_le _ _
      _ = ∑ i : Fin d, |y i - x₀ i| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, Real.norm_eq_abs, norm_basisFun_fin, mul_one]
      _ ≤ ∑ _i : Fin d, ε / (d + 1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hyi := hy i
          dsimp [side] at hyi
          exact le_of_lt (abs_lt.mpr ⟨by linarith [hyi.1], by linarith [hyi.2]⟩)
      _ = (d : ℝ) * (ε / (d + 1 : ℝ)) := by simp
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          linarith
  obtain ⟨T, hT_sub, hT_zero⟩ :=
    TauCeti.exists_finset_eq_zero_iff_forall_eval_eq_zero_of_totalDegree_le r side hside_inf
  let V := MvPolynomial.restrictTotalDegree (Fin d) ℝ r
  let ev : V →ₗ[ℝ] (T → ℝ) :=
    { toFun := fun p v => MvPolynomial.eval v.1 p.1
      map_add' := fun p q => by ext v; simp
      map_smul' := fun c p => by ext v; simp }
  have hev_ker : LinearMap.ker ev = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro p hp
    rw [LinearMap.mem_ker] at hp
    ext1
    exact (hT_zero p.1 ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp p.2)).mpr
      fun v hv => congr_fun hp ⟨v, hv⟩
  obtain ⟨π, hπ⟩ := ev.exists_leftInverse_of_injective hev_ker
  let Φ : T → MvPolynomial (Fin d) ℝ := fun v => (π (Pi.single v 1)).1
  have hinterp : ∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ r →
      p = ∑ v : T, MvPolynomial.eval v.1 p • Φ v := by
    intro p hp
    let w : T → ℝ := fun v => MvPolynomial.eval v.1 p
    have hw : w = ∑ v : T, w v • Pi.single v (1 : ℝ) := by
      ext u
      simp [Finset.sum_apply, Pi.single_apply]
    have hπw : π w = ⟨p, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hp⟩ := by
      simpa [w, ev] using
        LinearMap.congr_fun hπ ⟨p, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hp⟩
    have hcoe : (π w).1 = p := congrArg Subtype.val hπw
    conv_lhs => rw [← hcoe, hw, map_sum]
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_smul, Φ]
    rfl
  let pt : T → EuclideanSpace ℝ (Fin d) := fun v => WithLp.toLp 2 v.1
  have hpt_mem : ∀ v : T, pt v ∈ B := fun v =>
    hside_sub v.1 (fun i => hT_sub v.2 i trivial)
  have hff_symm : ∀ x ∈ B, ∀ y ∈ B, f x (y - x) = f y (y - x) := by
    intro x hx y hy
    have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, x + (s * 1) • (y - x) ∈ U := by
      intro s hs
      apply hBU
      simpa [mul_one] using hB_conv.add_smul_sub_mem hx hy hs
    simpa using (hf_ff x (hBU hx) (y - x) 1 hseg).symm
  let G : MvPolynomial (Fin d ⊕ Fin d) ℝ :=
    ∑ u : T, ∑ v : T, MvPolynomial.C (f (pt u) (pt v - pt u)) *
      MvPolynomial.rename Sum.inl (Φ u) * MvPolynomial.rename Sum.inr (Φ v)
  have hG_eval : ∀ x ∈ B, ∀ y ∈ B, f x (y - x) = evalJointEuclidPoly G x y := by
    intro x hx y hy
    let Ax : MvPolynomial (Fin d) ℝ :=
      MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.C (x i)) (P_mom x)
    have hAx_deg : Ax.totalDegree ≤ r := by
      refine (totalDegree_aeval_le_of_le_one _ (fun i => ?_) _).trans (hdeg x (hBU hx))
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_X i).le
      · simp
    have hAx_eval : ∀ z : EuclideanSpace ℝ (Fin d), evalEuclidPoly Ax z = f x (z - x) := by
      intro z
      rw [heval x (hBU hx), evalEuclidPoly_def, evalEuclidPoly_def]
      dsimp [Ax]
      rw [eval_aeval_real]
      exact congrArg (fun g => MvPolynomial.eval g (P_mom x)) (funext fun i => by simp)
    have hBy_eval : ∀ v : T, ∃ By : MvPolynomial (Fin d) ℝ,
        By.totalDegree ≤ r ∧ ∀ z : EuclideanSpace ℝ (Fin d),
          evalEuclidPoly By z = f (pt v) (pt v - z) := by
      intro v
      let By := MvPolynomial.aeval (fun i => MvPolynomial.C (pt v i) - MvPolynomial.X i)
        (P_mom (pt v))
      refine ⟨By, ?_, ?_⟩
      · refine (totalDegree_aeval_le_of_le_one _ (fun i => ?_) _).trans
          (hdeg (pt v) (hBU (hpt_mem v)))
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · simp
        · exact (MvPolynomial.totalDegree_X i).le
      · intro z
        rw [heval (pt v) (hBU (hpt_mem v)), evalEuclidPoly_def, evalEuclidPoly_def]
        dsimp [By]
        rw [eval_aeval_real]
        exact congrArg (fun g => MvPolynomial.eval g (P_mom (pt v))) (funext fun i => by simp)
    have h1 : f x (y - x) = ∑ v : T, f x (pt v - x) * evalEuclidPoly (Φ v) y := by
      rw [← hAx_eval y]
      conv_lhs => rw [hinterp Ax hAx_deg]
      simp only [evalEuclidPoly_def, map_sum, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.eval_C]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hv_eq : MvPolynomial.eval v.1 Ax = f x (pt v - x) := by
        simpa [evalEuclidPoly_def, pt] using hAx_eval (pt v)
      rw [hv_eq]
    have h2 : ∀ v : T, f x (pt v - x) =
        ∑ u : T, f (pt u) (pt v - pt u) * evalEuclidPoly (Φ u) x := by
      intro v
      obtain ⟨By, hBy_deg, hBy_ev⟩ := hBy_eval v
      rw [hff_symm x hx (pt v) (hpt_mem v), ← hBy_ev x]
      conv_lhs => rw [hinterp By hBy_deg]
      simp only [evalEuclidPoly_def, map_sum, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.eval_C]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hu_eq : MvPolynomial.eval u.1 By = f (pt u) (pt v - pt u) := by
        rw [hff_symm (pt u) (hpt_mem u) (pt v) (hpt_mem v)]
        simpa [evalEuclidPoly_def, pt] using hBy_ev (pt u)
      rw [hu_eq]
    rw [h1]
    simp only [h2, Finset.sum_mul, G, evalJointEuclidPoly_def, map_sum, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_rename, evalEuclidPoly_def]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun u _ => ?_)
    refine Finset.sum_congr rfl fun v _ => ?_
    have hinl : (Sum.elim x.ofLp y.ofLp ∘ Sum.inl) = x.ofLp := by funext i; rfl
    have hinr : (Sum.elim x.ofLp y.ofLp ∘ Sum.inr) = y.ofLp := by funext i; rfl
    rw [hinl, hinr, mul_assoc]
  let P : MvPolynomial (Fin d ⊕ Fin d) ℝ :=
    MvPolynomial.aeval (Sum.elim (fun i => MvPolynomial.X (.inl i))
      (fun i => MvPolynomial.X (.inl i) + MvPolynomial.X (.inr i))) G
  have hP_eval : ∀ q p : EuclideanSpace ℝ (Fin d),
      evalJointEuclidPoly P q p = evalJointEuclidPoly G q (q + p) := by
    intro q p
    dsimp [P, evalJointEuclidPoly]
    rw [eval_aeval_real]
    refine congrArg (fun g => MvPolynomial.eval g G) (funext fun s => ?_)
    cases s <;> simp
  refine ⟨P, fun q hq p => ?_⟩
  let Wq : Set (EuclideanSpace ℝ (Fin d)) := {p' | q + p' ∈ B}
  have hWq_open : IsOpen Wq := hB_open.preimage (continuous_const.add continuous_id)
  have hWq_ne : Wq.Nonempty := ⟨0, by simpa [Wq] using hq⟩
  have hPq_eq : P_mom q = evalLeftPoly P q := by
    refine evalEuclidPoly_eq_of_eqOn_open hWq_open hWq_ne fun p' hp' => ?_
    rw [← heval q (hBU hq) p', evalEuclidPoly_evalLeftPoly, hP_eval]
    have hqp : q + p' - q = p' := add_sub_cancel_left q p'
    simpa [hqp] using hG_eval q hq (q + p') hp'
  rw [heval q (hBU hq) p, hPq_eq, evalEuclidPoly_evalLeftPoly]

/-- **Kozlov's polynomial continuation lemma**: if `U ⊆ EuclideanSpace ℝ (Fin d)` is open and
`f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ` is polynomial in momentum with
uniformly bounded degree on `U` and satisfies the free-flight equation along segments in `U`,
then on every connected component `connectedComponentIn U q₀` (`q₀ ∈ U`), `f` agrees with a
unique joint polynomial in `(q, p)`. -/
theorem kozlov_polynomial_continuation {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_poly : IsPolyInMomentum U f) (hf_ff : SatisfiesFreeFlightOn U f)
    {q₀ : EuclideanSpace ℝ (Fin d)} (hq₀ : q₀ ∈ U) :
    ∃! P : MvPolynomial (Fin d ⊕ Fin d) ℝ,
      ∀ q ∈ connectedComponentIn U q₀, ∀ p, f q p = evalJointEuclidPoly P q p := by
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hU q₀ hq₀
  have hball₀_conn : IsConnected (Metric.ball q₀ r₀) :=
    (convex_ball q₀ r₀).isConnected (Metric.nonempty_ball.mpr hr₀)
  have hball₀_sub_comp : Metric.ball q₀ r₀ ⊆ connectedComponentIn U q₀ :=
    hball₀_conn.isPreconnected.subset_connectedComponentIn (Metric.mem_ball_self hr₀) hball₀
  obtain ⟨P, hP_ball₀⟩ := kozlov_local_ball Metric.isOpen_ball (convex_ball q₀ r₀)
    (Metric.nonempty_ball.mpr hr₀) hball₀ hf_poly hf_ff
  let E : Set (EuclideanSpace ℝ (Fin d)) :=
    {q ∈ U | ∀ p : EuclideanSpace ℝ (Fin d), f q p = evalJointEuclidPoly P q p}
  let W : Set (EuclideanSpace ℝ (Fin d)) := interior E
  have hW_sub_U : W ⊆ U := interior_subset.trans (fun _ h => h.1)
  have hq₀W : q₀ ∈ W := by
    refine mem_interior.mpr ⟨Metric.ball q₀ r₀, fun q hq => ⟨hball₀ hq, hP_ball₀ q hq⟩,
      Metric.isOpen_ball, Metric.mem_ball_self hr₀⟩
  have hW_clos : U ∩ closure W ⊆ W := by
    rintro x ⟨hxU, hx_clos⟩
    obtain ⟨rx, hrx, hballx⟩ := Metric.isOpen_iff.mp hU x hxU
    obtain ⟨Px, hPx_ball⟩ := kozlov_local_ball Metric.isOpen_ball (convex_ball x rx)
      (Metric.nonempty_ball.mpr hrx) hballx hf_poly hf_ff
    obtain ⟨y, hy_ball, hyW⟩ :=
      mem_closure_iff.mp hx_clos (Metric.ball x rx) Metric.isOpen_ball (Metric.mem_ball_self hrx)
    obtain ⟨Sy, hSy_sub, hSy_open, hy_Sy⟩ := mem_interior.mp hyW
    have hPx_eq : Px = P := by
      refine evalJointEuclidPoly_eq_of_eqOn_open (Metric.isOpen_ball.inter hSy_open)
        isOpen_univ ⟨y, hy_ball, hy_Sy⟩ ⟨0, trivial⟩ fun q hq p _ => ?_
      rw [← hPx_ball q hq.1 p, (hSy_sub hq.2).2 p]
    refine mem_interior.mpr ⟨Metric.ball x rx, fun q hq => ⟨hballx hq, ?_⟩,
      Metric.isOpen_ball, Metric.mem_ball_self hrx⟩
    rw [← hPx_eq]
    exact hPx_ball q hq
  let S : Set U := Subtype.val ⁻¹' W
  have hS_clopen : IsClopen S := by
    refine ⟨?_, isOpen_interior.preimage continuous_subtype_val⟩
    have hW_eq : W = U ∩ closure W :=
      Set.Subset.antisymm (fun q hq => ⟨hW_sub_U hq, subset_closure hq⟩) hW_clos
    have hS_eq : S = Subtype.val ⁻¹' closure W := by
      ext ⟨q, hqU⟩
      change q ∈ W ↔ q ∈ closure W
      conv_lhs => rw [hW_eq]
      exact ⟨fun h => h.2, fun h => ⟨hqU, h⟩⟩
    rw [hS_eq]
    exact isClosed_closure.preimage continuous_subtype_val
  have hcomp_sub : connectedComponentIn U q₀ ⊆ W := by
    rw [connectedComponentIn_eq_image hq₀]
    rintro _ ⟨⟨q, hqU⟩, hq_comp, rfl⟩
    exact hS_clopen.connectedComponent_subset (x := ⟨q₀, hq₀⟩) hq₀W hq_comp
  refine ⟨P, fun q hq p => (interior_subset (hcomp_sub hq)).2 p, fun Q hQ => ?_⟩
  refine evalJointEuclidPoly_eq_of_eqOn_open (U := Metric.ball q₀ r₀) (V := Set.univ)
    Metric.isOpen_ball isOpen_univ (Metric.nonempty_ball.mpr hr₀) ⟨0, trivial⟩ fun q hq p _ => ?_
  rw [← hP_ball₀ q hq p, ← hQ q (hball₀_sub_comp hq) p]

/-- Variant of Kozlov's polynomial continuation lemma for a connected component `U₀` specified as
a nonempty connected subset of `U` whose subtype preimage in `U` is clopen. -/
theorem kozlov_polynomial_continuation_of_isClopen {d : ℕ}
    {U U₀ : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hU₀_conn : IsConnected U₀) (hU₀_sub : U₀ ⊆ U)
    (hU₀_clopen : IsClopen {x : U | (x : EuclideanSpace ℝ (Fin d)) ∈ U₀})
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_poly : IsPolyInMomentum U f) (hf_ff : SatisfiesFreeFlightOn U f) :
    ∃! P : MvPolynomial (Fin d ⊕ Fin d) ℝ,
      ∀ q ∈ U₀, ∀ p, f q p = evalJointEuclidPoly P q p := by
  obtain ⟨q₀, hq₀₀⟩ := hU₀_conn.nonempty
  have hq₀ : q₀ ∈ U := hU₀_sub hq₀₀
  have hU₀_eq : U₀ = connectedComponentIn U q₀ := by
    apply Set.Subset.antisymm
    · exact hU₀_conn.isPreconnected.subset_connectedComponentIn hq₀₀ hU₀_sub
    · rw [connectedComponentIn_eq_image hq₀]
      rintro _ ⟨⟨q, hqU⟩, hq_comp, rfl⟩
      exact hU₀_clopen.connectedComponent_subset (x := ⟨q₀, hq₀⟩) hq₀₀ hq_comp
  rw [hU₀_eq]
  exact kozlov_polynomial_continuation hU hf_poly hf_ff hq₀

/-- Variant of Kozlov's polynomial continuation lemma when the open domain `U` is itself
connected. -/
theorem kozlov_polynomial_continuation_of_isConnected {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hU_conn : IsConnected U)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_poly : IsPolyInMomentum U f) (hf_ff : SatisfiesFreeFlightOn U f) :
    ∃! P : MvPolynomial (Fin d ⊕ Fin d) ℝ,
      ∀ q ∈ U, ∀ p, f q p = evalJointEuclidPoly P q p := by
  have huniv : {x : U | (x : EuclideanSpace ℝ (Fin d)) ∈ U} = Set.univ := by
    ext x; simp
  exact kozlov_polynomial_continuation_of_isClopen hU hU_conn Subset.rfl
    (huniv ▸ isClopen_univ) hf_poly hf_ff

/-- If a joint polynomial `P` agrees with `f` on a nonempty open subset `U₀ ⊆ U` where `f`
satisfies the free-flight equation on `U`, then `P` satisfies the free-flight equation globally
for all `q, p ∈ EuclideanSpace ℝ (Fin d)` and `t ∈ ℝ`. -/
theorem global_free_flight_of_extension {d : ℕ} {U U₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hU₀ : IsOpen U₀) (hne : U₀.Nonempty) (hU₀_sub : U₀ ⊆ U)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_ff : SatisfiesFreeFlightOn U f) {P : MvPolynomial (Fin d ⊕ Fin d) ℝ}
    (hP : ∀ q ∈ U₀, ∀ p, f q p = evalJointEuclidPoly P q p)
    (q p : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    evalJointEuclidPoly P (q + t • p) p = evalJointEuclidPoly P q p := by
  obtain ⟨q₀, hq₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU₀ q₀ hq₀
  let e := finSumFinEquiv (m := d) (n := d)
  let substShift : (Fin d ⊕ Fin d) → MvPolynomial (Fin (d + d + 1)) ℝ :=
    Sum.elim
      (fun i => MvPolynomial.X (Fin.castSucc (e (.inl i))) +
        MvPolynomial.X (Fin.last (d + d)) * MvPolynomial.X (Fin.castSucc (e (.inr i))))
      (fun i => MvPolynomial.X (Fin.castSucc (e (.inr i))))
  let substOrig : (Fin d ⊕ Fin d) → MvPolynomial (Fin (d + d + 1)) ℝ :=
    fun s => MvPolynomial.X (Fin.castSucc (e s))
  let P_shift : MvPolynomial (Fin (d + d + 1)) ℝ := MvPolynomial.aeval substShift P
  let P_orig : MvPolynomial (Fin (d + d + 1)) ℝ := MvPolynomial.aeval substOrig P
  have heval_shift (q' p' : EuclideanSpace ℝ (Fin d)) (t' : ℝ)
      (x : Fin (d + d + 1) → ℝ)
      (hqx : ∀ i, x (Fin.castSucc (e (.inl i))) = q' i)
      (hpx : ∀ i, x (Fin.castSucc (e (.inr i))) = p' i)
      (htx : x (Fin.last (d + d)) = t') :
      MvPolynomial.eval x P_shift = evalJointEuclidPoly P (q' + t' • p') p' := by
    dsimp [P_shift, evalJointEuclidPoly]
    rw [eval_aeval_real]
    refine congrArg (fun g => MvPolynomial.eval g P) (funext fun s => ?_)
    cases s with
    | inl i => simp [substShift, hqx i, hpx i, htx]
    | inr i => simp [substShift, hpx i]
  have heval_orig (q' p' : EuclideanSpace ℝ (Fin d))
      (x : Fin (d + d + 1) → ℝ)
      (hqx : ∀ i, x (Fin.castSucc (e (.inl i))) = q' i)
      (hpx : ∀ i, x (Fin.castSucc (e (.inr i))) = p' i) :
      MvPolynomial.eval x P_orig = evalJointEuclidPoly P q' p' := by
    dsimp [P_orig, evalJointEuclidPoly]
    rw [eval_aeval_real]
    refine congrArg (fun g => MvPolynomial.eval g P) (funext fun s => ?_)
    cases s with
    | inl i => simp [substOrig, hqx i]
    | inr i => simp [substOrig, hpx i]
  let δ : ℝ := r / (2 * (d + 1 : ℝ))
  have hδ : 0 < δ := by positivity
  let a : Fin (d + d + 1) → ℝ := Fin.snoc
    (fun k => Sum.elim (fun i => q₀ i - δ) (fun _ => -δ) (e.symm k)) (-1)
  let b : Fin (d + d + 1) → ℝ := Fin.snoc
    (fun k => Sum.elim (fun i => q₀ i + δ) (fun _ => δ) (e.symm k)) 1
  have hab : ∀ k, a k < b k := by
    intro k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp [a, b]
    · simp only [a, b, Fin.snoc_castSucc]
      rcases e.symm j with i | i <;> simp <;> linarith
  have hnorm_bound : ∀ v : EuclideanSpace ℝ (Fin d), (∀ i, |v i| < δ) → ‖v‖ < r / 2 := by
    intro v hv
    have hdecomp : v = ∑ i : Fin d, v i • EuclideanSpace.basisFun (Fin d) ℝ i := by
      simpa using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
    rw [hdecomp]
    calc
      ‖∑ i : Fin d, v i • EuclideanSpace.basisFun (Fin d) ℝ i‖
        ≤ ∑ i : Fin d, ‖v i • EuclideanSpace.basisFun (Fin d) ℝ i‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, |v i| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, Real.norm_eq_abs, norm_basisFun_fin, mul_one]
      _ ≤ ∑ _i : Fin d, δ := Finset.sum_le_sum fun i _ => (hv i).le
      _ = (d : ℝ) * δ := by simp
      _ < r / 2 := by
          dsimp [δ]
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith
  have hpoly_eq : P_shift = P_orig := by
    rw [← sub_eq_zero]
    refine mvPolynomial_eq_zero_of_eqOn_box hab fun x hx => ?_
    let q' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => x (Fin.castSucc (e (.inl i))))
    let p' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => x (Fin.castSucc (e (.inr i))))
    let t' : ℝ := x (Fin.last (d + d))
    have hq'_lt : ∀ i, |(q' - q₀) i| < δ := by
      intro i
      have hxi := hx (Fin.castSucc (e (.inl i)))
      simp only [a, b, Fin.snoc_castSucc, Equiv.symm_apply_apply, Sum.elim_inl,
        Set.mem_Ioo] at hxi
      rw [PiLp.sub_apply, abs_lt]
      exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    have hp'_lt : ∀ i, |p' i| < δ := by
      intro i
      have hxi := hx (Fin.castSucc (e (.inr i)))
      simp only [a, b, Fin.snoc_castSucc, Equiv.symm_apply_apply, Sum.elim_inr,
        Set.mem_Ioo] at hxi
      rw [abs_lt]
      exact hxi
    have ht'_abs : |t'| ≤ 1 := by
      have hxt := hx (Fin.last (d + d))
      simp only [a, b, Fin.snoc_last, Set.mem_Ioo] at hxt
      exact (abs_lt.mpr hxt).le
    have hq'_ball : q' ∈ Metric.ball q₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith [hnorm_bound (q' - q₀) hq'_lt]
    have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, q' + (s * t') • p' ∈ Metric.ball q₀ r := by
      intro s hs
      rw [Metric.mem_ball, dist_eq_norm]
      have hst : |s * t'| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hs.1]
        calc
          s * |t'| ≤ 1 * 1 := mul_le_mul hs.2 ht'_abs (abs_nonneg t') zero_le_one
          _ = 1 := one_mul 1
      calc
        ‖q' + (s * t') • p' - q₀‖ = ‖(q' - q₀) + (s * t') • p'‖ := by abel_nf
        _ ≤ ‖q' - q₀‖ + ‖(s * t') • p'‖ := norm_add_le _ _
        _ = ‖q' - q₀‖ + |s * t'| * ‖p'‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖q' - q₀‖ + 1 * ‖p'‖ := by gcongr
        _ < r / 2 + 1 * (r / 2) := by
            linarith [hnorm_bound (q' - q₀) hq'_lt, hnorm_bound p' hp'_lt]
        _ = r := by ring
    have hq'tp'_ball : q' + t' • p' ∈ Metric.ball q₀ r := by
      simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
    rw [map_sub, heval_shift q' p' t' x (fun _ => rfl) (fun _ => rfl) rfl,
      heval_orig q' p' x (fun _ => rfl) (fun _ => rfl),
      ← hP (q' + t' • p') (hball hq'tp'_ball) p',
      ← hP q' (hball hq'_ball) p',
      hf_ff q' (hU₀_sub (hball hq'_ball)) p' t' (fun s hs => hU₀_sub (hball (hseg s hs))),
      sub_self]
  let x : Fin (d + d + 1) → ℝ := Fin.snoc
    (fun k => Sum.elim q.ofLp p.ofLp (e.symm k)) t
  have hqx : ∀ i, x (Fin.castSucc (e (.inl i))) = q i := by
    intro i; simp [x]
  have hpx : ∀ i, x (Fin.castSucc (e (.inr i))) = p i := by
    intro i; simp [x]
  have htx : x (Fin.last (d + d)) = t := by
    simp [x]
  rw [← heval_shift q p t x hqx hpx htx, ← heval_orig q p x hqx hpx, hpoly_eq]

/-- Specialization of `global_free_flight_of_extension` to a connected component
`connectedComponentIn U q₀` (`q₀ ∈ U`) of an open set `U`. -/
theorem global_free_flight_of_connectedComponentIn {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_ff : SatisfiesFreeFlightOn U f) {q₀ : EuclideanSpace ℝ (Fin d)} (hq₀ : q₀ ∈ U)
    {P : MvPolynomial (Fin d ⊕ Fin d) ℝ}
    (hP : ∀ q ∈ connectedComponentIn U q₀, ∀ p, f q p = evalJointEuclidPoly P q p)
    (q p : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    evalJointEuclidPoly P (q + t • p) p = evalJointEuclidPoly P q p :=
  global_free_flight_of_extension hU.connectedComponentIn ⟨q₀, mem_connectedComponentIn hq₀⟩
    (connectedComponentIn_subset U q₀) hf_ff hP q p t

end KozlovContinuation

end Papers.arxiv_2608_29694
