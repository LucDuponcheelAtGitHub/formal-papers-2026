module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Bagnasacco, Daniel Burgarth,
   Vittorio Giovannetti, Kazuya Yuasa, "Fer expansion of driven spins: closed-form recursion and
   no-go theorems for termination", arXiv:2610.27979 (v2), https://arxiv.org/abs/2610.27979.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Geometry.Lie.Adjoint.OperatorExponential

/-!
# Euclidean $\mathbb{R}^3$ Vector Algebra and $\mathfrak{su}(2)$ Representations

This module develops the $\mathbb{R}^3$ vector algebra and $\mathfrak{su}(2)$ Lie-algebra
representation theory used in the closed-form resummation and rigidity analysis of the Fer
expansion for driven spin systems (Sections III–IV and Appendices A–B of Bagnasacco, Burgarth,
Giovannetti, and Yuasa, `arXiv:2610.27979v2`).

## Main declarations

* `Papers.arxiv_2610_27979.cross3`: the Euclidean cross product on `EuclideanSpace ℝ (Fin 3)` as
  a continuous bilinear operator, together with BAC--CAB, Lagrange, collinearity, derivative,
  real-analyticity, and iterated power (`cross3Iter`) identities.
* `Papers.arxiv_2610_27979.IsSu2Representation`: predicate for nontrivial Hermitian realizations
  of the $\mathfrak{su}(2)$ commutation relations $[T_a, T_b] = 2\mathrm{i}\,\varepsilon_{abc} T_c$
  in a complex $*$-algebra, instantiated on the qubit Pauli matrices (`pauliGenerators`) and the
  spin-$1$ angular-momentum matrices (`spinOneGenerators`).
* `Papers.arxiv_2610_27979.su2Comb` and `Papers.arxiv_2610_27979.su2CombL`: the real-linear
  map $\mathbf{x} \mapsto \mathbf{x} \cdot \mathbf{T}$, its commutator bridge (`su2Comb_comm`),
  faithfulness (`su2Comb_injective`), and closed $\mathbb{R}$-linear span (`su2Span`).
* `Papers.arxiv_2610_27979.exp_smul_I_su2Comb_conj_eq_tsum`: the rescaled adjoint conjugation
  series in a complex Banach algebra.
* `Papers.arxiv_2610_27979.exp_I_su2Comb_conj_eq_rodrigues`: the Rodrigues rotation formula
  resumming $\mathrm{e}^{\mathrm{i}\mathbf{y}\cdot\mathbf{T}}(\mathbf{x}\cdot\mathbf{T})
  \mathrm{e}^{-\mathrm{i}\mathbf{y}\cdot\mathbf{T}}$.

## Source correspondence

* Section III, Eqs. (3.1)--(3.4): `IsSu2Representation`, `su2Comb`, `su2Comb_comm`,
  `su2Comb_injective`.
* Section IV, Eq. (4.1) and Eqs. (4.5)--(4.6): `cross3_eq_zero_iff`, `analyticAt_cross3`,
  `analyticOnNhd_inner`, `inner_self_cross3_cross3`.
* Appendix A, Eqs. (A3)--(A7): `exp_smul_I_su2Comb_conj_eq_tsum`.
* Appendix B, Eqs. (B2)--(B4) and Eq. (B8): `cross3Iter_two`, `cross3Iter_three`,
  `cross3Iter_two_mul_add_one`, `cross3Iter_two_mul_add_two`, `exp_I_su2Comb_conj_eq_rodrigues`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_27979

open Matrix
open scoped Topology Nat

/-! ### Euclidean $\mathbb{R}^3$ Cross Product -/

section Cross3

private lemma norm_sq_cross3_aux (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 (crossProduct (WithLp.ofLp x) (WithLp.ofLp y))‖ ^ 2 =
      ‖x‖ ^ 2 * ‖y‖ ^ 2 - (inner ℝ x y) ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, cross_apply, cons_val]
  ring

private lemma norm_cross3_aux (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 (crossProduct (WithLp.ofLp x) (WithLp.ofLp y))‖ ≤ 1 * ‖x‖ * ‖y‖ := by
  have hsq : ‖WithLp.toLp 2 (crossProduct (WithLp.ofLp x) (WithLp.ofLp y))‖ ^ 2 ≤
      (‖x‖ * ‖y‖) ^ 2 := by
    rw [norm_sq_cross3_aux]
    nlinarith [sq_nonneg (inner ℝ x y)]
  have h0 : 0 ≤ ‖WithLp.toLp 2 (crossProduct (WithLp.ofLp x) (WithLp.ofLp y))‖ :=
    norm_nonneg _
  have h1 : 0 ≤ ‖x‖ * ‖y‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hle : ‖WithLp.toLp 2 (crossProduct (WithLp.ofLp x) (WithLp.ofLp y))‖ ≤ ‖x‖ * ‖y‖ := by
    nlinarith
  simpa only [one_mul] using hle

/-- The Euclidean cross product on `EuclideanSpace ℝ (Fin 3)` as a continuous bilinear map. -/
def cross3 :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun x y ↦ WithLp.toLp 2 (crossProduct (WithLp.ofLp x) (WithLp.ofLp y)))
      (fun x₁ x₂ y ↦ by
        ext i
        simp only [WithLp.ofLp_add, Pi.add_apply, map_add, LinearMap.add_apply])
      (fun c x y ↦ by
        ext i
        simp only [WithLp.ofLp_smul, Pi.smul_apply, map_smul, LinearMap.smul_apply])
      (fun x y₁ y₂ ↦ by
        ext i
        simp only [WithLp.ofLp_add, Pi.add_apply, map_add])
      (fun c x y ↦ by
        ext i
        simp only [WithLp.ofLp_smul, Pi.smul_apply, map_smul]))
    1 (fun x y ↦ by simpa only [LinearMap.mk₂_apply] using norm_cross3_aux x y)

/-- Definitional expansion of `cross3` via `Matrix.crossProduct`. -/
theorem cross3_def (x y : EuclideanSpace ℝ (Fin 3)) :
    cross3 x y = WithLp.toLp 2 (crossProduct (WithLp.ofLp x) (WithLp.ofLp y)) :=
  rfl

/-- Coordinatewise evaluation of `cross3`. -/
theorem cross3_apply (x y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    cross3 x y i = crossProduct (WithLp.ofLp x) (WithLp.ofLp y) i :=
  rfl

/-- Zeroth coordinate of `cross3 x y`. -/
@[simp]
theorem cross3_apply_zero (x y : EuclideanSpace ℝ (Fin 3)) :
    cross3 x y 0 = x 1 * y 2 - x 2 * y 1 :=
  rfl

/-- First coordinate of `cross3 x y`. -/
@[simp]
theorem cross3_apply_one (x y : EuclideanSpace ℝ (Fin 3)) :
    cross3 x y 1 = x 2 * y 0 - x 0 * y 2 :=
  rfl

/-- Second coordinate of `cross3 x y`. -/
@[simp]
theorem cross3_apply_two (x y : EuclideanSpace ℝ (Fin 3)) :
    cross3 x y 2 = x 0 * y 1 - x 1 * y 0 :=
  rfl

/-- The cross product of any vector with itself vanishes. -/
@[simp]
theorem cross3_self (x : EuclideanSpace ℝ (Fin 3)) : cross3 x x = 0 := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Anticommutativity of the Euclidean cross product. -/
theorem cross3_anticomm (x y : EuclideanSpace ℝ (Fin 3)) : cross3 x y = -cross3 y x := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Negation reverses the order of arguments in `cross3`. -/
@[simp]
theorem neg_cross3 (x y : EuclideanSpace ℝ (Fin 3)) : -cross3 x y = cross3 y x := by
  rw [cross3_anticomm, neg_neg]

/-- `cross3 x y` is orthogonal to `x` on the left. -/
@[simp]
theorem inner_self_cross3 (x y : EuclideanSpace ℝ (Fin 3)) : inner ℝ x (cross3 x y) = 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    cross3_apply_zero, cross3_apply_one, cross3_apply_two]
  ring

/-- `cross3 x y` is orthogonal to `y` on the left. -/
@[simp]
theorem inner_cross3_self (x y : EuclideanSpace ℝ (Fin 3)) : inner ℝ y (cross3 x y) = 0 := by
  rw [cross3_anticomm, inner_neg_right, inner_self_cross3, neg_zero]

/-- `cross3 x y` is orthogonal to `x` on the right. -/
@[simp]
theorem inner_cross3_left_self (x y : EuclideanSpace ℝ (Fin 3)) : inner ℝ (cross3 x y) x = 0 := by
  rw [real_inner_comm, inner_self_cross3]

/-- `cross3 x y` is orthogonal to `y` on the right. -/
@[simp]
theorem inner_cross3_right_self (x y : EuclideanSpace ℝ (Fin 3)) : inner ℝ (cross3 x y) y = 0 := by
  rw [real_inner_comm, inner_cross3_self]

/-- Cyclic invariance of the scalar triple product. -/
theorem inner_cross3_comm (u v w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u (cross3 v w) = inner ℝ v (cross3 w u) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    cross3_apply_zero, cross3_apply_one, cross3_apply_two]
  ring

/-- Swapping the inner and cross products in the scalar triple product. -/
theorem inner_cross3_swap (u v w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u (cross3 v w) = inner ℝ (cross3 u v) w := by
  rw [inner_cross3_comm, inner_cross3_comm, real_inner_comm]

private lemma dotProduct_ofLp_eq_inner (a b : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp a ⬝ᵥ WithLp.ofLp b = inner ℝ a b := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Left BAC--CAB vector triple product identity. -/
theorem cross3_cross3_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 (cross3 u v) w = inner ℝ u w • v - inner ℝ v w • u := by
  have hof (a b : EuclideanSpace ℝ (Fin 3)) :
      WithLp.ofLp (cross3 a b) = crossProduct (WithLp.ofLp a) (WithLp.ofLp b) := rfl
  ext i
  have h := congrFun (cross_cross_eq_smul_sub_smul (WithLp.ofLp u) (WithLp.ofLp v)
    (WithLp.ofLp w)) i
  simpa only [hof, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    dotProduct_ofLp_eq_inner, PiLp.sub_apply, PiLp.smul_apply] using h

/-- Right BAC--CAB vector triple product identity. -/
theorem cross3_cross3_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (cross3 v w) = inner ℝ u w • v - inner ℝ u v • w := by
  have hof (a b : EuclideanSpace ℝ (Fin 3)) :
      WithLp.ofLp (cross3 a b) = crossProduct (WithLp.ofLp a) (WithLp.ofLp b) := rfl
  ext i
  have h := congrFun (cross_cross_eq_smul_sub_smul' (WithLp.ofLp u) (WithLp.ofLp v)
    (WithLp.ofLp w)) i
  rw [real_inner_comm v u]
  simpa only [hof, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    dotProduct_ofLp_eq_inner, PiLp.sub_apply, PiLp.smul_apply] using h

/-- Binet--Cauchy identity for the inner product of two cross products. -/
theorem inner_cross3_cross3 (u v w z : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (cross3 u v) (cross3 w z) = inner ℝ u w * inner ℝ v z - inner ℝ u z * inner ℝ v w := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    cross3_apply_zero, cross3_apply_one, cross3_apply_two]
  ring

/-- Lagrange identity for the squared Euclidean norm of a cross product. -/
theorem norm_sq_cross3 (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖cross3 x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - (inner ℝ x y) ^ 2 :=
  norm_sq_cross3_aux x y

/-- Triple product identity `f · ((f × h) × h) = (f · h)^2 - ‖f‖^2 ‖h‖^2`. -/
theorem inner_self_cross3_cross3 (f h : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ f (cross3 (cross3 f h) h) = (inner ℝ f h) ^ 2 - ‖f‖ ^ 2 * ‖h‖ ^ 2 := by
  rw [cross3_cross3_left, inner_sub_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq f, real_inner_self_eq_norm_sq h, real_inner_comm h f]
  ring

/-- Triple product identity `f · ((f × h) × h) = -‖f × h‖^2`. -/
theorem inner_self_cross3_cross3_eq_neg_norm_sq (f h : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ f (cross3 (cross3 f h) h) = -‖cross3 f h‖ ^ 2 := by
  rw [inner_self_cross3_cross3, norm_sq_cross3]
  ring

/-- Norm submultiplicativity of `cross3`. -/
theorem norm_cross3_le (x y : EuclideanSpace ℝ (Fin 3)) : ‖cross3 x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [cross3_def]
  simpa only [one_mul] using norm_cross3_aux x y

/-- Operator norm bound `‖cross3‖ ≤ 1`. -/
theorem norm_cross3_op_le : ‖cross3‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one norm_cross3_aux

/-- Explicit collinearity formula when `x ≠ 0` and `cross3 x y = 0`. -/
theorem eq_smul_of_cross3_eq_zero {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (h : cross3 x y = 0) : y = (inner ℝ x y / ‖x‖ ^ 2) • x := by
  have h1 := cross3_cross3_left x y x
  rw [h, map_zero, zero_apply, real_inner_self_eq_norm_sq x, real_inner_comm x y] at h1
  have h2 : ‖x‖ ^ 2 • y = inner ℝ x y • x := sub_eq_zero.mp h1.symm
  have hnorm : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  calc
    y = ((‖x‖ ^ 2)⁻¹ * ‖x‖ ^ 2) • y := by rw [inv_mul_cancel₀ hnorm, one_smul]
    _ = (‖x‖ ^ 2)⁻¹ • (‖x‖ ^ 2 • y) := by rw [smul_smul]
    _ = (‖x‖ ^ 2)⁻¹ • (inner ℝ x y • x) := by rw [h2]
    _ = (inner ℝ x y / ‖x‖ ^ 2) • x := by rw [smul_smul, div_eq_inv_mul]

/-- Two vectors have vanishing cross product iff the first vanishes or the second is a scalar
multiple of the first. -/
theorem exists_smul_of_cross3_eq_zero {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (h : cross3 x y = 0) : ∃ c : ℝ, y = c • x :=
  ⟨inner ℝ x y / ‖x‖ ^ 2, eq_smul_of_cross3_eq_zero hx h⟩

/-- Characterization of vanishing cross product in `EuclideanSpace ℝ (Fin 3)`. -/
theorem cross3_eq_zero_iff (x y : EuclideanSpace ℝ (Fin 3)) :
    cross3 x y = 0 ↔ x = 0 ∨ ∃ c : ℝ, y = c • x := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr (exists_smul_of_cross3_eq_zero hx h)
  · rcases h with rfl | ⟨c, rfl⟩
    · simp
    · rw [map_smul, cross3_self, smul_zero]

/-! ### Continuity, Differentiation, and Real-Analyticity -/

/-- `cross3` is jointly continuous on `EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)`. -/
theorem continuous_cross3_prod :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ cross3 p.1 p.2) :=
  cross3.isBoundedBilinearMap.continuous

/-- Pointwise continuity of `cross3` along continuous curves. -/
theorem continuous_cross3 {α : Type*} [TopologicalSpace α]
    {f g : α → EuclideanSpace ℝ (Fin 3)} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t ↦ cross3 (f t) (g t)) :=
  continuous_cross3_prod.comp (hf.prodMk hg)

/-- Leibniz rule for the time derivative of a cross product of differentiable curves. -/
theorem hasDerivAt_cross3 {f g : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' g' : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ cross3 (f s) (g s)) (cross3 f' (g t) + cross3 (f t) g') t :=
  (cross3.hasFDerivAt.comp_hasDerivAt t hf).clm_apply hg

/-- Differentiability of a cross product of differentiable curves. -/
theorem differentiableAt_cross3 {f g : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    DifferentiableAt ℝ (fun s ↦ cross3 (f s) (g s)) t :=
  (hasDerivAt_cross3 hf.hasDerivAt hg.hasDerivAt).differentiableAt

/-- Explicit derivative formula for a cross product of differentiable curves. -/
theorem deriv_cross3 {f g : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    deriv (fun s ↦ cross3 (f s) (g s)) t = cross3 (deriv f t) (g t) + cross3 (f t) (deriv g t) :=
  (hasDerivAt_cross3 hf.hasDerivAt hg.hasDerivAt).deriv

/-- Real-analyticity at a point for `cross3` composed with real-analytic maps. -/
theorem analyticAt_cross3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → EuclideanSpace ℝ (Fin 3)} {x : E}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun t ↦ cross3 (f t) (g t)) x :=
  (cross3.analyticAt_bilinear (f x, g x)).comp₂ hf hg

/-- Real-analyticity on an open neighborhood for `cross3` composed with real-analytic maps. -/
theorem analyticOnNhd_cross3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → EuclideanSpace ℝ (Fin 3)} {s : Set E}
    (hf : AnalyticOnNhd ℝ f s) (hg : AnalyticOnNhd ℝ g s) :
    AnalyticOnNhd ℝ (fun t ↦ cross3 (f t) (g t)) s :=
  fun x hx ↦ analyticAt_cross3 (hf x hx) (hg x hx)

/-- Real-analyticity at a point for the real inner product of two real-analytic maps. -/
theorem analyticAt_inner {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f g : E → F} {x : E} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun t ↦ inner ℝ (f t) (g t)) x :=
  ((innerSL ℝ).analyticAt_bilinear (f x, g x)).comp₂ hf hg

/-- Real-analyticity on an open neighborhood for the real inner product of two real-analytic
maps. -/
theorem analyticOnNhd_inner {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f g : E → F} {s : Set E} (hf : AnalyticOnNhd ℝ f s) (hg : AnalyticOnNhd ℝ g s) :
    AnalyticOnNhd ℝ (fun t ↦ inner ℝ (f t) (g t)) s :=
  fun x hx ↦ analyticAt_inner (hf x hx) (hg x hx)

/-! ### Iterated Cross Products and Rodrigues Resummation -/

/-- The `n`-fold iterated cross-product operator `Λ_y^n(x) = (y × ·)^n x`. -/
def cross3Iter (y : EuclideanSpace ℝ (Fin 3)) (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (cross3 y)^[n] x

/-- Definitional expansion of `cross3Iter`. -/
theorem cross3Iter_def (y : EuclideanSpace ℝ (Fin 3)) (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    cross3Iter y n x = (cross3 y)^[n] x :=
  rfl

/-- Zero iterations of `cross3Iter` give the identity. -/
@[simp]
theorem cross3Iter_zero (y x : EuclideanSpace ℝ (Fin 3)) : cross3Iter y 0 x = x :=
  rfl

/-- Step relation `cross3Iter y (n + 1) x = cross3 y (cross3Iter y n x)`. -/
@[simp]
theorem cross3Iter_succ (y : EuclideanSpace ℝ (Fin 3)) (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    cross3Iter y (n + 1) x = cross3 y (cross3Iter y n x) :=
  Function.iterate_succ_apply' _ _ _

/-- Right-step relation `cross3Iter y (n + 1) x = cross3Iter y n (cross3 y x)`. -/
theorem cross3Iter_succ' (y : EuclideanSpace ℝ (Fin 3)) (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    cross3Iter y (n + 1) x = cross3Iter y n (cross3 y x) :=
  Function.iterate_succ_apply _ _ _

/-- One iteration of `cross3Iter` is `cross3 y x`. -/
@[simp]
theorem cross3Iter_one (y x : EuclideanSpace ℝ (Fin 3)) : cross3Iter y 1 x = cross3 y x :=
  rfl

/-- Any positive iteration of `cross3 y` on `y` vanishes. -/
theorem cross3Iter_self (y : EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    cross3Iter y (n + 1) y = 0 := by
  induction n with
  | zero => exact cross3_self y
  | succ n ih => rw [cross3Iter_succ, ih, map_zero]

/-- Any positive iteration of `cross3 0` vanishes. -/
theorem cross3Iter_zero_left (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    cross3Iter 0 (n + 1) x = 0 := by
  rw [cross3Iter_succ, map_zero, zero_apply]

/-- Additivity of `cross3Iter y n` in the second vector argument. -/
theorem cross3Iter_add (y : EuclideanSpace ℝ (Fin 3)) (n : ℕ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin 3)) :
    cross3Iter y n (x₁ + x₂) = cross3Iter y n x₁ + cross3Iter y n x₂ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cross3Iter_succ, ih, map_add, ← cross3Iter_succ, ← cross3Iter_succ]

/-- Real homogeneity of `cross3Iter y n` in the second vector argument. -/
theorem cross3Iter_smul (y : EuclideanSpace ℝ (Fin 3)) (n : ℕ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    cross3Iter y n (c • x) = c • cross3Iter y n x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cross3Iter_succ, ih, map_smul, ← cross3Iter_succ]

/-- Norm bound `‖cross3Iter y n x‖ ≤ ‖y‖ ^ n * ‖x‖`. -/
theorem norm_cross3Iter_le (y : EuclideanSpace ℝ (Fin 3)) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖cross3Iter y n x‖ ≤ ‖y‖ ^ n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cross3Iter_succ, pow_succ']
    calc
      ‖cross3 y (cross3Iter y n x)‖ ≤ ‖y‖ * ‖cross3Iter y n x‖ := norm_cross3_le y _
      _ ≤ ‖y‖ * (‖y‖ ^ n * ‖x‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg y)
      _ = ‖y‖ * ‖y‖ ^ n * ‖x‖ := (mul_assoc _ _ _).symm

/-- Second iterated cross product `Λ_y^2(x) = (y · x) y - ‖y‖^2 x`. -/
theorem cross3Iter_two (y x : EuclideanSpace ℝ (Fin 3)) :
    cross3Iter y 2 x = inner ℝ y x • y - ‖y‖ ^ 2 • x := by
  rw [cross3Iter_succ, cross3Iter_one, cross3_cross3_right, real_inner_self_eq_norm_sq]

/-- Third iterated cross product `Λ_y^3(x) = -‖y‖^2 (y × x)`. -/
theorem cross3Iter_three (y x : EuclideanSpace ℝ (Fin 3)) :
    cross3Iter y 3 x = -‖y‖ ^ 2 • cross3 y x := by
  rw [cross3Iter_succ, cross3Iter_two, map_sub, map_smul, map_smul, cross3_self, smul_zero,
    zero_sub, neg_smul]

/-- Period-two recurrence `Λ_y^{n+3}(x) = -‖y‖^2 Λ_y^{n+1}(x)` for positive iterates. -/
theorem cross3Iter_add_three (y : EuclideanSpace ℝ (Fin 3)) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    cross3Iter y (n + 3) x = -‖y‖ ^ 2 • cross3Iter y (n + 1) x := by
  induction n with
  | zero => exact cross3Iter_three y x
  | succ n ih =>
    rw [show n + 1 + 3 = (n + 3) + 1 by omega, cross3Iter_succ, ih, map_smul,
      ← cross3Iter_succ]

/-- Closed form for odd iterated cross products `Λ_y^{2m+1}(x) = (-‖y‖^2)^m (y × x)`. -/
theorem cross3Iter_two_mul_add_one (y : EuclideanSpace ℝ (Fin 3)) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    cross3Iter y (2 * m + 1) x = (-‖y‖ ^ 2) ^ m • cross3 y x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m) + 3 by omega, cross3Iter_add_three, ih,
      pow_succ' (-‖y‖ ^ 2) m, smul_smul]

/-- Closed form for positive even iterated cross products
`Λ_y^{2m+2}(x) = (-‖y‖^2)^m (y × (y × x))`. -/
theorem cross3Iter_two_mul_add_two (y : EuclideanSpace ℝ (Fin 3)) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    cross3Iter y (2 * m + 2) x = (-‖y‖ ^ 2) ^ m • cross3 y (cross3 y x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 = (2 * m + 1) + 3 by omega, cross3Iter_add_three, ih,
      pow_succ' (-‖y‖ ^ 2) m, smul_smul]

/-- Positive even iterated cross products written with `(y × x) × y`. -/
theorem cross3Iter_two_mul_add_two_eq_neg_cross3 (y : EuclideanSpace ℝ (Fin 3)) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    cross3Iter y (2 * m + 2) x = -((-‖y‖ ^ 2) ^ m • cross3 (cross3 y x) y) := by
  rw [cross3Iter_two_mul_add_two, cross3_anticomm y (cross3 y x), smul_neg]

/-- Expanded BAC--CAB form for positive even iterated cross products. -/
theorem cross3Iter_two_mul_add_two_expanded (y : EuclideanSpace ℝ (Fin 3)) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    cross3Iter y (2 * m + 2) x = (-‖y‖ ^ 2) ^ m • (inner ℝ y x • y - ‖y‖ ^ 2 • x) := by
  rw [cross3Iter_two_mul_add_two, cross3_cross3_right, real_inner_self_eq_norm_sq]

/-- Summability of the rescaled cross-product exponential series in `EuclideanSpace ℝ (Fin 3)`. -/
theorem summable_cross3Iter_series (γ : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    Summable (fun n : ℕ ↦ ((-2 * γ) ^ n / (n.factorial : ℝ)) • cross3Iter y n x) := by
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (|2 * γ| * ‖y‖)).mul_left ‖x‖) (fun n ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
  have habs : |(-2 : ℝ) * γ| = |2 * γ| := by
    rw [show (-2 : ℝ) * γ = -(2 * γ) by ring, abs_neg]
  rw [habs]
  calc
    |2 * γ| ^ n / (n.factorial : ℝ) * ‖cross3Iter y n x‖
        ≤ |2 * γ| ^ n / (n.factorial : ℝ) * (‖y‖ ^ n * ‖x‖) := by
          gcongr
          exact norm_cross3Iter_le y n x
    _ = ‖x‖ * ((|2 * γ| * ‖y‖) ^ n / (n.factorial : ℝ)) := by
          rw [mul_pow]
          ring

/-- When `y = 0`, the cross-product exponential series evaluates to `x`. -/
theorem tsum_cross3Iter_series_zero (γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (∑' n : ℕ, ((-2 * γ) ^ n / (n.factorial : ℝ)) • cross3Iter 0 n x) = x := by
  have h0 : ∀ n : ℕ, n ≠ 0 →
      ((-2 * γ) ^ n / (n.factorial : ℝ)) • cross3Iter 0 n x = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [cross3Iter_zero_left, smul_zero]
  rw [tsum_eq_single 0 h0]
  simp

private lemma odd_coeff_cross3_series (γ r ny : ℝ) (hny : ny ≠ 0) (hr : r = 2 * γ * ny) (k : ℕ) :
    -((-2 * γ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) * (-ny ^ 2) ^ k) =
      (-1 : ℝ) ^ k * r ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) / ny := by
  have h1 : (-2 * γ) ^ (2 * k + 1) = -(2 * γ) ^ (2 * k + 1) := by
    rw [show -2 * γ = -(2 * γ) by ring, Odd.neg_pow ⟨k, rfl⟩]
  have h2 : (-ny ^ 2) ^ k = (-1 : ℝ) ^ k * ny ^ (2 * k) := by
    rw [show -ny ^ 2 = (-1 : ℝ) * ny ^ 2 by ring, mul_pow, ← pow_mul]
  have h3 : ny ^ (2 * k + 1) = ny ^ (2 * k) * ny := by ring
  rw [h1, h2, hr, mul_pow (2 * γ) ny (2 * k + 1), h3]
  have h4 : (-1 : ℝ) ^ k * ((2 * γ) ^ (2 * k + 1) * (ny ^ (2 * k) * ny)) /
      ((2 * k + 1).factorial : ℝ) =
      ((-1 : ℝ) ^ k * (2 * γ) ^ (2 * k + 1) * ny ^ (2 * k) /
        ((2 * k + 1).factorial : ℝ)) * ny := by ring
  rw [h4, mul_div_cancel_right₀ _ hny]
  ring

private lemma even_coeff_cross3_series (γ r ny : ℝ) (hny : ny ≠ 0) (hr : r = 2 * γ * ny) (k : ℕ) :
    (-2 * γ) ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ) * (-ny ^ 2) ^ k =
      (-1 : ℝ) ^ k * r ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ) / ny ^ 2 := by
  have hev : Even (2 * k + 2) := ⟨k + 1, by ring⟩
  have h1 : (-2 * γ) ^ (2 * k + 2) = (2 * γ) ^ (2 * k + 2) := by
    rw [show -2 * γ = -(2 * γ) by ring, hev.neg_pow]
  have h2 : (-ny ^ 2) ^ k = (-1 : ℝ) ^ k * ny ^ (2 * k) := by
    rw [show -ny ^ 2 = (-1 : ℝ) * ny ^ 2 by ring, mul_pow, ← pow_mul]
  have h3 : ny ^ (2 * k + 2) = ny ^ (2 * k) * ny ^ 2 := by ring
  have hny2 : ny ^ 2 ≠ 0 := pow_ne_zero 2 hny
  rw [h1, h2, hr, mul_pow (2 * γ) ny (2 * k + 2), h3]
  have h4 : (-1 : ℝ) ^ k * ((2 * γ) ^ (2 * k + 2) * (ny ^ (2 * k) * ny ^ 2)) /
      ((2 * k + 2).factorial : ℝ) =
      ((-1 : ℝ) ^ k * (2 * γ) ^ (2 * k + 2) * ny ^ (2 * k) /
        ((2 * k + 2).factorial : ℝ)) * ny ^ 2 := by ring
  rw [h4, mul_div_cancel_right₀ _ hny2]
  ring

private lemma hasSum_cross3Iter_odd (γ : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) (hy : y ≠ 0) :
    HasSum
      (fun k : ℕ ↦ ((-2 * γ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) •
        cross3Iter y (2 * k + 1) x)
      ((Real.sin (2 * γ * ‖y‖) / ‖y‖) • cross3 x y) := by
  have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hseq :
      (fun k : ℕ ↦ ((-2 * γ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) •
        cross3Iter y (2 * k + 1) x) =
      (fun k : ℕ ↦
        (((-1 : ℝ) ^ k * (2 * γ * ‖y‖) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) / ‖y‖) •
          cross3 x y) := by
    ext k
    rw [cross3Iter_two_mul_add_one, cross3_anticomm y x, smul_neg, smul_neg, smul_smul,
      ← neg_smul, odd_coeff_cross3_series γ (2 * γ * ‖y‖) ‖y‖ hny rfl k]
  rw [hseq]
  exact ((Real.hasSum_sin (2 * γ * ‖y‖)).div_const ‖y‖).smul_const (cross3 x y)

private lemma hasSum_cross3Iter_even (γ : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) (hy : y ≠ 0) :
    HasSum
      (fun k : ℕ ↦ ((-2 * γ) ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ)) •
        cross3Iter y (2 * k + 2) x)
      (((1 - Real.cos (2 * γ * ‖y‖)) / ‖y‖ ^ 2) • (inner ℝ y x • y - ‖y‖ ^ 2 • x)) := by
  have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hcos_shift : HasSum
      (fun k : ℕ ↦ (-1 : ℝ) ^ k * (2 * γ * ‖y‖) ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ))
      (1 - Real.cos (2 * γ * ‖y‖)) := by
    have h0 := (hasSum_nat_add_iff' 1
      (f := fun n : ℕ ↦ (-1 : ℝ) ^ n * (2 * γ * ‖y‖) ^ (2 * n) / ↑(2 * n)!)).mpr
      (Real.hasSum_cos (2 * γ * ‖y‖))
    simp only [Finset.sum_range_one, pow_zero, mul_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_mul] at h0
    have hshift_eq :
        (fun k : ℕ ↦ -((-1 : ℝ) ^ (k + 1) * (2 * γ * ‖y‖) ^ (2 * (k + 1)) / ↑(2 * (k + 1))!)) =
        (fun k : ℕ ↦ (-1 : ℝ) ^ k * (2 * γ * ‖y‖) ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ)) := by
      ext k
      have hpow : -((-1 : ℝ) ^ (k + 1)) = (-1 : ℝ) ^ k := by
        rw [pow_succ, mul_neg_one, neg_neg]
      have hidx : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [hidx, ← hpow]
      ring
    have hneg1 : -(Real.cos (2 * γ * ‖y‖) - 1) = 1 - Real.cos (2 * γ * ‖y‖) := by ring
    rw [← hshift_eq, ← hneg1]
    exact h0.neg
  have hseq :
      (fun k : ℕ ↦ ((-2 * γ) ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ)) •
        cross3Iter y (2 * k + 2) x) =
      (fun k : ℕ ↦
        (((-1 : ℝ) ^ k * (2 * γ * ‖y‖) ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ)) / ‖y‖ ^ 2) •
          (inner ℝ y x • y - ‖y‖ ^ 2 • x)) := by
    ext k
    rw [cross3Iter_two_mul_add_two_expanded, smul_smul,
      even_coeff_cross3_series γ (2 * γ * ‖y‖) ‖y‖ hny rfl k]
  rw [hseq]
  exact (hcos_shift.div_const (‖y‖ ^ 2)).smul_const (inner ℝ y x • y - ‖y‖ ^ 2 • x)

/-- Rodrigues `HasSum` resummation of the cross-product exponential series for `y ≠ 0`. -/
theorem hasSum_cross3Iter_series (γ : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) (hy : y ≠ 0) :
    HasSum (fun n : ℕ ↦ ((-2 * γ) ^ n / (n.factorial : ℝ)) • cross3Iter y n x)
      (Real.cos (2 * γ * ‖y‖) • x +
        (Real.sin (2 * γ * ‖y‖) / ‖y‖) • cross3 x y +
        ((1 - Real.cos (2 * γ * ‖y‖)) / ‖y‖ ^ 2 * inner ℝ x y) • y) := by
  have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hodd : HasSum
      (fun k : ℕ ↦ ((-2 * γ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) •
        cross3Iter y (2 * k + 1) x)
      ((Real.sin (2 * γ * ‖y‖) / ‖y‖) • cross3 x y) :=
    hasSum_cross3Iter_odd γ x y hy
  have heven : HasSum
      (fun k : ℕ ↦ ((-2 * γ) ^ ((2 * k + 1) + 1) / (((2 * k + 1) + 1).factorial : ℝ)) •
        cross3Iter y ((2 * k + 1) + 1) x)
      (((1 - Real.cos (2 * γ * ‖y‖)) / ‖y‖ ^ 2) • (inner ℝ y x • y - ‖y‖ ^ 2 • x)) := by
    have heven_eq :
        (fun k : ℕ ↦ ((-2 * γ) ^ ((2 * k + 1) + 1) / (((2 * k + 1) + 1).factorial : ℝ)) •
          cross3Iter y ((2 * k + 1) + 1) x) =
        (fun k : ℕ ↦ ((-2 * γ) ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ)) •
          cross3Iter y (2 * k + 2) x) := by
      ext k
      rw [show (2 * k + 1) + 1 = 2 * k + 2 by omega]
    rw [heven_eq]
    exact hasSum_cross3Iter_even γ x y hy
  have htail : HasSum
      (fun m : ℕ ↦ ((-2 * γ) ^ (m + 1) / ((m + 1).factorial : ℝ)) • cross3Iter y (m + 1) x)
      ((Real.sin (2 * γ * ‖y‖) / ‖y‖) • cross3 x y +
        ((1 - Real.cos (2 * γ * ‖y‖)) / ‖y‖ ^ 2) • (inner ℝ y x • y - ‖y‖ ^ 2 • x)) :=
    HasSum.even_add_odd
      (f := fun m : ℕ ↦ ((-2 * γ) ^ (m + 1) / ((m + 1).factorial : ℝ)) • cross3Iter y (m + 1) x)
      hodd heven
  have hfull := htail.zero_add
    (f := fun n : ℕ ↦ ((-2 * γ) ^ n / (n.factorial : ℝ)) • cross3Iter y n x)
  have h0 : ((-2 * γ) ^ 0 / (Nat.factorial 0 : ℝ)) • cross3Iter y 0 x = x := by
    simp
  rw [h0] at hfull
  have htarget :
      x + ((Real.sin (2 * γ * ‖y‖) / ‖y‖) • cross3 x y +
        ((1 - Real.cos (2 * γ * ‖y‖)) / ‖y‖ ^ 2) • (inner ℝ y x • y - ‖y‖ ^ 2 • x)) =
      Real.cos (2 * γ * ‖y‖) • x + (Real.sin (2 * γ * ‖y‖) / ‖y‖) • cross3 x y +
        ((1 - Real.cos (2 * γ * ‖y‖)) / ‖y‖ ^ 2 * inner ℝ x y) • y := by
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, real_inner_comm x y]
    field_simp [hny]
    ring
  rw [← htarget]
  exact hfull

/-- Rodrigues evaluation of the cross-product exponential series for `y ≠ 0`. -/
theorem tsum_cross3Iter_series_of_ne_zero (γ : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) (hy : y ≠ 0) :
    (∑' n : ℕ, ((-2 * γ) ^ n / (n.factorial : ℝ)) • cross3Iter y n x) =
      Real.cos (2 * γ * ‖y‖) • x +
        (Real.sin (2 * γ * ‖y‖) / ‖y‖) • cross3 x y +
        ((1 - Real.cos (2 * γ * ‖y‖)) / ‖y‖ ^ 2 * inner ℝ x y) • y :=
  (hasSum_cross3Iter_series γ x y hy).tsum_eq

/-- Rodrigues evaluation of the cross-product exponential series at `γ = 1` for `y ≠ 0`. -/
theorem tsum_cross3Iter_series_one_of_ne_zero (x y : EuclideanSpace ℝ (Fin 3)) (hy : y ≠ 0) :
    (∑' n : ℕ, ((-2 : ℝ) ^ n / (n.factorial : ℝ)) • cross3Iter y n x) =
      Real.cos (2 * ‖y‖) • x +
        (Real.sin (2 * ‖y‖) / ‖y‖) • cross3 x y +
        ((1 - Real.cos (2 * ‖y‖)) / ‖y‖ ^ 2 * inner ℝ x y) • y := by
  simpa only [mul_one] using tsum_cross3Iter_series_of_ne_zero 1 x y hy

end Cross3

/-! ### Hermitian Representations of $\mathfrak{su}(2)$ -/

/-- A nontrivial Hermitian representation of $\mathfrak{su}(2)$ in a complex $*$-algebra `R`,
realized by three Hermitian generators `T 0, T 1, T 2` satisfying
`[T_a, T_b] = 2 i ε_{abc} T_c`. -/
class IsSu2Representation {R : Type*} [Ring R] [Algebra ℂ R] [StarRing R] (T : Fin 3 → R) :
    Prop where
  /-- Each generator is Hermitian. -/
  hermitian : ∀ a, star (T a) = T a
  /-- Cyclic commutation relation `[T_0, T_1] = 2 i T_2`. -/
  comm_01 : T 0 * T 1 - T 1 * T 0 = (2 * Complex.I) • T 2
  /-- Cyclic commutation relation `[T_1, T_2] = 2 i T_0`. -/
  comm_12 : T 1 * T 2 - T 2 * T 1 = (2 * Complex.I) • T 0
  /-- Cyclic commutation relation `[T_2, T_0] = 2 i T_1`. -/
  comm_20 : T 2 * T 0 - T 0 * T 2 = (2 * Complex.I) • T 1
  /-- At least one generator is nonzero. -/
  nontrivial : ∃ a, T a ≠ 0

namespace IsSu2Representation

variable {R : Type*} [Ring R] [Algebra ℂ R] [StarRing R]

/-- Reversed commutation relation `[T_1, T_0] = -(2 i) T_2`. -/
theorem comm_10 (T : Fin 3 → R) [IsSu2Representation T] :
    T 1 * T 0 - T 0 * T 1 = -(2 * Complex.I) • T 2 := by
  calc
    T 1 * T 0 - T 0 * T 1 = -(T 0 * T 1 - T 1 * T 0) := by abel
    _ = -((2 * Complex.I) • T 2) := by rw [comm_01]
    _ = -(2 * Complex.I) • T 2 := by rw [neg_smul]

/-- Reversed commutation relation `[T_2, T_1] = -(2 i) T_0`. -/
theorem comm_21 (T : Fin 3 → R) [IsSu2Representation T] :
    T 2 * T 1 - T 1 * T 2 = -(2 * Complex.I) • T 0 := by
  calc
    T 2 * T 1 - T 1 * T 2 = -(T 1 * T 2 - T 2 * T 1) := by abel
    _ = -((2 * Complex.I) • T 0) := by rw [comm_12]
    _ = -(2 * Complex.I) • T 0 := by rw [neg_smul]

/-- Reversed commutation relation `[T_0, T_2] = -(2 i) T_1`. -/
theorem comm_02 (T : Fin 3 → R) [IsSu2Representation T] :
    T 0 * T 2 - T 2 * T 0 = -(2 * Complex.I) • T 1 := by
  calc
    T 0 * T 2 - T 2 * T 0 = -(T 2 * T 0 - T 0 * T 2) := by abel
    _ = -((2 * Complex.I) • T 1) := by rw [comm_20]
    _ = -(2 * Complex.I) • T 1 := by rw [neg_smul]

private lemma eq_zero_all_of_zero_zero (T : Fin 3 → R) [IsSu2Representation T]
    (h0 : T 0 = 0) : ∀ a : Fin 3, T a = 0 := by
  have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have h2 : T 2 = 0 := by
    have h := comm_01 (T := T)
    rw [h0, zero_mul, mul_zero, sub_self] at h
    calc
      T 2 = (2 * Complex.I)⁻¹ • ((2 * Complex.I) • T 2) := by
        rw [smul_smul, inv_mul_cancel₀ h2i, one_smul]
      _ = (2 * Complex.I)⁻¹ • 0 := by rw [h]
      _ = 0 := smul_zero _
  have h1 : T 1 = 0 := by
    have h := comm_20 (T := T)
    rw [h0, zero_mul, mul_zero, sub_self] at h
    calc
      T 1 = (2 * Complex.I)⁻¹ • ((2 * Complex.I) • T 1) := by
        rw [smul_smul, inv_mul_cancel₀ h2i, one_smul]
      _ = (2 * Complex.I)⁻¹ • 0 := by rw [h]
      _ = 0 := smul_zero _
  intro a
  fin_cases a <;> assumption

/-- Every generator `T a` of a nontrivial $\mathfrak{su}(2)$ representation is nonzero. -/
theorem ne_zero (T : Fin 3 → R) [IsSu2Representation T] (a : Fin 3) : T a ≠ 0 := by
  have h0 : T 0 ≠ 0 := by
    intro h0
    obtain ⟨b, hb⟩ := nontrivial (T := T)
    exact hb (eq_zero_all_of_zero_zero T h0 b)
  have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have h1 : T 1 ≠ 0 := by
    intro h1
    have h := comm_12 (T := T)
    rw [h1, zero_mul, mul_zero, sub_self] at h
    apply h0
    calc
      T 0 = (2 * Complex.I)⁻¹ • ((2 * Complex.I) • T 0) := by
        rw [smul_smul, inv_mul_cancel₀ h2i, one_smul]
      _ = (2 * Complex.I)⁻¹ • 0 := by rw [h]
      _ = 0 := smul_zero _
  have h2 : T 2 ≠ 0 := by
    intro h2
    have h := comm_12 (T := T)
    rw [h2, zero_mul, mul_zero, sub_self] at h
    apply h0
    calc
      T 0 = (2 * Complex.I)⁻¹ • ((2 * Complex.I) • T 0) := by
        rw [smul_smul, inv_mul_cancel₀ h2i, one_smul]
      _ = (2 * Complex.I)⁻¹ • 0 := by rw [h]
      _ = 0 := smul_zero _
  fin_cases a
  · exact h0
  · exact h1
  · exact h2

/-- The ambient algebra of a nontrivial $\mathfrak{su}(2)$ representation is nontrivial. -/
theorem nontrivial_ring (T : Fin 3 → R) [IsSu2Representation T] : Nontrivial R :=
  ⟨⟨T 0, 0, ne_zero T 0⟩⟩

end IsSu2Representation

/-! ### Canonical Qubit (Spin-$1/2$) and Spin-$1$ Instances -/

/-- The standard Pauli matrices `(σ₁, σ₂, σ₃)` in `Matrix (Fin 2) (Fin 2) ℂ`. -/
def pauliGenerators : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun a ↦ TauCeti.pauli (Pi.single a 1)

/-- Definitional expansion of `pauliGenerators`. -/
theorem pauliGenerators_def (a : Fin 3) :
    pauliGenerators a = TauCeti.pauli (Pi.single a 1) :=
  rfl

/-- Explicit matrix entries of `pauliGenerators 0`. -/
@[simp]
theorem pauliGenerators_zero :
    pauliGenerators 0 = !![(0 : ℂ), 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliGenerators_def, TauCeti.pauli_apply]

/-- Explicit matrix entries of `pauliGenerators 1`. -/
@[simp]
theorem pauliGenerators_one :
    pauliGenerators 1 = !![(0 : ℂ), -Complex.I; Complex.I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliGenerators_def, TauCeti.pauli_apply]

/-- Explicit matrix entries of `pauliGenerators 2`. -/
@[simp]
theorem pauliGenerators_two :
    pauliGenerators 2 = !![(1 : ℂ), 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliGenerators_def, TauCeti.pauli_apply]

/-- The Pauli matrices form a nontrivial Hermitian representation of $\mathfrak{su}(2)$. -/
instance instIsSu2RepresentationPauli : IsSu2Representation pauliGenerators where
  hermitian a := TauCeti.isHermitian_pauli (Pi.single a 1)
  comm_01 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring_nf
  comm_12 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring_nf
  comm_20 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [Complex.I_sq]
  nontrivial := ⟨0, fun h ↦ by
    have h01 := congrFun₂ h 0 1
    simp at h01⟩

/-- Twice the spin-$1$ angular-momentum operators in `Matrix (Fin 3) (Fin 3) ℂ`
(where `T_a^2 ≠ I`). -/
def spinOneGenerators : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![(0 : ℂ), 0, 0; 0, 0, -2 * Complex.I; 0, 2 * Complex.I, 0],
    !![(0 : ℂ), 0, 2 * Complex.I; 0, 0, 0; -2 * Complex.I, 0, 0],
    !![(0 : ℂ), -2 * Complex.I, 0; 2 * Complex.I, 0, 0; 0, 0, 0]]

/-- Definitional expansion of `spinOneGenerators`. -/
theorem spinOneGenerators_def :
    spinOneGenerators =
      ![!![(0 : ℂ), 0, 0; 0, 0, -2 * Complex.I; 0, 2 * Complex.I, 0],
        !![(0 : ℂ), 0, 2 * Complex.I; 0, 0, 0; -2 * Complex.I, 0, 0],
        !![(0 : ℂ), -2 * Complex.I, 0; 2 * Complex.I, 0, 0; 0, 0, 0]] :=
  rfl

/-- The spin-$1$ generators form a nontrivial Hermitian representation of $\mathfrak{su}(2)$. -/
instance instIsSu2RepresentationSpinOne : IsSu2Representation spinOneGenerators where
  hermitian a := by
    fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [spinOneGenerators_def]
  comm_01 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spinOneGenerators_def]
  comm_12 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spinOneGenerators_def]
  comm_20 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spinOneGenerators_def]
  nontrivial := ⟨0, fun h ↦ by
    have h12 := congrFun₂ h 1 2
    simp [spinOneGenerators_def] at h12⟩

/-! ### Linear Combinations `x · T`, Commutator Bridge, and Faithfulness -/

section LinearComb

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- Real-linear combination `x · T = ∑ a, (x a : ℂ) • T a` of $\mathfrak{su}(2)$ generators. -/
def su2Comb (T : Fin 3 → R) (x : EuclideanSpace ℝ (Fin 3)) : R :=
  ∑ a : Fin 3, (x a : ℂ) • T a

/-- Definitional expansion of `su2Comb`. -/
theorem su2Comb_def (T : Fin 3 → R) (x : EuclideanSpace ℝ (Fin 3)) :
    su2Comb T x = ∑ a : Fin 3, (x a : ℂ) • T a :=
  rfl

/-- Expanded three-term sum for `su2Comb`. -/
theorem su2Comb_eq_sum (T : Fin 3 → R) (x : EuclideanSpace ℝ (Fin 3)) :
    su2Comb T x = (x 0 : ℂ) • T 0 + (x 1 : ℂ) • T 1 + (x 2 : ℂ) • T 2 := by
  simp only [su2Comb_def, Fin.sum_univ_three, add_assoc]

/-- Evaluation of `su2Comb` on a standard basis vector `EuclideanSpace.single a c`. -/
@[simp]
theorem su2Comb_single (T : Fin 3 → R) (a : Fin 3) (c : ℝ) :
    su2Comb T (EuclideanSpace.single a c) = (c : ℂ) • T a := by
  fin_cases a <;> simp [su2Comb_eq_sum, EuclideanSpace.single]

/-- `su2Comb` maps `0` to `0`. -/
@[simp]
theorem su2Comb_zero (T : Fin 3 → R) : su2Comb T 0 = 0 := by
  simp [su2Comb_def]

/-- `su2Comb` is additive in the vector argument. -/
@[simp]
theorem su2Comb_add (T : Fin 3 → R) (x y : EuclideanSpace ℝ (Fin 3)) :
    su2Comb T (x + y) = su2Comb T x + su2Comb T y := by
  simp only [su2Comb_def, PiLp.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]

/-- `su2Comb` preserves subtraction in the vector argument. -/
@[simp]
theorem su2Comb_sub (T : Fin 3 → R) (x y : EuclideanSpace ℝ (Fin 3)) :
    su2Comb T (x - y) = su2Comb T x - su2Comb T y := by
  simp only [su2Comb_def, PiLp.sub_apply, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]

/-- `su2Comb` preserves negation in the vector argument. -/
@[simp]
theorem su2Comb_neg (T : Fin 3 → R) (x : EuclideanSpace ℝ (Fin 3)) :
    su2Comb T (-x) = -su2Comb T x := by
  simp only [su2Comb_def, PiLp.neg_apply, Complex.ofReal_neg, neg_smul, Finset.sum_neg_distrib]

/-- Complex scalar homogeneity of `su2Comb` under real scaling. -/
theorem su2Comb_smul_complex (T : Fin 3 → R) (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    su2Comb T (c • x) = (c : ℂ) • su2Comb T x := by
  simp only [su2Comb_def, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul,
    Finset.smul_sum]

/-- Real scalar homogeneity of `su2Comb`. -/
@[simp]
theorem su2Comb_smul (T : Fin 3 → R) (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    su2Comb T (c • x) = c • su2Comb T x := by
  rw [su2Comb_smul_complex]
  rfl

/-- Real scalar homogeneity of `su2Comb` with respect to an explicit scalar tower `ℝ → ℂ → R`. -/
theorem su2Comb_smul_tower [Algebra ℝ R] [IsScalarTower ℝ ℂ R]
    (T : Fin 3 → R) (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    su2Comb T (c • x) = c • su2Comb T x := by
  calc
    su2Comb T (c • x) = (c : ℂ) • su2Comb T x := su2Comb_smul_complex T c x
    _ = (c • (1 : ℂ)) • su2Comb T x := by rw [Complex.real_smul, mul_one]
    _ = c • ((1 : ℂ) • su2Comb T x) := smul_assoc c (1 : ℂ) (su2Comb T x)
    _ = c • su2Comb T x := by rw [one_smul]

/-- The real-linear map `su2CombL T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] R`. -/
def su2CombL (T : Fin 3 → R) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] R where
  toFun := su2Comb T
  map_add' x y := su2Comb_add T x y
  map_smul' c x := by
    simp only [RingHom.id_apply]
    exact su2Comb_smul T c x

/-- Evaluation of `su2CombL`. -/
@[simp]
theorem su2CombL_apply (T : Fin 3 → R) (x : EuclideanSpace ℝ (Fin 3)) :
    su2CombL T x = su2Comb T x :=
  rfl

/-- Every real combination `su2Comb T x` of Hermitian generators is Hermitian. -/
@[simp]
theorem star_su2Comb [StarRing R] [StarModule ℂ R] (T : Fin 3 → R) [IsSu2Representation T]
    (x : EuclideanSpace ℝ (Fin 3)) :
    star (su2Comb T x) = su2Comb T x := by
  simp only [su2Comb_def, star_sum, star_smul, Complex.star_def, Complex.conj_ofReal,
    IsSu2Representation.hermitian]

/-- The $\mathfrak{su}(2)$ commutator bridge `[x · T, y · T] = 2 i (x × y) · T`. -/
theorem su2Comb_comm [StarRing R] (T : Fin 3 → R) [IsSu2Representation T]
    (x y : EuclideanSpace ℝ (Fin 3)) :
    su2Comb T x * su2Comb T y - su2Comb T y * su2Comb T x =
      (2 * Complex.I) • su2Comb T (cross3 x y) := by
  have h10 : T 1 * T 0 = T 0 * T 1 - (2 * Complex.I) • T 2 := by
    rw [← IsSu2Representation.comm_01 (T := T)]
    abel
  have h21 : T 2 * T 1 = T 1 * T 2 - (2 * Complex.I) • T 0 := by
    rw [← IsSu2Representation.comm_12 (T := T)]
    abel
  have h02 : T 0 * T 2 = T 2 * T 0 - (2 * Complex.I) • T 1 := by
    rw [← IsSu2Representation.comm_20 (T := T)]
    abel
  simp only [su2Comb_eq_sum, cross3_apply_zero, cross3_apply_one, cross3_apply_two,
    Complex.ofReal_sub, Complex.ofReal_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    h10, h21, h02]
  module

private def shiftSu2Rep (T : Fin 3 → R) : Fin 3 → R :=
  ![T 1, T 2, T 0]

private lemma isSu2Representation_shift [StarRing R] (T : Fin 3 → R)
    [IsSu2Representation T] : IsSu2Representation (shiftSu2Rep T) where
  hermitian a := by
    fin_cases a <;> exact IsSu2Representation.hermitian (T := T) _
  comm_01 := IsSu2Representation.comm_12 (T := T)
  comm_12 := IsSu2Representation.comm_20 (T := T)
  comm_20 := IsSu2Representation.comm_01 (T := T)
  nontrivial := by
    obtain ⟨a, ha⟩ := IsSu2Representation.nontrivial (T := T)
    fin_cases a
    · exact ⟨2, ha⟩
    · exact ⟨0, ha⟩
    · exact ⟨1, ha⟩

private lemma su2Comb_eq_zero_coord_zero [StarRing R] (T : Fin 3 → R) [IsSu2Representation T]
    {x : EuclideanSpace ℝ (Fin 3)} (hx : su2Comb T x = 0) : x 0 = 0 := by
  by_contra hx0
  have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hcomm_zero : ∀ y : EuclideanSpace ℝ (Fin 3), su2Comb T (cross3 x y) = 0 := by
    intro y
    have hc := su2Comb_comm T x y
    rw [hx, zero_mul, mul_zero, sub_self] at hc
    calc
      su2Comb T (cross3 x y) = (2 * Complex.I)⁻¹ • ((2 * Complex.I) • su2Comb T (cross3 x y)) := by
        rw [smul_smul, inv_mul_cancel₀ h2i, one_smul]
      _ = (2 * Complex.I)⁻¹ • 0 := by rw [← hc]
      _ = 0 := smul_zero _
  have he2 : (x 0 : ℂ) • T 1 = (x 1 : ℂ) • T 0 := by
    have h := hcomm_zero (EuclideanSpace.single 2 1)
    rw [su2Comb_eq_sum] at h
    have hc0 : cross3 x (EuclideanSpace.single 2 1) 0 = x 1 := by
      simp [EuclideanSpace.single]
    have hc1 : cross3 x (EuclideanSpace.single 2 1) 1 = -x 0 := by
      simp [EuclideanSpace.single]
    have hc2 : cross3 x (EuclideanSpace.single 2 1) 2 = 0 := by
      simp [EuclideanSpace.single]
    rw [hc0, hc1, hc2] at h
    simp only [Complex.ofReal_neg, Complex.ofReal_zero, zero_smul, add_zero, neg_smul] at h
    rw [← sub_eq_add_neg] at h
    exact (sub_eq_zero.mp h).symm
  have he1 : (x 0 : ℂ) • T 2 = (x 2 : ℂ) • T 0 := by
    have h := hcomm_zero (EuclideanSpace.single 1 1)
    rw [su2Comb_eq_sum] at h
    have hc0 : cross3 x (EuclideanSpace.single 1 1) 0 = -x 2 := by
      simp [EuclideanSpace.single]
    have hc1 : cross3 x (EuclideanSpace.single 1 1) 1 = 0 := by
      simp [EuclideanSpace.single]
    have hc2 : cross3 x (EuclideanSpace.single 1 1) 2 = x 0 := by
      simp [EuclideanSpace.single]
    rw [hc0, hc1, hc2] at h
    simp only [Complex.ofReal_neg, Complex.ofReal_zero, zero_smul, add_zero, neg_smul] at h
    rw [add_comm, ← sub_eq_add_neg] at h
    exact sub_eq_zero.mp h
  have hx0c : (x 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
  have hT1 : T 1 = ((x 1 : ℂ) / (x 0 : ℂ)) • T 0 := by
    calc
      T 1 = (x 0 : ℂ)⁻¹ • ((x 0 : ℂ) • T 1) := by
        rw [smul_smul, inv_mul_cancel₀ hx0c, one_smul]
      _ = (x 0 : ℂ)⁻¹ • ((x 1 : ℂ) • T 0) := by rw [he2]
      _ = ((x 1 : ℂ) / (x 0 : ℂ)) • T 0 := by rw [smul_smul, div_eq_inv_mul]
  have hT2 : T 2 = ((x 2 : ℂ) / (x 0 : ℂ)) • T 0 := by
    calc
      T 2 = (x 0 : ℂ)⁻¹ • ((x 0 : ℂ) • T 2) := by
        rw [smul_smul, inv_mul_cancel₀ hx0c, one_smul]
      _ = (x 0 : ℂ)⁻¹ • ((x 2 : ℂ) • T 0) := by rw [he1]
      _ = ((x 2 : ℂ) / (x 0 : ℂ)) • T 0 := by rw [smul_smul, div_eq_inv_mul]
  have hcomm12 : T 1 * T 2 - T 2 * T 1 = 0 := by
    rw [hT1, hT2, smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm,
      smul_smul, mul_comm ((x 1 : ℂ) / (x 0 : ℂ)), sub_self]
  have hT0 : T 0 = 0 := by
    have h := IsSu2Representation.comm_12 (T := T)
    rw [hcomm12] at h
    calc
      T 0 = (2 * Complex.I)⁻¹ • ((2 * Complex.I) • T 0) := by
        rw [smul_smul, inv_mul_cancel₀ h2i, one_smul]
      _ = (2 * Complex.I)⁻¹ • 0 := by rw [← h]
      _ = 0 := smul_zero _
  exact IsSu2Representation.ne_zero T 0 hT0

/-- Faithfulness of any nontrivial $\mathfrak{su}(2)$ representation: `su2Comb T` is injective. -/
theorem su2Comb_injective [StarRing R] (T : Fin 3 → R) [IsSu2Representation T] :
    Function.Injective (su2Comb T) := by
  intro x y hxy
  have hdiff : su2Comb T (x - y) = 0 := by
    rw [su2Comb_sub, hxy, sub_self]
  set z : EuclideanSpace ℝ (Fin 3) := x - y
  have hz0 : z 0 = 0 := su2Comb_eq_zero_coord_zero T hdiff
  let z₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![z 1, z 2, z 0]
  have hz₁_comb : su2Comb (shiftSu2Rep T) z₁ = 0 := by
    rw [← hdiff]
    simp only [su2Comb_eq_sum]
    change (z 1 : ℂ) • T 1 + (z 2 : ℂ) • T 2 + (z 0 : ℂ) • T 0 =
      (z 0 : ℂ) • T 0 + (z 1 : ℂ) • T 1 + (z 2 : ℂ) • T 2
    abel
  have hz1 : z 1 = 0 :=
    @su2Comb_eq_zero_coord_zero R _ _ _ (shiftSu2Rep T) (isSu2Representation_shift T) z₁ hz₁_comb
  let z₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![z 2, z 0, z 1]
  have hz₂_comb : su2Comb (shiftSu2Rep (shiftSu2Rep T)) z₂ = 0 := by
    rw [← hdiff]
    simp only [su2Comb_eq_sum]
    change (z 2 : ℂ) • T 2 + (z 0 : ℂ) • T 0 + (z 1 : ℂ) • T 1 =
      (z 0 : ℂ) • T 0 + (z 1 : ℂ) • T 1 + (z 2 : ℂ) • T 2
    abel
  have hz2 : z 2 = 0 :=
    @su2Comb_eq_zero_coord_zero R _ _ _ (shiftSu2Rep (shiftSu2Rep T))
      (@isSu2Representation_shift R _ _ _ (shiftSu2Rep T) (isSu2Representation_shift T))
      z₂ hz₂_comb
  have hz : z = 0 := by
    ext i
    fin_cases i <;> assumption
  exact sub_eq_zero.mp hz

/-- Injectivity equivalence `su2Comb T x = su2Comb T y ↔ x = y`. -/
@[simp]
theorem su2Comb_eq_iff [StarRing R] (T : Fin 3 → R) [IsSu2Representation T]
    (x y : EuclideanSpace ℝ (Fin 3)) :
    su2Comb T x = su2Comb T y ↔ x = y :=
  (su2Comb_injective T).eq_iff

/-- Zero characterization `su2Comb T x = 0 ↔ x = 0`. -/
@[simp]
theorem su2Comb_eq_zero_iff [StarRing R] (T : Fin 3 → R) [IsSu2Representation T]
    (x : EuclideanSpace ℝ (Fin 3)) :
    su2Comb T x = 0 ↔ x = 0 := by
  simpa only [su2Comb_zero] using su2Comb_eq_iff T x 0

/-! ### Real Span and Lie Closure -/

/-- The real subspace `su2Span T` spanned by the generators `T 0, T 1, T 2`. -/
def su2Span (T : Fin 3 → R) : Submodule ℝ R :=
  LinearMap.range (su2CombL T)

/-- Definitional expansion of `su2Span`. -/
theorem su2Span_def (T : Fin 3 → R) :
    su2Span T = LinearMap.range (su2CombL T) :=
  rfl

/-- Membership characterization for `su2Span T`. -/
@[simp]
theorem mem_su2Span_iff (T : Fin 3 → R) (u : R) :
    u ∈ su2Span T ↔ ∃ x : EuclideanSpace ℝ (Fin 3), su2Comb T x = u :=
  Iff.rfl

/-- Every vector combination `su2Comb T x` lies in `su2Span T`. -/
theorem su2Comb_mem_su2Span (T : Fin 3 → R) (x : EuclideanSpace ℝ (Fin 3)) :
    su2Comb T x ∈ su2Span T :=
  ⟨x, rfl⟩

/-- Each generator `T a` lies in `su2Span T`. -/
theorem generator_mem_su2Span (T : Fin 3 → R) (a : Fin 3) :
    T a ∈ su2Span T := by
  refine ⟨EuclideanSpace.single a 1, ?_⟩
  simp

/-- The real subspace `su2Span T` is closed under the $\mathfrak{su}(2)$ bracket
`(u, v) ↦ (-i) • [u, v]`. -/
theorem lie_mem_su2Span [StarRing R] (T : Fin 3 → R) [IsSu2Representation T] {u v : R}
    (hu : u ∈ su2Span T) (hv : v ∈ su2Span T) :
    (-Complex.I) • (u * v - v * u) ∈ su2Span T := by
  rcases hu with ⟨x, rfl⟩
  rcases hv with ⟨y, rfl⟩
  refine ⟨(2 : ℝ) • cross3 x y, ?_⟩
  simp only [su2CombL_apply]
  rw [su2Comb_comm, smul_smul, su2Comb_smul_complex]
  have hc : (-Complex.I) * (2 * Complex.I) = ((2 : ℝ) : ℂ) := by
    calc
      (-Complex.I) * (2 * Complex.I) = -(2 * Complex.I ^ 2) := by ring
      _ = ((2 : ℝ) : ℂ) := by
        rw [Complex.I_sq]
        norm_num
  rw [hc]

end LinearComb

/-! ### Banach-Algebra Continuity, Adjoint Conjugation Series, and Rodrigues Formula -/

private lemma exp_conj_eq_tsum_of_iter {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] (y x : R) (w : ℕ → R)
    (hw0 : w 0 = x)
    (hw_succ : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) • w (n + 1) = y * w n - w n * y) :
    NormedSpace.exp y * x * NormedSpace.exp (-y) = ∑' n : ℕ, w n := by
  let A : R →L[ℝ] R := TauCeti.Lie.continuousCommutator ℝ y
  have hconj : NormedSpace.exp y * x * NormedSpace.exp (-y) = NormedSpace.exp A x :=
    (TauCeti.Lie.exp_continuousCommutator_apply y x).symm
  have hA : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • A ^ n) x) (NormedSpace.exp A x) :=
    hasSum_apply (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A) x
  have hiter : (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • A ^ n) x) = w := by
    ext n
    induction n with
    | zero => simp [hw0]
    | succ n ih =>
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hfac : ((n + 1).factorial : ℝ)⁻¹ = ((n + 1 : ℕ) : ℝ)⁻¹ * (n.factorial : ℝ)⁻¹ := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
      have hstep : ((n + 1).factorial : ℝ)⁻¹ • (A ^ (n + 1)) x =
          ((n + 1 : ℕ) : ℝ)⁻¹ • (y * w n - w n * y) := by
        rw [pow_succ', mul_apply_eq_comp, hfac, ← smul_smul, ← A.map_smul]
        change ((n + 1 : ℕ) : ℝ)⁻¹ • A (((n.factorial : ℝ)⁻¹ • A ^ n) x) =
          ((n + 1 : ℕ) : ℝ)⁻¹ • (y * w n - w n * y)
        rw [ih, TauCeti.Lie.continuousCommutator_apply]
      rw [smul_apply, hstep, ← hw_succ n, smul_smul, inv_mul_cancel₀ hn1, one_smul]
  rw [hiter] at hA
  rw [hconj, hA.tsum_eq]

section BanachAlgebra

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

/-- The real-linear map `su2CombL T` promoted to a continuous linear map via finite
dimensionality of `EuclideanSpace ℝ (Fin 3)`. -/
def su2CombCLM (T : Fin 3 → R) : EuclideanSpace ℝ (Fin 3) →L[ℝ] R :=
  (su2CombL T).toContinuousLinearMap

/-- Evaluation of `su2CombCLM`. -/
@[simp]
theorem su2CombCLM_apply (T : Fin 3 → R) (x : EuclideanSpace ℝ (Fin 3)) :
    su2CombCLM T x = su2Comb T x :=
  rfl

/-- `su2Comb T` is continuous. -/
theorem continuous_su2Comb (T : Fin 3 → R) : Continuous (su2Comb T) :=
  (su2CombCLM T).continuous

/-- Time derivative of `t ↦ su2Comb T (f t)`. -/
theorem hasDerivAt_su2Comb (T : Fin 3 → R) {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ su2Comb T (f s)) (su2Comb T f') t :=
  (su2CombCLM T).hasFDerivAt.comp_hasDerivAt t hf

/-- Real-analyticity at a point for `su2Comb T` composed with a real-analytic map. -/
theorem analyticAt_su2Comb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Fin 3 → R) {f : E → EuclideanSpace ℝ (Fin 3)} {x : E} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun t ↦ su2Comb T (f t)) x :=
  ((su2CombCLM T).analyticAt (f x)).comp hf

/-- Real-analyticity on an open neighborhood for `su2Comb T` composed with a real-analytic map. -/
theorem analyticOnNhd_su2Comb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Fin 3 → R) {f : E → EuclideanSpace ℝ (Fin 3)} {s : Set E}
    (hf : AnalyticOnNhd ℝ f s) :
    AnalyticOnNhd ℝ (fun t ↦ su2Comb T (f t)) s :=
  fun x hx ↦ analyticAt_su2Comb T (hf x hx)

/-- The finite-dimensional real subspace `su2Span T` is closed in `R`. -/
theorem isClosed_su2Span (T : Fin 3 → R) : IsClosed (su2Span T : Set R) := by
  rw [su2Span_def]
  exact (LinearMap.range (su2CombL T)).isClosed_of_finiteDimensional

section Complete

variable [CompleteSpace R]

/-- Rescaled adjoint conjugation series in a complex Banach algebra:
`exp ((γ * i) • (y · T)) * (x · T) * exp (-((γ * i) • (y · T))) =
  (∑' n, ((-2 * γ)^n / n!) • Λ_y^n(x)) · T`. -/
theorem exp_smul_I_su2Comb_conj_eq_tsum [StarRing R] (T : Fin 3 → R) [IsSu2Representation T]
    (γ : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    NormedSpace.exp ((γ * Complex.I) • su2Comb T y) * su2Comb T x *
        NormedSpace.exp (-((γ * Complex.I) • su2Comb T y)) =
      su2Comb T (∑' n : ℕ, ((-2 * γ) ^ n / (n.factorial : ℝ)) • cross3Iter y n x) := by
  let w : ℕ → R := fun n ↦ su2Comb T (((-2 * γ) ^ n / (n.factorial : ℝ)) • cross3Iter y n x)
  have hw0 : w 0 = su2Comb T x := by
    simp only [w, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, cross3Iter_zero, one_smul]
  have hw_succ : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) • w (n + 1) =
      ((γ * Complex.I) • su2Comb T y) * w n - w n * ((γ * Complex.I) • su2Comb T y) := by
    intro n
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hcoeff : ((n + 1 : ℕ) : ℝ) * ((-2 * γ) ^ (n + 1) / ((n + 1).factorial : ℝ)) =
        (-2 * γ) * ((-2 * γ) ^ n / (n.factorial : ℝ)) := by
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
      field_simp [hn1]
    have hlhs : ((n + 1 : ℕ) : ℝ) • w (n + 1) =
        su2Comb T (((-2 * γ) * ((-2 * γ) ^ n / (n.factorial : ℝ))) •
          cross3 y (cross3Iter y n x)) := by
      dsimp only [w]
      rw [← su2Comb_smul, smul_smul, hcoeff, cross3Iter_succ]
    have hrhs : ((γ * Complex.I) • su2Comb T y) * w n -
        w n * ((γ * Complex.I) • su2Comb T y) =
        su2Comb T (((-2 * γ) * ((-2 * γ) ^ n / (n.factorial : ℝ))) •
          cross3 y (cross3Iter y n x)) := by
      dsimp only [w]
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, su2Comb_comm, map_smul, smul_smul,
        su2Comb_smul_complex, su2Comb_smul_complex, smul_smul]
      congr 1
      have hI : (γ * Complex.I) * (2 * Complex.I) = ((-2 * γ : ℝ) : ℂ) := by
        calc
          (γ * Complex.I) * (2 * Complex.I) = 2 * γ * Complex.I ^ 2 := by ring
          _ = ((-2 * γ : ℝ) : ℂ) := by
            rw [Complex.I_sq]
            push_cast
            ring
      rw [hI, ← Complex.ofReal_mul]
    rw [hlhs, hrhs]
  have htsum : (∑' n : ℕ, w n) =
      su2Comb T (∑' n : ℕ, ((-2 * γ) ^ n / (n.factorial : ℝ)) • cross3Iter y n x) :=
    ((su2CombCLM T).map_tsum (summable_cross3Iter_series γ x y)).symm
  rw [← htsum]
  exact exp_conj_eq_tsum_of_iter ((γ * Complex.I) • su2Comb T y) (su2Comb T x) w hw0 hw_succ

/-- Degenerate `y = 0` case of rescaled adjoint conjugation. -/
theorem exp_smul_I_su2Comb_conj_zero [StarRing R] (T : Fin 3 → R) [IsSu2Representation T]
    (γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    NormedSpace.exp ((γ * Complex.I) • su2Comb T 0) * su2Comb T x *
        NormedSpace.exp (-((γ * Complex.I) • su2Comb T 0)) =
      su2Comb T x := by
  rw [exp_smul_I_su2Comb_conj_eq_tsum, tsum_cross3Iter_series_zero]

/-- General rescaled Rodrigues rotation formula for `y ≠ 0` and any `γ : ℝ`. -/
theorem exp_smul_I_su2Comb_conj_eq_rodrigues [StarRing R] (T : Fin 3 → R)
    [IsSu2Representation T] (γ : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) (hy : y ≠ 0) :
    NormedSpace.exp ((γ * Complex.I) • su2Comb T y) * su2Comb T x *
        NormedSpace.exp (-((γ * Complex.I) • su2Comb T y)) =
      su2Comb T (Real.cos (2 * γ * ‖y‖) • x +
        (Real.sin (2 * γ * ‖y‖) / ‖y‖) • cross3 x y +
        ((1 - Real.cos (2 * γ * ‖y‖)) / ‖y‖ ^ 2 * inner ℝ x y) • y) := by
  rw [exp_smul_I_su2Comb_conj_eq_tsum, tsum_cross3Iter_series_of_ne_zero γ x y hy]

/-- Degenerate `y = 0` case of unit-time adjoint conjugation. -/
theorem exp_I_su2Comb_conj_zero [StarRing R] (T : Fin 3 → R) [IsSu2Representation T]
    (x : EuclideanSpace ℝ (Fin 3)) :
    NormedSpace.exp (Complex.I • su2Comb T 0) * su2Comb T x *
        NormedSpace.exp (-(Complex.I • su2Comb T 0)) =
      su2Comb T x := by
  have h1 : ((1 : ℝ) : ℂ) * Complex.I = Complex.I := by
    rw [Complex.ofReal_one, one_mul]
  have h := exp_smul_I_su2Comb_conj_zero T 1 x
  rwa [h1] at h

/-- Rodrigues rotation formula for $\mathfrak{su}(2)$ representations when `y ≠ 0`:
`exp (i • (y · T)) * (x · T) * exp (-(i • (y · T)))` equals `(R_y x) · T`. -/
theorem exp_I_su2Comb_conj_eq_rodrigues [StarRing R] (T : Fin 3 → R) [IsSu2Representation T]
    (x y : EuclideanSpace ℝ (Fin 3)) (hy : y ≠ 0) :
    NormedSpace.exp (Complex.I • su2Comb T y) * su2Comb T x *
        NormedSpace.exp (-(Complex.I • su2Comb T y)) =
      su2Comb T (Real.cos (2 * ‖y‖) • x +
        (Real.sin (2 * ‖y‖) / ‖y‖) • cross3 x y +
        ((1 - Real.cos (2 * ‖y‖)) / ‖y‖ ^ 2 * inner ℝ x y) • y) := by
  have h1 : ((1 : ℝ) : ℂ) * Complex.I = Complex.I := by
    rw [Complex.ofReal_one, one_mul]
  have h2 : 2 * (1 : ℝ) * ‖y‖ = 2 * ‖y‖ := by ring
  have h := exp_smul_I_su2Comb_conj_eq_rodrigues T 1 x y hy
  rwa [h1, h2] at h

end Complete

end BanachAlgebra

end Papers.arxiv_2610_27979
