module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Guéant, "Convex Order Beyond
   Dimension One: Projection Tests, Counterexamples and Gaussian Mixtures", arXiv:2610.07404,
   https://arxiv.org/abs/2610.07404. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Polar
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Equiv
public import TauCeti.Topology.Algebra.UnitaryGroup
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Sequences
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Mixture Directional Functional and Planar Cholesky Change of Basis

This module provides the directional square-root objective, scalar square-root regularization,
and planar ($2 \times 2$) Cholesky change-of-basis theorem for two positive definite matrices.
The arbitrary-dimension inductive construction and the singular positive-semidefinite block
coupling equivalence live in `Papers/arxiv-2610.07404/MixtureCoupling.lean`.

## Main declarations

* `Papers.«arxiv-2610.07404».mixtureQuadObjective`: the directional functional
  $x \mapsto p \sqrt{\langle x, S_1 x \rangle} + (1 - p) \sqrt{\langle x, S_2 x \rangle}$.
* `Papers.«arxiv-2610.07404».sqrt_add_le_convex_combination`: preservation of scalar square-root
  convex-combination inequalities under additive regularization $\eta \ge 0$.
* `Papers.«arxiv-2610.07404».planarOrthogonalMatrix`: the $2 \times 2$ matrix $(u \ \ v)$ formed
  by two vectors in $\mathbb{R}^2$, orthogonal when $u, v \in \mathbb{S}^1$ satisfy
  $\langle u, v \rangle = 0$.
* `Papers.«arxiv-2610.07404».planarSecondDiag`: the explicit second diagonal coefficient $\beta$
  in the planar Cholesky convex combination.
* `Papers.«arxiv-2610.07404».planar_cholesky_diagonal` and
  `Papers.«arxiv-2610.07404».planar_cholesky_exists`: the planar change-of-basis theorem in both
  relational Cholesky form and `TauCeti.cholesky` form.

## Source correspondence

* Lemma 6 (Section 3.1, lines 1598–1821): `planar_cholesky_diagonal`, `planar_cholesky_exists`.
* Lemma 7 (Section 3.1, lines 1911–1936): `sqrt_add_le_convex_combination`.
-/

public section

noncomputable section

open Filter Matrix Metric Set
open scoped Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2610_07404

/-! ### 1. Mixture Directional Functional and Quadratic Form Helpers -/

lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, S.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ S *ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

lemma inner_toEuclideanLin_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (x y : EuclideanSpace ℝ ι) :
    ⟪x, S.toEuclideanLin y⟫ = ⟪y, S.toEuclideanLin x⟫ := by
  have hclm : ∀ u v : EuclideanSpace ℝ ι,
      ⟪u, S.toEuclideanLin v⟫ = ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) S v⟫ := by
    intro u v
    simp
  rw [hclm, hclm, ← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM, hS.eq,
    real_inner_comm]

lemma inner_toEuclideanLin_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (x : EuclideanSpace ℝ ι) :
    0 ≤ ⟪x, S.toEuclideanLin x⟫ := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  simpa using hS.dotProduct_mulVec_nonneg x.ofLp

lemma inner_toEuclideanLin_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    0 < ⟪x, S.toEuclideanLin x⟫ := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  have hx' : x.ofLp ≠ 0 := fun h ↦ hx (WithLp.ofLp_injective 2 h)
  simpa using hS.dotProduct_mulVec_pos hx'

private lemma continuous_inner_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) :
    Continuous fun x : EuclideanSpace ℝ ι ↦ ⟪x, S.toEuclideanLin x⟫ := by
  have hclm : (fun x : EuclideanSpace ℝ ι ↦ ⟪x, S.toEuclideanLin x⟫) =
      fun x ↦ ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) S x⟫ := by
    ext x
    simp
  rw [hclm]
  exact continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) S).continuous

/-- The directional square-root objective associated with two matrices $S_1, S_2$ and weight $p$:
$$f(x) = p \sqrt{\langle x, S_1 x \rangle} + (1 - p) \sqrt{\langle x, S_2 x \rangle}.$$ -/
noncomputable def mixtureQuadObjective {d : ℕ} (p : ℝ) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  p * Real.sqrt ⟪x, S₁.toEuclideanLin x⟫ + (1 - p) * Real.sqrt ⟪x, S₂.toEuclideanLin x⟫

theorem mixtureQuadObjective_def {d : ℕ} (p : ℝ) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    mixtureQuadObjective p S₁ S₂ = fun x ↦
      p * Real.sqrt ⟪x, S₁.toEuclideanLin x⟫ +
        (1 - p) * Real.sqrt ⟪x, S₂.toEuclideanLin x⟫ := by
  rfl

@[simp, grind =]
theorem mixtureQuadObjective_apply {d : ℕ} (p : ℝ) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    mixtureQuadObjective p S₁ S₂ x =
      p * Real.sqrt ⟪x, S₁.toEuclideanLin x⟫ +
        (1 - p) * Real.sqrt ⟪x, S₂.toEuclideanLin x⟫ := by
  rfl

/-- Continuity of the directional square-root objective on $\mathbb{R}^d$. -/
theorem continuous_mixtureQuadObjective {d : ℕ} (p : ℝ) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (mixtureQuadObjective p S₁ S₂) := by
  unfold mixtureQuadObjective
  exact (continuous_const.mul (Real.continuous_sqrt.comp (continuous_inner_toEuclideanLin S₁))).add
    (continuous_const.mul (Real.continuous_sqrt.comp (continuous_inner_toEuclideanLin S₂)))

/-- Positive homogeneity of degree $1$ (in absolute value) of `mixtureQuadObjective`:
$f(c x) = |c| f(x)$ for every $c \in \mathbb{R}$ and $x \in \mathbb{R}^d$. -/
theorem mixtureQuadObjective_smul {d : ℕ} (p : ℝ) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    mixtureQuadObjective p S₁ S₂ (c • x) = |c| * mixtureQuadObjective p S₁ S₂ x := by
  have hquad : ∀ S : Matrix (Fin d) (Fin d) ℝ,
      Real.sqrt ⟪c • x, S.toEuclideanLin (c • x)⟫ = |c| * Real.sqrt ⟪x, S.toEuclideanLin x⟫ := by
    intro S
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  simp only [mixtureQuadObjective_apply, hquad]
  ring

/-- Strict positivity of `mixtureQuadObjective` away from the origin for positive definite matrices
and mixing weight $p \in (0, 1)$. -/
theorem mixtureQuadObjective_pos {d : ℕ} {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    0 < mixtureQuadObjective p S₁ S₂ x := by
  have h1 : 0 < Real.sqrt ⟪x, S₁.toEuclideanLin x⟫ :=
    Real.sqrt_pos.mpr (inner_toEuclideanLin_pos hS₁ hx)
  have h2 : 0 < Real.sqrt ⟪x, S₂.toEuclideanLin x⟫ :=
    Real.sqrt_pos.mpr (inner_toEuclideanLin_pos hS₂ hx)
  have hp0 : 0 < p := hp.1
  have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
  rw [mixtureQuadObjective_apply]
  positivity

/-- Existence of a minimizer of `mixtureQuadObjective` on the unit sphere $\mathbb{S}^{d-1}$
whenever $d \ge 1$. -/
theorem exists_isMinOn_sphere_mixtureQuadObjective {d : ℕ} (hd : 1 ≤ d) (p : ℝ)
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    ∃ u ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      IsMinOn (mixtureQuadObjective p S₁ S₂) (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) u := by
  have hne : (sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty := by
    let i₀ : Fin d := ⟨0, by omega⟩
    refine ⟨EuclideanSpace.single i₀ 1, ?_⟩
    simp
  exact (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn hne
    (continuous_mixtureQuadObjective p S₁ S₂).continuousOn

/-! ### 2. Preservation Under Square-Root Regularization -/

/-- If $\sqrt{a} \le p \sqrt{b} + (1 - p) \sqrt{c}$ with $a, b, c \ge 0$ and $p \in [0, 1]$, then
$\sqrt{a + \eta} \le p \sqrt{b + \eta} + (1 - p) \sqrt{c + \eta}$ for every $\eta \ge 0$. -/
theorem sqrt_add_le_convex_combination {a b c p η : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : Real.sqrt a ≤ p * Real.sqrt b + (1 - p) * Real.sqrt c) (hη : 0 ≤ η) :
    Real.sqrt (a + η) ≤ p * Real.sqrt (b + η) + (1 - p) * Real.sqrt (c + η) := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hrhs_nonneg : 0 ≤ p * Real.sqrt (b + η) + (1 - p) * Real.sqrt (c + η) := by positivity
  rw [← Real.sqrt_sq hrhs_nonneg]
  refine Real.sqrt_le_sqrt ?_
  have hsq_a : a ≤ (p * Real.sqrt b + (1 - p) * Real.sqrt c) ^ 2 := by
    have h0 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
    have hmul : Real.sqrt a * Real.sqrt a ≤
        (p * Real.sqrt b + (1 - p) * Real.sqrt c) *
          (p * Real.sqrt b + (1 - p) * Real.sqrt c) :=
      mul_le_mul h h h0 (h0.trans h)
    rwa [Real.mul_self_sqrt ha, ← sq] at hmul
  have hcs : (Real.sqrt b * Real.sqrt c + η) ^ 2 ≤ (b + η) * (c + η) := by
    have hdiff : (b + η) * (c + η) - (Real.sqrt b * Real.sqrt c + η) ^ 2 =
        (Real.sqrt b - Real.sqrt c) ^ 2 * η := by
      have hsb : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb
      have hsc : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc
      nlinarith
    nlinarith [sq_nonneg (Real.sqrt b - Real.sqrt c)]
  have hcs_sqrt : Real.sqrt b * Real.sqrt c + η ≤ Real.sqrt (b + η) * Real.sqrt (c + η) := by
    have hl0 : 0 ≤ Real.sqrt b * Real.sqrt c + η := by positivity
    have hr0 : 0 ≤ Real.sqrt (b + η) * Real.sqrt (c + η) := by positivity
    rw [← Real.sqrt_sq hl0, ← Real.sqrt_sq hr0]
    refine Real.sqrt_le_sqrt ?_
    rwa [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  have hexp1 : (p * Real.sqrt b + (1 - p) * Real.sqrt c) ^ 2 + η =
      p ^ 2 * (b + η) + (1 - p) ^ 2 * (c + η) +
        2 * p * (1 - p) * (Real.sqrt b * Real.sqrt c + η) := by
    calc (p * Real.sqrt b + (1 - p) * Real.sqrt c) ^ 2 + η
        = p ^ 2 * Real.sqrt b ^ 2 + (1 - p) ^ 2 * Real.sqrt c ^ 2 +
            2 * p * (1 - p) * (Real.sqrt b * Real.sqrt c) +
            (p ^ 2 + (1 - p) ^ 2 + 2 * p * (1 - p)) * η := by ring
      _ = p ^ 2 * (b + η) + (1 - p) ^ 2 * (c + η) +
            2 * p * (1 - p) * (Real.sqrt b * Real.sqrt c + η) := by
          rw [Real.sq_sqrt hb, Real.sq_sqrt hc]
          ring
  have hexp2 : (p * Real.sqrt (b + η) + (1 - p) * Real.sqrt (c + η)) ^ 2 =
      p ^ 2 * (b + η) + (1 - p) ^ 2 * (c + η) +
        2 * p * (1 - p) * (Real.sqrt (b + η) * Real.sqrt (c + η)) := by
    calc (p * Real.sqrt (b + η) + (1 - p) * Real.sqrt (c + η)) ^ 2
        = p ^ 2 * Real.sqrt (b + η) ^ 2 + (1 - p) ^ 2 * Real.sqrt (c + η) ^ 2 +
            2 * p * (1 - p) * (Real.sqrt (b + η) * Real.sqrt (c + η)) := by ring
      _ = p ^ 2 * (b + η) + (1 - p) ^ 2 * (c + η) +
            2 * p * (1 - p) * (Real.sqrt (b + η) * Real.sqrt (c + η)) := by
          rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  have hprod : 0 ≤ 2 * p * (1 - p) := by positivity
  nlinarith

/-! ### 3. First- and Second-Order Optimality Along Orthonormal Circles -/

lemma sphere_curve_mem {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (huv : ⟪u, v⟫ = 0) (t : ℝ) :
    (Real.sqrt (1 + t ^ 2))⁻¹ • (u + t • v) ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  have hu_norm : ‖u‖ = 1 := by simpa using hu
  have hv_norm : ‖v‖ = 1 := by simpa using hv
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hnorm_sq : ‖u + t • v‖ ^ 2 = 1 + t ^ 2 := by
    rw [@norm_add_sq_real (EuclideanSpace ℝ (Fin d)), norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, hu_norm, hv_norm, real_inner_smul_right, huv]
    ring
  have hnorm : ‖u + t • v‖ = Real.sqrt (1 + t ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
  simp only [mem_sphere_iff_norm, sub_zero, norm_smul, Real.norm_eq_abs, hnorm,
    abs_inv, abs_of_pos (Real.sqrt_pos.mpr hpos)]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne'

private lemma hasDerivAt_quad_sqrt {a b c : ℝ} (hpos : ∀ t : ℝ, 0 < a + 2 * b * t + c * t ^ 2)
    (t : ℝ) :
    HasDerivAt (fun s ↦ Real.sqrt (a + 2 * b * s + c * s ^ 2))
      ((b + c * t) / Real.sqrt (a + 2 * b * t + c * t ^ 2)) t := by
  have hpoly : HasDerivAt (fun s ↦ a + 2 * b * s + c * s ^ 2) (2 * b + 2 * c * t) t := by
    have h1 : HasDerivAt (fun _ : ℝ ↦ a) 0 t := hasDerivAt_const t a
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * b * s) (2 * b * 1) t :=
      HasDerivAt.const_mul (2 * b) (hasDerivAt_id t)
    have h3 : HasDerivAt (fun s : ℝ ↦ c * s ^ 2) (c * ((2 : ℕ) * t ^ (2 - 1))) t :=
      HasDerivAt.const_mul c (hasDerivAt_pow 2 t)
    have hsum := HasDerivAt.add (HasDerivAt.add h1 h2) h3
    convert hsum using 1
    ring
  convert hpoly.sqrt (hpos t).ne' using 1
  have hne : Real.sqrt (a + 2 * b * t + c * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hpos t)).ne'
  field_simp

private lemma hasDerivAt_quad_sqrt_deriv {a b c : ℝ}
    (hpos : ∀ t : ℝ, 0 < a + 2 * b * t + c * t ^ 2) (t : ℝ) :
    HasDerivAt (fun s ↦ (b + c * s) / Real.sqrt (a + 2 * b * s + c * s ^ 2))
      ((a * c - b ^ 2) / (Real.sqrt (a + 2 * b * t + c * t ^ 2)) ^ 3) t := by
  have hnum : HasDerivAt (fun s : ℝ ↦ b + c * s) c t := by
    have hmul : HasDerivAt (fun s : ℝ ↦ c * s) (c * 1) t :=
      HasDerivAt.const_mul c (hasDerivAt_id t)
    rw [mul_one] at hmul
    exact hmul.const_add b
  have hden : HasDerivAt (fun s ↦ Real.sqrt (a + 2 * b * s + c * s ^ 2))
      ((b + c * t) / Real.sqrt (a + 2 * b * t + c * t ^ 2)) t := hasDerivAt_quad_sqrt hpos t
  have hqpos : 0 < a + 2 * b * t + c * t ^ 2 := hpos t
  have hsne : Real.sqrt (a + 2 * b * t + c * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
  have hquot : HasDerivAt (fun s ↦ (b + c * s) / Real.sqrt (a + 2 * b * s + c * s ^ 2))
      ((c * Real.sqrt (a + 2 * b * t + c * t ^ 2) -
        (b + c * t) * ((b + c * t) / Real.sqrt (a + 2 * b * t + c * t ^ 2))) /
        Real.sqrt (a + 2 * b * t + c * t ^ 2) ^ 2) t :=
    HasDerivAt.div hnum hden hsne
  convert hquot using 1
  set s := Real.sqrt (a + 2 * b * t + c * t ^ 2)
  have hs_ne : s ≠ 0 := hsne
  have hs_sq : s ^ 2 = a + 2 * b * t + c * t ^ 2 := Real.sq_sqrt hqpos.le
  field_simp [hs_ne]
  linear_combination -c * hs_sq

private lemma first_and_second_order_of_global_min {h h' h'' : ℝ → ℝ}
    (hh' : ∀ t, HasDerivAt h (h' t) t) (hh'' : ∀ t, HasDerivAt h' (h'' t) t)
    (hh''_cont : ContinuousAt h'' 0)
    (hmin : ∀ t : ℝ, h 0 * Real.sqrt (1 + t ^ 2) ≤ h t) :
    h' 0 = 0 ∧ h 0 ≤ h'' 0 := by
  have hp_one : ∀ s : ℝ, 0 < 1 + 2 * 0 * s + 1 * s ^ 2 := fun s ↦ by nlinarith [sq_nonneg s]
  have hd_s : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2)) (t / Real.sqrt (1 + t ^ 2)) t := by
    intro t
    simpa using hasDerivAt_quad_sqrt hp_one t
  have hd2_s : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ s / Real.sqrt (1 + s ^ 2))
        (1 / (Real.sqrt (1 + t ^ 2)) ^ 3) t := by
    intro t
    simpa using hasDerivAt_quad_sqrt_deriv hp_one t
  set φ : ℝ → ℝ := fun s ↦ h s - h 0 * Real.sqrt (1 + s ^ 2)
  set φ' : ℝ → ℝ := fun s ↦ h' s - h 0 * (s / Real.sqrt (1 + s ^ 2))
  set φ'' : ℝ → ℝ := fun s ↦ h'' s - h 0 * (1 / (Real.sqrt (1 + s ^ 2)) ^ 3)
  have hφ' : ∀ s, HasDerivAt φ (φ' s) s := fun s ↦
    HasDerivAt.sub (hh' s) (HasDerivAt.const_mul (h 0) (hd_s s))
  have hφ'' : ∀ s, HasDerivAt φ' (φ'' s) s := fun s ↦
    HasDerivAt.sub (hh'' s) (HasDerivAt.const_mul (h 0) (hd2_s s))
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ_nonneg : ∀ s, 0 ≤ φ s := fun s ↦ sub_nonneg.mpr (hmin s)
  have hφ_min : IsLocalMin φ 0 :=
    Filter.Eventually.of_forall fun s ↦ by rw [hφ0]; exact hφ_nonneg s
  have hφ'0 : φ' 0 = 0 := by
    have := hφ_min.deriv_eq_zero
    rwa [(hφ' 0).deriv] at this
  have hh'0 : h' 0 = 0 := by simpa [φ'] using hφ'0
  refine ⟨hh'0, ?_⟩
  by_contra hlt
  push Not at hlt
  have hφ''0 : φ'' 0 < 0 := by
    have : φ'' 0 = h'' 0 - h 0 := by simp [φ'']
    linarith
  have hφ''_cont : ContinuousAt φ'' 0 := by
    refine hh''_cont.sub (continuousAt_const.mul ?_)
    exact continuousAt_const.div
      ((Real.continuous_sqrt.comp (by fun_prop)).pow 3).continuousAt (by norm_num)
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), φ'' s < 0 := hφ''_cont.eventually (gt_mem_nhds hφ''0)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  set t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have ht_lt_δ : t < δ := half_lt_self hδ_pos
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope φ φ' ht_pos
    (fun s _ ↦ (hφ' s).continuousAt.continuousWithinAt) (fun s _ ↦ hφ' s)
  obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope φ' φ'' hc₁_mem.1
    (fun s _ ↦ (hφ'' s).continuousAt.continuousWithinAt) (fun s _ ↦ hφ'' s)
  have hc₂_neg : φ'' c₂ < 0 := by
    apply hδ
    rw [Real.dist_eq, sub_zero, abs_of_pos hc₂_mem.1]
    exact lt_trans hc₂_mem.2 (lt_trans hc₁_mem.2 ht_lt_δ)
  have hc₁_neg : φ' c₁ < 0 := by
    have hc₁_ne : c₁ ≠ 0 := hc₁_mem.1.ne'
    have h1 : φ' c₁ = φ'' c₂ * c₁ := by
      rw [hφ'0, sub_zero, sub_zero] at hc₂_eq
      field_simp at hc₂_eq
      linarith
    rw [h1]
    exact mul_neg_of_neg_of_pos hc₂_neg hc₁_mem.1
  have ht_neg : φ t < 0 := by
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have h1 : φ t = φ' c₁ * t := by
      rw [hφ0, sub_zero, sub_zero] at hc₁_eq
      field_simp at hc₁_eq
      linarith
    rw [h1]
    exact mul_neg_of_neg_of_pos hc₁_neg ht_pos
  exact (not_lt_of_ge (hφ_nonneg t)) ht_neg

lemma quad_along_line {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsHermitian)
    (u v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ⟪u + t • v, S.toEuclideanLin (u + t • v)⟫ =
      ⟪u, S.toEuclideanLin u⟫ + 2 * ⟪v, S.toEuclideanLin u⟫ * t +
        ⟪v, S.toEuclideanLin v⟫ * t ^ 2 := by
  rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    inner_toEuclideanLin_symm hS u v]
  ring

lemma circle_optimality_conditions {d : ℕ} {p : ℝ}
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (huv : ⟪u, v⟫ = 0)
    (hmin : ∀ t : ℝ, mixtureQuadObjective p S₁ S₂ u ≤
      mixtureQuadObjective p S₁ S₂ ((Real.sqrt (1 + t ^ 2))⁻¹ • (u + t • v))) :
    p * (⟪v, S₁.toEuclideanLin u⟫ / Real.sqrt ⟪u, S₁.toEuclideanLin u⟫) +
        (1 - p) * (⟪v, S₂.toEuclideanLin u⟫ / Real.sqrt ⟪u, S₂.toEuclideanLin u⟫) = 0 ∧
      mixtureQuadObjective p S₁ S₂ u ≤
        p * ((⟪u, S₁.toEuclideanLin u⟫ * ⟪v, S₁.toEuclideanLin v⟫ -
            ⟪v, S₁.toEuclideanLin u⟫ ^ 2) / (Real.sqrt ⟪u, S₁.toEuclideanLin u⟫) ^ 3) +
          (1 - p) * ((⟪u, S₂.toEuclideanLin u⟫ * ⟪v, S₂.toEuclideanLin v⟫ -
            ⟪v, S₂.toEuclideanLin u⟫ ^ 2) / (Real.sqrt ⟪u, S₂.toEuclideanLin u⟫) ^ 3) := by
  have hu_norm : ‖u‖ = 1 := by simpa using hu
  have hv_norm : ‖v‖ = 1 := by simpa using hv
  have hutv_ne : ∀ t : ℝ, u + t • v ≠ 0 := by
    intro t ht0
    have h0 : ‖u + t • v‖ ^ 2 = 0 := by rw [ht0, norm_zero, sq, mul_zero]
    rw [@norm_add_sq_real (EuclideanSpace ℝ (Fin d)), norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, hu_norm, hv_norm, real_inner_smul_right, huv] at h0
    nlinarith [sq_nonneg t]
  set a₁ := ⟪u, S₁.toEuclideanLin u⟫
  set b₁ := ⟪v, S₁.toEuclideanLin u⟫
  set c₁ := ⟪v, S₁.toEuclideanLin v⟫
  set a₂ := ⟪u, S₂.toEuclideanLin u⟫
  set b₂ := ⟪v, S₂.toEuclideanLin u⟫
  set c₂ := ⟪v, S₂.toEuclideanLin v⟫
  have hq₁_pos : ∀ t : ℝ, 0 < a₁ + 2 * b₁ * t + c₁ * t ^ 2 := by
    intro t
    rw [← quad_along_line hS₁.isHermitian u v t]
    exact inner_toEuclideanLin_pos hS₁ (hutv_ne t)
  have hq₂_pos : ∀ t : ℝ, 0 < a₂ + 2 * b₂ * t + c₂ * t ^ 2 := by
    intro t
    rw [← quad_along_line hS₂.isHermitian u v t]
    exact inner_toEuclideanLin_pos hS₂ (hutv_ne t)
  set h : ℝ → ℝ := fun t ↦
    p * Real.sqrt (a₁ + 2 * b₁ * t + c₁ * t ^ 2) +
      (1 - p) * Real.sqrt (a₂ + 2 * b₂ * t + c₂ * t ^ 2)
  set h' : ℝ → ℝ := fun t ↦
    p * ((b₁ + c₁ * t) / Real.sqrt (a₁ + 2 * b₁ * t + c₁ * t ^ 2)) +
      (1 - p) * ((b₂ + c₂ * t) / Real.sqrt (a₂ + 2 * b₂ * t + c₂ * t ^ 2))
  set h'' : ℝ → ℝ := fun t ↦
    p * ((a₁ * c₁ - b₁ ^ 2) / (Real.sqrt (a₁ + 2 * b₁ * t + c₁ * t ^ 2)) ^ 3) +
      (1 - p) * ((a₂ * c₂ - b₂ ^ 2) / (Real.sqrt (a₂ + 2 * b₂ * t + c₂ * t ^ 2)) ^ 3)
  have hh' : ∀ t, HasDerivAt h (h' t) t := fun t ↦
    ((hasDerivAt_quad_sqrt hq₁_pos t).const_mul p).add
      ((hasDerivAt_quad_sqrt hq₂_pos t).const_mul (1 - p))
  have hh'' : ∀ t, HasDerivAt h' (h'' t) t := fun t ↦
    ((hasDerivAt_quad_sqrt_deriv hq₁_pos t).const_mul p).add
      ((hasDerivAt_quad_sqrt_deriv hq₂_pos t).const_mul (1 - p))
  have hh''_cont : ContinuousAt h'' 0 := by
    have hc1 : ContinuousAt
        (fun t : ℝ ↦ (Real.sqrt (a₁ + 2 * b₁ * t + c₁ * t ^ 2)) ^ 3) 0 :=
      ((Real.continuous_sqrt.comp (by fun_prop)).pow 3).continuousAt
    have hc2 : ContinuousAt
        (fun t : ℝ ↦ (Real.sqrt (a₂ + 2 * b₂ * t + c₂ * t ^ 2)) ^ 3) 0 :=
      ((Real.continuous_sqrt.comp (by fun_prop)).pow 3).continuousAt
    have hne1 : (Real.sqrt (a₁ + 2 * b₁ * 0 + c₁ * 0 ^ 2)) ^ 3 ≠ 0 :=
      pow_ne_zero 3 (Real.sqrt_pos.mpr (hq₁_pos 0)).ne'
    have hne2 : (Real.sqrt (a₂ + 2 * b₂ * 0 + c₂ * 0 ^ 2)) ^ 3 ≠ 0 :=
      pow_ne_zero 3 (Real.sqrt_pos.mpr (hq₂_pos 0)).ne'
    exact (continuousAt_const.mul (continuousAt_const.div hc1 hne1)).add
      (continuousAt_const.mul (continuousAt_const.div hc2 hne2))
  have hh_eq : ∀ t : ℝ, h t = mixtureQuadObjective p S₁ S₂ (u + t • v) := by
    intro t
    simp only [h, mixtureQuadObjective_apply, quad_along_line hS₁.isHermitian u v t,
      quad_along_line hS₂.isHermitian u v t, a₁, b₁, c₁, a₂, b₂, c₂]
  have hh0 : h 0 = mixtureQuadObjective p S₁ S₂ u := by
    simpa using hh_eq 0
  have hmin_h : ∀ t : ℝ, h 0 * Real.sqrt (1 + t ^ 2) ≤ h t := by
    intro t
    have hs_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hm := hmin t
    rw [mixtureQuadObjective_smul, abs_inv, abs_of_pos hs_pos] at hm
    have hm' : mixtureQuadObjective p S₁ S₂ u * Real.sqrt (1 + t ^ 2) ≤
        mixtureQuadObjective p S₁ S₂ (u + t • v) := by
      have := mul_le_mul_of_nonneg_left hm hs_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul, mul_comm] at this
    rwa [hh0, hh_eq t]
  obtain ⟨h1, h2⟩ := first_and_second_order_of_global_min hh' hh'' hh''_cont hmin_h
  refine ⟨?_, ?_⟩
  · simpa [h'] using h1
  · simpa [hh0, h''] using h2

/-! ### 4. Planar Change of Basis and Explicit 2×2 Cholesky Combination -/

/-- The $2 \times 2$ matrix $(u \ \ v)$ whose columns are $u, v \in \mathbb{R}^2$. -/
def planarOrthogonalMatrix (u v : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if (j : ℕ) = 0 then u i else v i

theorem planarOrthogonalMatrix_def (u v : EuclideanSpace ℝ (Fin 2)) :
    planarOrthogonalMatrix u v =
      Matrix.of fun i (j : Fin 2) ↦ if (j : ℕ) = 0 then u i else v i := by
  rfl

@[simp, grind =]
theorem planarOrthogonalMatrix_apply (u v : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    planarOrthogonalMatrix u v i j = if (j : ℕ) = 0 then u i else v i := by
  rfl

private lemma planarOrthogonalMatrix_toEuclideanLin (u v : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    (planarOrthogonalMatrix u v).toEuclideanLin x = x 0 • u + x 1 • v := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

/-- When $u, v \in \mathbb{S}^1$ are orthogonal unit vectors, `planarOrthogonalMatrix u v` belongs
to the orthogonal group $\mathcal{O}_2$. -/
theorem planarOrthogonalMatrix_mem_orthogonalGroup {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (huv : ⟪u, v⟫ = 0) :
    planarOrthogonalMatrix u v ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  have hu_norm : ∑ k : Fin 2, u k * u k = 1 := by
    have hn : ‖u‖ ^ 2 = 1 := by simp [mem_sphere_zero_iff_norm.mp hu]
    rw [EuclideanSpace.norm_sq_eq] at hn
    simpa [Real.norm_eq_abs, sq_abs, sq] using hn
  have hv_norm : ∑ k : Fin 2, v k * v k = 1 := by
    have hn : ‖v‖ ^ 2 = 1 := by simp [mem_sphere_zero_iff_norm.mp hv]
    rw [EuclideanSpace.norm_sq_eq] at hn
    simpa [Real.norm_eq_abs, sq_abs, sq] using hn
  have huv_sum : ∑ k : Fin 2, u k * v k = 0 := by
    simpa [PiLp.inner_apply, mul_comm] using huv
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [Matrix.mul_apply, planarOrthogonalMatrix] using hu_norm
  · simpa [Matrix.mul_apply, planarOrthogonalMatrix] using huv_sum
  · have : ∑ k : Fin 2, v k * u k = 0 := by simpa [mul_comm] using huv_sum
    simpa [Matrix.mul_apply, planarOrthogonalMatrix] using this
  · simpa [Matrix.mul_apply, planarOrthogonalMatrix] using hv_norm

/-- The explicit second diagonal entry $\beta$ in the planar Cholesky convex combination:
$$\beta = p \sqrt{\langle v, S_1 v \rangle -
  \frac{\langle v, S_1 u \rangle^2}{\langle u, S_1 u \rangle}} +
(1 - p) \sqrt{\langle v, S_2 v \rangle -
  \frac{\langle v, S_2 u \rangle^2}{\langle u, S_2 u \rangle}}.$$ -/
noncomputable def planarSecondDiag {d : ℕ} (p : ℝ) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  p * Real.sqrt (⟪v, S₁.toEuclideanLin v⟫ -
      ⟪v, S₁.toEuclideanLin u⟫ ^ 2 / ⟪u, S₁.toEuclideanLin u⟫) +
    (1 - p) * Real.sqrt (⟪v, S₂.toEuclideanLin v⟫ -
      ⟪v, S₂.toEuclideanLin u⟫ ^ 2 / ⟪u, S₂.toEuclideanLin u⟫)

theorem planarSecondDiag_def {d : ℕ} (p : ℝ) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    planarSecondDiag p S₁ S₂ u v =
      p * Real.sqrt (⟪v, S₁.toEuclideanLin v⟫ -
          ⟪v, S₁.toEuclideanLin u⟫ ^ 2 / ⟪u, S₁.toEuclideanLin u⟫) +
        (1 - p) * Real.sqrt (⟪v, S₂.toEuclideanLin v⟫ -
          ⟪v, S₂.toEuclideanLin u⟫ ^ 2 / ⟪u, S₂.toEuclideanLin u⟫) := by
  rfl

@[simp, grind =]
theorem planarSecondDiag_apply {d : ℕ} (p : ℝ) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    planarSecondDiag p S₁ S₂ u v =
      p * Real.sqrt (⟪v, S₁.toEuclideanLin v⟫ -
          ⟪v, S₁.toEuclideanLin u⟫ ^ 2 / ⟪u, S₁.toEuclideanLin u⟫) +
        (1 - p) * Real.sqrt (⟪v, S₂.toEuclideanLin v⟫ -
          ⟪v, S₂.toEuclideanLin u⟫ ^ 2 / ⟪u, S₂.toEuclideanLin u⟫) := by
  rfl

private noncomputable def explicitPlanarCholesky {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 then
      if (j : ℕ) = 0 then Real.sqrt ⟪u, S.toEuclideanLin u⟫ else 0
    else
      if (j : ℕ) = 0 then ⟪v, S.toEuclideanLin u⟫ / Real.sqrt ⟪u, S.toEuclideanLin u⟫
      else Real.sqrt (⟪v, S.toEuclideanLin v⟫ -
        ⟪v, S.toEuclideanLin u⟫ ^ 2 / ⟪u, S.toEuclideanLin u⟫)

lemma schur_scalar_pos {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (huv : ⟪u, v⟫ = 0) :
    0 < ⟪v, S.toEuclideanLin v⟫ -
      ⟪v, S.toEuclideanLin u⟫ ^ 2 / ⟪u, S.toEuclideanLin u⟫ := by
  have hu_ne : u ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨u, hu⟩
  have ha_pos : 0 < ⟪u, S.toEuclideanLin u⟫ := inner_toEuclideanLin_pos hS hu_ne
  set t : ℝ := -⟪v, S.toEuclideanLin u⟫ / ⟪u, S.toEuclideanLin u⟫
  have hw_ne : v + t • u ≠ 0 := by
    intro hw0
    have hv_norm : ‖v‖ = 1 := by simpa using hv
    have hin : ⟪v, v + t • u⟫ = 0 := by rw [hw0, inner_zero_right]
    have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv]
    rw [inner_add_right, real_inner_smul_right, hvu, mul_zero, add_zero,
      real_inner_self_eq_norm_sq, hv_norm] at hin
    norm_num at hin
  have hw_pos : 0 < ⟪v + t • u, S.toEuclideanLin (v + t • u)⟫ :=
    inner_toEuclideanLin_pos hS hw_ne
  rw [quad_along_line hS.isHermitian v u t, inner_toEuclideanLin_symm hS.isHermitian u v] at hw_pos
  have heq : ⟪v, S.toEuclideanLin v⟫ + 2 * ⟪v, S.toEuclideanLin u⟫ * t +
      ⟪u, S.toEuclideanLin u⟫ * t ^ 2 =
      ⟪v, S.toEuclideanLin v⟫ - ⟪v, S.toEuclideanLin u⟫ ^ 2 / ⟪u, S.toEuclideanLin u⟫ := by
    dsimp [t]
    have hne : ⟪u, S.toEuclideanLin u⟫ ≠ 0 := ha_pos.ne'
    field_simp
    ring
  rwa [heq] at hw_pos

private lemma explicitPlanarCholesky_props {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (huv : ⟪u, v⟫ = 0) :
    let L := explicitPlanarCholesky S u v
    let O := planarOrthogonalMatrix u v
    L.IsLowerTriangular ∧ (∀ k, 0 < L k k) ∧ L * Lᵀ = Oᵀ * S * O := by
  intro L O
  have hu_ne : u ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨u, hu⟩
  have ha_pos : 0 < ⟪u, S.toEuclideanLin u⟫ := inner_toEuclideanLin_pos hS hu_ne
  have hschur_pos := schur_scalar_pos hS hu hv huv
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · rfl
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  · intro k
    fin_cases k
    · simpa [L, explicitPlanarCholesky] using Real.sqrt_pos.mpr ha_pos
    · simpa [L, explicitPlanarCholesky] using Real.sqrt_pos.mpr hschur_pos
  · have hOSO : ∀ i j : Fin 2, (Oᵀ * S * O) i j =
        ⟪O.toEuclideanLin (EuclideanSpace.single i 1),
          S.toEuclideanLin (O.toEuclideanLin (EuclideanSpace.single j 1))⟫ := by
      intro i j
      have hcol : ∀ k : Fin 2,
          (O.toEuclideanLin (EuclideanSpace.single k 1)).ofLp = fun r ↦ O r k := by
        intro k
        ext r
        simp [Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single]
      rw [inner_toEuclideanLin_eq_dotProduct, hcol i, hcol j]
      simp [Matrix.mul_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    have he0 : O.toEuclideanLin (EuclideanSpace.single 0 1) = u := by
      rw [planarOrthogonalMatrix_toEuclideanLin]
      simp [EuclideanSpace.single]
    have he1 : O.toEuclideanLin (EuclideanSpace.single 1 1) = v := by
      rw [planarOrthogonalMatrix_toEuclideanLin]
      simp [EuclideanSpace.single]
    have hsq_a : Real.sqrt ⟪u, S.toEuclideanLin u⟫ * Real.sqrt ⟪u, S.toEuclideanLin u⟫ =
        ⟪u, S.toEuclideanLin u⟫ := Real.mul_self_sqrt ha_pos.le
    have hsq_s : Real.sqrt (⟪v, S.toEuclideanLin v⟫ -
          ⟪v, S.toEuclideanLin u⟫ ^ 2 / ⟪u, S.toEuclideanLin u⟫) *
        Real.sqrt (⟪v, S.toEuclideanLin v⟫ -
          ⟪v, S.toEuclideanLin u⟫ ^ 2 / ⟪u, S.toEuclideanLin u⟫) =
        ⟪v, S.toEuclideanLin v⟫ -
          ⟪v, S.toEuclideanLin u⟫ ^ 2 / ⟪u, S.toEuclideanLin u⟫ :=
      Real.mul_self_sqrt hschur_pos.le
    have hne : Real.sqrt ⟪u, S.toEuclideanLin u⟫ ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
    ext i j
    fin_cases i <;> fin_cases j
    · change (L * Lᵀ) 0 0 = (Oᵀ * S * O) 0 0
      rw [hOSO 0 0, he0]
      simp [L, explicitPlanarCholesky, Matrix.mul_apply, hsq_a]
    · change (L * Lᵀ) 0 1 = (Oᵀ * S * O) 0 1
      rw [hOSO 0 1, he0, he1, inner_toEuclideanLin_symm hS.isHermitian u v]
      simp only [L, explicitPlanarCholesky, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, Matrix.of_apply, Fin.val_zero, Fin.val_one, ↓reduceIte,
        one_ne_zero]
      rw [zero_mul, add_zero]
      exact mul_div_cancel₀ _ hne
    · change (L * Lᵀ) 1 0 = (Oᵀ * S * O) 1 0
      rw [hOSO 1 0, he1, he0]
      simp only [L, explicitPlanarCholesky, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, Matrix.of_apply, Fin.val_zero, Fin.val_one, ↓reduceIte,
        one_ne_zero]
      rw [mul_zero, add_zero]
      exact div_mul_cancel₀ _ hne
    · change (L * Lᵀ) 1 1 = (Oᵀ * S * O) 1 1
      rw [hOSO 1 1, he1]
      simp only [L, explicitPlanarCholesky, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, Matrix.of_apply, Fin.val_zero, Fin.val_one, ↓reduceIte,
        one_ne_zero, hsq_s]
      rw [← sq]
      have hsq2 : (⟪v, S.toEuclideanLin u⟫ / Real.sqrt ⟪u, S.toEuclideanLin u⟫) ^ 2 =
          ⟪v, S.toEuclideanLin u⟫ ^ 2 / ⟪u, S.toEuclideanLin u⟫ := by
        rw [div_pow, Real.sq_sqrt ha_pos.le]
      rw [hsq2]
      ring

private lemma quad_planar_combo {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (huv : ⟪u, v⟫ = 0)
    (x₁ x₂ : ℝ) :
    let r₁ := Real.sqrt ⟪u, S.toEuclideanLin u⟫
    let s := ⟪v, S.toEuclideanLin u⟫ / r₁
    let r₂ := Real.sqrt (⟪v, S.toEuclideanLin v⟫ -
      ⟪v, S.toEuclideanLin u⟫ ^ 2 / ⟪u, S.toEuclideanLin u⟫)
    ⟪x₁ • u + x₂ • v, S.toEuclideanLin (x₁ • u + x₂ • v)⟫ =
      (r₁ * x₁ + s * x₂) ^ 2 + (r₂ * x₂) ^ 2 := by
  intro r₁ s r₂
  have hu_ne : u ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨u, hu⟩
  have ha_pos : 0 < ⟪u, S.toEuclideanLin u⟫ := inner_toEuclideanLin_pos hS hu_ne
  have hd_pos : 0 < ⟪v, S.toEuclideanLin v⟫ -
      ⟪v, S.toEuclideanLin u⟫ ^ 2 / ⟪u, S.toEuclideanLin u⟫ := schur_scalar_pos hS hu hv huv
  have hr₁ : 0 < r₁ := Real.sqrt_pos.mpr ha_pos
  have hr₁_sq : r₁ ^ 2 = ⟪u, S.toEuclideanLin u⟫ := Real.sq_sqrt ha_pos.le
  have hr₂_sq : r₂ ^ 2 = ⟪v, S.toEuclideanLin v⟫ -
      ⟪v, S.toEuclideanLin u⟫ ^ 2 / ⟪u, S.toEuclideanLin u⟫ := Real.sq_sqrt hd_pos.le
  have hs_r₁ : r₁ * s = ⟪v, S.toEuclideanLin u⟫ := mul_div_cancel₀ _ hr₁.ne'
  have hs_sq : s ^ 2 = ⟪v, S.toEuclideanLin u⟫ ^ 2 / ⟪u, S.toEuclideanLin u⟫ := by
    dsimp [s]
    rw [div_pow, hr₁_sq]
  rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    inner_toEuclideanLin_symm hS.isHermitian u v]
  calc x₁ * (x₁ * ⟪u, S.toEuclideanLin u⟫) + x₁ * (x₂ * ⟪v, S.toEuclideanLin u⟫) +
        (x₂ * (x₁ * ⟪v, S.toEuclideanLin u⟫) + x₂ * (x₂ * ⟪v, S.toEuclideanLin v⟫))
      = r₁ ^ 2 * x₁ ^ 2 + 2 * (r₁ * s) * x₁ * x₂ + (s ^ 2 + r₂ ^ 2) * x₂ ^ 2 := by
          rw [hr₁_sq, hs_r₁, hs_sq, hr₂_sq]; ring
    _ = (r₁ * x₁ + s * x₂) ^ 2 + (r₂ * x₂) ^ 2 := by ring

/-- Orthonormal-plane inequality: if $u, v \in \mathbb{S}^{d-1}$ are orthogonal unit vectors and
$u$ minimizes `mixtureQuadObjective p S₁ S₂` on the unit circle of $\mathrm{span}(u, v)$, then
`mixtureQuadObjective p S₁ S₂ u ≤ planarSecondDiag p S₁ S₂ u v`. -/
lemma mixtureQuadObjective_le_planarSecondDiag {d : ℕ} {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (huv : ⟪u, v⟫ = 0)
    (hmin_plane : ∀ x₁ x₂ : ℝ, x₁ ^ 2 + x₂ ^ 2 = 1 →
      mixtureQuadObjective p S₁ S₂ u ≤ mixtureQuadObjective p S₁ S₂ (x₁ • u + x₂ • v)) :
    mixtureQuadObjective p S₁ S₂ u ≤ planarSecondDiag p S₁ S₂ u v := by
  have hmin_circle : ∀ t : ℝ, mixtureQuadObjective p S₁ S₂ u ≤
      mixtureQuadObjective p S₁ S₂ ((Real.sqrt (1 + t ^ 2))⁻¹ • (u + t • v)) := by
    intro t
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hlin : (Real.sqrt (1 + t ^ 2))⁻¹ • (u + t • v) =
        (Real.sqrt (1 + t ^ 2))⁻¹ • u + ((Real.sqrt (1 + t ^ 2))⁻¹ * t) • v := by
      rw [smul_add, smul_smul]
    rw [hlin]
    apply hmin_plane
    have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hpos.le
    have hne : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp
    linarith
  obtain ⟨hfoc, hsoc⟩ := circle_optimality_conditions hS₁ hS₂ hu hv huv hmin_circle
  have hu_ne : u ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨u, hu⟩
  have ha₁_pos : 0 < ⟪u, S₁.toEuclideanLin u⟫ := inner_toEuclideanLin_pos hS₁ hu_ne
  have ha₂_pos : 0 < ⟪u, S₂.toEuclideanLin u⟫ := inner_toEuclideanLin_pos hS₂ hu_ne
  have hd₁_pos := schur_scalar_pos hS₁ hu hv huv
  have hd₂_pos := schur_scalar_pos hS₂ hu hv huv
  set r₁ := Real.sqrt ⟪u, S₁.toEuclideanLin u⟫
  set s₁ := ⟪v, S₁.toEuclideanLin u⟫ / r₁
  set r₂ := Real.sqrt (⟪v, S₁.toEuclideanLin v⟫ -
    ⟪v, S₁.toEuclideanLin u⟫ ^ 2 / ⟪u, S₁.toEuclideanLin u⟫)
  set t₁ := Real.sqrt ⟪u, S₂.toEuclideanLin u⟫
  set s₂ := ⟪v, S₂.toEuclideanLin u⟫ / t₁
  set t₂ := Real.sqrt (⟪v, S₂.toEuclideanLin v⟫ -
    ⟪v, S₂.toEuclideanLin u⟫ ^ 2 / ⟪u, S₂.toEuclideanLin u⟫)
  have hr₁ : 0 < r₁ := Real.sqrt_pos.mpr ha₁_pos
  have hr₂ : 0 < r₂ := Real.sqrt_pos.mpr hd₁_pos
  have ht₁ : 0 < t₁ := Real.sqrt_pos.mpr ha₂_pos
  have ht₂ : 0 < t₂ := Real.sqrt_pos.mpr hd₂_pos
  set α := mixtureQuadObjective p S₁ S₂ u
  set β := planarSecondDiag p S₁ S₂ u v
  have hα_eq : α = p * r₁ + (1 - p) * t₁ := rfl
  have hβ_eq : β = p * r₂ + (1 - p) * t₂ := rfl
  have hα_pos : 0 < α := by rw [hα_eq]; have := hp.1; have := hp.2; positivity
  have hβ_pos : 0 < β := by rw [hβ_eq]; have := hp.1; have := hp.2; positivity
  have hhom_min : ∀ x₁ x₂ : ℝ,
      α * Real.sqrt (x₁ ^ 2 + x₂ ^ 2) ≤
        p * Real.sqrt ((r₁ * x₁ + s₁ * x₂) ^ 2 + (r₂ * x₂) ^ 2) +
          (1 - p) * Real.sqrt ((t₁ * x₁ + s₂ * x₂) ^ 2 + (t₂ * x₂) ^ 2) := by
    intro x₁ x₂
    by_cases hr0 : x₁ ^ 2 + x₂ ^ 2 = 0
    · have hx₁ : x₁ = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg x₂]
      have hx₂ : x₂ = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg x₂]
      simp [hx₁, hx₂]
    · have hr_pos : 0 < x₁ ^ 2 + x₂ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hr0)
      set ρ := Real.sqrt (x₁ ^ 2 + x₂ ^ 2)
      have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hr_pos
      have hunit : (x₁ / ρ) ^ 2 + (x₂ / ρ) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hr_pos.le, div_self hr_pos.ne']
      have hm := hmin_plane (x₁ / ρ) (x₂ / ρ) hunit
      have hscale : (x₁ / ρ) • u + (x₂ / ρ) • v = ρ⁻¹ • (x₁ • u + x₂ • v) := by
        rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
      rw [hscale, mixtureQuadObjective_smul, abs_inv, abs_of_pos hρ_pos] at hm
      have hm' := mul_le_mul_of_nonneg_left hm hρ_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul, mul_comm] at hm'
      have hq1 := quad_planar_combo hS₁ hu hv huv x₁ x₂
      have hq2 := quad_planar_combo hS₂ hu hv huv x₁ x₂
      simpa only [α, ρ, mixtureQuadObjective_apply, hq1, hq2] using hm'
  by_cases h_eq : r₁ * t₂ = t₁ * r₂
  · have hβ_mul : β * r₁ = r₂ * α := by
      rw [hβ_eq, hα_eq]
      linear_combination (1 - p) * h_eq
    have hr₂_eq : r₂ = (β / α) * r₁ := by
      have : r₂ * α = β * r₁ := hβ_mul.symm
      field_simp [hα_pos.ne']
      linarith
    have ht₂_eq : t₂ = (β / α) * t₁ := by
      have h1 : r₁ * (t₂ * α) = r₁ * (β * t₁) := by
        calc r₁ * (t₂ * α) = (r₁ * t₂) * α := by ring
          _ = (t₁ * r₂) * α := by rw [h_eq]
          _ = t₁ * (r₂ * α) := by ring
          _ = t₁ * (β * r₁) := by rw [hβ_mul]
          _ = r₁ * (β * t₁) := by ring
      have h2 : t₂ * α = β * t₁ := mul_left_cancel₀ hr₁.ne' h1
      field_simp [hα_pos.ne']
      linarith
    have hterm1 : (⟪u, S₁.toEuclideanLin u⟫ * ⟪v, S₁.toEuclideanLin v⟫ -
        ⟪v, S₁.toEuclideanLin u⟫ ^ 2) / r₁ ^ 3 = (β / α) ^ 2 * r₁ := by
      have hr₁_sq : r₁ ^ 2 = ⟪u, S₁.toEuclideanLin u⟫ := Real.sq_sqrt ha₁_pos.le
      have hr₂_sq : r₂ ^ 2 = ⟪v, S₁.toEuclideanLin v⟫ -
          ⟪v, S₁.toEuclideanLin u⟫ ^ 2 / ⟪u, S₁.toEuclideanLin u⟫ := Real.sq_sqrt hd₁_pos.le
      have hnum_eq : ⟪u, S₁.toEuclideanLin u⟫ * ⟪v, S₁.toEuclideanLin v⟫ -
          ⟪v, S₁.toEuclideanLin u⟫ ^ 2 = r₁ ^ 2 * r₂ ^ 2 := by
        rw [hr₂_sq, ← hr₁_sq]
        field_simp [hr₁.ne']
      rw [hnum_eq, hr₂_eq]
      field_simp [hr₁.ne']
    have hterm2 : (⟪u, S₂.toEuclideanLin u⟫ * ⟪v, S₂.toEuclideanLin v⟫ -
        ⟪v, S₂.toEuclideanLin u⟫ ^ 2) / t₁ ^ 3 = (β / α) ^ 2 * t₁ := by
      have ht₁_sq : t₁ ^ 2 = ⟪u, S₂.toEuclideanLin u⟫ := Real.sq_sqrt ha₂_pos.le
      have ht₂_sq : t₂ ^ 2 = ⟪v, S₂.toEuclideanLin v⟫ -
          ⟪v, S₂.toEuclideanLin u⟫ ^ 2 / ⟪u, S₂.toEuclideanLin u⟫ := Real.sq_sqrt hd₂_pos.le
      have hnum_eq : ⟪u, S₂.toEuclideanLin u⟫ * ⟪v, S₂.toEuclideanLin v⟫ -
          ⟪v, S₂.toEuclideanLin u⟫ ^ 2 = t₁ ^ 2 * t₂ ^ 2 := by
        rw [ht₂_sq, ← ht₁_sq]
        field_simp [ht₁.ne']
      rw [hnum_eq, ht₂_eq]
      field_simp [ht₁.ne']
    have hsoc' : α ≤ (β / α) ^ 2 * α := by
      calc α ≤ p * ((⟪u, S₁.toEuclideanLin u⟫ * ⟪v, S₁.toEuclideanLin v⟫ -
              ⟪v, S₁.toEuclideanLin u⟫ ^ 2) / r₁ ^ 3) +
            (1 - p) * ((⟪u, S₂.toEuclideanLin u⟫ * ⟪v, S₂.toEuclideanLin v⟫ -
              ⟪v, S₂.toEuclideanLin u⟫ ^ 2) / t₁ ^ 3) := hsoc
        _ = p * ((β / α) ^ 2 * r₁) + (1 - p) * ((β / α) ^ 2 * t₁) := by rw [hterm1, hterm2]
        _ = (β / α) ^ 2 * α := by rw [hα_eq]; ring
    have hβ_sq : α ^ 2 ≤ β ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsoc' hα_pos.le
      have hrhs : α * ((β / α) ^ 2 * α) = β ^ 2 := by field_simp [hα_pos.ne']
      linarith
    have hdiff : 0 ≤ (β - α) * (β + α) := by linarith
    exact le_of_not_gt fun hlt ↦ by
      have : (β - α) * (β + α) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith
  · have hdenom : r₁ * t₂ - t₁ * r₂ ≠ 0 := sub_ne_zero.mpr h_eq
    set x₁ : ℝ := (r₂ * s₂ - t₂ * s₁) / (r₁ * t₂ - t₁ * r₂)
    have hcol : r₁ * x₁ + s₁ = (r₂ / t₂) * (t₁ * x₁ + s₂) := by
      have hx₁_def : x₁ * (r₁ * t₂ - t₁ * r₂) = r₂ * s₂ - t₂ * s₁ :=
        div_mul_cancel₀ _ hdenom
      have h1 : (r₁ * x₁ + s₁) * t₂ = r₂ * (t₁ * x₁ + s₂) := by
        linear_combination hx₁_def
      exact (eq_div_iff ht₂.ne').mpr h1 |>.trans (div_mul_eq_mul_div _ _ _).symm
    have hnorm1 : Real.sqrt ((r₁ * x₁ + s₁ * 1) ^ 2 + (r₂ * 1) ^ 2) =
        (r₂ / t₂) * Real.sqrt ((t₁ * x₁ + s₂) ^ 2 + t₂ ^ 2) := by
      have hpos_lam : 0 ≤ r₂ / t₂ := div_nonneg hr₂.le ht₂.le
      have hrad : (r₁ * x₁ + s₁ * 1) ^ 2 + (r₂ * 1) ^ 2 =
          (r₂ / t₂) ^ 2 * ((t₁ * x₁ + s₂) ^ 2 + t₂ ^ 2) := by
        rw [mul_one, mul_one, hcol]
        have hrt : (r₂ / t₂) ^ 2 * t₂ ^ 2 = r₂ ^ 2 := by
          rw [← mul_pow, div_mul_cancel₀ _ ht₂.ne']
        calc ((r₂ / t₂) * (t₁ * x₁ + s₂)) ^ 2 + r₂ ^ 2
            = (r₂ / t₂) ^ 2 * (t₁ * x₁ + s₂) ^ 2 + (r₂ / t₂) ^ 2 * t₂ ^ 2 := by
                rw [hrt]; ring
          _ = (r₂ / t₂) ^ 2 * ((t₁ * x₁ + s₂) ^ 2 + t₂ ^ 2) := by ring
      rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos_lam]
    have hsum_norm : p * Real.sqrt ((r₁ * x₁ + s₁ * 1) ^ 2 + (r₂ * 1) ^ 2) +
          (1 - p) * Real.sqrt ((t₁ * x₁ + s₂ * 1) ^ 2 + (t₂ * 1) ^ 2) =
        Real.sqrt ((α * x₁) ^ 2 + β ^ 2) := by
      rw [hnorm1, mul_one, mul_one]
      have hbt : p * (r₂ / t₂) + (1 - p) = β / t₂ := by
        rw [hβ_eq]
        field_simp [ht₂.ne']
      have hfactor : p * ((r₂ / t₂) * Real.sqrt ((t₁ * x₁ + s₂) ^ 2 + t₂ ^ 2)) +
            (1 - p) * Real.sqrt ((t₁ * x₁ + s₂) ^ 2 + t₂ ^ 2) =
          (β / t₂) * Real.sqrt ((t₁ * x₁ + s₂) ^ 2 + t₂ ^ 2) := by
        rw [← hbt]
        ring
      rw [hfactor]
      have hpos_bt : 0 ≤ β / t₂ := div_nonneg hβ_pos.le ht₂.le
      have hlin1 : (β / t₂) * (t₁ * x₁ + s₂) = α * x₁ := by
        have hlhs : p * (r₁ * x₁ + s₁) + (1 - p) * (t₁ * x₁ + s₂) = α * x₁ := by
          calc p * (r₁ * x₁ + s₁) + (1 - p) * (t₁ * x₁ + s₂)
              = (p * r₁ + (1 - p) * t₁) * x₁ + (p * s₁ + (1 - p) * s₂) := by ring
            _ = α * x₁ := by rw [← hα_eq, hfoc, add_zero]
        rw [hcol] at hlhs
        have hlhs2 : (p * (r₂ / t₂) + (1 - p)) * (t₁ * x₁ + s₂) = α * x₁ := by linarith
        rwa [← hbt]
      have hrad2 : (β / t₂) ^ 2 * ((t₁ * x₁ + s₂) ^ 2 + t₂ ^ 2) = (α * x₁) ^ 2 + β ^ 2 := by
        calc (β / t₂) ^ 2 * ((t₁ * x₁ + s₂) ^ 2 + t₂ ^ 2)
            = ((β / t₂) * (t₁ * x₁ + s₂)) ^ 2 + ((β / t₂) * t₂) ^ 2 := by ring
          _ = (α * x₁) ^ 2 + β ^ 2 := by rw [hlin1, div_mul_cancel₀ _ ht₂.ne']
      rw [← Real.sqrt_sq hpos_bt, ← Real.sqrt_mul (sq_nonneg _), hrad2]
    have hineq := hhom_min x₁ 1
    rw [hsum_norm, one_pow] at hineq
    have h0_lhs : 0 ≤ α * Real.sqrt (x₁ ^ 2 + 1) :=
      mul_nonneg hα_pos.le (Real.sqrt_nonneg _)
    have hsq_ineq : (α * Real.sqrt (x₁ ^ 2 + 1)) ^ 2 ≤ (Real.sqrt ((α * x₁) ^ 2 + β ^ 2)) ^ 2 :=
      pow_le_pow_left₀ h0_lhs hineq 2
    have hpos1 : 0 ≤ x₁ ^ 2 + 1 := add_nonneg (sq_nonneg x₁) zero_le_one
    have hpos2 : 0 ≤ (α * x₁) ^ 2 + β ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [mul_pow, Real.sq_sqrt hpos1, Real.sq_sqrt hpos2] at hsq_ineq
    have hβ_sq : α ^ 2 ≤ β ^ 2 := by
      have hexp : α ^ 2 * (x₁ ^ 2 + 1) = (α * x₁) ^ 2 + α ^ 2 := by ring
      linarith
    have hdiff : 0 ≤ (β - α) * (β + α) := by linarith
    exact le_of_not_gt fun hlt ↦ by
      have : (β - α) * (β + α) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith

/-- **Planar Cholesky change of basis** (relational Cholesky formulation): if $S_1, S_2 \in
\mathcal{S}_2^{++}$, $p \in (0, 1)$, $u \in \mathbb{S}^1$ minimizes `mixtureQuadObjective p S₁ S₂`
on $\mathbb{S}^1$, and $v \in \mathbb{S}^1$ is orthogonal to $u$, then for any lower-triangular
matrices $L_1, L_2$ with positive diagonal satisfying $O^\top S_i O = L_i L_i^\top$ where
$O = (u \ \ v)$, one has
$$p L_1 + (1 - p) L_2 = \mathrm{diag}(f(u), \beta)$$
with $\beta = \mathrm{planarSecondDiag}\ p\ S_1\ S_2\ u\ v$ and $0 < f(u) \le \beta$. -/
theorem planar_cholesky_diagonal {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hmin : IsMinOn (mixtureQuadObjective p S₁ S₂) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) u)
    (hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (huv : ⟪u, v⟫ = 0)
    {L₁ L₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hL₁_tri : L₁.IsLowerTriangular) (hL₁_diag : ∀ k, 0 < L₁ k k)
    (hL₁_eq : (planarOrthogonalMatrix u v)ᵀ * S₁ * planarOrthogonalMatrix u v = L₁ * L₁ᵀ)
    (hL₂_tri : L₂.IsLowerTriangular) (hL₂_diag : ∀ k, 0 < L₂ k k)
    (hL₂_eq : (planarOrthogonalMatrix u v)ᵀ * S₂ * planarOrthogonalMatrix u v = L₂ * L₂ᵀ) :
    p • L₁ + (1 - p) • L₂ =
        Matrix.diagonal ![mixtureQuadObjective p S₁ S₂ u, planarSecondDiag p S₁ S₂ u v] ∧
      0 < mixtureQuadObjective p S₁ S₂ u ∧
      mixtureQuadObjective p S₁ S₂ u ≤ planarSecondDiag p S₁ S₂ u v := by
  obtain ⟨hE₁_tri, hE₁_diag, hE₁_eq⟩ := explicitPlanarCholesky_props hS₁ hu hv huv
  obtain ⟨hE₂_tri, hE₂_diag, hE₂_eq⟩ := explicitPlanarCholesky_props hS₂ hu hv huv
  have hL₁ : L₁ = explicitPlanarCholesky S₁ u v :=
    hL₁_tri.eq_of_mul_transpose_self_eq hE₁_tri hL₁_diag hE₁_diag
      (hL₁_eq.symm.trans hE₁_eq.symm)
  have hL₂ : L₂ = explicitPlanarCholesky S₂ u v :=
    hL₂_tri.eq_of_mul_transpose_self_eq hE₂_tri hL₂_diag hE₂_diag
      (hL₂_eq.symm.trans hE₂_eq.symm)
  have hmin_plane : ∀ x₁ x₂ : ℝ, x₁ ^ 2 + x₂ ^ 2 = 1 →
      mixtureQuadObjective p S₁ S₂ u ≤ mixtureQuadObjective p S₁ S₂ (x₁ • u + x₂ • v) := by
    intro x₁ x₂ hx
    apply hmin
    have hu_norm : ‖u‖ = 1 := by simpa using hu
    have hv_norm : ‖v‖ = 1 := by simpa using hv
    have hnorm_sq : ‖x₁ • u + x₂ • v‖ ^ 2 = 1 := by
      rw [@norm_add_sq_real (EuclideanSpace ℝ (Fin 2)), norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hu_norm, hv_norm,
        real_inner_smul_left, real_inner_smul_right, huv]
      linarith
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg (x₁ • u + x₂ • v)]
  have hmin_circle : ∀ t : ℝ, mixtureQuadObjective p S₁ S₂ u ≤
      mixtureQuadObjective p S₁ S₂ ((Real.sqrt (1 + t ^ 2))⁻¹ • (u + t • v)) :=
    fun t ↦ hmin (sphere_curve_mem hu hv huv t)
  obtain ⟨hfoc, _⟩ := circle_optimality_conditions hS₁ hS₂ hu hv huv hmin_circle
  have hu_ne : u ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨u, hu⟩
  refine ⟨?_, mixtureQuadObjective_pos hp hS₁ hS₂ hu_ne,
    mixtureQuadObjective_le_planarSecondDiag hp hS₁ hS₂ hu hv huv hmin_plane⟩
  rw [hL₁, hL₂]
  ext i j
  fin_cases i <;> fin_cases j
  · change (p • explicitPlanarCholesky S₁ u v + (1 - p) • explicitPlanarCholesky S₂ u v) 0 0 =
      Matrix.diagonal ![mixtureQuadObjective p S₁ S₂ u, planarSecondDiag p S₁ S₂ u v] 0 0
    simp [explicitPlanarCholesky, mixtureQuadObjective]
  · change (p • explicitPlanarCholesky S₁ u v + (1 - p) • explicitPlanarCholesky S₂ u v) 0 1 =
      Matrix.diagonal ![mixtureQuadObjective p S₁ S₂ u, planarSecondDiag p S₁ S₂ u v] 0 1
    simp [explicitPlanarCholesky]
  · change (p • explicitPlanarCholesky S₁ u v + (1 - p) • explicitPlanarCholesky S₂ u v) 1 0 =
      Matrix.diagonal ![mixtureQuadObjective p S₁ S₂ u, planarSecondDiag p S₁ S₂ u v] 1 0
    simpa [explicitPlanarCholesky] using hfoc
  · change (p • explicitPlanarCholesky S₁ u v + (1 - p) • explicitPlanarCholesky S₂ u v) 1 1 =
      Matrix.diagonal ![mixtureQuadObjective p S₁ S₂ u, planarSecondDiag p S₁ S₂ u v] 1 1
    simp [explicitPlanarCholesky, planarSecondDiag]

/-- **Planar Cholesky change of basis** (`TauCeti.cholesky` formulation): for any $S_1, S_2 \in
\mathcal{S}_2^{++}$ and $p \in (0, 1)$, if $u \in \mathbb{S}^1$ minimizes
`mixtureQuadObjective p S₁ S₂` on $\mathbb{S}^1$ and $v \in \mathbb{S}^1$ is orthogonal to $u$,
then `TauCeti.cholesky` applied to $O^\top S_1 O$ and $O^\top S_2 O$ (with $O = (u \ \ v)$)
produces positive-diagonal lower-triangular Cholesky factors whose convex combination is
$\mathrm{diag}(f(u), \beta)$ with $0 < f(u) \le \beta$. -/
theorem planar_cholesky_exists {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hmin : IsMinOn (mixtureQuadObjective p S₁ S₂) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) u)
    (hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (huv : ⟪u, v⟫ = 0) :
    let O := planarOrthogonalMatrix u v
    ∃ (A₁ A₂ : TauCeti.PosDefMatrix 2),
      (A₁.1 : Matrix (Fin 2) (Fin 2) ℝ) = Oᵀ * S₁ * O ∧
      (A₂.1 : Matrix (Fin 2) (Fin 2) ℝ) = Oᵀ * S₂ * O ∧
      p • (TauCeti.cholesky A₁).1 + (1 - p) • (TauCeti.cholesky A₂).1 =
        Matrix.diagonal ![mixtureQuadObjective p S₁ S₂ u, planarSecondDiag p S₁ S₂ u v] ∧
      0 < mixtureQuadObjective p S₁ S₂ u ∧
      mixtureQuadObjective p S₁ S₂ u ≤ planarSecondDiag p S₁ S₂ u v := by
  intro O
  have hO : O ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
    planarOrthogonalMatrix_mem_orthogonalGroup hu hv huv
  have hO_unit : IsUnit O := @Unitary.isUnit_coe _ _ _ ⟨O, hO⟩
  have hOS₁ : (Oᵀ * S₁ * O).PosDef := by
    have : star O * S₁ * O = Oᵀ * S₁ * O := by simp [Matrix.star_eq_conjTranspose]
    rw [← this]
    exact hO_unit.posDef_star_left_conjugate_iff.mpr hS₁
  have hOS₂ : (Oᵀ * S₂ * O).PosDef := by
    have : star O * S₂ * O = Oᵀ * S₂ * O := by simp [Matrix.star_eq_conjTranspose]
    rw [← this]
    exact hO_unit.posDef_star_left_conjugate_iff.mpr hS₂
  let A₁ : TauCeti.PosDefMatrix 2 :=
    ⟨⟨Oᵀ * S₁ * O, Matrix.isHermitian_iff_isSelfAdjoint.mp hOS₁.isHermitian⟩, hOS₁⟩
  let A₂ : TauCeti.PosDefMatrix 2 :=
    ⟨⟨Oᵀ * S₂ * O, Matrix.isHermitian_iff_isSelfAdjoint.mp hOS₂.isHermitian⟩, hOS₂⟩
  have hmain := planar_cholesky_diagonal hp hS₁ hS₂ hu hmin hv huv
    (TauCeti.cholesky A₁).2.1 (TauCeti.cholesky A₁).2.2 (TauCeti.cholesky_mul_transpose A₁).symm
    (TauCeti.cholesky A₂).2.1 (TauCeti.cholesky A₂).2.2 (TauCeti.cholesky_mul_transpose A₂).symm
  exact ⟨A₁, A₂, rfl, rfl, hmain.1, hmain.2.1, hmain.2.2⟩

end Papers.arxiv_2610_07404
