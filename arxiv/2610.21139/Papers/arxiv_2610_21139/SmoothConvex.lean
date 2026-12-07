module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swati Gupta, Tianjiao Li, "When is a better
   LLM worth paying for? Stochastic Optimization with Switching Mixed-Fidelity Oracles",
   arXiv:2610.21139v1, https://arxiv.org/abs/2610.21139. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth Strongly Convex Objectives and Constrained Minimizers

Foundational deterministic optimization setup on `EuclideanSpace ℝ (Fin d)` for constrained
`L`-smooth `μ`-strongly convex minimization `f^* = min_{x ∈ X} f(x)`:

1. **Global `L`-smooth `μ`-strongly convex objectives**: `IsSmoothStronglyConvex` captures the
   two-sided quadratic Bregman sandwich around `gradient f`, bridges to Mathlib's
   `StrongConvexOn Set.univ μ f` and `TauCeti.HasLipschitzGrad L f (gradient f)` via
   Baillon–Haddad cocoercivity, proves the `1 / (2 L)` gradient-difference Bregman lower bound,
   and establishes closure under quadratic regularization `x ↦ f x + ρ / 2 * ‖x - c‖ ^ 2`.
2. **Constrained minimization over nonempty closed convex sets**: unique existence of the
   minimizer (`optPoint`, `optVal`), first-order variational optimality, interior stationarity
   `gradient f xStar = 0`, and quadratic growth / smoothness bounds around `xStar`.

## Main declarations

- `IsSmoothStronglyConvex`, `isSmoothStronglyConvex_def`, `isSmoothStronglyConvex_iff`,
  `IsSmoothStronglyConvex.strongConvexOn`, `IsSmoothStronglyConvex.hasLipschitzGrad`,
  `IsSmoothStronglyConvex.bregman_grad_norm_sq_le`, `IsSmoothStronglyConvex.mono`,
  `isSmoothStronglyConvex_iff_strongConvexOn_hasLipschitzGrad`,
  `gradient_add_half_norm_sub_sq`, `IsSmoothStronglyConvex.add_half_norm_sub_sq`,
  `gradient_half_mul_norm_sub_sq`, `isSmoothStronglyConvex_half_mul_norm_sub_sq`.
- `variational_ineq_of_isMinOn`, `gradient_eq_zero_of_isMinOn_of_mem_interior`,
  `existsUnique_isMinOn_of_isSmoothStronglyConvex`, `optPoint`, `optPoint_mem`,
  `optPoint_isMinOn`, `eq_optPoint_of_isMinOn`, `half_mu_norm_sub_sq_le_sub_of_isMinOn`,
  `sub_le_half_L_norm_sub_sq_of_grad_eq_zero`, `optVal`, `optVal_eq_of_isMinOn`,
  `optVal_eq_apply_optPoint`.

## Source correspondence

Anchored to Swati Gupta and Tianjiao Li, *When is a better LLM worth paying for? Stochastic
Optimization with Switching Mixed-Fidelity Oracles*, `arXiv:2610.21139v1`
(`main_arXiv.tex`):

- Section 1 (`Eq. (1.1)`, Footnote 2): `IsSmoothStronglyConvex`,
  `isSmoothStronglyConvex_iff_strongConvexOn_hasLipschitzGrad`,
  `existsUnique_isMinOn_of_isSmoothStronglyConvex`, `optPoint`, `optVal`.
- Section 5.2 (quadratic regularization): `gradient_add_half_norm_sub_sq`,
  `IsSmoothStronglyConvex.add_half_norm_sub_sq`.
-/

public section

namespace Papers.arxiv_2610_21139

open Filter Set
open scoped Topology

/-! ### 1. Global `L`-smooth `μ`-strongly convex objectives -/

section SmoothStronglyConvex

/-- A scalar function `f : EuclideanSpace ℝ (Fin d) → ℝ` is globally `L`-smooth and `μ`-strongly
convex (`0 < μ ≤ L`) if `f` is differentiable everywhere and its Bregman divergence around
`gradient f y` is sandwiched between `μ / 2 * ‖x - y‖ ^ 2` and `L / 2 * ‖x - y‖ ^ 2` for all
`x, y`. -/
def IsSmoothStronglyConvex {d : ℕ} (μ L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < μ ∧ μ ≤ L ∧ Differentiable ℝ f ∧
    ∀ x y : EuclideanSpace ℝ (Fin d),
      μ / 2 * ‖x - y‖ ^ 2 ≤ f x - f y - inner ℝ (gradient f y) (x - y) ∧
        f x - f y - inner ℝ (gradient f y) (x - y) ≤ L / 2 * ‖x - y‖ ^ 2

/-- Definitional equality for `IsSmoothStronglyConvex`. -/
theorem isSmoothStronglyConvex_def {d : ℕ} (μ L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSmoothStronglyConvex μ L f =
      (0 < μ ∧ μ ≤ L ∧ Differentiable ℝ f ∧
        ∀ x y : EuclideanSpace ℝ (Fin d),
          μ / 2 * ‖x - y‖ ^ 2 ≤ f x - f y - inner ℝ (gradient f y) (x - y) ∧
            f x - f y - inner ℝ (gradient f y) (x - y) ≤ L / 2 * ‖x - y‖ ^ 2) :=
  by rfl

/-- Logical equivalence unfolding `IsSmoothStronglyConvex`. -/
@[grind =]
theorem isSmoothStronglyConvex_iff {d : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSmoothStronglyConvex μ L f ↔
      0 < μ ∧ μ ≤ L ∧ Differentiable ℝ f ∧
        ∀ x y : EuclideanSpace ℝ (Fin d),
          μ / 2 * ‖x - y‖ ^ 2 ≤ f x - f y - inner ℝ (gradient f y) (x - y) ∧
            f x - f y - inner ℝ (gradient f y) (x - y) ≤ L / 2 * ‖x - y‖ ^ 2 :=
  by rfl

section SmoothStronglyConvexAPI

variable {d : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The strong convexity modulus `μ` is strictly positive. -/
theorem IsSmoothStronglyConvex.mu_pos (hf : IsSmoothStronglyConvex μ L f) : 0 < μ := hf.1

/-- The strong convexity modulus `μ` does not exceed the smoothness constant `L`. -/
theorem IsSmoothStronglyConvex.mu_le_L (hf : IsSmoothStronglyConvex μ L f) : μ ≤ L := hf.2.1

/-- The smoothness constant `L` is strictly positive. -/
theorem IsSmoothStronglyConvex.L_pos (hf : IsSmoothStronglyConvex μ L f) : 0 < L :=
  lt_of_lt_of_le hf.mu_pos hf.mu_le_L

/-- Every `L`-smooth `μ`-strongly convex objective is globally `ℝ`-differentiable. -/
theorem IsSmoothStronglyConvex.differentiable (hf : IsSmoothStronglyConvex μ L f) :
    Differentiable ℝ f :=
  hf.2.2.1

/-- Quadratic lower bound `μ / 2 * ‖x - y‖ ^ 2 ≤ f x - f y - inner ℝ (gradient f y) (x - y)`. -/
theorem IsSmoothStronglyConvex.quad_lower (hf : IsSmoothStronglyConvex μ L f)
    (x y : EuclideanSpace ℝ (Fin d)) :
    μ / 2 * ‖x - y‖ ^ 2 ≤ f x - f y - inner ℝ (gradient f y) (x - y) :=
  (hf.2.2.2 x y).1

/-- Quadratic upper bound `f x - f y - inner ℝ (gradient f y) (x - y) ≤ L / 2 * ‖x - y‖ ^ 2`. -/
theorem IsSmoothStronglyConvex.quad_upper (hf : IsSmoothStronglyConvex μ L f)
    (x y : EuclideanSpace ℝ (Fin d)) :
    f x - f y - inner ℝ (gradient f y) (x - y) ≤ L / 2 * ‖x - y‖ ^ 2 :=
  (hf.2.2.2 x y).2

/-- At every `x`, `f` has gradient `gradient f x`. -/
theorem IsSmoothStronglyConvex.hasGradientAt (hf : IsSmoothStronglyConvex μ L f)
    (x : EuclideanSpace ℝ (Fin d)) : HasGradientAt f (gradient f x) x :=
  (hf.differentiable x).hasGradientAt

/-- At every `x`, `f` has Fréchet derivative `innerSL ℝ (gradient f x)`. -/
theorem IsSmoothStronglyConvex.hasFDerivAt (hf : IsSmoothStronglyConvex μ L f)
    (x : EuclideanSpace ℝ (Fin d)) : HasFDerivAt f (innerSL ℝ (gradient f x)) x :=
  (hf.hasGradientAt x).hasFDerivAt

/-- Every `L`-smooth `μ`-strongly convex objective satisfies `StrongConvexOn Set.univ μ f`. -/
theorem IsSmoothStronglyConvex.strongConvexOn (hf : IsSmoothStronglyConvex μ L f) :
    StrongConvexOn Set.univ μ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y
  have hxz : x - z = b • (x - y) := by
    dsimp only [z]; rw [eq_sub_of_add_eq' hab]; module
  have hyz : y - z = -(a • (x - y)) := by
    dsimp only [z]; rw [eq_sub_of_add_eq hab]; module
  have hnx : ‖x - z‖ ^ 2 = b ^ 2 * ‖x - y‖ ^ 2 := by
    rw [hxz, norm_smul, Real.norm_of_nonneg hb, mul_pow]
  have hny : ‖y - z‖ ^ 2 = a ^ 2 * ‖x - y‖ ^ 2 := by
    rw [hyz, norm_neg, norm_smul, Real.norm_of_nonneg ha, mul_pow]
  have hin : a * inner ℝ (gradient f z) (x - z) + b * inner ℝ (gradient f z) (y - z) = 0 := by
    rw [hxz, hyz, inner_neg_right, real_inner_smul_right, real_inner_smul_right]; ring
  have h₁ := mul_le_mul_of_nonneg_left (hf.quad_lower x z) ha
  have h₂ := mul_le_mul_of_nonneg_left (hf.quad_lower y z) hb
  rw [hnx] at h₁; rw [hny] at h₂
  have hsum : a * (μ / 2 * (b ^ 2 * ‖x - y‖ ^ 2)) + b * (μ / 2 * (a ^ 2 * ‖x - y‖ ^ 2)) =
      a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
    calc a * (μ / 2 * (b ^ 2 * ‖x - y‖ ^ 2)) + b * (μ / 2 * (a ^ 2 * ‖x - y‖ ^ 2))
        = a * b * (a + b) * (μ / 2 * ‖x - y‖ ^ 2) := by ring
      _ = a * b * (μ / 2 * ‖x - y‖ ^ 2) := by rw [hab, mul_one]
  have hcomb : a * (f x - f z) + b * (f y - f z) = a • f x + b • f y - f z := by
    simp only [smul_eq_mul]
    calc a * (f x - f z) + b * (f y - f z)
        = a * f x + b * f y - (a + b) * f z := by ring
      _ = a * f x + b * f y - f z := by rw [hab, one_mul]
  linarith

/-- Every `L`-smooth `μ`-strongly convex objective is convex on `Set.univ`. -/
theorem IsSmoothStronglyConvex.convexOn (hf : IsSmoothStronglyConvex μ L f) :
    ConvexOn ℝ Set.univ f :=
  hf.strongConvexOn.convexOn fun r ↦ mul_nonneg (div_nonneg hf.mu_pos.le zero_le_two) (sq_nonneg r)

/-- Every `L`-smooth `μ`-strongly convex objective has `L`-Lipschitz gradient (`HasLipschitzGrad`)
via Baillon–Haddad cocoercivity and Cauchy–Schwarz. -/
theorem IsSmoothStronglyConvex.hasLipschitzGrad (hf : IsSmoothStronglyConvex μ L f) :
    TauCeti.HasLipschitzGrad L f (gradient f) := by
  refine ⟨hf.L_pos.le, hf.hasFDerivAt, fun x y ↦ ?_⟩
  have hub : ∀ u v : EuclideanSpace ℝ (Fin d),
      f v ≤ f u + inner ℝ (gradient f u) (v - u) + L / 2 * ‖v - u‖ ^ 2 := fun u v ↦ by
    linarith [hf.quad_upper v u]
  have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound
    hf.L_pos hf.convexOn hf.hasFDerivAt hub x y
  set gdiff := ‖gradient f x - gradient f y‖
  rcases eq_or_lt_of_le (norm_nonneg (gradient f x - gradient f y)) with h0 | hpos
  · linarith [mul_nonneg hf.L_pos.le (norm_nonneg (x - y))]
  · have hcs : gdiff * gdiff ≤ (L * ‖x - y‖) * gdiff := by
      calc gdiff * gdiff = gdiff ^ 2 := (sq gdiff).symm
        _ ≤ L * inner ℝ (gradient f x - gradient f y) (x - y) := hbh
        _ ≤ L * (gdiff * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hf.L_pos.le
        _ = (L * ‖x - y‖) * gdiff := by ring
    exact le_of_mul_le_mul_right hcs hpos

/-- Bregman gradient-norm lower bound:
`1 / (2 * L) * ‖gradient f x - gradient f y‖ ^ 2 ≤ f y - f x - inner ℝ (gradient f x) (y - x)`. -/
theorem IsSmoothStronglyConvex.bregman_grad_norm_sq_le (hf : IsSmoothStronglyConvex μ L f)
    (x y : EuclideanSpace ℝ (Fin d)) :
    1 / (2 * L) * ‖gradient f x - gradient f y‖ ^ 2 ≤
      f y - f x - inner ℝ (gradient f x) (y - x) := by
  have hub : ∀ u v : EuclideanSpace ℝ (Fin d),
      f v ≤ f u + inner ℝ (gradient f u) (v - u) + L / 2 * ‖v - u‖ ^ 2 := fun u v ↦ by
    linarith [hf.quad_upper v u]
  rw [norm_sub_rev (gradient f x) (gradient f y)]
  exact TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman
    hf.L_pos hf.convexOn hf.hasFDerivAt hub x y

/-- Monotonicity of `IsSmoothStronglyConvex` with respect to relaxing `(μ, L)` to `(μ', L')`. -/
theorem IsSmoothStronglyConvex.mono {μ' L' : ℝ} (hf : IsSmoothStronglyConvex μ L f)
    (hμ' : 0 < μ') (hμ : μ' ≤ μ) (hL : L ≤ L') : IsSmoothStronglyConvex μ' L' f := by
  refine ⟨hμ', hμ.trans (hf.mu_le_L.trans hL), hf.differentiable, fun x y ↦ ⟨?_, ?_⟩⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hμ zero_le_two)
      (sq_nonneg _)) (hf.quad_lower x y)
  · exact le_trans (hf.quad_upper x y) (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hL zero_le_two) (sq_nonneg _))

/-- Equivalence between `IsSmoothStronglyConvex` and the conjunction of `0 < μ ≤ L`,
`StrongConvexOn Set.univ μ f`, and `TauCeti.HasLipschitzGrad L f (gradient f)`. -/
theorem isSmoothStronglyConvex_iff_strongConvexOn_hasLipschitzGrad :
    IsSmoothStronglyConvex μ L f ↔
      0 < μ ∧ μ ≤ L ∧ StrongConvexOn Set.univ μ f ∧
        TauCeti.HasLipschitzGrad L f (gradient f) := by
  refine ⟨fun hf ↦ ⟨hf.mu_pos, hf.mu_le_L, hf.strongConvexOn, hf.hasLipschitzGrad⟩, ?_⟩
  rintro ⟨hμ, hμL, hsc, hsm⟩
  refine ⟨hμ, hμL, fun x ↦ (hsm.hasFDerivAt x).differentiableAt, fun x y ↦ ⟨?_, ?_⟩⟩
  · linarith [hsc.add_inner_add_half_le_of_hasFDerivAt (hsm.hasFDerivAt y) x]
  · linarith [hsm.apply_le_add_inner_add_div_norm_sq y x]

end SmoothStronglyConvexAPI

private lemma hasFDerivAt_half_mul_norm_sub_sq {d : ℕ} (ρ : ℝ)
    (c x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z ↦ ρ / 2 * ‖z - c‖ ^ 2) (innerSL ℝ (ρ • (x - c))) x := by
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - c)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_id x).sub_const c
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ρ / 2 * ‖z - c‖ ^ 2)
      ((ρ / 2) • (2 • (innerSL ℝ (x - c)).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))) x := by
    convert hsub.norm_sq.const_smul (ρ / 2) using 1
  refine hsq.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_id, innerSL_apply_apply,
    real_inner_smul_left, nsmul_eq_mul, smul_eq_mul]
  ring

/-- Gradient of a quadratically regularized differentiable objective
`x ↦ f x + ρ / 2 * ‖x - c‖ ^ 2`. -/
theorem gradient_add_half_norm_sub_sq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (ρ : ℝ) (c x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun z ↦ f z + ρ / 2 * ‖z - c‖ ^ 2) x = gradient f x + ρ • (x - c) := by
  have hf_fd : HasFDerivAt f (innerSL ℝ (gradient f x)) x := (hf x).hasGradientAt.hasFDerivAt
  have hq_fd := hasFDerivAt_half_mul_norm_sub_sq ρ c x
  have hsum : HasFDerivAt (fun z ↦ f z + ρ / 2 * ‖z - c‖ ^ 2)
      (innerSL ℝ (gradient f x + ρ • (x - c))) x := by
    refine (hf_fd.add hq_fd).congr_fderiv ?_
    ext v
    simp only [add_apply, innerSL_apply_apply, inner_add_left]
  exact (hasGradientAt_iff_hasFDerivAt.mpr hsum).gradient

/-- Adding a nonnegative quadratic regularizer `ρ / 2 * ‖x - c‖ ^ 2` (`0 ≤ ρ`) to an `L`-smooth
`μ`-strongly convex objective produces an `(L + ρ)`-smooth `(μ + ρ)`-strongly convex objective. -/
theorem IsSmoothStronglyConvex.add_half_norm_sub_sq {d : ℕ} {μ L ρ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f) (hρ : 0 ≤ ρ)
    (c : EuclideanSpace ℝ (Fin d)) :
    IsSmoothStronglyConvex (μ + ρ) (L + ρ) (fun x ↦ f x + ρ / 2 * ‖x - c‖ ^ 2) := by
  refine ⟨add_pos_of_pos_of_nonneg hf.mu_pos hρ, add_le_add_left hf.mu_le_L ρ, ?_, fun x y ↦ ?_⟩
  · exact fun x ↦ (hf.differentiable x).add
      (hasFDerivAt_half_mul_norm_sub_sq ρ c x).differentiableAt
  · dsimp only
    rw [gradient_add_half_norm_sub_sq hf.differentiable ρ c y, inner_add_left,
      real_inner_smul_left]
    have hquad : ‖x - c‖ ^ 2 = ‖y - c‖ ^ 2 + 2 * inner ℝ (y - c) (x - y) + ‖x - y‖ ^ 2 := by
      rw [show x - c = (y - c) + (x - y) by abel, norm_add_sq_real]
    have hbreg : ρ / 2 * ‖x - c‖ ^ 2 - ρ / 2 * ‖y - c‖ ^ 2 -
        ρ * inner ℝ (y - c) (x - y) = ρ / 2 * ‖x - y‖ ^ 2 := by
      rw [hquad]; ring
    exact ⟨by linarith [hf.quad_lower x y], by linarith [hf.quad_upper x y]⟩

/-- Gradient of the isotropic quadratic objective `x ↦ μ / 2 * ‖x - xStar‖ ^ 2`. -/
theorem gradient_half_mul_norm_sub_sq {d : ℕ} (μ : ℝ)
    (xStar x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun z ↦ μ / 2 * ‖z - xStar‖ ^ 2) x = μ • (x - xStar) :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_half_mul_norm_sub_sq μ xStar x)).gradient

/-- For `0 < μ`, the isotropic quadratic `x ↦ μ / 2 * ‖x - xStar‖ ^ 2` is `μ`-smooth and
`μ`-strongly convex (`IsSmoothStronglyConvex μ μ`). -/
theorem isSmoothStronglyConvex_half_mul_norm_sub_sq {d : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (xStar : EuclideanSpace ℝ (Fin d)) :
    IsSmoothStronglyConvex μ μ (fun x : EuclideanSpace ℝ (Fin d) ↦ μ / 2 * ‖x - xStar‖ ^ 2) := by
  refine ⟨hμ, le_rfl,
    fun x ↦ (hasFDerivAt_half_mul_norm_sub_sq μ xStar x).differentiableAt, fun x y ↦ ?_⟩
  rw [gradient_half_mul_norm_sub_sq μ xStar y, real_inner_smul_left]
  have hquad : ‖x - xStar‖ ^ 2 =
      ‖y - xStar‖ ^ 2 + 2 * inner ℝ (y - xStar) (x - y) + ‖x - y‖ ^ 2 := by
    rw [show x - xStar = (y - xStar) + (x - y) by abel, norm_add_sq_real]
  have hbreg : μ / 2 * ‖x - xStar‖ ^ 2 - μ / 2 * ‖y - xStar‖ ^ 2 -
      μ * inner ℝ (y - xStar) (x - y) = μ / 2 * ‖x - y‖ ^ 2 := by
    rw [hquad]; ring
  exact ⟨hbreg.ge, hbreg.le⟩

end SmoothStronglyConvex

/-! ### 2. Constrained problem `f^* = min_{x ∈ X} f(x)` -/

section ConstrainedProblem

variable {d : ℕ}

/-- First-order variational optimality condition for constrained minimizers on a convex set `X`:
if `f` is differentiable and `xStar ∈ X` minimizes `f` over `X`, then
`0 ≤ inner ℝ (gradient f xStar) (y - xStar)` for all `y ∈ X`. -/
theorem variational_ineq_of_isMinOn {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXconv : Convex ℝ X) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar) :
    ∀ y ∈ X, 0 ≤ inner ℝ (gradient f xStar) (y - xStar) := by
  intro y hy
  let φ : ℝ → ℝ := fun t ↦ f (xStar + t • (y - xStar))
  have hpath : HasDerivAt (fun t : ℝ ↦ xStar + t • (y - xStar)) (y - xStar) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - xStar)).const_add xStar
  have hderiv : HasDerivAt φ (inner ℝ (gradient f xStar) (y - xStar)) 0 := by
    have hfd : HasFDerivAt f (innerSL ℝ (gradient f xStar)) xStar :=
      (hf xStar).hasGradientAt.hasFDerivAt
    have hp0 : xStar + (0 : ℝ) • (y - xStar) = xStar := by rw [zero_smul, add_zero]
    have hfd0 : HasFDerivAt f (innerSL ℝ (gradient f xStar)) (xStar + (0 : ℝ) • (y - xStar)) :=
      hp0.symm ▸ hfd
    exact hfd0.comp_hasDerivAt (0 : ℝ) hpath
  have hlim : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 (inner ℝ (gradient f xStar) (y - xStar))) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hderiv.hasDerivWithinAt
  have hsl : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ slope φ 0 t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hle : f xStar ≤ f (xStar + t • (y - xStar)) :=
      hmin (hXconv.add_smul_sub_mem hxStar hy ⟨ht.1.le, ht.2.le⟩)
    simp only [slope_def_field, φ, sub_zero, zero_smul, add_zero]
    exact div_nonneg (sub_nonneg.mpr hle) ht.1.le
  exact ge_of_tendsto hlim hsl

/-- Interior Fermat stationarity: if `xStar ∈ interior X` minimizes a differentiable function `f`
over `X`, then `gradient f xStar = 0`. -/
theorem gradient_eq_zero_of_isMinOn_of_mem_interior
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ interior X) (hmin : IsMinOn f X xStar)
    (hf : Differentiable ℝ f) : gradient f xStar = 0 := by
  let φ : ℝ → ℝ := fun t ↦ f (xStar + t • gradient f xStar)
  have hcont : ContinuousAt (fun t : ℝ ↦ xStar + t • gradient f xStar) 0 := by fun_prop
  have hp0 : xStar + (0 : ℝ) • gradient f xStar = xStar := by rw [zero_smul, add_zero]
  have hx_nhds : X ∈ 𝓝 (xStar + (0 : ℝ) • gradient f xStar) :=
    hp0.symm ▸ mem_interior_iff_mem_nhds.mp hxStar
  have hloc : IsLocalMin φ 0 :=
    (hcont.eventually hx_nhds).mono fun t ht ↦ by
      change φ 0 ≤ φ t
      rw [show φ 0 = f xStar from congrArg f hp0]
      exact isMinOn_iff.mp hmin _ ht
  have hpath : HasDerivAt (fun t : ℝ ↦ xStar + t • gradient f xStar) (gradient f xStar) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (gradient f xStar)).const_add xStar
  have hd : HasDerivAt φ (‖gradient f xStar‖ ^ 2) 0 := by
    have hfd : HasFDerivAt f (innerSL ℝ (gradient f xStar)) xStar :=
      (hf xStar).hasGradientAt.hasFDerivAt
    have hfd0 : HasFDerivAt f (innerSL ℝ (gradient f xStar))
        (xStar + (0 : ℝ) • gradient f xStar) := hp0.symm ▸ hfd
    have hcomp := hfd0.comp_hasDerivAt (0 : ℝ) hpath
    rwa [innerSL_apply_apply, real_inner_self_eq_norm_sq] at hcomp
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hloc.hasDerivAt_eq_zero hd))

/-- An `L`-smooth `μ`-strongly convex objective `f` admits a unique minimizer over any nonempty
closed convex set `X ⊆ EuclideanSpace ℝ (Fin d)`. -/
theorem existsUnique_isMinOn_of_isSmoothStronglyConvex {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
    (hf : IsSmoothStronglyConvex μ L f) :
    ∃! xStar, xStar ∈ X ∧ IsMinOn f X xStar := by
  have hstrong : GameTheory.IsStronglyMonotoneOperatorOn X μ (gradient f) :=
    GameTheory.isStronglyMonotoneOperatorOn_iff.mpr fun x _ y _ ↦
      TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hf.strongConvexOn hf.hasFDerivAt x y
  have hlip : ∀ x ∈ X, ∀ y ∈ X, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ :=
    fun x _ y _ ↦ hf.hasLipschitzGrad.lipschitz x y
  have hvi_equiv : ∀ x : EuclideanSpace ℝ (Fin d),
      (x ∈ X ∧ IsMinOn f X x) ↔ GameTheory.IsVariationalInequalitySol X (gradient f) x := by
    intro x
    rw [GameTheory.isVariationalInequalitySol_iff, isMinOn_iff]
    refine ⟨fun ⟨hx, hmin⟩ ↦ ⟨hx, variational_ineq_of_isMinOn hXconv hf.differentiable hx hmin⟩,
      fun ⟨hx, hvi⟩ ↦ ⟨hx, fun y hy ↦ ?_⟩⟩
    have hnn : 0 ≤ μ / 2 * ‖y - x‖ ^ 2 :=
      mul_nonneg (div_nonneg hf.mu_pos.le zero_le_two) (sq_nonneg _)
    linarith [hf.quad_lower y x, hvi y hy]
  obtain ⟨xStar, hxStar, huniq⟩ :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      hXne hXclosed.isComplete hXconv hf.mu_pos hf.mu_le_L hstrong hlip
  exact ⟨xStar, (hvi_equiv xStar).mpr hxStar, fun y hy ↦ huniq y ((hvi_equiv y).mp hy)⟩

/-- Unique constrained minimizer `x^* = argmin_{x ∈ X} f(x)` of an `L`-smooth `μ`-strongly convex
objective `f` over a nonempty closed convex set `X`. -/
noncomputable def optPoint {μ L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (X : Set (EuclideanSpace ℝ (Fin d))) (hXne : X.Nonempty) (hXclosed : IsClosed X)
    (hXconv : Convex ℝ X) (hf : IsSmoothStronglyConvex μ L f) : EuclideanSpace ℝ (Fin d) :=
  (existsUnique_isMinOn_of_isSmoothStronglyConvex X hXne hXclosed hXconv hf).choose

/-- Definitional unfolding of `optPoint`. -/
theorem optPoint_def {μ L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (X : Set (EuclideanSpace ℝ (Fin d))) (hXne : X.Nonempty) (hXclosed : IsClosed X)
    (hXconv : Convex ℝ X) (hf : IsSmoothStronglyConvex μ L f) :
    optPoint X hXne hXclosed hXconv hf =
      (existsUnique_isMinOn_of_isSmoothStronglyConvex X hXne hXclosed hXconv hf).choose :=
  by rfl

/-- The optimal solution `optPoint` belongs to `X`. -/
theorem optPoint_mem {μ L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (X : Set (EuclideanSpace ℝ (Fin d))) (hXne : X.Nonempty) (hXclosed : IsClosed X)
    (hXconv : Convex ℝ X) (hf : IsSmoothStronglyConvex μ L f) :
    optPoint X hXne hXclosed hXconv hf ∈ X :=
  (existsUnique_isMinOn_of_isSmoothStronglyConvex X hXne hXclosed hXconv hf).choose_spec.1.1

/-- `optPoint` minimizes `f` over `X`. -/
theorem optPoint_isMinOn {μ L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (X : Set (EuclideanSpace ℝ (Fin d))) (hXne : X.Nonempty) (hXclosed : IsClosed X)
    (hXconv : Convex ℝ X) (hf : IsSmoothStronglyConvex μ L f) :
    IsMinOn f X (optPoint X hXne hXclosed hXconv hf) :=
  (existsUnique_isMinOn_of_isSmoothStronglyConvex X hXne hXclosed hXconv hf).choose_spec.1.2

/-- Uniqueness of `optPoint`: any `x ∈ X` minimizing `f` over `X` coincides with `optPoint`. -/
theorem eq_optPoint_of_isMinOn {μ L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXne : X.Nonempty) (hXclosed : IsClosed X)
    (hXconv : Convex ℝ X) (hf : IsSmoothStronglyConvex μ L f)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (hmin : IsMinOn f X x) :
    x = optPoint X hXne hXclosed hXconv hf :=
  (existsUnique_isMinOn_of_isSmoothStronglyConvex X hXne hXclosed hXconv hf).choose_spec.2
    x ⟨hx, hmin⟩

/-- Constrained quadratic growth bound: for `x, xStar ∈ X` with `X` convex and `xStar` minimizing
an `L`-smooth `μ`-strongly convex objective `f` on `X`,
`μ / 2 * ‖x - xStar‖ ^ 2 ≤ f x - f xStar`. -/
theorem half_mu_norm_sub_sq_le_sub_of_isMinOn {μ L : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXconv : Convex ℝ X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f)
    {xStar x : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    (hx : x ∈ X) :
    μ / 2 * ‖x - xStar‖ ^ 2 ≤ f x - f xStar := by
  linarith [variational_ineq_of_isMinOn hXconv hf.differentiable hxStar hmin x hx,
    hf.quad_lower x xStar]

/-- Quadratic smoothness upper bound around a stationary point: if `gradient f xStar = 0`, then
`f x - f xStar ≤ L / 2 * ‖x - xStar‖ ^ 2` for every `x`. -/
theorem sub_le_half_L_norm_sub_sq_of_grad_eq_zero {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex μ L f)
    {xStar : EuclideanSpace ℝ (Fin d)} (hgrad : gradient f xStar = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    f x - f xStar ≤ L / 2 * ‖x - xStar‖ ^ 2 := by
  have hup := hf.quad_upper x xStar
  rwa [hgrad, inner_zero_left, sub_zero] at hup

/-- Optimal objective value `f^* = inf_{x ∈ X} f(x)` on a constraint set `X`. -/
noncomputable def optVal (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sInf (f '' X)

/-- Definitional unfolding of `optVal`. -/
theorem optVal_def (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    optVal X f = sInf (f '' X) :=
  by rfl

/-- If `xStar ∈ X` minimizes `f` on `X`, then `optVal X f = f xStar`. -/
theorem optVal_eq_of_isMinOn {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar) :
    optVal X f = f xStar := by
  rw [optVal_def]
  refine IsLeast.csInf_eq ⟨⟨xStar, hxStar, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hmin hy

/-- On a nonempty closed convex set `X`, `optVal X f` equals `f` evaluated at `optPoint`. -/
theorem optVal_eq_apply_optPoint {μ L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (X : Set (EuclideanSpace ℝ (Fin d))) (hXne : X.Nonempty) (hXclosed : IsClosed X)
    (hXconv : Convex ℝ X) (hf : IsSmoothStronglyConvex μ L f) :
    optVal X f = f (optPoint X hXne hXclosed hXconv hf) :=
  optVal_eq_of_isMinOn (optPoint_mem X hXne hXclosed hXconv hf)
    (optPoint_isMinOn X hXne hXclosed hXconv hf)

end ConstrainedProblem

end Papers.arxiv_2610_21139
