module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Motahareh Sohrabi, Jianxin You, Simon
   Lacoste-Julien, Eduard Gorbunov, Gauthier Gidel, "Accelerated and Stable Convergence with
   Anchored Generalized Optimistic Method", arXiv:2606.21528v2, https://arxiv.org/abs/2606.21528.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Order.SaddlePoint

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Deterministic Generalized Optimistic Method with Anchoring (GOMA): Case I

Formalization of the preliminaries, saddle-point equivalence, two-time-scale GOMA dynamics, and
accelerated $\mathcal{O}(1/k^2)$ last-iterate convergence guarantees for Case I
($\gamma_k = (1 - \beta_k)\eta_\ast$) from Sohrabi, You, Lacoste-Julien, Gorbunov, and Gidel
(`arXiv:2606.21528v2`).

## Main declarations

- `Papers.arxiv_2606_21528.IsMonotoneOperator`,
  `Papers.arxiv_2606_21528.IsLipschitzOperator`,
  `Papers.arxiv_2606_21528.isLipschitzOperator_iff_lipschitzWith`: monotone and $L$-Lipschitz
  operator predicates on real inner product spaces.
- `Papers.arxiv_2606_21528.IsSaddlePoint`, `Papers.arxiv_2606_21528.saddleGradOp`,
  `Papers.arxiv_2606_21528.isSaddlePoint_iff_saddleGradOp_eq_zero`,
  `Papers.arxiv_2606_21528.isMonotoneOperator_saddleGradOp`: equivalence between saddle points of
  smooth convex–concave functions and zeros of the associated monotone saddle gradient operator.
- `Papers.arxiv_2606_21528.gomaX`, `Papers.arxiv_2606_21528.gomaY`,
  `Papers.arxiv_2606_21528.gomaYPrev`, `Papers.arxiv_2606_21528.gomaPotential`: general GOMA
  iterates, special-case reductions (Generalized OM, Anchored Popov, Classical Popov), and
  Lyapunov potential.
- `Papers.arxiv_2606_21528.norm_add_sq_le_two_mul_sq`,
  `Papers.arxiv_2606_21528.norm_sub_sq_le_two_mul_sq`: elementary quadratic norm bounds.
- `Papers.arxiv_2606_21528.potential_decrease_eta_of_conds`,
  `Papers.arxiv_2606_21528.gomaTriangle_conds_and_nonneg_of_const_step`,
  `Papers.arxiv_2606_21528.gomaTriangle_last_iterate_bound`,
  `Papers.arxiv_2606_21528.gomaTriangle_last_iterate_edge_bound`,
  `Papers.arxiv_2606_21528.tendsto_gomaTriangle_bound_edge`: Case I
  ($\gamma_k = (1-\beta_k)\eta_\ast$) one-step potential decrease and $\mathcal{O}(1/k^2)$
  last-iterate convergence rate.

## Source correspondence

Anchored to the compiled LaTeX source of `arXiv:2606.21528v2`:

- Section 2: operator assumptions and saddle-point
  equivalence.
- Section 4: GOMA
  iteration, special cases, and Lyapunov potential.
- Lemma 1 (`\label{lemma:potential_eta}`, Appendix A.1 `\label{appx:lemma1}`).
- Theorem 1 (`\label{thm:main}`, Appendix A.2
  `\label{appx:thm:main}`).

## Formalization Notes

None in Section 2 or Section 4.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2606_21528

/-! ### Preliminaries: Monotone Lipschitz Operators and Saddle-Point Equivalence -/

section MonotoneOperatorDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An operator `G : E → E` on a real inner product space is *monotone* if
`0 ≤ ⟪G x - G y, x - y⟫_ℝ` for all `x, y : E`. -/
def IsMonotoneOperator (G : E → E) : Prop :=
  ∀ x y : E, 0 ≤ ⟪G x - G y, x - y⟫_ℝ

/-- Definitional unfolding of `IsMonotoneOperator`. -/
theorem isMonotoneOperator_def (G : E → E) :
    IsMonotoneOperator G = ∀ x y : E, 0 ≤ ⟪G x - G y, x - y⟫_ℝ :=
  rfl

/-- Logical equivalence unfolding `IsMonotoneOperator`. -/
@[simp, grind =]
theorem isMonotoneOperator_iff {G : E → E} :
    IsMonotoneOperator G ↔ ∀ x y : E, 0 ≤ ⟪G x - G y, x - y⟫_ℝ :=
  Iff.rfl

/-- Equivalence between `IsMonotoneOperator` and PaperLib's
`GameTheory.IsMonotoneOperatorOn Set.univ`. -/
theorem isMonotoneOperator_iff_gameTheory {G : E → E} :
    IsMonotoneOperator G ↔ GameTheory.IsMonotoneOperatorOn Set.univ G := by
  simp [isMonotoneOperator_iff, GameTheory.isMonotoneOperatorOn_iff]

/-- Equivalence between unconstrained Stampacchia variational inequality solutions
`GameTheory.IsVariationalInequalitySol Set.univ G xStar` and zeros `G xStar = 0`. -/
theorem isVariationalInequalitySol_univ_iff_eq_zero {G : E → E} {xStar : E} :
    GameTheory.IsVariationalInequalitySol Set.univ G xStar ↔ G xStar = 0 := by
  rw [GameTheory.isVariationalInequalitySol_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hxStar ↦ ⟨Set.mem_univ _, fun y _ ↦ ?_⟩⟩
  · have hy := h (xStar - G xStar) (Set.mem_univ _)
    have hsub : xStar - G xStar - xStar = -G xStar := by abel
    rw [hsub, inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at hy
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hy (sq_nonneg _)))
  · rw [hxStar, inner_zero_left]

end MonotoneOperatorDefs

section LipschitzOperatorDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- An operator `G : E → E` is *$L$-Lipschitz* if `‖G x - G y‖ ≤ L * ‖x - y‖` for all
`x, y : E`. -/
def IsLipschitzOperator (L : ℝ) (G : E → E) : Prop :=
  ∀ x y : E, ‖G x - G y‖ ≤ L * ‖x - y‖

/-- Definitional unfolding of `IsLipschitzOperator`. -/
theorem isLipschitzOperator_def (L : ℝ) (G : E → E) :
    IsLipschitzOperator L G = ∀ x y : E, ‖G x - G y‖ ≤ L * ‖x - y‖ :=
  rfl

/-- Logical equivalence unfolding `IsLipschitzOperator`. -/
@[simp, grind =]
theorem isLipschitzOperator_iff {L : ℝ} {G : E → E} :
    IsLipschitzOperator L G ↔ ∀ x y : E, ‖G x - G y‖ ≤ L * ‖x - y‖ :=
  Iff.rfl

/-- For `0 ≤ L`, `IsLipschitzOperator L G` coincides with Mathlib's
`LipschitzWith (⟨L, hL⟩ : ℝ≥0) G`. -/
theorem isLipschitzOperator_iff_lipschitzWith {L : ℝ} (hL : 0 ≤ L) {G : E → E} :
    IsLipschitzOperator L G ↔ LipschitzWith (⟨L, hL⟩ : ℝ≥0) G := by
  let Lnn : ℝ≥0 := ⟨L, hL⟩
  change (∀ x y : E, ‖G x - G y‖ ≤ (Lnn : ℝ) * ‖x - y‖) ↔ LipschitzWith Lnn G
  rw [lipschitzWith_iff_dist_le_mul]
  simp [dist_eq_norm]

/-- Every `L`-Lipschitz operator on a real normed space is continuous. -/
theorem IsLipschitzOperator.continuous {L : ℝ} {G : E → E} (hG : IsLipschitzOperator L G) :
    Continuous G := by
  rcases le_total 0 L with hL | hL
  · exact ((isLipschitzOperator_iff_lipschitzWith hL).mp hG).continuous
  · have hzero : IsLipschitzOperator 0 G := fun x y ↦
      (hG x y).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    exact ((isLipschitzOperator_iff_lipschitzWith le_rfl).mp hzero).continuous

/-- In a nontrivial space, an `L`-Lipschitz operator has `0 ≤ L`. -/
theorem IsLipschitzOperator.nonneg [Nontrivial E] {L : ℝ} {G : E → E}
    (hG : IsLipschitzOperator L G) : 0 ≤ L := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne E
  have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  exact nonneg_of_mul_nonneg_left ((norm_nonneg (G x - G y)).trans (hG x y)) hpos

end LipschitzOperatorDefs

section SaddlePointBase

variable {E₁ E₂ : Type*}

/-- A pair `(xStar, yStar) : E₁ × E₂` is a *saddle point* of `f : E₁ × E₂ → ℝ` if
`f (xStar, y) ≤ f (xStar, yStar) ≤ f (x, yStar)` for all `x : E₁` and `y : E₂`. -/
def IsSaddlePoint (f : E₁ × E₂ → ℝ) (zStar : E₁ × E₂) : Prop :=
  ∀ x : E₁, ∀ y : E₂, f (zStar.1, y) ≤ f zStar ∧ f zStar ≤ f (x, zStar.2)

/-- Definitional unfolding of `IsSaddlePoint`. -/
theorem isSaddlePoint_def (f : E₁ × E₂ → ℝ) (zStar : E₁ × E₂) :
    IsSaddlePoint f zStar =
      ∀ x : E₁, ∀ y : E₂, f (zStar.1, y) ≤ f zStar ∧ f zStar ≤ f (x, zStar.2) :=
  rfl

/-- Logical equivalence unfolding `IsSaddlePoint`. -/
@[simp, grind =]
theorem isSaddlePoint_iff {f : E₁ × E₂ → ℝ} {zStar : E₁ × E₂} :
    IsSaddlePoint f zStar ↔
      ∀ x : E₁, ∀ y : E₂, f (zStar.1, y) ≤ f zStar ∧ f zStar ≤ f (x, zStar.2) :=
  Iff.rfl

/-- Equivalence between `IsSaddlePoint` and Mathlib's `IsSaddlePointOn Set.univ Set.univ`. -/
theorem isSaddlePoint_iff_isSaddlePointOn {f : E₁ × E₂ → ℝ} {zStar : E₁ × E₂} :
    IsSaddlePoint f zStar ↔
      IsSaddlePointOn Set.univ Set.univ (Function.curry f) zStar.1 zStar.2 := by
  rw [isSaddlePoint_iff]
  refine ⟨fun h x _ y _ ↦ (h x y).1.trans (h x y).2, fun h x y ↦ ?_⟩
  exact ⟨h zStar.1 (Set.mem_univ _) y (Set.mem_univ _),
    h x (Set.mem_univ _) zStar.2 (Set.mem_univ _)⟩

end SaddlePointBase

section SaddlePoint

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- The saddle gradient operator `G (x, y) = (∇_x f(x, y), -∇_y f(x, y))` on
`WithLp 2 (E₁ × E₂)`. -/
noncomputable def saddleGradOp (f : E₁ × E₂ → ℝ) :
    WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂) :=
  fun z ↦ WithLp.toLp 2
    (gradient (fun u ↦ f (u, z.ofLp.2)) z.ofLp.1,
      -gradient (fun v ↦ f (z.ofLp.1, v)) z.ofLp.2)

/-- Definitional unfolding of `saddleGradOp`. -/
theorem saddleGradOp_def (f : E₁ × E₂ → ℝ) (z : WithLp 2 (E₁ × E₂)) :
    saddleGradOp f z = WithLp.toLp 2
      (gradient (fun u ↦ f (u, z.ofLp.2)) z.ofLp.1,
        -gradient (fun v ↦ f (z.ofLp.1, v)) z.ofLp.2) :=
  rfl

private lemma convexOn_univ_inner_gradient_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} (hconv : ConvexOn ℝ Set.univ g)
    (hdiff : Differentiable ℝ g) (x y : H) :
    ⟪gradient g x, y - x⟫_ℝ ≤ g y - g x := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id 0
    have hsmul : HasDerivAt (fun t : ℝ ↦ t • (y - x)) ((1 : ℝ) • (y - x)) 0 :=
      hid.smul_const (y - x)
    simpa using hsmul.const_add x
  have hderiv : HasDerivAt (fun t : ℝ ↦ g (x + t • (y - x)))
      ⟪gradient g x, y - x⟫_ℝ 0 := by
    have hfderiv : HasFDerivAt g (InnerProductSpace.toDual ℝ H (gradient g x))
        (x + (0 : ℝ) • (y - x)) := by
      simpa using (hdiff x).hasGradientAt.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ g (x + t • (y - x)))
        ((InnerProductSpace.toDual ℝ H (gradient g x)) (y - x)) 0 :=
      hfderiv.comp_hasDerivAt 0 hline
    simpa [InnerProductSpace.toDual_apply_apply] using hcomp
  have htendsto : Tendsto (fun t : ℝ ↦ (g (x + t • (y - x)) - g x) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪gradient g x, y - x⟫_ℝ) := by
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (g (x + t • (y - x)) - g x))
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪gradient g x, y - x⟫_ℝ) := by
      simpa [slope_def_field] using hderiv.tendsto_slope_zero_right
    simpa [div_eq_inv_mul] using hslope
  have hle_eventually : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (g (x + t • (y - x)) - g x) / t ≤ g y - g x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hineq : g (x + t • (y - x)) ≤ (1 - t) * g x + t * g y := by
      rw [hcomb]
      exact hconv.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.mpr ht.2.le)
        ht.1.le (sub_add_cancel 1 t)
    rw [div_le_iff₀ ht.1]
    linarith
  exact le_of_tendsto htendsto hle_eventually

private lemma isMin_univ_iff_gradient_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} (hconv : ConvexOn ℝ Set.univ g)
    (hdiff : Differentiable ℝ g) (xStar : H) :
    (∀ x : H, g xStar ≤ g x) ↔ gradient g xStar = 0 := by
  refine ⟨fun hmin ↦ ?_, fun hgrad x ↦ ?_⟩
  · have hloc : IsLocalMin g xStar := Filter.Eventually.of_forall hmin
    have hfderiv : fderiv ℝ g xStar = 0 := hloc.fderiv_eq_zero
    apply (InnerProductSpace.toDual ℝ H).injective
    rw [toDual_gradient, hfderiv, map_zero]
  · have hineq := convexOn_univ_inner_gradient_le hconv hdiff xStar x
    rw [hgrad, inner_zero_left] at hineq
    linarith

private lemma gradient_neg_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (h : H → ℝ) (y : H) :
    gradient (fun v ↦ -h v) y = -gradient h y := by
  apply (InnerProductSpace.toDual ℝ H).injective
  rw [map_neg, toDual_gradient, toDual_gradient]
  exact fderiv_neg

/-- For a differentiable convex–concave function `f : E₁ × E₂ → ℝ`, a point `(xStar, yStar)` is
a saddle point of `f` if and only if `saddleGradOp f (WithLp.toLp 2 (xStar, yStar)) = 0`. -/
theorem isSaddlePoint_iff_saddleGradOp_eq_zero {f : E₁ × E₂ → ℝ}
    (hconv : ∀ y : E₂, ConvexOn ℝ Set.univ (fun x ↦ f (x, y)))
    (hconc : ∀ x : E₁, ConcaveOn ℝ Set.univ (fun y ↦ f (x, y)))
    (hdiffX : ∀ y : E₂, Differentiable ℝ (fun x ↦ f (x, y)))
    (hdiffY : ∀ x : E₁, Differentiable ℝ (fun y ↦ f (x, y)))
    (zStar : E₁ × E₂) :
    IsSaddlePoint f zStar ↔ saddleGradOp f (WithLp.toLp 2 zStar) = 0 := by
  rw [isSaddlePoint_iff, saddleGradOp_def]
  have hxEquiv : (∀ x : E₁, f zStar ≤ f (x, zStar.2)) ↔
      gradient (fun u ↦ f (u, zStar.2)) zStar.1 = 0 :=
    isMin_univ_iff_gradient_eq_zero (hconv zStar.2) (hdiffX zStar.2) zStar.1
  have hyEquiv : (∀ y : E₂, f (zStar.1, y) ≤ f zStar) ↔
      -gradient (fun v ↦ f (zStar.1, v)) zStar.2 = 0 := by
    have hconvNeg : ConvexOn ℝ Set.univ (fun v ↦ -f (zStar.1, v)) :=
      (hconc zStar.1).neg
    have hdiffNeg : Differentiable ℝ (fun v ↦ -f (zStar.1, v)) :=
      fun v ↦ (hdiffY zStar.1 v).neg
    have hminNeg := isMin_univ_iff_gradient_eq_zero hconvNeg hdiffNeg zStar.2
    rw [gradient_neg_apply (fun v ↦ f (zStar.1, v)) zStar.2] at hminNeg
    constructor
    · intro h
      exact hminNeg.mp fun v ↦ neg_le_neg (h v)
    · intro h v
      exact neg_le_neg_iff.mp (hminNeg.mpr h v)
  constructor
  · intro h
    have hx : gradient (fun u ↦ f (u, zStar.2)) zStar.1 = 0 :=
      hxEquiv.mp fun x ↦ (h x zStar.2).2
    have hy : -gradient (fun v ↦ f (zStar.1, v)) zStar.2 = 0 :=
      hyEquiv.mp fun y ↦ (h zStar.1 y).1
    apply WithLp.ofLp_injective
    ext <;> simp [hx, hy]
  · intro h x y
    have hx0 : gradient (fun u ↦ f (u, zStar.2)) zStar.1 = 0 := by
      simpa using congrArg (fun w : WithLp 2 (E₁ × E₂) ↦ w.ofLp.1) h
    have hy0 : -gradient (fun v ↦ f (zStar.1, v)) zStar.2 = 0 := by
      simpa using congrArg (fun w : WithLp 2 (E₁ × E₂) ↦ w.ofLp.2) h
    exact ⟨hyEquiv.mpr hy0 y, hxEquiv.mpr hx0 x⟩

/-- If `f : E₁ × E₂ → ℝ` is convex in its first argument and concave in its second argument (and
separately differentiable), then its saddle gradient operator `saddleGradOp f` is monotone. -/
theorem isMonotoneOperator_saddleGradOp {f : E₁ × E₂ → ℝ}
    (hconv : ∀ y : E₂, ConvexOn ℝ Set.univ (fun x ↦ f (x, y)))
    (hconc : ∀ x : E₁, ConcaveOn ℝ Set.univ (fun y ↦ f (x, y)))
    (hdiffX : ∀ y : E₂, Differentiable ℝ (fun x ↦ f (x, y)))
    (hdiffY : ∀ x : E₁, Differentiable ℝ (fun y ↦ f (x, y))) :
    IsMonotoneOperator (saddleGradOp f) := by
  intro z₁ z₂
  rcases z₁ with ⟨x₁, y₁⟩
  rcases z₂ with ⟨x₂, y₂⟩
  have h1 := convexOn_univ_inner_gradient_le (hconv y₁) (hdiffX y₁) x₁ x₂
  have h2 := convexOn_univ_inner_gradient_le (hconv y₂) (hdiffX y₂) x₂ x₁
  have h3 : ⟪-gradient (fun v ↦ f (x₁, v)) y₁, y₂ - y₁⟫_ℝ ≤
      -f (x₁, y₂) - -f (x₁, y₁) := by
    rw [← gradient_neg_apply (fun v ↦ f (x₁, v)) y₁]
    exact convexOn_univ_inner_gradient_le (hconc x₁).neg (fun v ↦ (hdiffY x₁ v).neg) y₁ y₂
  have h4 : ⟪-gradient (fun v ↦ f (x₂, v)) y₂, y₁ - y₂⟫_ℝ ≤
      -f (x₂, y₁) - -f (x₂, y₂) := by
    rw [← gradient_neg_apply (fun v ↦ f (x₂, v)) y₂]
    exact convexOn_univ_inner_gradient_le (hconc x₂).neg (fun v ↦ (hdiffY x₂ v).neg) y₂ y₁
  rw [WithLp.prod_inner_apply]
  simp only [saddleGradOp_def, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
  have hx : 0 ≤ ⟪gradient (fun u ↦ f (u, y₁)) x₁ - gradient (fun u ↦ f (u, y₂)) x₂,
      x₁ - x₂⟫_ℝ + (f (x₂, y₁) - f (x₁, y₁) + (f (x₁, y₂) - f (x₂, y₂))) := by
    have hneg : x₂ - x₁ = -(x₁ - x₂) := by abel
    rw [hneg, inner_neg_right] at h1
    rw [inner_sub_left]
    linarith
  have hy : 0 ≤ ⟪-gradient (fun v ↦ f (x₁, v)) y₁ - -gradient (fun v ↦ f (x₂, v)) y₂,
      y₁ - y₂⟫_ℝ + (-f (x₁, y₂) - -f (x₁, y₁) + (-f (x₂, y₁) - -f (x₂, y₂))) := by
    have hneg : y₂ - y₁ = -(y₁ - y₂) := by abel
    rw [hneg, inner_neg_right] at h3
    rw [inner_sub_left]
    linarith
  linarith

end SaddlePoint

/-! ### General GOMA Iteration and Lyapunov Potential -/

section GeneralGOMA

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Auxiliary state pair `(x_k, y_{k-1})` for the Generalized Optimistic Method with Anchoring
(GOMA), initialized at `(x₀, x₀)` (`y_{-1} = x₀`). -/
noncomputable def gomaPair (G : E → E) (x₀ : E) (β γ η : ℕ → ℝ) : ℕ → E × E
  | 0 => (x₀, x₀)
  | k + 1 =>
    let p := gomaPair G x₀ β γ η k
    let yk := β k • x₀ + (1 - β k) • p.1 - γ k • G p.2
    (β k • x₀ + (1 - β k) • p.1 - η k • G yk, yk)

@[simp]
theorem gomaPair_zero (G : E → E) (x₀ : E) (β γ η : ℕ → ℝ) :
    gomaPair G x₀ β γ η 0 = (x₀, x₀) :=
  rfl

@[simp]
theorem gomaPair_succ (G : E → E) (x₀ : E) (β γ η : ℕ → ℝ) (k : ℕ) :
    gomaPair G x₀ β γ η (k + 1) =
      let p := gomaPair G x₀ β γ η k
      let yk := β k • x₀ + (1 - β k) • p.1 - γ k • G p.2
      (β k • x₀ + (1 - β k) • p.1 - η k • G yk, yk) :=
  rfl

/-- The primary iterate `x_k` of GOMA. -/
noncomputable def gomaX (G : E → E) (x₀ : E) (β γ η : ℕ → ℝ) (k : ℕ) : E :=
  (gomaPair G x₀ β γ η k).1

/-- The lagged exploration iterate `y_{k-1}` of GOMA, with `y_{-1} = x₀`. -/
noncomputable def gomaYPrev (G : E → E) (x₀ : E) (β γ η : ℕ → ℝ) (k : ℕ) : E :=
  (gomaPair G x₀ β γ η k).2

/-- The exploration iterate `y_k = β_k x₀ + (1 - β_k) x_k - γ_k G(y_{k-1})` of GOMA. -/
noncomputable def gomaY (G : E → E) (x₀ : E) (β γ η : ℕ → ℝ) (k : ℕ) : E :=
  β k • x₀ + (1 - β k) • gomaX G x₀ β γ η k - γ k • G (gomaYPrev G x₀ β γ η k)

/-- Definitional unfolding of `gomaX`. -/
theorem gomaX_def (G : E → E) (x₀ : E) (β γ η : ℕ → ℝ) (k : ℕ) :
    gomaX G x₀ β γ η k = (gomaPair G x₀ β γ η k).1 :=
  rfl

/-- Definitional unfolding of `gomaYPrev`. -/
theorem gomaYPrev_def (G : E → E) (x₀ : E) (β γ η : ℕ → ℝ) (k : ℕ) :
    gomaYPrev G x₀ β γ η k = (gomaPair G x₀ β γ η k).2 :=
  rfl

/-- Definitional unfolding of `gomaY`. -/
theorem gomaY_def (G : E → E) (x₀ : E) (β γ η : ℕ → ℝ) (k : ℕ) :
    gomaY G x₀ β γ η k =
      β k • x₀ + (1 - β k) • gomaX G x₀ β γ η k - γ k • G (gomaYPrev G x₀ β γ η k) :=
  rfl

@[simp]
theorem gomaX_zero (G : E → E) (x₀ : E) (β γ η : ℕ → ℝ) :
    gomaX G x₀ β γ η 0 = x₀ :=
  rfl

@[simp]
theorem gomaYPrev_zero (G : E → E) (x₀ : E) (β γ η : ℕ → ℝ) :
    gomaYPrev G x₀ β γ η 0 = x₀ :=
  rfl

@[simp]
theorem gomaYPrev_succ (G : E → E) (x₀ : E) (β γ η : ℕ → ℝ) (k : ℕ) :
    gomaYPrev G x₀ β γ η (k + 1) = gomaY G x₀ β γ η k :=
  rfl

@[simp]
theorem gomaX_succ (G : E → E) (x₀ : E) (β γ η : ℕ → ℝ) (k : ℕ) :
    gomaX G x₀ β γ η (k + 1) =
      β k • x₀ + (1 - β k) • gomaX G x₀ β γ η k - η k • G (gomaY G x₀ β γ η k) :=
  rfl

/-- Special case `β_k = 0`: GOMA reduces to the two-time-scale Generalized Optimistic Method. -/
theorem goma_beta_zero_eq (G : E → E) (x₀ : E) (γ η : ℕ → ℝ) (k : ℕ) :
    gomaY G x₀ (fun _ ↦ 0) γ η k =
        gomaX G x₀ (fun _ ↦ 0) γ η k - γ k • G (gomaYPrev G x₀ (fun _ ↦ 0) γ η k) ∧
      gomaX G x₀ (fun _ ↦ 0) γ η (k + 1) =
        gomaX G x₀ (fun _ ↦ 0) γ η k - η k • G (gomaY G x₀ (fun _ ↦ 0) γ η k) := by
  simp [gomaY_def]

/-- Special case `γ_k = η_k`: GOMA reduces to the Anchored Popov method. -/
theorem goma_gamma_eq_eta (G : E → E) (x₀ : E) (β η : ℕ → ℝ) (k : ℕ) :
    gomaY G x₀ β η η k =
        β k • x₀ + (1 - β k) • gomaX G x₀ β η η k - η k • G (gomaYPrev G x₀ β η η k) ∧
      gomaX G x₀ β η η (k + 1) =
        β k • x₀ + (1 - β k) • gomaX G x₀ β η η k - η k • G (gomaY G x₀ β η η k) := by
  simp [gomaY_def]

/-- Special case `β_k = 0` and `γ_k = η_k`: GOMA reduces to Popov's classical Optimistic
Method. -/
theorem goma_popov_eq (G : E → E) (x₀ : E) (η : ℕ → ℝ) (k : ℕ) :
    gomaY G x₀ (fun _ ↦ 0) η η k =
        gomaX G x₀ (fun _ ↦ 0) η η k - η k • G (gomaYPrev G x₀ (fun _ ↦ 0) η η k) ∧
      gomaX G x₀ (fun _ ↦ 0) η η (k + 1) =
        gomaX G x₀ (fun _ ↦ 0) η η k - η k • G (gomaY G x₀ (fun _ ↦ 0) η η k) := by
  simp [gomaY_def]

/-- The GOMA Lyapunov potential function:
`V_k = a_k ‖G(x_k)‖^2 + b_k ⟪G(x_k), x_k - x₀⟫ + c_k L^2 ‖x_k - y_{k-1}‖^2`. -/
noncomputable def gomaPotential (G : E → E) (L : ℝ) (x₀ : E) (a b c : ℕ → ℝ) (x yPrev : ℕ → E)
    (k : ℕ) : ℝ :=
  a k * ‖G (x k)‖ ^ 2 + b k * ⟪G (x k), x k - x₀⟫_ℝ + c k * L ^ 2 * ‖x k - yPrev k‖ ^ 2

/-- Definitional unfolding of `gomaPotential`. -/
theorem gomaPotential_def (G : E → E) (L : ℝ) (x₀ : E) (a b c : ℕ → ℝ) (x yPrev : ℕ → E)
    (k : ℕ) :
    gomaPotential G L x₀ a b c x yPrev k =
      a k * ‖G (x k)‖ ^ 2 + b k * ⟪G (x k), x k - x₀⟫_ℝ + c k * L ^ 2 * ‖x k - yPrev k‖ ^ 2 :=
  rfl

/-- At `k = 0`, since `x₀ = y_{-1}`, `gomaPotential` simplifies to `a 0 * ‖G x₀‖ ^ 2`. -/
@[simp]
theorem gomaPotential_zero_of_eq (G : E → E) (L : ℝ) (x₀ : E) (a b c : ℕ → ℝ) (x yPrev : ℕ → E)
    (hx : x 0 = x₀) (hy : yPrev 0 = x₀) :
    gomaPotential G L x₀ a b c x yPrev 0 = a 0 * ‖G x₀‖ ^ 2 := by
  simp [gomaPotential_def, hx, hy]

end GeneralGOMA

/-! ### Shared Algebraic & Hilbert-Space Inequalities -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Elementary norm-squared inequality `‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2`. -/
lemma norm_add_sq_le_two_mul_sq (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h0 : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real]
  rw [norm_sub_sq_real] at h0
  linarith

/-- Elementary norm-squared inequality `‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2`. -/
lemma norm_sub_sq_le_two_mul_sq (u v : E) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_sq_le_two_mul_sq u (-v)

/-- Nonnegativity of a `2 × 2` symmetric quadratic form on inner products: if `0 ≤ s₁₁`, `0 ≤ s₂₂`,
and `s₁₂ ^ 2 ≤ s₁₁ * s₂₂`, then `0 ≤ s₁₁ * ‖u‖ ^ 2 + 2 * s₁₂ * ⟪u, v⟫_ℝ + s₂₂ * ‖v‖ ^ 2`. -/
lemma inner_quadratic_nonneg {s₁₁ s₁₂ s₂₂ : ℝ} (h11 : 0 ≤ s₁₁) (h22 : 0 ≤ s₂₂)
    (hdet : s₁₂ ^ 2 ≤ s₁₁ * s₂₂) (u v : E) :
    0 ≤ s₁₁ * ‖u‖ ^ 2 + 2 * s₁₂ * ⟪u, v⟫_ℝ + s₂₂ * ‖v‖ ^ 2 := by
  rcases eq_or_lt_of_le h11 with rfl | h11_pos
  · have h12 : s₁₂ = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg s₁₂))
    simp only [zero_mul, zero_add, h12, mul_zero]
    exact mul_nonneg h22 (sq_nonneg _)
  · have hsq : 0 ≤ ‖s₁₁ • u + s₁₂ • v‖ ^ 2 + (s₁₁ * s₂₂ - s₁₂ ^ 2) * ‖v‖ ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg _))
    simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial] at hsq
    have hid : s₁₁ * (s₁₁ * ‖u‖ ^ 2 + 2 * s₁₂ * ⟪u, v⟫_ℝ + s₂₂ * ‖v‖ ^ 2) =
        s₁₁ ^ 2 * ‖u‖ ^ 2 + 2 * (s₁₂ * (s₁₁ * ⟪u, v⟫_ℝ)) + s₁₂ ^ 2 * ‖v‖ ^ 2 +
          (s₁₁ * s₂₂ - s₁₂ ^ 2) * ‖v‖ ^ 2 := by
      ring
    rw [← hid] at hsq
    exact nonneg_of_mul_nonneg_right hsq h11_pos

/-- Lower bound on `a * ‖G x‖ ^ 2 + b * ⟪G x, x - x₀⟫_ℝ` when `G` is monotone, `G xStar = 0`,
`0 < a`, and `0 ≤ b`. -/
lemma potential_anchor_lower_bound {G : E → E} (hmono : IsMonotoneOperator G)
    {xStar : E} (hxStar : G xStar = 0) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (x x₀ : E) :
    (a / 2) * ‖G x‖ ^ 2 - (b ^ 2 / (2 * a)) * ‖x₀ - xStar‖ ^ 2 ≤
      a * ‖G x‖ ^ 2 + b * ⟪G x, x - x₀⟫_ℝ := by
  have hmono_x : 0 ≤ ⟪G x, x - xStar⟫_ℝ := by
    have h := hmono x xStar
    rwa [hxStar, sub_zero] at h
  have hsplit : x - x₀ = (x - xStar) + (xStar - x₀) := by abel
  have hyoung : 0 ≤ ‖a • G x + b • (xStar - x₀)‖ ^ 2 := sq_nonneg _
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
    norm_sub_rev xStar x₀] at hyoung
  have hid : (2 * a) * ((a / 2) * ‖G x‖ ^ 2 + b * ⟪G x, xStar - x₀⟫_ℝ +
      (b ^ 2 / (2 * a)) * ‖x₀ - xStar‖ ^ 2) =
      a ^ 2 * ‖G x‖ ^ 2 + 2 * (b * (a * ⟪G x, xStar - x₀⟫_ℝ)) +
        b ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
    field_simp
  rw [← hid] at hyoung
  have hcross : 0 ≤ (a / 2) * ‖G x‖ ^ 2 + b * ⟪G x, xStar - x₀⟫_ℝ +
      (b ^ 2 / (2 * a)) * ‖x₀ - xStar‖ ^ 2 :=
    nonneg_of_mul_nonneg_right hyoung (by positivity)
  rw [hsplit, inner_add_right, mul_add]
  have hbmono : 0 ≤ b * ⟪G x, x - xStar⟫_ℝ := mul_nonneg hb hmono_x
  linarith

/-- Monotonicity anchoring identity shared across Case I, Case II, and Simplified GOMA. -/
lemma goma_monotone_cross_bound {G : E → E} (hmono : IsMonotoneOperator G)
    {x₀ xk xNext yk : E} {βk ηk bk bNext : ℝ} (hβ_pos : 0 < βk) (hβ_lt : βk < 1)
    (hbk : 0 ≤ bk) (hstep : xNext = βk • x₀ + (1 - βk) • xk - ηk • G yk)
    (hb : bNext = bk / (1 - βk)) :
    bk * ⟪G xk, xk - x₀⟫_ℝ - bNext * ⟪G xNext, xNext - x₀⟫_ℝ ≥
      bNext * ηk * ⟪G xNext, G yk⟫_ℝ +
        (bk * ηk / βk) * ⟪G xNext - G xk, G yk⟫_ℝ := by
  have h1mβ : 0 < 1 - βk := sub_pos.mpr hβ_lt
  have hdiff1 : xNext - xk = βk • (x₀ - xk) - ηk • G yk := by
    rw [hstep, smul_sub, sub_smul, one_smul]
    abel
  have hdiff2 : (1 - βk) • (xNext - xk) = βk • (x₀ - xNext) - ηk • G yk := by
    rw [hstep]
    module
  have hm : 0 ≤ ⟪G xNext - G xk, xNext - xk⟫_ℝ := hmono xNext xk
  have hm_scaled : 0 ≤ (1 - βk) * ⟪G xNext, xNext - xk⟫_ℝ -
      (1 - βk) * ⟪G xk, xNext - xk⟫_ℝ := by
    rw [inner_sub_left] at hm
    nlinarith
  have hleft : (1 - βk) * ⟪G xNext, xNext - xk⟫_ℝ =
      βk * ⟪G xNext, x₀ - xNext⟫_ℝ - ηk * ⟪G xNext, G yk⟫_ℝ := by
    rw [← inner_smul_right, hdiff2, inner_sub_right, inner_smul_right, inner_smul_right]
  have hright : (1 - βk) * ⟪G xk, xNext - xk⟫_ℝ =
      (1 - βk) * (βk * ⟪G xk, x₀ - xk⟫_ℝ - ηk * ⟪G xk, G yk⟫_ℝ) := by
    rw [hdiff1, inner_sub_right, inner_smul_right, inner_smul_right]
  rw [hleft, hright] at hm_scaled
  have hmul : 0 ≤ (bk / (βk * (1 - βk))) *
      ((βk * ⟪G xNext, x₀ - xNext⟫_ℝ - ηk * ⟪G xNext, G yk⟫_ℝ) -
        (1 - βk) * (βk * ⟪G xk, x₀ - xk⟫_ℝ - ηk * ⟪G xk, G yk⟫_ℝ)) :=
    mul_nonneg (div_nonneg hbk (mul_pos hβ_pos h1mβ).le) hm_scaled
  have hflip_k : ⟪G xk, x₀ - xk⟫_ℝ = -⟪G xk, xk - x₀⟫_ℝ := by
    rw [← inner_neg_right]; congr 1; abel
  have hflip_next : ⟪G xNext, x₀ - xNext⟫_ℝ = -⟪G xNext, xNext - x₀⟫_ℝ := by
    rw [← inner_neg_right]; congr 1; abel
  have hsub_inner : ⟪G xNext - G xk, G yk⟫_ℝ = ⟪G xNext, G yk⟫_ℝ - ⟪G xk, G yk⟫_ℝ :=
    inner_sub_left _ _ _
  rw [hflip_k, hflip_next] at hmul
  rw [hb, hsub_inner]
  have hid : (bk / (βk * (1 - βk))) *
      ((βk * -⟪G xNext, xNext - x₀⟫_ℝ - ηk * ⟪G xNext, G yk⟫_ℝ) -
        (1 - βk) * (βk * -⟪G xk, xk - x₀⟫_ℝ - ηk * ⟪G xk, G yk⟫_ℝ)) =
      (bk * ⟪G xk, xk - x₀⟫_ℝ - (bk / (1 - βk)) * ⟪G xNext, xNext - x₀⟫_ℝ) -
        ((bk / (1 - βk)) * ηk * ⟪G xNext, G yk⟫_ℝ +
          (bk * ηk / βk) * (⟪G xNext, G yk⟫_ℝ - ⟪G xk, G yk⟫_ℝ)) := by
    field_simp
    ring
  linarith

end Helpers

/-! ### Case I: Larger Update Step Schedule ($\gamma_k = (1 - \beta_k)\eta_k$) -/

section CaseI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First step-size condition for Case I GOMA:
`η (k + 1) ≤ β (k + 1) / (2 * M * η k * β k * (1 - β k))`. -/
def gomaTriangleCond1 (M : ℝ) (β η : ℕ → ℝ) (k : ℕ) : Prop :=
  η (k + 1) ≤ β (k + 1) / (2 * M * η k * β k * (1 - β k))

/-- Second step-size condition for Case I GOMA:
`0 ≤ 1 - 2 * M * η k ^ 2 * (1 - β k) ^ 2 - M * η k ^ 2 * β k ^ 2`. -/
def gomaTriangleCond2 (M : ℝ) (β η : ℕ → ℝ) (k : ℕ) : Prop :=
  0 ≤ 1 - 2 * M * η k ^ 2 * (1 - β k) ^ 2 - M * η k ^ 2 * β k ^ 2

/-- Third step-size condition for Case I GOMA:
`η (k + 1) ≤ (β (k + 1) / (2 * β k * (1 - β k))) *`
`((2 * (1 - β k ^ 2) - 4 * M * η k ^ 2 * (1 - β k) ^ 2 - β k ^ 2) /`
`(1 - 2 * M * η k ^ 2 * (1 - β k) ^ 2 - M * η k ^ 2 * β k ^ 2) * η k)`. -/
def gomaTriangleCond3 (M : ℝ) (β η : ℕ → ℝ) (k : ℕ) : Prop :=
  η (k + 1) ≤ (β (k + 1) / (2 * β k * (1 - β k))) *
    ((2 * (1 - β k ^ 2) - 4 * M * η k ^ 2 * (1 - β k) ^ 2 - β k ^ 2) /
      (1 - 2 * M * η k ^ 2 * (1 - β k) ^ 2 - M * η k ^ 2 * β k ^ 2) * η k)

/-- One-step potential residual coefficient $\widetilde{c}_{k+1}$ for Case I GOMA. -/
noncomputable def gomaTriangleResidualCoeff (θ M : ℝ) (β η a c : ℕ → ℝ) (k : ℕ) : ℝ :=
  a k * θ / (2 * M * η k ^ 2 * (1 - β k) ^ 2) - c (k + 1)

/-- **One-step potential decrease for Case I GOMA (general condition form)**:
For monotone $L$-Lipschitz $G$ (`L > 0`) and Case I updates `γ k = (1 - β k) * η k`, if
`M = 2 * L ^ 2 * (1 + θ)` (`θ ≥ 0`) and `η` satisfies `gomaTriangleCond1`, `gomaTriangleCond2`, and
`gomaTriangleCond3` at step `k`, then
`V k - V (k + 1) ≥ gomaTriangleResidualCoeff θ M β η a c k * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2`. -/
theorem potential_decrease_eta_of_conds {G : E → E} {L θ M : ℝ}
    (hmono : IsMonotoneOperator G) (hLip : IsLipschitzOperator L G)
    (hL : 0 < L) (hθ : 0 ≤ θ) (hM : M = 2 * L ^ 2 * (1 + θ))
    {x₀ : E} {β η a b c : ℕ → ℝ} (k : ℕ)
    (hβ_pos : 0 < β k) (hβ_lt : β k < 1) (hβ_succ : 0 < β (k + 1))
    (hη_pos : 0 < η k) (hη_succ : 0 < η (k + 1)) (hbk : 0 < b k)
    (hb_succ : b (k + 1) = b k / (1 - β k))
    (ha_k : a k = b k * η k / (2 * β k))
    (ha_succ : a (k + 1) = b (k + 1) * η (k + 1) / (2 * β (k + 1)))
    (hc_k : c k = a k)
    (hc1 : gomaTriangleCond1 M β η k)
    (hc2 : gomaTriangleCond2 M β η k)
    (hc3 : gomaTriangleCond3 M β η k) :
    let γ : ℕ → ℝ := fun j ↦ (1 - β j) * η j
    let x := gomaX G x₀ β γ η
    let y := gomaY G x₀ β γ η
    let yPrev := gomaYPrev G x₀ β γ η
    gomaPotential G L x₀ a b c x yPrev k - gomaPotential G L x₀ a b c x yPrev (k + 1) ≥
      gomaTriangleResidualCoeff θ M β η a c k * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2 := by
  intro γ x y yPrev
  have h1mβ : 0 < 1 - β k := sub_pos.mpr hβ_lt
  have hM_pos : 0 < M := by rw [hM]; positivity
  have hak_pos : 0 < a k := by rw [ha_k]; positivity
  -- Step 1: Monotonicity cross bound (eq:inter-v_diff)
  have hx_succ : x (k + 1) = β k • x₀ + (1 - β k) • x k - η k • G (y k) :=
    gomaX_succ G x₀ β γ η k
  have hmono_cross := goma_monotone_cross_bound hmono hβ_pos hβ_lt hbk.le hx_succ hb_succ
  -- Step 2: Difference x_{k+1} - y_k (eq:h3) and Lipschitz bound (eq:h4)
  have hxy_diff : x (k + 1) - y k =
      -η k • (G (y k) - (1 - β k) • G (yPrev k)) := by
    dsimp only [x, y, yPrev]
    rw [gomaX_succ, gomaY_def]
    have hγk : γ k = η k * (1 - β k) := by dsimp only [γ]; ring
    rw [hγk, mul_smul, neg_smul, smul_sub]
    abel
  have hLip_step : ‖G (x (k + 1)) - G (y k)‖ ^ 2 + θ * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2 ≤
      (1 + θ) * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2 := by
    have h1 := hLip (x (k + 1)) (y k)
    have hsq : ‖G (x (k + 1)) - G (y k)‖ ^ 2 ≤ L ^ 2 * ‖x (k + 1) - y k‖ ^ 2 := by
      calc ‖G (x (k + 1)) - G (y k)‖ ^ 2
          ≤ (L * ‖x (k + 1) - y k‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = L ^ 2 * ‖x (k + 1) - y k‖ ^ 2 := by ring
    linarith
  have hnorm_xy : ‖x (k + 1) - y k‖ ^ 2 =
      η k ^ 2 * ‖(1 - β k) • (G (y k) - G (yPrev k)) + β k • G (y k)‖ ^ 2 := by
    rw [hxy_diff, neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hvec : G (y k) - (1 - β k) • G (yPrev k) =
        (1 - β k) • (G (y k) - G (yPrev k)) + β k • G (y k) := by
      module
    rw [hvec]
  have hsplit_gy : ‖(1 - β k) • (G (y k) - G (yPrev k)) + β k • G (y k)‖ ^ 2 ≤
      2 * (1 - β k) ^ 2 * ‖G (y k) - G (yPrev k)‖ ^ 2 + 2 * β k ^ 2 * ‖G (y k)‖ ^ 2 := by
    have h := norm_add_sq_le_two_mul_sq ((1 - β k) • (G (y k) - G (yPrev k))) (β k • G (y k))
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
    linarith
  have hgy_diff : ‖G (y k) - G (yPrev k)‖ ^ 2 ≤
      2 * (‖G (x k)‖ ^ 2 - 2 * ⟪G (x k), G (y k)⟫_ℝ + ‖G (y k)‖ ^ 2) +
        2 * L ^ 2 * ‖x k - yPrev k‖ ^ 2 := by
    have h0 : G (y k) - G (yPrev k) = (G (x k) - G (yPrev k)) - (G (x k) - G (y k)) := by abel
    have h1 := norm_sub_sq_le_two_mul_sq (G (x k) - G (yPrev k)) (G (x k) - G (y k))
    rw [← h0] at h1
    have h2 : ‖G (x k) - G (yPrev k)‖ ^ 2 ≤ L ^ 2 * ‖x k - yPrev k‖ ^ 2 := by
      calc ‖G (x k) - G (yPrev k)‖ ^ 2
          ≤ (L * ‖x k - yPrev k‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hLip (x k) (yPrev k)) 2
        _ = L ^ 2 * ‖x k - yPrev k‖ ^ 2 := by ring
    rw [norm_sub_sq_real (G (x k)) (G (y k))] at h1
    linarith
  have hquad_raw : ‖G (x (k + 1)) - G (y k)‖ ^ 2 + θ * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2 ≤
      2 * M * η k ^ 2 * (1 - β k) ^ 2 *
          (‖G (x k)‖ ^ 2 - 2 * ⟪G (x k), G (y k)⟫_ℝ + ‖G (y k)‖ ^ 2) +
        2 * L ^ 2 * M * η k ^ 2 * (1 - β k) ^ 2 * ‖x k - yPrev k‖ ^ 2 +
        M * η k ^ 2 * β k ^ 2 * ‖G (y k)‖ ^ 2 := by
    have hnonneg : 0 ≤ (1 + θ) * L ^ 2 * η k ^ 2 := by positivity
    calc ‖G (x (k + 1)) - G (y k)‖ ^ 2 + θ * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2
        ≤ (1 + θ) * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2 := hLip_step
      _ = (1 + θ) * L ^ 2 * η k ^ 2 *
            ‖(1 - β k) • (G (y k) - G (yPrev k)) + β k • G (y k)‖ ^ 2 := by
          rw [hnorm_xy]; ring
      _ ≤ (1 + θ) * L ^ 2 * η k ^ 2 *
            (2 * (1 - β k) ^ 2 * ‖G (y k) - G (yPrev k)‖ ^ 2 +
              2 * β k ^ 2 * ‖G (y k)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsplit_gy hnonneg
      _ ≤ (1 + θ) * L ^ 2 * η k ^ 2 *
            (2 * (1 - β k) ^ 2 *
              (2 * (‖G (x k)‖ ^ 2 - 2 * ⟪G (x k), G (y k)⟫_ℝ + ‖G (y k)‖ ^ 2) +
                2 * L ^ 2 * ‖x k - yPrev k‖ ^ 2) +
              2 * β k ^ 2 * ‖G (y k)‖ ^ 2) := by
          gcongr
      _ = _ := by rw [hM]; ring
  rw [norm_sub_sq_real] at hquad_raw
  -- Step 3: Scale by α := a k / (2 * M * η k ^ 2 * (1 - β k) ^ 2)
  set den := 2 * M * η k ^ 2 * (1 - β k) ^ 2
  have hden_pos : 0 < den := by positivity
  set α := a k / den
  have hα_pos : 0 < α := div_pos hak_pos hden_pos
  have hquad_scaled : 0 ≤ α * (
      -‖G (x (k + 1))‖ ^ 2 +
        2 * (1 - 2 * M * η k ^ 2 * (1 - β k) ^ 2) * ⟪G (x (k + 1)), G (y k)⟫_ℝ +
        2 * M * η k ^ 2 * (1 - β k) ^ 2 * ‖G (x k)‖ ^ 2 +
        4 * M * η k ^ 2 * (1 - β k) ^ 2 * ⟪G (x (k + 1)) - G (x k), G (y k)⟫_ℝ -
        (1 - 2 * M * η k ^ 2 * (1 - β k) ^ 2 - M * η k ^ 2 * β k ^ 2) * ‖G (y k)‖ ^ 2 -
        θ * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2 +
        2 * L ^ 2 * M * η k ^ 2 * (1 - β k) ^ 2 * ‖x k - yPrev k‖ ^ 2) := by
    refine mul_nonneg hα_pos.le ?_
    rw [inner_sub_left]
    linarith
  -- Step 4: Verify PSD of S_k
  set s11 := a k / den - a (k + 1)
  set s12 := -(a k * (1 - 2 * M * η k ^ 2 * (1 - β k) ^ 2)) / den + b (k + 1) * η k / 2
  set s22 := a k / den * (1 - 2 * M * η k ^ 2 * (1 - β k) ^ 2 - M * η k ^ 2 * β k ^ 2)
  have hs11 : 0 ≤ s11 := by
    dsimp only [s11, den]
    rw [ha_k, ha_succ, hb_succ]
    rw [gomaTriangleCond1] at hc1
    have hdiff : b k * η k / (2 * β k) / (2 * M * η k ^ 2 * (1 - β k) ^ 2) -
        b k / (1 - β k) * η (k + 1) / (2 * β (k + 1)) =
        (b k / (2 * β (k + 1) * (1 - β k))) *
          (β (k + 1) / (2 * M * η k * β k * (1 - β k)) - η (k + 1)) := by
      field_simp
    rw [hdiff]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hc1)
  have hs22 : 0 ≤ s22 := by
    dsimp only [s22]
    exact mul_nonneg (div_nonneg hak_pos.le hden_pos.le) hc2
  have hsdet : s12 ^ 2 ≤ s11 * s22 := by
    set D := 1 - 2 * M * η k ^ 2 * (1 - β k) ^ 2 - M * η k ^ 2 * β k ^ 2
    have hD_pos : 0 < D := by
      rcases eq_or_lt_of_le hc2 with hD0 | hDpos
      · rw [gomaTriangleCond3, ← hD0, div_zero, zero_mul, mul_zero] at hc3
        linarith
      · exact hDpos
    have hs11_eq : s11 =
        (b k / (4 * M * η k * β k * (1 - β k) ^ 2)) *
          (1 - (2 * M * η k * β k * (1 - β k) / β (k + 1)) * η (k + 1)) := by
      dsimp only [s11, den]
      rw [ha_k, ha_succ, hb_succ]
      field_simp
      ring
    have hs12_eq : s12 =
        -(b k / (4 * M * η k * β k * (1 - β k) ^ 2)) *
          (1 - 2 * M * η k ^ 2 * (1 - β k)) := by
      dsimp only [s12, den]
      rw [ha_k, hb_succ]
      field_simp
      ring
    have hs22_eq : s22 = (b k / (4 * M * η k * β k * (1 - β k) ^ 2)) * D := by
      dsimp only [s22, D, den]
      rw [ha_k]
      field_simp
      ring
    rw [hs11_eq, hs12_eq, hs22_eq]
    set P := b k / (4 * M * η k * β k * (1 - β k) ^ 2)
    have hP_pos : 0 < P := by positivity
    have hD_ne : 1 - 2 * M * η k ^ 2 * (1 - β k) ^ 2 - M * η k ^ 2 * β k ^ 2 ≠ 0 :=
      hD_pos.ne'
    have h1mβ_ne : 1 - β k ≠ 0 := h1mβ.ne'
    have hdet_factor :
        P * (1 - (2 * M * η k * β k * (1 - β k) / β (k + 1)) * η (k + 1)) * (P * D) -
          (-P * (1 - 2 * M * η k ^ 2 * (1 - β k))) ^ 2 =
        P ^ 2 * D * (2 * M * η k * β k * (1 - β k) / β (k + 1)) *
          ((β (k + 1) / (2 * β k * (1 - β k))) *
            ((2 * (1 - β k ^ 2) - 4 * M * η k ^ 2 * (1 - β k) ^ 2 - β k ^ 2) / D * η k) -
            η (k + 1)) := by
      have hD_eq : D = 1 - 2 * M * η k ^ 2 * (1 - β k) ^ 2 - M * η k ^ 2 * β k ^ 2 := rfl
      rw [hD_eq]
      field_simp
      ring
    have hge : 0 ≤ P ^ 2 * D * (2 * M * η k * β k * (1 - β k) / β (k + 1)) *
        ((β (k + 1) / (2 * β k * (1 - β k))) *
          ((2 * (1 - β k ^ 2) - 4 * M * η k ^ 2 * (1 - β k) ^ 2 - β k ^ 2) / D * η k) -
          η (k + 1)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hc3)
    linarith
  have hquad_form := inner_quadratic_nonneg hs11 hs22 hsdet (G (x (k + 1))) (G (y k))
  -- Step 5: Combine everything into V_k - V_{k+1}
  have hyPrev_succ : yPrev (k + 1) = y k := gomaYPrev_succ G x₀ β γ η k
  have hα_mul : α * (-‖G (x (k + 1))‖ ^ 2 +
        2 * (1 - 2 * M * η k ^ 2 * (1 - β k) ^ 2) * ⟪G (x (k + 1)), G (y k)⟫_ℝ +
        2 * M * η k ^ 2 * (1 - β k) ^ 2 * ‖G (x k)‖ ^ 2 +
        4 * M * η k ^ 2 * (1 - β k) ^ 2 * ⟪G (x (k + 1)) - G (x k), G (y k)⟫_ℝ -
        (1 - 2 * M * η k ^ 2 * (1 - β k) ^ 2 - M * η k ^ 2 * β k ^ 2) * ‖G (y k)‖ ^ 2 -
        θ * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2 +
        2 * L ^ 2 * M * η k ^ 2 * (1 - β k) ^ 2 * ‖x k - yPrev k‖ ^ 2) =
      -α * ‖G (x (k + 1))‖ ^ 2 +
        2 * α * (1 - 2 * M * η k ^ 2 * (1 - β k) ^ 2) * ⟪G (x (k + 1)), G (y k)⟫_ℝ +
        a k * ‖G (x k)‖ ^ 2 +
        (b k * η k / β k) * ⟪G (x (k + 1)) - G (x k), G (y k)⟫_ℝ -
        s22 * ‖G (y k)‖ ^ 2 -
        (a k * θ / den) * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2 +
        a k * L ^ 2 * ‖x k - yPrev k‖ ^ 2 := by
    dsimp only [α, s22, den]
    rw [ha_k]
    field_simp
    ring
  have hs12_mul : 2 * s12 * ⟪G (x (k + 1)), G (y k)⟫_ℝ +
      2 * α * (1 - 2 * M * η k ^ 2 * (1 - β k) ^ 2) * ⟪G (x (k + 1)), G (y k)⟫_ℝ =
      b (k + 1) * η k * ⟪G (x (k + 1)), G (y k)⟫_ℝ := by
    dsimp only [s12, α, den]
    field_simp
    ring
  have hs11_mul : s11 * ‖G (x (k + 1))‖ ^ 2 - α * ‖G (x (k + 1))‖ ^ 2 =
      -a (k + 1) * ‖G (x (k + 1))‖ ^ 2 := by
    dsimp only [s11, α]
    ring
  simp only [gomaPotential_def, gomaTriangleResidualCoeff, hyPrev_succ]
  rw [hc_k]
  change a k * ‖G (x k)‖ ^ 2 + b k * ⟪G (x k), x k - x₀⟫_ℝ + a k * L ^ 2 * ‖x k - yPrev k‖ ^ 2 -
      (a (k + 1) * ‖G (x (k + 1))‖ ^ 2 + b (k + 1) * ⟪G (x (k + 1)), x (k + 1) - x₀⟫_ℝ +
        c (k + 1) * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2) ≥
    (a k * θ / den - c (k + 1)) * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2
  linarith

/-- **Constant step-size verification for Case I GOMA**:
For `θ = 2`, `M = 6 * L ^ 2`, `β_k = 2 / (k + 6)`, `b_k = b₀ * (k + 4) * (k + 5) / 20`,
`a_k = c_k = b₀ * η * (k + 4) * (k + 5) * (k + 6) / 80`, and constant step size
`0 < η ≤ 1 / (2 * √3 * L)` (`0 < L`, `0 < b₀`), all three step-size conditions and
`0 ≤ gomaTriangleResidualCoeff` hold for every `k : ℕ`, so the potential is non-increasing
(`V (k + 1) ≤ V k`). -/
theorem gomaTriangle_conds_and_nonneg_of_const_step {G : E → E} {L η b₀ : ℝ}
    (hmono : IsMonotoneOperator G) (hLip : IsLipschitzOperator L G)
    (hL : 0 < L) (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * Real.sqrt 3 * L)) (hb₀ : 0 < b₀)
    (x₀ : E) (k : ℕ) :
    let β : ℕ → ℝ := fun j ↦ 2 / ((j : ℝ) + 6)
    let ηSeq : ℕ → ℝ := fun _ ↦ η
    let γSeq : ℕ → ℝ := fun j ↦ (1 - β j) * ηSeq j
    let M : ℝ := 6 * L ^ 2
    let b : ℕ → ℝ := fun j ↦ b₀ * ((j : ℝ) + 4) * ((j : ℝ) + 5) / 20
    let a : ℕ → ℝ := fun j ↦ b₀ * η * ((j : ℝ) + 4) * ((j : ℝ) + 5) * ((j : ℝ) + 6) / 80
    let x := gomaX G x₀ β γSeq ηSeq
    let yPrev := gomaYPrev G x₀ β γSeq ηSeq
    gomaTriangleCond1 M β ηSeq k ∧
      gomaTriangleCond2 M β ηSeq k ∧
      gomaTriangleCond3 M β ηSeq k ∧
      0 ≤ gomaTriangleResidualCoeff 2 M β ηSeq a a k ∧
      gomaPotential G L x₀ a b a x yPrev (k + 1) ≤
        gomaPotential G L x₀ a b a x yPrev k := by
  intro β ηSeq γSeq M b a x yPrev
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1mβk : 1 - 2 / ((k : ℝ) + 6) = ((k : ℝ) + 4) / ((k : ℝ) + 6) := by
    field_simp; ring
  have hβk1 : (2 : ℝ) / (((k + 1 : ℕ) : ℝ) + 6) = 2 / ((k : ℝ) + 7) := by
    push_cast; ring
  have hMη_le : 6 * L ^ 2 * η ^ 2 ≤ 1 / 2 := by
    have hsq : η ^ 2 ≤ (1 / (2 * Real.sqrt 3 * L)) ^ 2 :=
      pow_le_pow_left₀ hη_pos.le hη_le 2
    have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hbound : 6 * L ^ 2 * η ^ 2 ≤ 6 * L ^ 2 * (1 / (2 * Real.sqrt 3 * L)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hid : 6 * L ^ 2 * (1 / (2 * Real.sqrt 3 * L)) ^ 2 = 1 / 2 := by
      field_simp
      rw [hsqrt]
      ring
    linarith
  have h2Mη_le : 2 * (6 * L ^ 2 * η ^ 2) ≤ 1 := by linarith
  have hc1 : gomaTriangleCond1 M β ηSeq k := by
    rw [gomaTriangleCond1]
    dsimp only [β, ηSeq, M]
    rw [hβk1, h1mβk]
    have hdiff : (2 / ((k : ℝ) + 7)) /
        (2 * (6 * L ^ 2) * η * (2 / ((k : ℝ) + 6)) * (((k : ℝ) + 4) / ((k : ℝ) + 6))) - η =
        ((k : ℝ) ^ 2 + 12 * (k : ℝ) + 36 - 2 * (6 * L ^ 2 * η ^ 2) *
          (((k : ℝ) + 7) * ((k : ℝ) + 4))) /
          (2 * (6 * L ^ 2) * η * ((k : ℝ) + 7) * ((k : ℝ) + 4)) := by
      field_simp
      ring
    have hnum : 0 ≤ (k : ℝ) ^ 2 + 12 * (k : ℝ) + 36 - 2 * (6 * L ^ 2 * η ^ 2) *
        (((k : ℝ) + 7) * ((k : ℝ) + 4)) := by
      have h1 : 2 * (6 * L ^ 2 * η ^ 2) * (((k : ℝ) + 7) * ((k : ℝ) + 4)) ≤
          1 * (((k : ℝ) + 7) * ((k : ℝ) + 4)) :=
        mul_le_mul_of_nonneg_right h2Mη_le (by positivity)
      nlinarith
    have hden : 0 < 2 * (6 * L ^ 2) * η * ((k : ℝ) + 7) * ((k : ℝ) + 4) := by positivity
    linarith [div_nonneg hnum hden.le]
  have hc2 : gomaTriangleCond2 M β ηSeq k := by
    rw [gomaTriangleCond2]
    dsimp only [β, ηSeq, M]
    rw [h1mβk]
    have hid : 1 - 2 * (6 * L ^ 2) * η ^ 2 * (((k : ℝ) + 4) / ((k : ℝ) + 6)) ^ 2 -
        (6 * L ^ 2) * η ^ 2 * (2 / ((k : ℝ) + 6)) ^ 2 =
        ((k : ℝ) ^ 2 + 12 * (k : ℝ) + 36 -
          (6 * L ^ 2 * η ^ 2) * (2 * ((k : ℝ) + 4) ^ 2 + 4)) / ((k : ℝ) + 6) ^ 2 := by
      field_simp
      ring
    have hnum : 0 ≤ (k : ℝ) ^ 2 + 12 * (k : ℝ) + 36 -
        (6 * L ^ 2 * η ^ 2) * (2 * ((k : ℝ) + 4) ^ 2 + 4) := by
      have h1 : (6 * L ^ 2 * η ^ 2) * (2 * ((k : ℝ) + 4) ^ 2 + 4) ≤
          (1 / 2) * (2 * ((k : ℝ) + 4) ^ 2 + 4) :=
        mul_le_mul_of_nonneg_right hMη_le (by positivity)
      nlinarith
    rw [hid]
    exact div_nonneg hnum (by positivity)
  have hc3 : gomaTriangleCond3 M β ηSeq k := by
    rw [gomaTriangleCond3]
    dsimp only [β, ηSeq, M]
    rw [hβk1, h1mβk]
    set t := 6 * L ^ 2 * η ^ 2
    set N_D := (k : ℝ) ^ 2 + 12 * (k : ℝ) + 36 - t * (2 * ((k : ℝ) + 4) ^ 2 + 4)
    have hND_pos : 0 < N_D := by
      have h1 : t * (2 * ((k : ℝ) + 4) ^ 2 + 4) ≤ (1 / 2) * (2 * ((k : ℝ) + 4) ^ 2 + 4) :=
        mul_le_mul_of_nonneg_right hMη_le (by positivity)
      dsimp only [N_D]
      nlinarith
    have hD_eq : 1 - 2 * (6 * L ^ 2) * η ^ 2 * (((k : ℝ) + 4) / ((k : ℝ) + 6)) ^ 2 -
        (6 * L ^ 2) * η ^ 2 * (2 / ((k : ℝ) + 6)) ^ 2 = N_D / ((k : ℝ) + 6) ^ 2 := by
      dsimp only [N_D, t]
      field_simp
      ring
    have hND_ne : N_D ≠ 0 := hND_pos.ne'
    have hdiff :
        (2 / ((k : ℝ) + 7) / (2 * (2 / ((k : ℝ) + 6)) * (((k : ℝ) + 4) / ((k : ℝ) + 6)))) *
        ((2 * (1 - (2 / ((k : ℝ) + 6)) ^ 2) -
          4 * (6 * L ^ 2) * η ^ 2 * (((k : ℝ) + 4) / ((k : ℝ) + 6)) ^ 2 -
          (2 / ((k : ℝ) + 6)) ^ 2) / (N_D / ((k : ℝ) + 6) ^ 2) * η) - η =
        η * (2 * (k : ℝ) +
          (1 - 2 * t) * (((k : ℝ) + 4) * ((k : ℝ) ^ 2 + 10 * (k : ℝ) + 18))) /
          (((k : ℝ) + 7) * ((k : ℝ) + 4) * N_D) := by
      have hND_def : N_D = (k : ℝ) ^ 2 + 12 * (k : ℝ) + 36 -
          (6 * L ^ 2 * η ^ 2) * (2 * ((k : ℝ) + 4) ^ 2 + 4) := rfl
      have ht_def : t = 6 * L ^ 2 * η ^ 2 := rfl
      rw [ht_def]
      field_simp
      rw [hND_def]
      ring
    have hnum : 0 ≤ η * (2 * (k : ℝ) +
        (1 - 2 * t) * (((k : ℝ) + 4) * ((k : ℝ) ^ 2 + 10 * (k : ℝ) + 18))) := by
      have h1m2t : 0 ≤ 1 - 2 * t := by dsimp only [t]; linarith
      positivity
    have hden : 0 < ((k : ℝ) + 7) * ((k : ℝ) + 4) * N_D := by positivity
    rw [hD_eq]
    linarith [div_nonneg hnum hden.le]
  have hres : 0 ≤ gomaTriangleResidualCoeff 2 M β ηSeq a a k := by
    rw [gomaTriangleResidualCoeff]
    dsimp only [β, ηSeq, M, a]
    rw [h1mβk]
    have hk1_4 : (((k + 1 : ℕ) : ℝ) + 4) = (k : ℝ) + 5 := by push_cast; ring
    have hk1_5 : (((k + 1 : ℕ) : ℝ) + 5) = (k : ℝ) + 6 := by push_cast; ring
    have hk1_6 : (((k + 1 : ℕ) : ℝ) + 6) = (k : ℝ) + 7 := by push_cast; ring
    rw [hk1_4, hk1_5, hk1_6]
    have hid : (b₀ * η * ((k : ℝ) + 4) * ((k : ℝ) + 5) * ((k : ℝ) + 6) / 80) * 2 /
        (2 * (6 * L ^ 2) * η ^ 2 * (((k : ℝ) + 4) / ((k : ℝ) + 6)) ^ 2) -
        b₀ * η * ((k : ℝ) + 5) * ((k : ℝ) + 6) * ((k : ℝ) + 7) / 80 =
        (b₀ * ((k : ℝ) + 5) * ((k : ℝ) + 6) / (80 * (6 * L ^ 2) * η * ((k : ℝ) + 4))) *
          (((k : ℝ) + 6) ^ 2 - (6 * L ^ 2 * η ^ 2) * ((k : ℝ) + 4) * ((k : ℝ) + 7)) := by
      field_simp
    have hnum : 0 ≤ ((k : ℝ) + 6) ^ 2 - (6 * L ^ 2 * η ^ 2) * ((k : ℝ) + 4) * ((k : ℝ) + 7) := by
      have h1 : (6 * L ^ 2 * η ^ 2) * (((k : ℝ) + 4) * ((k : ℝ) + 7)) ≤
          (1 / 2) * (((k : ℝ) + 4) * ((k : ℝ) + 7)) :=
        mul_le_mul_of_nonneg_right hMη_le (by positivity)
      nlinarith
    rw [hid]
    exact mul_nonneg (by positivity) hnum
  have hβ_pos : 0 < β k := by dsimp only [β]; positivity
  have hβ_lt : β k < 1 := by
    dsimp only [β]
    rw [div_lt_one (by positivity)]
    linarith
  have hβ_succ : 0 < β (k + 1) := by dsimp only [β]; positivity
  have hbk_pos : 0 < b k := by dsimp only [b]; positivity
  have hb_succ : b (k + 1) = b k / (1 - β k) := by
    dsimp only [b, β]
    push_cast
    have h1 : 1 - 2 / ((k : ℝ) + 6) = ((k : ℝ) + 4) / ((k : ℝ) + 6) := h1mβk
    rw [h1]
    field_simp
    ring
  have ha_k : a k = b k * ηSeq k / (2 * β k) := by
    dsimp only [a, b, β, ηSeq]
    field_simp
    ring
  have ha_succ : a (k + 1) = b (k + 1) * ηSeq (k + 1) / (2 * β (k + 1)) := by
    dsimp only [a, b, β, ηSeq]
    push_cast
    field_simp
    ring
  have hpot := potential_decrease_eta_of_conds (x₀ := x₀) (a := a) (b := b) (c := a)
    hmono hLip hL (by norm_num : (0 : ℝ) ≤ 2) (by dsimp only [M]; ring) k
    hβ_pos hβ_lt hβ_succ hη_pos hη_pos hbk_pos hb_succ ha_k ha_succ rfl hc1 hc2 hc3
  have hrhs : 0 ≤ gomaTriangleResidualCoeff 2 M β ηSeq a a k * L ^ 2 *
      ‖x (k + 1) - gomaY G x₀ β γSeq ηSeq k‖ ^ 2 := by
    positivity
  refine ⟨hc1, hc2, hc3, hres, ?_⟩
  linarith

/-- **Last-iterate convergence bound for Case I GOMA**:
For monotone $L$-Lipschitz $G$ with $G(x^\star) = 0$ and Case I GOMA with
$\beta_k = \frac{2}{k+6}$ and $\eta_\ast \in (0, \frac{1}{2\sqrt{3}L}]$, for every $k \ge 0$,
$$\|G(x_k)\|^2 \le \frac{16/\eta_\ast^2 + 72L^2}{(k+6)^2}\|x_0 - x^\star\|^2.$$ -/
theorem gomaTriangle_last_iterate_bound {G : E → E} {L η : ℝ}
    (hmono : IsMonotoneOperator G) (hLip : IsLipschitzOperator L G)
    (hL : 0 < L) (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * Real.sqrt 3 * L))
    (x₀ xStar : E) (hxStar : G xStar = 0) (k : ℕ) :
    let β : ℕ → ℝ := fun j ↦ 2 / ((j : ℝ) + 6)
    let γ : ℕ → ℝ := fun j ↦ (1 - β j) * η
    let x := gomaX G x₀ β γ (fun _ ↦ η)
    ‖G (x k)‖ ^ 2 ≤
      (16 / η ^ 2 + 72 * L ^ 2) / ((k : ℝ) + 6) ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
  intro β γ x
  let b : ℕ → ℝ := fun j ↦ ((j : ℝ) + 4) * ((j : ℝ) + 5) / 20
  let a : ℕ → ℝ := fun j ↦ η * ((j : ℝ) + 4) * ((j : ℝ) + 5) * ((j : ℝ) + 6) / 80
  let yPrev := gomaYPrev G x₀ β γ (fun _ ↦ η)
  have hV_le : gomaPotential G L x₀ a b a x yPrev k ≤
      gomaPotential G L x₀ a b a x yPrev 0 := by
    induction k with
    | zero => exact le_rfl
    | succ j ih =>
      have hstep := (gomaTriangle_conds_and_nonneg_of_const_step hmono hLip hL hη_pos hη_le
        zero_lt_one x₀ j).2.2.2.2
      have hstep' : gomaPotential G L x₀ a b a x yPrev (j + 1) ≤
          gomaPotential G L x₀ a b a x yPrev j := by
        simpa [b, a, x, yPrev, β, γ] using hstep
      exact hstep'.trans ih
  have hak_pos : 0 < a k := by dsimp only [a]; positivity
  have hbk_nonneg : 0 ≤ b k := by dsimp only [b]; positivity
  have hlower := potential_anchor_lower_bound hmono hxStar hak_pos hbk_nonneg (x k) x₀
  have hpot_k : a k * ‖G (x k)‖ ^ 2 + b k * ⟪G (x k), x k - x₀⟫_ℝ ≤
      gomaPotential G L x₀ a b a x yPrev k := by
    rw [gomaPotential_def]
    have hc_nonneg : 0 ≤ a k * L ^ 2 * ‖x k - yPrev k‖ ^ 2 := by positivity
    linarith
  have hpot_0 : gomaPotential G L x₀ a b a x yPrev 0 ≤
      (3 * η / 2) * L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
    rw [gomaPotential_zero_of_eq G L x₀ a b a x yPrev rfl rfl]
    have ha0 : a 0 = 3 * η / 2 := by dsimp only [a]; ring
    have hGx0 : ‖G x₀‖ ^ 2 ≤ L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
      have h := hLip x₀ xStar
      rw [hxStar, sub_zero] at h
      calc ‖G x₀‖ ^ 2 ≤ (L * ‖x₀ - xStar‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
        _ = L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by ring
    rw [ha0]
    calc (3 * η / 2) * ‖G x₀‖ ^ 2
        ≤ (3 * η / 2) * (L ^ 2 * ‖x₀ - xStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hGx0 (by positivity)
      _ = (3 * η / 2) * L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by ring
  have hcomb : (a k / 2) * ‖G (x k)‖ ^ 2 ≤
      ((3 * η / 2) * L ^ 2 + b k ^ 2 / (2 * a k)) * ‖x₀ - xStar‖ ^ 2 := by
    linarith
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hscale : ‖G (x k)‖ ^ 2 ≤
      (240 * L ^ 2 / (((k : ℝ) + 4) * ((k : ℝ) + 5) * ((k : ℝ) + 6)) +
        16 / (η ^ 2 * ((k : ℝ) + 6) ^ 2)) * ‖x₀ - xStar‖ ^ 2 := by
    have hmul : 0 ≤ 2 / a k := by positivity
    have h1 := mul_le_mul_of_nonneg_left hcomb hmul
    have hlhs : (2 / a k) * ((a k / 2) * ‖G (x k)‖ ^ 2) = ‖G (x k)‖ ^ 2 := by
      field_simp
    have hrhs : (2 / a k) * ((3 * η / 2) * L ^ 2 + b k ^ 2 / (2 * a k)) =
        240 * L ^ 2 / (((k : ℝ) + 4) * ((k : ℝ) + 5) * ((k : ℝ) + 6)) +
          16 / (η ^ 2 * ((k : ℝ) + 6) ^ 2) := by
      dsimp only [a, b]
      field_simp
      ring
    rw [hlhs, ← mul_assoc, hrhs] at h1
    exact h1
  have hpoly : 240 * L ^ 2 / (((k : ℝ) + 4) * ((k : ℝ) + 5) * ((k : ℝ) + 6)) ≤
      72 * L ^ 2 / ((k : ℝ) + 6) ^ 2 := by
    have h30 : 10 * ((k : ℝ) + 6) ≤
        3 * (((k : ℝ) + 4) * ((k : ℝ) + 5)) := by
      nlinarith [hk_nonneg]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpos6 : (0 : ℝ) < (k : ℝ) + 6 := by positivity
    calc 240 * L ^ 2 * ((k : ℝ) + 6) ^ 2
        = 24 * L ^ 2 * ((k : ℝ) + 6) * (10 * ((k : ℝ) + 6)) := by ring
      _ ≤ 24 * L ^ 2 * ((k : ℝ) + 6) * (3 * (((k : ℝ) + 4) * ((k : ℝ) + 5))) := by
          gcongr
      _ = 72 * L ^ 2 * (((k : ℝ) + 4) * ((k : ℝ) + 5) * ((k : ℝ) + 6)) := by ring
  have hconst : 240 * L ^ 2 / (((k : ℝ) + 4) * ((k : ℝ) + 5) * ((k : ℝ) + 6)) +
      16 / (η ^ 2 * ((k : ℝ) + 6) ^ 2) ≤ (16 / η ^ 2 + 72 * L ^ 2) / ((k : ℝ) + 6) ^ 2 := by
    have heq : 16 / (η ^ 2 * ((k : ℝ) + 6) ^ 2) + 72 * L ^ 2 / ((k : ℝ) + 6) ^ 2 =
        (16 / η ^ 2 + 72 * L ^ 2) / ((k : ℝ) + 6) ^ 2 := by
      field_simp
    linarith
  exact hscale.trans (mul_le_mul_of_nonneg_right hconst (sq_nonneg _))

/-- **Largest-step specialization for Case I GOMA**:
At the largest admissible step size $\eta_\ast = \frac{1}{2\sqrt{3}L}$, Case I GOMA attains
$$\|G(x_k)\|^2 \le \frac{264 L^2}{(k+6)^2}\|x_0 - x^\star\|^2.$$ -/
theorem gomaTriangle_last_iterate_edge_bound {G : E → E} {L : ℝ}
    (hmono : IsMonotoneOperator G) (hLip : IsLipschitzOperator L G) (hL : 0 < L)
    (x₀ xStar : E) (hxStar : G xStar = 0) (k : ℕ) :
    let η : ℝ := 1 / (2 * Real.sqrt 3 * L)
    let β : ℕ → ℝ := fun j ↦ 2 / ((j : ℝ) + 6)
    let γ : ℕ → ℝ := fun j ↦ (1 - β j) * η
    let x := gomaX G x₀ β γ (fun _ ↦ η)
    ‖G (x k)‖ ^ 2 ≤ 264 * L ^ 2 / ((k : ℝ) + 6) ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
  intro η β γ x
  have hη_pos : 0 < η := by positivity
  have hbound := gomaTriangle_last_iterate_bound hmono hLip hL hη_pos le_rfl x₀ xStar hxStar k
  have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hid : 16 / η ^ 2 + 72 * L ^ 2 = 264 * L ^ 2 := by
    dsimp only [η]
    field_simp
    rw [hsqrt]
    ring
  simpa [β, γ, x, hid] using hbound

/-- **Limiting rate constant for Case I GOMA as $\eta_\ast \to \frac{1}{2\sqrt{3}L}$**:
As $\eta_\ast \to \frac{1}{2\sqrt{3}L}$, the rate constant $\frac{16/\eta_\ast^2 + 72L^2}{(k+6)^2}$
converges to $\frac{264L^2}{(k+6)^2}$. -/
theorem tendsto_gomaTriangle_bound_edge {L : ℝ} (hL : 0 < L) (k : ℕ) :
    Tendsto (fun η : ℝ ↦ (16 / η ^ 2 + 72 * L ^ 2) / ((k : ℝ) + 6) ^ 2)
      (𝓝 (1 / (2 * Real.sqrt 3 * L)))
      (𝓝 (264 * L ^ 2 / ((k : ℝ) + 6) ^ 2)) := by
  set η₀ := 1 / (2 * Real.sqrt 3 * L)
  have hη₀_ne : η₀ ≠ 0 := by positivity
  have hk_ne : (k : ℝ) + 6 ≠ 0 := by positivity
  have hcont : ContinuousAt (fun η : ℝ ↦ (16 / η ^ 2 + 72 * L ^ 2) / ((k : ℝ) + 6) ^ 2) η₀ := by
    fun_prop (disch := first | exact pow_ne_zero 2 hη₀_ne | exact pow_ne_zero 2 hk_ne)
  have hval : (16 / η₀ ^ 2 + 72 * L ^ 2) / ((k : ℝ) + 6) ^ 2 =
      264 * L ^ 2 / ((k : ℝ) + 6) ^ 2 := by
    have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    dsimp only [η₀]
    field_simp
    rw [hsqrt]
    ring
  simpa [hval] using hcont.tendsto

end CaseI

end Papers.arxiv_2606_21528
