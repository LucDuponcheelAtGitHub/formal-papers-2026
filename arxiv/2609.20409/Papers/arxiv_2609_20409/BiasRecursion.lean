module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djamel Rassem Lamouri, Dorian Baudry,
   Nicolas Gast, "The Bias of Nonlinear Two-Time-scale Stochastic Approximation under Constant
   Step-Sizes", arXiv:2609.20409 (v1), https://arxiv.org/abs/2609.20409. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20409.ProblemBounds
public import Papers.arxiv_2609_20409.RiccatiSylvester

import Papers.arxiv_2609_20409.PoissonMarkov
import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# First-Order Taylor Remainders and Transformed Bias Recursions

This module formalizes the `C^2` Taylor linearization around the equilibrium `(h(y^*), y^*)`,
the mean-squared-error bound on expected Taylor remainders, and the joint, Riccati-transformed,
and Sylvester-transformed bias recursions from Appendix D of Djamel Rassem Lamouri, Dorian Baudry,
and Nicolas Gast, *"The Bias of Nonlinear Two-Time-scale Stochastic Approximation under Constant
Step-Sizes"* (`arXiv:2609.20409v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_20409.taylorRemFast`, `Papers.arxiv_2609_20409.taylorRemSlow`,
  `Papers.arxiv_2609_20409.taylorLipConst`, `Papers.arxiv_2609_20409.biasTrackingFactor`:
  first-order Taylor remainders `R_f`, `R_g` and constants `L_R = max M_{2f} M_{2g}` and
  `d_1 = max 2 (2 L_h^2 + 1)`.
- `Papers.arxiv_2609_20409.fderiv_uncurried_apply_eq_partialFDeriv`,
  `Papers.arxiv_2609_20409.norm_sub_fderiv_le_of_contDiff_two`,
  `Papers.arxiv_2609_20409.norm_taylorRemFast_le`,
  `Papers.arxiv_2609_20409.norm_taylorRemSlow_le`: partial-Jacobian decomposition of the joint
  Fréchet derivative and `C^2` quadratic remainder bounds.
- `Papers.arxiv_2609_20409.integral_norm_taylorRemFast_le`,
  `Papers.arxiv_2609_20409.integral_norm_taylorRemSlow_le`: reduction of expected Taylor
  remainder norms to `2 L_R d_1 (\mathrm{MSE}^x_j + \mathrm{MSE}^y_j)`.
- `Papers.arxiv_2609_20409.jointBiasVec`, `Papers.arxiv_2609_20409.riccatiBiasVec`,
  `Papers.arxiv_2609_20409.sylvesterBiasVec`, `Papers.arxiv_2609_20409.sylvesterBiasFast`,
  `Papers.arxiv_2609_20409.sylvesterBiasSlow`, `Papers.arxiv_2609_20409.biasResidualFast`,
  `Papers.arxiv_2609_20409.biasResidualSlow`, `Papers.arxiv_2609_20409.biasResidualVec`:
  concatenated and transformed bias vectors and perturbation residuals.
- `Papers.arxiv_2609_20409.concatenated_bias_recursion`,
  `Papers.arxiv_2609_20409.riccati_transformed_bias_recursion`,
  `Papers.arxiv_2609_20409.sylvester_transformed_bias_recursion`,
  `Papers.arxiv_2609_20409.sylvester_fast_bias_unrolled`,
  `Papers.arxiv_2609_20409.sylvester_slow_bias_unrolled`: coupled, block-triangular,
  block-diagonal, and unrolled fast/slow bias recursions.

## Source correspondence

- Appendix D (`Sections/Appendix_Sections/proof_thm_bias.tex:9-147`): `taylorRemFast`,
  `taylorRemSlow`, `taylorLipConst`, `norm_taylorRemFast_le`, `norm_taylorRemSlow_le`,
  `jointBiasVec`, `biasResidualFast`, `biasResidualSlow`, `biasResidualVec`,
  `concatenated_bias_recursion`.
- Appendix D (`proof_thm_bias.tex:257-362`): `riccatiBiasVec`,
  `riccati_transformed_bias_recursion`.
- Appendix D (`proof_thm_bias.tex:571-694`): `sylvesterBiasVec`, `sylvesterBiasFast`,
  `sylvesterBiasSlow`, `sylvesterBiasVec_eq_blockVec`, `sylvester_transformed_bias_recursion`,
  `sylvester_fast_bias_unrolled`, `sylvester_slow_bias_unrolled`.
- Appendix D (`proof_thm_bias.tex:846-901`): `biasTrackingFactor`,
  `integral_norm_taylorRemFast_le`, `integral_norm_taylorRemSlow_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2609_20409

/-! ### 1. First-Order Taylor Remainders and Quadratic Bounds -/

section TaylorRemainders

section Definitions

variable {ι_x ι_y : Type*}

/-- First-order Taylor remainder `R_f(x̃, ỹ)` of the averaged fast vector field `f_bar` expanded
around `(h(y^*), y^*)`. -/
def taylorRemFast [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    (f_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (x_tilde : EuclideanSpace ℝ ι_x) (y_tilde : EuclideanSpace ℝ ι_y) :
    EuclideanSpace ℝ ι_x :=
  f_bar (h yStar + x_tilde) (yStar + y_tilde) - f_bar (h yStar) yStar -
    (jacobianXX f_bar (h yStar) yStar).toEuclideanLin x_tilde -
    (jacobianXY f_bar (h yStar) yStar).toEuclideanLin y_tilde

/-- Definitional expansion of `Papers.arxiv_2609_20409.taylorRemFast`. -/
theorem taylorRemFast_def [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    (f_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (x_tilde : EuclideanSpace ℝ ι_x) (y_tilde : EuclideanSpace ℝ ι_y) :
    taylorRemFast f_bar h yStar x_tilde y_tilde =
      f_bar (h yStar + x_tilde) (yStar + y_tilde) - f_bar (h yStar) yStar -
        (jacobianXX f_bar (h yStar) yStar).toEuclideanLin x_tilde -
        (jacobianXY f_bar (h yStar) yStar).toEuclideanLin y_tilde := by rfl

/-- First-order Taylor remainder `R_g(x̃, ỹ)` of the averaged slow vector field `g_bar` expanded
around `(h(y^*), y^*)`. -/
def taylorRemSlow [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    (g_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_y)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (x_tilde : EuclideanSpace ℝ ι_x) (y_tilde : EuclideanSpace ℝ ι_y) :
    EuclideanSpace ℝ ι_y :=
  g_bar (h yStar + x_tilde) (yStar + y_tilde) - g_bar (h yStar) yStar -
    (jacobianYX g_bar (h yStar) yStar).toEuclideanLin x_tilde -
    (jacobianYY g_bar (h yStar) yStar).toEuclideanLin y_tilde

/-- Definitional expansion of `Papers.arxiv_2609_20409.taylorRemSlow`. -/
theorem taylorRemSlow_def [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    (g_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_y)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (x_tilde : EuclideanSpace ℝ ι_x) (y_tilde : EuclideanSpace ℝ ι_y) :
    taylorRemSlow g_bar h yStar x_tilde y_tilde =
      g_bar (h yStar + x_tilde) (yStar + y_tilde) - g_bar (h yStar) yStar -
        (jacobianYX g_bar (h yStar) yStar).toEuclideanLin x_tilde -
        (jacobianYY g_bar (h yStar) yStar).toEuclideanLin y_tilde := by rfl

/-- Combined second-derivative quadratic remainder constant `L_R = max M_{2f} M_{2g}`. -/
def taylorLipConst (M_2f M_2g : ℝ) : ℝ := max M_2f M_2g

/-- Definitional expansion of `Papers.arxiv_2609_20409.taylorLipConst`. -/
theorem taylorLipConst_def (M_2f M_2g : ℝ) :
    taylorLipConst M_2f M_2g = max M_2f M_2g := by rfl

/-- `taylorLipConst M_2f M_2g` is nonnegative whenever `0 ≤ M_2f`. -/
theorem taylorLipConst_nonneg {M_2f : ℝ} (hM2f : 0 ≤ M_2f) (M_2g : ℝ) :
    0 ≤ taylorLipConst M_2f M_2g := by
  rw [taylorLipConst_def]
  exact le_max_of_le_left hM2f

/-- `M_2f ≤ taylorLipConst M_2f M_2g`. -/
theorem le_taylorLipConst_left (M_2f M_2g : ℝ) : M_2f ≤ taylorLipConst M_2f M_2g := by
  rw [taylorLipConst_def]
  exact le_max_left M_2f M_2g

/-- `M_2g ≤ taylorLipConst M_2f M_2g`. -/
theorem le_taylorLipConst_right (M_2f M_2g : ℝ) : M_2g ≤ taylorLipConst M_2f M_2g := by
  rw [taylorLipConst_def]
  exact le_max_right M_2f M_2g

/-- Equilibrium tracking amplification factor `d_1 = max 2 (2 L_h^2 + 1)`. -/
def biasTrackingFactor (L_h : ℝ) : ℝ := max 2 (2 * L_h ^ 2 + 1)

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasTrackingFactor`. -/
theorem biasTrackingFactor_def (L_h : ℝ) :
    biasTrackingFactor L_h = max 2 (2 * L_h ^ 2 + 1) := by rfl

/-- Strict positivity of `Papers.arxiv_2609_20409.biasTrackingFactor`. -/
theorem biasTrackingFactor_pos (L_h : ℝ) : 0 < biasTrackingFactor L_h := by
  rw [biasTrackingFactor_def]
  exact lt_of_lt_of_le zero_lt_two (le_max_left 2 _)

/-- Nonnegativity of `Papers.arxiv_2609_20409.biasTrackingFactor`. -/
theorem biasTrackingFactor_nonneg (L_h : ℝ) : 0 ≤ biasTrackingFactor L_h :=
  (biasTrackingFactor_pos L_h).le

end Definitions

section CalculusBounds

/-- Partial-derivative decomposition of the Fréchet derivative of a jointly differentiable map
`p ↦ F p.1 p.2` on `EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y`. -/
theorem fderiv_uncurried_apply_eq_partialFDeriv {ι_x ι_y G : Type*} [Finite ι_x] [Finite ι_y]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → G)
    (x₀ δ_x : EuclideanSpace ℝ ι_x) (y₀ δ_y : EuclideanSpace ℝ ι_y)
    (hF : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ F p.1 p.2)
      (x₀, y₀)) :
    fderiv ℝ (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ F p.1 p.2) (x₀, y₀)
        (δ_x, δ_y) =
      partialFDerivFst F x₀ y₀ δ_x + partialFDerivSnd F x₀ y₀ δ_y := by
  rcases nonempty_fintype ι_x with ⟨_⟩; rcases nonempty_fintype ι_y with ⟨_⟩
  let uncurriedF : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y → G := fun p ↦ F p.1 p.2
  let inl := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ ι_x) (EuclideanSpace ℝ ι_y)
  let inr := ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ ι_x) (EuclideanSpace ℝ ι_y)
  let c_y : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y := (0, y₀)
  let c_x : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y := (x₀, 0)
  have hinl_eq : (fun x' : EuclideanSpace ℝ ι_x ↦ (x', y₀)) = fun x' ↦ c_y + inl x' := by
    funext x'; ext <;> simp [c_y, inl]
  have hinr_eq : (fun y' : EuclideanSpace ℝ ι_y ↦ (x₀, y')) = fun y' ↦ c_x + inr y' := by
    funext y'; ext <;> simp [c_x, inr]
  have hinl_deriv : HasFDerivAt (fun x' ↦ (x', y₀)) inl x₀ := by
    rw [hinl_eq]
    exact inl.hasFDerivAt.const_add c_y
  have hinr_deriv : HasFDerivAt (fun y' ↦ (x₀, y')) inr y₀ := by
    rw [hinr_eq]
    exact inr.hasFDerivAt.const_add c_x
  have hF' : HasFDerivAt uncurriedF (fderiv ℝ uncurriedF (x₀, y₀)) (x₀, y₀) := hF.hasFDerivAt
  have hcomp_x : HasFDerivAt (fun x' ↦ F x' y₀) ((fderiv ℝ uncurriedF (x₀, y₀)).comp inl) x₀ := by
    change HasFDerivAt (uncurriedF ∘ fun x' ↦ (x', y₀)) _ x₀
    exact hF'.comp x₀ hinl_deriv
  have hcomp_y : HasFDerivAt (fun y' ↦ F x₀ y') ((fderiv ℝ uncurriedF (x₀, y₀)).comp inr) y₀ := by
    change HasFDerivAt (uncurriedF ∘ fun y' ↦ (x₀, y')) _ y₀
    exact hF'.comp y₀ hinr_deriv
  have hpair : (δ_x, δ_y) = inl δ_x + inr δ_y := by ext <;> simp [inl, inr]
  rw [partialFDerivFst_def, partialFDerivSnd_def, hcomp_x.fderiv, hcomp_y.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add]
  exact congrArg (fderiv ℝ uncurriedF (x₀, y₀)) hpair

/-- Representation of the joint Fréchet derivative of `f_bar` in terms of `jacobianXX` and
`jacobianXY`. -/
theorem fderiv_uncurried_eq_jacobian_fast {ι_x ι_y : Type*} [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y]
    (f_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x)
    (x₀ δ_x : EuclideanSpace ℝ ι_x) (y₀ δ_y : EuclideanSpace ℝ ι_y)
    (hf : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ f_bar p.1 p.2)
      (x₀, y₀)) :
    fderiv ℝ (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ f_bar p.1 p.2) (x₀, y₀)
        (δ_x, δ_y) =
      (jacobianXX f_bar x₀ y₀).toEuclideanLin δ_x +
        (jacobianXY f_bar x₀ y₀).toEuclideanLin δ_y := by
  rw [fderiv_uncurried_apply_eq_partialFDeriv f_bar x₀ δ_x y₀ δ_y hf,
    jacobianXX_def, jacobianXY_def, toEuclideanLin_clmToMatrix, toEuclideanLin_clmToMatrix]

/-- Representation of the joint Fréchet derivative of `g_bar` in terms of `jacobianYX` and
`jacobianYY`. -/
theorem fderiv_uncurried_eq_jacobian_slow {ι_x ι_y : Type*} [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y]
    (g_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_y)
    (x₀ δ_x : EuclideanSpace ℝ ι_x) (y₀ δ_y : EuclideanSpace ℝ ι_y)
    (hg : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g_bar p.1 p.2)
      (x₀, y₀)) :
    fderiv ℝ (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g_bar p.1 p.2) (x₀, y₀)
        (δ_x, δ_y) =
      (jacobianYX g_bar x₀ y₀).toEuclideanLin δ_x +
        (jacobianYY g_bar x₀ y₀).toEuclideanLin δ_y := by
  rw [fderiv_uncurried_apply_eq_partialFDeriv g_bar x₀ δ_x y₀ δ_y hg,
    jacobianYX_def, jacobianYY_def, toEuclideanLin_clmToMatrix, toEuclideanLin_clmToMatrix]

/-- General `C^2` first-order Taylor remainder bound on normed spaces: if `Φ : E → G` is `C^2`
with second iterated Fréchet derivative uniformly bounded by `M`, then
`‖Φ (p + δ) - Φ p - fderiv ℝ Φ p δ‖ ≤ M * ‖δ‖ ^ 2` for all `p, δ : E`. -/
theorem norm_sub_fderiv_le_of_contDiff_two {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : E → G} {M : ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hM : ∀ q : E, ‖iteratedFDeriv ℝ 2 Φ q‖ ≤ M) (p δ : E) :
    ‖Φ (p + δ) - Φ p - fderiv ℝ Φ p δ‖ ≤ M * ‖δ‖ ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM p)
  have hΦ_succ : Differentiable ℝ Φ ∧ ContDiff ℝ 1 (fderiv ℝ Φ) := by
    have hs := contDiff_succ_iff_fderiv.mp (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) Φ from hΦ)
    exact ⟨hs.1, hs.2.2⟩
  have hdiffΦ : Differentiable ℝ Φ := hΦ_succ.1
  have hdiff_fderiv : Differentiable ℝ (fderiv ℝ Φ) :=
    (contDiff_one_iff_fderiv.mp hΦ_succ.2).1
  have hnorm_d2 : ∀ q : E, ‖fderiv ℝ (fderiv ℝ Φ) q‖ ≤ M := fun q ↦ by
    rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two Φ q,
      LinearIsometryEquiv.norm_map]
    exact hM q
  have hlip_fderiv : ∀ q : E, ‖fderiv ℝ Φ q - fderiv ℝ Φ p‖ ≤ M * ‖q - p‖ := fun q ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff_fderiv z)
      (fun z _ ↦ hnorm_d2 z) (Set.mem_univ p) (Set.mem_univ q)
  have hseg_bound : ∀ q ∈ segment ℝ p (p + δ), ‖fderiv ℝ Φ q - fderiv ℝ Φ p‖ ≤ M * ‖δ‖ := by
    intro q hq
    calc ‖fderiv ℝ Φ q - fderiv ℝ Φ p‖
        ≤ M * ‖q - p‖ := hlip_fderiv q
      _ ≤ M * ‖(p + δ) - p‖ :=
          mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hq) hM0
      _ = M * ‖δ‖ := by rw [add_sub_cancel_left]
  have hmvt := (convex_segment p (p + δ)).norm_image_sub_le_of_norm_fderiv_le'
    (fun q _ ↦ hdiffΦ q) hseg_bound (left_mem_segment ℝ p (p + δ))
    (right_mem_segment ℝ p (p + δ))
  simpa only [add_sub_cancel_left, mul_assoc, ← sq] using hmvt

private lemma prod_norm_le_add {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (u : E) (v : F) : ‖(u, v)‖ ≤ ‖u‖ + ‖v‖ :=
  max_le (le_add_of_nonneg_right (norm_nonneg v)) (le_add_of_nonneg_left (norm_nonneg u))

/-- Quadratic norm bound on `taylorRemFast` under `AssumptionB1`. -/
theorem norm_taylorRemFast_le {ι_x ι_y : Type*} [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y]
    {f_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x}
    {g_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_y}
    {h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x} {yStar : EuclideanSpace ℝ ι_y}
    {M_2f M_2g : ℝ} (hB1 : AssumptionB1 f_bar g_bar h yStar M_2f M_2g)
    (x_tilde : EuclideanSpace ℝ ι_x) (y_tilde : EuclideanSpace ℝ ι_y) :
    ‖taylorRemFast f_bar h yStar x_tilde y_tilde‖ ≤
      taylorLipConst M_2f M_2g * (‖x_tilde‖ + ‖y_tilde‖) ^ 2 := by
  let F : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x :=
    fun p ↦ f_bar p.1 p.2
  have hF_c2 : ContDiff ℝ 2 F := hB1.2.2.1
  have hF_diff : Differentiable ℝ F :=
    (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) F from hF_c2)).1
  have hrem_eq : taylorRemFast f_bar h yStar x_tilde y_tilde =
      F ((h yStar, yStar) + (x_tilde, y_tilde)) - F (h yStar, yStar) -
        fderiv ℝ F (h yStar, yStar) (x_tilde, y_tilde) := by
    rw [taylorRemFast_def,
      fderiv_uncurried_eq_jacobian_fast f_bar (h yStar) x_tilde yStar y_tilde (hF_diff _),
      sub_sub]
    rfl
  rw [hrem_eq]
  have hsq : ‖(x_tilde, y_tilde)‖ ^ 2 ≤ (‖x_tilde‖ + ‖y_tilde‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (prod_norm_le_add x_tilde y_tilde) 2
  calc ‖F ((h yStar, yStar) + (x_tilde, y_tilde)) - F (h yStar, yStar) -
          fderiv ℝ F (h yStar, yStar) (x_tilde, y_tilde)‖
      ≤ M_2f * ‖(x_tilde, y_tilde)‖ ^ 2 :=
        norm_sub_fderiv_le_of_contDiff_two hF_c2 hB1.2.2.2.2.1 (h yStar, yStar) (x_tilde, y_tilde)
    _ ≤ taylorLipConst M_2f M_2g * (‖x_tilde‖ + ‖y_tilde‖) ^ 2 :=
        mul_le_mul (le_taylorLipConst_left M_2f M_2g) hsq (sq_nonneg _)
          (taylorLipConst_nonneg hB1.1 M_2g)

/-- Quadratic norm bound on `taylorRemSlow` under `AssumptionB1`. -/
theorem norm_taylorRemSlow_le {ι_x ι_y : Type*} [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y]
    {f_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x}
    {g_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_y}
    {h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x} {yStar : EuclideanSpace ℝ ι_y}
    {M_2f M_2g : ℝ} (hB1 : AssumptionB1 f_bar g_bar h yStar M_2f M_2g)
    (x_tilde : EuclideanSpace ℝ ι_x) (y_tilde : EuclideanSpace ℝ ι_y) :
    ‖taylorRemSlow g_bar h yStar x_tilde y_tilde‖ ≤
      taylorLipConst M_2f M_2g * (‖x_tilde‖ + ‖y_tilde‖) ^ 2 := by
  let G : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_y :=
    fun p ↦ g_bar p.1 p.2
  have hG_c2 : ContDiff ℝ 2 G := hB1.2.2.2.1
  have hG_diff : Differentiable ℝ G :=
    (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) G from hG_c2)).1
  have hrem_eq : taylorRemSlow g_bar h yStar x_tilde y_tilde =
      G ((h yStar, yStar) + (x_tilde, y_tilde)) - G (h yStar, yStar) -
        fderiv ℝ G (h yStar, yStar) (x_tilde, y_tilde) := by
    rw [taylorRemSlow_def,
      fderiv_uncurried_eq_jacobian_slow g_bar (h yStar) x_tilde yStar y_tilde (hG_diff _),
      sub_sub]
    rfl
  rw [hrem_eq]
  have hsq : ‖(x_tilde, y_tilde)‖ ^ 2 ≤ (‖x_tilde‖ + ‖y_tilde‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (prod_norm_le_add x_tilde y_tilde) 2
  calc ‖G ((h yStar, yStar) + (x_tilde, y_tilde)) - G (h yStar, yStar) -
          fderiv ℝ G (h yStar, yStar) (x_tilde, y_tilde)‖
      ≤ M_2g * ‖(x_tilde, y_tilde)‖ ^ 2 :=
        norm_sub_fderiv_le_of_contDiff_two hG_c2 hB1.2.2.2.2.2.1 (h yStar, yStar)
          (x_tilde, y_tilde)
    _ ≤ taylorLipConst M_2f M_2g * (‖x_tilde‖ + ‖y_tilde‖) ^ 2 :=
        mul_le_mul (le_taylorLipConst_right M_2f M_2g) hsq (sq_nonneg _)
          (taylorLipConst_nonneg hB1.1 M_2g)

end CalculusBounds

section MSEReduction

private lemma continuous_toEuclideanLin {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Finite ι₂] (A : Matrix ι₂ ι₁ ℝ) : Continuous A.toEuclideanLin := by
  rcases nonempty_fintype ι₂ with ⟨_⟩
  exact (LinearMap.toContinuousLinearMap A.toEuclideanLin).continuous

private lemma sq_add_norm_le_tracking {ι_x ι_y : Type*} [Fintype ι_x] [Fintype ι_y]
    {h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x}
    {x' : EuclideanSpace ℝ ι_x} {y' yStar : EuclideanSpace ℝ ι_y} {L_h : ℝ}
    (hlip : ‖h y' - h yStar‖ ≤ L_h * ‖y' - yStar‖) :
    (‖x' - h yStar‖ + ‖y' - yStar‖) ^ 2 ≤
      2 * biasTrackingFactor L_h * (‖x' - h y'‖ ^ 2 + ‖y' - yStar‖ ^ 2) := by
  have htri : ‖x' - h yStar‖ ≤ ‖x' - h y'‖ + ‖h y' - h yStar‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x' - h y') (h y' - h yStar)
  have hsq1 : (‖x' - h yStar‖ + ‖y' - yStar‖) ^ 2 ≤
      2 * (‖x' - h yStar‖ ^ 2 + ‖y' - yStar‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x' - h yStar‖ - ‖y' - yStar‖)]
  have hsq2 : ‖x' - h yStar‖ ^ 2 ≤ 2 * ‖x' - h y'‖ ^ 2 + 2 * ‖h y' - h yStar‖ ^ 2 := by
    have hsum : ‖x' - h yStar‖ ^ 2 ≤ (‖x' - h y'‖ + ‖h y' - h yStar‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖x' - h y'‖ - ‖h y' - h yStar‖)]
  have hsq3 : ‖h y' - h yStar‖ ^ 2 ≤ L_h ^ 2 * ‖y' - yStar‖ ^ 2 := by
    have hp := pow_le_pow_left₀ (norm_nonneg _) hlip 2
    simpa only [mul_pow] using hp
  have hd1_a : 2 ≤ biasTrackingFactor L_h := by
    rw [biasTrackingFactor_def]; exact le_max_left 2 _
  have hd1_b : 2 * L_h ^ 2 + 1 ≤ biasTrackingFactor L_h := by
    rw [biasTrackingFactor_def]; exact le_max_right 2 _
  have hnx : 0 ≤ ‖x' - h y'‖ ^ 2 := sq_nonneg _
  have hny : 0 ≤ ‖y' - yStar‖ ^ 2 := sq_nonneg _
  nlinarith

private lemma integrable_mse_terms {ι_x ι_y Ξ Ω : Type*} [Fintype ι_x] [Fintype ι_y]
    [Fintype Ξ] [DecidableEq Ξ] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace Ξ]
    {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)}
    {x : ℕ → Ω → EuclideanSpace ℝ ι_x} {y : ℕ → Ω → EuclideanSpace ℝ ι_y} {ξ : ℕ → Ω → Ξ}
    {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
    {hK : ∀ x' y', (K x' y').IsUnichain}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x}
    {h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x}
    {yStar : EuclideanSpace ℝ ι_y} {L_K L_f μ_f : ℝ}
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k))
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y)
    (hA2 : AssumptionA2 μ x y ξ K L_K)
    (hA3 : AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f)
    (hyStar : yStar ∈ 𝒴) (j : ℕ) :
    Integrable (fun ω ↦ ‖x j ω - h (y j ω)‖ ^ 2) μ ∧
      Integrable (fun ω ↦ ‖y j ω - yStar‖ ^ 2) μ := by
  classical
  have hh_cont : ContinuousOn h 𝒴 := continuousOn_of_lipschitzOn fun y₁ hy₁ y₂ hy₂ ↦ by
    simpa only [dist_eq_norm] using equilibrium_lipschitz hA1 hA2 hA3 y₁ hy₁ y₂ hy₂
  let h_ext := 𝒴.piecewise h 0
  have hh_ext_meas : Measurable h_ext :=
    hh_cont.measurable_piecewise continuousOn_const hA1.2.1.isClosed.measurableSet
  have hx_ae : (fun ω ↦ ‖x j ω - h_ext (y j ω)‖ ^ 2) =ᵐ[μ]
      fun ω ↦ ‖x j ω - h (y j ω)‖ ^ 2 := by
    filter_upwards [(hA1.2.2 j).2] with ω hyω
    dsimp only [h_ext]
    rw [Set.piecewise_eq_of_mem _ _ _ hyω]
  have hx_asm : AEStronglyMeasurable (fun ω ↦ ‖x j ω - h (y j ω)‖ ^ 2) μ :=
    (((hx j).sub (hh_ext_meas.comp (hy j))).norm.pow_const 2).aestronglyMeasurable.congr hx_ae
  have hx_int : Integrable (fun ω ↦ ‖x j ω - h (y j ω)‖ ^ 2) μ := by
    refine Integrable.mono' (integrable_const (boundJointRadius 𝒳 𝒴 ^ 2)) hx_asm ?_
    filter_upwards [(hA1.2.2 j).1, (hA1.2.2 j).2] with ω hxω hyω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le_boundJointRadius_left hA1.1 hxω (hA3.2.2.2.2 _ hyω).1) 2
  have hy_int : Integrable (fun ω ↦ ‖y j ω - yStar‖ ^ 2) μ := by
    refine Integrable.mono' (integrable_const (boundJointRadius 𝒳 𝒴 ^ 2))
      (((hy j).sub measurable_const).norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [(hA1.2.2 j).2] with ω hyω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le_boundJointRadius_right hA1.2.1 hyω hyStar) 2
  exact ⟨hx_int, hy_int⟩

private lemma integral_norm_taylorRem_le_aux {ι_x ι_y ι_d Ξ Ω : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype ι_d]
    [Fintype Ξ] [DecidableEq Ξ] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace Ξ]
    {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)}
    {x : ℕ → Ω → EuclideanSpace ℝ ι_x} {y : ℕ → Ω → EuclideanSpace ℝ ι_y} {ξ : ℕ → Ω → Ξ}
    {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
    {hK : ∀ x' y', (K x' y').IsUnichain}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x}
    {h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x}
    {yStar : EuclideanSpace ℝ ι_y} {L_K L_f μ_f M_2f M_2g : ℝ}
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k))
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y)
    (hA2 : AssumptionA2 μ x y ξ K L_K)
    (hA3 : AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f)
    (hyStar : yStar ∈ 𝒴) (hM2f : 0 ≤ M_2f)
    {R : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_d}
    (hR_cont : Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ R p.1 p.2))
    (hR_bound : ∀ x_tilde y_tilde,
      ‖R x_tilde y_tilde‖ ≤ taylorLipConst M_2f M_2g * (‖x_tilde‖ + ‖y_tilde‖) ^ 2)
    (j : ℕ) :
    ∫ ω, ‖R (x j ω - h yStar) (y j ω - yStar)‖ ∂μ ≤
      2 * taylorLipConst M_2f M_2g * biasTrackingFactor (lipH K 𝒳 𝒴 f L_K L_f μ_f) *
        (mseX μ h x y j + mseY μ yStar y j) := by
  let L_R := taylorLipConst M_2f M_2g
  let L_h := lipH K 𝒳 𝒴 f L_K L_f μ_f
  have hLR : 0 ≤ L_R := taylorLipConst_nonneg hM2f M_2g
  obtain ⟨hx_mse_int, hy_mse_int⟩ := integrable_mse_terms hx hy hA1 hA2 hA3 hyStar j
  have hR_meas : Measurable (fun ω ↦ ‖R (x j ω - h yStar) (y j ω - yStar)‖) :=
    (measurable_comp_prod R hR_cont ((hx j).sub measurable_const)
      ((hy j).sub measurable_const)).norm
  have hR_int : Integrable (fun ω ↦ ‖R (x j ω - h yStar) (y j ω - yStar)‖) μ := by
    refine Integrable.mono' (integrable_const (L_R * (2 * boundJointRadius 𝒳 𝒴) ^ 2))
      hR_meas.aestronglyMeasurable ?_
    filter_upwards [(hA1.2.2 j).1, (hA1.2.2 j).2] with ω hxω hyω
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hdx : ‖x j ω - h yStar‖ ≤ boundJointRadius 𝒳 𝒴 :=
      norm_sub_le_boundJointRadius_left hA1.1 hxω (hA3.2.2.2.2 _ hyStar).1
    have hdy : ‖y j ω - yStar‖ ≤ boundJointRadius 𝒳 𝒴 :=
      norm_sub_le_boundJointRadius_right hA1.2.1 hyω hyStar
    have hsum : ‖x j ω - h yStar‖ + ‖y j ω - yStar‖ ≤ 2 * boundJointRadius 𝒳 𝒴 := by linarith
    exact (hR_bound _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hsum 2) hLR)
  have hrhs_int : Integrable (fun ω ↦
      (2 * L_R * biasTrackingFactor L_h) *
        (‖x j ω - h (y j ω)‖ ^ 2 + ‖y j ω - yStar‖ ^ 2)) μ :=
    (hx_mse_int.add hy_mse_int).const_mul _
  have hae : ∀ᵐ ω ∂μ, ‖R (x j ω - h yStar) (y j ω - yStar)‖ ≤
      (2 * L_R * biasTrackingFactor L_h) *
        (‖x j ω - h (y j ω)‖ ^ 2 + ‖y j ω - yStar‖ ^ 2) := by
    filter_upwards [(hA1.2.2 j).2] with ω hyω
    have hlip := equilibrium_lipschitz hA1 hA2 hA3 (y j ω) hyω yStar hyStar
    calc ‖R (x j ω - h yStar) (y j ω - yStar)‖
        ≤ L_R * (‖x j ω - h yStar‖ + ‖y j ω - yStar‖) ^ 2 := hR_bound _ _
      _ ≤ L_R * (2 * biasTrackingFactor L_h *
            (‖x j ω - h (y j ω)‖ ^ 2 + ‖y j ω - yStar‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (sq_add_norm_le_tracking hlip) hLR
      _ = (2 * L_R * biasTrackingFactor L_h) *
            (‖x j ω - h (y j ω)‖ ^ 2 + ‖y j ω - yStar‖ ^ 2) := by ring
  calc ∫ ω, ‖R (x j ω - h yStar) (y j ω - yStar)‖ ∂μ
      ≤ ∫ ω, (2 * L_R * biasTrackingFactor L_h) *
          (‖x j ω - h (y j ω)‖ ^ 2 + ‖y j ω - yStar‖ ^ 2) ∂μ :=
        integral_mono_ae hR_int hrhs_int hae
    _ = (2 * L_R * biasTrackingFactor L_h) *
          (mseX μ h x y j + mseY μ yStar y j) := by
        rw [integral_const_mul, integral_add hx_mse_int hy_mse_int, ← mseX_def, ← mseY_def]

/-- Expected fast Taylor remainder bound in terms of `mseX` and `mseY` under `A.1`--`A.4` and
`B.1`. -/
theorem integral_norm_taylorRemFast_le {ι_x ι_y Ξ Ω : Type*}
    [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    [Fintype Ξ] [DecidableEq Ξ] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace Ξ]
    {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)}
    {x : ℕ → Ω → EuclideanSpace ℝ ι_x} {y : ℕ → Ω → EuclideanSpace ℝ ι_y} {ξ : ℕ → Ω → Ξ}
    {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
    {hK : ∀ x' y', (K x' y').IsUnichain}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x}
    {g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y}
    {h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x}
    {yStar : EuclideanSpace ℝ ι_y} {L_K L_f μ_f L_g μ_g M_2f M_2g : ℝ}
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k))
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y)
    (hA2 : AssumptionA2 μ x y ξ K L_K)
    (hA3 : AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f)
    (hA4 : AssumptionA4 g (avgSlowField g K hK) 𝒴 h yStar L_g μ_g)
    (hB1 : AssumptionB1 (avgFastField f K hK) (avgSlowField g K hK) h yStar M_2f M_2g)
    (j : ℕ) :
    ∫ ω, ‖taylorRemFast (avgFastField f K hK) h yStar (x j ω - h yStar) (y j ω - yStar)‖ ∂μ ≤
      2 * taylorLipConst M_2f M_2g * biasTrackingFactor (lipH K 𝒳 𝒴 f L_K L_f μ_f) *
        (mseX μ h x y j + mseY μ yStar y j) := by
  let f_bar := avgFastField f K hK
  have hf_cont : Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ f_bar p.1 p.2) :=
    hB1.2.2.1.continuous
  have hR_cont : Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦
      taylorRemFast f_bar h yStar p.1 p.2) := by
    simp_rw [taylorRemFast_def]
    exact (((hf_cont.comp ((continuous_const.add continuous_fst).prodMk
        (continuous_const.add continuous_snd))).sub continuous_const).sub
      ((continuous_toEuclideanLin _).comp continuous_fst)).sub
      ((continuous_toEuclideanLin _).comp continuous_snd)
  exact integral_norm_taylorRem_le_aux hx hy hA1 hA2 hA3 hA4.2.2.2.1 hB1.1
    hR_cont (norm_taylorRemFast_le hB1) j

/-- Expected slow Taylor remainder bound in terms of `mseX` and `mseY` under `A.1`--`A.4` and
`B.1`. -/
theorem integral_norm_taylorRemSlow_le {ι_x ι_y Ξ Ω : Type*}
    [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    [Fintype Ξ] [DecidableEq Ξ] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace Ξ]
    {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)}
    {x : ℕ → Ω → EuclideanSpace ℝ ι_x} {y : ℕ → Ω → EuclideanSpace ℝ ι_y} {ξ : ℕ → Ω → Ξ}
    {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
    {hK : ∀ x' y', (K x' y').IsUnichain}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x}
    {g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y}
    {h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x}
    {yStar : EuclideanSpace ℝ ι_y} {L_K L_f μ_f L_g μ_g M_2f M_2g : ℝ}
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k))
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y)
    (hA2 : AssumptionA2 μ x y ξ K L_K)
    (hA3 : AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f)
    (hA4 : AssumptionA4 g (avgSlowField g K hK) 𝒴 h yStar L_g μ_g)
    (hB1 : AssumptionB1 (avgFastField f K hK) (avgSlowField g K hK) h yStar M_2f M_2g)
    (j : ℕ) :
    ∫ ω, ‖taylorRemSlow (avgSlowField g K hK) h yStar (x j ω - h yStar) (y j ω - yStar)‖ ∂μ ≤
      2 * taylorLipConst M_2f M_2g * biasTrackingFactor (lipH K 𝒳 𝒴 f L_K L_f μ_f) *
        (mseX μ h x y j + mseY μ yStar y j) := by
  let g_bar := avgSlowField g K hK
  have hg_cont : Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g_bar p.1 p.2) :=
    hB1.2.2.2.1.continuous
  have hR_cont : Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦
      taylorRemSlow g_bar h yStar p.1 p.2) := by
    simp_rw [taylorRemSlow_def]
    exact (((hg_cont.comp ((continuous_const.add continuous_fst).prodMk
        (continuous_const.add continuous_snd))).sub continuous_const).sub
      ((continuous_toEuclideanLin _).comp continuous_fst)).sub
      ((continuous_toEuclideanLin _).comp continuous_snd)
  exact integral_norm_taylorRem_le_aux hx hy hA1 hA2 hA3 hA4.2.2.2.1 hB1.1
    hR_cont (norm_taylorRemSlow_le hB1) j

end MSEReduction

end TaylorRemainders

/-! ### 2. Joint, Riccati-Transformed, and Sylvester-Transformed Bias Recursions -/

section TransformedBiasRecursions

section BiasVectors

variable {ι_x ι_y Ξ Ω : Type*}

/-- Concatenated joint bias vector `(Bias^x_k, Bias^y_k)` in `EuclideanSpace ℝ (ι_x ⊕ ι_y)`. -/
def jointBiasVec [Fintype ι_x] [Fintype ι_y] [MeasurableSpace Ω] (μ : Measure Ω)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (k : ℕ) :
    EuclideanSpace ℝ (ι_x ⊕ ι_y) :=
  blockVec (biasX μ h yStar x k) (biasY μ yStar y k)

/-- Definitional expansion of `Papers.arxiv_2609_20409.jointBiasVec`. -/
theorem jointBiasVec_def [Fintype ι_x] [Fintype ι_y] [MeasurableSpace Ω] (μ : Measure Ω)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (k : ℕ) :
    jointBiasVec μ h yStar x y k =
      blockVec (biasX μ h yStar x k) (biasY μ yStar y k) := by rfl

/-- Riccati-transformed joint bias vector `r_k = T b_k`. -/
def riccatiBiasVec [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    [MeasurableSpace Ω] (U : Matrix ι_x ι_y ℝ) (μ : Measure Ω)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (k : ℕ) :
    EuclideanSpace ℝ (ι_x ⊕ ι_y) :=
  (riccatiTransformMatrix U).toEuclideanLin (jointBiasVec μ h yStar x y k)

/-- Definitional expansion of `Papers.arxiv_2609_20409.riccatiBiasVec`. -/
theorem riccatiBiasVec_def [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    [MeasurableSpace Ω] (U : Matrix ι_x ι_y ℝ) (μ : Measure Ω)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (k : ℕ) :
    riccatiBiasVec U μ h yStar x y k =
      (riccatiTransformMatrix U).toEuclideanLin (jointBiasVec μ h yStar x y k) := by rfl

/-- Sylvester-transformed joint bias vector `s_k = (S T) b_k`. -/
def sylvesterBiasVec [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    [MeasurableSpace Ω] (U : Matrix ι_x ι_y ℝ) (X : Matrix ι_y ι_x ℝ) (μ : Measure Ω)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (k : ℕ) :
    EuclideanSpace ℝ (ι_x ⊕ ι_y) :=
  (sylvesterTransformMatrix X * riccatiTransformMatrix U).toEuclideanLin
    (jointBiasVec μ h yStar x y k)

/-- Definitional expansion of `Papers.arxiv_2609_20409.sylvesterBiasVec`. -/
theorem sylvesterBiasVec_def [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    [MeasurableSpace Ω] (U : Matrix ι_x ι_y ℝ) (X : Matrix ι_y ι_x ℝ) (μ : Measure Ω)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (k : ℕ) :
    sylvesterBiasVec U X μ h yStar x y k =
      (sylvesterTransformMatrix X * riccatiTransformMatrix U).toEuclideanLin
        (jointBiasVec μ h yStar x y k) := by rfl

/-- Composition identity `s_k = S r_k` relating `sylvesterBiasVec` and `riccatiBiasVec`. -/
theorem sylvesterBiasVec_eq_mul_riccatiBiasVec [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] [MeasurableSpace Ω]
    (U : Matrix ι_x ι_y ℝ) (X : Matrix ι_y ι_x ℝ) (μ : Measure Ω)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (k : ℕ) :
    sylvesterBiasVec U X μ h yStar x y k =
      (sylvesterTransformMatrix X).toEuclideanLin (riccatiBiasVec U μ h yStar x y k) := by
  rw [sylvesterBiasVec_def, riccatiBiasVec_def, Matrix.mul_toEuclideanLin_apply]

/-- Fast block `s^x_k = Bias^x_k + U Bias^y_k` of the Sylvester-transformed bias vector. -/
def sylvesterBiasFast [Fintype ι_x] [Fintype ι_y] [DecidableEq ι_y] [MeasurableSpace Ω]
    (U : Matrix ι_x ι_y ℝ) (μ : Measure Ω)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (k : ℕ) :
    EuclideanSpace ℝ ι_x :=
  biasX μ h yStar x k + U.toEuclideanLin (biasY μ yStar y k)

/-- Definitional expansion of `Papers.arxiv_2609_20409.sylvesterBiasFast`. -/
theorem sylvesterBiasFast_def [Fintype ι_x] [Fintype ι_y] [DecidableEq ι_y] [MeasurableSpace Ω]
    (U : Matrix ι_x ι_y ℝ) (μ : Measure Ω)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (k : ℕ) :
    sylvesterBiasFast U μ h yStar x y k =
      biasX μ h yStar x k + U.toEuclideanLin (biasY μ yStar y k) := by rfl

/-- Slow block `s^y_k = X Bias^x_k + (X U + I) Bias^y_k` of the Sylvester-transformed bias
vector. -/
def sylvesterBiasSlow [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    [MeasurableSpace Ω] (U : Matrix ι_x ι_y ℝ) (X : Matrix ι_y ι_x ℝ) (μ : Measure Ω)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (k : ℕ) :
    EuclideanSpace ℝ ι_y :=
  X.toEuclideanLin (biasX μ h yStar x k) + (X * U + 1).toEuclideanLin (biasY μ yStar y k)

/-- Definitional expansion of `Papers.arxiv_2609_20409.sylvesterBiasSlow`. -/
theorem sylvesterBiasSlow_def [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    [MeasurableSpace Ω] (U : Matrix ι_x ι_y ℝ) (X : Matrix ι_y ι_x ℝ) (μ : Measure Ω)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (k : ℕ) :
    sylvesterBiasSlow U X μ h yStar x y k =
      X.toEuclideanLin (biasX μ h yStar x k) +
        (X * U + 1).toEuclideanLin (biasY μ yStar y k) := by rfl

/-- Decomposition of `sylvesterBiasVec` into `blockVec` of `sylvesterBiasFast` and
`sylvesterBiasSlow`. -/
theorem sylvesterBiasVec_eq_blockVec [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] [MeasurableSpace Ω]
    (U : Matrix ι_x ι_y ℝ) (X : Matrix ι_y ι_x ℝ) (μ : Measure Ω)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (k : ℕ) :
    sylvesterBiasVec U X μ h yStar x y k =
      blockVec (sylvesterBiasFast U μ h yStar x y k)
        (sylvesterBiasSlow U X μ h yStar x y k) := by
  rw [sylvesterBiasVec_def, jointBiasVec_def, sylvesterTransform_mul_riccatiTransform,
    fromBlocks_toEuclideanLin_blockVec, sylvesterBiasFast_def, sylvesterBiasSlow_def]
  congr 1
  simp [Matrix.toEuclideanLin]

/-- Fast nonlinear Taylor and Markovian-noise bias residual at step `k`:
`-α (𝔼[R_f(x̃_k, ỹ_k)] + 𝔼[f(x_k, y_k, ξ_{k+1}) - f_bar(x_k, y_k)])`. -/
def biasResidualFast [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    [MeasurableSpace Ω] (μ : Measure Ω)
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (f_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (α : ℝ) (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) : EuclideanSpace ℝ ι_x :=
  -α • ((∫ ω, taylorRemFast f_bar h yStar (x k ω - h yStar) (y k ω - yStar) ∂μ) +
    ∫ ω, (f (x k ω) (y k ω) (ξ (k + 1) ω) - f_bar (x k ω) (y k ω)) ∂μ)

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasResidualFast`. -/
theorem biasResidualFast_def [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    [MeasurableSpace Ω] (μ : Measure Ω)
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (f_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (α : ℝ) (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    biasResidualFast μ f f_bar h yStar α x y ξ k =
      -α • ((∫ ω, taylorRemFast f_bar h yStar (x k ω - h yStar) (y k ω - yStar) ∂μ) +
        ∫ ω, (f (x k ω) (y k ω) (ξ (k + 1) ω) - f_bar (x k ω) (y k ω)) ∂μ) := by rfl

/-- Slow nonlinear Taylor and Markovian-noise bias residual at step `k`:
`-β (𝔼[R_g(x̃_k, ỹ_k)] + 𝔼[g(x_k, y_k, ξ_{k+1}) - g_bar(x_k, y_k)])`. -/
def biasResidualSlow [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    [MeasurableSpace Ω] (μ : Measure Ω)
    (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (g_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_y)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (β : ℝ) (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) : EuclideanSpace ℝ ι_y :=
  -β • ((∫ ω, taylorRemSlow g_bar h yStar (x k ω - h yStar) (y k ω - yStar) ∂μ) +
    ∫ ω, (g (x k ω) (y k ω) (ξ (k + 1) ω) - g_bar (x k ω) (y k ω)) ∂μ)

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasResidualSlow`. -/
theorem biasResidualSlow_def [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    [MeasurableSpace Ω] (μ : Measure Ω)
    (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (g_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_y)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (β : ℝ) (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    biasResidualSlow μ g g_bar h yStar β x y ξ k =
      -β • ((∫ ω, taylorRemSlow g_bar h yStar (x k ω - h yStar) (y k ω - yStar) ∂μ) +
        ∫ ω, (g (x k ω) (y k ω) (ξ (k + 1) ω) - g_bar (x k ω) (y k ω)) ∂μ) := by rfl

/-- Concatenated perturbation residual vector `ℛ_k` in `EuclideanSpace ℝ (ι_x ⊕ ι_y)`. -/
def biasResidualVec [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    [MeasurableSpace Ω] (μ : Measure Ω)
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (f_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x)
    (g_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_y)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (α β : ℝ) (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) : EuclideanSpace ℝ (ι_x ⊕ ι_y) :=
  blockVec (biasResidualFast μ f f_bar h yStar α x y ξ k)
    (biasResidualSlow μ g g_bar h yStar β x y ξ k)

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasResidualVec`. -/
theorem biasResidualVec_def [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    [MeasurableSpace Ω] (μ : Measure Ω)
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (f_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x)
    (g_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_y)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (α β : ℝ) (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    biasResidualVec μ f g f_bar g_bar h yStar α β x y ξ k =
      blockVec (biasResidualFast μ f f_bar h yStar α x y ξ k)
        (biasResidualSlow μ g g_bar h yStar β x y ξ k) := by rfl

end BiasVectors

section RecursionProofs

private lemma integral_toEuclideanLin_comp {ι₁ ι₂ Ω : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [MeasurableSpace Ω] {μ : Measure Ω} (A : Matrix ι₂ ι₁ ℝ)
    {φ : Ω → EuclideanSpace ℝ ι₁} (hφ : Integrable φ μ) :
    (∫ ω, A.toEuclideanLin (φ ω) ∂μ) = A.toEuclideanLin (∫ ω, φ ω ∂μ) :=
  (LinearMap.toContinuousLinearMap A.toEuclideanLin).integral_comp_comm hφ

private lemma integrable_toEuclideanLin_comp {ι₁ ι₂ Ω : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [MeasurableSpace Ω] {μ : Measure Ω} (A : Matrix ι₂ ι₁ ℝ)
    {φ : Ω → EuclideanSpace ℝ ι₁} (hφ : Integrable φ μ) :
    Integrable (fun ω ↦ A.toEuclideanLin (φ ω)) μ :=
  (LinearMap.toContinuousLinearMap A.toEuclideanLin).integrable_comp hφ

private lemma integrable_of_ae_mem_compact {ι_d Ω : Type*} [Fintype ι_d]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Set (EuclideanSpace ℝ ι_d)} (hS : IsCompact S)
    {z : Ω → EuclideanSpace ℝ ι_d} (hz_meas : Measurable z) (hz_ae : ∀ᵐ ω ∂μ, z ω ∈ S) :
    Integrable z μ := by
  refine Integrable.mono' (integrable_const (compactNormBound S)) hz_meas.aestronglyMeasurable ?_
  filter_upwards [hz_ae] with ω hω
  exact norm_le_compactNormBound hS hω

private lemma integral_add₄ {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} {a b c d : Ω → E}
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) (hd : Integrable d μ) :
    (∫ ω, (a ω + b ω + c ω + d ω) ∂μ) =
      (∫ ω, a ω ∂μ) + (∫ ω, b ω ∂μ) + (∫ ω, c ω ∂μ) + (∫ ω, d ω ∂μ) := by
  have hab : Integrable (fun ω ↦ a ω + b ω) μ := ha.add hb
  have habc : Integrable (fun ω ↦ a ω + b ω + c ω) μ := hab.add hc
  rw [integral_add habc hd, integral_add hab hc, integral_add ha hb]

private lemma integral_sub_const_prob {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z : Ω → E} (hz : Integrable z μ) (c : E) :
    (∫ ω, (z ω - c) ∂μ) = (∫ ω, z ω ∂μ) - c := by
  rw [integral_sub hz (integrable_const c), MeasureTheory.integral_const, probReal_univ, one_smul]

private lemma integrable_comp_cont_compact {ι_x ι_y ι_d Ω : Type*}
    [Finite ι_x] [Finite ι_y] [Fintype ι_d]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)}
    (h𝒳 : IsCompact 𝒳) (h𝒴 : IsCompact 𝒴)
    {u : Ω → EuclideanSpace ℝ ι_x} {v : Ω → EuclideanSpace ℝ ι_y}
    (hu : Measurable u) (hv : Measurable v)
    (hu_ae : ∀ᵐ ω ∂μ, u ω ∈ 𝒳) (hv_ae : ∀ᵐ ω ∂μ, v ω ∈ 𝒴)
    {F : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_d}
    (hF : Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ F p.1 p.2)) :
    Integrable (fun ω ↦ F (u ω) (v ω)) μ := by
  refine integrable_of_ae_mem_compact ((h𝒳.prod h𝒴).image hF)
    (measurable_comp_prod F hF hu hv) ?_
  filter_upwards [hu_ae, hv_ae] with ω huω hvω
  exact ⟨(u ω, v ω), Set.mk_mem_prod huω hvω, rfl⟩

private lemma blockVec_eq_iff {ι_x ι_y : Type*}
    {u₁ u₂ : EuclideanSpace ℝ ι_x} {v₁ v₂ : EuclideanSpace ℝ ι_y} :
    blockVec u₁ v₁ = blockVec u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i
      simpa [blockVec_inl] using congrArg (fun z ↦ z (Sum.inl i)) h
    · ext j
      simpa [blockVec_inr] using congrArg (fun z ↦ z (Sum.inr j)) h
  · rintro ⟨rfl, rfl⟩; rfl

private lemma unroll_linear_recursion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (s w : ℕ → EuclideanSpace ℝ ι)
    (hstep : ∀ j, s (j + 1) = A.toEuclideanLin (s j) + w j) (k : ℕ) :
    s (k + 1) = (A ^ (k + 1)).toEuclideanLin (s 0) +
      ∑ j ∈ Finset.range (k + 1), (A ^ (k - j)).toEuclideanLin (w j) := by
  induction k with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, pow_one, pow_zero]
    simpa [Matrix.toEuclideanLin] using hstep 0
  | succ k ih =>
    rw [hstep (k + 1), ih, map_add, ← Matrix.mul_toEuclideanLin_apply, ← pow_succ', map_sum]
    conv_rhs => rw [Finset.sum_range_succ, Nat.sub_self, pow_zero]
    have hshift :
        ∑ x ∈ Finset.range (k + 1), A.toEuclideanLin ((A ^ (k - x)).toEuclideanLin (w x)) =
          ∑ x ∈ Finset.range (k + 1), (A ^ (k + 1 - x)).toEuclideanLin (w x) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [← Matrix.mul_toEuclideanLin_apply, ← pow_succ',
        Nat.sub_add_comm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))]
    have hw_last : (1 : Matrix ι ι ℝ).toEuclideanLin (w (k + 1)) = w (k + 1) := by
      simp [Matrix.toEuclideanLin]
    rw [hshift, hw_last, add_assoc]

variable {ι_x ι_y Ξ Ω : Type*} [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
  [Finite Ξ] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
  {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)}
  {x : ℕ → Ω → EuclideanSpace ℝ ι_x} {y : ℕ → Ω → EuclideanSpace ℝ ι_y} {ξ : ℕ → Ω → Ξ}
  {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x}
  {g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y}
  {f_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x}
  {g_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_y}
  {h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x}
  {yStar : EuclideanSpace ℝ ι_y} {L_f μ_f L_g μ_g M_2f M_2g α β : ℝ}

/-- Concatenated joint bias recursion
`b_{k+1} = H_{α, β} b_k + ℛ_k` around `(h(y^*), y^*)`. -/
theorem concatenated_bias_recursion
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k)) (hξ : ∀ k, Measurable (ξ k))
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y)
    (hA3 : AssumptionA3 f f_bar 𝒳 𝒴 h L_f μ_f)
    (hA4 : AssumptionA4 g g_bar 𝒴 h yStar L_g μ_g)
    (hB1 : AssumptionB1 f_bar g_bar h yStar M_2f M_2g)
    (hRec : IsTTSARecursion f g α β x y ξ) (k : ℕ) :
    jointBiasVec μ h yStar x y (k + 1) =
      (linearizedBiasMatrix α β
        (jacobianXX f_bar (h yStar) yStar) (jacobianXY f_bar (h yStar) yStar)
        (jacobianYX g_bar (h yStar) yStar) (jacobianYY g_bar (h yStar) yStar)).toEuclideanLin
          (jointBiasVec μ h yStar x y k) +
        biasResidualVec μ f g f_bar g_bar h yStar α β x y ξ k := by
  rcases nonempty_fintype Ξ with ⟨_⟩
  let J_xx := jacobianXX f_bar (h yStar) yStar
  let J_xy := jacobianXY f_bar (h yStar) yStar
  let J_yx := jacobianYX g_bar (h yStar) yStar
  let J_yy := jacobianYY g_bar (h yStar) yStar
  have hyStar : yStar ∈ 𝒴 := hA4.2.2.2.1
  have hf_eq0 : f_bar (h yStar) yStar = 0 := (hA3.2.2.2.2 yStar hyStar).2
  have hg_eq0 : g_bar (h yStar) yStar = 0 := hA4.2.2.2.2.1
  have hx_int : ∀ m, Integrable (x m) μ := fun m ↦
    integrable_of_ae_mem_compact hA1.1 (hx m) (hA1.2.2 m).1
  have hy_int : ∀ m, Integrable (y m) μ := fun m ↦
    integrable_of_ae_mem_compact hA1.2.1 (hy m) (hA1.2.2 m).2
  have hxt_int : Integrable (fun ω ↦ x k ω - h yStar) μ := (hx_int k).sub (integrable_const _)
  have hyt_int : Integrable (fun ω ↦ y k ω - yStar) μ := (hy_int k).sub (integrable_const _)
  have hf_cont : ∀ ξ',
      Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ f p.1 p.2 ξ') :=
    fun ξ' ↦ continuous_of_lipschitz_prod (fun a b ↦ f a b ξ') fun a b c d ↦ hA3.2.2.1 a b c d ξ'
  have hg_cont : ∀ ξ',
      Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g p.1 p.2 ξ') :=
    fun ξ' ↦ continuous_of_lipschitz_prod (fun a b ↦ g a b ξ') fun a b c d ↦ hA4.2.2.1 a b c d ξ'
  have hf_eval_int : Integrable (fun ω ↦ f (x k ω) (y k ω) (ξ (k + 1) ω)) μ := by
    refine Integrable.mono' (integrable_const (boundF f 𝒳 𝒴 L_f))
      (measurable_eval_succ hx hy hξ (fun ξ' ↦ (hf_cont ξ').measurable) k).aestronglyMeasurable ?_
    filter_upwards [(hA1.2.2 k).1, (hA1.2.2 k).2] with ω hxω hyω
    exact norm_f_le_boundF hA1.1 hA1.2.1 hA3.1 hA3.2.2.1 hxω hyω _
  have hg_eval_int : Integrable (fun ω ↦ g (x k ω) (y k ω) (ξ (k + 1) ω)) μ := by
    refine Integrable.mono' (integrable_const (boundG g 𝒳 𝒴))
      (measurable_eval_succ hx hy hξ (fun ξ' ↦ (hg_cont ξ').measurable) k).aestronglyMeasurable ?_
    filter_upwards [(hA1.2.2 k).1, (hA1.2.2 k).2] with ω hxω hyω
    exact norm_g_le_boundG hA1.1 hA1.2.1 hg_cont hxω hyω _
  have hfbar_int : Integrable (fun ω ↦ f_bar (x k ω) (y k ω)) μ :=
    integrable_comp_cont_compact hA1.1 hA1.2.1 (hx k) (hy k)
      (hA1.2.2 k).1 (hA1.2.2 k).2 hB1.2.2.1.continuous
  have hgbar_int : Integrable (fun ω ↦ g_bar (x k ω) (y k ω)) μ :=
    integrable_comp_cont_compact hA1.1 hA1.2.1 (hx k) (hy k)
      (hA1.2.2 k).1 (hA1.2.2 k).2 hB1.2.2.2.1.continuous
  have hJxx_int := integrable_toEuclideanLin_comp J_xx hxt_int
  have hJxy_int := integrable_toEuclideanLin_comp J_xy hyt_int
  have hJyx_int := integrable_toEuclideanLin_comp J_yx hxt_int
  have hJyy_int := integrable_toEuclideanLin_comp J_yy hyt_int
  have hRf_eq : ∀ ω, taylorRemFast f_bar h yStar (x k ω - h yStar) (y k ω - yStar) =
      f_bar (x k ω) (y k ω) - J_xx.toEuclideanLin (x k ω - h yStar) -
        J_xy.toEuclideanLin (y k ω - yStar) := fun ω ↦ by
    simp [taylorRemFast_def, hf_eq0, J_xx, J_xy]
  have hRg_eq : ∀ ω, taylorRemSlow g_bar h yStar (x k ω - h yStar) (y k ω - yStar) =
      g_bar (x k ω) (y k ω) - J_yx.toEuclideanLin (x k ω - h yStar) -
        J_yy.toEuclideanLin (y k ω - yStar) := fun ω ↦ by
    simp [taylorRemSlow_def, hg_eq0, J_yx, J_yy]
  have hRf_int : Integrable
      (fun ω ↦ taylorRemFast f_bar h yStar (x k ω - h yStar) (y k ω - yStar)) μ := by
    have hfun : (fun ω ↦ taylorRemFast f_bar h yStar (x k ω - h yStar) (y k ω - yStar)) =
        fun ω ↦ f_bar (x k ω) (y k ω) - J_xx.toEuclideanLin (x k ω - h yStar) -
          J_xy.toEuclideanLin (y k ω - yStar) := funext hRf_eq
    rw [hfun]; exact (hfbar_int.sub hJxx_int).sub hJxy_int
  have hRg_int : Integrable
      (fun ω ↦ taylorRemSlow g_bar h yStar (x k ω - h yStar) (y k ω - yStar)) μ := by
    have hfun : (fun ω ↦ taylorRemSlow g_bar h yStar (x k ω - h yStar) (y k ω - yStar)) =
        fun ω ↦ g_bar (x k ω) (y k ω) - J_yx.toEuclideanLin (x k ω - h yStar) -
          J_yy.toEuclideanLin (y k ω - yStar) := funext hRg_eq
    rw [hfun]; exact (hgbar_int.sub hJyx_int).sub hJyy_int
  have hψ_int : Integrable
      (fun ω ↦ f (x k ω) (y k ω) (ξ (k + 1) ω) - f_bar (x k ω) (y k ω)) μ :=
    hf_eval_int.sub hfbar_int
  have hφ_int : Integrable
      (fun ω ↦ g (x k ω) (y k ω) (ξ (k + 1) ω) - g_bar (x k ω) (y k ω)) μ :=
    hg_eval_int.sub hgbar_int
  have hfast : biasX μ h yStar x (k + 1) =
      (1 - α • J_xx).toEuclideanLin (biasX μ h yStar x k) +
        (-α • J_xy).toEuclideanLin (biasY μ yStar y k) +
        biasResidualFast μ f f_bar h yStar α x y ξ k := by
    have hstep_x : (fun ω ↦ x (k + 1) ω - h yStar) =
        fun ω ↦ (x k ω - h yStar) - α • f (x k ω) (y k ω) (ξ (k + 1) ω) := by
      ext ω : 1; rw [((isTTSARecursion_iff.mp hRec) k ω).1]; abel
    have hαf_int : Integrable (fun ω ↦ α • f (x k ω) (y k ω) (ξ (k + 1) ω)) μ :=
      hf_eval_int.smul α
    have hbx_succ : biasX μ h yStar x (k + 1) =
        biasX μ h yStar x k - α • ∫ ω, f (x k ω) (y k ω) (ξ (k + 1) ω) ∂μ := by
      rw [biasX_def, ← integral_sub_const_prob (hx_int (k + 1)) (h yStar), hstep_x,
        integral_sub hxt_int hαf_int, integral_smul,
        integral_sub_const_prob (hx_int k) (h yStar), ← biasX_def]
    have hf_decomp : (∫ ω, f (x k ω) (y k ω) (ξ (k + 1) ω) ∂μ) =
        J_xx.toEuclideanLin (biasX μ h yStar x k) +
          J_xy.toEuclideanLin (biasY μ yStar y k) +
          (∫ ω, taylorRemFast f_bar h yStar (x k ω - h yStar) (y k ω - yStar) ∂μ) +
          ∫ ω, (f (x k ω) (y k ω) (ξ (k + 1) ω) - f_bar (x k ω) (y k ω)) ∂μ := by
      have hpw : (fun ω ↦ f (x k ω) (y k ω) (ξ (k + 1) ω)) =
          fun ω ↦ J_xx.toEuclideanLin (x k ω - h yStar) +
            J_xy.toEuclideanLin (y k ω - yStar) +
              taylorRemFast f_bar h yStar (x k ω - h yStar) (y k ω - yStar) +
            (f (x k ω) (y k ω) (ξ (k + 1) ω) - f_bar (x k ω) (y k ω)) := by
        ext ω : 1; rw [hRf_eq ω]; abel
      rw [hpw, integral_add₄ hJxx_int hJxy_int hRf_int hψ_int,
        integral_toEuclideanLin_comp J_xx hxt_int, integral_toEuclideanLin_comp J_xy hyt_int,
        integral_sub_const_prob (hx_int k) (h yStar), integral_sub_const_prob (hy_int k) yStar,
        ← biasX_def, ← biasY_def]
    rw [hbx_succ, hf_decomp, biasResidualFast_def]
    simp only [Matrix.toEuclideanLin, map_sub, map_smul, map_neg, Matrix.toLpLin_one,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.id_apply,
      neg_smul, smul_add]
    abel
  have hslow : biasY μ yStar y (k + 1) =
      (-β • J_yx).toEuclideanLin (biasX μ h yStar x k) +
        (1 - β • J_yy).toEuclideanLin (biasY μ yStar y k) +
        biasResidualSlow μ g g_bar h yStar β x y ξ k := by
    have hstep_y : (fun ω ↦ y (k + 1) ω - yStar) =
        fun ω ↦ (y k ω - yStar) - β • g (x k ω) (y k ω) (ξ (k + 1) ω) := by
      ext ω : 1; rw [((isTTSARecursion_iff.mp hRec) k ω).2]; abel
    have hβg_int : Integrable (fun ω ↦ β • g (x k ω) (y k ω) (ξ (k + 1) ω)) μ :=
      hg_eval_int.smul β
    have hby_succ : biasY μ yStar y (k + 1) =
        biasY μ yStar y k - β • ∫ ω, g (x k ω) (y k ω) (ξ (k + 1) ω) ∂μ := by
      rw [biasY_def, ← integral_sub_const_prob (hy_int (k + 1)) yStar, hstep_y,
        integral_sub hyt_int hβg_int, integral_smul,
        integral_sub_const_prob (hy_int k) yStar, ← biasY_def]
    have hg_decomp : (∫ ω, g (x k ω) (y k ω) (ξ (k + 1) ω) ∂μ) =
        J_yx.toEuclideanLin (biasX μ h yStar x k) +
          J_yy.toEuclideanLin (biasY μ yStar y k) +
          (∫ ω, taylorRemSlow g_bar h yStar (x k ω - h yStar) (y k ω - yStar) ∂μ) +
          ∫ ω, (g (x k ω) (y k ω) (ξ (k + 1) ω) - g_bar (x k ω) (y k ω)) ∂μ := by
      have hpw : (fun ω ↦ g (x k ω) (y k ω) (ξ (k + 1) ω)) =
          fun ω ↦ J_yx.toEuclideanLin (x k ω - h yStar) +
            J_yy.toEuclideanLin (y k ω - yStar) +
              taylorRemSlow g_bar h yStar (x k ω - h yStar) (y k ω - yStar) +
            (g (x k ω) (y k ω) (ξ (k + 1) ω) - g_bar (x k ω) (y k ω)) := by
        ext ω : 1; rw [hRg_eq ω]; abel
      rw [hpw, integral_add₄ hJyx_int hJyy_int hRg_int hφ_int,
        integral_toEuclideanLin_comp J_yx hxt_int, integral_toEuclideanLin_comp J_yy hyt_int,
        integral_sub_const_prob (hx_int k) (h yStar), integral_sub_const_prob (hy_int k) yStar,
        ← biasX_def, ← biasY_def]
    rw [hby_succ, hg_decomp, biasResidualSlow_def]
    simp only [Matrix.toEuclideanLin, map_sub, map_smul, map_neg, Matrix.toLpLin_one,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.id_apply,
      neg_smul, smul_add]
    abel
  rw [jointBiasVec_def, jointBiasVec_def, linearizedBiasMatrix_def,
    fromBlocks_toEuclideanLin_blockVec, biasResidualVec_def, ← blockVec_add, hfast, hslow]

/-- Riccati-transformed block-triangular bias recursion `r_{k+1} = Π r_k + T ℛ_k`. -/
theorem riccati_transformed_bias_recursion
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k)) (hξ : ∀ k, Measurable (ξ k))
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y)
    (hA3 : AssumptionA3 f f_bar 𝒳 𝒴 h L_f μ_f)
    (hA4 : AssumptionA4 g g_bar 𝒴 h yStar L_g μ_g)
    (hB1 : AssumptionB1 f_bar g_bar h yStar M_2f M_2g)
    (hRec : IsTTSARecursion f g α β x y ξ) (hα : α ≠ 0)
    {U : Matrix ι_x ι_y ℝ}
    (hU : IsRiccatiSolution (β / α) (jacobianXX f_bar (h yStar) yStar)
      (jacobianXY f_bar (h yStar) yStar) (jacobianYX g_bar (h yStar) yStar)
      (jacobianYY g_bar (h yStar) yStar) U)
    (k : ℕ) :
    riccatiBiasVec U μ h yStar x y (k + 1) =
      (riccatiTriangularMatrix α β (jacobianXX f_bar (h yStar) yStar)
        (jacobianYX g_bar (h yStar) yStar) (jacobianYY g_bar (h yStar) yStar) U).toEuclideanLin
          (riccatiBiasVec U μ h yStar x y k) +
        (riccatiTransformMatrix U).toEuclideanLin
          (biasResidualVec μ f g f_bar g_bar h yStar α β x y ξ k) := by
  let J_xx := jacobianXX f_bar (h yStar) yStar
  let J_xy := jacobianXY f_bar (h yStar) yStar
  let J_yx := jacobianYX g_bar (h yStar) yStar
  let J_yy := jacobianYY g_bar (h yStar) yStar
  have hTH : riccatiTransformMatrix U * linearizedBiasMatrix α β J_xx J_xy J_yx J_yy =
      riccatiTriangularMatrix α β J_xx J_yx J_yy U * riccatiTransformMatrix U := by
    calc riccatiTransformMatrix U * linearizedBiasMatrix α β J_xx J_xy J_yx J_yy
        = (riccatiTransformMatrix U * linearizedBiasMatrix α β J_xx J_xy J_yx J_yy *
            riccatiTransformInvMatrix U) * riccatiTransformMatrix U := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, riccatiTransformInvMatrix_mul, Matrix.mul_one]
      _ = riccatiTriangularMatrix α β J_xx J_yx J_yy U * riccatiTransformMatrix U := by
          rw [riccati_triangularization hα J_xx J_xy J_yx J_yy hU]
  rw [riccatiBiasVec_def, concatenated_bias_recursion hx hy hξ hA1 hA3 hA4 hB1 hRec k,
    map_add, ← Matrix.mul_toEuclideanLin_apply, hTH, Matrix.mul_toEuclideanLin_apply,
    ← riccatiBiasVec_def]

/-- Sylvester-transformed block-diagonal bias recursion `s_{k+1} = Λ s_k + (S T) ℛ_k`. -/
theorem sylvester_transformed_bias_recursion
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k)) (hξ : ∀ k, Measurable (ξ k))
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y)
    (hA3 : AssumptionA3 f f_bar 𝒳 𝒴 h L_f μ_f)
    (hA4 : AssumptionA4 g g_bar 𝒴 h yStar L_g μ_g)
    (hB1 : AssumptionB1 f_bar g_bar h yStar M_2f M_2g)
    (hRec : IsTTSARecursion f g α β x y ξ) (hα : α ≠ 0)
    {U : Matrix ι_x ι_y ℝ} {X : Matrix ι_y ι_x ℝ}
    (hU : IsRiccatiSolution (β / α) (jacobianXX f_bar (h yStar) yStar)
      (jacobianXY f_bar (h yStar) yStar) (jacobianYX g_bar (h yStar) yStar)
      (jacobianYY g_bar (h yStar) yStar) U)
    (hX : IsSylvesterSolution (β / α) (jacobianXX f_bar (h yStar) yStar)
      (jacobianYX g_bar (h yStar) yStar) (jacobianYY g_bar (h yStar) yStar) U X)
    (k : ℕ) :
    sylvesterBiasVec U X μ h yStar x y (k + 1) =
      (sylvesterDiagonalMatrix α β (jacobianXX f_bar (h yStar) yStar)
        (jacobianYX g_bar (h yStar) yStar) (jacobianYY g_bar (h yStar) yStar) U).toEuclideanLin
          (sylvesterBiasVec U X μ h yStar x y k) +
        (sylvesterTransformMatrix X * riccatiTransformMatrix U).toEuclideanLin
          (biasResidualVec μ f g f_bar g_bar h yStar α β x y ξ k) := by
  let J_xx := jacobianXX f_bar (h yStar) yStar
  let J_yx := jacobianYX g_bar (h yStar) yStar
  let J_yy := jacobianYY g_bar (h yStar) yStar
  have hSPi : sylvesterTransformMatrix X * riccatiTriangularMatrix α β J_xx J_yx J_yy U =
      sylvesterDiagonalMatrix α β J_xx J_yx J_yy U * sylvesterTransformMatrix X := by
    calc sylvesterTransformMatrix X * riccatiTriangularMatrix α β J_xx J_yx J_yy U
        = (sylvesterTransformMatrix X * riccatiTriangularMatrix α β J_xx J_yx J_yy U *
            sylvesterTransformInvMatrix X) * sylvesterTransformMatrix X := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, sylvesterTransformInvMatrix_mul, Matrix.mul_one]
      _ = sylvesterDiagonalMatrix α β J_xx J_yx J_yy U * sylvesterTransformMatrix X := by
          rw [sylvester_diagonalization hα J_xx J_yx J_yy U hX]
  rw [sylvesterBiasVec_eq_mul_riccatiBiasVec,
    riccati_transformed_bias_recursion hx hy hξ hA1 hA3 hA4 hB1 hRec hα hU k,
    map_add, ← Matrix.mul_toEuclideanLin_apply, ← Matrix.mul_toEuclideanLin_apply,
    hSPi, Matrix.mul_toEuclideanLin_apply, ← sylvesterBiasVec_eq_mul_riccatiBiasVec]

private lemma sylvester_component_steps
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k)) (hξ : ∀ k, Measurable (ξ k))
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y)
    (hA3 : AssumptionA3 f f_bar 𝒳 𝒴 h L_f μ_f)
    (hA4 : AssumptionA4 g g_bar 𝒴 h yStar L_g μ_g)
    (hB1 : AssumptionB1 f_bar g_bar h yStar M_2f M_2g)
    (hRec : IsTTSARecursion f g α β x y ξ) (hα : α ≠ 0)
    {U : Matrix ι_x ι_y ℝ} {X : Matrix ι_y ι_x ℝ}
    (hU : IsRiccatiSolution (β / α) (jacobianXX f_bar (h yStar) yStar)
      (jacobianXY f_bar (h yStar) yStar) (jacobianYX g_bar (h yStar) yStar)
      (jacobianYY g_bar (h yStar) yStar) U)
    (hX : IsSylvesterSolution (β / α) (jacobianXX f_bar (h yStar) yStar)
      (jacobianYX g_bar (h yStar) yStar) (jacobianYY g_bar (h yStar) yStar) U X)
    (j : ℕ) :
    sylvesterBiasFast U μ h yStar x y (j + 1) =
      (1 - α • jacobianXX f_bar (h yStar) yStar -
        β • (U * jacobianYX g_bar (h yStar) yStar)).toEuclideanLin
          (sylvesterBiasFast U μ h yStar x y j) +
        (biasResidualFast μ f f_bar h yStar α x y ξ j +
          U.toEuclideanLin (biasResidualSlow μ g g_bar h yStar β x y ξ j)) ∧
      sylvesterBiasSlow U X μ h yStar x y (j + 1) =
        (1 - β • (jacobianYY g_bar (h yStar) yStar -
          jacobianYX g_bar (h yStar) yStar * U)).toEuclideanLin
            (sylvesterBiasSlow U X μ h yStar x y j) +
          (X.toEuclideanLin (biasResidualFast μ f f_bar h yStar α x y ξ j) +
            (X * U + 1).toEuclideanLin (biasResidualSlow μ g g_bar h yStar β x y ξ j)) := by
  have hvec := sylvester_transformed_bias_recursion hx hy hξ hA1 hA3 hA4 hB1 hRec hα hU hX j
  rw [sylvesterBiasVec_eq_blockVec, sylvesterBiasVec_eq_blockVec, sylvesterDiagonalMatrix_def,
    fromBlocks_toEuclideanLin_blockVec, sylvesterTransform_mul_riccatiTransform,
    biasResidualVec_def, fromBlocks_toEuclideanLin_blockVec, ← blockVec_add] at hvec
  simp only [map_zero, LinearMap.zero_apply, add_zero, zero_add] at hvec
  have h1id : ∀ v : EuclideanSpace ℝ ι_x, (1 : Matrix ι_x ι_x ℝ).toEuclideanLin v = v := by
    intro v; simp [Matrix.toEuclideanLin]
  rw [h1id] at hvec
  exact blockVec_eq_iff.mp hvec

/-- Unrolled recursion for the fast Sylvester-transformed bias block `s^x_{k+1}`. -/
theorem sylvester_fast_bias_unrolled
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k)) (hξ : ∀ k, Measurable (ξ k))
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y)
    (hA3 : AssumptionA3 f f_bar 𝒳 𝒴 h L_f μ_f)
    (hA4 : AssumptionA4 g g_bar 𝒴 h yStar L_g μ_g)
    (hB1 : AssumptionB1 f_bar g_bar h yStar M_2f M_2g)
    (hRec : IsTTSARecursion f g α β x y ξ) (hα : α ≠ 0)
    {U : Matrix ι_x ι_y ℝ} {X : Matrix ι_y ι_x ℝ}
    (hU : IsRiccatiSolution (β / α) (jacobianXX f_bar (h yStar) yStar)
      (jacobianXY f_bar (h yStar) yStar) (jacobianYX g_bar (h yStar) yStar)
      (jacobianYY g_bar (h yStar) yStar) U)
    (hX : IsSylvesterSolution (β / α) (jacobianXX f_bar (h yStar) yStar)
      (jacobianYX g_bar (h yStar) yStar) (jacobianYY g_bar (h yStar) yStar) U X)
    (k : ℕ) :
    sylvesterBiasFast U μ h yStar x y (k + 1) =
      ((1 - α • jacobianXX f_bar (h yStar) yStar -
          β • (U * jacobianYX g_bar (h yStar) yStar)) ^ (k + 1)).toEuclideanLin
        (sylvesterBiasFast U μ h yStar x y 0) -
      α • ∑ j ∈ Finset.range (k + 1),
        ((1 - α • jacobianXX f_bar (h yStar) yStar -
            β • (U * jacobianYX g_bar (h yStar) yStar)) ^ (k - j)).toEuclideanLin
          ((∫ ω, taylorRemFast f_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ) +
            ∫ ω, (f (x j ω) (y j ω) (ξ (j + 1) ω) - f_bar (x j ω) (y j ω)) ∂μ) -
      β • ∑ j ∈ Finset.range (k + 1),
        (((1 - α • jacobianXX f_bar (h yStar) yStar -
            β • (U * jacobianYX g_bar (h yStar) yStar)) ^ (k - j)) * U).toEuclideanLin
          ((∫ ω, taylorRemSlow g_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ) +
            ∫ ω, (g (x j ω) (y j ω) (ξ (j + 1) ω) - g_bar (x j ω) (y j ω)) ∂μ) := by
  let A_x := 1 - α • jacobianXX f_bar (h yStar) yStar -
    β • (U * jacobianYX g_bar (h yStar) yStar)
  have hunroll := unroll_linear_recursion A_x (sylvesterBiasFast U μ h yStar x y)
    (fun j ↦ biasResidualFast μ f f_bar h yStar α x y ξ j +
      U.toEuclideanLin (biasResidualSlow μ g g_bar h yStar β x y ξ j))
    (fun j ↦ (sylvester_component_steps hx hy hξ hA1 hA3 hA4 hB1 hRec hα hU hX j).1) k
  rw [hunroll, Finset.smul_sum, Finset.smul_sum]
  have hsum :
      ∑ j ∈ Finset.range (k + 1), (A_x ^ (k - j)).toEuclideanLin
          (biasResidualFast μ f f_bar h yStar α x y ξ j +
            U.toEuclideanLin (biasResidualSlow μ g g_bar h yStar β x y ξ j)) =
        -(∑ j ∈ Finset.range (k + 1), α • (A_x ^ (k - j)).toEuclideanLin
          ((∫ ω, taylorRemFast f_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ) +
            ∫ ω, (f (x j ω) (y j ω) (ξ (j + 1) ω) - f_bar (x j ω) (y j ω)) ∂μ)) -
        (∑ j ∈ Finset.range (k + 1), β • ((A_x ^ (k - j)) * U).toEuclideanLin
          ((∫ ω, taylorRemSlow g_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ) +
            ∫ ω, (g (x j ω) (y j ω) (ξ (j + 1) ω) - g_bar (x j ω) (y j ω)) ∂μ)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_add, ← Matrix.mul_toEuclideanLin_apply, biasResidualFast_def, biasResidualSlow_def,
      neg_smul, neg_smul, map_neg, map_neg, map_smul, map_smul]
    abel
  rw [hsum]
  abel

/-- Unrolled recursion for the slow Sylvester-transformed bias block `s^y_{k+1}`. -/
theorem sylvester_slow_bias_unrolled
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k)) (hξ : ∀ k, Measurable (ξ k))
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y)
    (hA3 : AssumptionA3 f f_bar 𝒳 𝒴 h L_f μ_f)
    (hA4 : AssumptionA4 g g_bar 𝒴 h yStar L_g μ_g)
    (hB1 : AssumptionB1 f_bar g_bar h yStar M_2f M_2g)
    (hRec : IsTTSARecursion f g α β x y ξ) (hα : α ≠ 0)
    {U : Matrix ι_x ι_y ℝ} {X : Matrix ι_y ι_x ℝ}
    (hU : IsRiccatiSolution (β / α) (jacobianXX f_bar (h yStar) yStar)
      (jacobianXY f_bar (h yStar) yStar) (jacobianYX g_bar (h yStar) yStar)
      (jacobianYY g_bar (h yStar) yStar) U)
    (hX : IsSylvesterSolution (β / α) (jacobianXX f_bar (h yStar) yStar)
      (jacobianYX g_bar (h yStar) yStar) (jacobianYY g_bar (h yStar) yStar) U X)
    (k : ℕ) :
    sylvesterBiasSlow U X μ h yStar x y (k + 1) =
      ((1 - β • (jacobianYY g_bar (h yStar) yStar -
          jacobianYX g_bar (h yStar) yStar * U)) ^ (k + 1)).toEuclideanLin
        (sylvesterBiasSlow U X μ h yStar x y 0) -
      α • ∑ j ∈ Finset.range (k + 1),
        (((1 - β • (jacobianYY g_bar (h yStar) yStar -
            jacobianYX g_bar (h yStar) yStar * U)) ^ (k - j)) * X).toEuclideanLin
          ((∫ ω, taylorRemFast f_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ) +
            ∫ ω, (f (x j ω) (y j ω) (ξ (j + 1) ω) - f_bar (x j ω) (y j ω)) ∂μ) -
      β • ∑ j ∈ Finset.range (k + 1),
        (((1 - β • (jacobianYY g_bar (h yStar) yStar -
            jacobianYX g_bar (h yStar) yStar * U)) ^ (k - j)) * (X * U + 1)).toEuclideanLin
          ((∫ ω, taylorRemSlow g_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ) +
            ∫ ω, (g (x j ω) (y j ω) (ξ (j + 1) ω) - g_bar (x j ω) (y j ω)) ∂μ) := by
  let A_y := 1 - β • (jacobianYY g_bar (h yStar) yStar -
    jacobianYX g_bar (h yStar) yStar * U)
  have hunroll := unroll_linear_recursion A_y (sylvesterBiasSlow U X μ h yStar x y)
    (fun j ↦ X.toEuclideanLin (biasResidualFast μ f f_bar h yStar α x y ξ j) +
      (X * U + 1).toEuclideanLin (biasResidualSlow μ g g_bar h yStar β x y ξ j))
    (fun j ↦ (sylvester_component_steps hx hy hξ hA1 hA3 hA4 hB1 hRec hα hU hX j).2) k
  rw [hunroll, Finset.smul_sum, Finset.smul_sum]
  have hsum :
      ∑ j ∈ Finset.range (k + 1), (A_y ^ (k - j)).toEuclideanLin
          (X.toEuclideanLin (biasResidualFast μ f f_bar h yStar α x y ξ j) +
            (X * U + 1).toEuclideanLin (biasResidualSlow μ g g_bar h yStar β x y ξ j)) =
        -(∑ j ∈ Finset.range (k + 1), α • ((A_y ^ (k - j)) * X).toEuclideanLin
          ((∫ ω, taylorRemFast f_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ) +
            ∫ ω, (f (x j ω) (y j ω) (ξ (j + 1) ω) - f_bar (x j ω) (y j ω)) ∂μ)) -
        (∑ j ∈ Finset.range (k + 1), β • ((A_y ^ (k - j)) * (X * U + 1)).toEuclideanLin
          ((∫ ω, taylorRemSlow g_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ) +
            ∫ ω, (g (x j ω) (y j ω) (ξ (j + 1) ω) - g_bar (x j ω) (y j ω)) ∂μ)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_add, ← Matrix.mul_toEuclideanLin_apply, ← Matrix.mul_toEuclideanLin_apply,
      biasResidualFast_def, biasResidualSlow_def,
      neg_smul, neg_smul, map_neg, map_neg, map_smul, map_smul]
    abel
  rw [hsum]
  abel

end RecursionProofs

end TransformedBiasRecursions

end Papers.arxiv_2609_20409

