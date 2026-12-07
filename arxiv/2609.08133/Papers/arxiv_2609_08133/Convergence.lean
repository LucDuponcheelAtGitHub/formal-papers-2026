module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Tahmasebi, Melanie Weber, "Sparse
   Data Augmentation for Optimization with Provable Guarantees", arXiv:2609.08133 (v2),
   https://arxiv.org/abs/2609.08133v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.Concentration.GroupAverageConcentration
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Papers.arxiv_2609_08133.AugmentedRisk
public import Papers.arxiv_2609_08133.UniformGradient

import PaperLib.Analysis.ReproducingKernel.InvariantKernel
import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Convergence and Group-Sampling Complexity of One-Shot Sparse Gradient Descent

Smooth nonconvex gradient descent rates, augmented-risk descent bounds (both globally and on convex
parameter domains), the main high-probability stationarity convergence theorem and group-sampling
complexity corollary for one-shot sparse gradient descent, a genuine-carrier proper-subset
trajectory-exit counterexample, and a concrete `S_3` intended-domain joint non-vacuity witness for
Behrooz Tahmasebi and Melanie Weber, *"Sparse Data Augmentation for Optimization with Provable
Guarantees"*, `arXiv:2609.08133v2` (2026), proved under standard Lean axioms.

## Main declarations

* **Augmented-risk descent bounds and nonconvex gradient descent rates**:
  `sparseAugmentedRisk_descent`, `fullAugmentedRisk_descent`, `sparseAugmentedRisk_descent_convex`,
  `fullAugmentedRisk_descent_convex`, `nonconvex_gd_average_grad_norm_sq_le_of_le`,
  `nonconvex_gd_average_grad_norm_sq_le`, `nonconvex_gd_min_grad_norm_le_of_le`,
  `nonconvex_gd_min_grad_norm_le`, `nonconvex_gd_argMin_grad_norm_le`.
* **One-shot sparse gradient descent convergence and complexity**:
  `oneShotSparseGD_convergence`, `oneShotSparseGD_complexity`,
  `oneShotSparseGD_convergence_convex`, `oneShotSparseGD_complexity_convex`,
  `oneShotSparseGD_convergence_univ`, `oneShotSparseGD_complexity_univ`.
* **Proper-subset trajectory-exit counterexample**: `counterexample_thm_main_proper_subset`.
* **Concrete `S_3` intended-domain joint non-vacuity witness**:
  `exists_oneShotSparseGD_convergence_perm3`.

## Source correspondence

From `main.tex` (`arXiv:2609.08133v2`):
* Uniform smoothness and quadratic descent upper bounds:
  `sparseAugmentedRisk_descent`, `fullAugmentedRisk_descent`, `sparseAugmentedRisk_descent_convex`,
  `fullAugmentedRisk_descent_convex`.
* Smooth nonconvex gradient descent average and minimum gradient norm rates:
  `nonconvex_gd_average_grad_norm_sq_le_of_le`, `nonconvex_gd_average_grad_norm_sq_le`,
  `nonconvex_gd_min_grad_norm_le_of_le`, `nonconvex_gd_min_grad_norm_le`,
  `nonconvex_gd_argMin_grad_norm_le`.
* Uniform initial optimality gap, main convergence theorem, and group-oracle complexity
  corollary: `oneShotSparseGD_convergence`, `oneShotSparseGD_complexity`,
  `oneShotSparseGD_convergence_convex`, `oneShotSparseGD_complexity_convex`,
  `oneShotSparseGD_convergence_univ`, `oneShotSparseGD_complexity_univ`,
  `counterexample_thm_main_proper_subset`, `exists_oneShotSparseGD_convergence_perm3`.

## Formalization Notes

In `arXiv:2609.08133v2`, Assumption 3.4 bounds the domain-restricted
initial optimality gap `R_n^S(θ₀) - inf_{θ ∈ Θ} R_n^S(θ) ≤ Δ` over `Θ ⊆ ℝ^p`, whereas the
unprojected gradient descent iterates `θ_{t+1} = θ_t - η_t ∇ R_n^S(θ_t)` are analyzed in Appendix
B.8 via the unconstrained infimum `inf_θ R_n^S(θ)`. When `Θ` is a proper subset without trajectory
invariance, iterates (and `θ_hat`) can exit `Θ` even when `Θ` is compact and convex with
`θ₀ ∈ interior Θ` and nonnegative globally smooth losses, causing both `θ_hat ∈ Θ` and the
gradient-norm bound `‖∇ R_n^G(θ_hat)‖ ≤ ε` to fail for every sample `S`
(`counterexample_thm_main_proper_subset`). This module establishes both the unconstrained
(`Θ = Set.univ`) formulation (`oneShotSparseGD_convergence_univ`,
`oneShotSparseGD_complexity_univ`) and the trajectory-invariant constrained formulations under
global smoothness (`oneShotSparseGD_convergence`, `oneShotSparseGD_complexity`) as well as convex
domain-restricted smoothness (`oneShotSparseGD_convergence_convex`,
`oneShotSparseGD_complexity_convex`).
-/

public section

noncomputable section

open Finset InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2609_08133

/-! ### 1. Augmented-Risk Descent Bounds and Nonconvex Gradient Descent Rates -/

section NonconvexGD

private lemma convex_descent_of_lipschitzOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Θ : Set E} (hconv : Convex ℝ Θ) {L : ℝ} {F : E → ℝ} {g : E → E}
    (hgrad : ∀ θ ∈ Θ, HasFDerivAt F (innerSL ℝ (g θ)) θ)
    (hlip : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, ‖g θ - g θ'‖ ≤ L * ‖θ - θ'‖)
    {θ θ' : E} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) :
    F θ' ≤ F θ + ⟪g θ, θ' - θ⟫_ℝ + L / 2 * ‖θ' - θ‖ ^ 2 := by
  let γ : ℝ → E := fun s ↦ θ + s • (θ' - θ)
  let φ : ℝ → ℝ := fun s ↦ F (γ s) - F θ - s * ⟪g θ, θ' - θ⟫_ℝ - L / 2 * s ^ 2 * ‖θ' - θ‖ ^ 2
  let φ' : ℝ → ℝ := fun s ↦ ⟪g (γ s) - g θ, θ' - θ⟫_ℝ - L * s * ‖θ' - θ‖ ^ 2
  have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ Θ :=
    fun _ hs ↦ hconv.add_smul_sub_mem hθ hθ' hs
  have hφ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s := by
    intro s hs
    have hpath : HasDerivAt γ (θ' - θ) s :=
      (((hasDerivAt_id s).smul_const (θ' - θ)).const_add θ).congr_deriv (one_smul ℝ (θ' - θ))
    have hF : HasDerivAt (fun t ↦ F (γ t)) ⟪g (γ s), θ' - θ⟫_ℝ s := by
      simpa [Function.comp_def] using (hgrad (γ s) (hγ_mem s hs)).comp_hasDerivAt s hpath
    have hlin : HasDerivAt (fun t : ℝ ↦ t * ⟪g θ, θ' - θ⟫_ℝ) ⟪g θ, θ' - θ⟫_ℝ s := by
      simpa using (hasDerivAt_id s).mul_const ⟪g θ, θ' - θ⟫_ℝ
    have hquad : HasDerivAt (fun t : ℝ ↦ L / 2 * t ^ 2 * ‖θ' - θ‖ ^ 2)
        (L * s * ‖θ' - θ‖ ^ 2) s := by
      have hsq := (hasDerivAt_pow 2 s).const_mul (L / 2 * ‖θ' - θ‖ ^ 2)
      refine (hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by ring)).congr_deriv
        (by ring)
    refine (((hF.sub_const (F θ)).sub hlin).sub hquad).congr_deriv ?_
    dsimp only [φ']; rw [inner_sub_left]
  have hcont : ContinuousOn φ (Set.Icc 0 1) :=
    fun s hs ↦ (hφ_deriv s hs).continuousAt.continuousWithinAt
  have hwithin : ∀ s ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivWithinAt φ (φ' s) (interior (Set.Icc 0 1)) s :=
    fun s hs ↦ (hφ_deriv s (interior_subset hs)).hasDerivWithinAt
  have hnonpos : ∀ s ∈ interior (Set.Icc (0 : ℝ) 1), φ' s ≤ 0 := by
    intro s hs
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := interior_subset hs
    have hcs : ⟪g (γ s) - g θ, θ' - θ⟫_ℝ ≤ L * s * ‖θ' - θ‖ ^ 2 := by
      calc ⟪g (γ s) - g θ, θ' - θ⟫_ℝ
          ≤ ‖g (γ s) - g θ‖ * ‖θ' - θ‖ := real_inner_le_norm _ _
        _ ≤ (L * ‖γ s - θ‖) * ‖θ' - θ‖ :=
            mul_le_mul_of_nonneg_right (hlip (γ s) (hγ_mem s hs_mem) θ hθ) (norm_nonneg _)
        _ = L * s * ‖θ' - θ‖ ^ 2 := by
            rw [add_sub_cancel_left θ (s • (θ' - θ)), norm_smul, Real.norm_of_nonneg hs_mem.1]
            ring
    dsimp only [φ']; linarith
  have hant := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hcont hwithin hnonpos
  have h10 : φ 1 ≤ φ 0 :=
    hant (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) zero_le_one
  have hφ0 : φ 0 = 0 := by simp [φ, γ]
  have hφ1 : φ 1 = F θ' - F θ - ⟪g θ, θ' - θ⟫_ℝ - L / 2 * ‖θ' - θ‖ ^ 2 := by simp [φ, γ]
  linarith

private lemma double_avg_descent_le {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {q : ℝ} (hq : 0 ≤ q)
    {f f' : ι → κ → ℝ} {g : ι → κ → E} {v : E}
    (hle : ∀ i j, f' i j ≤ f i j + ⟪g i j, v⟫_ℝ + q) :
    (Fintype.card ι : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹ * ∑ i : ι, ∑ j : κ, f' i j ≤
      (Fintype.card ι : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹ * ∑ i : ι, ∑ j : κ, f i j +
        ⟪(Fintype.card ι : ℝ)⁻¹ • (Fintype.card κ : ℝ)⁻¹ • ∑ i : ι, ∑ j : κ, g i j, v⟫_ℝ + q := by
  rcases eq_or_ne (Fintype.card ι) 0 with hι | hι
  · simp [hι, hq]
  rcases eq_or_ne (Fintype.card κ) 0 with hκ | hκ
  · simp [hκ, hq]
  have hι_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (Nat.pos_of_ne_zero hι)
  have hκ_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 (Nat.pos_of_ne_zero hκ)
  have hsum : ∑ i : ι, ∑ j : κ, f' i j ≤
      (∑ i : ι, ∑ j : κ, f i j) + (∑ i : ι, ∑ j : κ, ⟪g i j, v⟫_ℝ) +
        (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * q := by
    calc ∑ i : ι, ∑ j : κ, f' i j
        ≤ ∑ i : ι, ∑ j : κ, (f i j + ⟪g i j, v⟫_ℝ + q) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hle i j
      _ = (∑ i : ι, ∑ j : κ, f i j) + (∑ i : ι, ∑ j : κ, ⟪g i j, v⟫_ℝ) +
            (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * q := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hmul := mul_le_mul_of_nonneg_left hsum
    (mul_nonneg (inv_nonneg.2 hι_pos.le) (inv_nonneg.2 hκ_pos.le))
  rw [real_inner_smul_left, real_inner_smul_left]
  simp_rw [sum_inner]
  have hq_cancel : (Fintype.card ι : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹ *
      ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * q) = q := by
    field_simp [hι_pos.ne', hκ_pos.ne']
  linarith

/-- Quadratic descent upper bound for `sparseAugmentedRisk` under uniform global `L`-smoothness of
the transformed losses. -/
theorem sparseAugmentedRisk_descent {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : ℝ} (hL : 0 ≤ L) {n m : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} (S : Fin m → G)
    (hsmooth : ∀ (i : Fin n) (g : G),
      TauCeti.HasLipschitzGrad L (loss i (g • x i)) (gradient (loss i (g • x i))))
    (θ θ' : E) :
    sparseAugmentedRisk n loss x S θ' ≤
      sparseAugmentedRisk n loss x S θ +
        ⟪sparseAugmentedGrad n loss x S θ, θ' - θ⟫_ℝ + L / 2 * ‖θ' - θ‖ ^ 2 :=
  (hasLipschitzGrad_sparseAugmentedRisk hL S hsmooth).apply_le_add_inner_add_div_norm_sq θ θ'

/-- Quadratic descent upper bound for `fullAugmentedRisk` under uniform global `L`-smoothness of
the transformed losses. -/
theorem fullAugmentedRisk_descent {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : ℝ} (hL : 0 ≤ L) {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X}
    (hsmooth : ∀ (i : Fin n) (g : G),
      TauCeti.HasLipschitzGrad L (loss i (g • x i)) (gradient (loss i (g • x i))))
    (θ θ' : E) :
    fullAugmentedRisk (G := G) n loss x θ' ≤
      fullAugmentedRisk (G := G) n loss x θ +
        ⟪fullAugmentedGrad (G := G) n loss x θ, θ' - θ⟫_ℝ + L / 2 * ‖θ' - θ‖ ^ 2 :=
  (hasLipschitzGrad_fullAugmentedRisk hL hsmooth).apply_le_add_inner_add_div_norm_sq θ θ'

/-- Quadratic descent upper bound for `sparseAugmentedRisk` on a convex domain `Θ ⊆ E` assuming
differentiability and `L`-Lipschitz transformed gradients only on `Θ`. -/
theorem sparseAugmentedRisk_descent_convex {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : ℝ} (hL : 0 ≤ L) {n m : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X}
    (S : Fin m → G) {Θ : Set E} (hconv : Convex ℝ Θ)
    (hdiff : ∀ (i : Fin n) (g : G), ∀ θ ∈ Θ, DifferentiableAt ℝ (loss i (g • x i)) θ)
    (hlip : ∀ (i : Fin n) (g : G), ∀ θ ∈ Θ, ∀ θ' ∈ Θ,
      ‖gradient (loss i (g • x i)) θ - gradient (loss i (g • x i)) θ'‖ ≤ L * ‖θ - θ'‖)
    {θ θ' : E} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) :
    sparseAugmentedRisk n loss x S θ' ≤
      sparseAugmentedRisk n loss x S θ +
        ⟪sparseAugmentedGrad n loss x S θ, θ' - θ⟫_ℝ + L / 2 * ‖θ' - θ‖ ^ 2 := by
  rw [sparseAugmentedRisk_def, sparseAugmentedRisk_def,
    sparseAugmentedGrad_eq (fun i j ↦ hdiff i (S j) θ hθ)]
  simpa only [Fintype.card_fin] using double_avg_descent_le (by positivity) fun i j ↦
    convex_descent_of_lipschitzOn hconv
      (fun y hy ↦ (hasGradientAt_iff_hasFDerivAt.1 (hdiff i (S j) y hy).hasGradientAt).congr_fderiv
        (by ext w; simp))
      (hlip i (S j)) hθ hθ'

/-- Quadratic descent upper bound for `fullAugmentedRisk` on a convex domain `Θ ⊆ E` assuming
differentiability and `L`-Lipschitz transformed gradients only on `Θ`. -/
theorem fullAugmentedRisk_descent_convex {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : ℝ} (hL : 0 ≤ L) {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X}
    {Θ : Set E} (hconv : Convex ℝ Θ)
    (hdiff : ∀ (i : Fin n) (g : G), ∀ θ ∈ Θ, DifferentiableAt ℝ (loss i (g • x i)) θ)
    (hlip : ∀ (i : Fin n) (g : G), ∀ θ ∈ Θ, ∀ θ' ∈ Θ,
      ‖gradient (loss i (g • x i)) θ - gradient (loss i (g • x i)) θ'‖ ≤ L * ‖θ - θ'‖)
    {θ θ' : E} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) :
    fullAugmentedRisk (G := G) n loss x θ' ≤
      fullAugmentedRisk (G := G) n loss x θ +
        ⟪fullAugmentedGrad (G := G) n loss x θ, θ' - θ⟫_ℝ + L / 2 * ‖θ' - θ‖ ^ 2 := by
  rw [fullAugmentedRisk_def, fullAugmentedRisk_def,
    fullAugmentedGrad_eq (fun i g ↦ hdiff i g θ hθ)]
  simpa only [Fintype.card_fin] using double_avg_descent_le (by positivity) fun i g ↦
    convex_descent_of_lipschitzOn hconv
      (fun y hy ↦ (hasGradientAt_iff_hasFDerivAt.1 (hdiff i g y hy).hasGradientAt).congr_fderiv
        (by ext w; simp))
      (hlip i g) hθ hθ'

private lemma average_grad_norm_sq_le_of_step_descent
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L η Δ : ℝ} (hL : 0 ≤ L) (hη : 0 < η) (hηL : η ≤ L⁻¹) {T : ℕ} (hT : 0 < T)
    {F : E → ℝ} {g : E → E} (θ : ℕ → E)
    (hstep : ∀ t : ℕ, t < T → θ (t + 1) = θ t - η • g (θ t))
    (hdesc : ∀ t : Fin T,
      F (θ (t + 1)) ≤ F (θ t) + ⟪g (θ t), θ (t + 1) - θ t⟫_ℝ + L / 2 * ‖θ (t + 1) - θ t‖ ^ 2)
    (hlow : ∀ t : ℕ, t ≤ T → F (θ 0) - Δ ≤ F (θ t)) :
    (T : ℝ)⁻¹ * ∑ t : Fin T, ‖g (θ t)‖ ^ 2 ≤ 2 * Δ / (η * T) := by
  have hLη : L * η ≤ 1 := by
    rcases hL.eq_or_lt with rfl | hLpos
    · simp
    · exact (mul_le_mul_of_nonneg_left hηL hLpos.le).trans_eq (mul_inv_cancel₀ hLpos.ne')
  have hpt : ∀ t : Fin T, (η / 2) * ‖g (θ t)‖ ^ 2 ≤ F (θ t) - F (θ (t + 1)) := by
    intro t
    have hd := hdesc t
    have hdiff_eq : θ (t + 1) - θ t = -(η • g (θ t)) := by rw [hstep t t.isLt]; abel
    rw [hdiff_eq, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_of_nonneg hη.le, mul_pow, ← mul_assoc] at hd
    have hquad_le : (L / 2 * η ^ 2) * ‖g (θ t)‖ ^ 2 ≤ (η / 2) * ‖g (θ t)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    linarith
  have hsum : (η / 2) * ∑ t : Fin T, ‖g (θ t)‖ ^ 2 ≤ Δ := by
    rw [Finset.mul_sum]
    calc ∑ t : Fin T, (η / 2) * ‖g (θ t)‖ ^ 2
        ≤ ∑ t : Fin T, (F (θ t) - F (θ (t + 1))) := Finset.sum_le_sum fun t _ ↦ hpt t
      _ = ∑ t ∈ Finset.range T, (F (θ t) - F (θ (t + 1))) :=
          Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ F (θ t) - F (θ (t + 1))) T
      _ = F (θ 0) - F (θ T) := Finset.sum_range_sub' (fun t : ℕ ↦ F (θ t)) T
      _ ≤ Δ := by linarith [hlow T le_rfl]
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  calc (T : ℝ)⁻¹ * ∑ t : Fin T, ‖g (θ t)‖ ^ 2
      = (2 / (η * T)) * ((η / 2) * ∑ t : Fin T, ‖g (θ t)‖ ^ 2) := by
        field_simp [hη.ne', hT_pos.ne']
    _ ≤ (2 / (η * T)) * Δ := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * Δ / (η * T) := by ring

private lemma min_grad_norm_le_of_average_sq_le
    {E : Type*} [SeminormedAddCommGroup E] {B : ℝ} {T : ℕ} (hT : 0 < T) {g : E → E} {θ : ℕ → E}
    (havg : (T : ℝ)⁻¹ * ∑ t : Fin T, ‖g (θ t)‖ ^ 2 ≤ B) :
    ∃ t : Fin T, ‖g (θ t)‖ ≤ Real.sqrt B := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hex : ∃ t : Fin T, ‖g (θ t)‖ ^ 2 ≤ B := by
    by_contra hnot
    push Not at hnot
    have hstrict : (T : ℝ) * B < ∑ t : Fin T, ‖g (θ t)‖ ^ 2 := by
      calc (T : ℝ) * B
          = ∑ _t : Fin T, B := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ < ∑ t : Fin T, ‖g (θ t)‖ ^ 2 :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, hT⟩, Finset.mem_univ _⟩ fun t _ ↦ hnot t
    have hmul : (T : ℝ)⁻¹ * ((T : ℝ) * B) < (T : ℝ)⁻¹ * ∑ t : Fin T, ‖g (θ t)‖ ^ 2 :=
      mul_lt_mul_of_pos_left hstrict (inv_pos.2 hT_pos)
    rw [← mul_assoc, inv_mul_cancel₀ hT_pos.ne', one_mul] at hmul
    linarith
  obtain ⟨t, ht⟩ := hex
  exact ⟨t, Real.le_sqrt_of_sq_le ht⟩

/-- Average squared gradient norm bound for constant-stepsize gradient descent on an `L`-smooth
objective `F` when `0 < η ≤ L⁻¹` and `F (θ 0) - Δ ≤ F (θ t)` for all `t ≤ T`:
`(T : ℝ)⁻¹ * ∑ t : Fin T, ‖g (θ t)‖ ^ 2 ≤ 2 * Δ / (η * T)`. -/
theorem nonconvex_gd_average_grad_norm_sq_le_of_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L η Δ : ℝ} (hL : 0 ≤ L) (hη : 0 < η) (hηL : η ≤ L⁻¹) {T : ℕ} (hT : 0 < T)
    {F : E → ℝ} {g : E → E} (hsmooth : TauCeti.HasLipschitzGrad L F g)
    (θ : ℕ → E) (hstep : ∀ t : ℕ, t < T → θ (t + 1) = θ t - η • g (θ t))
    (hlow : ∀ t : ℕ, t ≤ T → F (θ 0) - Δ ≤ F (θ t)) :
    (T : ℝ)⁻¹ * ∑ t : Fin T, ‖g (θ t)‖ ^ 2 ≤ 2 * Δ / (η * T) :=
  average_grad_norm_sq_le_of_step_descent hL hη hηL hT θ hstep
    (fun t ↦ hsmooth.apply_le_add_inner_add_div_norm_sq (θ t) (θ (t + 1))) hlow

/-- Global infimum form of the average squared gradient norm bound for constant-stepsize gradient
descent on an `L`-smooth objective `F` bounded below on `Set.range F`. -/
theorem nonconvex_gd_average_grad_norm_sq_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L η : ℝ} (hL : 0 ≤ L) (hη : 0 < η) (hηL : η ≤ L⁻¹) {T : ℕ} (hT : 0 < T)
    {F : E → ℝ} {g : E → E} (hsmooth : TauCeti.HasLipschitzGrad L F g)
    (hbdd : BddBelow (Set.range F))
    (θ : ℕ → E) (hstep : ∀ t : ℕ, t < T → θ (t + 1) = θ t - η • g (θ t)) :
    (T : ℝ)⁻¹ * ∑ t : Fin T, ‖g (θ t)‖ ^ 2 ≤
      2 * (F (θ 0) - sInf (Set.range F)) / (η * T) :=
  nonconvex_gd_average_grad_norm_sq_le_of_le hL hη hηL hT hsmooth θ hstep
    fun t _ ↦ by linarith [csInf_le hbdd ⟨θ t, rfl⟩]

/-- Minimum gradient norm rate for constant-stepsize gradient descent on an `L`-smooth objective
`F` when `0 < η ≤ L⁻¹` and `F (θ 0) - Δ ≤ F (θ t)` for all `t ≤ T`:
`∃ t : Fin T, ‖g (θ t)‖ ≤ √(2 * Δ / (η * T))`. -/
theorem nonconvex_gd_min_grad_norm_le_of_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L η Δ : ℝ} (hL : 0 ≤ L) (hη : 0 < η) (hηL : η ≤ L⁻¹) {T : ℕ} (hT : 0 < T)
    {F : E → ℝ} {g : E → E} (hsmooth : TauCeti.HasLipschitzGrad L F g)
    (θ : ℕ → E) (hstep : ∀ t : ℕ, t < T → θ (t + 1) = θ t - η • g (θ t))
    (hlow : ∀ t : ℕ, t ≤ T → F (θ 0) - Δ ≤ F (θ t)) :
    ∃ t : Fin T, ‖g (θ t)‖ ≤ Real.sqrt (2 * Δ / (η * T)) :=
  min_grad_norm_le_of_average_sq_le hT
    (nonconvex_gd_average_grad_norm_sq_le_of_le hL hη hηL hT hsmooth θ hstep hlow)

/-- Global infimum form of the minimum gradient norm rate for constant-stepsize gradient descent
on an `L`-smooth objective `F` bounded below on `Set.range F`. -/
theorem nonconvex_gd_min_grad_norm_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L η : ℝ} (hL : 0 ≤ L) (hη : 0 < η) (hηL : η ≤ L⁻¹) {T : ℕ} (hT : 0 < T)
    {F : E → ℝ} {g : E → E} (hsmooth : TauCeti.HasLipschitzGrad L F g)
    (hbdd : BddBelow (Set.range F))
    (θ : ℕ → E) (hstep : ∀ t : ℕ, t < T → θ (t + 1) = θ t - η • g (θ t)) :
    ∃ t : Fin T, ‖g (θ t)‖ ≤ Real.sqrt (2 * (F (θ 0) - sInf (Set.range F)) / (η * T)) :=
  nonconvex_gd_min_grad_norm_le_of_le hL hη hηL hT hsmooth θ hstep
    fun t _ ↦ by linarith [csInf_le hbdd ⟨θ t, rfl⟩]

/-- Any iterate `t_hat : Fin T` minimizing `t ↦ ‖g (θ t)‖` over `Fin T` satisfies
`‖g (θ t_hat)‖ ≤ √(2 * Δ / (η * T))`. -/
theorem nonconvex_gd_argMin_grad_norm_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L η Δ : ℝ} (hL : 0 ≤ L) (hη : 0 < η) (hηL : η ≤ L⁻¹) {T : ℕ} (hT : 0 < T)
    {F : E → ℝ} {g : E → E} (hsmooth : TauCeti.HasLipschitzGrad L F g)
    (θ : ℕ → E) (hstep : ∀ t : ℕ, t < T → θ (t + 1) = θ t - η • g (θ t))
    (hlow : ∀ t : ℕ, t ≤ T → F (θ 0) - Δ ≤ F (θ t))
    (t_hat : Fin T) (ht_hat : ∀ t : Fin T, ‖g (θ t_hat)‖ ≤ ‖g (θ t)‖) :
    ‖g (θ t_hat)‖ ≤ Real.sqrt (2 * Δ / (η * T)) := by
  obtain ⟨t, ht⟩ := nonconvex_gd_min_grad_norm_le_of_le hL hη hηL hT hsmooth θ hstep hlow
  exact (ht_hat t).trans ht

end NonconvexGD

/-! ### 2. Convergence and Group-Sampling Complexity of One-Shot Sparse GD -/

section OneShotConvergence

private lemma stationary_of_step_descent_and_goodSample
    {X G E H : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X E]
    {L Δ C_H B_H δ : ℝ} (hL : 0 < L) {T : ℕ} (hT : 0 < T) {m : ℕ} (hm : 0 < m)
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} {Θ : Set E} (θ₀ : E)
    (hRKHS : IsInvariantGradientRKHS (G := G) (H := H) n loss Θ C_H B_H)
    (hdiff : ∀ (i : Fin n) (g : G), ∀ θ ∈ Θ, DifferentiableAt ℝ (loss i (g • x i)) θ)
    {S : Fin m → G}
    (hdesc : ∀ t : Fin T,
      sparseAugmentedRisk n loss x S (oneShotSparseGD n loss x S (fun _ ↦ L⁻¹) θ₀ (t + 1)) ≤
        sparseAugmentedRisk n loss x S (oneShotSparseGD n loss x S (fun _ ↦ L⁻¹) θ₀ t) +
          ⟪sparseAugmentedGrad n loss x S (oneShotSparseGD n loss x S (fun _ ↦ L⁻¹) θ₀ t),
            oneShotSparseGD n loss x S (fun _ ↦ L⁻¹) θ₀ (t + 1) -
              oneShotSparseGD n loss x S (fun _ ↦ L⁻¹) θ₀ t⟫_ℝ +
          L / 2 *
            ‖oneShotSparseGD n loss x S (fun _ ↦ L⁻¹) θ₀ (t + 1) -
              oneShotSparseGD n loss x S (fun _ ↦ L⁻¹) θ₀ t‖ ^ 2)
    (hgapS : BddBelow (sparseAugmentedRisk n loss x S '' Θ) ∧
      sparseAugmentedRisk n loss x S θ₀ - sInf (sparseAugmentedRisk n loss x S '' Θ) ≤ Δ)
    (htrajS : ∀ t : ℕ, t ≤ T → oneShotSparseGD n loss x S (fun _ ↦ L⁻¹) θ₀ t ∈ Θ)
    (hS : S ∈ Representation.goodGroupSample G m δ) :
    IsStationaryPoint (G := G) n loss x Θ
      (Real.sqrt (2 * L * Δ / T) +
        C_H * B_H * Real.sqrt (8 / (3 * (m : ℝ)) * Real.log (2 * Fintype.card G / δ)))
      (oneShotSparseGDOutput n loss x S (fun _ ↦ L⁻¹) θ₀ hT) := by
  let θ : ℕ → E := oneShotSparseGD n loss x S (fun _ ↦ L⁻¹) θ₀
  let θ_hat := oneShotSparseGDOutput n loss x S (fun _ ↦ L⁻¹) θ₀ hT
  have hmem : θ_hat ∈ Θ := by
    dsimp only [θ_hat]; rw [oneShotSparseGDOutput_def]; exact htrajS _ (Nat.le_of_lt (Fin.is_lt _))
  have hlow : ∀ t : ℕ, t ≤ T →
      sparseAugmentedRisk n loss x S (θ 0) - Δ ≤ sparseAugmentedRisk n loss x S (θ t) := by
    intro t ht; have hinf := csInf_le hgapS.1 ⟨θ t, htrajS t ht, rfl⟩
    have h0 : θ 0 = θ₀ := oneShotSparseGD_zero n loss x S (fun _ ↦ L⁻¹) θ₀
    rw [h0]; linarith [hgapS.2]
  have havg := average_grad_norm_sq_le_of_step_descent hL.le (inv_pos.2 hL) le_rfl hT θ
    (fun t _ ↦ oneShotSparseGD_succ n loss x S (fun _ ↦ L⁻¹) θ₀ t) hdesc hlow
  obtain ⟨t₀, ht₀⟩ := min_grad_norm_le_of_average_sq_le hT havg
  have hsparse_norm : ‖sparseAugmentedGrad n loss x S θ_hat‖ ≤ Real.sqrt (2 * L * Δ / T) := by
    have hmin :=
      (norm_sparseGrad_oneShotSparseGDOutput_le n loss x S (fun _ ↦ L⁻¹) θ₀ hT t₀).trans ht₀
    have hrw : 2 * Δ / (L⁻¹ * T) = 2 * L * Δ / T := by rw [div_eq_mul_inv, mul_inv, inv_inv]; ring
    rwa [hrw] at hmin
  have hunif := norm_sparseGrad_sub_fullGrad_le_of_mem_goodGroupSample hRKHS hdiff hm hS hmem
  rw [isStationaryPoint_iff]
  refine ⟨hmem, (?_ : ‖fullAugmentedGrad (G := G) n loss x θ_hat‖ ≤ _)⟩
  calc ‖fullAugmentedGrad (G := G) n loss x θ_hat‖
      = ‖sparseAugmentedGrad n loss x S θ_hat -
          (sparseAugmentedGrad n loss x S θ_hat - fullAugmentedGrad (G := G) n loss x θ_hat)‖ := by
        congr 1; abel
    _ ≤ ‖sparseAugmentedGrad n loss x S θ_hat‖ +
          ‖sparseAugmentedGrad n loss x S θ_hat - fullAugmentedGrad (G := G) n loss x θ_hat‖ :=
        norm_sub_le _ _
    _ ≤ Real.sqrt (2 * L * Δ / T) +
          C_H * B_H * Real.sqrt (8 / (3 * (m : ℝ)) * Real.log (2 * Fintype.card G / δ)) :=
        add_le_add hsparse_norm hunif

private lemma convergence_bound_le_eps {G : Type*} [Fintype G]
    {L Δ ε C_H B_H δ : ℝ} (hε : 0 < ε) (hC : 0 ≤ C_H) (hB : 0 ≤ B_H) {T m : ℕ}
    (hT : 0 < T) (hm : 0 < m) (hT_choice : 8 * L * Δ / ε ^ 2 ≤ T)
    (hm_choice : 32 * C_H ^ 2 * B_H ^ 2 / (3 * ε ^ 2) * Real.log (2 * Fintype.card G / δ) ≤ m) :
    Real.sqrt (2 * L * Δ / T) +
      C_H * B_H * Real.sqrt (8 / (3 * (m : ℝ)) * Real.log (2 * Fintype.card G / δ)) ≤ ε := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hε2 : (0 : ℝ) < ε ^ 2 := sq_pos_of_pos hε
  have hterm1 : Real.sqrt (2 * L * Δ / T) ≤ ε / 2 := by
    rw [Real.sqrt_le_left (by positivity), div_le_iff₀ hT_pos]
    linarith [(div_le_iff₀ hε2).1 hT_choice]
  have hterm2 :
      C_H * B_H * Real.sqrt (8 / (3 * (m : ℝ)) * Real.log (2 * Fintype.card G / δ)) ≤ ε / 2 := by
    have hCB : 0 ≤ C_H * B_H := mul_nonneg hC hB
    rw [← Real.sqrt_sq hCB, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_le_left (by positivity)]
    have hmul : 32 * C_H ^ 2 * B_H ^ 2 * Real.log (2 * Fintype.card G / δ) ≤
        (m : ℝ) * (3 * ε ^ 2) :=
      (div_le_iff₀ (by positivity)).1 (by simpa [div_mul_eq_mul_div] using hm_choice)
    have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 12 * m)
    have h1 : (C_H * B_H) ^ 2 * (8 / (3 * (m : ℝ)) * Real.log (2 * Fintype.card G / δ)) =
        32 * C_H ^ 2 * B_H ^ 2 * Real.log (2 * Fintype.card G / δ) / (12 * (m : ℝ)) := by ring
    have h2 : (m : ℝ) * (3 * ε ^ 2) / (12 * (m : ℝ)) = (ε / 2) ^ 2 := by
      field_simp [hm_pos.ne']; ring
    linarith
  linarith

/-- Main convergence theorem for one-shot sparse gradient descent over a constrained parameter
domain `Θ` with trajectory invariance (`∀ S t, t ≤ T → oneShotSparseGD ... t ∈ Θ`): with
probability at least `1 - δ` over `m` i.i.d. uniform draws `S` from `G`, the output iterate
`θ_hat` is an `ε_tot`-stationary point of `fullAugmentedRisk` on `Θ` with
`ε_tot = √(2 * L * Δ / T) + C_H * B_H * √(8 / (3 * m) * log (2 * |G| / δ))`. -/
theorem oneShotSparseGD_convergence {X G E H : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X E]
    {L Δ C_H B_H δ : ℝ} (hL : 0 < L) {T : ℕ} (hT : 0 < T) {m : ℕ} (hm : 0 < m) (hδ : 0 < δ)
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} {Θ : Set E} (θ₀ : E)
    (hRKHS : IsInvariantGradientRKHS (G := G) (H := H) n loss Θ C_H B_H)
    (hsmooth : ∀ (i : Fin n) (g : G),
      TauCeti.HasLipschitzGrad L (loss i (g • x i)) (gradient (loss i (g • x i))))
    (hgap : ∀ S : Fin m → G,
      BddBelow (sparseAugmentedRisk n loss x S '' Θ) ∧
      sparseAugmentedRisk n loss x S θ₀ - sInf (sparseAugmentedRisk n loss x S '' Θ) ≤ Δ)
    (htraj : ∀ (S : Fin m → G) (t : ℕ),
      t ≤ T → oneShotSparseGD n loss x S (fun _ ↦ L⁻¹) θ₀ t ∈ Θ) :
    1 - δ ≤ (Representation.groupSampleMeasure G m).real
      {S : Fin m → G |
        IsStationaryPoint (G := G) n loss x Θ
          (Real.sqrt (2 * L * Δ / T) +
            C_H * B_H * Real.sqrt (8 / (3 * (m : ℝ)) * Real.log (2 * Fintype.card G / δ)))
          (oneShotSparseGDOutput n loss x S (fun _ ↦ L⁻¹) θ₀ hT)} :=
  (Representation.measureReal_goodGroupSample_ge (G := G) hm hδ).trans
    (measureReal_mono fun S hS ↦ stationary_of_step_descent_and_goodSample hL hT hm θ₀ hRKHS
      (fun i g θ' _ ↦ (TauCeti.hasLipschitzGrad_iff.1 (hsmooth i g)).2.1 θ' |>.differentiableAt)
      (fun t ↦ sparseAugmentedRisk_descent hL.le S hsmooth _ _) (hgap S) (htraj S) hS)

/-- Group-sampling complexity corollary for one-shot sparse gradient descent over a constrained
domain `Θ` with trajectory invariance: choosing `T ≥ 8 * L * Δ / ε ^ 2` and
`m ≥ 32 * C_H ^ 2 * B_H ^ 2 / (3 * ε ^ 2) * log (2 * |G| / δ)` ensures `IsStationaryPoint ... Θ ε`
with probability at least `1 - δ`. -/
theorem oneShotSparseGD_complexity {X G E H : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X E]
    {L Δ ε C_H B_H δ : ℝ} (hL : 0 < L) (hε : 0 < ε) {T : ℕ} (hT : 0 < T)
    {m : ℕ} (hm : 0 < m) (hδ : 0 < δ)
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} {Θ : Set E} (θ₀ : E)
    (hRKHS : IsInvariantGradientRKHS (G := G) (H := H) n loss Θ C_H B_H)
    (hsmooth : ∀ (i : Fin n) (g : G),
      TauCeti.HasLipschitzGrad L (loss i (g • x i)) (gradient (loss i (g • x i))))
    (hgap : ∀ S : Fin m → G,
      BddBelow (sparseAugmentedRisk n loss x S '' Θ) ∧
      sparseAugmentedRisk n loss x S θ₀ - sInf (sparseAugmentedRisk n loss x S '' Θ) ≤ Δ)
    (htraj : ∀ (S : Fin m → G) (t : ℕ),
      t ≤ T → oneShotSparseGD n loss x S (fun _ ↦ L⁻¹) θ₀ t ∈ Θ)
    (hT_choice : 8 * L * Δ / ε ^ 2 ≤ T)
    (hm_choice : 32 * C_H ^ 2 * B_H ^ 2 / (3 * ε ^ 2) * Real.log (2 * Fintype.card G / δ) ≤ m) :
    1 - δ ≤ (Representation.groupSampleMeasure G m).real
      {S : Fin m → G |
        IsStationaryPoint (G := G) n loss x Θ ε
          (oneShotSparseGDOutput n loss x S (fun _ ↦ L⁻¹) θ₀ hT)} := by
  have hC0 : 0 ≤ C_H := hRKHS.nonneg_C
  have hB0 : 0 ≤ B_H := hRKHS.nonneg_B
  have hle := convergence_bound_le_eps (G := G) hε hC0 hB0 hT hm hT_choice hm_choice
  refine (oneShotSparseGD_convergence hL hT hm hδ θ₀ hRKHS hsmooth hgap htraj).trans
    (measureReal_mono fun S hS ↦ ?_)
  rw [Set.mem_ofPred_eq, isStationaryPoint_iff] at hS ⊢
  exact ⟨hS.1, hS.2.trans hle⟩

/-- Convex-domain convergence theorem for one-shot sparse gradient descent assuming
differentiability and `L`-Lipschitz transformed gradients only on a convex set `Θ ⊆ E` together
with trajectory invariance (`∀ S t, t ≤ T → oneShotSparseGD ... t ∈ Θ`). -/
theorem oneShotSparseGD_convergence_convex {X G E H : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X E]
    {L Δ C_H B_H δ : ℝ} (hL : 0 < L) {T : ℕ} (hT : 0 < T) {m : ℕ} (hm : 0 < m) (hδ : 0 < δ)
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} {Θ : Set E} (hconv : Convex ℝ Θ) (θ₀ : E)
    (hRKHS : IsInvariantGradientRKHS (G := G) (H := H) n loss Θ C_H B_H)
    (hdiff : ∀ (i : Fin n) (g : G), ∀ θ ∈ Θ, DifferentiableAt ℝ (loss i (g • x i)) θ)
    (hlip : ∀ (i : Fin n) (g : G), ∀ θ ∈ Θ, ∀ θ' ∈ Θ,
      ‖gradient (loss i (g • x i)) θ - gradient (loss i (g • x i)) θ'‖ ≤ L * ‖θ - θ'‖)
    (hgap : ∀ S : Fin m → G,
      BddBelow (sparseAugmentedRisk n loss x S '' Θ) ∧
      sparseAugmentedRisk n loss x S θ₀ - sInf (sparseAugmentedRisk n loss x S '' Θ) ≤ Δ)
    (htraj : ∀ (S : Fin m → G) (t : ℕ),
      t ≤ T → oneShotSparseGD n loss x S (fun _ ↦ L⁻¹) θ₀ t ∈ Θ) :
    1 - δ ≤ (Representation.groupSampleMeasure G m).real
      {S : Fin m → G |
        IsStationaryPoint (G := G) n loss x Θ
          (Real.sqrt (2 * L * Δ / T) +
            C_H * B_H * Real.sqrt (8 / (3 * (m : ℝ)) * Real.log (2 * Fintype.card G / δ)))
          (oneShotSparseGDOutput n loss x S (fun _ ↦ L⁻¹) θ₀ hT)} :=
  (Representation.measureReal_goodGroupSample_ge (G := G) hm hδ).trans
    (measureReal_mono fun S hS ↦ stationary_of_step_descent_and_goodSample hL hT hm θ₀ hRKHS
      hdiff (fun t ↦ sparseAugmentedRisk_descent_convex hL.le S hconv hdiff hlip
        (htraj S t t.isLt.le) (htraj S (t + 1) (Nat.succ_le_of_lt t.isLt)))
      (hgap S) (htraj S) hS)

/-- Convex-domain group-sampling complexity corollary for one-shot sparse gradient descent assuming
differentiability and `L`-Lipschitz transformed gradients only on a convex set `Θ ⊆ E` together
with trajectory invariance. -/
theorem oneShotSparseGD_complexity_convex {X G E H : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X E]
    {L Δ ε C_H B_H δ : ℝ} (hL : 0 < L) (hε : 0 < ε) {T : ℕ} (hT : 0 < T)
    {m : ℕ} (hm : 0 < m) (hδ : 0 < δ)
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} {Θ : Set E} (hconv : Convex ℝ Θ) (θ₀ : E)
    (hRKHS : IsInvariantGradientRKHS (G := G) (H := H) n loss Θ C_H B_H)
    (hdiff : ∀ (i : Fin n) (g : G), ∀ θ ∈ Θ, DifferentiableAt ℝ (loss i (g • x i)) θ)
    (hlip : ∀ (i : Fin n) (g : G), ∀ θ ∈ Θ, ∀ θ' ∈ Θ,
      ‖gradient (loss i (g • x i)) θ - gradient (loss i (g • x i)) θ'‖ ≤ L * ‖θ - θ'‖)
    (hgap : ∀ S : Fin m → G,
      BddBelow (sparseAugmentedRisk n loss x S '' Θ) ∧
      sparseAugmentedRisk n loss x S θ₀ - sInf (sparseAugmentedRisk n loss x S '' Θ) ≤ Δ)
    (htraj : ∀ (S : Fin m → G) (t : ℕ),
      t ≤ T → oneShotSparseGD n loss x S (fun _ ↦ L⁻¹) θ₀ t ∈ Θ)
    (hT_choice : 8 * L * Δ / ε ^ 2 ≤ T)
    (hm_choice : 32 * C_H ^ 2 * B_H ^ 2 / (3 * ε ^ 2) * Real.log (2 * Fintype.card G / δ) ≤ m) :
    1 - δ ≤ (Representation.groupSampleMeasure G m).real
      {S : Fin m → G |
        IsStationaryPoint (G := G) n loss x Θ ε
          (oneShotSparseGDOutput n loss x S (fun _ ↦ L⁻¹) θ₀ hT)} := by
  have hC0 : 0 ≤ C_H := hRKHS.nonneg_C
  have hB0 : 0 ≤ B_H := hRKHS.nonneg_B
  have hle := convergence_bound_le_eps (G := G) hε hC0 hB0 hT hm hT_choice hm_choice
  refine (oneShotSparseGD_convergence_convex hL hT hm hδ hconv θ₀ hRKHS hdiff hlip hgap htraj).trans
    (measureReal_mono fun S hS ↦ ?_)
  rw [Set.mem_ofPred_eq, isStationaryPoint_iff] at hS ⊢
  exact ⟨hS.1, hS.2.trans hle⟩

/-- Unconstrained (`Θ = Set.univ`) main convergence theorem for one-shot sparse gradient descent:
with probability at least `1 - δ` over `m` i.i.d. uniform draws `S` from `G`,
`‖fullAugmentedGrad (G := G) n loss x (oneShotSparseGDOutput n loss x S (fun _ ↦ L⁻¹) θ₀ hT)‖ ≤
  √(2 * L * Δ / T) + C_H * B_H * √(8 / (3 * m) * log (2 * |G| / δ))`. -/
theorem oneShotSparseGD_convergence_univ {X G E H : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X E]
    {L Δ C_H B_H δ : ℝ} (hL : 0 < L) {T : ℕ} (hT : 0 < T) {m : ℕ} (hm : 0 < m) (hδ : 0 < δ)
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} (θ₀ : E)
    (hRKHS : IsInvariantGradientRKHS (G := G) (H := H) n loss Set.univ C_H B_H)
    (hsmooth : ∀ (i : Fin n) (g : G),
      TauCeti.HasLipschitzGrad L (loss i (g • x i)) (gradient (loss i (g • x i))))
    (hgap : ∀ S : Fin m → G,
      BddBelow (Set.range (sparseAugmentedRisk n loss x S)) ∧
      sparseAugmentedRisk n loss x S θ₀ - sInf (Set.range (sparseAugmentedRisk n loss x S)) ≤ Δ) :
    1 - δ ≤ (Representation.groupSampleMeasure G m).real
      {S : Fin m → G |
        ‖fullAugmentedGrad (G := G) n loss x
          (oneShotSparseGDOutput n loss x S (fun _ ↦ L⁻¹) θ₀ hT)‖ ≤
          Real.sqrt (2 * L * Δ / T) +
            C_H * B_H * Real.sqrt (8 / (3 * (m : ℝ)) * Real.log (2 * Fintype.card G / δ))} := by
  have hgap' : ∀ S : Fin m → G,
      BddBelow (sparseAugmentedRisk n loss x S '' Set.univ) ∧
      sparseAugmentedRisk n loss x S θ₀ -
        sInf (sparseAugmentedRisk n loss x S '' Set.univ) ≤ Δ :=
    fun S ↦ by simpa only [Set.image_univ] using hgap S
  have hconv := oneShotSparseGD_convergence hL hT hm hδ θ₀ hRKHS hsmooth hgap'
    (fun _ _ _ ↦ Set.mem_univ _)
  exact hconv.trans (measureReal_mono fun _ hS ↦ (isStationaryPoint_iff _ _ _ _ _ _).1 hS |>.2)

/-- Unconstrained (`Θ = Set.univ`) group-sampling complexity corollary for one-shot sparse gradient
descent: choosing `T ≥ 8 * L * Δ / ε ^ 2` and
`m ≥ 32 * C_H ^ 2 * B_H ^ 2 / (3 * ε ^ 2) * log (2 * |G| / δ)` ensures
`‖fullAugmentedGrad (G := G) n loss x (oneShotSparseGDOutput n loss x S (fun _ ↦ L⁻¹) θ₀ hT)‖ ≤ ε`
with probability at least `1 - δ`. -/
theorem oneShotSparseGD_complexity_univ {X G E H : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X E]
    {L Δ ε C_H B_H δ : ℝ} (hL : 0 < L) (hε : 0 < ε) {T : ℕ} (hT : 0 < T)
    {m : ℕ} (hm : 0 < m) (hδ : 0 < δ)
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} (θ₀ : E)
    (hRKHS : IsInvariantGradientRKHS (G := G) (H := H) n loss Set.univ C_H B_H)
    (hsmooth : ∀ (i : Fin n) (g : G),
      TauCeti.HasLipschitzGrad L (loss i (g • x i)) (gradient (loss i (g • x i))))
    (hgap : ∀ S : Fin m → G,
      BddBelow (Set.range (sparseAugmentedRisk n loss x S)) ∧
      sparseAugmentedRisk n loss x S θ₀ - sInf (Set.range (sparseAugmentedRisk n loss x S)) ≤ Δ)
    (hT_choice : 8 * L * Δ / ε ^ 2 ≤ T)
    (hm_choice : 32 * C_H ^ 2 * B_H ^ 2 / (3 * ε ^ 2) * Real.log (2 * Fintype.card G / δ) ≤ m) :
    1 - δ ≤ (Representation.groupSampleMeasure G m).real
      {S : Fin m → G |
        ‖fullAugmentedGrad (G := G) n loss x
          (oneShotSparseGDOutput n loss x S (fun _ ↦ L⁻¹) θ₀ hT)‖ ≤ ε} := by
  have hgap' : ∀ S : Fin m → G,
      BddBelow (sparseAugmentedRisk n loss x S '' Set.univ) ∧
      sparseAugmentedRisk n loss x S θ₀ -
        sInf (sparseAugmentedRisk n loss x S '' Set.univ) ≤ Δ :=
    fun S ↦ by simpa only [Set.image_univ] using hgap S
  have hcomp := oneShotSparseGD_complexity hL hε hT hm hδ θ₀ hRKHS hsmooth hgap'
    (fun _ _ _ ↦ Set.mem_univ _) hT_choice hm_choice
  exact hcomp.trans (measureReal_mono fun _ hS ↦ (isStationaryPoint_iff _ _ _ _ _ _).1 hS |>.2)

end OneShotConvergence

/-! ### 3. Genuine-Carrier Proper-Subset Counterexample Without Trajectory Invariance -/

section SharedKernelHelpers

private def permMatrix (d : ℕ) (g : Equiv.Perm (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if g j = i then 1 else 0

private lemma permMatrix_act (d : ℕ) (g : Equiv.Perm (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    let _ : MulAction (Equiv.Perm (Fin d)) (EuclideanSpace ℝ (Fin d)) := RKHS.permEuclidAction d
    g • x = Matrix.toEuclideanLin (permMatrix d g) x + 0 := by
  dsimp only
  ext i
  rw [add_zero]
  have rhs_eq : (Matrix.toEuclideanLin (permMatrix d g) x).ofLp i = x.ofLp (g⁻¹ i) := by
    simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, permMatrix,
      Matrix.of_apply]
    rw [Finset.sum_eq_single (g⁻¹ i)]
    · simp
    · intro j _ hj; have hne : g j ≠ i := fun h ↦ hj (by subst h; simp); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [rhs_eq, RKHS.permEuclidAction_smul_apply]

private lemma permMatrix_orthogonal (d : ℕ) (g : Equiv.Perm (Fin d)) :
    (permMatrix d g).transpose * permMatrix d g = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permMatrix, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (g i)]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : g j ≠ g i := fun h ↦ hij (g.injective h).symm; simp [hij, hne]
  · intro k _ hk; have hne : g i ≠ k := fun h ↦ hk h.symm; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma posDef_one_matrix (d : ℕ) : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [Matrix.one_apply, eq_comm], fun x hx ↦ ?_⟩
  simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, star_trivial]
  obtain ⟨i, hi⟩ : ∃ i : Fin d, x i ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩

private def isotropicSMKernel (d : ℕ) :
    Matrix (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  RKHS.spectralMixtureKernelMatrix d d (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 0)

private lemma isotropicSMKernel_posSemidef (d : ℕ) : (isotropicSMKernel d).PosSemidef :=
  RKHS.spectralMixtureKernelMatrix_posSemidef (fun _ _ ↦ zero_le_one)
    (fun _ _ ↦ posDef_one_matrix d)

private lemma isotropicSMKernel_diag_norm {d : ℕ} (hd : 0 < d) (z : EuclideanSpace ℝ (Fin d)) :
    ‖isotropicSMKernel d z z‖ = 1 :=
  RKHS.norm_spectralMixtureKernelMatrix_diag_eq_one hd (fun _ ↦ by simp) z

private lemma isotropicSMKernel_invariant (d : ℕ) :
    let _ : MulAction (Equiv.Perm (Fin d)) (EuclideanSpace ℝ (Fin d)) := RKHS.permEuclidAction d
    ∀ (g : Equiv.Perm (Fin d)) (z w : EuclideanSpace ℝ (Fin d)),
      isotropicSMKernel d (g • z) (g • w) = isotropicSMKernel d z w :=
  let _ : MulAction (Equiv.Perm (Fin d)) (EuclideanSpace ℝ (Fin d)) := RKHS.permEuclidAction d
  RKHS.spectralMixtureKernelMatrix_invariant_of_affineOrthogonal (permMatrix d) (fun _ ↦ 0)
    (permMatrix_act d) (permMatrix_orthogonal d)
    (fun _ _ _ ↦ by simp [permMatrix_orthogonal d]) (fun _ _ _ ↦ by simp)

private def isotropicScalarKernel (d : ℕ) (z w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  RKHS.spectralMixtureScalarKernel d 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) z w

private lemma isotropicScalarKernel_pos {d : ℕ} (z w : EuclideanSpace ℝ (Fin d)) :
    0 < isotropicScalarKernel d z w := by
  dsimp only [isotropicScalarKernel]
  rw [RKHS.spectralMixtureScalarKernel_apply, Fin.sum_univ_one]
  simp only [one_mul, inner_zero_left, Real.cos_zero, mul_one]
  exact Real.exp_pos _

private lemma isotropicScalarKernel_le_one {d : ℕ} (z w : EuclideanSpace ℝ (Fin d)) :
    isotropicScalarKernel d z w ≤ 1 := by
  dsimp only [isotropicScalarKernel]
  rw [RKHS.spectralMixtureScalarKernel_apply, Fin.sum_univ_one]
  simp only [one_mul, inner_zero_left, Real.cos_zero, mul_one, Real.exp_le_one_iff]
  have hquad : 0 ≤ ⟪z - w, Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) (z - w)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      Matrix.one_mulVec, star_trivial, dotProduct]
    exact Finset.sum_nonneg fun r _ ↦ mul_self_nonneg ((z - w).ofLp r)
  linarith

private lemma isotropicScalarKernel_self {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    isotropicScalarKernel d z z = 1 := by
  dsimp only [isotropicScalarKernel]
  rw [RKHS.spectralMixtureScalarKernel_diag, Fin.sum_univ_one]

private lemma kerFun_isotropicSMKernel_apply {d : ℕ} [Fact (isotropicSMKernel d).PosSemidef]
    (x₀ v z : EuclideanSpace ℝ (Fin d)) :
    RKHS.kerFun (RKHS.OfKernel (isotropicSMKernel d)) x₀ v z =
      isotropicScalarKernel d z x₀ • v := by
  ext r
  change (RKHS.kerFun (RKHS.OfKernel (isotropicSMKernel d)) x₀ v z) r =
    (isotropicScalarKernel d z x₀ • v) r
  rw [RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel]
  simp [isotropicSMKernel, isotropicScalarKernel, RKHS.spectralMixtureKernelMatrix_apply,
    RKHS.diagEuclideanCLM_apply]

private lemma norm_kerFun_isotropicSMKernel_le {d : ℕ} (hd : 0 < d)
    [Fact (isotropicSMKernel d).PosSemidef] (x₀ v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1) :
    ‖RKHS.kerFun (RKHS.OfKernel (isotropicSMKernel d)) x₀ v‖ ≤ 1 := by
  calc ‖RKHS.kerFun (RKHS.OfKernel (isotropicSMKernel d)) x₀ v‖
      ≤ ‖RKHS.kerFun (RKHS.OfKernel (isotropicSMKernel d)) x₀‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = √‖RKHS.kernel (RKHS.OfKernel (isotropicSMKernel d)) x₀ x₀‖ * ‖v‖ := by
        rw [RKHS.norm_kerFun_eq_sqrt_norm_kernel]
    _ = 1 := by
        rw [RKHS.OfKernel.kernel_ofKernel, isotropicSMKernel_diag_norm hd x₀, Real.sqrt_one, hv,
          mul_one]

private lemma nontrivial_ofKernel_isotropicSMKernel {d : ℕ} [Fact (isotropicSMKernel d).PosSemidef]
    (x₀ v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1) :
    Nontrivial (RKHS.OfKernel (isotropicSMKernel d)) := by
  refine ⟨⟨RKHS.kerFun (RKHS.OfKernel (isotropicSMKernel d)) x₀ v, 0, fun h ↦ ?_⟩⟩
  have hev := congrArg (fun f : RKHS.OfKernel (isotropicSMKernel d) ↦ ⟪f x₀, v⟫_ℝ) h
  have h0 : (0 : RKHS.OfKernel (isotropicSMKernel d)) x₀ = 0 := by
    simp only [RKHS.coe_zero, Pi.zero_apply]
  rw [h0, inner_zero_left, kerFun_isotropicSMKernel_apply, isotropicScalarKernel_self, one_smul,
    real_inner_self_eq_norm_sq, hv, one_pow] at hev
  norm_num at hev

end SharedKernelHelpers

section ProperSubsetCounterexample

/-- Explicit genuine-carrier counterexample showing that without trajectory invariance (or
`Θ = Set.univ`), the domain-restricted initial-gap condition
`R_n^S(θ₀) - inf_{θ ∈ Θ} R_n^S(θ) ≤ Δ` does not imply either constrained stationarity or the
unconstrained gradient-norm bound: on `G = Equiv.Perm (Fin 2)` (`|S₂| = 2`) acting by coordinate
permutation on `X = EuclideanSpace ℝ (Fin 2)`, `E = EuclideanSpace ℝ (Fin 2)`, the
infinite-dimensional isotropic Gaussian `RKHS.OfKernel K`, compact convex box
`Θ = [100, 1001 / 10] × [-1, 1]` with interior initial point `θ₀ = (2001 / 20, 0) ∈ interior Θ`,
and globally nonnegative `1`-smooth quadratic loss `loss _ z θ = (1 / 200) * ⟪h₀ z, e₀⟫_ℝ * θ₀²`,
every structural, smoothness, domain-restricted initial-gap (`Δ = 1 / 8`), and complexity
(`L = C_H = 1`, `B_H = 2`, `ε = δ = 1 / 2`, `T = 4`, `m = 1000`) hypothesis holds, yet for every
sample `S` the iterates and selected output `θ_hat` exit `Θ` and satisfy
`‖fullAugmentedGrad ... θ_hat‖ > 97 / 100 > ε`, so both the `IsStationaryPoint` events and the
unconstrained gradient-norm events have probability `0 < 1 - δ`. -/
theorem counterexample_thm_main_proper_subset :
    ∃ (X G E H : Type) (instG : Group G) (instFin : Fintype G) (instAct : MulAction G X)
      (instNE : NormedAddCommGroup E) (instIE : InnerProductSpace ℝ E) (instCE : CompleteSpace E)
      (instNH : NormedAddCommGroup H) (instIH : InnerProductSpace ℝ H) (instCH : CompleteSpace H)
      (instRKHS : RKHS ℝ H X E) (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X)
      (Θ : Set E) (θ₀ : E) (L C_H B_H Δ δ ε : ℝ) (T m : ℕ) (hT : 0 < T),
      0 < n ∧ 0 < L ∧ 0 < m ∧ 0 < δ ∧ δ < 1 ∧ 0 < ε ∧
      1 < Fintype.card G ∧ Nontrivial X ∧ Nontrivial E ∧ Nontrivial H ∧
      IsCompact Θ ∧ IsClosed Θ ∧ Convex ℝ Θ ∧ θ₀ ∈ interior Θ ∧
      (∀ (i : Fin n) (z : X) (θ : E), 0 ≤ loss i z θ) ∧
      @IsInvariantGradientRKHS X G E H instG instFin instAct
        instNE instIE instCE instNH instIH instCH instRKHS n loss Θ C_H B_H ∧
      (∀ (i : Fin n) (g : G),
        TauCeti.HasLipschitzGrad L (loss i (g • x i)) (gradient (loss i (g • x i)))) ∧
      (∀ S : Fin m → G,
        BddBelow (Set.range (sparseAugmentedRisk n loss x S)) ∧
        BddBelow (sparseAugmentedRisk n loss x S '' Θ) ∧
        sparseAugmentedRisk n loss x S θ₀ -
          sInf (sparseAugmentedRisk n loss x S '' Θ) ≤ Δ) ∧
      8 * L * Δ / ε ^ 2 ≤ T ∧
      32 * C_H ^ 2 * B_H ^ 2 / (3 * ε ^ 2) * Real.log (2 * Fintype.card G / δ) ≤ m ∧
      (∀ S : Fin m → G,
        oneShotSparseGD n loss x S (fun _ ↦ L⁻¹) θ₀ 1 ∉ Θ ∧
        oneShotSparseGDOutput n loss x S (fun _ ↦ L⁻¹) θ₀ hT ∉ Θ ∧
        Real.sqrt (2 * L * Δ / T) +
          C_H * B_H * Real.sqrt (8 / (3 * (m : ℝ)) * Real.log (2 * Fintype.card G / δ)) <
          ‖@fullAugmentedGrad X G E instG instFin instAct instNE instIE instCE n loss x
            (oneShotSparseGDOutput n loss x S (fun _ ↦ L⁻¹) θ₀ hT)‖ ∧
        ε < ‖@fullAugmentedGrad X G E instG instFin instAct instNE instIE instCE n loss x
          (oneShotSparseGDOutput n loss x S (fun _ ↦ L⁻¹) θ₀ hT)‖ ∧
        ¬ (@IsStationaryPoint X G E instG instFin instAct instNE instIE instCE
          n loss x Θ
          (Real.sqrt (2 * L * Δ / T) +
            C_H * B_H * Real.sqrt (8 / (3 * (m : ℝ)) * Real.log (2 * Fintype.card G / δ)))
          (oneShotSparseGDOutput n loss x S (fun _ ↦ L⁻¹) θ₀ hT)) ∧
        ¬ (@IsStationaryPoint X G E instG instFin instAct instNE instIE instCE
          n loss x Θ ε
          (oneShotSparseGDOutput n loss x S (fun _ ↦ L⁻¹) θ₀ hT))) ∧
      (@Representation.groupSampleMeasure G m).real
        {S : Fin m → G |
          @IsStationaryPoint X G E instG instFin instAct instNE instIE instCE
            n loss x Θ
            (Real.sqrt (2 * L * Δ / T) +
              C_H * B_H * Real.sqrt (8 / (3 * (m : ℝ)) * Real.log (2 * Fintype.card G / δ)))
            (oneShotSparseGDOutput n loss x S (fun _ ↦ L⁻¹) θ₀ hT)} < 1 - δ ∧
      (@Representation.groupSampleMeasure G m).real
        {S : Fin m → G |
          @IsStationaryPoint X G E instG instFin instAct instNE instIE instCE
            n loss x Θ ε
            (oneShotSparseGDOutput n loss x S (fun _ ↦ L⁻¹) θ₀ hT)} < 1 - δ ∧
      (@Representation.groupSampleMeasure G m).real
        {S : Fin m → G |
          ‖@fullAugmentedGrad X G E instG instFin instAct instNE instIE instCE n loss x
            (oneShotSparseGDOutput n loss x S (fun _ ↦ L⁻¹) θ₀ hT)‖ ≤
            Real.sqrt (2 * L * Δ / T) +
              C_H * B_H * Real.sqrt (8 / (3 * (m : ℝ)) * Real.log (2 * Fintype.card G / δ))} <
        1 - δ ∧
      (@Representation.groupSampleMeasure G m).real
        {S : Fin m → G |
          ‖@fullAugmentedGrad X G E instG instFin instAct instNE instIE instCE n loss x
            (oneShotSparseGDOutput n loss x S (fun _ ↦ L⁻¹) θ₀ hT)‖ ≤ ε} < 1 - δ := by
  let _ : MulAction (Equiv.Perm (Fin 2)) (EuclideanSpace ℝ (Fin 2)) := RKHS.permEuclidAction 2
  let K := isotropicSMKernel 2
  let _ : Fact K.PosSemidef := ⟨isotropicSMKernel_posSemidef 2⟩
  let H := RKHS.OfKernel K
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let h₀ : H := RKHS.kerFun H 0 e₀
  let κ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ isotropicScalarKernel 2 z 0
  let Θ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {θ | θ 0 ∈ Set.Icc (100 : ℝ) (1001 / 10) ∧ θ 1 ∈ Set.Icc (-1 : ℝ) 1}
  let loss : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun _ z θ ↦ (1 / 200 : ℝ) * ⟪h₀ z, e₀⟫_ℝ * (θ 0) ^ 2
  let x : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let θ₀ : EuclideanSpace ℝ (Fin 2) := (2001 / 20 : ℝ) • e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have hcoord0_inner : ∀ θ : EuclideanSpace ℝ (Fin 2), θ 0 = ⟪e₀, θ⟫_ℝ :=
    fun θ ↦ by simp [e₀, EuclideanSpace.inner_single_left]
  have hh₀_eq : ∀ z : EuclideanSpace ℝ (Fin 2), h₀ z = κ z • e₀ :=
    fun z ↦ kerFun_isotropicSMKernel_apply 0 e₀ z
  have hinner_h₀ : ∀ z : EuclideanSpace ℝ (Fin 2), ⟪h₀ z, e₀⟫_ℝ = κ z :=
    fun z ↦ by rw [hh₀_eq z, real_inner_smul_left, he₀_inner, mul_one]
  have hκ_zero : κ 0 = 1 := isotropicScalarKernel_self 0
  have hh₀_zero : h₀ 0 = e₀ := by rw [hh₀_eq 0, hκ_zero, one_smul]
  have hsmul_zero : ∀ g : Equiv.Perm (Fin 2), g • (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
    intro g; ext r; rw [RKHS.permEuclidAction_smul_apply]; rfl
  have hΘ_closed : IsClosed Θ :=
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))
  have hΘ_compact : IsCompact Θ := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall 0 110) hΘ_closed fun θ hθ ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖θ‖ ^ 2 ≤ 110 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      nlinarith [hθ.1.1, hθ.1.2, hθ.2.1, hθ.2.2]
    nlinarith [norm_nonneg θ]
  have hΘ_conv : Convex ℝ Θ := by
    intro u hu v hv a b ha hb hab
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · change 100 ≤ a * u 0 + b * v 0; nlinarith [hu.1.1, hv.1.1]
    · change a * u 0 + b * v 0 ≤ 1001 / 10; nlinarith [hu.1.2, hv.1.2]
    · change -1 ≤ a * u 1 + b * v 1; nlinarith [hu.2.1, hv.2.1]
    · change a * u 1 + b * v 1 ≤ 1; nlinarith [hu.2.2, hv.2.2]
  have hθ₀_int : θ₀ ∈ interior Θ := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨1 / 40, by norm_num, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hsq : (y 0 - 2001 / 20) ^ 2 + (y 1) ^ 2 < (1 / 40) ^ 2 := by
      have hn : ‖y - θ₀‖ ^ 2 < (1 / 40) ^ 2 := by nlinarith [norm_nonneg (y - θ₀)]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hn
      simpa [θ₀, e₀] using hn
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg (y 0 - 2001 / 20), sq_nonneg (y 1)]
  have hθ₀_mem : θ₀ ∈ Θ := interior_subset hθ₀_int
  have hloss_nonneg : ∀ (i : Fin 1) (z θ : EuclideanSpace ℝ (Fin 2)), 0 ≤ loss i z θ := by
    intro i z θ; dsimp only [loss]; rw [hinner_h₀ z]
    exact mul_nonneg (mul_nonneg (by norm_num) (isotropicScalarKernel_pos z 0).le) (sq_nonneg _)
  have hloss_fderiv : ∀ (i : Fin 1) (z θ : EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt (loss i z) (innerSL ℝ (((1 / 100 : ℝ) * θ 0) • h₀ z)) θ := by
    intro i z θ
    have heq : loss i z = fun y ↦ (1 / 200 : ℝ) * ⟪h₀ z, e₀⟫_ℝ * ⟪e₀, y⟫_ℝ ^ 2 := by
      ext y; dsimp only [loss]; rw [hcoord0_inner y]
    rw [heq]
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪e₀, y⟫_ℝ) (innerSL ℝ e₀) θ :=
      (innerSL ℝ e₀).hasFDerivAt.congr_fderiv (by ext w; simp)
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪e₀, y⟫_ℝ ^ 2)
        ((2 * ⟪e₀, θ⟫_ℝ) • innerSL ℝ e₀) θ := by
      simpa [Function.comp_def, pow_one] using (hasDerivAt_pow 2 ⟪e₀, θ⟫_ℝ).comp_hasFDerivAt θ h1
    refine (h2.const_mul ((1 / 200 : ℝ) * ⟪h₀ z, e₀⟫_ℝ)).congr_fderiv ?_
    ext w
    rw [hinner_h₀ z, hh₀_eq z, ← hcoord0_inner θ]
    simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    ring
  have hgrad : ∀ (i : Fin 1) (z θ : EuclideanSpace ℝ (Fin 2)),
      gradient (loss i z) θ = ((1 / 100 : ℝ) * θ 0) • h₀ z := fun i z θ ↦
    (hasGradientAt_iff_hasFDerivAt.2
      ((hloss_fderiv i z θ).congr_fderiv (by ext w; simp))).gradient
  have hnorm_h₀ : ‖h₀‖ ≤ 1 := norm_kerFun_isotropicSMKernel_le (by decide) 0 e₀ he₀_norm
  have hRKHS : IsInvariantGradientRKHS (G := Equiv.Perm (Fin 2)) (H := H) 1 loss Θ 1 2 := by
    refine isInvariantGradientRKHS_of_invariantKernel K (isotropicSMKernel_invariant 2)
      zero_le_one (fun z ↦ ?_) (by norm_num)
      (fun i θ _ ↦ ⟨((1 / 100 : ℝ) * θ 0) • h₀,
        fun z ↦ by rw [RKHS.coe_smul, Pi.smul_apply, hgrad i z θ]⟩)
      (fun θ hθ h hh ↦ ?_)
    · rw [isotropicSMKernel_diag_norm (by decide : 0 < 2) z, Real.sqrt_one]
    · have hh0 : h 0 = ((1 / 100 : ℝ) * θ 0) • h₀ :=
        RKHS.ext fun z ↦ by rw [hh 0 z, hgrad 0 z θ, RKHS.coe_smul, Pi.smul_apply]
      simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul, hh0, norm_smul, Real.norm_eq_abs]
      have hcoef : |(1 / 100 : ℝ) * θ 0| ≤ 2 :=
        abs_le.2 ⟨by linarith [hθ.1.1], by linarith [hθ.1.2]⟩
      linarith [mul_le_mul hcoef hnorm_h₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
  have hsmooth : ∀ (i : Fin 1) (g : Equiv.Perm (Fin 2)),
      TauCeti.HasLipschitzGrad 1 (loss i (g • x i)) (gradient (loss i (g • x i))) := by
    intro i g
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨zero_le_one, fun θ ↦ by rw [hgrad i (g • x i) θ]; exact hloss_fderiv i (g • x i) θ,
      fun θ₁ θ₂ ↦ ?_⟩
    rw [hgrad i (g • x i) θ₁, hgrad i (g • x i) θ₂, ← sub_smul, norm_smul, Real.norm_eq_abs,
      hh₀_eq (g • x i), norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, one_mul]
    have hκ_abs : |κ (g • x i)| ≤ 1 :=
      (abs_of_pos (isotropicScalarKernel_pos (g • x i) 0)).symm ▸
        isotropicScalarKernel_le_one (g • x i) 0
    have hsub : |(1 / 100 : ℝ) * θ₁ 0 - (1 / 100 : ℝ) * θ₂ 0| ≤ ‖θ₁ - θ₂‖ := by
      have habs : |θ₁ 0 - θ₂ 0| ≤ ‖θ₁ - θ₂‖ := by
        rw [hcoord0_inner θ₁, hcoord0_inner θ₂, ← inner_sub_right]
        simpa only [he₀_norm, one_mul] using abs_real_inner_le_norm e₀ (θ₁ - θ₂)
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]
      linarith [norm_nonneg (θ₁ - θ₂)]
    simpa only [mul_one] using mul_le_mul hsub hκ_abs (abs_nonneg _) (norm_nonneg _)
  have hsparse_eq : ∀ (S : Fin 1000 → Equiv.Perm (Fin 2)) (θ : EuclideanSpace ℝ (Fin 2)),
      sparseAugmentedRisk 1 loss x S θ = (1 / 200 : ℝ) * (θ 0) ^ 2 := by
    intro S θ
    rw [sparseAugmentedRisk_def]
    simp only [x, hsmul_zero, loss, hinner_h₀ 0, hκ_zero, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, inv_one, one_mul]
    have hm_ne : ((1000 : ℕ) : ℝ) ≠ 0 := by norm_num
    field_simp [hm_ne]
  have hgap : ∀ S : Fin 1000 → Equiv.Perm (Fin 2),
      BddBelow (Set.range (sparseAugmentedRisk 1 loss x S)) ∧
      BddBelow (sparseAugmentedRisk 1 loss x S '' Θ) ∧
      sparseAugmentedRisk 1 loss x S θ₀ - sInf (sparseAugmentedRisk 1 loss x S '' Θ) ≤ 1 / 8 := by
    intro S
    refine ⟨⟨0, by rintro _ ⟨θ, rfl⟩; rw [hsparse_eq S θ]; positivity⟩,
      ⟨50, by rintro _ ⟨θ, hθ, rfl⟩; rw [hsparse_eq S θ]; nlinarith [hθ.1.1]⟩, ?_⟩
    have hinf_ge : 50 ≤ sInf (sparseAugmentedRisk 1 loss x S '' Θ) := by
      refine le_csInf ⟨_, θ₀, hθ₀_mem, rfl⟩ ?_
      rintro _ ⟨θ, hθ, rfl⟩; rw [hsparse_eq S θ]; nlinarith [hθ.1.1]
    have hθ₀_val : sparseAugmentedRisk 1 loss x S θ₀ = (1 / 200 : ℝ) * (2001 / 20) ^ 2 := by
      rw [hsparse_eq S θ₀]; simp [θ₀, e₀]
    rw [hθ₀_val]; linarith
  have hm_choice :
      32 * (1 : ℝ) ^ 2 * 2 ^ 2 / (3 * (1 / 2 : ℝ) ^ 2) *
        Real.log (2 * Fintype.card (Equiv.Perm (Fin 2)) / (1 / 2)) ≤ (1000 : ℕ) := by
    have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by decide
    rw [hcard]
    have hlog8 : Real.log (2 * ((2 : ℕ) : ℝ) / (1 / 2)) < 3 := by
      have harg : (2 * ((2 : ℕ) : ℝ) / (1 / 2) : ℝ) = 8 := by norm_num
      rw [harg, Real.log_lt_iff_lt_exp (by norm_num)]
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
      norm_num [Nat.factorial] at hsum; linarith
    norm_num at hlog8 ⊢; linarith
  have hfull_grad : ∀ θ : EuclideanSpace ℝ (Fin 2),
      fullAugmentedGrad (G := Equiv.Perm (Fin 2)) 1 loss x θ = ((1 / 100 : ℝ) * θ 0) • e₀ := by
    intro θ
    rw [fullAugmentedGrad_eq (fun i g ↦
      (TauCeti.hasLipschitzGrad_iff.1 (hsmooth i g)).2.1 θ |>.differentiableAt)]
    have hcard : (Fintype.card (Equiv.Perm (Fin 2)) : ℝ) = 2 := by
      exact_mod_cast (by decide : Fintype.card (Equiv.Perm (Fin 2)) = 2)
    simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, x, hsmul_zero, hgrad 0 0 θ, hh₀_zero,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, hcard, smul_smul]
    congr 1; ring
  have hsparse_grad : ∀ (S : Fin 1000 → Equiv.Perm (Fin 2)) (θ : EuclideanSpace ℝ (Fin 2)),
      sparseAugmentedGrad 1 loss x S θ = ((1 / 100 : ℝ) * θ 0) • e₀ := by
    intro S θ
    rw [sparseAugmentedGrad_eq (fun i j ↦
      (TauCeti.hasLipschitzGrad_iff.1 (hsmooth i (S j))).2.1 θ |>.differentiableAt)]
    simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, x, hsmul_zero, hgrad 0 0 θ, hh₀_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    have hm_ne : ((1000 : ℕ) : ℝ) ≠ 0 := by norm_num
    field_simp [hm_ne]
  have hiter : ∀ (S : Fin 1000 → Equiv.Perm (Fin 2)) (t : ℕ),
      oneShotSparseGD 1 loss x S (fun _ ↦ (1 : ℝ)⁻¹) θ₀ t =
        ((99 / 100 : ℝ) ^ t * (2001 / 20)) • e₀ := by
    intro S t
    induction t with
    | zero => rw [oneShotSparseGD_zero, pow_zero, one_mul]
    | succ t ih =>
        rw [oneShotSparseGD_succ, ih, hsparse_grad S _, inv_one, one_smul]
        have hc0 : (((99 / 100 : ℝ) ^ t * (2001 / 20)) • e₀) 0 =
            (99 / 100 : ℝ) ^ t * (2001 / 20) := by simp [e₀]
        rw [hc0, ← sub_smul]; congr 1; ring
  have hT_pos : 0 < 4 := by norm_num
  have hm_pos : 0 < 1000 := by norm_num
  have hle_eps :
      Real.sqrt (2 * 1 * (1 / 8) / (4 : ℕ)) +
        1 * 2 * Real.sqrt (8 / (3 * ((1000 : ℕ) : ℝ)) *
          Real.log (2 * Fintype.card (Equiv.Perm (Fin 2)) / (1 / 2))) ≤ (1 / 2 : ℝ) :=
    convergence_bound_le_eps (G := Equiv.Perm (Fin 2)) (by norm_num) zero_le_one (by norm_num)
      hT_pos hm_pos (by norm_num) hm_choice
  have hfail : ∀ S : Fin 1000 → Equiv.Perm (Fin 2),
      oneShotSparseGD 1 loss x S (fun _ ↦ (1 : ℝ)⁻¹) θ₀ 1 ∉ Θ ∧
      oneShotSparseGDOutput 1 loss x S (fun _ ↦ (1 : ℝ)⁻¹) θ₀ hT_pos ∉ Θ ∧
      Real.sqrt (2 * 1 * (1 / 8) / (4 : ℕ)) +
        1 * 2 * Real.sqrt (8 / (3 * ((1000 : ℕ) : ℝ)) *
          Real.log (2 * Fintype.card (Equiv.Perm (Fin 2)) / (1 / 2))) <
        ‖fullAugmentedGrad (G := Equiv.Perm (Fin 2)) 1 loss x
          (oneShotSparseGDOutput 1 loss x S (fun _ ↦ (1 : ℝ)⁻¹) θ₀ hT_pos)‖ ∧
      (1 / 2 : ℝ) < ‖fullAugmentedGrad (G := Equiv.Perm (Fin 2)) 1 loss x
        (oneShotSparseGDOutput 1 loss x S (fun _ ↦ (1 : ℝ)⁻¹) θ₀ hT_pos)‖ ∧
      ¬ IsStationaryPoint (G := Equiv.Perm (Fin 2)) 1 loss x Θ
        (Real.sqrt (2 * 1 * (1 / 8) / (4 : ℕ)) +
          1 * 2 * Real.sqrt (8 / (3 * ((1000 : ℕ) : ℝ)) *
            Real.log (2 * Fintype.card (Equiv.Perm (Fin 2)) / (1 / 2))))
        (oneShotSparseGDOutput 1 loss x S (fun _ ↦ (1 : ℝ)⁻¹) θ₀ hT_pos) ∧
      ¬ IsStationaryPoint (G := Equiv.Perm (Fin 2)) 1 loss x Θ (1 / 2)
        (oneShotSparseGDOutput 1 loss x S (fun _ ↦ (1 : ℝ)⁻¹) θ₀ hT_pos) := by
    intro S
    have hexit1 : oneShotSparseGD 1 loss x S (fun _ ↦ (1 : ℝ)⁻¹) θ₀ 1 ∉ Θ := by
      intro hmem1
      have hcoord : (oneShotSparseGD 1 loss x S (fun _ ↦ (1 : ℝ)⁻¹) θ₀ 1) 0 =
          (99 / 100 : ℝ) * (2001 / 20) := by rw [hiter S 1, pow_one]; simp [e₀]
      linarith [hmem1.1.1]
    have hnorm_iter : ∀ t : ℕ,
        ‖sparseAugmentedGrad 1 loss x S
            (oneShotSparseGD 1 loss x S (fun _ ↦ (1 : ℝ)⁻¹) θ₀ t)‖ =
          (1 / 100 : ℝ) * ((99 / 100 : ℝ) ^ t * (2001 / 20)) := by
      intro t; rw [hsparse_grad S _, hiter S t]
      have hc0 : (((99 / 100 : ℝ) ^ t * (2001 / 20)) • e₀) 0 =
          (99 / 100 : ℝ) ^ t * (2001 / 20) := by simp [e₀]
      rw [hc0, norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
    let t_hat : Fin 4 :=
      argMinGradNormIdx (sparseAugmentedGrad 1 loss x S)
        (oneShotSparseGD 1 loss x S (fun _ ↦ (1 : ℝ)⁻¹) θ₀) hT_pos
    have hout_eq : oneShotSparseGDOutput 1 loss x S (fun _ ↦ (1 : ℝ)⁻¹) θ₀ hT_pos =
        oneShotSparseGD 1 loss x S (fun _ ↦ (1 : ℝ)⁻¹) θ₀ t_hat :=
      oneShotSparseGDOutput_def 1 loss x S (fun _ ↦ (1 : ℝ)⁻¹) θ₀ hT_pos
    have hexit_out : oneShotSparseGDOutput 1 loss x S (fun _ ↦ (1 : ℝ)⁻¹) θ₀ hT_pos ∉ Θ := by
      intro hmem_out
      have hmin3 := norm_sparseGrad_oneShotSparseGDOutput_le 1 loss x S
        (fun _ ↦ (1 : ℝ)⁻¹) θ₀ hT_pos ⟨3, by norm_num⟩
      rw [hout_eq, hnorm_iter t_hat, hnorm_iter 3] at hmin3
      have hcoord_out : (oneShotSparseGD 1 loss x S (fun _ ↦ (1 : ℝ)⁻¹) θ₀ t_hat) 0 =
          (99 / 100 : ℝ) ^ (t_hat : ℕ) * (2001 / 20) := by rw [hiter S t_hat]; simp [e₀]
      rw [hout_eq] at hmem_out
      have h100 : 100 ≤ (oneShotSparseGD 1 loss x S (fun _ ↦ (1 : ℝ)⁻¹) θ₀ t_hat) 0 :=
        hmem_out.1.1
      rw [hcoord_out] at h100; linarith
    have hnorm_gt :
        (97 / 100 : ℝ) <
          ‖fullAugmentedGrad (G := Equiv.Perm (Fin 2)) 1 loss x
            (oneShotSparseGDOutput 1 loss x S (fun _ ↦ (1 : ℝ)⁻¹) θ₀ hT_pos)‖ := by
      rw [hout_eq, hfull_grad _, hiter S t_hat]
      have hc0 : (((99 / 100 : ℝ) ^ (t_hat : ℕ) * (2001 / 20)) • e₀) 0 =
          (99 / 100 : ℝ) ^ (t_hat : ℕ) * (2001 / 20) := by simp [e₀]
      rw [hc0, norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
      have hpow : (99 / 100 : ℝ) ^ 3 ≤ (99 / 100 : ℝ) ^ (t_hat : ℕ) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_lt_succ t_hat.isLt)
      norm_num at hpow; linarith
    refine ⟨hexit1, hexit_out, by linarith, by linarith, ?_, ?_⟩ <;>
      exact fun hst ↦ hexit_out ((isStationaryPoint_iff _ _ _ _ _ _).1 hst).1
  have hemp_of_false {P : (Fin 1000 → Equiv.Perm (Fin 2)) → Prop} (hP : ∀ S, ¬ P S) :
      ({S : Fin 1000 → Equiv.Perm (Fin 2) | P S} : Set (Fin 1000 → Equiv.Perm (Fin 2))) = ∅ := by
    ext S; simp [hP S]
  have hntX : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨⟨e₀, 0, fun h ↦ by simpa [e₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h⟩⟩
  have hntH : Nontrivial H := nontrivial_ofKernel_isotropicSMKernel 0 e₀ he₀_norm
  have hcard_gt : 1 < Fintype.card (Equiv.Perm (Fin 2)) := by decide
  refine ⟨EuclideanSpace ℝ (Fin 2), Equiv.Perm (Fin 2), EuclideanSpace ℝ (Fin 2), H,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, 1, loss, x,
    Θ, θ₀, 1, 1, 2, 1 / 8, 1 / 2, 1 / 2, 4, 1000, hT_pos,
    by norm_num, by norm_num, hm_pos, by norm_num, by norm_num, by norm_num,
    hcard_gt, hntX, hntX, hntH, hΘ_compact, hΘ_closed, hΘ_conv, hθ₀_int,
    hloss_nonneg, hRKHS, hsmooth, hgap, by norm_num, hm_choice, hfail, ?_, ?_, ?_, ?_⟩
  · rw [hemp_of_false (fun S ↦ (hfail S).2.2.2.2.1), measureReal_empty]; norm_num
  · rw [hemp_of_false (fun S ↦ (hfail S).2.2.2.2.2), measureReal_empty]; norm_num
  · rw [hemp_of_false (fun S hle ↦ not_lt_of_ge hle (hfail S).2.2.1), measureReal_empty]; norm_num
  · rw [hemp_of_false (fun S hle ↦ not_lt_of_ge hle (hfail S).2.2.2.1), measureReal_empty]; norm_num

end ProperSubsetCounterexample

/-! ### 4. Concrete `S_3` Intended-Domain Joint Non-Vacuity Witness -/

section Perm3Witness

private lemma softplus_nonneg (t : ℝ) : 0 ≤ Real.log (1 + Real.exp t) :=
  Real.log_nonneg (by linarith [Real.exp_pos t])

private lemma hasDerivAt_softplus (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + Real.exp s)) (Real.exp t / (1 + Real.exp t)) t :=
  ((Real.hasDerivAt_exp t).const_add 1).log (by positivity)

private lemma abs_sigmoid_le_one (t : ℝ) : |Real.exp t / (1 + Real.exp t)| ≤ 1 := by
  rw [abs_of_pos (by positivity)]
  exact div_le_one_of_le₀ (by linarith) (by positivity)

private lemma abs_sigmoid_sub_le (t₁ t₂ : ℝ) :
    |Real.exp t₁ / (1 + Real.exp t₁) - Real.exp t₂ / (1 + Real.exp t₂)| ≤ 1 * |t₁ - t₂| := by
  let σ : ℝ → ℝ := fun t ↦ Real.exp t / (1 + Real.exp t)
  have hderiv : ∀ t : ℝ, HasDerivAt σ (Real.exp t / (1 + Real.exp t) ^ 2) t := fun t ↦
    ((Real.hasDerivAt_exp t).div ((Real.hasDerivAt_exp t).const_add 1)
      (by positivity)).congr_deriv (by ring)
  have hbound : ∀ t : ℝ, ‖deriv σ t‖₊ ≤ (1 : NNReal) := by
    intro t
    rw [(hderiv t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (by positivity),
      NNReal.coe_one]
    exact div_le_one_of_le₀ (by nlinarith [Real.exp_pos t]) (by positivity)
  simpa [σ, Real.dist_eq] using
    (lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hderiv t).differentiableAt) hbound).dist_le_mul
      t₁ t₂

/-- Concrete intended-domain joint non-vacuity witness on the non-abelian symmetric group
`G = Equiv.Perm (Fin 3)` (`|S₃| = 6`) acting on `X = EuclideanSpace ℝ (Fin 3)` via
`RKHS.permEuclidAction 3`, with `E = EuclideanSpace ℝ (Fin 3)`, `H = RKHS.OfKernel K` for an
isotropic Gaussian `RKHS.spectralMixtureKernelMatrix 3 3`, `h₀ = RKHS.kerFun H e₀ e₀`, and
`loss _ z θ = ⟪h₀ z, e₀⟫_ℝ * Real.log (1 + Real.exp ⟪e₀, θ⟫_ℝ)`: verifies every hypothesis and
conclusion of `oneShotSparseGD_convergence_univ` and `oneShotSparseGD_complexity_univ`, non-trivial
initial gradient `ε < ‖fullAugmentedGrad ... θ₀‖`, and positive probability `≥ 3 / 4 > 0` of
producing an `ε`-stationary point. -/
theorem exists_oneShotSparseGD_convergence_perm3 :
    ∃ (X G E H : Type) (instG : Group G) (instFin : Fintype G) (instAct : MulAction G X)
      (instNE : NormedAddCommGroup E) (instIE : InnerProductSpace ℝ E) (instCE : CompleteSpace E)
      (instNH : NormedAddCommGroup H) (instIH : InnerProductSpace ℝ H) (instCH : CompleteSpace H)
      (instRKHS : RKHS ℝ H X E) (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X)
      (θ₀ : E) (L Δ ε C_H B_H δ : ℝ) (T m : ℕ) (hT : 0 < T),
      0 < L ∧ 0 < m ∧ 0 < δ ∧ δ < 1 ∧ 0 < ε ∧
      1 < Fintype.card G ∧ Nontrivial X ∧ Nontrivial E ∧ Nontrivial H ∧
      ε < ‖@fullAugmentedGrad X G E instG instFin instAct instNE instIE instCE n loss x θ₀‖ ∧
      @IsInvariantGradientRKHS X G E H instG instFin instAct
        instNE instIE instCE instNH instIH instCH instRKHS n loss Set.univ C_H B_H ∧
      (∀ (i : Fin n) (g : G),
        TauCeti.HasLipschitzGrad L (loss i (g • x i)) (gradient (loss i (g • x i)))) ∧
      (∀ S : Fin m → G,
        BddBelow (Set.range (sparseAugmentedRisk n loss x S)) ∧
        sparseAugmentedRisk n loss x S θ₀ -
          sInf (Set.range (sparseAugmentedRisk n loss x S)) ≤ Δ) ∧
      8 * L * Δ / ε ^ 2 ≤ T ∧
      32 * C_H ^ 2 * B_H ^ 2 / (3 * ε ^ 2) * Real.log (2 * Fintype.card G / δ) ≤ m ∧
      1 - δ ≤ (@Representation.groupSampleMeasure G m).real
        {S : Fin m → G |
          ‖@fullAugmentedGrad X G E instG instFin instAct instNE instIE instCE n loss x
            (oneShotSparseGDOutput n loss x S (fun _ ↦ L⁻¹) θ₀ hT)‖ ≤
            Real.sqrt (2 * L * Δ / T) +
              C_H * B_H * Real.sqrt (8 / (3 * (m : ℝ)) * Real.log (2 * Fintype.card G / δ))} ∧
      1 - δ ≤ (@Representation.groupSampleMeasure G m).real
        {S : Fin m → G |
          ‖@fullAugmentedGrad X G E instG instFin instAct instNE instIE instCE n loss x
            (oneShotSparseGDOutput n loss x S (fun _ ↦ L⁻¹) θ₀ hT)‖ ≤ ε} ∧
      ∃ S : Fin m → G,
        ‖@fullAugmentedGrad X G E instG instFin instAct instNE instIE instCE n loss x
          (oneShotSparseGDOutput n loss x S (fun _ ↦ L⁻¹) θ₀ hT)‖ ≤ ε := by
  let _ : MulAction (Equiv.Perm (Fin 3)) (EuclideanSpace ℝ (Fin 3)) := RKHS.permEuclidAction 3
  let K := isotropicSMKernel 3
  let _ : Fact K.PosSemidef := ⟨isotropicSMKernel_posSemidef 3⟩
  let H := RKHS.OfKernel K
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let h₀ : H := RKHS.kerFun H e₀ e₀
  let κ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ isotropicScalarKernel 3 z e₀
  let loss : Fin 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun _ z θ ↦ ⟪h₀ z, e₀⟫_ℝ * Real.log (1 + Real.exp ⟪e₀, θ⟫_ℝ)
  let x : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ e₀
  let θ₀ : EuclideanSpace ℝ (Fin 3) := 0
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have hh₀_eq : ∀ z : EuclideanSpace ℝ (Fin 3), h₀ z = κ z • e₀ :=
    fun z ↦ kerFun_isotropicSMKernel_apply e₀ e₀ z
  have hinner_h₀ : ∀ z : EuclideanSpace ℝ (Fin 3), ⟪h₀ z, e₀⟫_ℝ = κ z :=
    fun z ↦ by rw [hh₀_eq z, real_inner_smul_left, he₀_inner, mul_one]
  have hκ_e₀ : κ e₀ = 1 := isotropicScalarKernel_self e₀
  have hloss_fderiv : ∀ (i : Fin 1) (z θ : EuclideanSpace ℝ (Fin 3)),
      HasFDerivAt (loss i z)
        (innerSL ℝ ((Real.exp ⟪e₀, θ⟫_ℝ / (1 + Real.exp ⟪e₀, θ⟫_ℝ)) • h₀ z)) θ := by
    intro i z θ
    let σ : ℝ → ℝ := fun t ↦ Real.exp t / (1 + Real.exp t)
    have hinner_fderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪e₀, y⟫_ℝ)
        (innerSL ℝ e₀) θ :=
      (innerSL ℝ e₀).hasFDerivAt.congr_fderiv (by ext w; simp)
    have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦
          Real.log (1 + Real.exp ⟪e₀, y⟫_ℝ)) (σ ⟪e₀, θ⟫_ℝ • innerSL ℝ e₀) θ :=
      (hasDerivAt_softplus ⟪e₀, θ⟫_ℝ).comp_hasFDerivAt θ hinner_fderiv
    refine (hcomp.const_mul ⟪h₀ z, e₀⟫_ℝ).congr_fderiv ?_
    ext w
    rw [hinner_h₀ z, hh₀_eq z]
    simp only [σ, smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    ring
  have hgrad : ∀ (i : Fin 1) (z θ : EuclideanSpace ℝ (Fin 3)),
      gradient (loss i z) θ = (Real.exp ⟪e₀, θ⟫_ℝ / (1 + Real.exp ⟪e₀, θ⟫_ℝ)) • h₀ z :=
    fun i z θ ↦ (hasGradientAt_iff_hasFDerivAt.2
      ((hloss_fderiv i z θ).congr_fderiv (by ext w; simp))).gradient
  have hnorm_h₀ : ‖h₀‖ ≤ 1 := norm_kerFun_isotropicSMKernel_le (by decide) e₀ e₀ he₀_norm
  have hRKHS : IsInvariantGradientRKHS (G := Equiv.Perm (Fin 3)) (H := H)
      1 loss Set.univ 1 1 := by
    refine isInvariantGradientRKHS_of_invariantKernel K (isotropicSMKernel_invariant 3)
      zero_le_one (fun z ↦ ?_) zero_le_one
      (fun i θ _ ↦ ⟨(Real.exp ⟪e₀, θ⟫_ℝ / (1 + Real.exp ⟪e₀, θ⟫_ℝ)) • h₀,
        fun z ↦ by rw [RKHS.coe_smul, Pi.smul_apply, hgrad i z θ]⟩)
      (fun θ _ h hh ↦ ?_)
    · rw [isotropicSMKernel_diag_norm (by decide : 0 < 3) z, Real.sqrt_one]
    · have hh0 : h 0 = (Real.exp ⟪e₀, θ⟫_ℝ / (1 + Real.exp ⟪e₀, θ⟫_ℝ)) • h₀ :=
        RKHS.ext fun z ↦ by rw [hh 0 z, hgrad 0 z θ, RKHS.coe_smul, Pi.smul_apply]
      simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul, hh0, norm_smul, Real.norm_eq_abs]
      linarith [mul_le_mul (abs_sigmoid_le_one ⟪e₀, θ⟫_ℝ) hnorm_h₀ (norm_nonneg _) zero_le_one]
  have hsmooth : ∀ (i : Fin 1) (g : Equiv.Perm (Fin 3)),
      TauCeti.HasLipschitzGrad 1 (loss i (g • x i)) (gradient (loss i (g • x i))) := by
    intro i g
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨zero_le_one, fun θ ↦ by rw [hgrad i (g • x i) θ]; exact hloss_fderiv i (g • x i) θ,
      fun θ₁ θ₂ ↦ ?_⟩
    rw [hgrad i (g • x i) θ₁, hgrad i (g • x i) θ₂, ← sub_smul, norm_smul, Real.norm_eq_abs,
      hh₀_eq (g • x i), norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, one_mul]
    have hκ_abs : |κ (g • x i)| ≤ 1 :=
      (abs_of_pos (isotropicScalarKernel_pos (g • x i) e₀)).symm ▸
        isotropicScalarKernel_le_one (g • x i) e₀
    have hsig : |Real.exp ⟪e₀, θ₁⟫_ℝ / (1 + Real.exp ⟪e₀, θ₁⟫_ℝ) -
          Real.exp ⟪e₀, θ₂⟫_ℝ / (1 + Real.exp ⟪e₀, θ₂⟫_ℝ)| ≤ ‖θ₁ - θ₂‖ := by
      calc |Real.exp ⟪e₀, θ₁⟫_ℝ / (1 + Real.exp ⟪e₀, θ₁⟫_ℝ) -
            Real.exp ⟪e₀, θ₂⟫_ℝ / (1 + Real.exp ⟪e₀, θ₂⟫_ℝ)|
          ≤ 1 * |⟪e₀, θ₁⟫_ℝ - ⟪e₀, θ₂⟫_ℝ| := abs_sigmoid_sub_le _ _
        _ = |⟪e₀, θ₁ - θ₂⟫_ℝ| := by rw [one_mul, inner_sub_right]
        _ ≤ ‖e₀‖ * ‖θ₁ - θ₂‖ := abs_real_inner_le_norm e₀ (θ₁ - θ₂)
        _ = ‖θ₁ - θ₂‖ := by rw [he₀_norm, one_mul]
    simpa only [mul_one] using mul_le_mul hsig hκ_abs (abs_nonneg _) (norm_nonneg _)
  have hgap : ∀ S : Fin 11000 → Equiv.Perm (Fin 3),
      BddBelow (Set.range (sparseAugmentedRisk 1 loss x S)) ∧
      sparseAugmentedRisk 1 loss x S θ₀ -
        sInf (Set.range (sparseAugmentedRisk 1 loss x S)) ≤ 1 := by
    intro S
    have hnonneg : ∀ θ : EuclideanSpace ℝ (Fin 3), 0 ≤ sparseAugmentedRisk 1 loss x S θ := by
      intro θ; rw [sparseAugmentedRisk_def]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
      dsimp only [loss]; rw [hinner_h₀]
      exact mul_nonneg (isotropicScalarKernel_pos _ _).le (softplus_nonneg _)
    refine ⟨⟨0, by rintro _ ⟨θ, rfl⟩; exact hnonneg θ⟩, ?_⟩
    have hinf : 0 ≤ sInf (Set.range (sparseAugmentedRisk 1 loss x S)) :=
      le_csInf (Set.range_nonempty _) (by rintro _ ⟨θ, rfl⟩; exact hnonneg θ)
    have hθ₀_le : sparseAugmentedRisk 1 loss x S θ₀ ≤ 1 := by
      rw [sparseAugmentedRisk_def]
      simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul, loss, hinner_h₀]
      have hlog2 : Real.log (1 + Real.exp ⟪e₀, θ₀⟫_ℝ) ≤ 1 := by
        have h0 : ⟪e₀, θ₀⟫_ℝ = 0 := by simp [θ₀]
        rw [h0, Real.exp_zero]; norm_num
        exact (Real.log_le_iff_le_exp (by norm_num)).2 (by linarith [Real.add_one_le_exp (1 : ℝ)])
      have hsum_le : ∑ j : Fin 11000, κ (S j • x 0) * Real.log (1 + Real.exp ⟪e₀, θ₀⟫_ℝ) ≤
          ∑ _j : Fin 11000, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
        simpa only [mul_one] using mul_le_mul (isotropicScalarKernel_le_one (S j • x 0) e₀) hlog2
          (softplus_nonneg _) zero_le_one
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        at hsum_le
      exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
        (inv_mul_cancel₀ (by norm_num : ((11000 : ℕ) : ℝ) ≠ 0))
    linarith
  have hm_choice :
      32 * (1 : ℝ) ^ 2 * 1 ^ 2 / (3 * (1 / 16 : ℝ) ^ 2) *
        Real.log (2 * Fintype.card (Equiv.Perm (Fin 3)) / (1 / 4)) ≤ (11000 : ℕ) := by
    rw [(by decide : Fintype.card (Equiv.Perm (Fin 3)) = 6)]
    have hlog48 : Real.log (2 * ((6 : ℕ) : ℝ) / (1 / 4)) < 4 := by
      rw [(by norm_num : (2 * ((6 : ℕ) : ℝ) / (1 / 4) : ℝ) = 48),
        Real.log_lt_iff_lt_exp (by norm_num)]
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 7
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
      norm_num [Nat.factorial] at hsum; linarith
    norm_num at hlog48 ⊢; linarith
  have hinit_grad :
      (1 / 16 : ℝ) < ‖fullAugmentedGrad (G := Equiv.Perm (Fin 3)) 1 loss x θ₀‖ := by
    have hfg : fullAugmentedGrad (G := Equiv.Perm (Fin 3)) 1 loss x θ₀ =
        ((6 : ℝ)⁻¹ * ∑ g : Equiv.Perm (Fin 3), (1 / 2 : ℝ) * κ (g • e₀)) • e₀ := by
      rw [fullAugmentedGrad_eq (fun i g ↦
        (TauCeti.hasLipschitzGrad_iff.1 (hsmooth i g)).2.1 θ₀ |>.differentiableAt)]
      have hcard : (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) = 6 := by
        exact_mod_cast (by decide : Fintype.card (Equiv.Perm (Fin 3)) = 6)
      simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul, hcard, hgrad 0 _ θ₀,
        hh₀_eq, x, θ₀, inner_zero_right, Real.exp_zero]
      simp_rw [(by norm_num : (1 : ℝ) / (1 + 1) = 1 / 2), smul_smul]
      rw [← Finset.sum_smul, smul_smul]
    have hinner_ge : (1 / 12 : ℝ) ≤
        ⟪fullAugmentedGrad (G := Equiv.Perm (Fin 3)) 1 loss x θ₀, e₀⟫_ℝ := by
      rw [hfg, real_inner_smul_left, he₀_inner, mul_one]
      have hle := Finset.single_le_sum (f := fun g : Equiv.Perm (Fin 3) ↦ (1 / 2 : ℝ) * κ (g • e₀))
        (fun g _ ↦ mul_nonneg (by norm_num) (isotropicScalarKernel_pos (g • e₀) e₀).le)
        (Finset.mem_univ (1 : Equiv.Perm (Fin 3)))
      rw [one_smul, hκ_e₀, mul_one] at hle; linarith
    have hcs : ⟪fullAugmentedGrad (G := Equiv.Perm (Fin 3)) 1 loss x θ₀, e₀⟫_ℝ ≤
        ‖fullAugmentedGrad (G := Equiv.Perm (Fin 3)) 1 loss x θ₀‖ := by
      simpa only [he₀_norm, mul_one] using
        real_inner_le_norm (fullAugmentedGrad (G := Equiv.Perm (Fin 3)) 1 loss x θ₀) e₀
    linarith
  have hT_pos : 0 < 2048 := by norm_num
  have hm_pos : 0 < 11000 := by norm_num
  have hconv := oneShotSparseGD_convergence_univ (δ := 1 / 4)
    (by norm_num) hT_pos hm_pos (by norm_num) θ₀ hRKHS hsmooth hgap
  have hcomp := oneShotSparseGD_complexity_univ (ε := 1 / 16) (δ := 1 / 4)
    (by norm_num) (by norm_num) hT_pos hm_pos (by norm_num)
    θ₀ hRKHS hsmooth hgap (by norm_num) hm_choice
  have hne_event :
      {S : Fin 11000 → Equiv.Perm (Fin 3) |
        ‖fullAugmentedGrad (G := Equiv.Perm (Fin 3)) 1 loss x
          (oneShotSparseGDOutput 1 loss x S (fun _ ↦ (1 : ℝ)⁻¹) θ₀ hT_pos)‖ ≤
          (1 / 16 : ℝ)}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hcomp; norm_num at hcomp
  obtain ⟨S_good, hS_good⟩ := hne_event
  have hntX : Nontrivial (EuclideanSpace ℝ (Fin 3)) :=
    ⟨⟨e₀, 0, fun h ↦ by simpa [e₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h⟩⟩
  refine ⟨EuclideanSpace ℝ (Fin 3), Equiv.Perm (Fin 3), EuclideanSpace ℝ (Fin 3), H,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, 1, loss, x, θ₀,
    1, 1, 1 / 16, 1, 1, 1 / 4, 2048, 11000, hT_pos,
    by norm_num, hm_pos, by norm_num, by norm_num, by norm_num, by decide, hntX, hntX,
    nontrivial_ofKernel_isotropicSMKernel e₀ e₀ he₀_norm, hinit_grad, hRKHS, hsmooth, hgap,
    by norm_num, hm_choice, hconv, hcomp, ⟨S_good, hS_good⟩⟩

end Perm3Witness

end Papers.arxiv_2609_08133

end
