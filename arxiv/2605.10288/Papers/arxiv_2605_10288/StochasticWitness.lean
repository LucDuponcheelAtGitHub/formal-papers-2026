module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Hengrui Zhang, Boao Kong, Engao Zhang, and Kun Yuan, "BROS: Bias-Corrected Randomized
   Subspaces for Memory-Efficient Single-Loop Bilevel Optimization", arXiv:2605.10288 (v2),
   https://arxiv.org/abs/2605.10288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Probability.StochasticApproximation.RandomizedStopping
public import Papers.arxiv_2605_10288.Convergence
public import Papers.arxiv_2605_10288.MomentPreservation

import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Independence.InfinitePi

/-!
# Genuine Multilayer Stochastic BROS Witness: Model, Product Space, and Bounded Trajectory

Constructs the underlying non-degenerate multilayer (`L = 2`, `m = ![4, 5]`, `r = ![2, 3]`,
`n = ![2, 2]`, projection ratio $\omega_P = 2 > 1$) coupled quadratic bilevel problem, infinite
product probability space over `Measure.infinitePi`, natural pre-projector filtration, and
pathwise bounded, $\mathcal F_k$-adapted BROS recursion:

* `witnessModel`: coupled quadratic `BilevelSmoothModel (UpperSpace 2) (MatrixBlockSpace m n)`
  with non-zero coupling, strictly positive initial errors, and finite global infimum $-1 / 2$,
* `WitnessIdx`, `WitnessCoord`, `witnessMeasure`, `witnessFiltration`: infinite product
  probability space indexing the uniform stopping time $R$ and per-iteration Haar projectors,
  Rademacher bi-probes, and five independent Rademacher oracle noises,
* `witnessO`, `witnessP`, `witnessProbe`, `witnessUTildeXFn`, `witnessUTildeYFn`,
  `witnessVTildeFn`, `witnessHTildeFn`, `witnessJTildeFn`, `witnessState`,
  `stronglyMeasurable_witnessState`, `witnessState_bounded`: oracle generators, coupled state
  recursion, adaptedness, and uniform pathwise norm bounds for arbitrary stepsize schedules.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace MeasureTheory ProbabilityTheory Matrix
  Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2605_10288

/-! ### 1. Genuine Multilayer Coupled Quadratic Model (`L = 2`, `ω_P = 2 > 1`) -/

section WitnessModel

/-- Asymmetric two-layer ambient row dimensions $m = (4, 5)$. -/
@[expose] def witnessM : Fin 2 → ℕ := ![4, 5]
/-- Asymmetric two-layer subspace ranks $r = (2, 3)$ with $2 \le r_\ell < m_\ell$. -/
@[expose] def witnessR : Fin 2 → ℕ := ![2, 3]
/-- Two-layer ambient column dimensions $n = (2, 2)$. -/
@[expose] def witnessN : Fin 2 → ℕ := ![2, 2]

theorem witnessR_ge_two : ∀ ℓ : Fin 2, 2 ≤ witnessR ℓ := fun ℓ ↦ by fin_cases ℓ <;> decide
theorem witnessR_le_M : ∀ ℓ : Fin 2, witnessR ℓ ≤ witnessM ℓ := fun ℓ ↦ by fin_cases ℓ <;> decide

theorem witness_maxProjRatio_eq_two : maxProjRatio witnessM witnessR = 2 := by
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun ℓ _ ↦ ?_
    fin_cases ℓ <;> norm_num [witnessM, witnessR]
  · exact (by norm_num [witnessM, witnessR] :
        (2 : ℝ) ≤ (witnessM 0 : ℝ) / (witnessR 0 : ℝ)).trans
      (div_le_maxProjRatio witnessM witnessR 0)

/-- Unit direction $v_0 = (1, 0) \in \mathbb{R}^2$ in the upper space. -/
@[expose] def witnessV0 : UpperSpace 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- Unit matrix block $E_0 \in \mathcal{Y}$ with a single unit entry at layer $0$, entry $(0, 0)$.
-/
@[expose] def witnessE0 : MatrixBlockSpace witnessM witnessN :=
  blockInsert 0 (Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then (1 : ℝ) else 0)

/-- Unit reduced matrix block $\widetilde E_0 \in \mathcal{B}$ with a single unit entry at layer
$0$. -/
@[expose] def witnessSubE0 : MatrixBlockSpace witnessR witnessN :=
  blockInsert 0 (Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then (1 : ℝ) else 0)

theorem norm_witnessV0 : ‖witnessV0‖ = 1 := by
  simp [witnessV0, PiLp.norm_single]

theorem norm_witnessE0 : ‖witnessE0‖ = 1 := by
  have hsq : ‖witnessE0‖ ^ 2 = 1 := by
    rw [witnessE0, norm_blockInsert, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    rw [Finset.sum_eq_single (⟨0, by decide⟩ : Fin (witnessM 0))]
    · rw [Finset.sum_eq_single (⟨0, by decide⟩ : Fin (witnessN 0))]
      · simp
      · intro j _ hj
        have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [hj0]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [hi0]
    · intro h; exact absurd (Finset.mem_univ _) h
  nlinarith [norm_nonneg witnessE0]

theorem norm_witnessSubE0 : ‖witnessSubE0‖ = 1 := by
  have hsq : ‖witnessSubE0‖ ^ 2 = 1 := by
    rw [witnessSubE0, norm_blockInsert, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    rw [Finset.sum_eq_single (⟨0, by decide⟩ : Fin (witnessR 0))]
    · rw [Finset.sum_eq_single (⟨0, by decide⟩ : Fin (witnessN 0))]
      · simp
      · intro j _ hj
        have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [hj0]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [hi0]
    · intro h; exact absurd (Finset.mem_univ _) h
  nlinarith [norm_nonneg witnessSubE0]

/-- Rank-one linear coupling $A : \mathbb{R}^2 \to_L \mathcal{Y}$,
$A u := \langle v_0, u \rangle E_0$. -/
@[expose] def witnessCoupling : UpperSpace 2 →L[ℝ] MatrixBlockSpace witnessM witnessN :=
  (innerSL ℝ witnessV0).smulRight witnessE0

/-- Adjoint coupling $A^* : \mathcal{Y} \to_L \mathbb{R}^2$,
$A^* y := \langle E_0, y \rangle v_0$. -/
@[expose] def witnessCouplingAdj : MatrixBlockSpace witnessM witnessN →L[ℝ] UpperSpace 2 :=
  (innerSL ℝ witnessE0).smulRight witnessV0

@[simp] theorem witnessCoupling_apply (u : UpperSpace 2) :
    witnessCoupling u = ⟪witnessV0, u⟫ • witnessE0 := rfl

@[simp] theorem witnessCouplingAdj_apply (y : MatrixBlockSpace witnessM witnessN) :
    witnessCouplingAdj y = ⟪witnessE0, y⟫ • witnessV0 := rfl

theorem inner_witnessCoupling (u : UpperSpace 2) (y : MatrixBlockSpace witnessM witnessN) :
    ⟪witnessCoupling u, y⟫ = ⟪u, witnessCouplingAdj y⟫ := by
  simp only [witnessCoupling_apply, witnessCouplingAdj_apply, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm witnessV0 u, mul_comm]

theorem norm_witnessCoupling_apply_le (u : UpperSpace 2) : ‖witnessCoupling u‖ ≤ ‖u‖ := by
  rw [witnessCoupling_apply, norm_smul, norm_witnessE0, mul_one, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm witnessV0 u).trans (by rw [norm_witnessV0, one_mul])

theorem norm_witnessCouplingAdj_apply_le (y : MatrixBlockSpace witnessM witnessN) :
    ‖witnessCouplingAdj y‖ ≤ ‖y‖ := by
  rw [witnessCouplingAdj_apply, norm_smul, norm_witnessV0, mul_one, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm witnessE0 y).trans (by rw [norm_witnessE0, one_mul])

/-- Genuine coupled quadratic bilevel model on `UpperSpace 2 × MatrixBlockSpace witnessM witnessN`:
$f(x, \boldsymbol Y) = \frac{1}{2} \|x\|^2 + \langle E_0, \boldsymbol Y \rangle$ and
$g(x, \boldsymbol Y) = \frac{1}{2} \|\boldsymbol Y - A x\|^2$. -/
@[expose] def witnessModel :
    BilevelSmoothModel (UpperSpace 2) (MatrixBlockSpace witnessM witnessN) where
  f p := (1 / 2 : ℝ) * ‖p.1‖ ^ 2 + ⟪witnessE0, p.2⟫
  g p := (1 / 2 : ℝ) * ‖p.2 - witnessCoupling p.1‖ ^ 2
  gradFX x _ := x
  gradFY _ _ := witnessE0
  gradGX x y := witnessCouplingAdj (witnessCoupling x - y)
  gradGY x y := y - witnessCoupling x
  hessGYY _ _ := ContinuousLinearMap.id ℝ _
  hessGYYInv _ _ := ContinuousLinearMap.id ℝ _
  jacGXY _ _ := -witnessCouplingAdj
  jacGYX _ _ := -witnessCoupling
  YStar x := witnessCoupling x
  μ_g := 1
  L_f0 := 2
  L_f1 := 1
  L_g1 := 2
  L_g2 := 1
  μ_g_pos := zero_lt_one
  L_f0_pos := zero_lt_two
  L_f1_pos := zero_lt_one
  L_g1_pos := zero_lt_two
  L_g2_pos := zero_lt_one
  hasFDerivAt_f x y := by
    have h1 : HasFDerivAt
        (fun p : UpperSpace 2 × MatrixBlockSpace witnessM witnessN ↦ (1 / 2 : ℝ) * ‖p.1‖ ^ 2)
        ((innerSL ℝ x).comp
          (ContinuousLinearMap.fst ℝ (UpperSpace 2) (MatrixBlockSpace witnessM witnessN)))
        (x, y) := by
      have hsq := ((ContinuousLinearMap.fst ℝ (UpperSpace 2)
        (MatrixBlockSpace witnessM witnessN)).hasFDerivAt (x := (x, y))).norm_sq
      refine (hsq.const_mul (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
      change (1 / 2 : ℝ) • (2 • ⟪x, p.1⟫) = ⟪x, p.1⟫
      simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]; ring
    have h2 : HasFDerivAt
        (fun p : UpperSpace 2 × MatrixBlockSpace witnessM witnessN ↦ ⟪witnessE0, p.2⟫)
        ((innerSL ℝ witnessE0).comp
          (ContinuousLinearMap.snd ℝ (UpperSpace 2) (MatrixBlockSpace witnessM witnessN)))
        (x, y) :=
      ((innerSL ℝ witnessE0).comp
        (ContinuousLinearMap.snd ℝ (UpperSpace 2) (MatrixBlockSpace witnessM witnessN))).hasFDerivAt
    exact (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  hasFDerivAt_g x y := by
    let D : (UpperSpace 2 × MatrixBlockSpace witnessM witnessN) →L[ℝ]
        MatrixBlockSpace witnessM witnessN :=
      ContinuousLinearMap.snd ℝ (UpperSpace 2) (MatrixBlockSpace witnessM witnessN) -
        witnessCoupling.comp
          (ContinuousLinearMap.fst ℝ (UpperSpace 2) (MatrixBlockSpace witnessM witnessN))
    have hD : HasFDerivAt (fun p : UpperSpace 2 × MatrixBlockSpace witnessM witnessN ↦
        (1 / 2 : ℝ) * ‖D p‖ ^ 2)
        ((innerSL ℝ (y - witnessCoupling x)).comp D) (x, y) := by
      have hsq := (D.hasFDerivAt (x := (x, y))).norm_sq
      refine (hsq.const_mul (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
      change (1 / 2 : ℝ) • (2 • ⟪y - witnessCoupling x, p.2 - witnessCoupling p.1⟫) =
        ⟪y - witnessCoupling x, p.2 - witnessCoupling p.1⟫
      simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]; ring
    refine hD.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    change ⟪y - witnessCoupling x, p.2 - witnessCoupling p.1⟫ =
      ⟪witnessCouplingAdj (witnessCoupling x - y), p.1⟫ + ⟪y - witnessCoupling x, p.2⟫
    have h1 : ⟪y - witnessCoupling x, witnessCoupling p.1⟫ =
        ⟪witnessCouplingAdj (y - witnessCoupling x), p.1⟫ := by
      rw [real_inner_comm (witnessCoupling p.1), inner_witnessCoupling,
        real_inner_comm (witnessCouplingAdj (y - witnessCoupling x))]
    have h2 : witnessCouplingAdj (witnessCoupling x - y) =
        -witnessCouplingAdj (y - witnessCoupling x) := by
      rw [← neg_sub y (witnessCoupling x), map_neg]
    rw [inner_sub_right, h1, h2, inner_neg_left,
      real_inner_comm p.1 (witnessCouplingAdj (y - witnessCoupling x))]
    ring
  hessGYY_selfAdjoint _ _ _ _ := rfl
  inner_jacGYX_eq_inner_jacGXY _ _ u w := by
    change ⟪-(witnessCoupling u), w⟫ = ⟪u, -(witnessCouplingAdj w)⟫
    rw [inner_neg_left, inner_neg_right, inner_witnessCoupling]
  hasFDerivAt_gradGY_joint x y := by
    let D : (UpperSpace 2 × MatrixBlockSpace witnessM witnessN) →L[ℝ]
        MatrixBlockSpace witnessM witnessN :=
      (-witnessCoupling).coprod (ContinuousLinearMap.id ℝ (MatrixBlockSpace witnessM witnessN))
    have hfn : (fun p : UpperSpace 2 × MatrixBlockSpace witnessM witnessN ↦
        p.2 - witnessCoupling p.1) = ⇑D := by
      ext p : 1
      change p.2 - witnessCoupling p.1 = -(witnessCoupling p.1) + p.2
      abel
    rw [hfn]
    exact D.hasFDerivAt
  lipschitz_gradF x₁ x₂ _ _ := by
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, one_pow, one_mul, le_add_iff_nonneg_right, sq_nonneg]
  lipschitz_gradG x₁ x₂ y₁ y₂ := by
    have hsplit : (y₁ - witnessCoupling x₁) - (y₂ - witnessCoupling x₂) =
        (y₁ - y₂) - witnessCoupling (x₁ - x₂) := by rw [map_sub]; abel
    have hsum : ‖(y₁ - y₂) - witnessCoupling (x₁ - x₂)‖ ≤ ‖x₁ - x₂‖ + ‖y₁ - y₂‖ := by
      calc ‖(y₁ - y₂) - witnessCoupling (x₁ - x₂)‖
          ≤ ‖y₁ - y₂‖ + ‖witnessCoupling (x₁ - x₂)‖ := norm_sub_le _ _
        _ ≤ ‖y₁ - y₂‖ + ‖x₁ - x₂‖ := add_le_add le_rfl (norm_witnessCoupling_apply_le _)
        _ = ‖x₁ - x₂‖ + ‖y₁ - y₂‖ := add_comm _ _
    have hGX_eq : witnessCouplingAdj (witnessCoupling x₁ - y₁) -
        witnessCouplingAdj (witnessCoupling x₂ - y₂) =
        witnessCouplingAdj (witnessCoupling (x₁ - x₂) - (y₁ - y₂)) := by
      rw [← map_sub]; congr 1; rw [map_sub]; abel
    have hGX : ‖witnessCouplingAdj (witnessCoupling x₁ - y₁) -
        witnessCouplingAdj (witnessCoupling x₂ - y₂)‖ ≤ ‖x₁ - x₂‖ + ‖y₁ - y₂‖ := by
      rw [hGX_eq]
      refine (norm_witnessCouplingAdj_apply_le _).trans ?_
      exact (norm_sub_le _ _).trans (add_le_add (norm_witnessCoupling_apply_le _) le_rfl)
    have hGY : ‖(y₁ - witnessCoupling x₁) - (y₂ - witnessCoupling x₂)‖ ≤
        ‖x₁ - x₂‖ + ‖y₁ - y₂‖ := by rw [hsplit]; exact hsum
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hGX 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hGY 2
    nlinarith [sq_nonneg (‖x₁ - x₂‖ - ‖y₁ - y₂‖)]
  norm_hessGYY_le _ _ :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun w ↦ by
      change ‖w‖ ≤ 2 * ‖w‖; linarith [norm_nonneg w]
  norm_jacGXY_le _ _ :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun w ↦ by
      change ‖-(witnessCouplingAdj w)‖ ≤ 2 * ‖w‖
      rw [norm_neg]
      exact (norm_witnessCouplingAdj_apply_le w).trans (by linarith [norm_nonneg w])
  lipschitz_hessGYY _ _ _ _ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
      change ‖w - w‖ ≤ _; rw [sub_self, norm_zero]; positivity
  lipschitz_jacGXY _ _ _ _ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
      change ‖-(witnessCouplingAdj w) - -(witnessCouplingAdj w)‖ ≤ _
      rw [sub_self, norm_zero]; positivity
  gradGY_YStar x := sub_self (witnessCoupling x)
  norm_gradFY_YStar_le _ := by rw [norm_witnessE0]; norm_num
  strongConvex_g x y₁ y₂ := by
    have hsplit : y₂ - witnessCoupling x = (y₁ - witnessCoupling x) + (y₂ - y₁) := by abel
    rw [hsplit, norm_add_sq_real]; linarith
  hessGYY_coercive _ _ _ := by simp
  hessGYY_hessGYYInv _ _ _ := rfl
  hessGYYInv_hessGYY _ _ _ := rfl

theorem witnessModel_f (p : UpperSpace 2 × MatrixBlockSpace witnessM witnessN) :
    witnessModel.f p = (1 / 2 : ℝ) * ‖p.1‖ ^ 2 + ⟪witnessE0, p.2⟫ := rfl

theorem witnessModel_g (p : UpperSpace 2 × MatrixBlockSpace witnessM witnessN) :
    witnessModel.g p = (1 / 2 : ℝ) * ‖p.2 - witnessCoupling p.1‖ ^ 2 := rfl

theorem witnessModel_gradFX (x : UpperSpace 2) (y : MatrixBlockSpace witnessM witnessN) :
    witnessModel.gradFX x y = x := rfl

theorem witnessModel_gradFY (x : UpperSpace 2) (y : MatrixBlockSpace witnessM witnessN) :
    witnessModel.gradFY x y = witnessE0 := rfl

theorem witnessModel_gradGX (x : UpperSpace 2) (y : MatrixBlockSpace witnessM witnessN) :
    witnessModel.gradGX x y = witnessCouplingAdj (witnessCoupling x - y) := rfl

theorem witnessModel_gradGY (x : UpperSpace 2) (y : MatrixBlockSpace witnessM witnessN) :
    witnessModel.gradGY x y = y - witnessCoupling x := rfl

theorem witnessModel_hessGYY (x : UpperSpace 2) (y : MatrixBlockSpace witnessM witnessN) :
    witnessModel.hessGYY x y = ContinuousLinearMap.id ℝ _ := rfl

theorem witnessModel_jacGXY (x : UpperSpace 2) (y : MatrixBlockSpace witnessM witnessN) :
    witnessModel.jacGXY x y = -witnessCouplingAdj := rfl

theorem witnessModel_μ_g : witnessModel.μ_g = 1 := rfl
theorem witnessModel_L_f0 : witnessModel.L_f0 = 2 := rfl
theorem witnessModel_L_f1 : witnessModel.L_f1 = 1 := rfl
theorem witnessModel_L_g1 : witnessModel.L_g1 = 2 := rfl
theorem witnessModel_L_g2 : witnessModel.L_g2 = 1 := rfl

@[simp] theorem witnessModel_YStar (x : UpperSpace 2) :
    witnessModel.YStar x = witnessCoupling x := rfl

@[simp] theorem witnessModel_ZStar (x : UpperSpace 2) :
    witnessModel.ZStar x = witnessE0 := by rw [BilevelSmoothModel.ZStar_def]; rfl

@[simp] theorem witnessModel_hypergrad (x : UpperSpace 2) :
    witnessModel.hypergrad x = x + witnessV0 := by
  rw [BilevelSmoothModel.hypergrad_def, witnessModel_ZStar]
  change x - (-witnessCouplingAdj witnessE0) = x + witnessV0
  rw [sub_neg_eq_add, witnessCouplingAdj_apply, real_inner_self_eq_norm_sq, norm_witnessE0,
    one_pow, one_smul]

theorem witnessModel_bilevelObj_lowerBound (x : UpperSpace 2) :
    -(1 / 2 : ℝ) ≤ witnessModel.bilevelObj x := by
  rw [BilevelSmoothModel.bilevelObj_def]
  have hid : ⟪witnessE0, witnessCoupling x⟫ = ⟪witnessV0, x⟫ := by
    rw [real_inner_comm, inner_witnessCoupling, witnessCouplingAdj_apply,
      real_inner_self_eq_norm_sq, norm_witnessE0, one_pow, one_smul, real_inner_comm]
  have habs : |⟪witnessV0, x⟫| ≤ ‖x‖ :=
    (abs_real_inner_le_norm witnessV0 x).trans (by rw [norm_witnessV0, one_mul])
  have hcs : -‖x‖ ≤ ⟪witnessV0, x⟫ := by linarith [neg_abs_le ⟪witnessV0, x⟫]
  change -(1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪witnessE0, witnessCoupling x⟫
  rw [hid]
  nlinarith [sq_nonneg (‖x‖ - 1)]

end WitnessModel

/-! ### 2. Infinite Product Probability Space and Natural Filtration -/

section WitnessProbSpace

/-- Index type for independent random variables: `.stop` holds the uniform stopping index $R$,
`.proj k` holds step-$k$ Haar projectors, `.probe k` holds step-$k$ Rademacher bi-probes, and
`.noise k i` holds the five step-$k$ stochastic oracle Rademacher signs
($i \in \mathrm{Fin}\,5$). -/
inductive WitnessIdx : Type
  | stop
  | proj (k : ℕ)
  | probe (k : ℕ)
  | noise (k : ℕ) (i : Fin 5)
  deriving DecidableEq

/-- Coordinate type family over `WitnessIdx`. -/
@[expose] def WitnessCoord (K : ℕ) : WitnessIdx → Type
  | .stop => Fin K
  | .proj _ => ∀ ℓ : Fin 2, Matrix.orthogonalGroup (Fin (witnessM ℓ)) ℝ
  | .probe _ => LayerBiProbe witnessR witnessN
  | .noise _ _ => Bool

@[instance_reducible] instance instMeasurableSpaceWitnessCoord (K : ℕ) :
    ∀ i : WitnessIdx, MeasurableSpace (WitnessCoord K i)
  | .stop => (inferInstance : MeasurableSpace (Fin K))
  | .proj _ => MeasurableSpace.pi
  | .probe _ => MeasurableSpace.pi
  | .noise _ _ => (inferInstance : MeasurableSpace Bool)

/-- Coordinate probability measure family on `WitnessCoord K`. -/
def witnessCoordMeasure (K : ℕ) (hK : 1 ≤ K) : ∀ i : WitnessIdx, Measure (WitnessCoord K i)
  | .stop => uniformFinMeasure K hK
  | .proj _ => haarLayerMeasure witnessM
  | .probe _ => layerBiProbeMeasure witnessR witnessN
  | .noise _ _ => boolUniformMeasure

theorem witnessCoordMeasure_stop (K : ℕ) (hK : 1 ≤ K) :
    witnessCoordMeasure K hK .stop = uniformFinMeasure K hK := by rfl

theorem witnessCoordMeasure_proj (K : ℕ) (hK : 1 ≤ K) (k : ℕ) :
    witnessCoordMeasure K hK (.proj k) = haarLayerMeasure witnessM := by rfl

theorem witnessCoordMeasure_probe (K : ℕ) (hK : 1 ≤ K) (k : ℕ) :
    witnessCoordMeasure K hK (.probe k) = layerBiProbeMeasure witnessR witnessN := by rfl

theorem witnessCoordMeasure_noise (K : ℕ) (hK : 1 ≤ K) (k : ℕ) (c : Fin 5) :
    witnessCoordMeasure K hK (.noise k c) = boolUniformMeasure := by rfl

instance instIsProbabilityMeasureWitnessCoordMeasure (K : ℕ) (hK : 1 ≤ K) :
    ∀ i : WitnessIdx, IsProbabilityMeasure (witnessCoordMeasure K hK i)
  | .stop => instIsProbabilityMeasureUniformFinMeasure K hK
  | .proj _ => instIsProbabilityMeasureHaarLayerMeasure witnessM
  | .probe _ => instIsProbabilityMeasureLayerBiProbeMeasure witnessR witnessN
  | .noise _ _ => instIsProbabilityMeasureBoolUniformMeasure

/-- Sample space of infinite i.i.d. BROS execution trajectories together with stopping time $R$. -/
abbrev WitnessΩ (K : ℕ) : Type := ∀ i : WitnessIdx, WitnessCoord K i

/-- Infinite product probability measure $\mathbb{P} = \bigotimes_{i} \mu_i$ on `WitnessΩ K`. -/
def witnessMeasure (K : ℕ) (hK : 1 ≤ K) : Measure (WitnessΩ K) :=
  Measure.infinitePi (witnessCoordMeasure K hK)

theorem witnessMeasure_def (K : ℕ) (hK : 1 ≤ K) :
    witnessMeasure K hK = Measure.infinitePi (witnessCoordMeasure K hK) := by rfl

instance instIsProbabilityMeasureWitnessMeasure (K : ℕ) (hK : 1 ≤ K) :
    IsProbabilityMeasure (witnessMeasure K hK) := by
  rw [witnessMeasure_def]; infer_instance

/-- Coordinate subset generated by iterations strictly prior to step $k$. -/
@[expose] def witnessStepSet (k : ℕ) : Set WitnessIdx :=
  {i | ∃ j < k, i = .proj j ∨ i = .probe j ∨ ∃ c : Fin 5, i = .noise j c}

/-- Coordinate subset generated by iterations $< k$ together with step-$k$ Haar projectors. -/
@[expose] def witnessStepPlusSet (k : ℕ) : Set WitnessIdx :=
  witnessStepSet k ∪ {.proj k}

theorem witnessStepSet_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    witnessStepSet k₁ ⊆ witnessStepSet k₂ := fun _ ⟨j, hj, h⟩ ↦
  ⟨j, lt_of_lt_of_le hj hk, h⟩

theorem mem_witnessStepSet_proj_succ (k : ℕ) : WitnessIdx.proj k ∈ witnessStepSet (k + 1) :=
  ⟨k, Nat.lt_succ_self k, Or.inl rfl⟩

theorem mem_witnessStepSet_probe_succ (k : ℕ) : WitnessIdx.probe k ∈ witnessStepSet (k + 1) :=
  ⟨k, Nat.lt_succ_self k, Or.inr (Or.inl rfl)⟩

theorem mem_witnessStepSet_noise_succ (k : ℕ) (c : Fin 5) :
    WitnessIdx.noise k c ∈ witnessStepSet (k + 1) :=
  ⟨k, Nat.lt_succ_self k, Or.inr (Or.inr ⟨c, rfl⟩)⟩

/-- Natural pre-projector filtration $\mathcal{F}_k := \sigma(\{\mathrm{step}\, j < k\})$. -/
@[expose] def witnessFiltration (K : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (WitnessΩ K)) where
  seq k := MeasurableSpace.comap (fun ω : WitnessΩ K ↦ (witnessStepSet k).domRestrict ω)
    inferInstance
  mono' k₁ k₂ hk := by
    let π : (∀ i : witnessStepSet k₂, WitnessCoord K i.1) →
        (∀ i : witnessStepSet k₁, WitnessCoord K i.1) :=
      fun f i ↦ f ⟨i.1, witnessStepSet_mono hk i.2⟩
    have hπ : Measurable π := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
    have hcomp : (fun ω : WitnessΩ K ↦ (witnessStepSet k₁).domRestrict ω) =
        π ∘ (fun ω : WitnessΩ K ↦ (witnessStepSet k₂).domRestrict ω) := rfl
    dsimp only
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hπ.comap_le
  le' k := by
    have hm : Measurable (fun ω : WitnessΩ K ↦ (witnessStepSet k).domRestrict ω) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    exact hm.comap_le

/-- Single-coordinate $\sigma$-algebra is dominated by restriction to any set $S$ containing $i$. -/
theorem comap_coord_le_domRestrict {K : ℕ} {S : Set WitnessIdx} {i : WitnessIdx}
    (hi : i ∈ S) :
    MeasurableSpace.comap (fun ω : WitnessΩ K ↦ ω i) inferInstance ≤
      MeasurableSpace.comap (fun ω : WitnessΩ K ↦ S.domRestrict ω) inferInstance := by
  let π : (∀ j : S, WitnessCoord K j.1) → WitnessCoord K i := fun f ↦ f ⟨i, hi⟩
  have hπ : Measurable π := measurable_pi_apply (⟨i, hi⟩ : S)
  have hcomp : (fun ω : WitnessΩ K ↦ ω i) = π ∘ fun ω : WitnessΩ K ↦ S.domRestrict ω := rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hπ.comap_le

/-- Restriction $\sigma$-algebra monotonicity for subsets $S \subseteq T$. -/
theorem domRestrict_subset_le {K : ℕ} {S T : Set WitnessIdx} (hST : S ⊆ T) :
    MeasurableSpace.comap (fun ω : WitnessΩ K ↦ S.domRestrict ω) inferInstance ≤
      MeasurableSpace.comap (fun ω : WitnessΩ K ↦ T.domRestrict ω) inferInstance := by
  let π : (∀ j : T, WitnessCoord K j.1) → ∀ j : S, WitnessCoord K j.1 :=
    fun f j ↦ f ⟨j.1, hST j.2⟩
  have hπ : Measurable π := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _
  have hcomp : (fun ω : WitnessΩ K ↦ S.domRestrict ω) =
      π ∘ fun ω : WitnessΩ K ↦ T.domRestrict ω := rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hπ.comap_le

/-- Embedding $\mathcal{F}_k \le \sigma(S.\mathrm{domRestrict})$ whenever
`witnessStepSet k ⊆ S`. -/
theorem filtration_le_domRestrict_subset {K k : ℕ} {S : Set WitnessIdx}
    (hS : witnessStepSet k ⊆ S) :
    witnessFiltration K k ≤
      MeasurableSpace.comap (fun ω : WitnessΩ K ↦ S.domRestrict ω) inferInstance :=
  domRestrict_subset_le hS

/-- Independence of disjoint coordinate restrictions under `witnessMeasure K hK`. -/
theorem indep_domRestrict_witnessMeasure (K : ℕ) (hK : 1 ≤ K) {S T : Set WitnessIdx}
    (hST : Disjoint S T) :
    Indep (MeasurableSpace.comap (fun ω : WitnessΩ K ↦ S.domRestrict ω) inferInstance)
      (MeasurableSpace.comap (fun ω : WitnessΩ K ↦ T.domRestrict ω) inferInstance)
      (witnessMeasure K hK) := by
  rw [witnessMeasure_def, ← IndepFun_iff_Indep]
  exact TauCeti.Probability.indepFun_domRestrict_infinitePi (witnessCoordMeasure K hK) hST

/-- Independence of $\mathcal{F}_k$ from any disjoint coordinate restriction under
`witnessMeasure K hK`. -/
theorem indep_witnessStepSet (K : ℕ) (hK : 1 ≤ K) (k : ℕ) {T : Set WitnessIdx}
    (hdisj : Disjoint (witnessStepSet k) T) :
    Indep (witnessFiltration K k)
      (MeasurableSpace.comap (fun ω : WitnessΩ K ↦ T.domRestrict ω) inferInstance)
      (witnessMeasure K hK) :=
  indep_domRestrict_witnessMeasure K hK hdisj

/-- Independence of $\mathcal{F}_k^+$ from any coordinate restriction disjoint from
`witnessStepPlusSet k`. -/
theorem indep_witnessStepPlusSet (K : ℕ) (hK : 1 ≤ K) (k : ℕ) {T : Set WitnessIdx}
    (hdisj : Disjoint (witnessStepPlusSet k) T) :
    Indep (brosFPlus (witnessFiltration K) (fun j ω ↦ ω (.proj j)) k)
      (MeasurableSpace.comap (fun ω : WitnessΩ K ↦ T.domRestrict ω) inferInstance)
      (witnessMeasure K hK) := by
  have hF_le : witnessFiltration K k ≤
      MeasurableSpace.comap (fun ω : WitnessΩ K ↦ (witnessStepPlusSet k).domRestrict ω)
        inferInstance := filtration_le_domRestrict_subset Set.subset_union_left
  have hO_le : MeasurableSpace.comap (fun ω : WitnessΩ K ↦ ω (.proj k)) inferInstance ≤
      MeasurableSpace.comap (fun ω : WitnessΩ K ↦ (witnessStepPlusSet k).domRestrict ω)
        inferInstance := comap_coord_le_domRestrict (Or.inr rfl)
  exact indep_of_indep_of_le_left (indep_domRestrict_witnessMeasure K hK hdisj) (sup_le hF_le hO_le)

end WitnessProbSpace

/-! ### 3. Stochastic Oracles, Coupled Recursion, and `BrosExecution` Construction -/

section WitnessConstruction

open scoped Papers.arxiv_2605_10288

/-- Deterministic noise vector for the upper gradient oracle $\tilde U_x^{k+1}$. -/
def witnessUf1 : UpperSpace 2 := (1 / 2 : ℝ) • witnessV0
/-- Deterministic noise vector for the lower-level $f$-gradient oracle
$\tilde{\boldsymbol U}_Y^{k+1}$. -/
def witnessUf2 : MatrixBlockSpace witnessR witnessN := (1 / 2 : ℝ) • witnessSubE0
/-- Deterministic noise vector for the lower-level $g$-gradient oracle
$\tilde{\boldsymbol V}^{k+1}$. -/
def witnessUg1 : MatrixBlockSpace witnessR witnessN := witnessUf2
/-- Deterministic noise operator for the projected mixed-Jacobian oracle
$\tilde{\mathcal J}^{k+1}$. -/
def witnessJNoiseOp : MatrixBlockSpace witnessR witnessN →L[ℝ] UpperSpace 2 :=
  (1 / 2 : ℝ) • ((innerSL ℝ witnessSubE0).smulRight witnessV0)

theorem witnessUf1_def : witnessUf1 = (1 / 2 : ℝ) • witnessV0 := by rfl
theorem witnessUf2_def : witnessUf2 = (1 / 2 : ℝ) • witnessSubE0 := by rfl
theorem witnessUg1_def : witnessUg1 = witnessUf2 := by rfl
theorem witnessJNoiseOp_def :
    witnessJNoiseOp = (1 / 2 : ℝ) • ((innerSL ℝ witnessSubE0).smulRight witnessV0) := by rfl

theorem witnessJNoiseOp_apply (w : MatrixBlockSpace witnessR witnessN) :
    witnessJNoiseOp w = ((1 / 2 : ℝ) * ⟪witnessSubE0, w⟫) • witnessV0 := by
  change (1 / 2 : ℝ) • (⟪witnessSubE0, w⟫ • witnessV0) = _
  rw [smul_smul]

/-- Euclidean norm of `witnessUf1` equals $1 / 2$. -/
theorem norm_witnessUf1 : ‖witnessUf1‖ = 1 / 2 := by
  rw [witnessUf1_def, norm_smul, Real.norm_of_nonneg (by positivity), norm_witnessV0, mul_one]

/-- Frobenius norm of `witnessUf2` equals $1 / 2$. -/
theorem norm_witnessUf2 : ‖witnessUf2‖ = 1 / 2 := by
  rw [witnessUf2_def, norm_smul, Real.norm_of_nonneg (by positivity), norm_witnessSubE0, mul_one]

/-- Frobenius norm of `witnessUg1` equals $1 / 2$. -/
theorem norm_witnessUg1 : ‖witnessUg1‖ = 1 / 2 := norm_witnessUf2

/-- Operator bound $\| \mathrm{witnessJNoiseOp}[w] \| \le \frac{1}{2} \|w\|$. -/
theorem norm_witnessJNoiseOp_apply_le (w : MatrixBlockSpace witnessR witnessN) :
    ‖witnessJNoiseOp w‖ ≤ (1 / 2 : ℝ) * ‖w‖ := by
  rw [witnessJNoiseOp_apply, norm_smul, Real.norm_eq_abs, norm_witnessV0, mul_one,
    abs_mul, abs_of_nonneg (by positivity)]
  have hcs := (abs_real_inner_le_norm witnessSubE0 w).trans (by rw [norm_witnessSubE0, one_mul])
  linarith

/-- Deterministic step-`k` Haar-orthogonal projector matrix tuple. -/
def witnessO {K : ℕ} (k : ℕ) (ω : WitnessΩ K) :
    ∀ ℓ : Fin 2, Matrix.orthogonalGroup (Fin (witnessM ℓ)) ℝ := ω (.proj k)

theorem witnessO_def {K : ℕ} (k : ℕ) (ω : WitnessΩ K) :
    witnessO k ω = ω (.proj k) := by rfl

/-- Step-$k$ scaled Haar layer projector $\boldsymbol P^k$. -/
def witnessP {K : ℕ} (k : ℕ) (ω : WitnessΩ K) : LayerProjector witnessM witnessR :=
  scaledHaarLayerProj witnessR_le_M (witnessO k ω)

theorem witnessP_def {K : ℕ} (k : ℕ) (ω : WitnessΩ K) :
    witnessP k ω = scaledHaarLayerProj witnessR_le_M (witnessO k ω) := by rfl

/-- Step-$k$ Rademacher bi-probe realization. -/
def witnessProbe {K : ℕ} (k : ℕ) (ω : WitnessΩ K) :
    LayerBiProbe witnessR witnessN := ω (.probe k)

theorem witnessProbe_def {K : ℕ} (k : ℕ) (ω : WitnessΩ K) :
    witnessProbe k ω = ω (.probe k) := by rfl

/-- Step-$k$ stochastic oracle Rademacher sign coordinate $c \in \mathrm{Fin}\, 5$. -/
def witnessNoise {K : ℕ} (k : ℕ) (c : Fin 5) (ω : WitnessΩ K) : Bool :=
  ω (.noise k c)

theorem witnessNoise_def {K : ℕ} (k : ℕ) (c : Fin 5) (ω : WitnessΩ K) :
    witnessNoise k c ω = ω (.noise k c) := by rfl

/-- Witness upper-gradient stochastic oracle map $\tilde U_x(x, b)$. -/
def witnessUTildeXFn (x : UpperSpace 2) (b : Bool) : UpperSpace 2 :=
  x + rademacherSign b • witnessUf1

theorem witnessUTildeXFn_def (x : UpperSpace 2) (b : Bool) :
    witnessUTildeXFn x b = x + rademacherSign b • witnessUf1 := by rfl

/-- Witness lower-$f$ projected stochastic oracle map
$\tilde{\boldsymbol U}_Y(\boldsymbol P, b)$. -/
def witnessUTildeYFn (P : LayerProjector witnessM witnessR) (b : Bool) :
    MatrixBlockSpace witnessR witnessN :=
  projCompress P witnessE0 + rademacherSign b • witnessUf2

theorem witnessUTildeYFn_def (P : LayerProjector witnessM witnessR) (b : Bool) :
    witnessUTildeYFn P b = projCompress P witnessE0 + rademacherSign b • witnessUf2 := by rfl

/-- Witness lower-$g$ projected stochastic oracle map
$\tilde{\boldsymbol V}(\boldsymbol P, x, \boldsymbol Y, b)$. -/
def witnessVTildeFn (P : LayerProjector witnessM witnessR) (x : UpperSpace 2)
    (y : MatrixBlockSpace witnessM witnessN) (b : Bool) : MatrixBlockSpace witnessR witnessN :=
  projCompress P (y - witnessCoupling x) + rademacherSign b • witnessUg1

theorem witnessVTildeFn_def (P : LayerProjector witnessM witnessR) (x : UpperSpace 2)
    (y : MatrixBlockSpace witnessM witnessN) (b : Bool) :
    witnessVTildeFn P x y b =
      projCompress P (y - witnessCoupling x) + rademacherSign b • witnessUg1 := by rfl

/-- Witness projected stochastic HVP operator $\tilde{\mathcal H}(\boldsymbol P, b)$. -/
def witnessHTildeFn (P : LayerProjector witnessM witnessR) (b : Bool) :
    MatrixBlockSpace witnessR witnessN →L[ℝ] MatrixBlockSpace witnessR witnessN :=
  detProjHess P (ContinuousLinearMap.id ℝ _) +
    (rademacherSign b * (1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ _

theorem witnessHTildeFn_def (P : LayerProjector witnessM witnessR) (b : Bool) :
    witnessHTildeFn P b = detProjHess P (ContinuousLinearMap.id ℝ _) +
      (rademacherSign b * (1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ _ := by rfl

theorem witnessHTildeFn_apply (P : LayerProjector witnessM witnessR) (b : Bool)
    (w : MatrixBlockSpace witnessR witnessN) :
    witnessHTildeFn P b w =
      detProjHess P (ContinuousLinearMap.id ℝ _) w + (rademacherSign b * (1 / 2 : ℝ)) • w := by rfl

/-- Witness projected stochastic JVP operator $\tilde{\mathcal J}(\boldsymbol P, b)$. -/
def witnessJTildeFn (P : LayerProjector witnessM witnessR) (b : Bool) :
    MatrixBlockSpace witnessR witnessN →L[ℝ] UpperSpace 2 :=
  (-witnessCouplingAdj).comp (projLift P) + rademacherSign b • witnessJNoiseOp

theorem witnessJTildeFn_def (P : LayerProjector witnessM witnessR) (b : Bool) :
    witnessJTildeFn P b =
      (-witnessCouplingAdj).comp (projLift P) + rademacherSign b • witnessJNoiseOp := by rfl

theorem witnessJTildeFn_apply (P : LayerProjector witnessM witnessR) (b : Bool)
    (w : MatrixBlockSpace witnessR witnessN) :
    witnessJTildeFn P b w =
      (-witnessCouplingAdj) (projLift P w) + rademacherSign b • witnessJNoiseOp w := by rfl

/-- Recursive trajectory `(x^k, Y^k, Z^k, h^k)` driven by step-$k$ projectors, probes, and
zero-mean Rademacher oracle noises. -/
def witnessState {K : ℕ} (α β γ θ : ℕ → ℝ) :
    ℕ → WitnessΩ K →
      UpperSpace 2 × MatrixBlockSpace witnessM witnessN ×
        MatrixBlockSpace witnessM witnessN × UpperSpace 2
  | 0 => fun _ ↦ (witnessV0, 0, 0, 0)
  | k + 1 => fun ω ↦
      let st := witnessState α β γ θ k ω
      let P := witnessP k ω
      let pr := witnessProbe k ω
      let utx := witnessUTildeXFn st.1 (ω (.noise k 0))
      let uty := witnessUTildeYFn P (ω (.noise k 1))
      let vt := witnessVTildeFn P st.1 st.2.1 (ω (.noise k 2))
      let ht := witnessHTildeFn P (ω (.noise k 3))
      let jt := witnessJTildeFn P (ω (.noise k 4))
      (stepX st.1 st.2.2.2 (α k),
       stepY st.2.1 (liftedDirV P vt) (β k),
       stepZ st.2.2.1
         (liftedDirS P st.2.2.1 uty ht (layerProbeU pr) (layerProbeXi pr)) (γ k),
       stepH st.2.2.2 (liftedDirW P st.2.2.1 utx jt) (θ k))

theorem witnessState_zero {K : ℕ} (α β γ θ : ℕ → ℝ) (ω : WitnessΩ K) :
    witnessState α β γ θ 0 ω = (witnessV0, 0, 0, 0) := by rfl

theorem witnessState_succ {K : ℕ} (α β γ θ : ℕ → ℝ) (k : ℕ) (ω : WitnessΩ K) :
    witnessState α β γ θ (k + 1) ω =
      (stepX (witnessState α β γ θ k ω).1 (witnessState α β γ θ k ω).2.2.2 (α k),
       stepY (witnessState α β γ θ k ω).2.1
         (liftedDirV (witnessP k ω)
           (witnessVTildeFn (witnessP k ω) (witnessState α β γ θ k ω).1
             (witnessState α β γ θ k ω).2.1 (witnessNoise k 2 ω))) (β k),
       stepZ (witnessState α β γ θ k ω).2.2.1
         (liftedDirS (witnessP k ω) (witnessState α β γ θ k ω).2.2.1
           (witnessUTildeYFn (witnessP k ω) (witnessNoise k 1 ω))
           (witnessHTildeFn (witnessP k ω) (witnessNoise k 3 ω))
           (layerProbeU (witnessProbe k ω)) (layerProbeXi (witnessProbe k ω))) (γ k),
       stepH (witnessState α β γ θ k ω).2.2.2
         (liftedDirW (witnessP k ω) (witnessState α β γ θ k ω).2.2.1
           (witnessUTildeXFn (witnessState α β γ θ k ω).1 (witnessNoise k 0 ω))
           (witnessJTildeFn (witnessP k ω) (witnessNoise k 4 ω))) (θ k)) := by rfl

/-- Continuity of the scaled Haar projector map `O ↦ scaledHaarLayerProj witnessR_le_M O`. -/
theorem continuous_witnessP :
    Continuous fun O : (∀ ℓ : Fin 2, Matrix.orthogonalGroup (Fin (witnessM ℓ)) ℝ) ↦
      scaledHaarLayerProj witnessR_le_M O :=
  continuous_scaledHaarLayerProj witnessR_le_M

/-- Joint continuity of `(P, w) ↦ projLift P w`. -/
theorem continuous_projLift_w {L : ℕ} {m r n : Fin L → ℕ} :
    Continuous fun q : LayerProjector m r × MatrixBlockSpace r n ↦ projLift q.1 q.2 :=
  (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun ℓ ↦ ((continuous_apply ℓ).comp continuous_fst).matrix_mul
      ((PiLp.continuous_apply 2 _ ℓ).comp continuous_snd)

/-- Joint continuity of `(P, u) ↦ projCompress P u`. -/
theorem continuous_projCompress_w {L : ℕ} {m r n : Fin L → ℕ} :
    Continuous fun q : LayerProjector m r × MatrixBlockSpace m n ↦ projCompress q.1 q.2 :=
  (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun ℓ ↦ ((continuous_apply ℓ).comp continuous_fst).matrix_transpose.matrix_mul
      ((PiLp.continuous_apply 2 _ ℓ).comp continuous_snd)

private lemma multilayerCorrHVP_smul_op {L : ℕ} {m r n : Fin L → ℕ}
    (P : LayerProjector m r) (Z : MatrixBlockSpace m n) (c : ℝ)
    (H : MatrixBlockSpace r n → MatrixBlockSpace r n)
    (u : ∀ ℓ, Fin (n ℓ) → ℝ) (ξ : ∀ ℓ, Fin (r ℓ) → ℝ) :
    multilayerCorrHVP P Z (fun w ↦ c • H w) u ξ = c • multilayerCorrHVP P Z H u ξ := by
  apply PiLp.ext; intro ℓ
  simp only [multilayerCorrHVP_apply, diagCorrHVPBlock_def, maskedLiftedHVP_def, PiLp.smul_apply,
    Matrix.mul_smul, corrTermBSharp_smul, corrTermC_smul, smul_add, smul_sub, smul_comm c,
    Finset.smul_sum]

private lemma multilayerCorrHVP_add_op {L : ℕ} {m r n : Fin L → ℕ}
    (P : LayerProjector m r) (Z : MatrixBlockSpace m n)
    (H₁ H₂ : MatrixBlockSpace r n → MatrixBlockSpace r n)
    (u : ∀ ℓ, Fin (n ℓ) → ℝ) (ξ : ∀ ℓ, Fin (r ℓ) → ℝ) :
    multilayerCorrHVP P Z (fun w ↦ H₁ w + H₂ w) u ξ =
      multilayerCorrHVP P Z H₁ u ξ + multilayerCorrHVP P Z H₂ u ξ := by
  apply PiLp.ext; intro ℓ
  simp only [multilayerCorrHVP_apply, diagCorrHVPBlock_def, maskedLiftedHVP_def, PiLp.add_apply,
    Matrix.mul_add, corrTermBSharp_add, corrTermC_add, smul_add, Finset.sum_add_distrib]
  abel

private lemma continuous_corrTermBSharp_w {m₀ r₀ n₀ : ℕ} (u : Fin n₀ → ℝ) (ξ : Fin r₀ → ℝ) :
    Continuous fun q : (Matrix (Fin m₀) (Fin r₀) ℝ × Matrix (Fin m₀) (Fin n₀) ℝ) ×
        Matrix (Fin r₀) (Fin n₀) ℝ ↦ corrTermBSharp q.1.1 q.1.2 q.2 u ξ := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [corrTermBSharp_def, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply]
  fun_prop

private lemma continuous_corrTermC_w {m₀ r₀ n₀ : ℕ} (u : Fin n₀ → ℝ) (ξ : Fin r₀ → ℝ) :
    Continuous fun q : Matrix (Fin m₀) (Fin n₀) ℝ × Matrix (Fin r₀) (Fin n₀) ℝ ↦
      corrTermC q.1 q.2 u ξ := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [corrTermC_def, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  fun_prop

private lemma continuous_multilayerCorrHVP_op_w {L : ℕ} {m r n : Fin L → ℕ}
    (H : LayerProjector m r → MatrixBlockSpace r n → MatrixBlockSpace r n)
    (hH : Continuous fun q : LayerProjector m r × MatrixBlockSpace r n ↦ H q.1 q.2)
    (pr0 : LayerBiProbe r n) :
    Continuous fun a : LayerProjector m r × MatrixBlockSpace m n ↦
      multilayerCorrHVP a.1 a.2 (H a.1) (layerProbeU pr0) (layerProbeXi pr0) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ℓ ↦ ?_)
  have hP : ∀ j : Fin L, Continuous fun a : LayerProjector m r × MatrixBlockSpace m n ↦ a.1 j :=
    fun j ↦ (continuous_apply j).comp continuous_fst
  have hZ : ∀ j : Fin L, Continuous fun a : LayerProjector m r × MatrixBlockSpace m n ↦ a.2 j :=
    fun j ↦ (blockExtract j).continuous.comp continuous_snd
  have hmask : ∀ t j : Fin L,
      Continuous fun a : LayerProjector m r × MatrixBlockSpace m n ↦
        maskedLiftedHVP a.1 a.2 (H a.1) t j := fun t j ↦ by
    have hWt : Continuous fun a : LayerProjector m r × MatrixBlockSpace m n ↦
        blockInsert t ((a.1 t)ᵀ * a.2 t) :=
      (blockInsert t).continuous.comp ((hP t).matrix_transpose.matrix_mul (hZ t))
    have hHWt : Continuous fun a : LayerProjector m r × MatrixBlockSpace m n ↦
        (H a.1 (blockInsert t ((a.1 t)ᵀ * a.2 t))) j :=
      (blockExtract j).continuous.comp (hH.comp (continuous_fst.prodMk hWt))
    exact (hP j).matrix_mul hHWt
  have hM : Continuous fun a : LayerProjector m r × MatrixBlockSpace m n ↦
      (H a.1 (globalProbeBlock (layerProbeU pr0) (layerProbeXi pr0))) ℓ :=
    (blockExtract ℓ).continuous.comp (hH.comp (continuous_fst.prodMk continuous_const))
  have hB := (continuous_corrTermBSharp_w (layerProbeU pr0 ℓ) (layerProbeXi pr0 ℓ)).comp
    (((hP ℓ).prodMk (hZ ℓ)).prodMk hM)
  have hC := (continuous_corrTermC_w (layerProbeU pr0 ℓ) (layerProbeXi pr0 ℓ)).comp
    ((hZ ℓ).prodMk hM)
  have hdiag : Continuous fun a : LayerProjector m r × MatrixBlockSpace m n ↦
      diagCorrHVPBlock a.1 a.2 (H a.1) (layerProbeU pr0) (layerProbeXi pr0) ℓ := by
    simp only [diagCorrHVPBlock_def]
    exact (((hmask ℓ ℓ).const_smul (corrCoeffA (m ℓ) (r ℓ))).sub
      (hB.const_smul (corrCoeffB (m ℓ) (r ℓ)))).sub
      (hC.const_smul (corrCoeffC (m ℓ) (r ℓ)))
  have hoff : Continuous fun a : LayerProjector m r × MatrixBlockSpace m n ↦
      ∑ t ∈ Finset.univ.erase ℓ, maskedLiftedHVP a.1 a.2 (H a.1) t ℓ :=
    continuous_finsetSum _ fun t _ ↦ hmask t ℓ
  exact hdiag.add hoff

private lemma continuous_multilayerCorrHVP_of_probe {L : ℕ} {m r n : Fin L → ℕ}
    (H : LayerProjector m r → MatrixBlockSpace r n → MatrixBlockSpace r n)
    (hH : Continuous fun q : LayerProjector m r × MatrixBlockSpace r n ↦ H q.1 q.2) :
    Continuous fun q : (LayerProjector m r × MatrixBlockSpace m n) × LayerBiProbe r n ↦
      multilayerCorrHVP q.1.1 q.1.2 (H q.1.1) (layerProbeU q.2) (layerProbeXi q.2) := by
  rw [continuous_def]; intro s hs
  let Q := (LayerProjector m r × MatrixBlockSpace m n) × LayerBiProbe r n
  let Φ : LayerBiProbe r n → LayerProjector m r × MatrixBlockSpace m n → MatrixBlockSpace m n :=
    fun pr0 a ↦ multilayerCorrHVP a.1 a.2 (H a.1) (layerProbeU pr0) (layerProbeXi pr0)
  have hΦ : ∀ pr0, Continuous (Φ pr0) := continuous_multilayerCorrHVP_op_w H hH
  have heq : (fun q : Q ↦
        multilayerCorrHVP q.1.1 q.1.2 (H q.1.1) (layerProbeU q.2) (layerProbeXi q.2)) ⁻¹' s =
      ⋃ pr0 : LayerBiProbe r n, {q : Q | q.1 ∈ (Φ pr0) ⁻¹' s ∧ q.2 = pr0} := by
    ext ⟨a, pr0⟩; simp [Φ]
  rw [heq]
  refine isOpen_iUnion fun pr0 ↦ ?_
  have h1 : IsOpen {q : Q | q.1 ∈ (Φ pr0) ⁻¹' s} :=
    ((hΦ pr0).isOpen_preimage s hs).preimage (continuous_fst : Continuous (Prod.fst : Q → _))
  have h2 : IsOpen {q : Q | q.2 = pr0} :=
    (isOpen_discrete {pr0}).preimage (continuous_snd : Continuous (Prod.snd : Q → _))
  simpa only [Set.ofPred_and] using h1.inter h2

private lemma continuous_multilayerCorrHVP_detId {L : ℕ} {m r n : Fin L → ℕ} :
    Continuous fun q : (LayerProjector m r × MatrixBlockSpace m n) × LayerBiProbe r n ↦
      multilayerCorrHVP q.1.1 q.1.2 (fun w ↦ projCompress q.1.1 (projLift q.1.1 w))
        (layerProbeU q.2) (layerProbeXi q.2) :=
  continuous_multilayerCorrHVP_of_probe (fun P w ↦ projCompress P (projLift P w))
    (continuous_projCompress_w.comp (continuous_fst.prodMk continuous_projLift_w))

private lemma continuous_multilayerCorrHVP_id {L : ℕ} {m r n : Fin L → ℕ} :
    Continuous fun q : (LayerProjector m r × MatrixBlockSpace m n) × LayerBiProbe r n ↦
      multilayerCorrHVP q.1.1 q.1.2 (ContinuousLinearMap.id ℝ (MatrixBlockSpace r n))
        (layerProbeU q.2) (layerProbeXi q.2) :=
  continuous_multilayerCorrHVP_of_probe (fun _ w ↦ w) continuous_snd

/-- Strong measurability of `witnessO k` given measurability of the `.proj k` coordinate. -/
theorem stronglyMeasurable_witnessO_of_le {K : ℕ} {m : MeasurableSpace (WitnessΩ K)}
    {k : ℕ} (hm : MeasurableSpace.comap (fun ω : WitnessΩ K ↦ ω (.proj k)) inferInstance ≤ m) :
    StronglyMeasurable[m] (witnessO (K := K) k) :=
  (@Measurable.of_comap_le (WitnessΩ K)
    (∀ ℓ : Fin 2, Matrix.orthogonalGroup (Fin (witnessM ℓ)) ℝ)
    m inferInstance (witnessO (K := K) k) hm).stronglyMeasurable

/-- Strong measurability of `witnessProbe k` given measurability of the `.probe k` coordinate. -/
theorem stronglyMeasurable_witnessProbe_of_le {K : ℕ} {m : MeasurableSpace (WitnessΩ K)}
    {k : ℕ} (hm : MeasurableSpace.comap (fun ω : WitnessΩ K ↦ ω (.probe k)) inferInstance ≤ m) :
    StronglyMeasurable[m] (witnessProbe (K := K) k) :=
  (@Measurable.of_comap_le (WitnessΩ K) (LayerBiProbe witnessR witnessN)
    m inferInstance (witnessProbe (K := K) k) hm).stronglyMeasurable

/-- Strong measurability of `witnessNoise k c` given measurability of the `.noise k c` coordinate.
-/
theorem stronglyMeasurable_witnessNoise_of_le {K : ℕ} {m : MeasurableSpace (WitnessΩ K)}
    {k : ℕ} {c : Fin 5}
    (hm : MeasurableSpace.comap (fun ω : WitnessΩ K ↦ ω (.noise k c)) inferInstance ≤ m) :
    StronglyMeasurable[m] (witnessNoise (K := K) k c) :=
  (@Measurable.of_comap_le (WitnessΩ K) Bool m inferInstance
    (witnessNoise (K := K) k c) hm).stronglyMeasurable

/-- Adaptedness of `witnessState α β γ θ k` to `witnessFiltration K k`. -/
theorem stronglyMeasurable_witnessState {K : ℕ} (α β γ θ : ℕ → ℝ) (k : ℕ) :
    StronglyMeasurable[witnessFiltration K k] (witnessState α β γ θ k) := by
  induction k with
  | zero => exact stronglyMeasurable_const
  | succ k ih =>
    have hst : StronglyMeasurable[witnessFiltration K (k + 1)] (witnessState α β γ θ k) :=
      ih.mono ((witnessFiltration K).mono (Nat.le_succ k))
    have hF1 : ∀ i : WitnessIdx, i ∈ witnessStepSet (k + 1) →
        MeasurableSpace.comap (fun ω : WitnessΩ K ↦ ω i) inferInstance ≤
          witnessFiltration K (k + 1) := fun i hi ↦
      comap_coord_le_domRestrict hi
    have hO : StronglyMeasurable[witnessFiltration K (k + 1)] (witnessO (K := K) k) :=
      stronglyMeasurable_witnessO_of_le (hF1 (.proj k) (mem_witnessStepSet_proj_succ k))
    have hP : StronglyMeasurable[witnessFiltration K (k + 1)] (witnessP (K := K) k) :=
      continuous_witnessP.comp_stronglyMeasurable hO
    have hpr : StronglyMeasurable[witnessFiltration K (k + 1)] (witnessProbe (K := K) k) :=
      stronglyMeasurable_witnessProbe_of_le (hF1 (.probe k) (mem_witnessStepSet_probe_succ k))
    have hn : ∀ i : Fin 5, StronglyMeasurable[witnessFiltration K (k + 1)]
        (witnessNoise (K := K) k i) := fun i ↦
      stronglyMeasurable_witnessNoise_of_le (hF1 (.noise k i) (mem_witnessStepSet_noise_succ k i))
    have hx := hst.fst
    have hy := hst.snd.fst
    have hz := hst.snd.snd.fst
    have hh := hst.snd.snd.snd
    have hutx : StronglyMeasurable[witnessFiltration K (k + 1)]
        (fun ω ↦ witnessUTildeXFn (witnessState α β γ θ k ω).1 (ω (.noise k 0))) :=
      hx.add ((continuous_of_discreteTopology :
        Continuous fun b : Bool ↦ rademacherSign b • witnessUf1).comp_stronglyMeasurable (hn 0))
    have huty : StronglyMeasurable[witnessFiltration K (k + 1)]
        (fun ω ↦ witnessUTildeYFn (witnessP k ω) (ω (.noise k 1))) :=
      (continuous_projCompress_w.comp_stronglyMeasurable
        (hP.prodMk stronglyMeasurable_const)).add
        ((continuous_of_discreteTopology :
          Continuous fun b : Bool ↦ rademacherSign b • witnessUf2).comp_stronglyMeasurable (hn 1))
    have hvt : StronglyMeasurable[witnessFiltration K (k + 1)]
        (fun ω ↦ witnessVTildeFn (witnessP k ω) (witnessState α β γ θ k ω).1
          (witnessState α β γ θ k ω).2.1 (ω (.noise k 2))) :=
      (continuous_projCompress_w.comp_stronglyMeasurable
        (hP.prodMk (hy.sub (witnessCoupling.continuous.comp_stronglyMeasurable hx)))).add
        ((continuous_of_discreteTopology :
          Continuous fun b : Bool ↦ rademacherSign b • witnessUg1).comp_stronglyMeasurable (hn 2))
    have hVHat : StronglyMeasurable[witnessFiltration K (k + 1)]
        (fun ω ↦ liftedDirV (witnessP k ω)
          (witnessVTildeFn (witnessP k ω) (witnessState α β γ θ k ω).1
            (witnessState α β γ θ k ω).2.1 (ω (.noise k 2)))) :=
      continuous_projLift_w.comp_stronglyMeasurable (hP.prodMk hvt)
    have hZ_det :=
      (continuous_multilayerCorrHVP_detId (m := witnessM) (r := witnessR)
        (n := witnessN)).comp_stronglyMeasurable ((hP.prodMk hz).prodMk hpr)
    have hHT_diff : StronglyMeasurable[witnessFiltration K (k + 1)]
        (fun ω ↦ multilayerCorrHVP (witnessP k ω) (witnessState α β γ θ k ω).2.2.1
          ((rademacherSign (ω (.noise k 3)) * (1 / 2 : ℝ)) •
            ContinuousLinearMap.id ℝ (MatrixBlockSpace witnessR witnessN))
          (layerProbeU (witnessProbe k ω)) (layerProbeXi (witnessProbe k ω))) := by
      have hmult : (fun ω : WitnessΩ K ↦ multilayerCorrHVP (witnessP k ω)
            (witnessState α β γ θ k ω).2.2.1
            ((rademacherSign (ω (.noise k 3)) * (1 / 2 : ℝ)) •
              ContinuousLinearMap.id ℝ (MatrixBlockSpace witnessR witnessN))
            (layerProbeU (witnessProbe k ω)) (layerProbeXi (witnessProbe k ω))) =
          fun ω : WitnessΩ K ↦ (rademacherSign (ω (.noise k 3)) * (1 / 2 : ℝ)) •
            multilayerCorrHVP (witnessP k ω) (witnessState α β γ θ k ω).2.2.1
              (ContinuousLinearMap.id ℝ (MatrixBlockSpace witnessR witnessN))
              (layerProbeU (witnessProbe k ω)) (layerProbeXi (witnessProbe k ω)) :=
        funext fun ω : WitnessΩ K ↦ multilayerCorrHVP_smul_op (witnessP k ω)
          (witnessState α β γ θ k ω).2.2.1 (rademacherSign (ω (.noise k 3)) * (1 / 2 : ℝ))
          (ContinuousLinearMap.id ℝ (MatrixBlockSpace witnessR witnessN))
          (layerProbeU (witnessProbe k ω)) (layerProbeXi (witnessProbe k ω))
      have hsc : StronglyMeasurable[witnessFiltration K (k + 1)]
          (fun ω ↦ rademacherSign (ω (.noise k 3)) * (1 / 2 : ℝ)) :=
        (continuous_of_discreteTopology :
          Continuous fun b : Bool ↦ rademacherSign b * (1 / 2 : ℝ)).comp_stronglyMeasurable (hn 3)
      have hid :=
        (continuous_multilayerCorrHVP_id (m := witnessM) (r := witnessR)
          (n := witnessN)).comp_stronglyMeasurable ((hP.prodMk hz).prodMk hpr)
      rw [hmult]
      exact continuous_smul.comp_stronglyMeasurable (hsc.prodMk hid)
    have hHCorr : StronglyMeasurable[witnessFiltration K (k + 1)]
        (fun ω ↦ multilayerCorrHVP (witnessP k ω) (witnessState α β γ θ k ω).2.2.1
          (witnessHTildeFn (witnessP k ω) (ω (.noise k 3)))
          (layerProbeU (witnessProbe k ω)) (layerProbeXi (witnessProbe k ω))) := by
      have heq : (fun ω : WitnessΩ K ↦ multilayerCorrHVP (witnessP k ω)
            (witnessState α β γ θ k ω).2.2.1
            (witnessHTildeFn (witnessP k ω) (ω (.noise k 3)))
            (layerProbeU (witnessProbe k ω)) (layerProbeXi (witnessProbe k ω))) =
          fun ω : WitnessΩ K ↦ multilayerCorrHVP (witnessP k ω) (witnessState α β γ θ k ω).2.2.1
              (fun w ↦ projCompress (witnessP k ω) (projLift (witnessP k ω) w))
              (layerProbeU (witnessProbe k ω)) (layerProbeXi (witnessProbe k ω)) +
            multilayerCorrHVP (witnessP k ω) (witnessState α β γ θ k ω).2.2.1
              ((rademacherSign (ω (.noise k 3)) * (1 / 2 : ℝ)) •
                ContinuousLinearMap.id ℝ (MatrixBlockSpace witnessR witnessN))
              (layerProbeU (witnessProbe k ω)) (layerProbeXi (witnessProbe k ω)) :=
        funext fun ω : WitnessΩ K ↦ by
          have hfn : (⇑(witnessHTildeFn (witnessP k ω) (ω (.noise k 3)))) =
              fun w ↦ projCompress (witnessP k ω) (projLift (witnessP k ω) w) +
                ((rademacherSign (ω (.noise k 3)) * (1 / 2 : ℝ)) •
                  ContinuousLinearMap.id ℝ (MatrixBlockSpace witnessR witnessN)) w := by
            funext w; simp [witnessHTildeFn]
          rw [hfn]
          exact multilayerCorrHVP_add_op (witnessP k ω) (witnessState α β γ θ k ω).2.2.1
            (fun w ↦ projCompress (witnessP k ω) (projLift (witnessP k ω) w))
            ((rademacherSign (ω (.noise k 3)) * (1 / 2 : ℝ)) •
              ContinuousLinearMap.id ℝ (MatrixBlockSpace witnessR witnessN))
            (layerProbeU (witnessProbe k ω)) (layerProbeXi (witnessProbe k ω))
      rw [heq]; exact hZ_det.add hHT_diff
    have hSHat : StronglyMeasurable[witnessFiltration K (k + 1)]
        (fun ω ↦ liftedDirS (witnessP k ω) (witnessState α β γ θ k ω).2.2.1
          (witnessUTildeYFn (witnessP k ω) (ω (.noise k 1)))
          (witnessHTildeFn (witnessP k ω) (ω (.noise k 3)))
          (layerProbeU (witnessProbe k ω)) (layerProbeXi (witnessProbe k ω))) :=
      hHCorr.sub (continuous_projLift_w.comp_stronglyMeasurable (hP.prodMk huty))
    have hCompZ : StronglyMeasurable[witnessFiltration K (k + 1)]
        (fun ω ↦ projCompress (witnessP k ω) (witnessState α β γ θ k ω).2.2.1) :=
      continuous_projCompress_w.comp_stronglyMeasurable (hP.prodMk hz)
    have hJT : StronglyMeasurable[witnessFiltration K (k + 1)]
        (fun ω ↦ witnessJTildeFn (witnessP k ω) (ω (.noise k 4))
          (projCompress (witnessP k ω) (witnessState α β γ θ k ω).2.2.1)) := by
      have h1 := (continuous_neg.comp witnessCouplingAdj.continuous).comp_stronglyMeasurable
        (continuous_projLift_w.comp_stronglyMeasurable (hP.prodMk hCompZ))
      have h2 := ((continuous_of_discreteTopology :
        Continuous fun b : Bool ↦ rademacherSign b).comp_stronglyMeasurable (hn 4)).smul
        (witnessJNoiseOp.continuous.comp_stronglyMeasurable hCompZ)
      exact h1.add h2
    have hWHat : StronglyMeasurable[witnessFiltration K (k + 1)]
        (fun ω ↦ liftedDirW (witnessP k ω) (witnessState α β γ θ k ω).2.2.1
          (witnessUTildeXFn (witnessState α β γ θ k ω).1 (ω (.noise k 0)))
          (witnessJTildeFn (witnessP k ω) (ω (.noise k 4)))) :=
      hutx.sub hJT
    exact (hx.sub (hh.const_smul (α k))).prodMk
      ((hy.sub (hVHat.const_smul (β k))).prodMk
        ((hz.sub (hSHat.const_smul (γ k))).prodMk
          ((hh.const_smul (1 - θ k)).add (hWHat.const_smul (θ k)))))

/-- Uniform pointwise operator bound on the witness HVP oracle `witnessHTildeFn`. -/
theorem norm_witnessHTildeFn_apply_le (P : LayerProjector witnessM witnessR)
    (O : ∀ ℓ : Fin 2, Matrix.orthogonalGroup (Fin (witnessM ℓ)) ℝ)
    (hP : P = scaledHaarLayerProj witnessR_le_M O) (b : Bool)
    (w : MatrixBlockSpace witnessR witnessN) :
    ‖witnessHTildeFn P b w‖ ≤ (5 / 2 : ℝ) * ‖w‖ := by
  have h1 : ‖detProjHess P (ContinuousLinearMap.id ℝ _) w‖ ≤ 2 * ‖w‖ := by
    have hsq := norm_detProjHess_apply_sq_le witnessR_le_M O (ContinuousLinearMap.id ℝ _)
      zero_le_one (fun U ↦ by simp) w
    rw [← maxProjRatio_eq_projRatio (fun ℓ ↦ lt_of_lt_of_le (by decide) (witnessR_ge_two ℓ))
      witnessR_le_M, witness_maxProjRatio_eq_two] at hsq
    have hsq' : ‖detProjHess P (ContinuousLinearMap.id ℝ _) w‖ ^ 2 ≤ (2 * ‖w‖) ^ 2 := by
      rw [hP]; exact hsq.trans_eq (by ring)
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq'
  have h2 : ‖(rademacherSign b * (1 / 2 : ℝ)) • w‖ = (1 / 2 : ℝ) * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_rademacherSign, one_mul,
      abs_of_nonneg (by positivity)]
  rw [witnessHTildeFn, add_apply, smul_apply, ContinuousLinearMap.id_apply]
  exact (norm_add_le _ _).trans (by linarith [h1, h2])

/-- Uniform pointwise operator bound on the witness JVP oracle `witnessJTildeFn`. -/
theorem norm_witnessJTildeFn_apply_le
    (O : ∀ ℓ : Fin 2, Matrix.orthogonalGroup (Fin (witnessM ℓ)) ℝ)
    (b : Bool) (w : MatrixBlockSpace witnessR witnessN) :
    ‖witnessJTildeFn (scaledHaarLayerProj witnessR_le_M O) b w‖ ≤ (Real.sqrt 2 + 1 / 2) * ‖w‖ := by
  have hsq : ‖projLift (scaledHaarLayerProj witnessR_le_M O) w‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 := by
    have h0 := norm_sq_projLift_scaledHaarProj_le witnessR_le_M O w
    rw [← maxProjRatio_eq_projRatio (fun ℓ ↦ lt_of_lt_of_le (by decide) (witnessR_ge_two ℓ))
      witnessR_le_M, witness_maxProjRatio_eq_two] at h0
    exact h0
  have h1 : ‖(-witnessCouplingAdj) (projLift (scaledHaarLayerProj witnessR_le_M O) w)‖ ≤
      Real.sqrt 2 * ‖w‖ := by
    rw [neg_apply, norm_neg]
    refine (norm_witnessCouplingAdj_apply_le _).trans ?_
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      (hsq.trans_eq (by rw [mul_pow, Real.sq_sqrt zero_le_two]))
  have h2 : ‖rademacherSign b • witnessJNoiseOp w‖ ≤ (1 / 2 : ℝ) * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_rademacherSign, one_mul]
    exact norm_witnessJNoiseOp_apply_le w
  rw [witnessJTildeFn, add_apply, ContinuousLinearMap.comp_apply, smul_apply]
  exact (norm_add_le _ _).trans (by linarith)

private lemma norm_multilayerCorrHVP_witnessHTildeFn_le
    (O : ∀ ℓ : Fin 2, Matrix.orthogonalGroup (Fin (witnessM ℓ)) ℝ)
    (Z : MatrixBlockSpace witnessM witnessN) (b : Bool) (pr : LayerBiProbe witnessR witnessN) :
    ‖multilayerCorrHVP (scaledHaarLayerProj witnessR_le_M O) Z
        (witnessHTildeFn (scaledHaarLayerProj witnessR_le_M O) b)
        (layerProbeU pr) (layerProbeXi pr)‖ ≤
      (50 + 14 * Real.sqrt (dimMaxRN witnessR witnessN * dimSumRN witnessR witnessN)) * ‖Z‖ := by
  let P := scaledHaarLayerProj witnessR_le_M O
  let ht := witnessHTildeFn P b
  let u := layerProbeU pr
  let ξ := layerProbeXi pr
  let dM := dimMaxRN witnessR witnessN
  let dS := dimSumRN witnessR witnessN
  have hdM_nn : 0 ≤ dM := dimMaxRN_nonneg witnessR witnessN
  have hdS_nn : 0 ≤ dS := dimSumRN_nonneg witnessR witnessN
  have hpr : projRatio witnessM witnessR = 2 := by
    rw [← maxProjRatio_eq_projRatio (fun ℓ ↦ lt_of_lt_of_le (by decide) (witnessR_ge_two ℓ))
      witnessR_le_M, witness_maxProjRatio_eq_two]
  have hPz_sq : ‖projCompress P Z‖ ^ 2 ≤ 2 * ‖Z‖ ^ 2 := by
    have h0 := norm_sq_projCompress_scaledHaarProj_le witnessR_le_M O Z
    rwa [hpr] at h0
  have hmask : ∀ t ℓ : Fin 2, ‖maskedLiftedHVP P Z ht t ℓ‖ ≤ 5 * ‖Z‖ := fun t ℓ ↦ by
    let Wt : MatrixBlockSpace witnessR witnessN := blockInsert t ((P t)ᵀ * Z t)
    have hWt_sq : ‖Wt‖ ^ 2 ≤ 2 * ‖Z‖ ^ 2 := by
      have h1 : ‖Wt‖ ^ 2 ≤ ‖projCompress P Z‖ ^ 2 := by
        dsimp only [Wt]; rw [norm_blockInsert, matrixBlockSpace_norm_sq]
        exact Finset.single_le_sum (f := fun i : Fin 2 ↦ ‖projCompress P Z i‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ t)
      exact h1.trans hPz_sq
    have hht : ‖ht Wt‖ ^ 2 ≤ (25 / 4 : ℝ) * (2 * ‖Z‖ ^ 2) := by
      have h0 := pow_le_pow_left₀ (norm_nonneg _) (norm_witnessHTildeFn_apply_le P O rfl b Wt) 2
      have h1 : ‖ht Wt‖ ^ 2 ≤ (25 / 4 : ℝ) * ‖Wt‖ ^ 2 := h0.trans_eq (by ring)
      exact h1.trans (mul_le_mul_of_nonneg_left hWt_sq (by positivity))
    have hblk : ‖(ht Wt) ℓ‖ ^ 2 ≤ ‖ht Wt‖ ^ 2 := by
      rw [matrixBlockSpace_norm_sq]
      exact Finset.single_le_sum (f := fun i : Fin 2 ↦ ‖(ht Wt) i‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
    have hmr : (witnessM ℓ : ℝ) / (witnessR ℓ : ℝ) ≤ 2 := by
      rw [← hpr]; exact div_le_projRatio witnessM witnessR ℓ
    have hsq : ‖maskedLiftedHVP P Z ht t ℓ‖ ^ 2 ≤ (5 * ‖Z‖) ^ 2 := by
      rw [maskedLiftedHVP_def]; dsimp only [P]
      rw [scaledHaarLayerProj_apply, norm_sq_scaledHaarProj_mul (witnessR_le_M ℓ) (O ℓ)]
      have hmul := mul_le_mul hmr (hblk.trans hht) (sq_nonneg _) zero_le_two
      exact hmul.trans_eq (by ring)
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  let ΔB : MatrixBlockSpace witnessR witnessN := globalProbeBlock u ξ
  have hΔB_sq : ‖ΔB‖ ^ 2 = dS := by
    dsimp only [ΔB, dS]
    rw [norm_globalProbeBlock_sq (isRademacherVec_layerProbeU _) (isRademacherVec_layerProbeXi _),
      dimSumRN_def]
  have hM_sq : ∀ ℓ : Fin 2, ‖(ht ΔB) ℓ‖ ^ 2 ≤ (25 / 4 : ℝ) * dS := fun ℓ ↦ by
    have hblk : ‖(ht ΔB) ℓ‖ ^ 2 ≤ ‖ht ΔB‖ ^ 2 := by
      rw [matrixBlockSpace_norm_sq]
      exact Finset.single_le_sum (f := fun i : Fin 2 ↦ ‖(ht ΔB) i‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
    have h0 := pow_le_pow_left₀ (norm_nonneg _) (norm_witnessHTildeFn_apply_le P O rfl b ΔB) 2
    exact hblk.trans (h0.trans_eq (by rw [mul_pow, hΔB_sq]; ring))
  have hC : ∀ ℓ : Fin 2,
      ‖corrTermC (Z ℓ) ((ht ΔB) ℓ) (u ℓ) (ξ ℓ)‖ ≤ (5 / 2 : ℝ) * Real.sqrt (dM * dS) * ‖Z‖ :=
    fun ℓ ↦ by
    have hc := norm_corrTermC_sq_le (Z ℓ) ((ht ΔB) ℓ)
      (isRademacherVec_layerProbeU pr ℓ) (isRademacherVec_layerProbeXi pr ℓ)
    have hrn := mul_le_dimMaxRN witnessR witnessN ℓ
    have hZℓ : ‖Z ℓ‖ ^ 2 ≤ ‖Z‖ ^ 2 := by
      rw [matrixBlockSpace_norm_sq]
      exact Finset.single_le_sum (f := fun i : Fin 2 ↦ ‖Z i‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
    have hsq : ‖corrTermC (Z ℓ) ((ht ΔB) ℓ) (u ℓ) (ξ ℓ)‖ ^ 2 ≤
        ((5 / 2 : ℝ) * Real.sqrt (dM * dS) * ‖Z‖) ^ 2 := by
      calc ‖corrTermC (Z ℓ) ((ht ΔB) ℓ) (u ℓ) (ξ ℓ)‖ ^ 2
          ≤ (witnessR ℓ : ℝ) * (witnessN ℓ : ℝ) * ‖Z ℓ‖ ^ 2 * ‖(ht ΔB) ℓ‖ ^ 2 := hc
        _ ≤ dM * ‖Z‖ ^ 2 * ((25 / 4 : ℝ) * dS) := by
            have h1 := mul_le_mul hrn hZℓ (sq_nonneg _) hdM_nn
            exact mul_le_mul h1 (hM_sq ℓ) (sq_nonneg _) (by positivity)
        _ = ((5 / 2 : ℝ) * Real.sqrt (dM * dS) * ‖Z‖) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hdM_nn hdS_nn)]; ring
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hB : ∀ ℓ : Fin 2,
      ‖corrTermBSharp (P ℓ) (Z ℓ) ((ht ΔB) ℓ) (u ℓ) (ξ ℓ)‖ ≤
        5 * Real.sqrt (dM * dS) * ‖Z‖ := fun ℓ ↦ by
    have hb := norm_corrTermBSharp_scaledHaarProj_sq_le (witnessR_le_M ℓ) (O ℓ) (Z ℓ) ((ht ΔB) ℓ)
      (isRademacherVec_layerProbeU pr ℓ) (isRademacherVec_layerProbeXi pr ℓ)
    have hrn := mul_le_dimMaxRN witnessR witnessN ℓ
    have hmr : (witnessM ℓ : ℝ) / (witnessR ℓ : ℝ) ≤ 2 := by
      rw [← hpr]; exact div_le_projRatio witnessM witnessR ℓ
    have hPZℓ : ‖(scaledHaarProj (witnessR_le_M ℓ) (O ℓ))ᵀ * Z ℓ‖ ^ 2 ≤ 2 * ‖Z‖ ^ 2 := by
      have h1 : ‖(scaledHaarProj (witnessR_le_M ℓ) (O ℓ))ᵀ * Z ℓ‖ ^ 2 ≤ ‖projCompress P Z‖ ^ 2 := by
        rw [matrixBlockSpace_norm_sq]
        exact Finset.single_le_sum (f := fun i : Fin 2 ↦ ‖projCompress P Z i‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
      exact h1.trans hPz_sq
    have hsq : ‖corrTermBSharp (P ℓ) (Z ℓ) ((ht ΔB) ℓ) (u ℓ) (ξ ℓ)‖ ^ 2 ≤
        (5 * Real.sqrt (dM * dS) * ‖Z‖) ^ 2 := by
      calc ‖corrTermBSharp (P ℓ) (Z ℓ) ((ht ΔB) ℓ) (u ℓ) (ξ ℓ)‖ ^ 2
          ≤ ((witnessM ℓ : ℝ) / (witnessR ℓ : ℝ)) * ((witnessR ℓ : ℝ) * (witnessN ℓ : ℝ)) *
              ‖(ht ΔB) ℓ‖ ^ 2 * ‖(scaledHaarProj (witnessR_le_M ℓ) (O ℓ))ᵀ * Z ℓ‖ ^ 2 := hb
        _ ≤ 2 * dM * ((25 / 4 : ℝ) * dS) * (2 * ‖Z‖ ^ 2) := by
            have h1 := mul_le_mul hmr hrn (by positivity) zero_le_two
            have h2 := mul_le_mul h1 (hM_sq ℓ) (sq_nonneg _) (by positivity)
            exact mul_le_mul h2 hPZℓ (sq_nonneg _) (by positivity)
        _ = (5 * Real.sqrt (dM * dS) * ‖Z‖) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hdM_nn hdS_nn)]; ring
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hℓ_le : ∀ ℓ : Fin 2, ‖multilayerCorrHVP P Z ht u ξ ℓ‖ ≤
      (25 + 7 * Real.sqrt (dM * dS)) * ‖Z‖ := fun ℓ ↦ by
    have hcA0 := (corrCoeffA_pos (witnessR_ge_two ℓ) (witnessR_le_M ℓ)).le
    have hcA := corrCoeffA_le_three (witnessR_ge_two ℓ) (witnessR_le_M ℓ)
    have hcB0 := corrCoeffB_nonneg (witnessR_ge_two ℓ) (witnessR_le_M ℓ)
    have hcB := corrCoeffB_le_one (witnessR_ge_two ℓ) (witnessR_le_M ℓ)
    have hcC0 := corrCoeffC_nonneg (witnessR_ge_two ℓ) (witnessR_le_M ℓ)
    have hcC := corrCoeffC_le_half (witnessR_ge_two ℓ) (witnessR_le_M ℓ)
    have hdiag : ‖diagCorrHVPBlock P Z ht u ξ ℓ‖ ≤
        15 * ‖Z‖ + (25 / 4 : ℝ) * Real.sqrt (dM * dS) * ‖Z‖ := by
      rw [diagCorrHVPBlock_def]
      refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
      rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hcA0, Real.norm_of_nonneg hcB0,
        Real.norm_of_nonneg hcC0]
      have h1 := mul_le_mul hcA (hmask ℓ ℓ) (norm_nonneg _) (by norm_num)
      have h2 := mul_le_mul hcB (hB ℓ) (norm_nonneg _) zero_le_one
      have h3 := mul_le_mul hcC (hC ℓ) (norm_nonneg _) (by norm_num)
      linarith
    have hoff : ‖∑ t ∈ Finset.univ.erase ℓ, maskedLiftedHVP P Z ht t ℓ‖ ≤ 10 * ‖Z‖ := by
      refine (norm_sum_le _ _).trans ?_
      have hsum : ∑ t ∈ Finset.univ.erase ℓ, ‖maskedLiftedHVP P Z ht t ℓ‖ ≤
          ∑ _t ∈ Finset.univ.erase ℓ, 5 * ‖Z‖ := Finset.sum_le_sum fun t _ ↦ hmask t ℓ
      have hcard : ((Finset.univ.erase ℓ : Finset (Fin 2)).card : ℝ) ≤ 2 := by
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      exact hsum.trans (by nlinarith [norm_nonneg Z])
    rw [multilayerCorrHVP_apply]
    have htri := (norm_add_le _ _).trans (add_le_add hdiag hoff)
    have hsqrt_nn : 0 ≤ Real.sqrt (dM * dS) * ‖Z‖ := by positivity
    linarith
  have hsq_all : ‖multilayerCorrHVP P Z ht u ξ‖ ^ 2 ≤
      ((50 + 14 * Real.sqrt (dM * dS)) * ‖Z‖) ^ 2 := by
    rw [matrixBlockSpace_norm_sq]
    have hsum : ∑ ℓ : Fin 2, ‖multilayerCorrHVP P Z ht u ξ ℓ‖ ^ 2 ≤
        ∑ _ℓ : Fin 2, ((25 + 7 * Real.sqrt (dM * dS)) * ‖Z‖) ^ 2 :=
      Finset.sum_le_sum fun ℓ _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hℓ_le ℓ) 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hle : (2 : ℝ) * ((25 + 7 * Real.sqrt (dM * dS)) * ‖Z‖) ^ 2 ≤
        (2 * ((25 + 7 * Real.sqrt (dM * dS)) * ‖Z‖)) ^ 2 := by
      have hsq_nn : 0 ≤ ((25 + 7 * Real.sqrt (dM * dS)) * ‖Z‖) ^ 2 := sq_nonneg _
      linarith [show (2 * ((25 + 7 * Real.sqrt (dM * dS)) * ‖Z‖)) ^ 2 =
        4 * ((25 + 7 * Real.sqrt (dM * dS)) * ‖Z‖) ^ 2 by ring]
    exact hsum.trans (hle.trans_eq (by ring))
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_all

/-- Constant norm `1 / 2` of the Rademacher upper-gradient noise `rademacherSign b • witnessUf1`. -/
theorem norm_rademacher_smul_witnessUf1 (b : Bool) :
    ‖rademacherSign b • witnessUf1‖ = 1 / 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_rademacherSign, one_mul, norm_witnessUf1]

/-- Constant norm `1 / 2` of the Rademacher lower-$f$ noise `rademacherSign b • witnessUf2`. -/
theorem norm_rademacher_smul_witnessUf2 (b : Bool) :
    ‖rademacherSign b • witnessUf2‖ = 1 / 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_rademacherSign, one_mul, norm_witnessUf2]

/-- Constant norm `1 / 2` of the Rademacher lower-$g$ noise `rademacherSign b • witnessUg1`. -/
theorem norm_rademacher_smul_witnessUg1 (b : Bool) :
    ‖rademacherSign b • witnessUg1‖ = 1 / 2 := norm_rademacher_smul_witnessUf2 b

/-- Uniform pathwise boundedness of all four components of `witnessState α β γ θ k`. -/
theorem witnessState_bounded {K : ℕ} (α β γ θ : ℕ → ℝ) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ω : WitnessΩ K,
      ‖(witnessState α β γ θ k ω).1‖ ≤ B ∧
      ‖(witnessState α β γ θ k ω).2.1‖ ≤ B ∧
      ‖(witnessState α β γ θ k ω).2.2.1‖ ≤ B ∧
      ‖(witnessState α β γ θ k ω).2.2.2‖ ≤ B := by
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun _ ↦ ?_⟩
    simp [witnessState, norm_witnessV0]
  | succ k ih =>
    rcases ih with ⟨B, hB, hωB⟩
    let K_H : ℝ := 50 + 14 * Real.sqrt (dimMaxRN witnessR witnessN * dimSumRN witnessR witnessN)
    have hK_H : 0 ≤ K_H := by positivity
    let B' : ℝ :=
      (1 + |α k|) * B +
      (B + |β k| * (Real.sqrt 2 * (Real.sqrt 2 * (2 * B) + 1 / 2))) +
      (B + |γ k| * (K_H * B + Real.sqrt 2 * (Real.sqrt 2 * 1 + 1 / 2))) +
      (|1 - θ k| * B + |θ k| * (B + 1 / 2 + (Real.sqrt 2 + 1 / 2) * (Real.sqrt 2 * B)))
    have hpr : projRatio witnessM witnessR = 2 := by
      rw [← maxProjRatio_eq_projRatio (fun ℓ ↦ lt_of_lt_of_le (by decide) (witnessR_ge_two ℓ))
        witnessR_le_M, witness_maxProjRatio_eq_two]
    refine ⟨max B' 1, by positivity, fun ω ↦ ?_⟩
    obtain ⟨hx, hy, hz, hh⟩ := hωB ω
    have hP_lift : ∀ w : MatrixBlockSpace witnessR witnessN,
        ‖projLift (witnessP k ω) w‖ ≤ Real.sqrt 2 * ‖w‖ := fun w ↦ by
      have h0 := norm_sq_projLift_scaledHaarProj_le witnessR_le_M (witnessO k ω) w
      rw [hpr] at h0
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
        (h0.trans_eq (by rw [mul_pow, Real.sq_sqrt zero_le_two]))
    have hP_comp : ∀ u : MatrixBlockSpace witnessM witnessN,
        ‖projCompress (witnessP k ω) u‖ ≤ Real.sqrt 2 * ‖u‖ := fun u ↦ by
      have h0 := norm_sq_projCompress_scaledHaarProj_le witnessR_le_M (witnessO k ω) u
      rw [hpr] at h0
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
        (h0.trans_eq (by rw [mul_pow, Real.sq_sqrt zero_le_two]))
    have h1 : ‖(witnessState α β γ θ (k + 1) ω).1‖ ≤ B' := by
      change ‖(witnessState α β γ θ k ω).1 - α k • (witnessState α β γ θ k ω).2.2.2‖ ≤ B'
      have htri : ‖(witnessState α β γ θ k ω).1 - α k • (witnessState α β γ θ k ω).2.2.2‖ ≤
          (1 + |α k|) * B := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
        nlinarith [abs_nonneg (α k)]
      dsimp only [B']
      linarith [show 0 ≤ B + |β k| * (Real.sqrt 2 * (Real.sqrt 2 * (2 * B) + 1 / 2)) by positivity,
        show 0 ≤ B + |γ k| * (K_H * B + Real.sqrt 2 * (Real.sqrt 2 * 1 + 1 / 2)) by positivity,
        show 0 ≤ |1 - θ k| * B +
          |θ k| * (B + 1 / 2 + (Real.sqrt 2 + 1 / 2) * (Real.sqrt 2 * B)) by positivity]
    have h2 : ‖(witnessState α β γ θ (k + 1) ω).2.1‖ ≤ B' := by
      change ‖stepY (witnessState α β γ θ k ω).2.1
        (liftedDirV (witnessP k ω) (witnessVTildeFn (witnessP k ω)
          (witnessState α β γ θ k ω).1 (witnessState α β γ θ k ω).2.1 (ω (.noise k 2))))
        (β k)‖ ≤ B'
      have hvt : ‖witnessVTildeFn (witnessP k ω) (witnessState α β γ θ k ω).1
          (witnessState α β γ θ k ω).2.1 (ω (.noise k 2))‖ ≤
          Real.sqrt 2 * (2 * B) + 1 / 2 := by
        dsimp only [witnessVTildeFn]
        refine (norm_add_le _ _).trans ?_
        have hcomp := (hP_comp _).trans (mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (add_le_add hy
            ((norm_witnessCoupling_apply_le _).trans hx))) (Real.sqrt_nonneg _))
        have hns := norm_rademacher_smul_witnessUg1 (ω (.noise k 2))
        linarith
      have hV : ‖liftedDirV (witnessP k ω) (witnessVTildeFn (witnessP k ω)
            (witnessState α β γ θ k ω).1 (witnessState α β γ θ k ω).2.1 (ω (.noise k 2)))‖ ≤
          Real.sqrt 2 * (Real.sqrt 2 * (2 * B) + 1 / 2) := by
        rw [liftedDirV_def]
        exact (hP_lift _).trans (mul_le_mul_of_nonneg_left hvt (Real.sqrt_nonneg _))
      have hY : ‖stepY (witnessState α β γ θ k ω).2.1
            (liftedDirV (witnessP k ω) (witnessVTildeFn (witnessP k ω)
              (witnessState α β γ θ k ω).1 (witnessState α β γ θ k ω).2.1 (ω (.noise k 2))))
            (β k)‖ ≤
          B + |β k| * (Real.sqrt 2 * (Real.sqrt 2 * (2 * B) + 1 / 2)) := by
        rw [stepY_def]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add hy (mul_le_mul_of_nonneg_left hV (abs_nonneg _))
      dsimp only [B']
      linarith [show 0 ≤ (1 + |α k|) * B by positivity,
        show 0 ≤ B + |γ k| * (K_H * B + Real.sqrt 2 * (Real.sqrt 2 * 1 + 1 / 2)) by positivity,
        show 0 ≤ |1 - θ k| * B +
          |θ k| * (B + 1 / 2 + (Real.sqrt 2 + 1 / 2) * (Real.sqrt 2 * B)) by positivity]
    have h3 : ‖(witnessState α β γ θ (k + 1) ω).2.2.1‖ ≤ B' := by
      change ‖stepZ (witnessState α β γ θ k ω).2.2.1
        (liftedDirS (witnessP k ω) (witnessState α β γ θ k ω).2.2.1
          (witnessUTildeYFn (witnessP k ω) (ω (.noise k 1)))
          (witnessHTildeFn (witnessP k ω) (ω (.noise k 3)))
          (layerProbeU (witnessProbe k ω)) (layerProbeXi (witnessProbe k ω))) (γ k)‖ ≤ B'
      have huty : ‖witnessUTildeYFn (witnessP k ω) (ω (.noise k 1))‖ ≤ Real.sqrt 2 * 1 + 1 / 2 := by
        dsimp only [witnessUTildeYFn]
        refine (norm_add_le _ _).trans ?_
        have hns := norm_rademacher_smul_witnessUf2 (ω (.noise k 1))
        have hc := (hP_comp witnessE0).trans_eq (by rw [norm_witnessE0])
        linarith
      have hPU : ‖projLift (witnessP k ω) (witnessUTildeYFn (witnessP k ω) (ω (.noise k 1)))‖ ≤
          Real.sqrt 2 * (Real.sqrt 2 * 1 + 1 / 2) :=
        (hP_lift _).trans (mul_le_mul_of_nonneg_left huty (Real.sqrt_nonneg _))
      have hHCorr : ‖multilayerCorrHVP (witnessP k ω) (witnessState α β γ θ k ω).2.2.1
            (witnessHTildeFn (witnessP k ω) (ω (.noise k 3)))
            (layerProbeU (witnessProbe k ω)) (layerProbeXi (witnessProbe k ω))‖ ≤ K_H * B :=
        (norm_multilayerCorrHVP_witnessHTildeFn_le (witnessO k ω) _ _ _).trans
          (mul_le_mul_of_nonneg_left hz hK_H)
      have hS : ‖liftedDirS (witnessP k ω) (witnessState α β γ θ k ω).2.2.1
            (witnessUTildeYFn (witnessP k ω) (ω (.noise k 1)))
            (witnessHTildeFn (witnessP k ω) (ω (.noise k 3)))
            (layerProbeU (witnessProbe k ω)) (layerProbeXi (witnessProbe k ω))‖ ≤
          K_H * B + Real.sqrt 2 * (Real.sqrt 2 * 1 + 1 / 2) := by
        rw [liftedDirS_def]
        exact (norm_sub_le _ _).trans (add_le_add hHCorr hPU)
      have hZ : ‖stepZ (witnessState α β γ θ k ω).2.2.1
            (liftedDirS (witnessP k ω) (witnessState α β γ θ k ω).2.2.1
              (witnessUTildeYFn (witnessP k ω) (ω (.noise k 1)))
              (witnessHTildeFn (witnessP k ω) (ω (.noise k 3)))
              (layerProbeU (witnessProbe k ω)) (layerProbeXi (witnessProbe k ω)))
            (γ k)‖ ≤
          B + |γ k| * (K_H * B + Real.sqrt 2 * (Real.sqrt 2 * 1 + 1 / 2)) := by
        rw [stepZ_def]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add hz (mul_le_mul_of_nonneg_left hS (abs_nonneg _))
      dsimp only [B']
      linarith [show 0 ≤ (1 + |α k|) * B by positivity,
        show 0 ≤ B + |β k| * (Real.sqrt 2 * (Real.sqrt 2 * (2 * B) + 1 / 2)) by positivity,
        show 0 ≤ |1 - θ k| * B +
          |θ k| * (B + 1 / 2 + (Real.sqrt 2 + 1 / 2) * (Real.sqrt 2 * B)) by positivity]
    have h4 : ‖(witnessState α β γ θ (k + 1) ω).2.2.2‖ ≤ B' := by
      change ‖stepH (witnessState α β γ θ k ω).2.2.2
        (liftedDirW (witnessP k ω) (witnessState α β γ θ k ω).2.2.1
          (witnessUTildeXFn (witnessState α β γ θ k ω).1 (ω (.noise k 0)))
          (witnessJTildeFn (witnessP k ω) (ω (.noise k 4)))) (θ k)‖ ≤ B'
      have hutx : ‖witnessUTildeXFn (witnessState α β γ θ k ω).1 (ω (.noise k 0))‖ ≤ B + 1 / 2 := by
        dsimp only [witnessUTildeXFn]
        refine (norm_add_le _ _).trans ?_
        have hns := norm_rademacher_smul_witnessUf1 (ω (.noise k 0))
        linarith
      have hJT : ‖witnessJTildeFn (witnessP k ω) (ω (.noise k 4))
            (projCompress (witnessP k ω) (witnessState α β γ θ k ω).2.2.1)‖ ≤
          (Real.sqrt 2 + 1 / 2) * (Real.sqrt 2 * B) :=
        (norm_witnessJTildeFn_apply_le (witnessO k ω) _ _).trans
          (mul_le_mul_of_nonneg_left ((hP_comp _).trans (mul_le_mul_of_nonneg_left hz
            (Real.sqrt_nonneg _))) (by positivity))
      have hW : ‖liftedDirW (witnessP k ω) (witnessState α β γ θ k ω).2.2.1
            (witnessUTildeXFn (witnessState α β γ θ k ω).1 (ω (.noise k 0)))
            (witnessJTildeFn (witnessP k ω) (ω (.noise k 4)))‖ ≤
          B + 1 / 2 + (Real.sqrt 2 + 1 / 2) * (Real.sqrt 2 * B) := by
        rw [liftedDirW_def]
        exact (norm_sub_le _ _).trans (by linarith)
      have hH : ‖stepH (witnessState α β γ θ k ω).2.2.2
            (liftedDirW (witnessP k ω) (witnessState α β γ θ k ω).2.2.1
              (witnessUTildeXFn (witnessState α β γ θ k ω).1 (ω (.noise k 0)))
              (witnessJTildeFn (witnessP k ω) (ω (.noise k 4))))
            (θ k)‖ ≤
          |1 - θ k| * B + |θ k| * (B + 1 / 2 + (Real.sqrt 2 + 1 / 2) * (Real.sqrt 2 * B)) := by
        rw [stepH_def]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact add_le_add (mul_le_mul_of_nonneg_left hh (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hW (abs_nonneg _))
      dsimp only [B']
      linarith [show 0 ≤ (1 + |α k|) * B by positivity,
        show 0 ≤ B + |β k| * (Real.sqrt 2 * (Real.sqrt 2 * (2 * B) + 1 / 2)) by positivity,
        show 0 ≤ B + |γ k| * (K_H * B + Real.sqrt 2 * (Real.sqrt 2 * 1 + 1 / 2)) by positivity]
    exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _),
      h3.trans (le_max_left _ _), h4.trans (le_max_left _ _)⟩

end WitnessConstruction

end Papers.arxiv_2605_10288

end
