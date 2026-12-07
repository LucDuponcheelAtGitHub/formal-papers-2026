module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentinian Lungu, Anish Dhir, Mark van der
   Wilk, Ioannis Kontoyiannis, "The relative value of interventional and observational samples
   in Bayesian Causal Linear Gaussian Models", arXiv:2603.26460,
   https://arxiv.org/abs/2603.26460. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2603_26460.FisherInformation
public import Papers.arxiv_2603_26460.MLEAndConsistency

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
import Mathlib.Topology.Instances.Matrix

/-!
# Laplace Regularity Conditions and Hessian Limits (`arXiv:2603.26460`)

Lean 4 formalization (under standard Lean axioms, without `sorry`) of the Kass--Tierney--Kadane
Laplace regularity conditions (i)--(iii) for observational and mixed log-likelihoods, exact
second Fréchet derivative (Hessian) identities for observational and interventional log-likelihoods,
the sign-change counterexample for Lemma A.3 (iii), and the almost-sure convergence
of mixed normalized negative Hessians and their determinants to the mixed Fisher information
matrices under `S3` in `arXiv:2603.26460`.

## Main declarations

- **Regularity (i)**: `prod_obsDensity_pos`, `prod_mixDensity_pos`, `contDiffOn_obsLogLik_S1`,
  `contDiffOn_obsLogLik_S2`, `contDiffOn_obsLogLik_S3`, `contDiffOn_mixLogLik_S1`,
  `contDiffOn_mixLogLik_S2`, `contDiffOn_mixLogLik_S3`.
- **Regularity (ii)**: `ae_eventually_bound_iteratedFDeriv_obsLogLik_S1`,
  `ae_eventually_bound_iteratedFDeriv_obsLogLik_S2`,
  `ae_eventually_bound_iteratedFDeriv_obsLogLik_S3`.
- **Regularity (iii) & boundary witness**: `obsHessian1`, `obsHessian2`, `obsHessian3`,
  `det_obsHessian1_at_MLE_coords`, `det_obsHessian1_at_MLE`, `exists_det_obsHessian1_pos`,
  `iteratedFDeriv_two_obsLogLik_S1_eq`, `iteratedFDeriv_two_obsLogLik_S2_eq`,
  `iteratedFDeriv_two_obsLogLik_S3_eq`, `ae_eventually_exists_ball_negDef_obsHessian_S1`,
  `ae_eventually_exists_ball_negDef_obsHessian_S2`,
  `ae_eventually_exists_ball_negDef_obsHessian_S3`.
- **Interventional & mixed Hessians (Appendix F, Eqs. (55)–(57))**:
  `intHessian1`, `intHessian2`, `intHessian3`, `iteratedFDeriv_two_intLogLik_S1_eq`,
  `iteratedFDeriv_two_intLogLik_S2_eq`, `iteratedFDeriv_two_intLogLik_S3_eq`,
  `ae_tendsto_neg_mixHessian_S1`, `ae_tendsto_neg_mixHessian_S2`, `ae_tendsto_neg_mixHessian_S3`,
  `ae_tendsto_det_neg_mixHessian_S1`, `ae_tendsto_det_neg_mixHessian_S2`,
  `ae_tendsto_det_neg_mixHessian_S3`.

## Source correspondence & Formalization Notes

Corresponds to `arXiv:2603.26460` Appendix A (Lemma A.3 (i)–(iii),
`uai2026-template.tex:536–594`) and Appendix F (Eqs. (55)–(57),
`uai2026-template.tex:1058–1089`).
In Lemma A.3 (iii), the determinant of `obsHessian1` changes sign for
$\tau_1^2 > 2\hat{\tau}_1^2$ (`exists_det_obsHessian1_pos`), so negative-definiteness holds on some
sufficiently small ball $B_\epsilon(\theta_0)$ (`∃ ε > 0`); in 2D (`S3`), a negative-definite
Hessian has positive determinant. In Eq. (57) (`uai2026-template.tex:1088`), the exact determinant
limit has numerator $\eta$ rather than $1 - \eta$ (`ae_tendsto_det_neg_mixHessian_S3`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped BigOperators Matrix NNReal ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2603_26460

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | 0 => h0 | 1 => h1 | 2 => h2

private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i
  | 0 => h0 | 1 => h1

private lemma matrix_ext_fin3 {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B := by
  ext i j
  exact forall_fin3 (P := fun i ↦ ∀ j, A i j = B i j)
    (forall_fin3 h00 h01 h02) (forall_fin3 h10 h11 h12) (forall_fin3 h20 h21 h22) i j

private lemma matrix_ext_fin2 {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  exact forall_fin2 (P := fun i ↦ ∀ j, A i j = B i j)
    (forall_fin2 h00 h01) (forall_fin2 h10 h11) i j

private lemma tc {α : Type*} {l : Filter α} (c : ℝ) : Tendsto (fun _ : α ↦ c) l (𝓝 c) :=
  tendsto_const_nhds

/-! ### 1. Laplace Regularity Condition (i): Positivity and $C^6$ Smoothness -/

/-- Condition (i), positivity: the joint observational likelihood is strictly positive. -/
theorem prod_obsDensity_pos (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    0 < ∏ i ∈ Finset.range n, obsDensity S w τ₁Sq τ₂Sq (x i) :=
  Finset.prod_pos fun i _ ↦ obsDensity_pos S w hτ₁ hτ₂ (x i)

/-- Condition (i), mixed positivity: the joint observational-interventional likelihood is strictly
positive everywhere on the positive-variance parameter domain. -/
theorem prod_mixDensity_pos (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (m : ℕ) :
    0 < (∏ i ∈ Finset.range n, obsDensity S w τ₁Sq τ₂Sq (x i)) *
        (∏ j ∈ Finset.range m, intervDensity S w τ₁Sq y (y₁ j)) :=
  mul_pos (prod_obsDensity_pos S w hτ₁ hτ₂ x n)
    (Finset.prod_pos fun j _ ↦ intervDensity_pos S w hτ₁ y (y₁ j))

private lemma contDiffOn_proj3 (i : Fin 3) :
    ContDiffOn ℝ ⊤ (fun θ : EuclideanSpace ℝ (Fin 3) ↦ θ i) paramDomain3 :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn

private lemma contDiffOn_proj2 (i : Fin 2) :
    ContDiffOn ℝ ⊤ (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ i) paramDomain2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn

private lemma contDiffOn_log_proj3 (i : Fin 3) (hi : i = 1 ∨ i = 2) :
    ContDiffOn ℝ ⊤ (fun θ : EuclideanSpace ℝ (Fin 3) ↦ Real.log (θ i)) paramDomain3 :=
  (contDiffOn_proj3 i).log fun θ hθ ↦ by
    rw [mem_paramDomain3] at hθ; rcases hi with rfl | rfl <;> [exact hθ.1.ne'; exact hθ.2.ne']

private lemma contDiffOn_log_proj2 (i : Fin 2) :
    ContDiffOn ℝ ⊤ (fun θ : EuclideanSpace ℝ (Fin 2) ↦ Real.log (θ i)) paramDomain2 :=
  (contDiffOn_proj2 i).log fun θ hθ ↦ by
    rw [mem_paramDomain2] at hθ; fin_cases i <;> [exact hθ.1.ne'; exact hθ.2.ne']

private lemma contDiffOn_inv_proj3 (i : Fin 3) (hi : i = 1 ∨ i = 2) :
    ContDiffOn ℝ ⊤ (fun θ : EuclideanSpace ℝ (Fin 3) ↦ (θ i)⁻¹) paramDomain3 :=
  (contDiffOn_proj3 i).inv fun θ hθ ↦ by
    rw [mem_paramDomain3] at hθ; rcases hi with rfl | rfl <;> [exact hθ.1.ne'; exact hθ.2.ne']

private lemma contDiffOn_inv_proj2 (i : Fin 2) :
    ContDiffOn ℝ ⊤ (fun θ : EuclideanSpace ℝ (Fin 2) ↦ (θ i)⁻¹) paramDomain2 :=
  (contDiffOn_proj2 i).inv fun θ hθ ↦ by
    rw [mem_paramDomain2] at hθ; fin_cases i <;> [exact hθ.1.ne'; exact hθ.2.ne']

private lemma contDiffOn_of_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : Set E} (hf : ContDiffOn ℝ ⊤ f s) : ContDiffOn ℝ 6 f s :=
  hf.of_le (by norm_num)

private def quadLog3 (c₀ b₁ b₂ a₁ a₁₂ a₂ d₁ d₁₂ d₂ : ℝ)
    (θ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  c₀ - b₁ * Real.log (θ 1) - b₂ * Real.log (θ 2) -
    (a₁ - 2 * θ 0 * a₁₂ + θ 0 ^ 2 * a₂) / (2 * θ 1) -
    (d₁ - 2 * θ 0 * d₁₂ + θ 0 ^ 2 * d₂) / (2 * θ 2)

private def quadLog2 (c₀ b₀ b₁ a₀ a₁ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  c₀ - b₀ * Real.log (θ 0) - b₁ * Real.log (θ 1) - a₀ / (2 * θ 0) - a₁ / (2 * θ 1)

private lemma contDiffOn_quadLog3 (c₀ b₁ b₂ a₁ a₁₂ a₂ d₁ d₁₂ d₂ : ℝ) :
    ContDiffOn ℝ 6 (quadLog3 c₀ b₁ b₂ a₁ a₁₂ a₂ d₁ d₁₂ d₂) paramDomain3 := by
  have p0 := contDiffOn_proj3 0
  have i1 := contDiffOn_inv_proj3 1 (Or.inl rfl)
  have i2 := contDiffOn_inv_proj3 2 (Or.inr rfl)
  have q1 := ((contDiffOn_const (c := a₁)).sub
    (((contDiffOn_const (c := 2)).mul p0).mul (contDiffOn_const (c := a₁₂)))).add
    ((p0.pow 2).mul (contDiffOn_const (c := a₂)))
  have q2 := ((contDiffOn_const (c := d₁)).sub
    (((contDiffOn_const (c := 2)).mul p0).mul (contDiffOn_const (c := d₁₂)))).add
    ((p0.pow 2).mul (contDiffOn_const (c := d₂)))
  refine (contDiffOn_of_top (((((contDiffOn_const (c := c₀)).sub
    ((contDiffOn_const (c := b₁)).mul (contDiffOn_log_proj3 1 (Or.inl rfl)))).sub
    ((contDiffOn_const (c := b₂)).mul (contDiffOn_log_proj3 2 (Or.inr rfl)))).sub
    (q1.mul ((contDiffOn_const (c := (2 : ℝ)⁻¹)).mul i1))).sub
    (q2.mul ((contDiffOn_const (c := (2 : ℝ)⁻¹)).mul i2)))).congr fun θ hθ ↦ ?_
  rw [mem_paramDomain3] at hθ; dsimp only [quadLog3]
  field_simp [hθ.1.ne', hθ.2.ne']

private lemma contDiffOn_quadLog2 (c₀ b₀ b₁ a₀ a₁ : ℝ) :
    ContDiffOn ℝ 6 (quadLog2 c₀ b₀ b₁ a₀ a₁) paramDomain2 := by
  refine (contDiffOn_of_top (((((contDiffOn_const (c := c₀)).sub
    ((contDiffOn_const (c := b₀)).mul (contDiffOn_log_proj2 0))).sub
    ((contDiffOn_const (c := b₁)).mul (contDiffOn_log_proj2 1))).sub
    ((contDiffOn_const (c := a₀ / 2)).mul (contDiffOn_inv_proj2 0))).sub
    ((contDiffOn_const (c := a₁ / 2)).mul (contDiffOn_inv_proj2 1)))).congr fun θ hθ ↦ ?_
  rw [mem_paramDomain2] at hθ; dsimp only [quadLog2]
  field_simp [hθ.1.ne', hθ.2.ne']

/-- Condition (i), $C^6$ smoothness for `obsLogLik .S1` on `paramDomain3`. -/
theorem contDiffOn_obsLogLik_S1 (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    ContDiffOn ℝ 6 (fun θ : EuclideanSpace ℝ (Fin 3) ↦ obsLogLik .S1 (θ 0) (θ 1) (θ 2) x n)
      paramDomain3 :=
  (contDiffOn_quadLog3 (-(n : ℝ) * Real.log (2 * π)) ((n : ℝ) / 2) ((n : ℝ) / 2)
    (suffS1X x n) (suffS12X x n) (suffS2X x n) (suffS2X x n) 0 0).congr fun θ hθ ↦ by
    rw [mem_paramDomain3] at hθ; dsimp only [quadLog3]
    rw [obsLogLik_S1_eq (θ 0) hθ.1 hθ.2 x n, Real.log_mul hθ.1.ne' hθ.2.ne']; ring

/-- Condition (i), $C^6$ smoothness for `obsLogLik .S2` on `paramDomain3`. -/
theorem contDiffOn_obsLogLik_S2 (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    ContDiffOn ℝ 6 (fun θ : EuclideanSpace ℝ (Fin 3) ↦ obsLogLik .S2 (θ 0) (θ 1) (θ 2) x n)
      paramDomain3 :=
  (contDiffOn_quadLog3 (-(n : ℝ) * Real.log (2 * π)) ((n : ℝ) / 2) ((n : ℝ) / 2)
    (suffS1X x n) 0 0 (suffS2X x n) (suffS12X x n) (suffS1X x n)).congr fun θ hθ ↦ by
    rw [mem_paramDomain3] at hθ; dsimp only [quadLog3]
    rw [obsLogLik_S2_eq (θ 0) hθ.1 hθ.2 x n, Real.log_mul hθ.1.ne' hθ.2.ne']; ring

/-- Condition (i), $C^6$ smoothness for `obsLogLik .S3` on `paramDomain2`. -/
theorem contDiffOn_obsLogLik_S3 (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    ContDiffOn ℝ 6 (fun θ : EuclideanSpace ℝ (Fin 2) ↦ obsLogLik .S3 0 (θ 0) (θ 1) x n)
      paramDomain2 :=
  (contDiffOn_quadLog2 (-(n : ℝ) * Real.log (2 * π)) ((n : ℝ) / 2) ((n : ℝ) / 2)
    (suffS1X x n) (suffS2X x n)).congr fun θ hθ ↦ by
    rw [mem_paramDomain2] at hθ; dsimp only [quadLog2]
    rw [obsLogLik_S3_eq 0 hθ.1 hθ.2 x n, Real.log_mul hθ.1.ne' hθ.2.ne']; ring

/-- Condition (i), $C^6$ smoothness for `mixLogLik .S1` on `paramDomain3`. -/
theorem contDiffOn_mixLogLik_S1 (y : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (y₁ : ℕ → ℝ) (m : ℕ) :
    ContDiffOn ℝ 6 (fun θ : EuclideanSpace ℝ (Fin 3) ↦ mixLogLik .S1 (θ 0) (θ 1) (θ 2) y x n y₁ m)
      paramDomain3 :=
  (contDiffOn_quadLog3 (-((n : ℝ) + m / 2) * Real.log (2 * π)) (((n : ℝ) + m) / 2) ((n : ℝ) / 2)
    (suffS1X x n + suffS1Y y₁ m) (suffS12X x n + suffS12Y y₁ y m) (suffS2X x n + suffS2Y y m)
    (suffS2X x n) 0 0).congr fun θ hθ ↦ by
    rw [mem_paramDomain3] at hθ; dsimp only [quadLog3]
    rw [mixLogLik_S1_eq (θ 0) hθ.1 hθ.2 y x n y₁ m]; ring

/-- Condition (i), $C^6$ smoothness for `mixLogLik .S2` on `paramDomain3`. -/
theorem contDiffOn_mixLogLik_S2 (y : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (y₁ : ℕ → ℝ) (m : ℕ) :
    ContDiffOn ℝ 6 (fun θ : EuclideanSpace ℝ (Fin 3) ↦ mixLogLik .S2 (θ 0) (θ 1) (θ 2) y x n y₁ m)
      paramDomain3 :=
  (contDiffOn_quadLog3 (-((n : ℝ) + m / 2) * Real.log (2 * π)) (((n : ℝ) + m) / 2) ((n : ℝ) / 2)
    (suffS1X x n + suffS1Y y₁ m) 0 0 (suffS2X x n) (suffS12X x n) (suffS1X x n)).congr
    fun θ hθ ↦ by
      rw [mem_paramDomain3] at hθ; dsimp only [quadLog3]
      rw [mixLogLik_S2_eq (θ 0) hθ.1 hθ.2 y x n y₁ m]; ring

/-- Condition (i), $C^6$ smoothness for `mixLogLik .S3` on `paramDomain2`. -/
theorem contDiffOn_mixLogLik_S3 (y : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (y₁ : ℕ → ℝ) (m : ℕ) :
    ContDiffOn ℝ 6 (fun θ : EuclideanSpace ℝ (Fin 2) ↦ mixLogLik .S3 0 (θ 0) (θ 1) y x n y₁ m)
      paramDomain2 :=
  (contDiffOn_quadLog2 (-((n : ℝ) + m / 2) * Real.log (2 * π)) (((n : ℝ) + m) / 2) ((n : ℝ) / 2)
    (suffS1X x n + suffS1Y y₁ m) (suffS2X x n)).congr fun θ hθ ↦ by
    rw [mem_paramDomain2] at hθ; dsimp only [quadLog2]
    rw [mixLogLik_S3_eq 0 hθ.1 hθ.2 y x n y₁ m]

/-! ### 2. Laplace Regularity Condition (ii): Almost-Sure Uniform $C^6$ Derivative Bounds -/

private lemma norm_iteratedFDeriv_add_mul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (a : ℝ) {d : ℕ} {θ : E} (hf : ContDiffAt ℝ d f θ) (hg : ContDiffAt ℝ d g θ) :
    ‖iteratedFDeriv ℝ d (fun y ↦ f y + a * g y) θ‖ ≤
      ‖iteratedFDeriv ℝ d f θ‖ + |a| * ‖iteratedFDeriv ℝ d g θ‖ := by
  have hsm : ContDiffAt ℝ d (a • g) θ := hg.const_smul a
  have heq : (fun y ↦ f y + a * g y) = (f + a • g) := rfl
  rw [heq, iteratedFDeriv_add_apply hf hsm, iteratedFDeriv_const_smul_apply hg]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])

private lemma contDiffAt_add_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (a : ℝ) {d : ℕ} {θ : E} (hf : ContDiffAt ℝ d f θ) (hg : ContDiffAt ℝ d g θ) :
    ContDiffAt ℝ d (fun y ↦ f y + a * g y) θ :=
  hf.add (hg.const_smul a)

private lemma eventually_abs_le_of_tendsto {f : ℕ → ℝ} {a : ℝ} (hf : Tendsto f atTop (𝓝 a)) :
    ∀ᶠ n in atTop, |f n| ≤ |a| + 1 :=
  (hf.eventually (Metric.ball_mem_nhds a zero_lt_one)).mono fun n hn ↦ by
    rw [Real.dist_eq] at hn; linarith [abs_sub_abs_le_abs_sub (f n) a]

private lemma exists_closedBall_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : ContDiffOn ℝ 6 f U)
    (θ₀ : E) (r : ℝ) (hsub : Metric.closedBall θ₀ r ⊆ U) :
    ∃ B ≥ 0, ∀ d : ℕ, d ≤ 6 → ∀ θ ∈ Metric.closedBall θ₀ r, ‖iteratedFDeriv ℝ d f θ‖ ≤ B := by
  have hcb : ∀ d : ℕ, ∃ B ≥ 0, d ≤ 6 → ∀ θ ∈ Metric.closedBall θ₀ r,
      ‖iteratedFDeriv ℝ d f θ‖ ≤ B := fun d ↦ by
    by_cases hd : d ≤ 6
    · have hcont : ContinuousOn (fun θ ↦ ‖iteratedFDeriv ℝ d f θ‖) (Metric.closedBall θ₀ r) :=
        ((ContinuousOn.continuousOn_iteratedFDeriv hf hU (mod_cast hd)).norm).mono hsub
      obtain ⟨B, hB⟩ := (isCompact_closedBall θ₀ r).exists_bound_of_continuousOn hcont
      exact ⟨max B 0, le_max_right _ _, fun _ θ hθ ↦ by
        have := hB θ hθ; rw [Real.norm_of_nonneg (norm_nonneg _)] at this
        exact this.trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hd⟩
  choose B hB0 hB using hcb
  exact ⟨∑ d ∈ Finset.range 7, B d, Finset.sum_nonneg fun d _ ↦ hB0 d, fun d hd θ hθ ↦
    (hB d hd θ hθ).trans (Finset.single_le_sum (fun k _ ↦ hB0 k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)))⟩

private lemma iteratedFDeriv_congr_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {f g : E → ℝ} (heq : Set.EqOn f g U) {d : ℕ} {θ : E}
    (hθ : θ ∈ U) : iteratedFDeriv ℝ d f θ = iteratedFDeriv ℝ d g θ := by
  have hev : f =ᶠ[𝓝 θ] g := eventually_of_mem (hU.mem_nhds hθ) heq
  rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
  exact (hev.filter_mono inf_le_left).iteratedFDerivWithin_eq (heq hθ) d

private lemma ball_subset_paramDomain3 (w₀ : ℝ) {τ₁₀ τ₂₀ : ℝ} (hτ₁₀ : 0 < τ₁₀) (hτ₂₀ : 0 < τ₂₀) :
    Metric.closedBall (toVec3 (w₀, τ₁₀, τ₂₀)) (min (τ₁₀ / 2) (τ₂₀ / 2)) ⊆ paramDomain3 := by
  intro θ hθ; rw [mem_paramDomain3]
  set θ₀ := toVec3 (w₀, τ₁₀, τ₂₀)
  have h1 : |θ 1 - θ₀ 1| ≤ min (τ₁₀ / 2) (τ₂₀ / 2) :=
    (PiLp.norm_apply_le (θ - θ₀) 1).trans (Metric.mem_closedBall.mp hθ)
  have h2 : |θ 2 - θ₀ 2| ≤ min (τ₁₀ / 2) (τ₂₀ / 2) :=
    (PiLp.norm_apply_le (θ - θ₀) 2).trans (Metric.mem_closedBall.mp hθ)
  simp only [θ₀, toVec3_apply_one, toVec3_apply_two] at h1 h2
  exact ⟨by linarith [(abs_le.mp h1).1, min_le_left (τ₁₀ / 2) (τ₂₀ / 2)],
    by linarith [(abs_le.mp h2).1, min_le_right (τ₁₀ / 2) (τ₂₀ / 2)]⟩

private lemma ae_bound_linearComb4 (w₀ : ℝ) {τ₁₀ τ₂₀ : ℝ} (hτ₁₀ : 0 < τ₁₀) (hτ₂₀ : 0 < τ₂₀)
    (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    {f₀ f₁ f₂ f₃ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf₀ : ContDiffOn ℝ 6 f₀ paramDomain3) (hf₁ : ContDiffOn ℝ 6 f₁ paramDomain3)
    (hf₂ : ContDiffOn ℝ 6 f₂ paramDomain3) (hf₃ : ContDiffOn ℝ 6 f₃ paramDomain3)
    {F : (ℕ → EuclideanSpace ℝ (Fin 2)) → ℕ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF : ∀ x n, 0 < n → Set.EqOn (F x n) (fun θ' ↦ f₀ θ' + (suffS1X x n / n) * f₁ θ' +
      (suffS12X x n / n) * f₂ θ' + (suffS2X x n / n) * f₃ θ') paramDomain3) :
    ∃ ε > 0, ∃ M : ℝ, Metric.ball (toVec3 (w₀, τ₁₀, τ₂₀)) ε ⊆ paramDomain3 ∧
      ∀ᵐ x ∂obsProductLaw S w τ₁Sq τ₂Sq, ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, d ≤ 6 →
        ∀ θ ∈ Metric.ball (toVec3 (w₀, τ₁₀, τ₂₀)) ε, ‖iteratedFDeriv ℝ d (F x n) θ‖ ≤ M := by
  set θ₀ := toVec3 (w₀, τ₁₀, τ₂₀); set ε := min (τ₁₀ / 2) (τ₂₀ / 2)
  have hε : 0 < ε := lt_min (half_pos hτ₁₀) (half_pos hτ₂₀)
  have hcb := ball_subset_paramDomain3 w₀ hτ₁₀ hτ₂₀
  obtain ⟨B₀, _, hB₀⟩ := exists_closedBall_bound isOpen_paramDomain3 hf₀ θ₀ ε hcb
  obtain ⟨B₁, _, hB₁⟩ := exists_closedBall_bound isOpen_paramDomain3 hf₁ θ₀ ε hcb
  obtain ⟨B₂, _, hB₂⟩ := exists_closedBall_bound isOpen_paramDomain3 hf₂ θ₀ ε hcb
  obtain ⟨B₃, _, hB₃⟩ := exists_closedBall_bound isOpen_paramDomain3 hf₃ θ₀ ε hcb
  let m₁ := obsCov S w τ₁Sq τ₂Sq 0 0; let m₂ := obsCov S w τ₁Sq τ₂Sq 1 1
  let m₁₂ := obsCov S w τ₁Sq τ₂Sq 0 1
  refine ⟨ε, hε, B₀ + (|m₁| + 1) * B₁ + (|m₁₂| + 1) * B₂ + (|m₂| + 1) * B₃,
    Metric.ball_subset_closedBall.trans hcb, ?_⟩
  filter_upwards [ae_tendsto_obsSuffStats S w hτ₁.le hτ₂.le] with x ⟨hx1, hx2, hx12⟩
  filter_upwards [eventually_gt_atTop 0, eventually_abs_le_of_tendsto hx1,
    eventually_abs_le_of_tendsto hx2, eventually_abs_le_of_tendsto hx12]
    with n hn0 hn1 hn2 hn12 d hd θ hθ
  have hθcb : θ ∈ Metric.closedBall θ₀ ε := Metric.ball_subset_closedBall hθ
  have hθU : θ ∈ paramDomain3 := hcb hθcb
  have hnh : paramDomain3 ∈ 𝓝 θ := isOpen_paramDomain3.mem_nhds hθU
  rw [iteratedFDeriv_congr_open isOpen_paramDomain3 (hF x n hn0) hθU]
  have hd6 : (d : WithTop ℕ∞) ≤ 6 := mod_cast hd
  have ha₀ := (hf₀.contDiffAt hnh).of_le hd6
  have ha₁ := (hf₁.contDiffAt hnh).of_le hd6
  have ha₂ := (hf₂.contDiffAt hnh).of_le hd6
  have ha₃ := (hf₃.contDiffAt hnh).of_le hd6
  have h01 := contDiffAt_add_mul (suffS1X x n / n) ha₀ ha₁
  have h012 := contDiffAt_add_mul (suffS12X x n / n) h01 ha₂
  linarith [norm_iteratedFDeriv_add_mul_le (suffS2X x n / n) h012 ha₃,
    norm_iteratedFDeriv_add_mul_le (suffS12X x n / n) h01 ha₂,
    norm_iteratedFDeriv_add_mul_le (suffS1X x n / n) ha₀ ha₁,
    hB₀ d hd θ hθcb, mul_le_mul hn1 (hB₁ d hd θ hθcb) (norm_nonneg _) (by positivity),
    mul_le_mul hn12 (hB₂ d hd θ hθcb) (norm_nonneg _) (by positivity),
    mul_le_mul hn2 (hB₃ d hd θ hθcb) (norm_nonneg _) (by positivity)]

/-- Condition (ii) for `obsLogLik .S1`: almost-sure uniform $C^6$ derivative bound on a ball
around any `θ₀ ∈ paramDomain3` under any generating law `(S, w, τ₁Sq, τ₂Sq)`. -/
theorem ae_eventually_bound_iteratedFDeriv_obsLogLik_S1 (w₀ : ℝ) {τ₁₀ τ₂₀ : ℝ}
    (hτ₁₀ : 0 < τ₁₀) (hτ₂₀ : 0 < τ₂₀) (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    ∃ ε > 0, ∃ M : ℝ, Metric.ball (toVec3 (w₀, τ₁₀, τ₂₀)) ε ⊆ paramDomain3 ∧
      ∀ᵐ x ∂obsProductLaw S w τ₁Sq τ₂Sq, ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, d ≤ 6 →
        ∀ θ ∈ Metric.ball (toVec3 (w₀, τ₁₀, τ₂₀)) ε,
          ‖iteratedFDeriv ℝ d (fun θ' : EuclideanSpace ℝ (Fin 3) ↦
            (n : ℝ)⁻¹ * obsLogLik .S1 (θ' 0) (θ' 1) (θ' 2) x n) θ‖ ≤ M :=
  ae_bound_linearComb4 w₀ hτ₁₀ hτ₂₀ S w hτ₁ hτ₂
    (contDiffOn_quadLog3 (-Real.log (2 * π)) (1 / 2) (1 / 2) 0 0 0 0 0 0)
    (contDiffOn_quadLog3 0 0 0 1 0 0 0 0 0)
    (contDiffOn_quadLog3 0 0 0 0 1 0 0 0 0)
    (contDiffOn_quadLog3 0 0 0 0 0 1 1 0 0)
    fun x n hn0 θ' hθ' ↦ by
      rw [mem_paramDomain3] at hθ'; dsimp only [quadLog3]
      have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn0).ne'
      rw [obsLogLik_S1_eq (θ' 0) hθ'.1 hθ'.2 x n, Real.log_mul hθ'.1.ne' hθ'.2.ne']
      field_simp [hn', hθ'.1.ne', hθ'.2.ne']; ring

/-- Condition (ii) for `obsLogLik .S2` on `paramDomain3`. -/
theorem ae_eventually_bound_iteratedFDeriv_obsLogLik_S2 (w₀ : ℝ) {τ₁₀ τ₂₀ : ℝ}
    (hτ₁₀ : 0 < τ₁₀) (hτ₂₀ : 0 < τ₂₀) (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    ∃ ε > 0, ∃ M : ℝ, Metric.ball (toVec3 (w₀, τ₁₀, τ₂₀)) ε ⊆ paramDomain3 ∧
      ∀ᵐ x ∂obsProductLaw S w τ₁Sq τ₂Sq, ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, d ≤ 6 →
        ∀ θ ∈ Metric.ball (toVec3 (w₀, τ₁₀, τ₂₀)) ε,
          ‖iteratedFDeriv ℝ d (fun θ' : EuclideanSpace ℝ (Fin 3) ↦
            (n : ℝ)⁻¹ * obsLogLik .S2 (θ' 0) (θ' 1) (θ' 2) x n) θ‖ ≤ M :=
  ae_bound_linearComb4 w₀ hτ₁₀ hτ₂₀ S w hτ₁ hτ₂
    (contDiffOn_quadLog3 (-Real.log (2 * π)) (1 / 2) (1 / 2) 0 0 0 0 0 0)
    (contDiffOn_quadLog3 0 0 0 1 0 0 0 0 1)
    (contDiffOn_quadLog3 0 0 0 0 0 0 0 1 0)
    (contDiffOn_quadLog3 0 0 0 0 0 0 1 0 0)
    fun x n hn0 θ' hθ' ↦ by
      rw [mem_paramDomain3] at hθ'; dsimp only [quadLog3]
      have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn0).ne'
      rw [obsLogLik_S2_eq (θ' 0) hθ'.1 hθ'.2 x n, Real.log_mul hθ'.1.ne' hθ'.2.ne']
      field_simp [hn', hθ'.1.ne', hθ'.2.ne']; ring

/-- Condition (ii) for `obsLogLik .S3` on `paramDomain2`. -/
theorem ae_eventually_bound_iteratedFDeriv_obsLogLik_S3 {τ₁₀ τ₂₀ : ℝ}
    (hτ₁₀ : 0 < τ₁₀) (hτ₂₀ : 0 < τ₂₀) (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    ∃ ε > 0, ∃ M : ℝ, Metric.ball (toVec2 (τ₁₀, τ₂₀)) ε ⊆ paramDomain2 ∧
      ∀ᵐ x ∂obsProductLaw S w τ₁Sq τ₂Sq, ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, d ≤ 6 →
        ∀ θ ∈ Metric.ball (toVec2 (τ₁₀, τ₂₀)) ε,
          ‖iteratedFDeriv ℝ d (fun θ' : EuclideanSpace ℝ (Fin 2) ↦
            (n : ℝ)⁻¹ * obsLogLik .S3 0 (θ' 0) (θ' 1) x n) θ‖ ≤ M := by
  set θ₀ := toVec2 (τ₁₀, τ₂₀); set ε := min (τ₁₀ / 2) (τ₂₀ / 2)
  have hε : 0 < ε := lt_min (half_pos hτ₁₀) (half_pos hτ₂₀)
  have hcb_sub : Metric.closedBall θ₀ ε ⊆ paramDomain2 := fun θ hθ ↦ by
    rw [mem_paramDomain2]
    have h0 : |θ 0 - θ₀ 0| ≤ ε :=
      (PiLp.norm_apply_le (θ - θ₀) 0).trans (Metric.mem_closedBall.mp hθ)
    have h1 : |θ 1 - θ₀ 1| ≤ ε :=
      (PiLp.norm_apply_le (θ - θ₀) 1).trans (Metric.mem_closedBall.mp hθ)
    simp only [θ₀, toVec2_apply_zero, toVec2_apply_one] at h0 h1
    exact ⟨by linarith [(abs_le.mp h0).1, min_le_left (τ₁₀ / 2) (τ₂₀ / 2)],
      by linarith [(abs_le.mp h1).1, min_le_right (τ₁₀ / 2) (τ₂₀ / 2)]⟩
  have hf₀ := contDiffOn_quadLog2 (-Real.log (2 * π)) (1 / 2) (1 / 2) 0 0
  have hf₁ := contDiffOn_quadLog2 0 0 0 1 0
  have hf₂ := contDiffOn_quadLog2 0 0 0 0 1
  obtain ⟨B₀, _, hB₀⟩ := exists_closedBall_bound isOpen_paramDomain2 hf₀ θ₀ ε hcb_sub
  obtain ⟨B₁, _, hB₁⟩ := exists_closedBall_bound isOpen_paramDomain2 hf₁ θ₀ ε hcb_sub
  obtain ⟨B₂, _, hB₂⟩ := exists_closedBall_bound isOpen_paramDomain2 hf₂ θ₀ ε hcb_sub
  let m₁ := obsCov S w τ₁Sq τ₂Sq 0 0; let m₂ := obsCov S w τ₁Sq τ₂Sq 1 1
  refine ⟨ε, hε, B₀ + (|m₁| + 1) * B₁ + (|m₂| + 1) * B₂,
    Metric.ball_subset_closedBall.trans hcb_sub, ?_⟩
  filter_upwards [ae_tendsto_obsSuffStats S w hτ₁.le hτ₂.le] with x ⟨hx1, hx2, _⟩
  filter_upwards [eventually_gt_atTop 0, eventually_abs_le_of_tendsto hx1,
    eventually_abs_le_of_tendsto hx2] with n hn0 hn1 hn2 d hd θ hθ
  have hθcb : θ ∈ Metric.closedBall θ₀ ε := Metric.ball_subset_closedBall hθ
  have hθU : θ ∈ paramDomain2 := hcb_sub hθcb
  have hnh : paramDomain2 ∈ 𝓝 θ := isOpen_paramDomain2.mem_nhds hθU
  have heq : Set.EqOn
      (fun θ' : EuclideanSpace ℝ (Fin 2) ↦ (n : ℝ)⁻¹ * obsLogLik .S3 0 (θ' 0) (θ' 1) x n)
      (fun θ' ↦ quadLog2 (-Real.log (2 * π)) (1 / 2) (1 / 2) 0 0 θ' +
        (suffS1X x n / n) * quadLog2 0 0 0 1 0 θ' +
        (suffS2X x n / n) * quadLog2 0 0 0 0 1 θ') paramDomain2 := fun θ' hθ' ↦ by
    rw [mem_paramDomain2] at hθ'; dsimp only [quadLog2]
    have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn0).ne'
    rw [obsLogLik_S3_eq 0 hθ'.1 hθ'.2 x n, Real.log_mul hθ'.1.ne' hθ'.2.ne']
    field_simp [hn', hθ'.1.ne', hθ'.2.ne']; ring
  rw [iteratedFDeriv_congr_open isOpen_paramDomain2 heq hθU]
  have hd6 : (d : WithTop ℕ∞) ≤ 6 := mod_cast hd
  have ha₀ := (hf₀.contDiffAt hnh).of_le hd6
  have ha₁ := (hf₁.contDiffAt hnh).of_le hd6
  have ha₂ := (hf₂.contDiffAt hnh).of_le hd6
  have h01 := contDiffAt_add_mul (suffS1X x n / n) ha₀ ha₁
  linarith [norm_iteratedFDeriv_add_mul_le (suffS2X x n / n) h01 ha₂,
    norm_iteratedFDeriv_add_mul_le (suffS1X x n / n) ha₀ ha₁,
    hB₀ d hd θ hθcb, mul_le_mul hn1 (hB₁ d hd θ hθcb) (norm_nonneg _) (by positivity),
    mul_le_mul hn2 (hB₂ d hd θ hθcb) (norm_nonneg _) (by positivity)]

/-! ### 3. Laplace Regularity Condition (iii): Exact Observational Hessians and Negativity -/

/-- Exact normalized Hessian matrix `n⁻¹ ∇² ℓ_n(θ | S¹)` evaluated at `θ ∈ paramDomain3`. -/
def obsHessian1 (s₁ s₂ s₁₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -s₂ / θ 1
    | 0, 1 => (s₂ * θ 0 - s₁₂) / θ 1 ^ 2
    | 1, 0 => (s₂ * θ 0 - s₁₂) / θ 1 ^ 2
    | 1, 1 => 1 / (2 * θ 1 ^ 2) - (s₁ - 2 * θ 0 * s₁₂ + θ 0 ^ 2 * s₂) / θ 1 ^ 3
    | 2, 2 => 1 / (2 * θ 2 ^ 2) - s₂ / θ 2 ^ 3
    | 0, 2 | 1, 2 | 2, 0 | 2, 1 => 0

/-- Exact normalized Hessian matrix `n⁻¹ ∇² ℓ_n(θ | S²)` evaluated at `θ ∈ paramDomain3`. -/
def obsHessian2 (s₁ s₂ s₁₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -s₁ / θ 2
    | 0, 2 => (s₁ * θ 0 - s₁₂) / θ 2 ^ 2
    | 1, 1 => 1 / (2 * θ 1 ^ 2) - s₁ / θ 1 ^ 3
    | 2, 0 => (s₁ * θ 0 - s₁₂) / θ 2 ^ 2
    | 2, 2 => 1 / (2 * θ 2 ^ 2) - (s₂ - 2 * θ 0 * s₁₂ + θ 0 ^ 2 * s₁) / θ 2 ^ 3
    | 0, 1 | 1, 0 | 1, 2 | 2, 1 => 0

/-- Exact normalized Hessian matrix `n⁻¹ ∇² ℓ_n(θ | S³)` evaluated at `θ ∈ paramDomain2`. -/
def obsHessian3 (s₁ s₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 / (2 * θ 0 ^ 2) - s₁ / θ 0 ^ 3
    | 1, 1 => 1 / (2 * θ 1 ^ 2) - s₂ / θ 1 ^ 3
    | 0, 1 | 1, 0 => 0

theorem obsHessian1_def (s₁ s₂ s₁₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    obsHessian1 s₁ s₂ s₁₂ θ =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => -s₂ / θ 1
        | 0, 1 => (s₂ * θ 0 - s₁₂) / θ 1 ^ 2
        | 1, 0 => (s₂ * θ 0 - s₁₂) / θ 1 ^ 2
        | 1, 1 => 1 / (2 * θ 1 ^ 2) - (s₁ - 2 * θ 0 * s₁₂ + θ 0 ^ 2 * s₂) / θ 1 ^ 3
        | 2, 2 => 1 / (2 * θ 2 ^ 2) - s₂ / θ 2 ^ 3
        | 0, 2 | 1, 2 | 2, 0 | 2, 1 => 0 := by rfl

theorem obsHessian2_def (s₁ s₂ s₁₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    obsHessian2 s₁ s₂ s₁₂ θ =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => -s₁ / θ 2
        | 0, 2 => (s₁ * θ 0 - s₁₂) / θ 2 ^ 2
        | 1, 1 => 1 / (2 * θ 1 ^ 2) - s₁ / θ 1 ^ 3
        | 2, 0 => (s₁ * θ 0 - s₁₂) / θ 2 ^ 2
        | 2, 2 => 1 / (2 * θ 2 ^ 2) - (s₂ - 2 * θ 0 * s₁₂ + θ 0 ^ 2 * s₁) / θ 2 ^ 3
        | 0, 1 | 1, 0 | 1, 2 | 2, 1 => 0 := by rfl

theorem obsHessian3_def (s₁ s₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    obsHessian3 s₁ s₂ θ =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1 / (2 * θ 0 ^ 2) - s₁ / θ 0 ^ 3
        | 1, 1 => 1 / (2 * θ 1 ^ 2) - s₂ / θ 1 ^ 3
        | 0, 1 | 1, 0 => 0 := by rfl

private lemma obsHessian1_isSymm (s₁ s₂ s₁₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    (obsHessian1 s₁ s₂ s₁₂ θ).IsSymm :=
  matrix_ext_fin3 rfl rfl rfl rfl rfl rfl rfl rfl rfl

private lemma obsHessian2_isSymm (s₁ s₂ s₁₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    (obsHessian2 s₁ s₂ s₁₂ θ).IsSymm :=
  matrix_ext_fin3 rfl rfl rfl rfl rfl rfl rfl rfl rfl

private lemma obsHessian3_isSymm (s₁ s₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    (obsHessian3 s₁ s₂ θ).IsSymm :=
  matrix_ext_fin2 rfl rfl rfl rfl

/-- Exact determinant formula for `obsHessian1` in terms of `obsMLE1`. -/
theorem det_obsHessian1_at_MLE_coords {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) (θ : EuclideanSpace ℝ (Fin 3))
    (hθ₁ : 0 < θ 1) (hθ₂ : 0 < θ 2) :
    (obsHessian1 (suffS1X x n / n) (suffS2X x n / n) (suffS12X x n / n) θ).det =
      -((obsMLE1 x n).2.2 / (4 * θ 1 ^ 3 * θ 2 ^ 2)) *
        (1 - 2 * (obsMLE1 x n).2.2 / θ 2) * (1 - 2 * (obsMLE1 x n).2.1 / θ 1) := by
  have hs2 := suffS2X_pos_of_det_pos hdet; have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [obsHessian1_def, obsMLE1_def, Matrix.det_fin_three]; dsimp only
  simp only [Matrix.of_apply, Fin.isValue]
  field_simp [hs2.ne', hn', hθ₁.ne', hθ₂.ne']; ring

/-- Determinant of `obsHessian1` evaluated at the observational MLE `obsMLE1Vec x n`. -/
theorem det_obsHessian1_at_MLE {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    (obsHessian1 (suffS1X x n / n) (suffS2X x n / n) (suffS12X x n / n) (obsMLE1Vec x n)).det =
      -(4 * (obsMLE1 x n).2.1 ^ 3 * (obsMLE1 x n).2.2)⁻¹ := by
  obtain ⟨h1, h2⟩ := obsMLE1_pos hn hdet
  rw [det_obsHessian1_at_MLE_coords hn hdet _ (by simpa [obsMLE1Vec_def] using h1)
    (by simpa [obsMLE1Vec_def] using h2)]
  simp only [obsMLE1Vec_def, toVec3_apply_one, toVec3_apply_two]
  field_simp [h1.ne', h2.ne']; ring

/-- **Formalization-note witness** for Lemma A.3 (iii) (`uai2026-template.tex:547`): at
`θ = (ŵ, 3τ̂₁², τ̂₂²)` the normalized Hessian determinant of `obsLogLik .S1` is strictly positive,
showing that negative-definiteness holds only for sufficiently small neighborhood radii `ε > 0`. -/
theorem exists_det_obsHessian1_pos {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    0 < (obsHessian1 (suffS1X x n / n) (suffS2X x n / n) (suffS12X x n / n)
      (toVec3 ((obsMLE1 x n).1, 3 * (obsMLE1 x n).2.1, (obsMLE1 x n).2.2))).det := by
  obtain ⟨h1, h2⟩ := obsMLE1_pos hn hdet
  set θ := toVec3 ((obsMLE1 x n).1, 3 * (obsMLE1 x n).2.1, (obsMLE1 x n).2.2)
  have hθ1 : 0 < θ 1 := by simp only [θ, toVec3_apply_one]; positivity
  have hθ2 : 0 < θ 2 := by simp only [θ, toVec3_apply_two]; exact h2
  rw [det_obsHessian1_at_MLE_coords hn hdet θ hθ1 hθ2]
  simp only [θ, toVec3_apply_one, toVec3_apply_two]
  have e1 : 1 - 2 * (obsMLE1 x n).2.2 / (obsMLE1 x n).2.2 = -1 := by field_simp [h2.ne']; ring
  have e2 : 1 - 2 * (obsMLE1 x n).2.1 / (3 * (obsMLE1 x n).2.1) = 1 / 3 := by
    field_simp [h1.ne']; ring
  rw [e1, e2]; simp only [mul_neg, mul_one, neg_neg]; positivity

private lemma iteratedFDeriv_two_eq_fderiv_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {θ : E} (hf : ContDiffAt ℝ 2 f θ) (u v : E) :
    iteratedFDeriv ℝ 2 f θ ![u, v] = fderiv ℝ (fun y ↦ fderiv ℝ f y v) θ u := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 f) θ :=
    hf.differentiableAt_iteratedFDeriv (m := 1) (by norm_num)
  rw [hd.iteratedFDeriv_succ_apply_left' (m := ![u, v])]
  have hfun : (fun y ↦ iteratedFDeriv ℝ (Nat.succ 0) f y (Fin.tail ![u, v])) =
      fun y ↦ fderiv ℝ f y v := by
    ext y; change iteratedFDeriv ℝ 1 f y ![v] = fderiv ℝ f y v
    rw [iteratedFDeriv_one_apply]; rfl
  rw [hfun]; rfl

private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {θ : E} (hf : HasFDerivAt f f' θ)
    (hg : HasFDerivAt g g' θ) (hg0 : g θ ≠ 0) :
    HasFDerivAt (fun x ↦ f x / g x) ((g θ)⁻¹ • f' - (f θ / g θ ^ 2) • g') θ := by
  rw [show (fun x ↦ f x / g x) = fun x ↦ f x * (g x)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _]
  refine (hf.mul ((hasFDerivAt_inv hg0).comp θ hg)).congr_fderiv ?_
  ext h; simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, smul_eq_mul]
  field_simp [hg0]; ring

private def quadLog3Hess (b₁ b₂ a₁ a₁₂ a₂ d₁ d₁₂ d₂ : ℝ)
    (θ : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -a₂ / θ 1 - d₂ / θ 2
    | 0, 1 => (a₂ * θ 0 - a₁₂) / θ 1 ^ 2
    | 0, 2 => (d₂ * θ 0 - d₁₂) / θ 2 ^ 2
    | 1, 0 => (a₂ * θ 0 - a₁₂) / θ 1 ^ 2
    | 1, 1 => b₁ / θ 1 ^ 2 - (a₁ - 2 * θ 0 * a₁₂ + θ 0 ^ 2 * a₂) / θ 1 ^ 3
    | 2, 0 => (d₂ * θ 0 - d₁₂) / θ 2 ^ 2
    | 2, 2 => b₂ / θ 2 ^ 2 - (d₁ - 2 * θ 0 * d₁₂ + θ 0 ^ 2 * d₂) / θ 2 ^ 3
    | 1, 2 | 2, 1 => 0

private def quadLog2Hess (b₀ b₁ a₀ a₁ : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => b₀ / θ 0 ^ 2 - a₀ / θ 0 ^ 3
    | 1, 1 => b₁ / θ 1 ^ 2 - a₁ / θ 1 ^ 3
    | 0, 1 | 1, 0 => 0

private lemma hasFDerivAt_quadLog3 (c₀ b₁ b₂ a₁ a₁₂ a₂ d₁ d₁₂ d₂ : ℝ)
    {θ : EuclideanSpace ℝ (Fin 3)} (hθ : θ ∈ paramDomain3) :
    HasFDerivAt (quadLog3 c₀ b₁ b₂ a₁ a₁₂ a₂ d₁ d₁₂ d₂)
      (((a₁₂ - θ 0 * a₂) / θ 1 + (d₁₂ - θ 0 * d₂) / θ 2) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (-b₁ / θ 1 + (a₁ - 2 * θ 0 * a₁₂ + θ 0 ^ 2 * a₂) / (2 * θ 1 ^ 2)) •
          EuclideanSpace.proj (𝕜 := ℝ) 1 +
        (-b₂ / θ 2 + (d₁ - 2 * θ 0 * d₁₂ + θ 0 ^ 2 * d₂) / (2 * θ 2 ^ 2)) •
          EuclideanSpace.proj (𝕜 := ℝ) 2) θ := by
  rw [mem_paramDomain3] at hθ
  have d0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := θ)
  have d1 := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt (x := θ)
  have d2 := (EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt (x := θ)
  have dq1 := hasFDerivAt_div_real (((hasFDerivAt_const a₁ θ).sub
    ((d0.const_mul 2).mul (hasFDerivAt_const a₁₂ θ))).add
    ((d0.pow 2).mul (hasFDerivAt_const a₂ θ))) (d1.const_mul 2)
    (mul_ne_zero two_ne_zero hθ.1.ne')
  have dq2 := hasFDerivAt_div_real (((hasFDerivAt_const d₁ θ).sub
    ((d0.const_mul 2).mul (hasFDerivAt_const d₁₂ θ))).add
    ((d0.pow 2).mul (hasFDerivAt_const d₂ θ))) (d2.const_mul 2)
    (mul_ne_zero two_ne_zero hθ.2.ne')
  refine (((((hasFDerivAt_const c₀ θ).sub ((d1.log hθ.1.ne').const_mul b₁)).sub
    ((d2.log hθ.2.ne').const_mul b₂)).sub dq1).sub dq2).congr_fderiv ?_
  ext h; simp only [add_apply, sub_apply, smul_apply, zero_apply, Pi.add_apply, Pi.sub_apply,
    Pi.mul_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  field_simp [hθ.1.ne', hθ.2.ne']; ring

private lemma iteratedFDeriv_two_quadLog3_eq (c₀ b₁ b₂ a₁ a₁₂ a₂ d₁ d₁₂ d₂ : ℝ)
    {θ : EuclideanSpace ℝ (Fin 3)} (hθ : θ ∈ paramDomain3) (u v : EuclideanSpace ℝ (Fin 3)) :
    iteratedFDeriv ℝ 2 (quadLog3 c₀ b₁ b₂ a₁ a₁₂ a₂ d₁ d₁₂ d₂) θ ![u, v] =
      ⟪u, (quadLog3Hess b₁ b₂ a₁ a₁₂ a₂ d₁ d₁₂ d₂ θ).toEuclideanLin v⟫ := by
  have hf2 : ContDiffAt ℝ 2 (quadLog3 c₀ b₁ b₂ a₁ a₁₂ a₂ d₁ d₁₂ d₂) θ :=
    ((contDiffOn_quadLog3 c₀ b₁ b₂ a₁ a₁₂ a₂ d₁ d₁₂ d₂).contDiffAt
      (isOpen_paramDomain3.mem_nhds hθ)).of_le (by norm_num)
  rw [iteratedFDeriv_two_eq_fderiv_fderiv hf2 u v]
  have hθ' := hθ; rw [mem_paramDomain3] at hθ'
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun θ' ↦
    ((a₁₂ - θ' 0 * a₂) / θ' 1 + (d₁₂ - θ' 0 * d₂) / θ' 2) * v 0 +
      (-b₁ / θ' 1 + (a₁ - 2 * θ' 0 * a₁₂ + θ' 0 ^ 2 * a₂) / (2 * θ' 1 ^ 2)) * v 1 +
      (-b₂ / θ' 2 + (d₁ - 2 * θ' 0 * d₁₂ + θ' 0 ^ 2 * d₂) / (2 * θ' 2 ^ 2)) * v 2
  have hev : (fun z ↦ fderiv ℝ (quadLog3 c₀ b₁ b₂ a₁ a₁₂ a₂ d₁ d₁₂ d₂) z v) =ᶠ[𝓝 θ] g := by
    filter_upwards [isOpen_paramDomain3.mem_nhds hθ] with z hz
    rw [(hasFDerivAt_quadLog3 c₀ b₁ b₂ a₁ a₁₂ a₂ d₁ d₁₂ d₂ hz).fderiv]; rfl
  have d0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := θ)
  have d1 := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt (x := θ)
  have d2 := (EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt (x := θ)
  have h21s := mul_ne_zero two_ne_zero (pow_ne_zero 2 hθ'.1.ne')
  have h22s := mul_ne_zero two_ne_zero (pow_ne_zero 2 hθ'.2.ne')
  have hg0a := hasFDerivAt_div_real ((hasFDerivAt_const a₁₂ θ).sub
    (d0.mul (hasFDerivAt_const a₂ θ))) d1 hθ'.1.ne'
  have hg0b := hasFDerivAt_div_real ((hasFDerivAt_const d₁₂ θ).sub
    (d0.mul (hasFDerivAt_const d₂ θ))) d2 hθ'.2.ne'
  have hg1a := hasFDerivAt_div_real (hasFDerivAt_const (-b₁) θ) d1 hθ'.1.ne'
  have hg1b := hasFDerivAt_div_real (((hasFDerivAt_const a₁ θ).sub
    ((d0.const_mul 2).mul (hasFDerivAt_const a₁₂ θ))).add
    ((d0.pow 2).mul (hasFDerivAt_const a₂ θ))) ((d1.pow 2).const_mul 2) h21s
  have hg2a := hasFDerivAt_div_real (hasFDerivAt_const (-b₂) θ) d2 hθ'.2.ne'
  have hg2b := hasFDerivAt_div_real (((hasFDerivAt_const d₁ θ).sub
    ((d0.const_mul 2).mul (hasFDerivAt_const d₁₂ θ))).add
    ((d0.pow 2).mul (hasFDerivAt_const d₂ θ))) ((d2.pow 2).const_mul 2) h22s
  have hg : HasFDerivAt g _ θ := ((((hg0a.add hg0b).mul (hasFDerivAt_const (v 0) θ)).add
    ((hg1a.add hg1b).mul (hasFDerivAt_const (v 1) θ))).add
    ((hg2a.add hg2b).mul (hasFDerivAt_const (v 2) θ)))
  rw [(hg.congr_of_eventuallyEq hev).fderiv, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    quadLog3Hess, Matrix.of_apply, Fin.isValue, add_apply, sub_apply, smul_apply, zero_apply,
    Pi.add_apply, Pi.sub_apply, Pi.mul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    RCLike.inner_apply, conj_trivial, mul_zero, zero_mul, add_zero, zero_add]
  field_simp [hθ'.1.ne', hθ'.2.ne']; ring

private lemma hasFDerivAt_quadLog2 (c₀ b₀ b₁ a₀ a₁ : ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ paramDomain2) :
    HasFDerivAt (quadLog2 c₀ b₀ b₁ a₀ a₁)
      ((-b₀ / θ 0 + a₀ / (2 * θ 0 ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (-b₁ / θ 1 + a₁ / (2 * θ 1 ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) 1) θ := by
  rw [mem_paramDomain2] at hθ
  have d0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := θ)
  have d1 := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt (x := θ)
  have dq0 := hasFDerivAt_div_real (hasFDerivAt_const a₀ θ) (d0.const_mul 2)
    (mul_ne_zero two_ne_zero hθ.1.ne')
  have dq1 := hasFDerivAt_div_real (hasFDerivAt_const a₁ θ) (d1.const_mul 2)
    (mul_ne_zero two_ne_zero hθ.2.ne')
  refine (((((hasFDerivAt_const c₀ θ).sub ((d0.log hθ.1.ne').const_mul b₀)).sub
    ((d1.log hθ.2.ne').const_mul b₁)).sub dq0).sub dq1).congr_fderiv ?_
  ext h; simp only [add_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul,
    EuclideanSpace.coe_proj]
  field_simp [hθ.1.ne', hθ.2.ne']; ring

private lemma iteratedFDeriv_two_quadLog2_eq (c₀ b₀ b₁ a₀ a₁ : ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ paramDomain2) (u v : EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 2 (quadLog2 c₀ b₀ b₁ a₀ a₁) θ ![u, v] =
      ⟪u, (quadLog2Hess b₀ b₁ a₀ a₁ θ).toEuclideanLin v⟫ := by
  have hf2 : ContDiffAt ℝ 2 (quadLog2 c₀ b₀ b₁ a₀ a₁) θ :=
    ((contDiffOn_quadLog2 c₀ b₀ b₁ a₀ a₁).contDiffAt
      (isOpen_paramDomain2.mem_nhds hθ)).of_le (by norm_num)
  rw [iteratedFDeriv_two_eq_fderiv_fderiv hf2 u v]
  have hθ' := hθ; rw [mem_paramDomain2] at hθ'
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ' ↦
    (-b₀ / θ' 0 + a₀ / (2 * θ' 0 ^ 2)) * v 0 + (-b₁ / θ' 1 + a₁ / (2 * θ' 1 ^ 2)) * v 1
  have hev : (fun z ↦ fderiv ℝ (quadLog2 c₀ b₀ b₁ a₀ a₁) z v) =ᶠ[𝓝 θ] g := by
    filter_upwards [isOpen_paramDomain2.mem_nhds hθ] with z hz
    rw [(hasFDerivAt_quadLog2 c₀ b₀ b₁ a₀ a₁ hz).fderiv]; rfl
  have d0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := θ)
  have d1 := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt (x := θ)
  have hg0a := hasFDerivAt_div_real (hasFDerivAt_const (-b₀) θ) d0 hθ'.1.ne'
  have hg0b := hasFDerivAt_div_real (hasFDerivAt_const a₀ θ) ((d0.pow 2).const_mul 2)
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 hθ'.1.ne'))
  have hg1a := hasFDerivAt_div_real (hasFDerivAt_const (-b₁) θ) d1 hθ'.2.ne'
  have hg1b := hasFDerivAt_div_real (hasFDerivAt_const a₁ θ) ((d1.pow 2).const_mul 2)
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 hθ'.2.ne'))
  have hg : HasFDerivAt g _ θ :=
    ((hg0a.add hg0b).mul (hasFDerivAt_const (v 0) θ)).add
      ((hg1a.add hg1b).mul (hasFDerivAt_const (v 1) θ))
  rw [(hg.congr_of_eventuallyEq hev).fderiv, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    quadLog2Hess, Matrix.of_apply, Fin.isValue, add_apply, sub_apply, smul_apply, zero_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_zero, zero_mul,
    add_zero, zero_add]
  field_simp [hθ'.1.ne', hθ'.2.ne']; ring

private lemma obsHessian1_eq_quadLog3Hess (s₁ s₂ s₁₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    obsHessian1 s₁ s₂ s₁₂ θ = quadLog3Hess (1 / 2) (1 / 2) s₁ s₁₂ s₂ s₂ 0 0 θ := by
  refine matrix_ext_fin3 ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_ <;>
    simp only [obsHessian1_def, quadLog3Hess, Matrix.of_apply, Fin.isValue] <;> ring

private lemma obsHessian2_eq_quadLog3Hess (s₁ s₂ s₁₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    obsHessian2 s₁ s₂ s₁₂ θ = quadLog3Hess (1 / 2) (1 / 2) s₁ 0 0 s₂ s₁₂ s₁ θ := by
  refine matrix_ext_fin3 ?_ ?_ rfl ?_ ?_ rfl rfl rfl ?_ <;>
    simp only [obsHessian2_def, quadLog3Hess, Matrix.of_apply, Fin.isValue] <;> ring

private lemma obsHessian3_eq_quadLog2Hess (s₁ s₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    obsHessian3 s₁ s₂ θ = quadLog2Hess (1 / 2) (1 / 2) s₁ s₂ θ := by
  refine matrix_ext_fin2 ?_ rfl rfl ?_ <;>
    simp only [obsHessian3_def, quadLog2Hess, Matrix.of_apply, Fin.isValue] <;> ring

/-- Exact second Fréchet derivative of `n⁻¹ * obsLogLik .S1` equals `obsHessian1`. -/
theorem iteratedFDeriv_two_obsLogLik_S1_eq {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} (hn : 0 < n)
    {θ : EuclideanSpace ℝ (Fin 3)} (hθ : θ ∈ paramDomain3) (u v : EuclideanSpace ℝ (Fin 3)) :
    iteratedFDeriv ℝ 2 (fun θ' : EuclideanSpace ℝ (Fin 3) ↦
        (n : ℝ)⁻¹ * obsLogLik .S1 (θ' 0) (θ' 1) (θ' 2) x n) θ ![u, v] =
      ⟪u, (obsHessian1 (suffS1X x n / n) (suffS2X x n / n) (suffS12X x n / n) θ).toEuclideanLin
        v⟫ := by
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have heq : Set.EqOn
      (fun θ' : EuclideanSpace ℝ (Fin 3) ↦ (n : ℝ)⁻¹ * obsLogLik .S1 (θ' 0) (θ' 1) (θ' 2) x n)
      (quadLog3 (-(Real.log (2 * π))) (1 / 2) (1 / 2)
        (suffS1X x n / n) (suffS12X x n / n) (suffS2X x n / n) (suffS2X x n / n) 0 0)
      paramDomain3 := fun θ' hθ' ↦ by
    rw [mem_paramDomain3] at hθ'; dsimp only [quadLog3]
    rw [obsLogLik_S1_eq (θ' 0) hθ'.1 hθ'.2 x n, Real.log_mul hθ'.1.ne' hθ'.2.ne']
    field_simp [hn', hθ'.1.ne', hθ'.2.ne']; ring
  rw [congr_fun (congr_arg DFunLike.coe (iteratedFDeriv_congr_open isOpen_paramDomain3 heq hθ))
    ![u, v], iteratedFDeriv_two_quadLog3_eq _ _ _ _ _ _ _ _ _ hθ u v, obsHessian1_eq_quadLog3Hess]

/-- Exact second Fréchet derivative of `n⁻¹ * obsLogLik .S2` equals `obsHessian2`. -/
theorem iteratedFDeriv_two_obsLogLik_S2_eq {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} (hn : 0 < n)
    {θ : EuclideanSpace ℝ (Fin 3)} (hθ : θ ∈ paramDomain3) (u v : EuclideanSpace ℝ (Fin 3)) :
    iteratedFDeriv ℝ 2 (fun θ' : EuclideanSpace ℝ (Fin 3) ↦
        (n : ℝ)⁻¹ * obsLogLik .S2 (θ' 0) (θ' 1) (θ' 2) x n) θ ![u, v] =
      ⟪u, (obsHessian2 (suffS1X x n / n) (suffS2X x n / n) (suffS12X x n / n) θ).toEuclideanLin
        v⟫ := by
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have heq : Set.EqOn
      (fun θ' : EuclideanSpace ℝ (Fin 3) ↦ (n : ℝ)⁻¹ * obsLogLik .S2 (θ' 0) (θ' 1) (θ' 2) x n)
      (quadLog3 (-(Real.log (2 * π))) (1 / 2) (1 / 2)
        (suffS1X x n / n) 0 0 (suffS2X x n / n) (suffS12X x n / n) (suffS1X x n / n))
      paramDomain3 := fun θ' hθ' ↦ by
    rw [mem_paramDomain3] at hθ'; dsimp only [quadLog3]
    rw [obsLogLik_S2_eq (θ' 0) hθ'.1 hθ'.2 x n, Real.log_mul hθ'.1.ne' hθ'.2.ne']
    field_simp [hn', hθ'.1.ne', hθ'.2.ne']; ring
  rw [congr_fun (congr_arg DFunLike.coe (iteratedFDeriv_congr_open isOpen_paramDomain3 heq hθ))
    ![u, v], iteratedFDeriv_two_quadLog3_eq _ _ _ _ _ _ _ _ _ hθ u v, obsHessian2_eq_quadLog3Hess]

/-- Exact second Fréchet derivative of `n⁻¹ * obsLogLik .S3` equals `obsHessian3`. -/
theorem iteratedFDeriv_two_obsLogLik_S3_eq {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} (hn : 0 < n)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ paramDomain2) (u v : EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 2 (fun θ' : EuclideanSpace ℝ (Fin 2) ↦
        (n : ℝ)⁻¹ * obsLogLik .S3 0 (θ' 0) (θ' 1) x n) θ ![u, v] =
      ⟪u, (obsHessian3 (suffS1X x n / n) (suffS2X x n / n) θ).toEuclideanLin v⟫ := by
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have heq : Set.EqOn
      (fun θ' : EuclideanSpace ℝ (Fin 2) ↦ (n : ℝ)⁻¹ * obsLogLik .S3 0 (θ' 0) (θ' 1) x n)
      (quadLog2 (-(Real.log (2 * π))) (1 / 2) (1 / 2) (suffS1X x n / n) (suffS2X x n / n))
      paramDomain2 := fun θ' hθ' ↦ by
    rw [mem_paramDomain2] at hθ'; dsimp only [quadLog2]
    rw [obsLogLik_S3_eq 0 hθ'.1 hθ'.2 x n, Real.log_mul hθ'.1.ne' hθ'.2.ne']
    field_simp [hn', hθ'.1.ne', hθ'.2.ne']; ring
  rw [congr_fun (congr_arg DFunLike.coe (iteratedFDeriv_congr_open isOpen_paramDomain2 heq hθ))
    ![u, v], iteratedFDeriv_two_quadLog2_eq _ _ _ _ _ hθ u v, obsHessian3_eq_quadLog2Hess]

private lemma tendsto_neg_quadLog3Hess_entry {α : Type*} {l : Filter α}
    {b₁ b₂ a₁ a₁₂ a₂ d₁ d₁₂ d₂ : α → ℝ} {B₁ B₂ A₁ A₁₂ A₂ D₁ D₁₂ D₂ : ℝ}
    {θ : α → EuclideanSpace ℝ (Fin 3)} {θ₀ : EuclideanSpace ℝ (Fin 3)}
    (hb₁ : Tendsto b₁ l (𝓝 B₁)) (hb₂ : Tendsto b₂ l (𝓝 B₂))
    (ha₁ : Tendsto a₁ l (𝓝 A₁)) (ha₁₂ : Tendsto a₁₂ l (𝓝 A₁₂)) (ha₂ : Tendsto a₂ l (𝓝 A₂))
    (hd₁ : Tendsto d₁ l (𝓝 D₁)) (hd₁₂ : Tendsto d₁₂ l (𝓝 D₁₂)) (hd₂ : Tendsto d₂ l (𝓝 D₂))
    (ht0 : Tendsto (fun x ↦ θ x 0) l (𝓝 (θ₀ 0)))
    (ht1 : Tendsto (fun x ↦ θ x 1) l (𝓝 (θ₀ 1)))
    (ht2 : Tendsto (fun x ↦ θ x 2) l (𝓝 (θ₀ 2)))
    (h1 : θ₀ 1 ≠ 0) (h2 : θ₀ 2 ≠ 0) :
    ∀ i j : Fin 3, Tendsto (fun x ↦
      (-quadLog3Hess (b₁ x) (b₂ x) (a₁ x) (a₁₂ x) (a₂ x) (d₁ x) (d₁₂ x) (d₂ x) (θ x)) i j) l
      (𝓝 ((-quadLog3Hess B₁ B₂ A₁ A₁₂ A₂ D₁ D₁₂ D₂ θ₀) i j)) := by
  have h1sq := pow_ne_zero 2 h1; have h1cu := pow_ne_zero 3 h1
  have h2sq := pow_ne_zero 2 h2; have h2cu := pow_ne_zero 3 h2
  have h01 := (((ha₂.mul ht0).sub ha₁₂).div (ht1.pow 2) h1sq).neg
  have h02 := (((hd₂.mul ht0).sub hd₁₂).div (ht2.pow 2) h2sq).neg
  refine forall_fin3 (P := fun i ↦ ∀ j, Tendsto (fun x ↦
      (-quadLog3Hess (b₁ x) (b₂ x) (a₁ x) (a₁₂ x) (a₂ x) (d₁ x) (d₁₂ x) (d₂ x) (θ x)) i j) l
      (𝓝 ((-quadLog3Hess B₁ B₂ A₁ A₁₂ A₂ D₁ D₁₂ D₂ θ₀) i j)))
    (forall_fin3 ?_ h01 h02) (forall_fin3 h01 ?_ tendsto_const_nhds)
    (forall_fin3 h02 tendsto_const_nhds ?_)
  · exact ((ha₂.neg.div ht1 h1).sub (hd₂.div ht2 h2)).neg
  · exact ((hb₁.div (ht1.pow 2) h1sq).sub
      ((((ha₁.sub ((tendsto_const_nhds.mul ht0).mul ha₁₂)).add
        ((ht0.pow 2).mul ha₂)).div (ht1.pow 3) h1cu))).neg
  · exact ((hb₂.div (ht2.pow 2) h2sq).sub
      ((((hd₁.sub ((tendsto_const_nhds.mul ht0).mul hd₁₂)).add
        ((ht0.pow 2).mul hd₂)).div (ht2.pow 3) h2cu))).neg

private lemma tendsto_neg_quadLog2Hess_entry {α : Type*} {l : Filter α}
    {b₀ b₁ a₀ a₁ : α → ℝ} {B₀ B₁ A₀ A₁ : ℝ}
    {θ : α → EuclideanSpace ℝ (Fin 2)} {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hb₀ : Tendsto b₀ l (𝓝 B₀)) (hb₁ : Tendsto b₁ l (𝓝 B₁))
    (ha₀ : Tendsto a₀ l (𝓝 A₀)) (ha₁ : Tendsto a₁ l (𝓝 A₁))
    (ht0 : Tendsto (fun x ↦ θ x 0) l (𝓝 (θ₀ 0)))
    (ht1 : Tendsto (fun x ↦ θ x 1) l (𝓝 (θ₀ 1)))
    (h0 : θ₀ 0 ≠ 0) (h1 : θ₀ 1 ≠ 0) :
    ∀ i j : Fin 2, Tendsto (fun x ↦
      (-quadLog2Hess (b₀ x) (b₁ x) (a₀ x) (a₁ x) (θ x)) i j) l
      (𝓝 ((-quadLog2Hess B₀ B₁ A₀ A₁ θ₀) i j)) := by
  refine forall_fin2 (P := fun i ↦ ∀ j, Tendsto (fun x ↦
      (-quadLog2Hess (b₀ x) (b₁ x) (a₀ x) (a₁ x) (θ x)) i j) l
      (𝓝 ((-quadLog2Hess B₀ B₁ A₀ A₁ θ₀) i j)))
    (forall_fin2 ?_ tendsto_const_nhds) (forall_fin2 tendsto_const_nhds ?_)
  · exact ((hb₀.div (ht0.pow 2) (pow_ne_zero 2 h0)).sub
      (ha₀.div (ht0.pow 3) (pow_ne_zero 3 h0))).neg
  · exact ((hb₁.div (ht1.pow 2) (pow_ne_zero 2 h1)).sub
      (ha₁.div (ht1.pow 3) (pow_ne_zero 3 h1))).neg

private lemma posDef_of_near_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ι → ℝ} {m : ℝ} (hm : 0 < m) (hmD : ∀ i, m ≤ D i)
    {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hnear : ∀ i j, |A i j - Matrix.diagonal D i j| ≤ m / (2 * Fintype.card ι)) : A.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hSymm, fun x hx ↦ ?_⟩
  by_cases hcard : Fintype.card ι = 0
  · exact absurd (funext fun i ↦ (Fintype.card_eq_zero_iff.mp hcard).elim i) hx
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
  have hsum_pos : 0 < ∑ i : ι, (x i) ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : ∑ i : ι, (x i) ^ 2 = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact hx (funext fun i ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 i (Finset.mem_univ i)))
  have hdiag : m * ∑ i : ι, (x i) ^ 2 ≤ star x ⬝ᵥ (Matrix.diagonal D *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, star_trivial, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      (mul_le_mul_of_nonneg_right (hmD i) (sq_nonneg (x i))).trans_eq (by ring)
  have hdiff_abs : |star x ⬝ᵥ ((A - Matrix.diagonal D) *ᵥ x)| ≤ (m / 2) * ∑ i : ι, (x i) ^ 2 := by
    have h1 : |star x ⬝ᵥ ((A - Matrix.diagonal D) *ᵥ x)| ≤
        ∑ i : ι, ∑ j : ι, |A i j - Matrix.diagonal D i j| * |x i| * |x j| := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.sub_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, Finset.sum_congr rfl fun j _ ↦ show |A i j - Matrix.diagonal D i j| * |x i| *
        |x j| = |x i| * |(A i j - Matrix.diagonal D i j) * x j| by rw [abs_mul]; ring,
        ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    have h2 : ∑ i : ι, ∑ j : ι, |A i j - Matrix.diagonal D i j| * |x i| * |x j| ≤
        (m / (2 * Fintype.card ι)) * (∑ i : ι, |x i|) ^ 2 := by
      calc ∑ i : ι, ∑ j : ι, |A i j - Matrix.diagonal D i j| * |x i| * |x j|
          ≤ ∑ i : ι, ∑ j : ι, (m / (2 * Fintype.card ι)) * (|x i| * |x j|) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hnear i j) (abs_nonneg _))
                (abs_nonneg _)).trans_eq (by ring)
        _ = (m / (2 * Fintype.card ι)) * (∑ i : ι, |x i|) ^ 2 := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]
    have h3 : (∑ i : ι, |x i|) ^ 2 ≤ Fintype.card ι * ∑ i : ι, (x i) ^ 2 := by
      simpa [Finset.card_univ, sq_abs] using
        sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : ι ↦ |x i|)
    have h4 : (m / (2 * Fintype.card ι)) * (Fintype.card ι * ∑ i : ι, (x i) ^ 2) =
        (m / 2) * ∑ i : ι, (x i) ^ 2 := by field_simp [hcard_pos.ne']
    exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans h4.le))
  have hsplit : star x ⬝ᵥ (A *ᵥ x) =
      star x ⬝ᵥ (Matrix.diagonal D *ᵥ x) + star x ⬝ᵥ ((A - Matrix.diagonal D) *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, star_trivial, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← mul_add, ← Finset.sum_add_distrib]
    exact congr_arg _ (Finset.sum_congr rfl fun j _ ↦ by ring)
  linarith [hdiag, hsplit, (abs_le.mp hdiff_abs).1, mul_pos (half_pos hm) hsum_pos]

private lemma det_neg_fin3 {A : Matrix (Fin 3) (Fin 3) ℝ} : (-A).det = -A.det := by
  rw [show -A = (-1 : ℝ) • A by ext i j; simp, Matrix.det_smul, Fintype.card_fin]; norm_num

private lemma det_neg_fin2 {A : Matrix (Fin 2) (Fin 2) ℝ} : (-A).det = A.det := by
  rw [show -A = (-1 : ℝ) • A by ext i j; simp, Matrix.det_smul, Fintype.card_fin]; norm_num

private lemma ae_eventually_ball_negDef3 (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) {c₀ : ℝ × ℝ × ℝ} (hc₀_pos : 0 < c₀.2.1 ∧ 0 < c₀.2.2)
    {H : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hSymm : ∀ s1 s2 s12 θ, (H s1 s2 s12 θ).IsSymm)
    {D : Fin 3 → ℝ} (hD : ∀ i, 0 < D i)
    (h_at : -H (obsCov S w τ₁Sq τ₂Sq 0 0) (obsCov S w τ₁Sq τ₂Sq 1 1)
      (obsCov S w τ₁Sq τ₂Sq 0 1) (toVec3 c₀) = Matrix.diagonal D)
    (hcont : ∀ i j : Fin 3, ContinuousAt (fun p : (ℝ × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦
      (-H p.1.1 p.1.2.1 p.1.2.2 p.2) i j)
      ((obsCov S w τ₁Sq τ₂Sq 0 0, obsCov S w τ₁Sq τ₂Sq 1 1, obsCov S w τ₁Sq τ₂Sq 0 1),
        toVec3 c₀)) :
    ∃ ε > 0, Metric.ball (toVec3 c₀) ε ⊆ paramDomain3 ∧
      ∀ᵐ x ∂obsProductLaw S w τ₁Sq τ₂Sq, ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Metric.ball (toVec3 c₀) ε,
        (-H (suffS1X x n / n) (suffS2X x n / n) (suffS12X x n / n) θ).PosDef ∧
          (H (suffS1X x n / n) (suffS2X x n / n) (suffS12X x n / n) θ).det < 0 := by
  set m₁ := obsCov S w τ₁Sq τ₂Sq 0 0; set m₂ := obsCov S w τ₁Sq τ₂Sq 1 1
  set m₁₂ := obsCov S w τ₁Sq τ₂Sq 0 1
  set m := min (D 0) (min (D 1) (D 2))
  have hm : 0 < m := lt_min (hD 0) (lt_min (hD 1) (hD 2))
  have hmD : ∀ i : Fin 3, m ≤ D i := forall_fin3 (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
  set η₀ := m / (2 * Fintype.card (Fin 3))
  have hη₀ : 0 < η₀ := by positivity
  have hball_all : ∀ᶠ p in 𝓝 ((m₁, m₂, m₁₂), toVec3 c₀), ∀ i j : Fin 3,
      |(-H p.1.1 p.1.2.1 p.1.2.2 p.2) i j - Matrix.diagonal D i j| ≤ η₀ :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ by
      rw [← h_at]
      exact (((hcont i j).sub continuousAt_const).norm.eventually
        (gt_mem_nhds (by simpa using hη₀))).mono fun p hp ↦ hp.le
  rw [nhds_prod_eq] at hball_all
  obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := Filter.eventually_prod_iff.mp hball_all
  obtain ⟨ε₀, hε₀, hε₀_ball⟩ := Metric.mem_nhds_iff.mp hU₂
  obtain ⟨ε₁, hε₁, hε₁_sub⟩ := Metric.isOpen_iff.mp isOpen_paramDomain3 (toVec3 c₀)
    (toVec3_mem_paramDomain3.mpr hc₀_pos)
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁,
    (Metric.ball_subset_ball (min_le_right _ _)).trans hε₁_sub, ?_⟩
  filter_upwards [ae_tendsto_obsSuffStats S w hτ₁.le hτ₂.le] with x ⟨hx1, hx2, hx12⟩
  have ht_triple : Tendsto (fun n : ℕ ↦ (suffS1X x n / n, suffS2X x n / n, suffS12X x n / n))
      atTop (𝓝 (m₁, m₂, m₁₂)) := by
    rw [nhds_prod_eq, nhds_prod_eq]; exact hx1.prodMk (hx2.prodMk hx12)
  filter_upwards [ht_triple.eventually hU₁] with n hn θ hθ
  have hpos : (-H (suffS1X x n / n) (suffS2X x n / n) (suffS12X x n / n) θ).PosDef :=
    posDef_of_near_diagonal hm hmD (hSymm _ _ _ _).neg
      (hU hn (hε₀_ball ((Metric.ball_subset_ball (min_le_left _ _)) hθ)))
  refine ⟨hpos, ?_⟩
  have hdet := hpos.det_pos; rw [det_neg_fin3] at hdet; linarith

private lemma neg_obsHessian1_at_limit {c₀ : ℝ × ℝ × ℝ} (hc₀ : 0 < c₀.2.1 ∧ 0 < c₀.2.2) :
    -obsHessian1 (c₀.1 ^ 2 * c₀.2.2 + c₀.2.1) c₀.2.2 (c₀.1 * c₀.2.2) (toVec3 c₀) =
      fisherObs1 c₀ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [obsHessian1_def, fisherObs1_def, toVec3_apply_zero, toVec3_apply_one,
      toVec3_apply_two, mul_comm c₀.2.2 c₀.1] <;>
    field_simp [hc₀.1.ne', hc₀.2.ne'] <;> ring

private lemma neg_obsHessian2_at_limit {c₀ : ℝ × ℝ × ℝ} (hc₀ : 0 < c₀.2.1 ∧ 0 < c₀.2.2) :
    -obsHessian2 c₀.2.1 (c₀.1 ^ 2 * c₀.2.1 + c₀.2.2) (c₀.1 * c₀.2.1) (toVec3 c₀) =
      fisherObs2 c₀ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [obsHessian2_def, fisherObs2_def, toVec3_apply_zero, toVec3_apply_one,
      toVec3_apply_two, mul_comm c₀.2.1 c₀.1] <;>
    field_simp [hc₀.1.ne', hc₀.2.ne'] <;> ring

private lemma neg_obsHessian3_at_limit {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    -obsHessian3 m₁ m₂ (toVec2 (m₁, m₂)) = fisherObs3 (m₁, m₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [obsHessian3_def, fisherObs3_def, toVec2_apply_zero, toVec2_apply_one] <;>
    field_simp [hm₁.ne', hm₂.ne'] <;> ring

private lemma continuousAt_neg_obsHessian1 (s₀ : ℝ × ℝ × ℝ) {θ₀ : EuclideanSpace ℝ (Fin 3)}
    (h1 : θ₀ 1 ≠ 0) (h2 : θ₀ 2 ≠ 0) (i j : Fin 3) :
    ContinuousAt (fun p : (ℝ × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦
      (-obsHessian1 p.1.1 p.1.2.1 p.1.2.2 p.2) i j) (s₀, θ₀) := by
  rw [ContinuousAt]
  simpa only [← obsHessian1_eq_quadLog3Hess, Function.comp_apply] using
    tendsto_neg_quadLog3Hess_entry (l := 𝓝 (s₀, θ₀)) (tc (1 / 2)) (tc (1 / 2))
      (continuous_fst.comp continuous_fst).continuousAt
      (continuous_snd.comp (continuous_snd.comp continuous_fst)).continuousAt
      (continuous_fst.comp (continuous_snd.comp continuous_fst)).continuousAt
      (continuous_fst.comp (continuous_snd.comp continuous_fst)).continuousAt (tc 0) (tc 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_snd).continuousAt
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_snd).continuousAt
      ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp continuous_snd).continuousAt h1 h2 i j

private lemma continuousAt_neg_obsHessian2 (s₀ : ℝ × ℝ × ℝ) {θ₀ : EuclideanSpace ℝ (Fin 3)}
    (h1 : θ₀ 1 ≠ 0) (h2 : θ₀ 2 ≠ 0) (i j : Fin 3) :
    ContinuousAt (fun p : (ℝ × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦
      (-obsHessian2 p.1.1 p.1.2.1 p.1.2.2 p.2) i j) (s₀, θ₀) := by
  rw [ContinuousAt]
  simpa only [← obsHessian2_eq_quadLog3Hess, Function.comp_apply] using
    tendsto_neg_quadLog3Hess_entry (l := 𝓝 (s₀, θ₀)) (tc (1 / 2)) (tc (1 / 2))
      (continuous_fst.comp continuous_fst).continuousAt (tc 0) (tc 0)
      (continuous_fst.comp (continuous_snd.comp continuous_fst)).continuousAt
      (continuous_snd.comp (continuous_snd.comp continuous_fst)).continuousAt
      (continuous_fst.comp continuous_fst).continuousAt
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_snd).continuousAt
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_snd).continuousAt
      ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp continuous_snd).continuousAt h1 h2 i j

/-- Condition (iii) for `obsLogLik .S1`: around the limiting MLE `c₀` under any generating model
`(S, w, τ₁Sq, τ₂Sq)`, there exists `ε > 0` such that `-obsHessian1` is uniformly positive definite
and `(obsHessian1 ...).det < 0` on `B_ε(c₀)` eventually a.s. -/
theorem ae_eventually_exists_ball_negDef_obsHessian_S1 (S : CausalStructure) (w : ℝ)
    {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    let c₀ := match S with
      | .S1 => (w, τ₁Sq, τ₂Sq) | .S2 => gammaInv (w, τ₁Sq, τ₂Sq) | .S3 => (0, τ₁Sq, τ₂Sq)
    ∃ ε > 0, Metric.ball (toVec3 c₀) ε ⊆ paramDomain3 ∧
      ∀ᵐ x ∂obsProductLaw S w τ₁Sq τ₂Sq, ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Metric.ball (toVec3 c₀) ε,
        (-obsHessian1 (suffS1X x n / n) (suffS2X x n / n) (suffS12X x n / n) θ).PosDef ∧
          (obsHessian1 (suffS1X x n / n) (suffS2X x n / n) (suffS12X x n / n) θ).det < 0 := by
  dsimp only
  set m₁ := obsCov S w τ₁Sq τ₂Sq 0 0; set m₂ := obsCov S w τ₁Sq τ₂Sq 1 1
  set m₁₂ := obsCov S w τ₁Sq τ₂Sq 0 1
  set c₀ := match S with
    | .S1 => (w, τ₁Sq, τ₂Sq) | .S2 => gammaInv (w, τ₁Sq, τ₂Sq) | .S3 => (0, τ₁Sq, τ₂Sq)
  have hc₀_pos : 0 < c₀.2.1 ∧ 0 < c₀.2.2 := by
    cases S <;> [exact ⟨hτ₁, hτ₂⟩; exact gammaInv_pos hτ₁ hτ₂; exact ⟨hτ₁, hτ₂⟩]
  have hm_rel : m₁ = c₀.1 ^ 2 * c₀.2.2 + c₀.2.1 ∧ m₂ = c₀.2.2 ∧ m₁₂ = c₀.1 * c₀.2.2 := by
    cases S <;> dsimp only [m₁, m₂, m₁₂, c₀]
    · rw [obsCov_S1]; exact ⟨rfl, rfl, rfl⟩
    · have hv : w ^ 2 * τ₁Sq + τ₂Sq ≠ 0 := by positivity
      rw [obsCov_S2, gammaInv_def]; dsimp only [Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨by field_simp [hv], rfl, by field_simp [hv]⟩
    · rw [obsCov_S3]; dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      exact ⟨by ring, rfl, by ring⟩
  let D : Fin 3 → ℝ := ![c₀.2.2 / c₀.2.1, 1 / (2 * c₀.2.1 ^ 2), 1 / (2 * c₀.2.2 ^ 2)]
  have hD : ∀ i, 0 < D i := by
    have := hc₀_pos.1; have := hc₀_pos.2
    exact forall_fin3 (by dsimp [D]; positivity) (by dsimp [D]; positivity)
      (by dsimp [D]; positivity)
  refine ae_eventually_ball_negDef3 S w hτ₁ hτ₂ hc₀_pos obsHessian1_isSymm hD ?_
    (continuousAt_neg_obsHessian1 _ (by simpa using hc₀_pos.1.ne') (by simpa using hc₀_pos.2.ne'))
  change -obsHessian1 m₁ m₂ m₁₂ (toVec3 c₀) = Matrix.diagonal D
  rw [hm_rel.1, hm_rel.2.1, hm_rel.2.2, neg_obsHessian1_at_limit hc₀_pos, fisherObs1_def]

/-- Condition (iii) for `obsLogLik .S2`. -/
theorem ae_eventually_exists_ball_negDef_obsHessian_S2 (S : CausalStructure) (w : ℝ)
    {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    let c₀ := match S with
      | .S1 => gamma (w, τ₁Sq, τ₂Sq) | .S2 => (w, τ₁Sq, τ₂Sq) | .S3 => (0, τ₁Sq, τ₂Sq)
    ∃ ε > 0, Metric.ball (toVec3 c₀) ε ⊆ paramDomain3 ∧
      ∀ᵐ x ∂obsProductLaw S w τ₁Sq τ₂Sq, ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Metric.ball (toVec3 c₀) ε,
        (-obsHessian2 (suffS1X x n / n) (suffS2X x n / n) (suffS12X x n / n) θ).PosDef ∧
          (obsHessian2 (suffS1X x n / n) (suffS2X x n / n) (suffS12X x n / n) θ).det < 0 := by
  dsimp only
  set m₁ := obsCov S w τ₁Sq τ₂Sq 0 0; set m₂ := obsCov S w τ₁Sq τ₂Sq 1 1
  set m₁₂ := obsCov S w τ₁Sq τ₂Sq 0 1
  set c₀ := match S with
    | .S1 => gamma (w, τ₁Sq, τ₂Sq) | .S2 => (w, τ₁Sq, τ₂Sq) | .S3 => (0, τ₁Sq, τ₂Sq)
  have hc₀_pos : 0 < c₀.2.1 ∧ 0 < c₀.2.2 := by
    cases S <;> [exact gamma_pos hτ₁ hτ₂; exact ⟨hτ₁, hτ₂⟩; exact ⟨hτ₁, hτ₂⟩]
  have hm_rel : m₁ = c₀.2.1 ∧ m₂ = c₀.1 ^ 2 * c₀.2.1 + c₀.2.2 ∧ m₁₂ = c₀.1 * c₀.2.1 := by
    cases S <;> dsimp only [m₁, m₂, m₁₂, c₀]
    · have hv : w ^ 2 * τ₂Sq + τ₁Sq ≠ 0 := by positivity
      rw [obsCov_S1, gamma_def]; dsimp only [Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨rfl, by field_simp [hv], by field_simp [hv]⟩
    · rw [obsCov_S2]; exact ⟨rfl, rfl, rfl⟩
    · rw [obsCov_S3]; dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      exact ⟨rfl, by ring, by ring⟩
  let D : Fin 3 → ℝ := ![c₀.2.1 / c₀.2.2, 1 / (2 * c₀.2.1 ^ 2), 1 / (2 * c₀.2.2 ^ 2)]
  have hD : ∀ i, 0 < D i := by
    have := hc₀_pos.1; have := hc₀_pos.2
    exact forall_fin3 (by dsimp [D]; positivity) (by dsimp [D]; positivity)
      (by dsimp [D]; positivity)
  refine ae_eventually_ball_negDef3 S w hτ₁ hτ₂ hc₀_pos obsHessian2_isSymm hD ?_
    (continuousAt_neg_obsHessian2 _ (by simpa using hc₀_pos.1.ne') (by simpa using hc₀_pos.2.ne'))
  change -obsHessian2 m₁ m₂ m₁₂ (toVec3 c₀) = Matrix.diagonal D
  rw [hm_rel.1, hm_rel.2.1, hm_rel.2.2, neg_obsHessian2_at_limit hc₀_pos, fisherObs2_def]

/-- Condition (iii) for `obsLogLik .S3` on `paramDomain2` (a $2 \times 2$ negative-definite Hessian
has strictly positive determinant). -/
theorem ae_eventually_exists_ball_negDef_obsHessian_S3 (S : CausalStructure) (w : ℝ)
    {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    let c₀ := (obsCov S w τ₁Sq τ₂Sq 0 0, obsCov S w τ₁Sq τ₂Sq 1 1)
    ∃ ε > 0, Metric.ball (toVec2 c₀) ε ⊆ paramDomain2 ∧
      ∀ᵐ x ∂obsProductLaw S w τ₁Sq τ₂Sq, ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Metric.ball (toVec2 c₀) ε,
        (-obsHessian3 (suffS1X x n / n) (suffS2X x n / n) θ).PosDef ∧
          0 < (obsHessian3 (suffS1X x n / n) (suffS2X x n / n) θ).det := by
  dsimp only
  set m₁ := obsCov S w τ₁Sq τ₂Sq 0 0; set m₂ := obsCov S w τ₁Sq τ₂Sq 1 1
  have hm₁ : 0 < m₁ := by
    cases S <;> simp only [m₁, obsCov_S1, obsCov_S2, obsCov_S3, Matrix.of_apply,
      Matrix.cons_val_zero] <;> positivity
  have hm₂ : 0 < m₂ := by
    cases S <;> simp only [m₂, obsCov_S1, obsCov_S2, obsCov_S3, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> positivity
  let D : Fin 2 → ℝ := ![1 / (2 * m₁ ^ 2), 1 / (2 * m₂ ^ 2)]
  have hD : ∀ i, 0 < D i := forall_fin2 (by dsimp [D]; positivity) (by dsimp [D]; positivity)
  set m := min (D 0) (D 1); have hm : 0 < m := lt_min (hD 0) (hD 1)
  have hmD : ∀ i : Fin 2, m ≤ D i := forall_fin2 (min_le_left _ _) (min_le_right _ _)
  set η₀ := m / (2 * Fintype.card (Fin 2)); have hη₀ : 0 < η₀ := by positivity
  have h_at : -obsHessian3 m₁ m₂ (toVec2 (m₁, m₂)) = Matrix.diagonal D := by
    rw [neg_obsHessian3_at_limit hm₁ hm₂, fisherObs3_def]
  have hcont : ∀ i j : Fin 2, ContinuousAt (fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) ↦
      (-obsHessian3 p.1.1 p.1.2 p.2) i j) ((m₁, m₂), toVec2 (m₁, m₂)) := fun i j ↦ by
    rw [ContinuousAt]
    simpa only [← obsHessian3_eq_quadLog2Hess, Function.comp_apply] using
      tendsto_neg_quadLog2Hess_entry (l := 𝓝 ((m₁, m₂), toVec2 (m₁, m₂)))
        (tc (1 / 2)) (tc (1 / 2))
        (continuous_fst.comp continuous_fst).continuousAt
        (continuous_snd.comp continuous_fst).continuousAt
        ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_snd).continuousAt
        ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_snd).continuousAt
        (by simpa using hm₁.ne') (by simpa using hm₂.ne') i j
  have hball_all : ∀ᶠ p in 𝓝 ((m₁, m₂), toVec2 (m₁, m₂)), ∀ i j : Fin 2,
      |(-obsHessian3 p.1.1 p.1.2 p.2) i j - Matrix.diagonal D i j| ≤ η₀ :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ by
      rw [← h_at]; exact (((hcont i j).sub continuousAt_const).norm.eventually
        (gt_mem_nhds (by simpa using hη₀))).mono fun p hp ↦ hp.le
  rw [nhds_prod_eq] at hball_all
  obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := Filter.eventually_prod_iff.mp hball_all
  obtain ⟨ε₀, hε₀, hε₀_ball⟩ := Metric.mem_nhds_iff.mp hU₂
  obtain ⟨ε₁, hε₁, hε₁_sub⟩ := Metric.isOpen_iff.mp isOpen_paramDomain2 (toVec2 (m₁, m₂))
    (toVec2_mem_paramDomain2.mpr ⟨hm₁, hm₂⟩)
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁,
    (Metric.ball_subset_ball (min_le_right _ _)).trans hε₁_sub, ?_⟩
  filter_upwards [ae_tendsto_obsSuffStats S w hτ₁.le hτ₂.le] with x ⟨hx1, hx2, _⟩
  have ht_pair : Tendsto (fun n : ℕ ↦ (suffS1X x n / n, suffS2X x n / n))
      atTop (𝓝 (m₁, m₂)) := by rw [nhds_prod_eq]; exact hx1.prodMk hx2
  filter_upwards [ht_pair.eventually hU₁] with n hn θ hθ
  have hpos : (-obsHessian3 (suffS1X x n / n) (suffS2X x n / n) θ).PosDef :=
    posDef_of_near_diagonal hm hmD (obsHessian3_isSymm _ _ _).neg
      (hU hn (hε₀_ball ((Metric.ball_subset_ball (min_le_left _ _)) hθ)))
  refine ⟨hpos, ?_⟩; have hdet := hpos.det_pos; rwa [det_neg_fin2] at hdet

/-! ### 4. Interventional & Mixed Hessians and Determinant Limits -/

/-- Exact normalized interventional Hessian matrix `m⁻¹ ∇² ℓ_m(θ | S¹)` evaluated at
`θ ∈ paramDomain3`, with normalized interventional statistics `s1Y = S₁^Y / m`,
`s12Y = S₁₂^Y / m`, and intervention level `y`. -/
def intHessian1 (s1Y s12Y y : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(y ^ 2) / θ 1
    | 0, 1 => (y ^ 2 * θ 0 - s12Y) / θ 1 ^ 2
    | 1, 0 => (y ^ 2 * θ 0 - s12Y) / θ 1 ^ 2
    | 1, 1 => 1 / (2 * θ 1 ^ 2) - (s1Y - 2 * θ 0 * s12Y + θ 0 ^ 2 * y ^ 2) / θ 1 ^ 3
    | 0, 2 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => 0

/-- Exact normalized interventional Hessian matrix `m⁻¹ ∇² ℓ_m(θ | S²)` evaluated at
`θ ∈ paramDomain3`, with normalized interventional statistic `s1Y = S₁^Y / m`. -/
def intHessian2 (s1Y : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 1, 1 => 1 / (2 * θ 1 ^ 2) - s1Y / θ 1 ^ 3
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => 0

/-- Exact normalized interventional Hessian matrix `m⁻¹ ∇² ℓ_m(θ | S³)` evaluated at
`θ ∈ paramDomain2`, with normalized interventional statistic `s1Y = S₁^Y / m`. -/
def intHessian3 (s1Y : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 / (2 * θ 0 ^ 2) - s1Y / θ 0 ^ 3
    | 0, 1 | 1, 0 | 1, 1 => 0

theorem intHessian1_def (s1Y s12Y y : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    intHessian1 s1Y s12Y y θ =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => -(y ^ 2) / θ 1
        | 0, 1 => (y ^ 2 * θ 0 - s12Y) / θ 1 ^ 2
        | 1, 0 => (y ^ 2 * θ 0 - s12Y) / θ 1 ^ 2
        | 1, 1 => 1 / (2 * θ 1 ^ 2) - (s1Y - 2 * θ 0 * s12Y + θ 0 ^ 2 * y ^ 2) / θ 1 ^ 3
        | 0, 2 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => 0 := by rfl

theorem intHessian2_def (s1Y : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    intHessian2 s1Y θ =
      Matrix.of fun i j ↦ match i, j with
        | 1, 1 => 1 / (2 * θ 1 ^ 2) - s1Y / θ 1 ^ 3
        | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => 0 := by rfl

theorem intHessian3_def (s1Y : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    intHessian3 s1Y θ =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1 / (2 * θ 0 ^ 2) - s1Y / θ 0 ^ 3
        | 0, 1 | 1, 0 | 1, 1 => 0 := by rfl

private lemma intHessian1_eq_quadLog3Hess (s1Y s12Y y : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    intHessian1 s1Y s12Y y θ = quadLog3Hess (1 / 2) 0 s1Y s12Y (y ^ 2) 0 0 0 θ := by
  refine matrix_ext_fin3 ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_ <;>
    simp only [intHessian1_def, quadLog3Hess, Matrix.of_apply, Fin.isValue] <;> ring

private lemma intHessian2_eq_quadLog3Hess (s1Y : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    intHessian2 s1Y θ = quadLog3Hess (1 / 2) 0 s1Y 0 0 0 0 0 θ := by
  refine matrix_ext_fin3 ?_ ?_ ?_ ?_ ?_ rfl ?_ rfl ?_ <;>
    simp only [intHessian2_def, quadLog3Hess, Matrix.of_apply, Fin.isValue] <;> ring

private lemma intHessian3_eq_quadLog2Hess (s1Y : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    intHessian3 s1Y θ = quadLog2Hess (1 / 2) 0 s1Y 0 θ := by
  refine matrix_ext_fin2 ?_ rfl rfl ?_ <;>
    simp only [intHessian3_def, quadLog2Hess, Matrix.of_apply, Fin.isValue] <;> ring

/-- Exact second Fréchet derivative of `m⁻¹ * intLogLik .S1` equals `intHessian1`. -/
theorem iteratedFDeriv_two_intLogLik_S1_eq {y : ℝ} {y₁ : ℕ → ℝ} {m : ℕ} (hm : 0 < m)
    {θ : EuclideanSpace ℝ (Fin 3)} (hθ : θ ∈ paramDomain3) (u v : EuclideanSpace ℝ (Fin 3)) :
    iteratedFDeriv ℝ 2 (fun θ' : EuclideanSpace ℝ (Fin 3) ↦
        (m : ℝ)⁻¹ * intLogLik .S1 (θ' 0) (θ' 1) y y₁ m) θ ![u, v] =
      ⟪u, (intHessian1 (suffS1Y y₁ m / m) (suffS12Y y₁ y m / m) y θ).toEuclideanLin v⟫ := by
  have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have heq : Set.EqOn
      (fun θ' : EuclideanSpace ℝ (Fin 3) ↦ (m : ℝ)⁻¹ * intLogLik .S1 (θ' 0) (θ' 1) y y₁ m)
      (quadLog3 (-(2 : ℝ)⁻¹ * Real.log (2 * π)) (1 / 2) 0
        (suffS1Y y₁ m / m) (suffS12Y y₁ y m / m) (y ^ 2) 0 0 0)
      paramDomain3 := fun θ' hθ' ↦ by
    rw [mem_paramDomain3] at hθ'; dsimp only [quadLog3]
    rw [intLogLik_S1_eq (θ' 0) hθ'.1 y y₁ m, suffS2Y_def]
    field_simp [hm', hθ'.1.ne', hθ'.2.ne']; ring
  rw [congr_fun (congr_arg DFunLike.coe (iteratedFDeriv_congr_open isOpen_paramDomain3 heq hθ))
    ![u, v], iteratedFDeriv_two_quadLog3_eq _ _ _ _ _ _ _ _ _ hθ u v, intHessian1_eq_quadLog3Hess]

/-- Exact second Fréchet derivative of `m⁻¹ * intLogLik .S2` equals `intHessian2`. -/
theorem iteratedFDeriv_two_intLogLik_S2_eq {y : ℝ} {y₁ : ℕ → ℝ} {m : ℕ} (hm : 0 < m)
    {θ : EuclideanSpace ℝ (Fin 3)} (hθ : θ ∈ paramDomain3) (u v : EuclideanSpace ℝ (Fin 3)) :
    iteratedFDeriv ℝ 2 (fun θ' : EuclideanSpace ℝ (Fin 3) ↦
        (m : ℝ)⁻¹ * intLogLik .S2 (θ' 0) (θ' 1) y y₁ m) θ ![u, v] =
      ⟪u, (intHessian2 (suffS1Y y₁ m / m) θ).toEuclideanLin v⟫ := by
  have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have heq : Set.EqOn
      (fun θ' : EuclideanSpace ℝ (Fin 3) ↦ (m : ℝ)⁻¹ * intLogLik .S2 (θ' 0) (θ' 1) y y₁ m)
      (quadLog3 (-(2 : ℝ)⁻¹ * Real.log (2 * π)) (1 / 2) 0 (suffS1Y y₁ m / m) 0 0 0 0 0)
      paramDomain3 := fun θ' hθ' ↦ by
    rw [mem_paramDomain3] at hθ'; dsimp only [quadLog3]
    rw [intLogLik_S2_eq (θ' 0) hθ'.1 y y₁ m]
    field_simp [hm', hθ'.1.ne', hθ'.2.ne']; ring
  rw [congr_fun (congr_arg DFunLike.coe (iteratedFDeriv_congr_open isOpen_paramDomain3 heq hθ))
    ![u, v], iteratedFDeriv_two_quadLog3_eq _ _ _ _ _ _ _ _ _ hθ u v, intHessian2_eq_quadLog3Hess]

/-- Exact second Fréchet derivative of `m⁻¹ * intLogLik .S3` equals `intHessian3`. -/
theorem iteratedFDeriv_two_intLogLik_S3_eq {y : ℝ} {y₁ : ℕ → ℝ} {m : ℕ} (hm : 0 < m)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ paramDomain2) (u v : EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 2 (fun θ' : EuclideanSpace ℝ (Fin 2) ↦
        (m : ℝ)⁻¹ * intLogLik .S3 0 (θ' 0) y y₁ m) θ ![u, v] =
      ⟪u, (intHessian3 (suffS1Y y₁ m / m) θ).toEuclideanLin v⟫ := by
  have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have heq : Set.EqOn
      (fun θ' : EuclideanSpace ℝ (Fin 2) ↦ (m : ℝ)⁻¹ * intLogLik .S3 0 (θ' 0) y y₁ m)
      (quadLog2 (-(2 : ℝ)⁻¹ * Real.log (2 * π)) (1 / 2) 0 (suffS1Y y₁ m / m) 0)
      paramDomain2 := fun θ' hθ' ↦ by
    rw [mem_paramDomain2] at hθ'; dsimp only [quadLog2]
    rw [intLogLik_S3_eq 0 hθ'.1 y y₁ m]
    field_simp [hm', hθ'.1.ne', hθ'.2.ne']; ring
  rw [congr_fun (congr_arg DFunLike.coe (iteratedFDeriv_congr_open isOpen_paramDomain2 heq hθ))
    ![u, v], iteratedFDeriv_two_quadLog2_eq _ _ _ _ _ hθ u v, intHessian3_eq_quadLog2Hess]

private lemma neg_intHessian1_at_S3 (y : ℝ) {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) :
    -intHessian1 τ₁Sq 0 y (toVec3 (0, τ₁Sq, τ₂Sq)) = fisherInt1 y (0, τ₁Sq, τ₂Sq) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [intHessian1_def, fisherInt1_def, toVec3_apply_zero, toVec3_apply_one] <;>
    field_simp [hτ₁.ne']; ring

private lemma neg_intHessian2_at_S3 {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) :
    -intHessian2 τ₁Sq (toVec3 (0, τ₁Sq, τ₂Sq)) = fisherInt2 (0, τ₁Sq, τ₂Sq) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [intHessian2_def, fisherInt2_def, toVec3_apply_one]
  field_simp [hτ₁.ne']; ring

private lemma neg_intHessian3_at_S3 {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) :
    -intHessian3 τ₁Sq (toVec2 (τ₁Sq, τ₂Sq)) = fisherInt3 (τ₁Sq, τ₂Sq) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [intHessian3_def, fisherInt3_def, toVec2_apply_zero]
  field_simp [hτ₁.ne']; ring

private lemma tendsto_one_sub_eta_ratio {n m : ℕ → ℕ} {η : ℝ}
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η)) :
    Tendsto (fun k ↦ (m k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 (1 - η)) := by
  refine (tendsto_const_nhds.sub hη).congr'
    (((hn.eventually_gt_atTop 0).and (hm.eventually_gt_atTop 0)).mono fun k ⟨hk1, _⟩ ↦ ?_)
  have hN : (n k : ℝ) + m k ≠ 0 := by have : (0 : ℝ) < n k := Nat.cast_pos.mpr hk1; positivity
  field_simp [hN]; ring

private lemma tendsto_toVec3_coords {p : ℕ → ℝ × ℝ × ℝ} {c : ℝ × ℝ × ℝ}
    (hp : Tendsto p atTop (𝓝 c)) :
    Tendsto (fun k ↦ toVec3 (p k) 0) atTop (𝓝 (toVec3 c 0)) ∧
      Tendsto (fun k ↦ toVec3 (p k) 1) atTop (𝓝 (toVec3 c 1)) ∧
      Tendsto (fun k ↦ toVec3 (p k) 2) atTop (𝓝 (toVec3 c 2)) := by
  simp only [toVec3_apply_zero, toVec3_apply_one, toVec3_apply_two]
  exact ⟨(continuous_fst.tendsto c).comp hp,
    ((continuous_fst.comp continuous_snd).tendsto c).comp hp,
    ((continuous_snd.comp continuous_snd).tendsto c).comp hp⟩

private lemma tendsto_toVec2_coords {p : ℕ → ℝ × ℝ} {c : ℝ × ℝ} (hp : Tendsto p atTop (𝓝 c)) :
    Tendsto (fun k ↦ toVec2 (p k) 0) atTop (𝓝 (toVec2 c 0)) ∧
      Tendsto (fun k ↦ toVec2 (p k) 1) atTop (𝓝 (toVec2 c 1)) := by
  simp only [toVec2_apply_zero, toVec2_apply_one]
  exact ⟨(continuous_fst.tendsto c).comp hp, (continuous_snd.tendsto c).comp hp⟩

private lemma tendsto_neg_comb_matrix {ι : Type*} {a b : ℕ → ℝ} {α β : ℝ}
    {A B : ℕ → Matrix ι ι ℝ} {M₁ M₂ : Matrix ι ι ℝ}
    (ha : Tendsto a atTop (𝓝 α)) (hb : Tendsto b atTop (𝓝 β))
    (hA : ∀ i j, Tendsto (fun k ↦ (-A k) i j) atTop (𝓝 (M₁ i j)))
    (hB : ∀ i j, Tendsto (fun k ↦ (-B k) i j) atTop (𝓝 (M₂ i j))) :
    Tendsto (fun k ↦ -(a k • A k + b k • B k)) atTop (𝓝 (α • M₁ + β • M₂)) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    ((ha.mul (hA i j)).add (hb.mul (hB i j))).congr fun _ ↦ by
      simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Almost-sure convergence of the negative normalized mixed Hessian under `S1` evaluated at
`mixMLE1Vec` to `fisherMix1 η y (0, τ₁Sq, τ₂Sq)` when the true model is `S3`. -/
theorem ae_tendsto_neg_mixHessian_S1 {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ)
    {n m : ℕ → ℕ} {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) (hn : Tendsto n atTop atTop)
    (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η)) :
    ∀ᵐ ω ∂mixProductLaw .S3 0 τ₁Sq τ₂Sq y, Tendsto (fun k ↦
      -(((n k : ℝ) / ((n k : ℝ) + m k)) • obsHessian1 (suffS1X ω.1 (n k) / n k)
          (suffS2X ω.1 (n k) / n k) (suffS12X ω.1 (n k) / n k) (mixMLE1Vec ω.1 (n k) ω.2 y (m k)) +
        ((m k : ℝ) / ((n k : ℝ) + m k)) • intHessian1 (suffS1Y ω.2 (m k) / m k)
          (suffS12Y ω.2 y (m k) / m k) y (mixMLE1Vec ω.1 (n k) ω.2 y (m k))))
      atTop (𝓝 (fisherMix1 η y (0, τ₁Sq, τ₂Sq))) := by
  have h1mη := tendsto_one_sub_eta_ratio hn hm hη
  filter_upwards [ae_tendsto_mixSuffStats .S3 0 hτ₁.le hτ₂.le y hn hm,
    ae_tendsto_mixMLE1 .S3 0 hτ₁ hτ₂ y hη₀ hη₁ hn hm hη]
    with ω ⟨h1X, h2X, h12X, h1Y, _, h12Y⟩ hMLE
  simp only [obsCov_S3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, reduceCtorEq, ↓reduceIte, add_zero] at h1X h2X h12X h1Y h12Y
  obtain ⟨ht0, ht1, ht2⟩ := tendsto_toVec3_coords hMLE
  simp only [← mixMLE1Vec_def] at ht0 ht1 ht2
  have h1ne : toVec3 (0, τ₁Sq, τ₂Sq) 1 ≠ 0 := by simpa using hτ₁.ne'
  have h2ne : toVec3 (0, τ₁Sq, τ₂Sq) 2 ≠ 0 := by simpa using hτ₂.ne'
  have hlim : -obsHessian1 τ₁Sq τ₂Sq 0 (toVec3 (0, τ₁Sq, τ₂Sq)) = fisherObs1 (0, τ₁Sq, τ₂Sq) := by
    simpa using neg_obsHessian1_at_limit (c₀ := (0, τ₁Sq, τ₂Sq)) ⟨hτ₁, hτ₂⟩
  have hObs : ∀ i j, Tendsto (fun k ↦ (-obsHessian1 (suffS1X ω.1 (n k) / n k)
      (suffS2X ω.1 (n k) / n k) (suffS12X ω.1 (n k) / n k)
      (mixMLE1Vec ω.1 (n k) ω.2 y (m k))) i j) atTop (𝓝 (fisherObs1 (0, τ₁Sq, τ₂Sq) i j)) :=
    fun i j ↦ by
      have h := tendsto_neg_quadLog3Hess_entry (tc (1 / 2)) (tc (1 / 2))
        h1X h12X h2X h2X (tc 0) (tc 0) ht0 ht1 ht2 h1ne h2ne i j
      simp only [← obsHessian1_eq_quadLog3Hess] at h
      rwa [congr_fun (congr_fun hlim i) j] at h
  have hInt : ∀ i j, Tendsto (fun k ↦ (-intHessian1 (suffS1Y ω.2 (m k) / m k)
      (suffS12Y ω.2 y (m k) / m k) y (mixMLE1Vec ω.1 (n k) ω.2 y (m k))) i j) atTop
      (𝓝 (fisherInt1 y (0, τ₁Sq, τ₂Sq) i j)) := fun i j ↦ by
    have h := tendsto_neg_quadLog3Hess_entry (tc (1 / 2)) (tc 0)
      h1Y h12Y (tc (y ^ 2)) (tc 0) (tc 0) (tc 0) ht0 ht1 ht2 h1ne h2ne i j
    simp only [← intHessian1_eq_quadLog3Hess] at h; rwa [neg_intHessian1_at_S3 y hτ₁] at h
  rw [fisherMix1_def]; exact tendsto_neg_comb_matrix hη h1mη hObs hInt

/-- Almost-sure convergence of the negative normalized mixed Hessian under `S2` evaluated at
`mixMLE2Vec` to `fisherMix2 η (0, τ₁Sq, τ₂Sq)` when the true model is `S3`. -/
theorem ae_tendsto_neg_mixHessian_S2 {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ)
    {n m : ℕ → ℕ} {η : ℝ} (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η)) :
    ∀ᵐ ω ∂mixProductLaw .S3 0 τ₁Sq τ₂Sq y, Tendsto (fun k ↦
      -(((n k : ℝ) / ((n k : ℝ) + m k)) • obsHessian2 (suffS1X ω.1 (n k) / n k)
          (suffS2X ω.1 (n k) / n k) (suffS12X ω.1 (n k) / n k) (mixMLE2Vec ω.1 (n k) ω.2 (m k)) +
        ((m k : ℝ) / ((n k : ℝ) + m k)) • intHessian2 (suffS1Y ω.2 (m k) / m k)
          (mixMLE2Vec ω.1 (n k) ω.2 (m k)))) atTop (𝓝 (fisherMix2 η (0, τ₁Sq, τ₂Sq))) := by
  have h1mη := tendsto_one_sub_eta_ratio hn hm hη
  filter_upwards [ae_tendsto_mixSuffStats .S3 0 hτ₁.le hτ₂.le y hn hm,
    ae_tendsto_mixMLE2 .S3 0 hτ₁ hτ₂ y hn hm hη] with ω ⟨h1X, h2X, h12X, h1Y, _, _⟩ hMLE
  simp only [obsCov_S3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, reduceCtorEq, ↓reduceIte, add_zero] at h1X h2X h12X h1Y
  obtain ⟨ht0, ht1, ht2⟩ := tendsto_toVec3_coords hMLE
  simp only [← mixMLE2Vec_def] at ht0 ht1 ht2
  have h1ne : toVec3 (0, τ₁Sq, τ₂Sq) 1 ≠ 0 := by simpa using hτ₁.ne'
  have h2ne : toVec3 (0, τ₁Sq, τ₂Sq) 2 ≠ 0 := by simpa using hτ₂.ne'
  have hlim : -obsHessian2 τ₁Sq τ₂Sq 0 (toVec3 (0, τ₁Sq, τ₂Sq)) = fisherObs2 (0, τ₁Sq, τ₂Sq) := by
    simpa using neg_obsHessian2_at_limit (c₀ := (0, τ₁Sq, τ₂Sq)) ⟨hτ₁, hτ₂⟩
  have hObs : ∀ i j, Tendsto (fun k ↦ (-obsHessian2 (suffS1X ω.1 (n k) / n k)
      (suffS2X ω.1 (n k) / n k) (suffS12X ω.1 (n k) / n k)
      (mixMLE2Vec ω.1 (n k) ω.2 (m k))) i j) atTop (𝓝 (fisherObs2 (0, τ₁Sq, τ₂Sq) i j)) :=
    fun i j ↦ by
      have h := tendsto_neg_quadLog3Hess_entry (tc (1 / 2)) (tc (1 / 2))
        h1X (tc 0) (tc 0) h2X h12X h1X ht0 ht1 ht2 h1ne h2ne i j
      simp only [← obsHessian2_eq_quadLog3Hess] at h
      rwa [congr_fun (congr_fun hlim i) j] at h
  have hInt : ∀ i j, Tendsto (fun k ↦ (-intHessian2 (suffS1Y ω.2 (m k) / m k)
      (mixMLE2Vec ω.1 (n k) ω.2 (m k))) i j) atTop (𝓝 (fisherInt2 (0, τ₁Sq, τ₂Sq) i j)) :=
    fun i j ↦ by
      have h := tendsto_neg_quadLog3Hess_entry (tc (1 / 2)) (tc 0)
        h1Y (tc 0) (tc 0) (tc 0) (tc 0) (tc 0) ht0 ht1 ht2 h1ne h2ne i j
      simp only [← intHessian2_eq_quadLog3Hess] at h; rwa [neg_intHessian2_at_S3 hτ₁] at h
  rw [fisherMix2_def]; exact tendsto_neg_comb_matrix hη h1mη hObs hInt

/-- Almost-sure convergence of the negative normalized mixed Hessian under `S3` evaluated at
`mixMLE3Vec` to `fisherMix3 η (τ₁Sq, τ₂Sq)` when the true model is `S3`. -/
theorem ae_tendsto_neg_mixHessian_S3 {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ)
    {n m : ℕ → ℕ} {η : ℝ} (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η)) :
    ∀ᵐ ω ∂mixProductLaw .S3 0 τ₁Sq τ₂Sq y, Tendsto (fun k ↦
      -(((n k : ℝ) / ((n k : ℝ) + m k)) • obsHessian3 (suffS1X ω.1 (n k) / n k)
          (suffS2X ω.1 (n k) / n k) (mixMLE3Vec ω.1 (n k) ω.2 (m k)) +
        ((m k : ℝ) / ((n k : ℝ) + m k)) • intHessian3 (suffS1Y ω.2 (m k) / m k)
          (mixMLE3Vec ω.1 (n k) ω.2 (m k)))) atTop (𝓝 (fisherMix3 η (τ₁Sq, τ₂Sq))) := by
  have h1mη := tendsto_one_sub_eta_ratio hn hm hη
  filter_upwards [ae_tendsto_mixSuffStats .S3 0 hτ₁.le hτ₂.le y hn hm,
    ae_tendsto_mixMLE3 .S3 0 hτ₁ hτ₂ y hn hm hη] with ω ⟨h1X, h2X, _, h1Y, _, _⟩ hMLE
  simp only [obsCov_S3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, reduceCtorEq, ↓reduceIte, add_zero] at h1X h2X h1Y
  obtain ⟨ht0, ht1⟩ := tendsto_toVec2_coords hMLE
  simp only [← mixMLE3Vec_def] at ht0 ht1
  have h0ne : toVec2 (τ₁Sq, τ₂Sq) 0 ≠ 0 := by simpa using hτ₁.ne'
  have h1ne : toVec2 (τ₁Sq, τ₂Sq) 1 ≠ 0 := by simpa using hτ₂.ne'
  have hObs : ∀ i j, Tendsto (fun k ↦ (-obsHessian3 (suffS1X ω.1 (n k) / n k)
      (suffS2X ω.1 (n k) / n k) (mixMLE3Vec ω.1 (n k) ω.2 (m k))) i j) atTop
      (𝓝 (fisherObs3 (τ₁Sq, τ₂Sq) i j)) := fun i j ↦ by
    have h := tendsto_neg_quadLog2Hess_entry (tc (1 / 2)) (tc (1 / 2))
      h1X h2X ht0 ht1 h0ne h1ne i j
    simp only [← obsHessian3_eq_quadLog2Hess] at h; rwa [neg_obsHessian3_at_limit hτ₁ hτ₂] at h
  have hInt : ∀ i j, Tendsto (fun k ↦ (-intHessian3 (suffS1Y ω.2 (m k) / m k)
      (mixMLE3Vec ω.1 (n k) ω.2 (m k))) i j) atTop (𝓝 (fisherInt3 (τ₁Sq, τ₂Sq) i j)) :=
    fun i j ↦ by
      have h := tendsto_neg_quadLog2Hess_entry (tc (1 / 2)) (tc 0)
        h1Y (tc 0) ht0 ht1 h0ne h1ne i j
      simp only [← intHessian3_eq_quadLog2Hess] at h; rwa [neg_intHessian3_at_S3 hτ₁] at h
  rw [fisherMix3_def]; exact tendsto_neg_comb_matrix hη h1mη hObs hInt

/-- Almost-sure determinant limit for the negative normalized mixed Hessian under `S1`
(Appendix F, Eq. (55), `uai2026-template.tex:1076`): converges to
$\eta (\eta \tau_2^{*2} + (1 - \eta) y^2) / (4 \tau_1^{*6} \tau_2^{*4})$. -/
theorem ae_tendsto_det_neg_mixHessian_S1 {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ)
    {n m : ℕ → ℕ} {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) (hn : Tendsto n atTop atTop)
    (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η)) :
    ∀ᵐ ω ∂mixProductLaw .S3 0 τ₁Sq τ₂Sq y, Tendsto (fun k ↦
      (-(((n k : ℝ) / ((n k : ℝ) + m k)) • obsHessian1 (suffS1X ω.1 (n k) / n k)
          (suffS2X ω.1 (n k) / n k) (suffS12X ω.1 (n k) / n k) (mixMLE1Vec ω.1 (n k) ω.2 y (m k)) +
        ((m k : ℝ) / ((n k : ℝ) + m k)) • intHessian1 (suffS1Y ω.2 (m k) / m k)
          (suffS12Y ω.2 y (m k) / m k) y (mixMLE1Vec ω.1 (n k) ω.2 y (m k)))).det)
      atTop (𝓝 (η * (η * τ₂Sq + (1 - η) * y ^ 2) / (4 * τ₁Sq ^ 3 * τ₂Sq ^ 2))) := by
  filter_upwards [ae_tendsto_neg_mixHessian_S1 hτ₁ hτ₂ y hη₀ hη₁ hn hm hη] with ω hω
  simpa only [id_eq, Function.comp_def, det_fisherMix1] using
    (continuous_id.matrix_det.tendsto _).comp hω

/-- Almost-sure determinant limit for the negative normalized mixed Hessian under `S2`
(Appendix F, Eq. (56), `uai2026-template.tex:1082`): converges to
$\eta^2 / (4 \tau_1^{*2} \tau_2^{*6})$. -/
theorem ae_tendsto_det_neg_mixHessian_S2 {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ)
    {n m : ℕ → ℕ} {η : ℝ} (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η)) :
    ∀ᵐ ω ∂mixProductLaw .S3 0 τ₁Sq τ₂Sq y, Tendsto (fun k ↦
      (-(((n k : ℝ) / ((n k : ℝ) + m k)) • obsHessian2 (suffS1X ω.1 (n k) / n k)
          (suffS2X ω.1 (n k) / n k) (suffS12X ω.1 (n k) / n k) (mixMLE2Vec ω.1 (n k) ω.2 (m k)) +
        ((m k : ℝ) / ((n k : ℝ) + m k)) • intHessian2 (suffS1Y ω.2 (m k) / m k)
          (mixMLE2Vec ω.1 (n k) ω.2 (m k)))).det)
      atTop (𝓝 (η ^ 2 / (4 * τ₁Sq * τ₂Sq ^ 3))) := by
  filter_upwards [ae_tendsto_neg_mixHessian_S2 hτ₁ hτ₂ y hn hm hη] with ω hω
  simpa only [id_eq, Function.comp_def, det_fisherMix2] using
    (continuous_id.matrix_det.tendsto _).comp hω

/-- Almost-sure determinant limit for the negative normalized mixed Hessian under `S3`
(repaired Appendix F Eq. (57), `uai2026-template.tex:1088`, with numerator $\eta$): converges to
$\eta / (4 \tau_1^{*4} \tau_2^{*4})$. -/
theorem ae_tendsto_det_neg_mixHessian_S3 {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ)
    {n m : ℕ → ℕ} {η : ℝ} (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η)) :
    ∀ᵐ ω ∂mixProductLaw .S3 0 τ₁Sq τ₂Sq y, Tendsto (fun k ↦
      (-(((n k : ℝ) / ((n k : ℝ) + m k)) • obsHessian3 (suffS1X ω.1 (n k) / n k)
          (suffS2X ω.1 (n k) / n k) (mixMLE3Vec ω.1 (n k) ω.2 (m k)) +
        ((m k : ℝ) / ((n k : ℝ) + m k)) • intHessian3 (suffS1Y ω.2 (m k) / m k)
          (mixMLE3Vec ω.1 (n k) ω.2 (m k)))).det)
      atTop (𝓝 (η / (4 * τ₁Sq ^ 2 * τ₂Sq ^ 2))) := by
  filter_upwards [ae_tendsto_neg_mixHessian_S3 hτ₁ hτ₂ y hn hm hη] with ω hω
  simpa only [id_eq, Function.comp_def, det_fisherMix3] using
    (continuous_id.matrix_det.tendsto _).comp hω

end Papers.arxiv_2603_26460

end
