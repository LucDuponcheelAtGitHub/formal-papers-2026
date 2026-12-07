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

public import Papers.arxiv_2609_20409.Defs

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure

/-!
# Asymptotic MSE and Bias Lower Bounds for Nonlinear Two-Time-Scale Stochastic Approximation

This module formalizes the asymptotic lower-bound theorems from Section 4 and Appendix C of
Djamel Rassem
Lamouri, Dorian Baudry, and Nicolas Gast, *"The Bias of Nonlinear Two-Time-scale Stochastic
Approximation under Constant Step-Sizes"* (`arXiv:2609.20409v1`):

- **Combined MSE and bias lower bounds**:
  `Papers.arxiv_2609_20409.thm_lower_bound`, exhibiting explicit one-dimensional nonlinear TTSA
  instances driven by i.i.d. scaled Rademacher noise on `EuclideanSpace ℝ (Fin 1)` that satisfy
  all standing assumptions (`A.1`--`A.4`, and `B.1` in the smooth bias construction) and achieve
  `liminf_{k → ∞} MSE^x_k ≥ C α`, `liminf_{k → ∞} MSE^y_k ≥ C α` in part (i) and
  `liminf_{k → ∞} ‖Bias^x_k‖ ≥ C (α + β)`, `liminf_{k → ∞} ‖Bias^y_k‖ ≥ C (α + β)` in part (ii)
  for all step-sizes `0 < β ≤ α ≤ α₀`.
- **MSE tightness theorem**:
  `Papers.arxiv_2609_20409.thm_lower_bound_mse`, deduced directly from part (i) of
  `thm_lower_bound`.

## Main declarations

- `Papers.arxiv_2609_20409.thm_lower_bound`
- `Papers.arxiv_2609_20409.thm_lower_bound_mse`

## Source correspondence

- Section 4: `thm_lower_bound_mse`.
- Appendix C: `thm_lower_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2609_20409

/-! ### 1. Smooth Extension of `x / (1 + x)` and Derivative Bounds -/

section SmoothDrift

private def phiZero (x : ℝ) : ℝ :=
  if -1 / 2 ≤ x then x / (1 + x)
  else -9 + (4 * (x + 1 / 2) + 8) / (1 + (x + 1 / 2) ^ 2)

private def phiOne (x : ℝ) : ℝ :=
  if -1 / 2 ≤ x then 1 / (1 + x) ^ 2
  else (4 - 16 * (x + 1 / 2) - 4 * (x + 1 / 2) ^ 2) / (1 + (x + 1 / 2) ^ 2) ^ 2

private def phiTwo (x : ℝ) : ℝ :=
  if -1 / 2 ≤ x then -2 / (1 + x) ^ 3
  else (-16 - 24 * (x + 1 / 2) + 48 * (x + 1 / 2) ^ 2 + 8 * (x + 1 / 2) ^ 3) /
    (1 + (x + 1 / 2) ^ 2) ^ 3

private lemma phiZero_of_ge {x : ℝ} (hx : -1 / 2 ≤ x) : phiZero x = x / (1 + x) := by
  simp [phiZero, hx]

private lemma phiZero_zero : phiZero 0 = 0 := by rw [phiZero_of_ge (by norm_num)]; norm_num
private lemma phiOne_zero : phiOne 0 = 1 := by simp [phiOne]

private lemma hasDerivAt_piecewise {f g f' g' : ℝ → ℝ} (c : ℝ)
    (hf : ∀ x, c ≤ x → HasDerivAt f (f' x) x)
    (hg : ∀ x, x ≤ c → HasDerivAt g (g' x) x)
    (hval : f c = g c) (hder : f' c = g' c) (x : ℝ) :
    HasDerivAt (fun u ↦ if c ≤ u then f u else g u) (if c ≤ x then f' x else g' x) x := by
  rcases lt_trichotomy x c with hx | rfl | hx
  · have heq : (fun u ↦ if c ≤ u then f u else g u) =ᶠ[𝓝 x] g :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hx) fun u hu ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (Set.mem_Iio.mp hu) (not_lt.mpr h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h)]
    exact (hg x hx.le).congr_of_eventuallyEq heq
  · have hL : HasDerivWithinAt (fun u ↦ if x ≤ u then f u else g u) (f' x) (Set.Iic x) x := by
      refine ((hg x le_rfl).hasDerivWithinAt.congr_deriv hder.symm).congr (fun u hu ↦ ?_)
        (((ite_eq_left_iff (x := f x) (y := g x)).mpr (fun h ↦ absurd le_rfl h)).trans hval)
      by_cases hge : x ≤ u
      · exact ((ite_eq_left_iff (x := f u) (y := g u)).mpr (fun h ↦ absurd hge h)).trans
          (by rw [le_antisymm hu hge, hval])
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h hge
    have hR : HasDerivWithinAt (fun u ↦ if x ≤ u then f u else g u) (f' x) (Set.Ici x) x :=
      (hf x le_rfl).hasDerivWithinAt.congr
        (fun u hu ↦ (ite_eq_left_iff (x := f u) (y := g u)).mpr
          (fun h ↦ absurd (Set.mem_Ici.mp hu) h))
        ((ite_eq_left_iff (x := f x) (y := g x)).mpr (fun h ↦ absurd le_rfl h))
    rw [(ite_eq_left_iff (x := f' x) (y := g' x)).mpr (fun h ↦ absurd le_rfl h)]
    have hunion := hL.union hR
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · have heq : (fun u ↦ if c ≤ u then f u else g u) =ᶠ[𝓝 x] f :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun u hu ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Ioi.mp hu) (not_lt.mpr (le_of_not_ge h))
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx (not_lt.mpr (le_of_not_ge h))]
    exact (hf x hx.le).congr_of_eventuallyEq heq

private lemma continuous_piecewise {f g : ℝ → ℝ} (c : ℝ)
    (hf : ∀ x, c ≤ x → ContinuousAt f x) (hg : ∀ x, x ≤ c → ContinuousAt g x)
    (hval : f c = g c) : Continuous (fun u ↦ if c ≤ u then f u else g u) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x c with hx | rfl | hx
  · exact (hg x hx.le).congr (Filter.eventuallyEq_of_mem (Iio_mem_nhds hx) fun u hu ↦
      (ite_eq_right_iff.mpr fun h ↦ absurd (Set.mem_Iio.mp hu) (not_lt.mpr h)).symm)
  · have hL : ContinuousWithinAt (fun u ↦ if x ≤ u then f u else g u) (Set.Iic x) x := by
      refine (hg x le_rfl).continuousWithinAt.congr (fun u hu ↦ ?_)
        (((ite_eq_left_iff (x := f x) (y := g x)).mpr (fun h ↦ absurd le_rfl h)).trans hval)
      by_cases hge : x ≤ u
      · exact ((ite_eq_left_iff (x := f u) (y := g u)).mpr (fun h ↦ absurd hge h)).trans
          (by rw [le_antisymm hu hge, hval])
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h hge
    have hR : ContinuousWithinAt (fun u ↦ if x ≤ u then f u else g u) (Set.Ici x) x :=
      (hf x le_rfl).continuousWithinAt.congr
        (fun u hu ↦ (ite_eq_left_iff (x := f u) (y := g u)).mpr
          (fun h ↦ absurd (Set.mem_Ici.mp hu) h))
        ((ite_eq_left_iff (x := f x) (y := g x)).mpr (fun h ↦ absurd le_rfl h))
    have hunion := hL.union hR
    rwa [Set.Iic_union_Ici, continuousWithinAt_univ] at hunion
  · exact (hf x hx.le).congr (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun u hu ↦
      (ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Ioi.mp hu) (not_lt.mpr (le_of_not_ge h))).symm)

private lemma hasDerivAt_phiZero (x : ℝ) : HasDerivAt phiZero (phiOne x) x := by
  refine hasDerivAt_piecewise
    (f := fun u : ℝ ↦ u / (1 + u))
    (g := fun u : ℝ ↦ -9 + (4 * (u + 1 / 2) + 8) / (1 + (u + 1 / 2) ^ 2))
    (f' := fun u : ℝ ↦ 1 / (1 + u) ^ 2)
    (g' := fun u : ℝ ↦ (4 - 16 * (u + 1 / 2) - 4 * (u + 1 / 2) ^ 2) / (1 + (u + 1 / 2) ^ 2) ^ 2)
    (-1 / 2) (fun u hu ↦ ?_) (fun u _ ↦ ?_) (by norm_num) (by norm_num) x
  · have h1 : 1 + u ≠ 0 := by linarith
    refine ((hasDerivAt_id u).div ((hasDerivAt_id u).const_add 1) h1).congr_deriv ?_
    simp only [id_eq]; field_simp [h1]; ring
  · have hs : HasDerivAt (fun v : ℝ ↦ v + 1 / 2) 1 u := (hasDerivAt_id u).add_const (1 / 2)
    have hnum : HasDerivAt (fun v : ℝ ↦ 4 * (v + 1 / 2) + 8) 4 u :=
      ((hs.const_mul 4).add_const 8).congr_deriv (by ring)
    have hsq0 : HasDerivAt (fun v : ℝ ↦ (v + 1 / 2) * (v + 1 / 2)) (2 * (u + 1 / 2)) u :=
      (hs.mul hs).congr_deriv (by ring)
    have hsq : HasDerivAt (fun v : ℝ ↦ (v + 1 / 2) ^ 2) (2 * (u + 1 / 2)) u := by
      simpa only [← sq] using hsq0
    have hden : HasDerivAt (fun v : ℝ ↦ 1 + (v + 1 / 2) ^ 2) (2 * (u + 1 / 2)) u :=
      (hsq.const_add 1).congr_deriv (by ring)
    exact ((hnum.div hden (by positivity)).const_add (-9)).congr_deriv (by ring)

private lemma hasDerivAt_phiOne (x : ℝ) : HasDerivAt phiOne (phiTwo x) x := by
  refine hasDerivAt_piecewise
    (f := fun u : ℝ ↦ 1 / (1 + u) ^ 2)
    (g := fun u : ℝ ↦ (4 - 16 * (u + 1 / 2) - 4 * (u + 1 / 2) ^ 2) / (1 + (u + 1 / 2) ^ 2) ^ 2)
    (f' := fun u : ℝ ↦ -2 / (1 + u) ^ 3)
    (g' := fun u : ℝ ↦ (-16 - 24 * (u + 1 / 2) + 48 * (u + 1 / 2) ^ 2 + 8 * (u + 1 / 2) ^ 3) /
      (1 + (u + 1 / 2) ^ 2) ^ 3)
    (-1 / 2) (fun u hu ↦ ?_) (fun u _ ↦ ?_) (by norm_num) (by norm_num) x
  · have h1 : 1 + u ≠ 0 := by linarith
    have hlin : HasDerivAt (fun v : ℝ ↦ 1 + v) 1 u :=
      ((hasDerivAt_id u).const_add 1).congr_deriv (by ring)
    have hden0 : HasDerivAt (fun v : ℝ ↦ (1 + v) * (1 + v)) (2 * (1 + u)) u :=
      (hlin.mul hlin).congr_deriv (by ring)
    have hden : HasDerivAt (fun v : ℝ ↦ (1 + v) ^ 2) (2 * (1 + u)) u := by
      simpa only [← sq] using hden0
    refine ((hasDerivAt_const u 1).div hden (pow_ne_zero 2 h1)).congr_deriv ?_
    field_simp [h1]; ring
  · have hs : HasDerivAt (fun v : ℝ ↦ v + 1 / 2) 1 u := (hasDerivAt_id u).add_const (1 / 2)
    have hsq0 : HasDerivAt (fun v : ℝ ↦ (v + 1 / 2) * (v + 1 / 2)) (2 * (u + 1 / 2)) u :=
      (hs.mul hs).congr_deriv (by ring)
    have hsq : HasDerivAt (fun v : ℝ ↦ (v + 1 / 2) ^ 2) (2 * (u + 1 / 2)) u := by
      simpa only [← sq] using hsq0
    have hnum : HasDerivAt (fun v : ℝ ↦ 4 - 16 * (v + 1 / 2) - 4 * (v + 1 / 2) ^ 2)
        (-16 - 8 * (u + 1 / 2)) u :=
      (((hasDerivAt_const u 4).sub (hs.const_mul 16)).sub (hsq.const_mul 4)).congr_deriv (by ring)
    have hbase : HasDerivAt (fun v : ℝ ↦ 1 + (v + 1 / 2) ^ 2) (2 * (u + 1 / 2)) u :=
      (hsq.const_add 1).congr_deriv (by ring)
    have hden0 : HasDerivAt
        (fun v : ℝ ↦ (1 + (v + 1 / 2) ^ 2) * (1 + (v + 1 / 2) ^ 2))
        (2 * (1 + (u + 1 / 2) ^ 2) * (2 * (u + 1 / 2))) u :=
      (hbase.mul hbase).congr_deriv (by ring)
    have hden : HasDerivAt (fun v : ℝ ↦ (1 + (v + 1 / 2) ^ 2) ^ 2)
        (2 * (1 + (u + 1 / 2) ^ 2) * (2 * (u + 1 / 2))) u := by
      simpa only [← sq] using hden0
    have hpos1 : 1 + (u + 1 / 2) ^ 2 ≠ 0 := by positivity
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    field_simp [hpos1]; ring

private lemma continuous_phiTwo : Continuous phiTwo := by
  refine continuous_piecewise
    (f := fun u : ℝ ↦ -2 / (1 + u) ^ 3)
    (g := fun u : ℝ ↦ (-16 - 24 * (u + 1 / 2) + 48 * (u + 1 / 2) ^ 2 + 8 * (u + 1 / 2) ^ 3) /
      (1 + (u + 1 / 2) ^ 2) ^ 3)
    (-1 / 2) (fun u hu ↦ ?_) (fun u _ ↦ ?_) (by norm_num)
  · refine ContinuousAt.div continuousAt_const ((continuousAt_id.const_add 1).pow 3) ?_
    exact pow_ne_zero 3 (by linarith)
  · fun_prop (disch := positivity)

private lemma deriv_phiZero : deriv phiZero = phiOne := funext fun x ↦ (hasDerivAt_phiZero x).deriv
private lemma deriv_phiOne : deriv phiOne = phiTwo := funext fun x ↦ (hasDerivAt_phiOne x).deriv

private lemma contDiff_two_phiZero : ContDiff ℝ 2 phiZero := by
  have h1 : ContDiff ℝ 1 phiOne := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hasDerivAt_phiOne x).differentiableAt, by rw [deriv_phiOne]; exact continuous_phiTwo⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_phiZero x).differentiableAt, by simp, ?_⟩; rwa [deriv_phiZero]

private lemma abs_phiZero_le (x : ℝ) : |phiZero x| ≤ 80 := by
  by_cases hx : -1 / 2 ≤ x
  · rw [phiZero_of_ge hx, abs_le]; have hpos : 0 < 1 + x := by linarith
    exact ⟨(le_div_iff₀ hpos).mpr (by linarith), (div_le_iff₀ hpos).mpr (by linarith)⟩
  · simp only [phiZero, hx, ↓reduceIte]; set t := x + 1 / 2
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hdiv : |(4 * t + 8) / (1 + t ^ 2)| ≤ 10 := by
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_le]
      constructor <;> nlinarith [sq_nonneg (t + 1), sq_nonneg (t - 1)]
    calc |-9 + (4 * t + 8) / (1 + t ^ 2)| ≤ |-9| + |(4 * t + 8) / (1 + t ^ 2)| := abs_add_le _ _
      _ ≤ 80 := by norm_num; linarith

private lemma abs_phiOne_le (x : ℝ) : |phiOne x| ≤ 12 := by
  by_cases hx : -1 / 2 ≤ x
  · simp only [phiOne, hx, ↓reduceIte]; have hpos : 0 < (1 + x) ^ 2 := by nlinarith
    rw [abs_of_pos (div_pos zero_lt_one hpos), div_le_iff₀ hpos]; nlinarith
  · simp only [phiOne, hx, ↓reduceIte]; set t := x + 1 / 2
    have hpos : 0 < (1 + t ^ 2) ^ 2 := by positivity
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_le]
    constructor <;> nlinarith [sq_nonneg (t ^ 2), sq_nonneg (t + 1), sq_nonneg (t - 1)]

private lemma abs_phiTwo_le (x : ℝ) : |phiTwo x| ≤ 80 := by
  by_cases hx : -1 / 2 ≤ x
  · simp only [phiTwo, hx, ↓reduceIte]; have hpos : 0 < (1 + x) ^ 3 := pow_pos (by linarith) 3
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]; norm_num; nlinarith [sq_nonneg (1 + x)]
  · simp only [phiTwo, hx, ↓reduceIte]; set t := x + 1 / 2
    have hpos : 0 < (1 + t ^ 2) ^ 3 := by positivity
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have hcube : (1 + t ^ 2) ^ 3 = 1 + 3 * t ^ 2 + 3 * t ^ 4 + t ^ 6 := by ring
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg t, sq_nonneg (t ^ 2), sq_nonneg (t ^ 3),
      sq_nonneg (t + 1), sq_nonneg (t - 1), sq_nonneg (t ^ 2 + t), sq_nonneg (t ^ 2 - t)]

private lemma norm_iteratedFDeriv_phiZero_le (i : ℕ) (hi : i ≤ 2) (x : ℝ) :
    ‖iteratedFDeriv ℝ i phiZero x‖ ≤ 80 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; interval_cases i
  · simp only [iteratedDeriv_zero, Real.norm_eq_abs]; exact abs_phiZero_le x
  · simp only [iteratedDeriv_one, deriv_phiZero, Real.norm_eq_abs]
    exact (abs_phiOne_le x).trans (by norm_num)
  · rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_phiZero, deriv_phiOne, Real.norm_eq_abs]
    exact abs_phiTwo_le x

private lemma lipschitz_phiZero (x₁ x₂ : ℝ) : |phiZero x₁ - phiZero x₂| ≤ 12 * |x₁ - x₂| := by
  have hmono₁ : Monotone (fun u : ℝ ↦ 12 * u - phiZero u) :=
    monotone_of_hasDerivAt_nonneg
      (fun u ↦ ((hasDerivAt_id u).const_mul 12).sub (hasDerivAt_phiZero u))
      fun u ↦ by dsimp only [Pi.zero_apply]; have h := (abs_le.mp (abs_phiOne_le u)).2; linarith
  have hmono₂ : Monotone (fun u : ℝ ↦ 12 * u + phiZero u) :=
    monotone_of_hasDerivAt_nonneg
      (fun u ↦ ((hasDerivAt_id u).const_mul 12).add (hasDerivAt_phiZero u))
      fun u ↦ by dsimp only [Pi.zero_apply]; have h := (abs_le.mp (abs_phiOne_le u)).1; linarith
  rcases le_total x₁ x₂ with h | h
  · have h1 := hmono₁ h; have h2 := hmono₂ h
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_le]; constructor <;> linarith
  · have h1 := hmono₁ h; have h2 := hmono₂ h
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_le]; constructor <;> linarith

end SmoothDrift

/-! ### 2. One-Dimensional Euclidean Helpers and Rademacher Product Space -/

section Helpers

private abbrev Vec1 := EuclideanSpace ℝ (Fin 1)

private lemma vec1_norm_eq_abs (v : Vec1) : ‖v‖ = |v 0| := by
  have hsq : ‖v‖ ^ 2 = |v 0| ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  have hnonneg : 0 ≤ ‖v‖ := norm_nonneg v; nlinarith [abs_nonneg (v 0)]

private lemma vec1_single_apply (r : ℝ) : (EuclideanSpace.single (0 : Fin 1) r) 0 = r := by simp
private lemma vec1_inner_single (c : ℝ) (v : Vec1) :
    ⟪EuclideanSpace.single (0 : Fin 1) c, v⟫_ℝ = c * v 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, mul_comm]

private def coordCLM : Vec1 →L[ℝ] ℝ where
  toFun v := v 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0

@[simp] private lemma coordCLM_apply (v : Vec1) : coordCLM v = v 0 := rfl

private def singleCLM : ℝ →L[ℝ] Vec1 where
  toFun r := EuclideanSpace.single 0 r
  map_add' x y := by ext i; fin_cases i; simp
  map_smul' c x := by ext i; fin_cases i; simp
  cont := by
    have heq : (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) =
        fun r : ℝ ↦ r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by ext r i; fin_cases i; simp
    rw [heq]; exact continuous_id.smul continuous_const

@[simp] private lemma singleCLM_apply (r : ℝ) : singleCLM r = EuclideanSpace.single 0 r := rfl

private lemma norm_singleCLM_le : ‖singleCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ ?_
  rw [one_mul, Real.norm_eq_abs, singleCLM_apply, vec1_norm_eq_abs, vec1_single_apply]

private lemma isCompact_vec1_Icc {a b : ℝ} : IsCompact {v : Vec1 | v 0 ∈ Set.Icc a b} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max |a| |b|, fun v hv ↦ ?_⟩
  rw [vec1_norm_eq_abs]; rcases hv with ⟨ha, hb⟩
  have hlo : -max |a| |b| ≤ a := (neg_le_neg (le_max_left |a| |b|)).trans (neg_abs_le a)
  have hhi : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right |a| |b|)
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

private def radMeasure : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

private instance : IsProbabilityMeasure radMeasure where
  measure_univ := by simpa [radMeasure] using ENNReal.add_halves 1

private def rademacherVal (s : Fin 2) : ℝ := if s = 0 then (-1 / 2 : ℝ) else (1 / 2 : ℝ)

private lemma integral_radMeasure (φ : ℝ → ℝ) :
    ∫ s : Fin 2, φ (rademacherVal s) ∂radMeasure =
      (1 / 2 : ℝ) * φ (-1 / 2) + (1 / 2 : ℝ) * φ (1 / 2) := by
  have h0 : Integrable (fun s : Fin 2 ↦ φ (rademacherVal s))
      ((1 / 2 : ℝ≥0∞) • Measure.dirac 0) := (integrable_dirac (by simp)).smul_measure (by simp)
  have h1 : Integrable (fun s : Fin 2 ↦ φ (rademacherVal s))
      ((1 / 2 : ℝ≥0∞) • Measure.dirac 1) := (integrable_dirac (by simp)).smul_measure (by simp)
  unfold radMeasure
  rw [integral_add_measure h0 h1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]; simp [rademacherVal]

private abbrev SampleSpace := ℕ → Fin 2
private def probMeas : Measure SampleSpace := Measure.infinitePi (fun _ : ℕ ↦ radMeasure)
private instance : IsProbabilityMeasure probMeas := by unfold probMeas; infer_instance
private def noiseSeq (k : ℕ) (ω : SampleSpace) : Fin 2 := ω k
private lemma measurable_noiseSeq (k : ℕ) : Measurable (noiseSeq k) := measurable_pi_apply k

private lemma integral_noiseSeq_succ (k : ℕ) (φ : ℝ → ℝ) :
    ∫ ω : SampleSpace, φ (rademacherVal (noiseSeq (k + 1) ω)) ∂probMeas =
      (1 / 2 : ℝ) * φ (-1 / 2) + (1 / 2 : ℝ) * φ (1 / 2) := by
  have hmap : probMeas.map (noiseSeq (k + 1)) = radMeasure :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ radMeasure) (k + 1)
  have hm : Measurable (fun s : Fin 2 ↦ φ (rademacherVal s)) := measurable_of_countable _
  rw [← integral_radMeasure φ, ← hmap,
    integral_map (measurable_noiseSeq (k + 1)).aemeasurable hm.aestronglyMeasurable]

@[instance_reducible]
private def coordFilt (k : ℕ) : MeasurableSpace SampleSpace :=
  ⨆ i ≤ k, MeasurableSpace.comap (fun ω : SampleSpace ↦ ω i) inferInstance

private lemma coordFilt_mono {i j : ℕ} (hij : i ≤ j) : coordFilt i ≤ coordFilt j :=
  biSup_mono fun _ h ↦ h.trans hij

private lemma coordFilt_le_pi (k : ℕ) : coordFilt k ≤ MeasurableSpace.pi :=
  iSup₂_le fun i _ ↦ (measurable_pi_apply i).comap_le

private lemma measurable_coord_coordFilt {i k : ℕ} (hik : i ≤ k) :
    Measurable[coordFilt k] (fun ω : SampleSpace ↦ ω i) :=
  Measurable.of_comap_le (le_iSup₂
    (f := fun j _ ↦ MeasurableSpace.comap (fun ω : SampleSpace ↦ ω j) inferInstance) i hik)

private lemma indep_coordFilt_succ (k : ℕ) :
    Indep (coordFilt k) (MeasurableSpace.comap (fun ω : SampleSpace ↦ ω (k + 1)) inferInstance)
      probMeas := by
  have hi : iIndep (fun i : ℕ ↦ MeasurableSpace.comap (fun ω : SampleSpace ↦ ω i) inferInstance)
      probMeas := (iIndepFun_infinitePi (X := fun _ (s : Fin 2) ↦ s) fun _ ↦ measurable_id).iIndep
  have hle : ∀ i : ℕ, MeasurableSpace.comap (fun ω : SampleSpace ↦ ω i) inferInstance ≤
      MeasurableSpace.pi := fun i ↦ (measurable_pi_apply i).comap_le
  have hdisj : Disjoint {i : ℕ | i ≤ k} {k + 1} := by rw [Set.disjoint_singleton_right]; simp
  simpa [coordFilt, iSup_singleton] using indep_iSup_of_disjoint hle hi hdisj

private lemma condExp_eq_const_of_indep {m : MeasurableSpace SampleSpace}
    (hm : m ≤ MeasurableSpace.pi) {f : SampleSpace → ℝ} (hf : Integrable f probMeas)
    (hind : Indep m (MeasurableSpace.comap f inferInstance) probMeas) :
    probMeas[f | m] =ᵐ[probMeas] fun _ ↦ ∫ ω, f ω ∂probMeas := by
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hf (fun _ _ _ ↦ integrableOn_const)
    (fun s hs _ ↦ ?_) stronglyMeasurable_const.aestronglyMeasurable
  rw [setIntegral_const, smul_eq_mul, ← integral_indicator (hm s hs)]
  have hindFun : IndepFun (s.indicator (fun _ ↦ (1 : ℝ))) f probMeas := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hind (measurable_one.indicator hs).comap_le
  have hmul : ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω * f ω ∂probMeas =
      (∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω ∂probMeas) * ∫ ω, f ω ∂probMeas :=
    hindFun.integral_fun_mul_eq_mul_integral
      ((measurable_one.indicator hs).mono hm le_rfl).aestronglyMeasurable hf.1
  simp_rw [show ∀ ω, s.indicator f ω = s.indicator (fun _ ↦ (1 : ℝ)) ω * f ω from
    fun ω ↦ by by_cases hω : ω ∈ s <;> simp [hω]]
  rw [hmul, ← integral_indicator_one (hm s hs)]; rfl

private def unifKernel : Vec1 → Vec1 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ _ ↦ Matrix.of fun _ _ ↦ (1 / 2 : ℝ)

private lemma unifKernel_isStochastic (x y : Vec1) :
    ProbabilityTheory.IsStochasticMatrix (unifKernel x y) :=
  ⟨fun _ _ ↦ by simp only [unifKernel, Matrix.of_apply]; norm_num,
   fun _ ↦ by simp only [unifKernel, Fin.sum_univ_two, Matrix.of_apply]; norm_num⟩

private lemma unifKernel_isUnichain (x y : Vec1) : (unifKernel x y).IsUnichain := by
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos (unifKernel_isStochastic x y)]
  exact ⟨0, fun _ ↦ ⟨1, by simp only [pow_one, unifKernel, Matrix.of_apply]; norm_num⟩⟩

private lemma unifKernel_stationary (x y : Vec1) (ξ : Fin 2) :
    (unifKernel_isUnichain x y).stationary ξ = 1 / 2 := by
  let π₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hprob : ProbabilityTheory.IsProbDist π₀ :=
    ProbabilityTheory.isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [π₀]⟩
  have hstat : ProbabilityTheory.IsStationaryMeasure (unifKernel x y) π₀ := by
    rw [ProbabilityTheory.isStationaryMeasure_iff]
    ext j; simp only [π₀, unifKernel, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
    norm_num
  exact (congrFun ((unifKernel_isUnichain x y).eq_stationary hprob hstat) ξ).symm

end Helpers

/-! ### 3. Fast and Slow Dynamics and Standing Assumptions -/

section DynamicsAndAssumptions

private def fastField (x _y : Vec1) (ξ : Fin 2) : Vec1 :=
  EuclideanSpace.single 0 (phiZero (x 0) + rademacherVal ξ)

private def slowFieldAbs (x y : Vec1) (_ξ : Fin 2) : Vec1 := EuclideanSpace.single 0 (y 0 - |x 0|)
private def slowFieldLin (x y : Vec1) (_ξ : Fin 2) : Vec1 := EuclideanSpace.single 0 (y 0 - x 0)
private def setX : Set Vec1 := {v : Vec1 | v 0 ∈ Set.Icc (-1 / 2 : ℝ) 1}
private def setY : Set Vec1 := {v : Vec1 | v 0 ∈ Set.Icc (-1 : ℝ) 1}
private def eqMapH (_y : Vec1) : Vec1 := 0

private lemma avgFastField_eq (x y : Vec1) :
    avgFastField fastField unifKernel unifKernel_isUnichain x y =
      EuclideanSpace.single 0 (phiZero (x 0)) := by
  ext i; fin_cases i
  simp only [avgFastField_def, unifKernel_stationary, fastField, Fin.sum_univ_two,
    rademacherVal, Fin.isValue, ↓reduceIte, one_ne_zero]
  change (1 / 2 : ℝ) * (phiZero (x 0) + -1 / 2) + (1 / 2 : ℝ) * (phiZero (x 0) + 1 / 2) =
    phiZero (x 0)
  ring

private lemma avgSlowFieldAbs_eq (x y : Vec1) :
    avgSlowField slowFieldAbs unifKernel unifKernel_isUnichain x y =
      EuclideanSpace.single 0 (y 0 - |x 0|) := by
  ext i; fin_cases i
  simp only [avgSlowField_def, unifKernel_stationary, slowFieldAbs, Fin.sum_univ_two]
  change (1 / 2 : ℝ) * (y 0 - |x 0|) + (1 / 2 : ℝ) * (y 0 - |x 0|) = y 0 - |x 0|
  ring

private lemma avgSlowFieldLin_eq (x y : Vec1) :
    avgSlowField slowFieldLin unifKernel unifKernel_isUnichain x y =
      EuclideanSpace.single 0 (y 0 - x 0) := by
  ext i; fin_cases i
  simp only [avgSlowField_def, unifKernel_stationary, slowFieldLin, Fin.sum_univ_two]
  change (1 / 2 : ℝ) * (y 0 - x 0) + (1 / 2 : ℝ) * (y 0 - x 0) = y 0 - x 0
  ring

private lemma assumptionA3_holds :
    AssumptionA3 fastField (avgFastField fastField unifKernel unifKernel_isUnichain)
      setX setY eqMapH 12 (1 / 4) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro x₁ x₂ y₁ y₂ ξ
    rw [show fastField x₁ y₁ ξ - fastField x₂ y₂ ξ =
      EuclideanSpace.single 0 (phiZero (x₁ 0) - phiZero (x₂ 0)) by
        ext i; fin_cases i; simp [fastField],
      vec1_norm_eq_abs, vec1_single_apply, vec1_norm_eq_abs]
    calc |phiZero (x₁ 0) - phiZero (x₂ 0)| ≤ 12 * |x₁ 0 - x₂ 0| := lipschitz_phiZero _ _
      _ ≤ 12 * (|x₁ 0 - x₂ 0| + ‖y₁ - y₂‖) := by linarith [norm_nonneg (y₁ - y₂)]
  · intro x₁ hx₁ x₂ hx₂ y _
    rw [avgFastField_eq, avgFastField_eq,
      show EuclideanSpace.single (0 : Fin 1) (phiZero (x₁ 0)) -
        EuclideanSpace.single (0 : Fin 1) (phiZero (x₂ 0)) =
        EuclideanSpace.single (0 : Fin 1) (phiZero (x₁ 0) - phiZero (x₂ 0)) by
          ext i; fin_cases i; simp,
      vec1_inner_single, vec1_norm_eq_abs]
    change (1 / 4 : ℝ) * |x₁ 0 - x₂ 0| ^ 2 ≤ (phiZero (x₁ 0) - phiZero (x₂ 0)) * (x₁ 0 - x₂ 0)
    rcases hx₁ with ⟨hx₁l, hx₁u⟩; rcases hx₂ with ⟨hx₂l, hx₂u⟩
    rw [phiZero_of_ge hx₁l, phiZero_of_ge hx₂l]
    have hp₁ : 0 < 1 + x₁ 0 := by linarith
    have hp₂ : 0 < 1 + x₂ 0 := by linarith
    have hprod_le : (1 + x₁ 0) * (1 + x₂ 0) ≤ 4 := by nlinarith
    rw [show (x₁ 0 / (1 + x₁ 0) - x₂ 0 / (1 + x₂ 0)) * (x₁ 0 - x₂ 0) =
      ((1 + x₁ 0) * (1 + x₂ 0))⁻¹ * (x₁ 0 - x₂ 0) ^ 2 by
        rw [div_eq_inv_mul]; field_simp [hp₁.ne', hp₂.ne']; ring, sq_abs]
    exact mul_le_mul_of_nonneg_right
      (by simpa using inv_anti₀ (mul_pos hp₁ hp₂) hprod_le) (sq_nonneg _)
  · intro y _
    refine ⟨?_, by ext i; fin_cases i; simp [avgFastField_eq, eqMapH, phiZero_zero]⟩
    simp only [setX, eqMapH, Set.mem_ofPred_eq, PiLp.zero_apply, Set.mem_Icc]
    constructor <;> norm_num

private lemma assumptionA4_abs_holds :
    AssumptionA4 slowFieldAbs (avgSlowField slowFieldAbs unifKernel unifKernel_isUnichain)
      setY eqMapH 0 1 (1 : ℝ) := by
  refine ⟨by norm_num, by norm_num, ?_, by simp [setY],
    by ext i; fin_cases i; simp [avgSlowFieldAbs_eq, eqMapH], ?_⟩
  · intro x₁ x₂ y₁ y₂ ξ
    rw [show slowFieldAbs x₁ y₁ ξ - slowFieldAbs x₂ y₂ ξ =
      EuclideanSpace.single 0 ((y₁ 0 - |x₁ 0|) - (y₂ 0 - |x₂ 0|)) by
        ext i; fin_cases i; simp [slowFieldAbs],
      vec1_norm_eq_abs, vec1_single_apply, vec1_norm_eq_abs, vec1_norm_eq_abs, one_mul,
      PiLp.sub_apply, PiLp.sub_apply,
      show (y₁ 0 - |x₁ 0|) - (y₂ 0 - |x₂ 0|) = (y₁ 0 - y₂ 0) + (|x₂ 0| - |x₁ 0|) by ring]
    linarith [abs_add_le (y₁ 0 - y₂ 0) (|x₂ 0| - |x₁ 0|),
      abs_abs_sub_abs_le_abs_sub (x₂ 0) (x₁ 0), abs_sub_comm (x₂ 0) (x₁ 0)]
  · intro y _
    rw [avgSlowFieldAbs_eq, sub_zero, one_mul, vec1_inner_single, vec1_norm_eq_abs]
    simp [eqMapH, sq]

private lemma assumptionA4_lin_holds :
    AssumptionA4 slowFieldLin (avgSlowField slowFieldLin unifKernel unifKernel_isUnichain)
      setY eqMapH 0 1 (1 : ℝ) := by
  refine ⟨by norm_num, by norm_num, ?_, by simp [setY],
    by ext i; fin_cases i; simp [avgSlowFieldLin_eq, eqMapH], ?_⟩
  · intro x₁ x₂ y₁ y₂ ξ
    rw [show slowFieldLin x₁ y₁ ξ - slowFieldLin x₂ y₂ ξ =
      EuclideanSpace.single 0 ((y₁ 0 - x₁ 0) - (y₂ 0 - x₂ 0)) by
        ext i; fin_cases i; simp [slowFieldLin],
      vec1_norm_eq_abs, vec1_single_apply, vec1_norm_eq_abs, vec1_norm_eq_abs, one_mul,
      PiLp.sub_apply, PiLp.sub_apply,
      show (y₁ 0 - x₁ 0) - (y₂ 0 - x₂ 0) = (y₁ 0 - y₂ 0) - (x₁ 0 - x₂ 0) by ring]
    linarith [abs_sub (y₁ 0 - y₂ 0) (x₁ 0 - x₂ 0)]
  · intro y _
    rw [avgSlowFieldLin_eq, sub_zero, one_mul, vec1_inner_single, vec1_norm_eq_abs]
    simp [eqMapH, sq]

private lemma iteratedFDeriv_two_clm_eq_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (p : E) :
    iteratedFDeriv ℝ 2 T p = 0 := by
  have h1 : iteratedFDeriv ℝ 1 T = fun _ ↦ (continuousMultilinearCurryFin1 ℝ E F).symm T := by
    ext x m; simp [iteratedFDeriv_one_apply]
  ext m; rw [iteratedFDeriv_succ_apply_left, h1, fderiv_const_apply]; simp

private lemma norm_iteratedFDeriv_one_clm_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (p : E) :
    ‖iteratedFDeriv ℝ 1 T p‖ ≤ ‖T‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg T) fun m ↦ ?_
  rw [iteratedFDeriv_one_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
    T.hasFDerivAt.fderiv]
  exact T.le_opNorm (m 0)

private lemma assumptionB1_lin_holds :
    AssumptionB1 (avgFastField fastField unifKernel unifKernel_isUnichain)
      (avgSlowField slowFieldLin unifKernel unifKernel_isUnichain) eqMapH 0 160 0 := by
  let L_fst : (Vec1 × Vec1) →L[ℝ] ℝ := coordCLM.comp (ContinuousLinearMap.fst ℝ Vec1 Vec1)
  let G_lin : (Vec1 × Vec1) →L[ℝ] Vec1 :=
    singleCLM.comp (coordCLM.comp (ContinuousLinearMap.snd ℝ Vec1 Vec1) - L_fst)
  have hf_eq : (fun p : Vec1 × Vec1 ↦
      avgFastField fastField unifKernel unifKernel_isUnichain p.1 p.2) =
      singleCLM ∘ (phiZero ∘ L_fst) := by ext p i; fin_cases i; simp [avgFastField_eq, L_fst]
  have hg_eq : (fun p : Vec1 × Vec1 ↦
      avgSlowField slowFieldLin unifKernel unifKernel_isUnichain p.1 p.2) = G_lin := by
    ext p i; fin_cases i; simp [avgSlowFieldLin_eq, G_lin, L_fst]
  have hL_fst_norm : ‖L_fst‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
    rw [one_mul, Real.norm_eq_abs]; change |p.1 0| ≤ ‖p‖; rw [← vec1_norm_eq_abs]
    exact norm_fst_le p
  refine ⟨by norm_num, le_rfl,
    by rw [hf_eq]; exact singleCLM.contDiff.comp (contDiff_two_phiZero.comp L_fst.contDiff),
    by rw [hg_eq]; exact G_lin.contDiff, fun p ↦ ?_,
    fun p ↦ by rw [hg_eq, iteratedFDeriv_two_clm_eq_zero, norm_zero], ?_, ?_⟩
  · rw [hf_eq]
    have hcomp : ‖iteratedFDeriv ℝ 2 (phiZero ∘ L_fst) p‖ ≤ 160 := by
      have h := norm_iteratedFDeriv_comp_le contDiff_two_phiZero L_fst.contDiff le_rfl p
        (C := 80) (D := 1) (fun i hi ↦ norm_iteratedFDeriv_phiZero_le i hi (L_fst p))
        (fun i hi1 hi2 ↦ by
          interval_cases i
          · rw [pow_one]; exact (norm_iteratedFDeriv_one_clm_le L_fst p).trans hL_fst_norm
          · rw [iteratedFDeriv_two_clm_eq_zero, norm_zero]; norm_num)
      linarith [show (Nat.factorial 2 : ℝ) * 80 * 1 ^ 2 = 160 by norm_num]
    calc ‖iteratedFDeriv ℝ 2 (singleCLM ∘ (phiZero ∘ L_fst)) p‖
        ≤ ‖singleCLM‖ * ‖iteratedFDeriv ℝ 2 (phiZero ∘ L_fst) p‖ :=
          singleCLM.norm_iteratedFDeriv_comp_left
            ((contDiff_two_phiZero.comp L_fst.contDiff).contDiffAt) le_rfl
      _ ≤ 1 * 160 := mul_le_mul norm_singleCLM_le hcomp (norm_nonneg _) zero_le_one
      _ = 160 := one_mul _
  · have hjxx :
        jacobianXX (avgFastField fastField unifKernel unifKernel_isUnichain) (eqMapH 0) 0 = 1 := by
      have hfd : HasFDerivAt
          (fun x' : Vec1 ↦ avgFastField fastField unifKernel unifKernel_isUnichain x' 0)
          (singleCLM.comp ((1 : ℝ) • coordCLM)) 0 := by
        rw [show (fun x' : Vec1 ↦ avgFastField fastField unifKernel unifKernel_isUnichain x' 0) =
          singleCLM ∘ (phiZero ∘ coordCLM) by ext x' i; fin_cases i; simp [avgFastField_eq]]
        exact singleCLM.hasFDerivAt.comp 0
          ((by simpa [phiOne_zero] using hasDerivAt_phiZero 0 :
            HasDerivAt phiZero 1 (coordCLM 0)).comp_hasFDerivAt 0 coordCLM.hasFDerivAt)
      ext i j; fin_cases i; fin_cases j
      simp [jacobianXX_def, clmToMatrix_apply, partialFDerivFst_def, eqMapH, hfd.fderiv]
    rw [hjxx]; exact Matrix.isHurwitzStable_neg_one
  · have hjxy :
        jacobianXY (avgFastField fastField unifKernel unifKernel_isUnichain) (eqMapH 0) 0 = 0 := by
      have hfd : HasFDerivAt
          (fun y' : Vec1 ↦ avgFastField fastField unifKernel unifKernel_isUnichain 0 y')
          (0 : Vec1 →L[ℝ] Vec1) (0 : Vec1) := by
        rw [show (fun y' : Vec1 ↦ avgFastField fastField unifKernel unifKernel_isUnichain 0 y') =
          fun _ ↦ 0 by ext y' i; fin_cases i; simp [avgFastField_eq, phiZero_zero]]
        exact hasFDerivAt_const (0 : Vec1) (0 : Vec1)
      ext i j; fin_cases i; fin_cases j
      simp [jacobianXY_def, clmToMatrix_apply, partialFDerivSnd_def, eqMapH, hfd.fderiv]
    have hjyy :
        jacobianYY (avgSlowField slowFieldLin unifKernel unifKernel_isUnichain)
          (eqMapH 0) 0 = 1 := by
      have hfd : HasFDerivAt
          (fun y' : Vec1 ↦ avgSlowField slowFieldLin unifKernel unifKernel_isUnichain 0 y')
          (ContinuousLinearMap.id ℝ Vec1) (0 : Vec1) := by
        rw [show (fun y' : Vec1 ↦ avgSlowField slowFieldLin unifKernel unifKernel_isUnichain 0 y') =
          id by ext y' i; fin_cases i; simp [avgSlowFieldLin_eq]]
        exact hasFDerivAt_id (0 : Vec1)
      ext i j; fin_cases i; fin_cases j
      simp [jacobianYY_def, clmToMatrix_apply, partialFDerivSnd_def, eqMapH, hfd.fderiv]
    rw [schurComplementDelta_def, hjxy, hjyy, Matrix.mul_zero, sub_zero]
    exact Matrix.isHurwitzStable_neg_one

end DynamicsAndAssumptions

/-! ### 4. Trajectory Construction, Measurability, and Invariant Domain Containment -/

section Trajectories

private def fastTraj (α : ℝ) : ℕ → SampleSpace → Vec1
  | 0, _ => 0
  | k + 1, ω => fastTraj α k ω - α • fastField (fastTraj α k ω) 0 (noiseSeq (k + 1) ω)

private def slowTrajAbs (α β : ℝ) : ℕ → SampleSpace → Vec1
  | 0, _ => 0
  | k + 1, ω =>
      slowTrajAbs α β k ω -
        β • slowFieldAbs (fastTraj α k ω) (slowTrajAbs α β k ω) (noiseSeq (k + 1) ω)

private def slowTrajLin (α β : ℝ) : ℕ → SampleSpace → Vec1
  | 0, _ => 0
  | k + 1, ω =>
      slowTrajLin α β k ω -
        β • slowFieldLin (fastTraj α k ω) (slowTrajLin α β k ω) (noiseSeq (k + 1) ω)

private lemma fastTraj_slowTrajAbs_isTTSA (α β : ℝ) :
    IsTTSARecursion fastField slowFieldAbs α β (fastTraj α) (slowTrajAbs α β) noiseSeq :=
  fun _ _ ↦ ⟨rfl, rfl⟩

private lemma fastTraj_slowTrajLin_isTTSA (α β : ℝ) :
    IsTTSARecursion fastField slowFieldLin α β (fastTraj α) (slowTrajLin α β) noiseSeq :=
  fun _ _ ↦ ⟨rfl, rfl⟩

private lemma measurable_fastTraj_coordFilt (α : ℝ) (k : ℕ) :
    Measurable[coordFilt k] (fastTraj α k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hprev : Measurable[coordFilt (k + 1)] (fastTraj α k) :=
      ih.mono (coordFilt_mono (Nat.le_succ k)) le_rfl
    have hnoise : Measurable[coordFilt (k + 1)]
        (fun ω : SampleSpace ↦ rademacherVal (noiseSeq (k + 1) ω)) :=
      (measurable_of_countable rademacherVal).comp (measurable_coord_coordFilt le_rfl)
    have hphi : Measurable[coordFilt (k + 1)] (fun ω : SampleSpace ↦ phiZero (fastTraj α k ω 0)) :=
      (contDiff_two_phiZero.continuous.measurable.comp coordCLM.continuous.measurable).comp hprev
    have hfield : Measurable[coordFilt (k + 1)]
        (fun ω : SampleSpace ↦ fastField (fastTraj α k ω) 0 (noiseSeq (k + 1) ω)) := by
      have heq : (fun ω : SampleSpace ↦ fastField (fastTraj α k ω) 0 (noiseSeq (k + 1) ω)) =
          fun ω ↦ singleCLM (phiZero (fastTraj α k ω 0) + rademacherVal (noiseSeq (k + 1) ω)) := by
        ext ω i; fin_cases i; simp [fastField]
      rw [heq]; exact singleCLM.continuous.measurable.comp (hphi.add hnoise)
    exact hprev.sub (hfield.const_smul α)

private lemma measurable_slowTraj_coordFilt_of_cont (α : ℝ) {y : ℕ → SampleSpace → Vec1}
    {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) (hy0 : y 0 = fun _ ↦ 0)
    (hystep : ∀ k ω,
      y (k + 1) ω = y k ω - singleCLM (φ (coordCLM (fastTraj α k ω), coordCLM (y k ω))))
    (k : ℕ) : Measurable[coordFilt k] (y k) := by
  induction k with
  | zero => rw [hy0]; exact measurable_const
  | succ k ih =>
    have hx : Measurable[coordFilt (k + 1)] (fastTraj α k) :=
      (measurable_fastTraj_coordFilt α k).mono (coordFilt_mono (Nat.le_succ k)) le_rfl
    have hy : Measurable[coordFilt (k + 1)] (y k) :=
      ih.mono (coordFilt_mono (Nat.le_succ k)) le_rfl
    have hterm : Measurable[coordFilt (k + 1)]
        (fun ω ↦ singleCLM (φ (coordCLM (fastTraj α k ω), coordCLM (y k ω)))) :=
      (singleCLM.continuous.measurable.comp hφ.measurable).comp
        ((coordCLM.continuous.measurable.comp hx).prodMk (coordCLM.continuous.measurable.comp hy))
    have heq : y (k + 1) =
        fun ω ↦ y k ω - singleCLM (φ (coordCLM (fastTraj α k ω), coordCLM (y k ω))) :=
      funext (hystep k)
    rw [heq]; exact hy.sub hterm

private lemma measurable_slowTrajAbs_coordFilt (α β : ℝ) (k : ℕ) :
    Measurable[coordFilt k] (slowTrajAbs α β k) :=
  measurable_slowTraj_coordFilt_of_cont α (φ := fun p : ℝ × ℝ ↦ β * (p.2 - |p.1|))
    (by fun_prop) rfl (fun k' ω' ↦ by ext i; fin_cases i; simp [slowTrajAbs, slowFieldAbs]) k

private lemma measurable_slowTrajLin_coordFilt (α β : ℝ) (k : ℕ) :
    Measurable[coordFilt k] (slowTrajLin α β k) :=
  measurable_slowTraj_coordFilt_of_cont α (φ := fun p : ℝ × ℝ ↦ β * (p.2 - p.1))
    (by fun_prop) rfl (fun k' ω' ↦ by ext i; fin_cases i; simp [slowTrajLin, slowFieldLin]) k

private lemma measurable_fastTraj (α : ℝ) (k : ℕ) : Measurable (fastTraj α k) :=
  (measurable_fastTraj_coordFilt α k).mono (coordFilt_le_pi k) le_rfl
private lemma measurable_slowTrajAbs (α β : ℝ) (k : ℕ) : Measurable (slowTrajAbs α β k) :=
  (measurable_slowTrajAbs_coordFilt α β k).mono (coordFilt_le_pi k) le_rfl
private lemma measurable_slowTrajLin (α β : ℝ) (k : ℕ) : Measurable (slowTrajLin α β k) :=
  (measurable_slowTrajLin_coordFilt α β k).mono (coordFilt_le_pi k) le_rfl

private lemma stepSigmaAlgebra_le_coordFilt {y : ℕ → SampleSpace → Vec1}
    (hy : ∀ k, Measurable[coordFilt k] (y k)) (α : ℝ) (k : ℕ) :
    stepSigmaAlgebra (fastTraj α) y noiseSeq k ≤ coordFilt k := by
  induction k with
  | zero =>
    rw [stepSigmaAlgebra_zero]; exact ((measurable_fastTraj_coordFilt α 0).prodMk (hy 0)).comap_le
  | succ k ih =>
    rw [stepSigmaAlgebra_succ]
    refine sup_le (ih.trans (coordFilt_mono (Nat.le_succ k))) ?_
    exact ((measurable_fastTraj_coordFilt α (k + 1)).prodMk
      ((hy (k + 1)).prodMk (measurable_coord_coordFilt le_rfl))).comap_le

private lemma assumptionA2_holds {y : ℕ → SampleSpace → Vec1}
    (hy : ∀ k, Measurable[coordFilt k] (y k)) (α : ℝ) :
    AssumptionA2 probMeas (fastTraj α) y noiseSeq unifKernel 0 := by
  refine ⟨le_rfl, unifKernel_isUnichain, fun _ _ _ _ _ _ ↦ by simp [unifKernel], ?_⟩
  intro k _ ξ'
  let ind : SampleSpace → ℝ :=
    Set.indicator {ω : SampleSpace | noiseSeq (k + 1) ω = ξ'} (fun _ ↦ (1 : ℝ))
  have hind_int : Integrable ind probMeas := (integrable_const (1 : ℝ)).indicator
    (measurable_noiseSeq (k + 1) (measurableSet_singleton ξ'))
  have hind_meas_succ :
      Measurable[MeasurableSpace.comap (fun ω : SampleSpace ↦ ω (k + 1)) inferInstance] ind :=
    (measurable_of_countable (Set.indicator {ξ'} (fun _ ↦ (1 : ℝ)))).comp (comap_measurable _)
  have hindep : Indep (stepSigmaAlgebra (fastTraj α) y noiseSeq k)
      (MeasurableSpace.comap ind inferInstance) probMeas :=
    indep_of_indep_of_le (indep_coordFilt_succ k)
      (stepSigmaAlgebra_le_coordFilt hy α k) hind_meas_succ.comap_le
  refine (condExp_eq_const_of_indep
    ((stepSigmaAlgebra_le_coordFilt hy α k).trans (coordFilt_le_pi k)) hind_int hindep).trans
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hmap : probMeas.map (noiseSeq (k + 1)) = radMeasure :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ radMeasure) (k + 1)
  have hint_eq : ∫ ω', ind ω' ∂probMeas = radMeasure.real {ξ'} := by
    rw [show (∫ ω', ind ω' ∂probMeas) =
        ∫ ω', (Set.indicator {ξ'} (fun _ ↦ (1 : ℝ))) (noiseSeq (k + 1) ω') ∂probMeas from rfl,
      ← integral_map (measurable_noiseSeq (k + 1)).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable,
      hmap, integral_indicator (measurableSet_singleton ξ'), setIntegral_const, smul_eq_mul,
      mul_one]
  rw [hint_eq, Measure.real_def]
  fin_cases ξ' <;> simp [radMeasure, unifKernel]

private lemma indepFun_fastCoord_noise (α : ℝ) (k : ℕ) :
    IndepFun (fun ω : SampleSpace ↦ fastTraj α k ω 0)
      (fun ω : SampleSpace ↦ rademacherVal (noiseSeq (k + 1) ω)) probMeas := by
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le (indep_coordFilt_succ k) ?_ ?_
  · exact (coordCLM.continuous.measurable.comp (measurable_fastTraj_coordFilt α k)).comap_le
  · exact ((measurable_of_countable rademacherVal).comp (comap_measurable _)).comap_le

private lemma fastTraj_mem_setX {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 8)
    (k : ℕ) (ω : SampleSpace) : fastTraj α k ω ∈ setX := by
  induction k with
  | zero =>
    simp only [setX, fastTraj, Set.mem_ofPred_eq, PiLp.zero_apply, Set.mem_Icc]
    constructor <;> norm_num
  | succ k ih =>
    rcases ih with ⟨hul, huu⟩
    set u := fastTraj α k ω 0
    set z := rademacherVal (noiseSeq (k + 1) ω)
    have hz : -1 / 2 ≤ z ∧ z ≤ 1 / 2 := by
      dsimp only [z, rademacherVal]; split_ifs <;> constructor <;> norm_num
    have hstep : fastTraj α (k + 1) ω 0 = u - α * (u / (1 + u) + z) := by
      simp only [fastTraj, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, fastField,
        vec1_single_apply, phiZero_of_ge hul, u, z]
    simp only [setX, Set.mem_ofPred_eq, Set.mem_Icc]; rw [hstep]
    have hp : 0 < 1 + u := by linarith
    have h2 : u - 1 * (u / (1 + u) + z) = u ^ 2 / (1 + u) - z := by field_simp [hp.ne']; ring
    by_cases hd : 0 ≤ u / (1 + u) + z
    · refine ⟨?_, by nlinarith⟩
      have h1 : u - 1 * (u / (1 + u) + z) ≤ u - α * (u / (1 + u) + z) := by nlinarith
      have h3 : 0 ≤ u ^ 2 / (1 + u) := by positivity
      linarith [hz.2]
    · push Not at hd
      refine ⟨by nlinarith, ?_⟩
      have h1 : u - α * (u / (1 + u) + z) ≤ u - 1 * (u / (1 + u) + z) := by nlinarith
      have h3 : u ^ 2 / (1 + u) ≤ 1 / 2 := by rw [div_le_div_iff₀ hp zero_lt_two]; nlinarith
      linarith [hz.1]

private lemma slowTraj_mem_setY_of_step {y : ℕ → SampleSpace → Vec1}
    {z : ℕ → SampleSpace → ℝ} {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1 / 8)
    (hy0 : ∀ ω, y 0 ω 0 = 0) (hz_bound : ∀ k ω, |z k ω| ≤ 1)
    (hystep : ∀ k ω, y (k + 1) ω 0 = (1 - β) * y k ω 0 + β * z k ω)
    (k : ℕ) (ω : SampleSpace) : y k ω ∈ setY := by
  induction k with
  | zero => simp only [setY, Set.mem_ofPred_eq, hy0 ω, Set.mem_Icc]; constructor <;> norm_num
  | succ k ih =>
    rcases ih with ⟨hvl, hvu⟩; rcases abs_le.mp (hz_bound k ω) with ⟨hzl, hzu⟩
    simp only [setY, Set.mem_ofPred_eq, Set.mem_Icc]; rw [hystep k ω]
    have h1β : 0 ≤ 1 - β := by linarith
    constructor <;> nlinarith

private lemma fastCoord_abs_le_one_of_mem {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 8)
    (k : ℕ) (ω : SampleSpace) : |fastTraj α k ω 0| ≤ 1 := by
  rcases fastTraj_mem_setX hα₀ hα₁ k ω with ⟨hul, huu⟩; exact abs_le.mpr ⟨by linarith, huu⟩

private lemma slowCoord_abs_le_one_of_mem {y : ℕ → SampleSpace → Vec1}
    (hy : ∀ k ω, y k ω ∈ setY) (k : ℕ) (ω : SampleSpace) : |y k ω 0| ≤ 1 := by
  rcases hy k ω with ⟨hl, hu⟩; exact abs_le.mpr ⟨hl, hu⟩

private lemma slowTrajAbs_mem_setY {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 8)
    (hβ₀ : 0 < β) (hβα : β ≤ α) (k : ℕ) (ω : SampleSpace) : slowTrajAbs α β k ω ∈ setY :=
  slowTraj_mem_setY_of_step (z := fun k' ω' ↦ |fastTraj α k' ω' 0|)
    hβ₀ (hβα.trans hα₁) (fun _ ↦ by simp [slowTrajAbs])
    (fun k' ω' ↦ by rw [abs_abs]; exact fastCoord_abs_le_one_of_mem hα₀ hα₁ k' ω')
    (fun k' ω' ↦ by simp [slowTrajAbs, slowFieldAbs]; ring) k ω

private lemma slowTrajLin_mem_setY {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 8)
    (hβ₀ : 0 < β) (hβα : β ≤ α) (k : ℕ) (ω : SampleSpace) : slowTrajLin α β k ω ∈ setY :=
  slowTraj_mem_setY_of_step (z := fun k' ω' ↦ fastTraj α k' ω' 0)
    hβ₀ (hβα.trans hα₁) (fun _ ↦ by simp [slowTrajLin])
    (fastCoord_abs_le_one_of_mem hα₀ hα₁)
    (fun k' ω' ↦ by simp [slowTrajLin, slowFieldLin]; ring) k ω

private lemma assumptionA1_of_mem_setY {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 8)
    {y : ℕ → SampleSpace → Vec1} (hy : ∀ k ω, y k ω ∈ setY) :
    AssumptionA1 probMeas setX setY (fastTraj α) y :=
  ⟨isCompact_vec1_Icc, isCompact_vec1_Icc, fun k ↦
    ⟨Filter.Eventually.of_forall (fastTraj_mem_setX hα₀ hα₁ k),
     Filter.Eventually.of_forall (hy k)⟩⟩

end Trajectories

/-! ### 5. Moment Recursions, Liminf Helpers, and Main Lower-Bound Proofs -/

section MomentsAndProofs

private def psiSmooth (α u : ℝ) : ℝ := u - α * phiZero u

private lemma psiSmooth_eq_of_mem {α u : ℝ} (hu : u ∈ Set.Icc (-1 / 2 : ℝ) 1) :
    psiSmooth α u = u - α * (u / (1 + u)) := by simp [psiSmooth, phiZero_of_ge hu.1]

private lemma continuous_psiSmooth (α : ℝ) : Continuous (psiSmooth α) :=
  continuous_id.sub (continuous_const.mul contDiff_two_phiZero.continuous)

private lemma psiSmooth_sq_bounds {α u : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 8)
    (hu : u ∈ Set.Icc (-1 / 2 : ℝ) 1) :
    (1 - 4 * α) * u ^ 2 ≤ (psiSmooth α u) ^ 2 ∧ (psiSmooth α u) ^ 2 ≤ (1 - α / 2) * u ^ 2 := by
  rw [psiSmooth_eq_of_mem hu]; rcases hu with ⟨hul, huu⟩
  have hp : 0 < 1 + u := by linarith
  rw [show u - α * (u / (1 + u)) = (1 - α / (1 + u)) * u by ring, mul_pow]
  have h1 : α / (1 + u) ≤ 2 * α := by rw [div_le_iff₀ hp]; nlinarith
  have h2 : α / 2 ≤ α / (1 + u) := by rw [div_le_div_iff₀ zero_lt_two hp]; nlinarith
  have h3 : 0 ≤ 1 - α / (1 + u) := by linarith
  have h4 : 1 - α / (1 + u) ≤ 1 - α / 2 := by linarith
  have hlow : 1 - 4 * α ≤ (1 - α / (1 + u)) ^ 2 := by nlinarith [sq_nonneg (α / (1 + u))]
  have hhigh : (1 - α / (1 + u)) ^ 2 ≤ 1 - α / 2 := by
    have hsq := pow_le_pow_left₀ h3 h4 2; nlinarith
  exact ⟨mul_le_mul_of_nonneg_right hlow (sq_nonneg u),
    mul_le_mul_of_nonneg_right hhigh (sq_nonneg u)⟩

private lemma psiSmooth_pow_four_le {α u : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 8)
    (hu : u ∈ Set.Icc (-1 / 2 : ℝ) 1) : (psiSmooth α u) ^ 4 ≤ (1 - α / 2) * u ^ 4 := by
  have hsq := (psiSmooth_sq_bounds hα₀ hα₁ hu).2
  rw [show (psiSmooth α u) ^ 4 = ((psiSmooth α u) ^ 2) ^ 2 by ring]
  have h1 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
  rw [show ((1 - α / 2) * u ^ 2) ^ 2 = (1 - α / 2) ^ 2 * u ^ 4 by ring] at h1
  nlinarith [sq_nonneg (u ^ 2)]

private lemma psiSmooth_ge_quadratic {α u : ℝ} (hα₀ : 0 < α) (hu : u ∈ Set.Icc (-1 / 2 : ℝ) 1) :
    (1 - α) * u + (α / 4) * u ^ 2 ≤ psiSmooth α u := by
  rw [psiSmooth_eq_of_mem hu]; rcases hu with ⟨hul, huu⟩
  have hp : 0 < 1 + u := by linarith
  have hid : (u - α * (u / (1 + u))) - ((1 - α) * u + (α / 4) * u ^ 2) =
      (α * u ^ 2 * (3 - u)) / (4 * (1 + u)) := by field_simp [hp.ne']; ring
  have hnonneg : 0 ≤ (α * u ^ 2 * (3 - u)) / (4 * (1 + u)) :=
    div_nonneg (mul_nonneg (mul_nonneg hα₀.le (sq_nonneg u)) (by linarith)) (by linarith)
  linarith

private lemma abs_psiSmooth_le {α u : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 8)
    (hu : u ∈ Set.Icc (-1 / 2 : ℝ) 1) : |psiSmooth α u| ≤ 2 := by
  rw [psiSmooth_eq_of_mem hu]; rcases hu with ⟨hul, huu⟩
  have hp : 0 < 1 + u := by linarith
  have hdiv : |u / (1 + u)| ≤ 1 := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]; constructor <;> linarith
  have huabs : |u| ≤ 1 := abs_le.mpr ⟨by linarith, huu⟩
  calc |u - α * (u / (1 + u))| ≤ |u| + |α * (u / (1 + u))| := abs_sub _ _
    _ = |u| + α * |u / (1 + u)| := by rw [abs_mul, abs_of_pos hα₀]
    _ ≤ 2 := by nlinarith

private lemma integrable_of_meas_bound {f : SampleSpace → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ ω, |f ω| ≤ C) : Integrable f probMeas :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)

private lemma measurable_fastCoord (α : ℝ) (k : ℕ) :
    Measurable (fun ω : SampleSpace ↦ fastTraj α k ω 0) :=
  coordCLM.continuous.measurable.comp (measurable_fastTraj α k)

private lemma measurable_noiseVal (k : ℕ) :
    Measurable (fun ω : SampleSpace ↦ rademacherVal (noiseSeq (k + 1) ω)) :=
  (measurable_of_countable rademacherVal).comp (measurable_noiseSeq (k + 1))

private lemma fastCoord_step (α : ℝ) (k : ℕ) (ω : SampleSpace) :
    fastTraj α (k + 1) ω 0 =
      psiSmooth α (fastTraj α k ω 0) + (-α * rademacherVal (noiseSeq (k + 1) ω)) := by
  simp only [fastTraj, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, fastField,
    vec1_single_apply, psiSmooth]; ring

private lemma integral_mul_noise_eq_mul (α : ℝ) (k : ℕ) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    ∫ ω : SampleSpace, f (fastTraj α k ω 0) * g (rademacherVal (noiseSeq (k + 1) ω)) ∂probMeas =
      (∫ ω : SampleSpace, f (fastTraj α k ω 0) ∂probMeas) *
        (∫ ω : SampleSpace, g (rademacherVal (noiseSeq (k + 1) ω)) ∂probMeas) := by
  have hind := (indepFun_fastCoord_noise α k).comp hf hg
  exact hind.integral_fun_mul_eq_mul_integral
    (hf.comp (measurable_fastCoord α k)).aestronglyMeasurable
    (hg.comp (measurable_noiseVal k)).aestronglyMeasurable

private lemma abs_fastCoord_le_one {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 8)
    (k : ℕ) (ω : SampleSpace) : |fastTraj α k ω 0| ≤ 1 :=
  fastCoord_abs_le_one_of_mem hα₀ hα₁ k ω

private lemma abs_noise_le_one {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 8)
    (k : ℕ) (ω : SampleSpace) : |-α * rademacherVal (noiseSeq (k + 1) ω)| ≤ 1 := by
  have hz : |rademacherVal (noiseSeq (k + 1) ω)| ≤ 1 := by
    dsimp only [rademacherVal]; split_ifs <;> norm_num
  rw [abs_mul, abs_neg, abs_of_pos hα₀]; nlinarith [abs_nonneg (rademacherVal (noiseSeq (k + 1) ω))]

private lemma integrable_fastCoord_pow {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 8) (k n : ℕ) :
    Integrable (fun ω : SampleSpace ↦ (fastTraj α k ω 0) ^ n) probMeas :=
  integrable_of_meas_bound ((measurable_fastCoord α k).pow_const n) 1 fun ω ↦ by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_fastCoord_le_one hα₀ hα₁ k ω)

private lemma integrable_psiSmooth_pow {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 8) (k n : ℕ) :
    Integrable (fun ω : SampleSpace ↦ (psiSmooth α (fastTraj α k ω 0)) ^ n) probMeas :=
  integrable_of_meas_bound
    (((continuous_psiSmooth α).measurable.comp (measurable_fastCoord α k)).pow_const n)
    (2 ^ n) fun ω ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_psiSmooth_le hα₀ hα₁ (fastTraj_mem_setX hα₀ hα₁ k ω)) n

private lemma integrable_noise_pow {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 8) (k n : ℕ) :
    Integrable (fun ω : SampleSpace ↦ (-α * rademacherVal (noiseSeq (k + 1) ω)) ^ n) probMeas :=
  integrable_of_meas_bound (((measurable_const.mul (measurable_noiseVal k)).pow_const n)) 1
    fun ω ↦ by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_noise_le_one hα₀ hα₁ k ω)

private lemma integrable_cross_pow {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 8) (k p q : ℕ) :
    Integrable (fun ω : SampleSpace ↦
      (psiSmooth α (fastTraj α k ω 0)) ^ p *
        (-α * rademacherVal (noiseSeq (k + 1) ω)) ^ q) probMeas := by
  refine integrable_of_meas_bound
    ((((continuous_psiSmooth α).measurable.comp (measurable_fastCoord α k)).pow_const p).mul
      ((measurable_const.mul (measurable_noiseVal k)).pow_const q)) (2 ^ p) fun ω ↦ ?_
  rw [abs_mul, abs_pow, abs_pow]
  have hp := pow_le_pow_left₀ (abs_nonneg _)
    (abs_psiSmooth_le hα₀ hα₁ (fastTraj_mem_setX hα₀ hα₁ k ω)) p
  have hq := pow_le_one₀ (n := q) (abs_nonneg _) (abs_noise_le_one hα₀ hα₁ k ω)
  nlinarith [pow_nonneg (abs_nonneg (psiSmooth α (fastTraj α k ω 0))) p,
    pow_nonneg (abs_nonneg (-α * rademacherVal (noiseSeq (k + 1) ω))) q]

private lemma integral_noise_pow (α : ℝ) (k n : ℕ) :
    ∫ ω : SampleSpace, (-α * rademacherVal (noiseSeq (k + 1) ω)) ^ n ∂probMeas =
      (1 / 2 : ℝ) * (-α * (-1 / 2)) ^ n + (1 / 2 : ℝ) * (-α * (1 / 2)) ^ n :=
  integral_noiseSeq_succ k (fun z : ℝ ↦ (-α * z) ^ n)

private lemma integral_noise_pow_one (α : ℝ) (k : ℕ) :
    ∫ ω : SampleSpace, (-α * rademacherVal (noiseSeq (k + 1) ω)) ∂probMeas = 0 := by
  rw [integral_const_mul, integral_noiseSeq_succ k (fun z : ℝ ↦ z)]; norm_num

private lemma integral_noise_pow_two (α : ℝ) (k : ℕ) :
    ∫ ω : SampleSpace, (-α * rademacherVal (noiseSeq (k + 1) ω)) ^ 2 ∂probMeas = α ^ 2 / 4 := by
  rw [integral_noise_pow]; ring

private lemma integral_noise_pow_three (α : ℝ) (k : ℕ) :
    ∫ ω : SampleSpace, (-α * rademacherVal (noiseSeq (k + 1) ω)) ^ 3 ∂probMeas = 0 := by
  rw [integral_noise_pow]; ring

private lemma integral_noise_pow_four (α : ℝ) (k : ℕ) :
    ∫ ω : SampleSpace, (-α * rademacherVal (noiseSeq (k + 1) ω)) ^ 4 ∂probMeas = α ^ 4 / 16 := by
  rw [integral_noise_pow]; ring

private def m2 (α : ℝ) (k : ℕ) : ℝ := ∫ ω : SampleSpace, (fastTraj α k ω 0) ^ 2 ∂probMeas
private def m4 (α : ℝ) (k : ℕ) : ℝ := ∫ ω : SampleSpace, (fastTraj α k ω 0) ^ 4 ∂probMeas
private def m1 (α : ℝ) (k : ℕ) : ℝ := ∫ ω : SampleSpace, fastTraj α k ω 0 ∂probMeas
private def absMean (α : ℝ) (k : ℕ) : ℝ := ∫ ω : SampleSpace, |fastTraj α k ω 0| ∂probMeas

private lemma m2_zero (α : ℝ) : m2 α 0 = 0 := by simp [m2, fastTraj]
private lemma m4_zero (α : ℝ) : m4 α 0 = 0 := by simp [m4, fastTraj]
private lemma m1_zero (α : ℝ) : m1 α 0 = 0 := by simp [m1, fastTraj]
private lemma m2_nonneg (α : ℝ) (k : ℕ) : 0 ≤ m2 α k := integral_nonneg fun _ ↦ sq_nonneg _
private lemma absMean_nonneg (α : ℝ) (k : ℕ) : 0 ≤ absMean α k :=
  integral_nonneg fun _ ↦ abs_nonneg _

private lemma m2_step_eq {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 8) (k : ℕ) :
    m2 α (k + 1) =
      (∫ ω : SampleSpace, (psiSmooth α (fastTraj α k ω 0)) ^ 2 ∂probMeas) + α ^ 2 / 4 := by
  dsimp only [m2]
  let A : SampleSpace → ℝ := fun ω ↦ psiSmooth α (fastTraj α k ω 0)
  let B : SampleSpace → ℝ := fun ω ↦ -α * rademacherVal (noiseSeq (k + 1) ω)
  have hpsi2 : Integrable (fun ω ↦ A ω ^ 2) probMeas := integrable_psiSmooth_pow hα₀ hα₁ k 2
  have hcross_int : Integrable (fun ω ↦ A ω * B ω) probMeas := by
    simpa [A, B] using integrable_cross_pow hα₀ hα₁ k 1 1
  rw [show (fun ω : SampleSpace ↦ (fastTraj α (k + 1) ω 0) ^ 2) =
      fun ω ↦ (A ω ^ 2 + 2 * (A ω * B ω)) + B ω ^ 2 by
        ext ω; dsimp only [A, B]; rw [fastCoord_step]; ring,
    integral_add (f := fun ω ↦ A ω ^ 2 + 2 * (A ω * B ω)) (g := fun ω ↦ B ω ^ 2)
      (hpsi2.add (hcross_int.const_mul 2)) (integrable_noise_pow hα₀ hα₁ k 2),
    integral_add (f := fun ω ↦ A ω ^ 2) (g := fun ω ↦ 2 * (A ω * B ω))
      hpsi2 (hcross_int.const_mul 2), integral_const_mul,
    show ∫ ω, A ω * B ω ∂probMeas = 0 by
      dsimp only [A, B]; rw [integral_mul_noise_eq_mul α k (continuous_psiSmooth α).measurable
        (g := fun z : ℝ ↦ -α * z) (measurable_const.mul measurable_id),
        integral_noise_pow_one, mul_zero],
    integral_noise_pow_two α k]
  ring

private lemma m2_recurrence {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 8) (k : ℕ) :
    (1 - 4 * α) * m2 α k + α ^ 2 / 4 ≤ m2 α (k + 1) ∧
      m2 α (k + 1) ≤ (1 - α / 2) * m2 α k + α ^ 2 / 4 := by
  rw [m2_step_eq hα₀ hα₁ k]; dsimp only [m2]
  have hu2 := integrable_fastCoord_pow hα₀ hα₁ k 2
  have hpsi2 := integrable_psiSmooth_pow hα₀ hα₁ k 2
  refine ⟨?_, ?_⟩
  · rw [← integral_const_mul]
    linarith [integral_mono (hu2.const_mul (1 - 4 * α)) hpsi2
      (fun ω ↦ (psiSmooth_sq_bounds hα₀ hα₁ (fastTraj_mem_setX hα₀ hα₁ k ω)).1)]
  · rw [← integral_const_mul]
    linarith [integral_mono hpsi2 (hu2.const_mul (1 - α / 2))
      (fun ω ↦ (psiSmooth_sq_bounds hα₀ hα₁ (fastTraj_mem_setX hα₀ hα₁ k ω)).2)]

private lemma m2_le_half_alpha {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 8) (k : ℕ) :
    m2 α k ≤ α / 2 := by
  induction k with
  | zero => rw [m2_zero]; linarith
  | succ k ih =>
    have hrec := (m2_recurrence hα₀ hα₁ k).2
    have h1 : 0 ≤ 1 - α / 2 := by linarith
    nlinarith

private lemma eventually_ge_of_linear_rec {z : ℕ → ℝ} {r M : ℝ}
    (hz : ∀ k, 0 ≤ z k) (hr₀ : 0 < r) (hr₁ : r < 1) (hM : 0 ≤ M)
    (hrec : ∀ᶠ k in Filter.atTop, (1 - r) * z k + r * M ≤ z (k + 1)) :
    ∀ᶠ k in Filter.atTop, (1 / 2) * M ≤ z k := by
  rw [Filter.eventually_atTop] at hrec ⊢
  obtain ⟨K₀, hK₀⟩ := hrec
  have hpow (d : ℕ) : (1 - (1 - r) ^ d) * M ≤ z (K₀ + d) := by
    induction d with
    | zero => rw [Nat.add_zero, pow_zero, sub_self, zero_mul]; exact hz K₀
    | succ d ih =>
      have hstep := hK₀ (K₀ + d) (Nat.le_add_right K₀ d)
      have h1r : 0 ≤ 1 - r := by linarith
      rw [← show (1 - r) * ((1 - (1 - r) ^ d) * M) + r * M = (1 - (1 - r) ^ (d + 1)) * M by ring,
        ← Nat.add_assoc]
      nlinarith
  obtain ⟨D₀, hD₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - r) (by linarith) (by linarith)).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨K₀ + D₀, fun k hk ↦ ?_⟩
  have h1 := hpow (k - K₀); rw [Nat.add_sub_of_le (by omega)] at h1
  have h2 := hD₀ (k - K₀) (by omega); nlinarith

private lemma eventually_m2_ge {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 8) :
    ∀ᶠ k in Filter.atTop, α / 32 ≤ m2 α k := by
  have hrec : ∀ᶠ k in Filter.atTop, (1 - 4 * α) * m2 α k + (4 * α) * (α / 16) ≤ m2 α (k + 1) :=
    Filter.Eventually.of_forall fun k ↦ by have h := (m2_recurrence hα₀ hα₁ k).1; nlinarith
  exact (eventually_ge_of_linear_rec (m2_nonneg α) (by linarith) (by linarith)
    (by positivity) hrec).mono fun k hk ↦ by linarith

private lemma integral_add5 {f₁ f₂ f₃ f₄ f₅ : SampleSpace → ℝ}
    (h₁ : Integrable f₁ probMeas) (h₂ : Integrable f₂ probMeas)
    (h₃ : Integrable f₃ probMeas) (h₄ : Integrable f₄ probMeas) (h₅ : Integrable f₅ probMeas) :
    ∫ ω, ((((f₁ ω + f₂ ω) + f₃ ω) + f₄ ω) + f₅ ω) ∂probMeas =
      (∫ ω, f₁ ω ∂probMeas) + (∫ ω, f₂ ω ∂probMeas) + (∫ ω, f₃ ω ∂probMeas) +
        (∫ ω, f₄ ω ∂probMeas) + (∫ ω, f₅ ω ∂probMeas) := by
  rw [integral_add (f := fun ω ↦ ((f₁ ω + f₂ ω) + f₃ ω) + f₄ ω) (g := f₅)
      (((h₁.add h₂).add h₃).add h₄) h₅,
    integral_add (f := fun ω ↦ (f₁ ω + f₂ ω) + f₃ ω) (g := f₄) ((h₁.add h₂).add h₃) h₄,
    integral_add (f := fun ω ↦ f₁ ω + f₂ ω) (g := f₃) (h₁.add h₂) h₃, integral_add h₁ h₂]

private lemma m4_recurrence {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 8) (k : ℕ) :
    m4 α (k + 1) ≤ (1 - α / 2) * m4 α k + α ^ 3 := by
  dsimp only [m4]
  let A : SampleSpace → ℝ := fun ω ↦ psiSmooth α (fastTraj α k ω 0)
  let B : SampleSpace → ℝ := fun ω ↦ -α * rademacherVal (noiseSeq (k + 1) ω)
  rw [show (fun ω : SampleSpace ↦ (fastTraj α (k + 1) ω 0) ^ 4) =
      fun ω ↦ (((A ω ^ 4 + 4 * (A ω ^ 3 * B ω)) + 6 * (A ω ^ 2 * B ω ^ 2)) +
        4 * (A ω * B ω ^ 3)) + B ω ^ 4 by ext ω; dsimp only [A, B]; rw [fastCoord_step]; ring]
  have hpsi4 : Integrable (fun ω ↦ A ω ^ 4) probMeas := integrable_psiSmooth_pow hα₀ hα₁ k 4
  rw [integral_add5 hpsi4 ((by simpa [A, B] using integrable_cross_pow hα₀ hα₁ k 3 1 :
        Integrable (fun ω ↦ A ω ^ 3 * B ω) probMeas).const_mul 4)
      ((integrable_cross_pow hα₀ hα₁ k 2 2).const_mul 6)
      ((by simpa [A, B] using integrable_cross_pow hα₀ hα₁ k 1 3 :
        Integrable (fun ω ↦ A ω * B ω ^ 3) probMeas).const_mul 4)
      (integrable_noise_pow hα₀ hα₁ k 4),
    integral_const_mul, integral_const_mul, integral_const_mul]
  have hlin_meas : Measurable (fun z : ℝ ↦ -α * z) := measurable_const.mul measurable_id
  rw [show ∫ ω, A ω ^ 3 * B ω ∂probMeas = 0 by
      dsimp only [A, B]; rw [integral_mul_noise_eq_mul α k
        ((continuous_psiSmooth α).measurable.pow_const 3) hlin_meas,
        integral_noise_pow_one, mul_zero],
    show ∫ ω, A ω ^ 2 * B ω ^ 2 ∂probMeas = (∫ ω, A ω ^ 2 ∂probMeas) * (α ^ 2 / 4) by
      dsimp only [A, B]; rw [integral_mul_noise_eq_mul α k
        ((continuous_psiSmooth α).measurable.pow_const 2) (hlin_meas.pow_const 2),
        integral_noise_pow_two],
    show ∫ ω, A ω * B ω ^ 3 ∂probMeas = 0 by
      dsimp only [A, B]; rw [integral_mul_noise_eq_mul α k (continuous_psiSmooth α).measurable
        (hlin_meas.pow_const 3), integral_noise_pow_three, mul_zero],
    integral_noise_pow_four α k]
  have h4le :
      (∫ ω, A ω ^ 4 ∂probMeas) ≤ (1 - α / 2) * ∫ ω, (fastTraj α k ω 0) ^ 4 ∂probMeas := by
    rw [← integral_const_mul]; exact integral_mono hpsi4
      ((integrable_fastCoord_pow hα₀ hα₁ k 4).const_mul _) fun ω ↦
        psiSmooth_pow_four_le hα₀ hα₁ (fastTraj_mem_setX hα₀ hα₁ k ω)
  have h2le : (∫ ω, A ω ^ 2 ∂probMeas) ≤ α / 2 := by
    have hrec := (m2_recurrence hα₀ hα₁ k).2; rw [m2_step_eq hα₀ hα₁ k] at hrec
    have hm2 := m2_le_half_alpha hα₀ hα₁ k; dsimp only [A]; nlinarith
  have hα4 : α ^ 4 / 16 ≤ α ^ 3 / 4 := by
    rw [show α ^ 4 = α * α ^ 3 by ring]; nlinarith [pow_nonneg hα₀.le 3]
  nlinarith

private lemma m4_le_two_sq_alpha {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 8) (k : ℕ) :
    m4 α k ≤ 2 * α ^ 2 := by
  induction k with
  | zero => rw [m4_zero]; positivity
  | succ k ih =>
    have hrec := m4_recurrence hα₀ hα₁ k; have h1 : 0 ≤ 1 - α / 2 := by linarith
    nlinarith

private lemma sq_le_lin_add_quartic {u t : ℝ} (hu : 0 ≤ u) (ht : 0 < t) :
    u ^ 2 ≤ t * u + u ^ 4 / t ^ 2 := by
  have hdiv : u ^ 2 - t * u ≤ u ^ 4 / t ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos ht)]; refine le_of_sub_nonneg ?_
    rw [show u ^ 4 - (u ^ 2 - t * u) * t ^ 2 = u * (t ^ 3 - t ^ 2 * u + u ^ 3) by ring]
    refine mul_nonneg hu ?_
    by_cases hut : u ≤ t
    · nlinarith [sq_nonneg t, sq_nonneg u]
    · push Not at hut
      have hdiff : 0 ≤ u ^ 2 * (u - t) := mul_nonneg (sq_nonneg u) (by linarith)
      have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht.le 3; nlinarith
  linarith

private lemma eventually_absMean_ge {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 8) :
    ∀ᶠ k in Filter.atTop, (3 / 2048) * Real.sqrt α ≤ absMean α k := by
  refine (eventually_m2_ge hα₀ hα₁).mono fun k hk ↦ ?_
  set t := 16 * Real.sqrt α
  have ht : 0 < t := mul_pos (by norm_num) (Real.sqrt_pos.mpr hα₀)
  have ht2 : t ^ 2 = 256 * α := by dsimp only [t]; rw [mul_pow, Real.sq_sqrt hα₀.le]; ring
  have hp4 (r : ℝ) : |r| ^ 4 = r ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  have habs_int : Integrable (fun ω : SampleSpace ↦ |fastTraj α k ω 0|) probMeas :=
    integrable_of_meas_bound (continuous_abs.measurable.comp (measurable_fastCoord α k)) 1
      fun ω ↦ by rw [abs_abs]; exact abs_fastCoord_le_one hα₀ hα₁ k ω
  have hu2 := integrable_fastCoord_pow hα₀ hα₁ k 2
  have hu4 := integrable_fastCoord_pow hα₀ hα₁ k 4
  have hint_le : m2 α k ≤ t * absMean α k + m4 α k / t ^ 2 := by
    dsimp only [m2, absMean, m4]
    have hmono := integral_mono hu2 ((habs_int.const_mul t).add (hu4.div_const (t ^ 2)))
      fun ω ↦ by
        have h := sq_le_lin_add_quartic (abs_nonneg (fastTraj α k ω 0)) ht; rwa [sq_abs, hp4] at h
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add (f := fun ω ↦ t * |fastTraj α k ω 0|)
      (g := fun ω ↦ (fastTraj α k ω 0) ^ 4 / t ^ 2)
      (habs_int.const_mul t) (hu4.div_const (t ^ 2)), integral_const_mul, integral_div] at hmono
    exact hmono
  have hm4_le : m4 α k / t ^ 2 ≤ α / 128 := by
    rw [ht2, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hm4 := m4_le_two_sq_alpha hα₀ hα₁ k; linarith
  have h1 : (3 / 128) * α ≤ t * absMean α k := by linarith
  have h2 : Real.sqrt α * ((3 / 2048) * Real.sqrt α) ≤ Real.sqrt α * absMean α k := by
    have hid1 : Real.sqrt α * ((3 / 2048) * Real.sqrt α) = (3 / 2048) * α := by
      calc Real.sqrt α * ((3 / 2048) * Real.sqrt α)
          = (3 / 2048) * (Real.sqrt α * Real.sqrt α) := by ring
        _ = (3 / 2048) * α := by rw [Real.mul_self_sqrt hα₀.le]
    rw [hid1]; dsimp only [t] at h1; nlinarith
  exact le_of_mul_le_mul_left h2 (Real.sqrt_pos.mpr hα₀)

private lemma sq_integral_le_integral_sq {v : SampleSpace → ℝ}
    (hv : Integrable v probMeas) (hv2 : Integrable (fun ω ↦ (v ω) ^ 2) probMeas) :
    (∫ ω, v ω ∂probMeas) ^ 2 ≤ ∫ ω, (v ω) ^ 2 ∂probMeas := by
  set e := ∫ ω, v ω ∂probMeas
  have hnonneg : 0 ≤ ∫ ω, (v ω - e) ^ 2 ∂probMeas := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω : SampleSpace ↦ (v ω - e) ^ 2) =
      fun ω ↦ ((v ω) ^ 2 + (-2 * e) * v ω) + e ^ 2 := by ext ω; ring
  rw [hexp, integral_add (f := fun ω ↦ (v ω) ^ 2 + (-2 * e) * v ω) (g := fun _ ↦ e ^ 2)
      (hv2.add (hv.const_mul (-2 * e))) (integrable_const _),
    integral_add (f := fun ω ↦ (v ω) ^ 2) (g := fun ω ↦ (-2 * e) * v ω)
      hv2 (hv.const_mul (-2 * e)),
    integral_const_mul, integral_const] at hnonneg
  simp only [probReal_univ, one_smul] at hnonneg; nlinarith

private lemma le_liminf_atTop_of_eventually_le {u : ℕ → ℝ} {c B : ℝ}
    (hB : ∀ k, u k ≤ B) (hc : ∀ᶠ k in Filter.atTop, c ≤ u k) :
    c ≤ Filter.liminf u Filter.atTop :=
  Filter.le_liminf_of_le
    (Filter.IsCoboundedUnder.of_frequently_le (a := B) (Filter.Eventually.of_forall hB).frequently)
    hc

private lemma m1_recurrence {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 8) (k : ℕ) :
    (1 - α) * m1 α k + (α / 4) * m2 α k ≤ m1 α (k + 1) := by
  dsimp only [m1, m2]
  have hpsi1 : Integrable (fun ω ↦ psiSmooth α (fastTraj α k ω 0)) probMeas := by
    simpa using integrable_psiSmooth_pow hα₀ hα₁ k 1
  have hu1 : Integrable (fun ω ↦ fastTraj α k ω 0) probMeas := by
    simpa using integrable_fastCoord_pow hα₀ hα₁ k 1
  have hu2 := integrable_fastCoord_pow hα₀ hα₁ k 2
  rw [funext (fastCoord_step α k), integral_add hpsi1
      (by simpa using integrable_noise_pow hα₀ hα₁ k 1), integral_noise_pow_one, add_zero,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add (f := fun ω ↦ (1 - α) * fastTraj α k ω 0)
      (g := fun ω ↦ (α / 4) * (fastTraj α k ω 0) ^ 2) (hu1.const_mul _) (hu2.const_mul _)]
  exact integral_mono ((hu1.const_mul _).add (hu2.const_mul _)) hpsi1 fun ω ↦
    psiSmooth_ge_quadratic hα₀ (fastTraj_mem_setX hα₀ hα₁ k ω)

private lemma m1_nonneg {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 8) (k : ℕ) : 0 ≤ m1 α k := by
  induction k with
  | zero => rw [m1_zero]
  | succ k ih =>
    have hrec := m1_recurrence hα₀ hα₁ k
    have h1α : 0 ≤ 1 - α := by linarith
    have hm2 := m2_nonneg α k; nlinarith

private lemma eventually_m1_ge {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 8) :
    ∀ᶠ k in Filter.atTop, α / 256 ≤ m1 α k := by
  have hrec : ∀ᶠ k in Filter.atTop, (1 - α) * m1 α k + α * (α / 128) ≤ m1 α (k + 1) :=
    (eventually_m2_ge hα₀ hα₁).mono fun k hk ↦ by have h := m1_recurrence hα₀ hα₁ k; nlinarith
  exact (eventually_ge_of_linear_rec (m1_nonneg hα₀ hα₁) hα₀ (by linarith)
    (by positivity) hrec).mono fun k hk ↦ by linarith

private lemma slowCoord_mean_eventually_ge {y : ℕ → SampleSpace → Vec1}
    {z : ℕ → SampleSpace → ℝ} {β M : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1 / 8) (hM : 0 ≤ M)
    (hy_meas : ∀ k, Measurable (y k)) (hy_bound : ∀ k ω, |y k ω 0| ≤ 1)
    (hz_int : ∀ k, Integrable (z k) probMeas) (hz_nonneg : ∀ k, 0 ≤ ∫ ω, z k ω ∂probMeas)
    (hz_ev : ∀ᶠ k in Filter.atTop, M ≤ ∫ ω, z k ω ∂probMeas)
    (hy0 : ∀ ω, y 0 ω 0 = 0)
    (hystep : ∀ k ω, y (k + 1) ω 0 = (1 - β) * y k ω 0 + β * z k ω) :
    ∀ᶠ k in Filter.atTop, (1 / 2) * M ≤ ∫ ω, y k ω 0 ∂probMeas := by
  let ey : ℕ → ℝ := fun k ↦ ∫ ω : SampleSpace, y k ω 0 ∂probMeas
  have hy_int : ∀ k, Integrable (fun ω : SampleSpace ↦ y k ω 0) probMeas := fun k ↦
    integrable_of_meas_bound (coordCLM.continuous.measurable.comp (hy_meas k)) 1 (hy_bound k)
  have hey_step : ∀ k, ey (k + 1) = (1 - β) * ey k + β * ∫ ω, z k ω ∂probMeas := fun k ↦ by
    dsimp only [ey]
    have hfn : (fun ω : SampleSpace ↦ y (k + 1) ω 0) =
        fun ω ↦ (1 - β) * y k ω 0 + β * z k ω := funext (hystep k)
    rw [hfn, integral_add (f := fun ω ↦ (1 - β) * y k ω 0) (g := fun ω ↦ β * z k ω)
        ((hy_int k).const_mul (1 - β)) ((hz_int k).const_mul β),
      integral_const_mul, integral_const_mul]
  have hey_nonneg : ∀ k, 0 ≤ ey k := fun k ↦ by
    induction k with
    | zero => simp [ey, hy0]
    | succ k ih =>
      rw [hey_step k]
      have h1β : 0 ≤ 1 - β := by linarith
      nlinarith [hz_nonneg k]
  exact eventually_ge_of_linear_rec hey_nonneg hβ₀ (by linarith) hM
    (hz_ev.mono fun k hk ↦ by
      change (1 - β) * ey k + β * M ≤ ey (k + 1); rw [hey_step k]; nlinarith)

private lemma abs_integral_coord_le_one {y : ℕ → SampleSpace → Vec1}
    (hy_meas : ∀ k, Measurable (y k)) (hy_bound : ∀ k ω, |y k ω 0| ≤ 1) (k : ℕ) :
    |∫ ω : SampleSpace, y k ω 0 ∂probMeas| ≤ 1 := by
  calc |∫ ω : SampleSpace, y k ω 0 ∂probMeas|
      ≤ ∫ ω : SampleSpace, |y k ω 0| ∂probMeas := abs_integral_le_integral_abs
    _ ≤ ∫ _ : SampleSpace, (1 : ℝ) ∂probMeas :=
        integral_mono (integrable_of_meas_bound
            (continuous_abs.measurable.comp (coordCLM.continuous.measurable.comp (hy_meas k)))
            1 fun ω ↦ by rw [abs_abs]; exact hy_bound k ω)
          (integrable_const 1) (hy_bound k)
    _ = 1 := by simp

private lemma le_liminf_norm_bias_of_ev {y : ℕ → SampleSpace → Vec1} {c : ℝ}
    (hy_meas : ∀ k, Measurable (y k)) (hy_bound : ∀ k ω, |y k ω 0| ≤ 1)
    (hev : ∀ᶠ k in Filter.atTop, c ≤ ∫ ω : SampleSpace, y k ω 0 ∂probMeas) :
    c ≤ Filter.liminf (fun k ↦ ‖biasY probMeas 0 y k‖) Filter.atTop := by
  have hnorm : ∀ k, ‖biasY probMeas 0 y k‖ = |∫ ω : SampleSpace, y k ω 0 ∂probMeas| := fun k ↦ by
    have hint : Integrable (y k) probMeas :=
      Integrable.of_bound (hy_meas k).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by rw [vec1_norm_eq_abs]; exact hy_bound k ω)
    rw [biasY_def, sub_zero, vec1_norm_eq_abs]
    exact congrArg abs (ContinuousLinearMap.integral_comp_comm coordCLM hint).symm
  simp_rw [hnorm]
  exact le_liminf_atTop_of_eventually_le (B := 1) (abs_integral_coord_le_one hy_meas hy_bound)
    (hev.mono fun k hk ↦ hk.trans (le_abs_self _))

private lemma part_i_bounds {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 8)
    (hβ₀ : 0 < β) (hβα : β ≤ α) :
    (1 / 4096 ^ 2 : ℝ) * α ≤
        Filter.liminf (fun k ↦ mseX probMeas eqMapH (fastTraj α) (slowTrajAbs α β) k)
          Filter.atTop ∧
      (1 / 4096 ^ 2 : ℝ) * α ≤
        Filter.liminf (fun k ↦ mseY probMeas 0 (slowTrajAbs α β) k) Filter.atTop := by
  have hmsex_eq : ∀ k, mseX probMeas eqMapH (fastTraj α) (slowTrajAbs α β) k = m2 α k := fun k ↦ by
    rw [mseX_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      simp [eqMapH, vec1_norm_eq_abs, sq_abs])
  have hmsey_eq : ∀ k, mseY probMeas 0 (slowTrajAbs α β) k =
      ∫ ω : SampleSpace, (slowTrajAbs α β k ω 0) ^ 2 ∂probMeas := fun k ↦ by
    rw [mseY_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [vec1_norm_eq_abs, sq_abs])
  have hy_bound_pt := slowCoord_abs_le_one_of_mem (slowTrajAbs_mem_setY hα₀ hα₁ hβ₀ hβα)
  have hy_int : ∀ k, Integrable (fun ω : SampleSpace ↦ slowTrajAbs α β k ω 0) probMeas := fun k ↦
    integrable_of_meas_bound
      (coordCLM.continuous.measurable.comp (measurable_slowTrajAbs α β k)) 1 (hy_bound_pt k)
  have hy2_int : ∀ k, Integrable (fun ω : SampleSpace ↦ (slowTrajAbs α β k ω 0) ^ 2) probMeas :=
    fun k ↦ integrable_of_meas_bound
      ((coordCLM.continuous.measurable.comp (measurable_slowTrajAbs α β k)).pow_const 2)
      1 fun ω ↦ by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hy_bound_pt k ω)
  have habs_int : ∀ k, Integrable (fun ω : SampleSpace ↦ |fastTraj α k ω 0|) probMeas := fun k ↦
    integrable_of_meas_bound (continuous_abs.measurable.comp (measurable_fastCoord α k)) 1
      fun ω ↦ by rw [abs_abs]; exact abs_fastCoord_le_one hα₀ hα₁ k ω
  have hey_ev := slowCoord_mean_eventually_ge hβ₀ (hβα.trans hα₁) (by positivity)
    (measurable_slowTrajAbs α β) hy_bound_pt habs_int (absMean_nonneg α)
    (eventually_absMean_ge hα₀ hα₁) (fun _ ↦ by simp [slowTrajAbs])
    (fun k ω ↦ by simp [slowTrajAbs, slowFieldAbs]; ring)
  refine ⟨?_, ?_⟩
  · simp_rw [hmsex_eq]
    exact le_liminf_atTop_of_eventually_le (B := 1)
      (fun k ↦ (m2_le_half_alpha hα₀ hα₁ k).trans (by linarith))
      ((eventually_m2_ge hα₀ hα₁).mono fun k hk ↦ by linarith)
  · simp_rw [hmsey_eq]
    refine le_liminf_atTop_of_eventually_le (B := 1) (fun k ↦ ?_) (hey_ev.mono fun k hk ↦ ?_)
    · calc (∫ ω : SampleSpace, (slowTrajAbs α β k ω 0) ^ 2 ∂probMeas)
          ≤ ∫ _ : SampleSpace, (1 : ℝ) ∂probMeas :=
            integral_mono (hy2_int k) (integrable_const 1) fun ω ↦ by
              have hab := hy_bound_pt k ω
              nlinarith [sq_abs (slowTrajAbs α β k ω 0), abs_nonneg (slowTrajAbs α β k ω 0)]
        _ = 1 := by simp
    · have hjens := sq_integral_le_integral_sq (hy_int k) (hy2_int k)
      have hsq : ((1 / 2) * ((3 / 2048) * Real.sqrt α)) ^ 2 ≤
          (∫ ω : SampleSpace, slowTrajAbs α β k ω 0 ∂probMeas) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hk 2
      rw [show ((1 / 2) * ((3 / 2048) * Real.sqrt α)) ^ 2 = (9 / 4096 ^ 2 : ℝ) * α by
        rw [mul_pow, mul_pow, Real.sq_sqrt hα₀.le]; ring] at hsq
      nlinarith

private lemma part_ii_bounds {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 8)
    (hβ₀ : 0 < β) (hβα : β ≤ α) :
    (1 / 4096 ^ 2 : ℝ) * (α + β) ≤
        Filter.liminf (fun k ↦ ‖biasX probMeas eqMapH 0 (fastTraj α) k‖) Filter.atTop ∧
      (1 / 4096 ^ 2 : ℝ) * (α + β) ≤
        Filter.liminf (fun k ↦ ‖biasY probMeas 0 (slowTrajLin α β) k‖) Filter.atTop := by
  have hy_bound_pt := slowCoord_abs_le_one_of_mem (slowTrajLin_mem_setY hα₀ hα₁ hβ₀ hβα)
  have hu_int : ∀ k, Integrable (fun ω : SampleSpace ↦ fastTraj α k ω 0) probMeas := fun k ↦ by
    simpa using integrable_fastCoord_pow hα₀ hα₁ k 1
  have hey_ev := slowCoord_mean_eventually_ge hβ₀ (hβα.trans hα₁) (by positivity)
    (measurable_slowTrajLin α β) hy_bound_pt hu_int (m1_nonneg hα₀ hα₁)
    (eventually_m1_ge hα₀ hα₁) (fun _ ↦ by simp [slowTrajLin])
    (fun k ω ↦ by simp [slowTrajLin, slowFieldLin]; ring)
  refine ⟨?_, le_liminf_norm_bias_of_ev (measurable_slowTrajLin α β) hy_bound_pt
    (hey_ev.mono fun k hk ↦ by nlinarith)⟩
  simp_rw [show ∀ k, biasX probMeas eqMapH 0 (fastTraj α) k =
    biasY probMeas 0 (fastTraj α) k from fun k ↦ by rw [biasX_def, biasY_def, eqMapH]]
  exact le_liminf_norm_bias_of_ev (measurable_fastTraj α) (abs_fastCoord_le_one hα₀ hα₁)
    ((eventually_m1_ge hα₀ hα₁).mono fun k hk ↦ by dsimp only [m1] at hk; nlinarith)

/-- Combined asymptotic lower bounds on mean-squared error and bias for constant-step-size
nonlinear two-time-scale stochastic approximation. There exist universal positive constants `C > 0`
and `α₀ > 0` such that: (i) there exists a TTSA instance satisfying all standing assumptions
(`A.1`--`A.4`) and step-size conditions whose fast and slow asymptotic MSEs are at least `C * α`
for all `0 < β ≤ α ≤ α₀`; and (ii) there exists a smooth TTSA instance satisfying all standing
and differentiability assumptions (`A.1`--`A.4` and `B.1`) whose fast and slow asymptotic bias
norms are at least `C * (α + β)` for all `0 < β ≤ α ≤ α₀`. -/
theorem thm_lower_bound :
    ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧
      (∃ (ι_x ι_y Ξ Ω : Type)
        (_ : Fintype ι_x) (_ : DecidableEq ι_x) (_ : Fintype ι_y) (_ : DecidableEq ι_y)
        (_ : Fintype Ξ) (_ : DecidableEq Ξ) (_ : MeasurableSpace Ξ)
        (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
        (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
        (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
        (hK : ∀ x y, (K x y).IsUnichain)
        (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x)
        (yStar : EuclideanSpace ℝ ι_y)
        (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y))
        (L_K L_f μ_f L_g μ_g : ℝ)
        (x : ℝ → ℝ → ℕ → Ω → EuclideanSpace ℝ ι_x)
        (y : ℝ → ℝ → ℕ → Ω → EuclideanSpace ℝ ι_y)
        (ξ : ℕ → Ω → Ξ),
        AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f ∧
        AssumptionA4 g (avgSlowField g K hK) 𝒴 h yStar L_g μ_g ∧
        ∀ α β : ℝ, 0 < β → β ≤ α → α ≤ α₀ →
          α * μ_f < 1 ∧ β * μ_g < 1 ∧
          IsTTSARecursion f g α β (x α β) (y α β) ξ ∧
          AssumptionA1 μ 𝒳 𝒴 (x α β) (y α β) ∧
          AssumptionA2 μ (x α β) (y α β) ξ K L_K ∧
          C * α ≤ Filter.liminf (fun k ↦ mseX μ h (x α β) (y α β) k) Filter.atTop ∧
          C * α ≤ Filter.liminf (fun k ↦ mseY μ yStar (y α β) k) Filter.atTop) ∧
      (∃ (ι_x ι_y Ξ Ω : Type)
        (_ : Fintype ι_x) (_ : DecidableEq ι_x) (_ : Fintype ι_y) (_ : DecidableEq ι_y)
        (_ : Fintype Ξ) (_ : DecidableEq Ξ) (_ : MeasurableSpace Ξ)
        (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
        (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
        (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
        (hK : ∀ x y, (K x y).IsUnichain)
        (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x)
        (yStar : EuclideanSpace ℝ ι_y)
        (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y))
        (L_K L_f μ_f L_g μ_g M_2f M_2g : ℝ)
        (x : ℝ → ℝ → ℕ → Ω → EuclideanSpace ℝ ι_x)
        (y : ℝ → ℝ → ℕ → Ω → EuclideanSpace ℝ ι_y)
        (ξ : ℕ → Ω → Ξ),
        AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f ∧
        AssumptionA4 g (avgSlowField g K hK) 𝒴 h yStar L_g μ_g ∧
        AssumptionB1 (avgFastField f K hK) (avgSlowField g K hK) h yStar M_2f M_2g ∧
        ∀ α β : ℝ, 0 < β → β ≤ α → α ≤ α₀ →
          IsTTSARecursion f g α β (x α β) (y α β) ξ ∧
          AssumptionA1 μ 𝒳 𝒴 (x α β) (y α β) ∧
          AssumptionA2 μ (x α β) (y α β) ξ K L_K ∧
          C * (α + β) ≤ Filter.liminf (fun k ↦ ‖biasX μ h yStar (x α β) k‖) Filter.atTop ∧
          C * (α + β) ≤ Filter.liminf (fun k ↦ ‖biasY μ yStar (y α β) k‖) Filter.atTop) := by
  refine ⟨1 / 4096 ^ 2, 1 / 8, by norm_num, by norm_num, ?_, ?_⟩
  · refine ⟨Fin 1, Fin 1, Fin 2, SampleSpace, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, probMeas,
      inferInstance, fastField, slowFieldAbs, unifKernel, unifKernel_isUnichain, eqMapH, 0,
      setX, setY, 0, 12, 1 / 4, 1, 1, fun α _ ↦ fastTraj α, slowTrajAbs, noiseSeq,
      assumptionA3_holds, assumptionA4_abs_holds, fun α β hβ₀ hβα hα₁ ↦ ?_⟩
    let hα₀ := lt_of_lt_of_le hβ₀ hβα
    exact ⟨by linarith, by linarith, fastTraj_slowTrajAbs_isTTSA α β,
      assumptionA1_of_mem_setY hα₀ hα₁ (slowTrajAbs_mem_setY hα₀ hα₁ hβ₀ hβα),
      assumptionA2_holds (measurable_slowTrajAbs_coordFilt α β) α, part_i_bounds hα₀ hα₁ hβ₀ hβα⟩
  · refine ⟨Fin 1, Fin 1, Fin 2, SampleSpace, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, probMeas,
      inferInstance, fastField, slowFieldLin, unifKernel, unifKernel_isUnichain, eqMapH, 0,
      setX, setY, 0, 12, 1 / 4, 1, 1, 160, 0, fun α _ ↦ fastTraj α, slowTrajLin, noiseSeq,
      assumptionA3_holds, assumptionA4_lin_holds, assumptionB1_lin_holds, fun α β hβ₀ hβα hα₁ ↦ ?_⟩
    let hα₀ := lt_of_lt_of_le hβ₀ hβα
    exact ⟨fastTraj_slowTrajLin_isTTSA α β,
      assumptionA1_of_mem_setY hα₀ hα₁ (slowTrajLin_mem_setY hα₀ hα₁ hβ₀ hβα),
      assumptionA2_holds (measurable_slowTrajLin_coordFilt α β) α, part_ii_bounds hα₀ hα₁ hβ₀ hβα⟩

/-- Lower bound on the asymptotic mean-squared tracking error of the fast iterate and the
asymptotic mean-squared error of the slow iterate for constant-step-size nonlinear two-time-scale
stochastic approximation. There exist universal positive constants `C > 0` and `α₀ > 0` and a
one-dimensional TTSA instance satisfying all standing assumptions (`A.1`--`A.4`) and step-size
conditions such that for all `0 < β ≤ α < α₀`, both `liminf_{k → ∞} MSE^x_k` and
`liminf_{k → ∞} MSE^y_k` are at least `C * α`. -/
theorem thm_lower_bound_mse :
    ∃ (C α₀ : ℝ) (ι_x ι_y Ξ Ω : Type)
      (_ : Fintype ι_x) (_ : DecidableEq ι_x) (_ : Fintype ι_y) (_ : DecidableEq ι_y)
      (_ : Fintype Ξ) (_ : DecidableEq Ξ) (_ : MeasurableSpace Ξ)
      (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
      (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
      (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
      (hK : ∀ x y, (K x y).IsUnichain)
      (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x)
      (yStar : EuclideanSpace ℝ ι_y)
      (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y))
      (L_K L_f μ_f L_g μ_g : ℝ)
      (x : ℝ → ℝ → ℕ → Ω → EuclideanSpace ℝ ι_x)
      (y : ℝ → ℝ → ℕ → Ω → EuclideanSpace ℝ ι_y)
      (ξ : ℕ → Ω → Ξ),
      0 < C ∧ 0 < α₀ ∧
      AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f ∧
      AssumptionA4 g (avgSlowField g K hK) 𝒴 h yStar L_g μ_g ∧
      ∀ α β : ℝ, 0 < β → β ≤ α → α < α₀ →
        α * μ_f < 1 ∧ β * μ_g < 1 ∧
        IsTTSARecursion f g α β (x α β) (y α β) ξ ∧
        AssumptionA1 μ 𝒳 𝒴 (x α β) (y α β) ∧
        AssumptionA2 μ (x α β) (y α β) ξ K L_K ∧
        C * α ≤ Filter.liminf (fun k ↦ mseX μ h (x α β) (y α β) k) Filter.atTop ∧
        C * α ≤ Filter.liminf (fun k ↦ mseY μ yStar (y α β) k) Filter.atTop := by
  obtain ⟨C, α₀, hC, hα₀, ⟨ι_x, ι_y, Ξ, Ω, hfx, hdx, hfy, hdy, hfΞ, hdΞ, hmΞ, hmΩ, μ, hμ, f, g, K,
    hK, h, yStar, 𝒳, 𝒴, L_K, L_f, μ_f, L_g, μ_g, x, y, ξ, hA3, hA4, hrest⟩, _⟩ :=
    thm_lower_bound
  exact ⟨C, α₀, ι_x, ι_y, Ξ, Ω, hfx, hdx, hfy, hdy, hfΞ, hdΞ, hmΞ, hmΩ, μ, hμ, f, g, K, hK,
    h, yStar, 𝒳, 𝒴, L_K, L_f, μ_f, L_g, μ_g, x, y, ξ, hC, hα₀, hA3, hA4,
    fun α β hβ₀ hβα hαlt ↦ hrest α β hβ₀ hβα hαlt.le⟩

end MomentsAndProofs

end Papers.arxiv_2609_20409
