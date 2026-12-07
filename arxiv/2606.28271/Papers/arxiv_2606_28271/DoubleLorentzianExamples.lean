module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Job Feldbrugge, Christopher
   J. Howls, "Which Saddles Contribute? The South-East Rule for Multidimensional Integrals",
   arXiv:2606.28271 (v2), https://arxiv.org/abs/2606.28271. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28271.Defs
public import Papers.arxiv_2606_28271.ThimbleFlow
public import Papers.arxiv_2606_28271.SouthEastRule
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Papers.arxiv_2606_28271.RootLocalization
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Double-Lorentzian Thin-Lens Delay, Critical Polynomial, and Contraction Infrastructure

This module develops the one-dimensional double-Lorentzian thin-lens time delay, critical-point
polynomial clearing, pole non-differentiability, nondegenerate-saddle criteria, and degree-9
Taylor contraction and Borel-distance bounds for Section 6.4 (Figure 11,
`main.tex` lines 1068--1177) of `arXiv:2606.28271v2` under standard Lean axioms. The nine-saddle
localization, South-East Rule instantiation, and two-dimensional lens phase live in
`DoubleLorentzianNineSaddles.lean`.

## Main declarations

- **Double-Lorentzian 1D time delay and critical polynomial**: `doubleLorentzianDelay`,
  `doubleLorentzianDelayReal`, `doubleLorentzianPhase`, `doubleLorentzianDelayReal_ge_neg_two`,
  `bddBelow_range_doubleLorentzianDelayReal`, `doubleLorentzianCritPoly`,
  `hasDerivAt_doubleLorentzianDelay`, `hasDerivAt_doubleLorentzianDelay_zero_iff`,
  `doubleLorentzianDelay_deriv_eq_zero_iff`, `not_differentiableAt_doubleLorentzianDelay_of_pole₁`,
  `not_differentiableAt_doubleLorentzianDelay_of_pole₂`,
  `hasDerivAt_doubleLorentzianDelay_zero_iff_nonpole`,
  `isHolomorphicCriticalPoint_doubleLorentzianPhase_iff`, and
  `isNondegenerateHolomorphicSaddle_doubleLorentzianPhase_of_poly_deriv`.
- **Degree-9 Taylor contraction and Borel-distance bounds at `y = 1 / 10`**:
  `doubleLorentzianTenthPoly`, `doubleLorentzianTenthPoly_eq_poly`,
  `doubleLorentzianTenthPoly_conj`, `doubleLorentzianTenthTaylor`,
  `exists_unique_doubleLorentzianTenthPoly_root_closedBall`,
  `exists_unique_real_doubleLorentzianTenthPoly_root_closedBall`,
  `delay_tenth_poles_and_borel_dist`, `doubleLorentzianDelay_conj`,
  `borelValue_doubleLorentzian_conj`, and `exists_three_real_saddles_doubleLorentzian_tenth`.

## Source correspondence

- Section 6.4 (Figure 11, `main.tex` lines 1068--1177): double-Lorentzian
  Kirchhoff--Fresnel time delay $T(x, y)$, degree-9 critical polynomial at $y = 1 / 10$, and
  quantitative root-localization infrastructure.
-/

public section

namespace Papers.arxiv_2606_28271

open Filter MeasureTheory Set WithLp
open scoped Topology

noncomputable section

/-! ### 1. Private Coordinate Calculus Helpers -/

private def dlCoordCLM {d : ℕ} (i : Fin d) : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ :=
  EuclideanSpace.proj i

@[simp]
private lemma dlCoordCLM_apply {d : ℕ} (i : Fin d) (z : EuclideanSpace ℂ (Fin d)) :
    dlCoordCLM i z = z i := rfl

private lemma dlHasFDerivAt_coord_comp {d : ℕ} (i : Fin d) {g : ℂ → ℂ} {g' : ℂ}
    {z : EuclideanSpace ℂ (Fin d)} (hg : HasDerivAt g g' (z i)) :
    HasFDerivAt (fun p : EuclideanSpace ℂ (Fin d) ↦ g (p i)) (g' • dlCoordCLM i) z :=
  (hg.comp_hasFDerivAt z (dlCoordCLM i).hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp)

/-! ### 2. Double-Lorentzian 1D Time Delay, Derivatives, Poles, and Hessian -/

/-- One-dimensional double-Lorentzian thin-lens time delay
$T(x, y) = \frac{(x - y)^2}{2} + \frac{1}{5(1 + x^2)} - \frac{2}{1 + 10(x - 2)^2}$
over $\mathbb{C}$. -/
def doubleLorentzianDelay (x y : ℂ) : ℂ :=
  (x - y) ^ 2 / 2 + 1 / (5 * (1 + x ^ 2)) - 2 / (1 + 10 * (x - 2) ^ 2)

/-- Unapplied definitional form of `doubleLorentzianDelay`. -/
theorem doubleLorentzianDelay_def :
    doubleLorentzianDelay = fun x y ↦
      (x - y) ^ 2 / 2 + 1 / (5 * (1 + x ^ 2)) - 2 / (1 + 10 * (x - 2) ^ 2) := by rfl

/-- Pointwise evaluation of `doubleLorentzianDelay`. -/
@[simp, grind =]
theorem doubleLorentzianDelay_apply (x y : ℂ) :
    doubleLorentzianDelay x y =
      (x - y) ^ 2 / 2 + 1 / (5 * (1 + x ^ 2)) - 2 / (1 + 10 * (x - 2) ^ 2) := by rfl

/-- Real-valued double-Lorentzian thin-lens time delay $T(x, y)$ on $\mathbb{R}$. -/
def doubleLorentzianDelayReal (x y : ℝ) : ℝ :=
  (x - y) ^ 2 / 2 + 1 / (5 * (1 + x ^ 2)) - 2 / (1 + 10 * (x - 2) ^ 2)

/-- Unapplied definitional form of `doubleLorentzianDelayReal`. -/
theorem doubleLorentzianDelayReal_def :
    doubleLorentzianDelayReal = fun x y ↦
      (x - y) ^ 2 / 2 + 1 / (5 * (1 + x ^ 2)) - 2 / (1 + 10 * (x - 2) ^ 2) := by rfl

/-- Pointwise evaluation of `doubleLorentzianDelayReal`. -/
@[simp, grind =]
theorem doubleLorentzianDelayReal_apply (x y : ℝ) :
    doubleLorentzianDelayReal x y =
      (x - y) ^ 2 / 2 + 1 / (5 * (1 + x ^ 2)) - 2 / (1 + 10 * (x - 2) ^ 2) := by rfl

/-- One-dimensional complex double-Lorentzian phase lifted to `EuclideanSpace ℂ (Fin 1)`. -/
def doubleLorentzianPhase (y : ℂ) (p : EuclideanSpace ℂ (Fin 1)) : ℂ :=
  doubleLorentzianDelay (p 0) y

/-- Unapplied definitional form of `doubleLorentzianPhase`. -/
theorem doubleLorentzianPhase_def (y : ℂ) :
    doubleLorentzianPhase y = fun p ↦ doubleLorentzianDelay (p 0) y := by rfl

/-- Pointwise evaluation of `doubleLorentzianPhase`. -/
@[simp, grind =]
theorem doubleLorentzianPhase_apply (y : ℂ) (p : EuclideanSpace ℂ (Fin 1)) :
    doubleLorentzianPhase y p = doubleLorentzianDelay (p 0) y := by rfl

/-- Uniform real lower bound $T(x, y) \ge -2$ for the double-Lorentzian time delay. -/
theorem doubleLorentzianDelayReal_ge_neg_two (x y : ℝ) :
    -2 ≤ doubleLorentzianDelayReal x y := by
  rw [doubleLorentzianDelayReal_apply]
  have h3 : 2 / (1 + 10 * (x - 2) ^ 2) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith [sq_nonneg (x - 2)]
  linarith [show 0 ≤ (x - y) ^ 2 / 2 by positivity, show 0 ≤ 1 / (5 * (1 + x ^ 2)) by positivity]

/-- For every $y \in \mathbb{R}$, $x \mapsto T(x, y)$ is bounded below on $\mathbb{R}$. -/
theorem bddBelow_range_doubleLorentzianDelayReal (y : ℝ) :
    BddBelow (Set.range (fun x : ℝ ↦ doubleLorentzianDelayReal x y)) :=
  ⟨-2, by rintro _ ⟨x, rfl⟩; exact doubleLorentzianDelayReal_ge_neg_two x y⟩

/-- Cleared degree-9 critical-point polynomial of the double-Lorentzian time delay. -/
def doubleLorentzianCritPoly (y z : ℂ) : ℂ :=
  5 * (z - y) * (1 + z ^ 2) ^ 2 * (1 + 10 * (z - 2) ^ 2) ^ 2 -
    2 * z * (1 + 10 * (z - 2) ^ 2) ^ 2 + 200 * (z - 2) * (1 + z ^ 2) ^ 2

/-- Unapplied definitional form of `doubleLorentzianCritPoly`. -/
theorem doubleLorentzianCritPoly_def :
    doubleLorentzianCritPoly = fun y z ↦
      5 * (z - y) * (1 + z ^ 2) ^ 2 * (1 + 10 * (z - 2) ^ 2) ^ 2 -
        2 * z * (1 + 10 * (z - 2) ^ 2) ^ 2 + 200 * (z - 2) * (1 + z ^ 2) ^ 2 := by rfl

/-- Pointwise evaluation of `doubleLorentzianCritPoly`. -/
@[simp, grind =]
theorem doubleLorentzianCritPoly_apply (y z : ℂ) :
    doubleLorentzianCritPoly y z =
      5 * (z - y) * (1 + z ^ 2) ^ 2 * (1 + 10 * (z - 2) ^ 2) ^ 2 -
        2 * z * (1 + 10 * (z - 2) ^ 2) ^ 2 + 200 * (z - 2) * (1 + z ^ 2) ^ 2 := by rfl

/-- Complex derivative of `w ↦ doubleLorentzianDelay w y` away from the Lorentzian poles. -/
theorem hasDerivAt_doubleLorentzianDelay (y z : ℂ) (h₁ : 1 + z ^ 2 ≠ 0)
    (h₂ : 1 + 10 * (z - 2) ^ 2 ≠ 0) :
    HasDerivAt (fun w ↦ doubleLorentzianDelay w y)
      ((z - y) - 2 * z / (5 * (1 + z ^ 2) ^ 2) + 40 * (z - 2) / (1 + 10 * (z - 2) ^ 2) ^ 2) z := by
  have h5 : (5 : ℂ) ≠ 0 := by norm_num
  have hd1 : HasDerivAt (fun w : ℂ ↦ (w - y) ^ 2 / 2) (z - y) z :=
    ((((hasDerivAt_id z).sub_const y).pow 2).div_const 2).congr_deriv (by simp only [id_eq]; ring)
  have hd2_den : HasDerivAt (fun w : ℂ ↦ 5 * (1 + w ^ 2)) (10 * z) z :=
    (((hasDerivAt_id z).pow 2).const_add 1 |>.const_mul 5).congr_deriv (by simp only [id_eq]; ring)
  have hd2 : HasDerivAt (fun w : ℂ ↦ 1 / (5 * (1 + w ^ 2)))
      (-(2 * z / (5 * (1 + z ^ 2) ^ 2))) z := by
    refine ((hd2_den.inv (mul_ne_zero h5 h₁)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ one_div _)).congr_deriv ?_; field_simp [h₁, h5]; ring
  have hd3_den : HasDerivAt (fun w : ℂ ↦ 1 + 10 * (w - 2) ^ 2) (20 * (z - 2)) z :=
    ((((hasDerivAt_id z).sub_const 2).pow 2).const_mul 10 |>.const_add 1).congr_deriv
      (by simp only [id_eq]; ring)
  have hd3 : HasDerivAt (fun w : ℂ ↦ 2 / (1 + 10 * (w - 2) ^ 2))
      (-(40 * (z - 2) / (1 + 10 * (z - 2) ^ 2) ^ 2)) z := by
    refine (((hd3_den.inv h₂).const_mul 2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ div_eq_mul_inv _ _)).congr_deriv ?_
    field_simp [h₂]; ring
  exact ((hd1.add hd2).sub hd3).congr_deriv (by ring)

/-- Rational-polynomial clearing equivalence for critical points of `doubleLorentzianDelay`:
away from the poles $1 + z^2 = 0$ and $1 + 10(z - 2)^2 = 0$, $\partial_z T(z, y) = 0$ if and
only if the cleared degree-9 polynomial `doubleLorentzianCritPoly y z` vanishes. -/
theorem hasDerivAt_doubleLorentzianDelay_zero_iff (y z : ℂ) (h₁ : 1 + z ^ 2 ≠ 0)
    (h₂ : 1 + 10 * (z - 2) ^ 2 ≠ 0) :
    HasDerivAt (fun w ↦ doubleLorentzianDelay w y) 0 z ↔ doubleLorentzianCritPoly y z = 0 := by
  have hd := hasDerivAt_doubleLorentzianDelay y z h₁ h₂
  have h5 : (5 : ℂ) ≠ 0 := by norm_num
  have hA : 5 * (1 + z ^ 2) ^ 2 ≠ 0 := mul_ne_zero h5 (pow_ne_zero 2 h₁)
  have hB : (1 + 10 * (z - 2) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 h₂
  have hrel : ((z - y) - 2 * z / (5 * (1 + z ^ 2) ^ 2) +
        40 * (z - 2) / (1 + 10 * (z - 2) ^ 2) ^ 2) *
      (5 * (1 + z ^ 2) ^ 2 * (1 + 10 * (z - 2) ^ 2) ^ 2) = doubleLorentzianCritPoly y z := by
    calc ((z - y) - 2 * z / (5 * (1 + z ^ 2) ^ 2) +
          40 * (z - 2) / (1 + 10 * (z - 2) ^ 2) ^ 2) *
        (5 * (1 + z ^ 2) ^ 2 * (1 + 10 * (z - 2) ^ 2) ^ 2)
      = (z - y) * (5 * (1 + z ^ 2) ^ 2 * (1 + 10 * (z - 2) ^ 2) ^ 2) -
          ((2 * z / (5 * (1 + z ^ 2) ^ 2)) * (5 * (1 + z ^ 2) ^ 2)) *
            (1 + 10 * (z - 2) ^ 2) ^ 2 +
          ((40 * (z - 2) / (1 + 10 * (z - 2) ^ 2) ^ 2) * (1 + 10 * (z - 2) ^ 2) ^ 2) *
            (5 * (1 + z ^ 2) ^ 2) := by ring
      _ = doubleLorentzianCritPoly y z := by
          rw [div_mul_cancel₀ _ hA, div_mul_cancel₀ _ hB, doubleLorentzianCritPoly_apply]; ring
  refine ⟨fun h0 ↦ by rw [← hrel, hd.unique h0, zero_mul], fun hpoly ↦ ?_⟩
  have heq : (z - y) - 2 * z / (5 * (1 + z ^ 2) ^ 2) +
      40 * (z - 2) / (1 + 10 * (z - 2) ^ 2) ^ 2 = 0 :=
    (mul_eq_zero.mp (hrel.trans hpoly)).resolve_right (mul_ne_zero hA hB)
  rwa [heq] at hd

/-- Derivative-vanishing equivalence for `doubleLorentzianDelay` away from its Lorentzian poles. -/
theorem doubleLorentzianDelay_deriv_eq_zero_iff (y z : ℂ) (h₁ : 1 + z ^ 2 ≠ 0)
    (h₂ : 1 + 10 * (z - 2) ^ 2 ≠ 0) :
    deriv (fun w ↦ doubleLorentzianDelay w y) z = 0 ↔ doubleLorentzianCritPoly y z = 0 := by
  rw [← hasDerivAt_doubleLorentzianDelay_zero_iff y z h₁ h₂]
  have hd := hasDerivAt_doubleLorentzianDelay y z h₁ h₂
  exact ⟨fun h0 ↦ h0 ▸ hd.differentiableAt.hasDerivAt, fun h0 ↦ h0.deriv⟩

/-- The double-Lorentzian time delay is not complex differentiable at any pole $1 + z^2 = 0$. -/
theorem not_differentiableAt_doubleLorentzianDelay_of_pole₁ (y z : ℂ) (h₁ : 1 + z ^ 2 = 0) :
    ¬ DifferentiableAt ℂ (fun w ↦ doubleLorentzianDelay w y) z := by
  intro hdiff
  have hz2 : z ^ 2 = -1 := eq_neg_of_add_eq_zero_right h₁
  have h₂ : 1 + 10 * (z - 2) ^ 2 ≠ 0 := by
    intro h0
    have h40 : 40 * z = 31 := by
      have : 1 + 10 * (z ^ 2 - 4 * z + 4) = 0 := by linear_combination h0
      rw [hz2] at this; linear_combination -this
    have h40sq : (40 * z) ^ 2 = 31 ^ 2 := congrArg (· ^ 2) h40
    have hneg : (40 * z) ^ 2 = -1600 := by
      calc (40 * z) ^ 2 = 1600 * z ^ 2 := by ring
        _ = -1600 := by rw [hz2]; ring
    rw [hneg] at h40sq
    have hre := congrArg Complex.re h40sq
    norm_num at hre
  have hcont : ContinuousAt (fun w ↦ (1 + w ^ 2) * doubleLorentzianDelay w y) z :=
    ((continuous_const.add (continuous_id.pow 2)).continuousAt).mul hdiff.continuousAt
  have hlim0 : Tendsto (fun w ↦ (1 + w ^ 2) * doubleLorentzianDelay w y) (𝓝[≠] z) (𝓝 0) := by
    rw [show (0 : ℂ) = (1 + z ^ 2) * doubleLorentzianDelay z y by rw [h₁, zero_mul]]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  let g : ℂ → ℂ := fun w ↦
    (1 + w ^ 2) * ((w - y) ^ 2 / 2 - 2 / (1 + 10 * (w - 2) ^ 2)) + 1 / 5
  have hg_cont : ContinuousAt g z := by
    dsimp only [g]
    have hd2 : ContinuousAt (fun w : ℂ ↦ 1 + 10 * (w - 2) ^ 2) z := by fun_prop
    exact (((continuous_const.add (continuous_id.pow 2)).continuousAt).mul
      ((((continuous_id.sub continuous_const).pow 2).div_const 2).continuousAt.sub
        (continuousAt_const.div hd2 h₂))).add continuousAt_const
  have hg_val : g z = 1 / 5 := by dsimp only [g]; rw [h₁, zero_mul, zero_add]
  have hlim1 : Tendsto g (𝓝[≠] z) (𝓝 (1 / 5 : ℂ)) := by
    rw [← hg_val]; exact hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : (fun w ↦ (1 + w ^ 2) * doubleLorentzianDelay w y) =ᶠ[𝓝[≠] z] g := by
    have hopen : IsOpen {w : ℂ | w ≠ -z} := isOpen_ne
    have hz_ne_neg : z ≠ -z := fun h ↦ by
      have hz0 : z = 0 := by linear_combination h / 2
      rw [hz0] at h₁; norm_num at h₁
    have hmem : {w : ℂ | w ≠ -z} ∈ 𝓝[≠] z :=
      nhdsWithin_le_nhds (hopen.mem_nhds hz_ne_neg)
    filter_upwards [self_mem_nhdsWithin, hmem] with w hw1 hw2
    have hw_ne : 1 + w ^ 2 ≠ 0 := by
      have hfac : 1 + w ^ 2 = (w - z) * (w + z) := by linear_combination h₁
      rw [hfac]
      exact mul_ne_zero (sub_ne_zero.mpr hw1) (fun h ↦ hw2 (eq_neg_of_add_eq_zero_left h))
    dsimp only [g, doubleLorentzianDelay]
    have hcancel : (1 + w ^ 2) * (1 / (5 * (1 + w ^ 2))) = 1 / 5 := by
      field_simp [hw_ne]
    linear_combination hcancel
  have heq : (0 : ℂ) = 1 / 5 := tendsto_nhds_unique (hlim0.congr' hev) hlim1
  norm_num at heq

/-- The double-Lorentzian time delay is not complex differentiable at any pole
$1 + 10(z - 2)^2 = 0$. -/
theorem not_differentiableAt_doubleLorentzianDelay_of_pole₂ (y z : ℂ)
    (h₂ : 1 + 10 * (z - 2) ^ 2 = 0) :
    ¬ DifferentiableAt ℂ (fun w ↦ doubleLorentzianDelay w y) z := by
  intro hdiff
  have h₁ : 1 + z ^ 2 ≠ 0 := by
    intro h0
    have hz2 : z ^ 2 = -1 := eq_neg_of_add_eq_zero_right h0
    have h40 : 40 * z = 31 := by
      have : 1 + 10 * (z ^ 2 - 4 * z + 4) = 0 := by linear_combination h₂
      rw [hz2] at this; linear_combination -this
    have h40sq : (40 * z) ^ 2 = 31 ^ 2 := congrArg (· ^ 2) h40
    have hneg : (40 * z) ^ 2 = -1600 := by
      calc (40 * z) ^ 2 = 1600 * z ^ 2 := by ring
        _ = -1600 := by rw [hz2]; ring
    rw [hneg] at h40sq
    have hre := congrArg Complex.re h40sq
    norm_num at hre
  have hcont : ContinuousAt (fun w ↦ (1 + 10 * (w - 2) ^ 2) * doubleLorentzianDelay w y) z :=
    ((by fun_prop : Continuous fun w : ℂ ↦ 1 + 10 * (w - 2) ^ 2).continuousAt).mul
      hdiff.continuousAt
  have hlim0 :
      Tendsto (fun w ↦ (1 + 10 * (w - 2) ^ 2) * doubleLorentzianDelay w y) (𝓝[≠] z) (𝓝 0) := by
    rw [show (0 : ℂ) = (1 + 10 * (z - 2) ^ 2) * doubleLorentzianDelay z y by rw [h₂, zero_mul]]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  let g : ℂ → ℂ := fun w ↦
    (1 + 10 * (w - 2) ^ 2) * ((w - y) ^ 2 / 2 + 1 / (5 * (1 + w ^ 2))) - 2
  have hg_cont : ContinuousAt g z := by
    dsimp only [g]
    have hd1 : ContinuousAt (fun w : ℂ ↦ 5 * (1 + w ^ 2)) z := by fun_prop
    exact ((by fun_prop : Continuous fun w : ℂ ↦ 1 + 10 * (w - 2) ^ 2).continuousAt.mul
      ((((continuous_id.sub continuous_const).pow 2).div_const 2).continuousAt.add
        (continuousAt_const.div hd1 (mul_ne_zero (by norm_num) h₁)))).sub continuousAt_const
  have hg_val : g z = -2 := by dsimp only [g]; rw [h₂, zero_mul, zero_sub]
  have hlim1 : Tendsto g (𝓝[≠] z) (𝓝 (-2 : ℂ)) := by
    rw [← hg_val]; exact hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : (fun w ↦ (1 + 10 * (w - 2) ^ 2) * doubleLorentzianDelay w y) =ᶠ[𝓝[≠] z] g := by
    have hopen : IsOpen {w : ℂ | w ≠ 4 - z} := isOpen_ne
    have hz_ne : z ≠ 4 - z := fun h ↦ by
      have hz2 : z = 2 := by linear_combination h / 2
      rw [hz2] at h₂; norm_num at h₂
    have hmem : {w : ℂ | w ≠ 4 - z} ∈ 𝓝[≠] z := nhdsWithin_le_nhds (hopen.mem_nhds hz_ne)
    filter_upwards [self_mem_nhdsWithin, hmem] with w hw1 hw2
    have hw_ne : 1 + 10 * (w - 2) ^ 2 ≠ 0 := by
      have hfac : 1 + 10 * (w - 2) ^ 2 = 10 * (w - z) * (w - (4 - z)) := by
        linear_combination h₂
      rw [hfac]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hw1)) (sub_ne_zero.mpr hw2)
    dsimp only [g, doubleLorentzianDelay]
    have hcancel : (1 + 10 * (w - 2) ^ 2) * (2 / (1 + 10 * (w - 2) ^ 2)) = 2 := by
      field_simp [hw_ne]
    linear_combination -hcancel
  have heq : (0 : ℂ) = -2 := tendsto_nhds_unique (hlim0.congr' hev) hlim1
  norm_num at heq

/-- Unconditional characterization of `HasDerivAt (fun w ↦ doubleLorentzianDelay w y) 0 z`:
it holds if and only if $z$ is away from both Lorentzian poles and solves
`doubleLorentzianCritPoly y z = 0`. -/
theorem hasDerivAt_doubleLorentzianDelay_zero_iff_nonpole (y z : ℂ) :
    HasDerivAt (fun w ↦ doubleLorentzianDelay w y) 0 z ↔
      1 + z ^ 2 ≠ 0 ∧ 1 + 10 * (z - 2) ^ 2 ≠ 0 ∧ doubleLorentzianCritPoly y z = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂, hp⟩ ↦
    (hasDerivAt_doubleLorentzianDelay_zero_iff y z h₁ h₂).mpr hp⟩
  have h₁ : 1 + z ^ 2 ≠ 0 := fun h0 ↦
    not_differentiableAt_doubleLorentzianDelay_of_pole₁ y z h0 h.differentiableAt
  have h₂ : 1 + 10 * (z - 2) ^ 2 ≠ 0 := fun h0 ↦
    not_differentiableAt_doubleLorentzianDelay_of_pole₂ y z h0 h.differentiableAt
  exact ⟨h₁, h₂, (hasDerivAt_doubleLorentzianDelay_zero_iff y z h₁ h₂).mp h⟩

/-- Holomorphic critical-point characterization for `doubleLorentzianPhase y` away from the
Lorentzian poles. -/
theorem isHolomorphicCriticalPoint_doubleLorentzianPhase_iff (y : ℂ)
    (p : EuclideanSpace ℂ (Fin 1)) (h₁ : 1 + (p 0) ^ 2 ≠ 0)
    (h₂ : 1 + 10 * (p 0 - 2) ^ 2 ≠ 0) :
    IsHolomorphicCriticalPoint (doubleLorentzianPhase y) p ↔
      doubleLorentzianCritPoly y (p 0) = 0 := by
  have hd := hasDerivAt_doubleLorentzianDelay y (p 0) h₁ h₂
  have hfd := dlHasFDerivAt_coord_comp (0 : Fin 1) hd
  rw [isHolomorphicCriticalPoint_iff, doubleLorentzianPhase_def,
    ← hasDerivAt_doubleLorentzianDelay_zero_iff y (p 0) h₁ h₂]
  refine ⟨fun ⟨_, h0⟩ ↦ ?_, fun h0 ↦ ⟨hfd.differentiableAt, ?_⟩⟩
  · have hder := ContinuousLinearMap.ext_iff.mp (hfd.fderiv.symm.trans h0) (complexBasisVec 1 0)
    simp only [smul_apply, dlCoordCLM_apply, complexBasisVec_apply,
      ↓reduceIte, smul_eq_mul, mul_one, zero_apply] at hder
    rwa [hder] at hd
  · have heq : ((p 0 - y) - 2 * p 0 / (5 * (1 + (p 0) ^ 2) ^ 2) +
        40 * (p 0 - 2) / (1 + 10 * (p 0 - 2) ^ 2) ^ 2) = 0 := hd.unique h0
    rw [hfd.fderiv, heq, zero_smul]

/-- Unconditional holomorphic critical-point characterization for `doubleLorentzianPhase y`. -/
theorem isHolomorphicCriticalPoint_doubleLorentzianPhase_iff_nonpole (y : ℂ)
    (p : EuclideanSpace ℂ (Fin 1)) :
    IsHolomorphicCriticalPoint (doubleLorentzianPhase y) p ↔
      1 + (p 0) ^ 2 ≠ 0 ∧ 1 + 10 * (p 0 - 2) ^ 2 ≠ 0 ∧ doubleLorentzianCritPoly y (p 0) = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂, hp⟩ ↦
    (isHolomorphicCriticalPoint_doubleLorentzianPhase_iff y p h₁ h₂).mpr hp⟩
  have hcomp : DifferentiableAt ℂ (fun w ↦ doubleLorentzianDelay w y) (p 0) := by
    let ι : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 1) :=
      (ContinuousLinearMap.id ℂ ℂ).smulRight (complexBasisVec 1 0)
    have hfun : (fun w ↦ doubleLorentzianDelay w y) = doubleLorentzianPhase y ∘ ι := by
      ext w; simp [doubleLorentzianPhase_apply, ι]
    have hιp : ι (p 0) = p := by ext i; fin_cases i; simp [ι]
    rw [hfun]
    exact (hιp.symm ▸ h.1).comp (p 0) ι.differentiableAt
  have h₁ : 1 + (p 0) ^ 2 ≠ 0 := fun h0 ↦
    not_differentiableAt_doubleLorentzianDelay_of_pole₁ y (p 0) h0 hcomp
  have h₂ : 1 + 10 * (p 0 - 2) ^ 2 ≠ 0 := fun h0 ↦
    not_differentiableAt_doubleLorentzianDelay_of_pole₂ y (p 0) h0 hcomp
  exact ⟨h₁, h₂, (isHolomorphicCriticalPoint_doubleLorentzianPhase_iff y p h₁ h₂).mp h⟩

private def doubleLorentzianDelayDeriv (y z : ℂ) : ℂ :=
  doubleLorentzianCritPoly y z / (5 * (1 + z ^ 2) ^ 2 * (1 + 10 * (z - 2) ^ 2) ^ 2)

private lemma hasDerivAt_doubleLorentzianDelay_eq_div (y z : ℂ) (h₁ : 1 + z ^ 2 ≠ 0)
    (h₂ : 1 + 10 * (z - 2) ^ 2 ≠ 0) :
    HasDerivAt (fun w ↦ doubleLorentzianDelay w y) (doubleLorentzianDelayDeriv y z) z := by
  have h5 : (5 : ℂ) ≠ 0 := by norm_num
  have hA : 5 * (1 + z ^ 2) ^ 2 ≠ 0 := mul_ne_zero h5 (pow_ne_zero 2 h₁)
  have hB : (1 + 10 * (z - 2) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 h₂
  refine (hasDerivAt_doubleLorentzianDelay y z h₁ h₂).congr_deriv ?_
  dsimp only [doubleLorentzianDelayDeriv]
  rw [eq_div_iff (mul_ne_zero hA hB)]
  calc ((z - y) - 2 * z / (5 * (1 + z ^ 2) ^ 2) + 40 * (z - 2) / (1 + 10 * (z - 2) ^ 2) ^ 2) *
        (5 * (1 + z ^ 2) ^ 2 * (1 + 10 * (z - 2) ^ 2) ^ 2)
      = (z - y) * (5 * (1 + z ^ 2) ^ 2 * (1 + 10 * (z - 2) ^ 2) ^ 2) -
          ((2 * z / (5 * (1 + z ^ 2) ^ 2)) * (5 * (1 + z ^ 2) ^ 2)) *
            (1 + 10 * (z - 2) ^ 2) ^ 2 +
          ((40 * (z - 2) / (1 + 10 * (z - 2) ^ 2) ^ 2) * (1 + 10 * (z - 2) ^ 2) ^ 2) *
            (5 * (1 + z ^ 2) ^ 2) := by ring
    _ = doubleLorentzianCritPoly y z := by
        rw [div_mul_cancel₀ _ hA, div_mul_cancel₀ _ hB, doubleLorentzianCritPoly_apply]; ring

/-- Nondegenerate holomorphic saddle criterion for `doubleLorentzianPhase y`: if `P w = 2 *
doubleLorentzianCritPoly y w` has a simple root at `p 0` away from the Lorentzian poles, then `p`
is a nondegenerate holomorphic saddle and the second derivative of `doubleLorentzianDelay · y` is
nonzero at `p 0`. -/
theorem isNondegenerateHolomorphicSaddle_doubleLorentzianPhase_of_poly_deriv {y : ℂ}
    {p : EuclideanSpace ℂ (Fin 1)} {P : ℂ → ℂ} {P' : ℂ}
    (h₁ : 1 + (p 0) ^ 2 ≠ 0) (h₂ : 1 + 10 * (p 0 - 2) ^ 2 ≠ 0)
    (hP_eq : ∀ w : ℂ, P w = 2 * doubleLorentzianCritPoly y w)
    (hP_zero : P (p 0) = 0) (hP_deriv : HasDerivAt P P' (p 0)) (hP'_ne : P' ≠ 0) :
    IsNondegenerateHolomorphicSaddle (doubleLorentzianPhase y) p ∧
      deriv (deriv (fun w ↦ doubleLorentzianDelay w y)) (p 0) ≠ 0 := by
  have hpoly : doubleLorentzianCritPoly y (p 0) = 0 := by
    have := hP_eq (p 0); rw [hP_zero] at this; linear_combination -this / 2
  have hcrit : IsHolomorphicCriticalPoint (doubleLorentzianPhase y) p :=
    (isHolomorphicCriticalPoint_doubleLorentzianPhase_iff y p h₁ h₂).mpr hpoly
  let D : ℂ → ℂ := fun w ↦ 5 * (1 + w ^ 2) ^ 2 * (1 + 10 * (w - 2) ^ 2) ^ 2
  have hD_ne : D (p 0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h₁)) (pow_ne_zero 2 h₂)
  have hc_deriv : HasDerivAt (doubleLorentzianCritPoly y) (P' / 2) (p 0) := by
    have hfun : doubleLorentzianCritPoly y = fun w ↦ P w / 2 := by
      ext w; rw [hP_eq w]; ring
    rw [hfun]; exact hP_deriv.div_const 2
  have hD_diff : DifferentiableAt ℂ D (p 0) := by dsimp only [D]; fun_prop
  have hd_div : HasDerivAt (doubleLorentzianDelayDeriv y) ((P' / 2) / D (p 0)) (p 0) := by
    have hfun : doubleLorentzianDelayDeriv y = fun w ↦ doubleLorentzianCritPoly y w / D w := rfl
    rw [hfun]
    refine (hc_deriv.div hD_diff.hasDerivAt hD_ne).congr_deriv ?_
    rw [hpoly]; field_simp [hD_ne]; ring
  have hopen1 : IsOpen {w : ℂ | 1 + w ^ 2 ≠ 0} :=
    isOpen_ne.preimage (by fun_prop : Continuous fun w : ℂ ↦ 1 + w ^ 2)
  have hopen2 : IsOpen {w : ℂ | 1 + 10 * (w - 2) ^ 2 ≠ 0} :=
    isOpen_ne.preimage (by fun_prop : Continuous fun w : ℂ ↦ 1 + 10 * (w - 2) ^ 2)
  have hev_z :
      deriv (fun u ↦ doubleLorentzianDelay u y) =ᶠ[𝓝 (p 0)] doubleLorentzianDelayDeriv y := by
    filter_upwards [(hopen1.inter hopen2).mem_nhds ⟨h₁, h₂⟩] with w hw
    exact (hasDerivAt_doubleLorentzianDelay_eq_div y w hw.1 hw.2).deriv
  have hd2_ne : (P' / 2) / D (p 0) ≠ 0 := div_ne_zero (div_ne_zero hP'_ne two_ne_zero) hD_ne
  have hderiv2 : deriv (deriv (fun u ↦ doubleLorentzianDelay u y)) (p 0) = (P' / 2) / D (p 0) := by
    rw [hev_z.deriv_eq]; exact hd_div.deriv
  have hopen_p : IsOpen
      {q : EuclideanSpace ℂ (Fin 1) | 1 + (q 0) ^ 2 ≠ 0 ∧ 1 + 10 * (q 0 - 2) ^ 2 ≠ 0} :=
    (hopen1.inter hopen2).preimage (dlCoordCLM (0 : Fin 1)).continuous
  let L : ℂ →L[ℂ] (EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ) :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (dlCoordCLM (0 : Fin 1))
  have hev_fderiv : fderiv ℂ (doubleLorentzianPhase y) =ᶠ[𝓝 p]
      (fun q : EuclideanSpace ℂ (Fin 1) ↦ L (doubleLorentzianDelayDeriv y (q 0))) := by
    filter_upwards [hopen_p.mem_nhds ⟨h₁, h₂⟩] with q hq
    exact (dlHasFDerivAt_coord_comp (0 : Fin 1)
      (hasDerivAt_doubleLorentzianDelay_eq_div y (q 0) hq.1 hq.2)).fderiv
  have hL_fderiv : HasFDerivAt
      (fun q : EuclideanSpace ℂ (Fin 1) ↦ L (doubleLorentzianDelayDeriv y (q 0)))
      (L.comp (((P' / 2) / D (p 0)) • dlCoordCLM (0 : Fin 1))) p :=
    L.hasFDerivAt.comp p (dlHasFDerivAt_coord_comp (0 : Fin 1) hd_div)
  have hhess : complexHessian (doubleLorentzianPhase y) p 0 0 = (P' / 2) / D (p 0) := by
    rw [complexHessian_apply, hev_fderiv.fderiv_eq, hL_fderiv.fderiv]
    simp [L, dlCoordCLM_apply]
  refine ⟨⟨hcrit, ?_⟩, ?_⟩
  · rw [Matrix.det_fin_one, hhess]; exact hd2_ne
  · rw [hderiv2]; exact hd2_ne

/-! ### 3. Degree-9 Polynomial Taylor Contraction and Borel Localization Helpers -/

/-- Integer-coefficient rescaled critical polynomial $P_0(z) = 2 \cdot
\mathrm{doubleLorentzianCritPoly}(1/10, z)$ at $y = 1 / 10$. -/
def doubleLorentzianTenthPoly (z : ℂ) : ℂ := 2 * doubleLorentzianCritPoly (1 / 10 : ℂ) z

/-- Unapplied definitional form of `doubleLorentzianTenthPoly`. -/
theorem doubleLorentzianTenthPoly_def :
    doubleLorentzianTenthPoly = fun z ↦ 2 * doubleLorentzianCritPoly (1 / 10 : ℂ) z := by rfl

/-- Pointwise evaluation of `doubleLorentzianTenthPoly`. -/
@[simp, grind =]
theorem doubleLorentzianTenthPoly_apply (z : ℂ) :
    doubleLorentzianTenthPoly z = 2 * doubleLorentzianCritPoly (1 / 10 : ℂ) z := by rfl

/-- Expanded integer-coefficient degree-9 form of `doubleLorentzianTenthPoly`. -/
theorem doubleLorentzianTenthPoly_eq_poly (z : ℂ) :
    doubleLorentzianTenthPoly z =
      1000 * z ^ 9 - 8100 * z ^ 8 + 27000 * z ^ 7 - 51420 * z ^ 6 + 71090 * z ^ 5 -
        77821 * z ^ 4 + 56300 * z ^ 3 - 27062 * z ^ 2 + 13766 * z - 2481 := by
  simp only [doubleLorentzianTenthPoly_apply, doubleLorentzianCritPoly_apply]; ring

/-- Complex conjugation symmetry of `doubleLorentzianTenthPoly`. -/
theorem doubleLorentzianTenthPoly_conj (z : ℂ) :
    doubleLorentzianTenthPoly (starRingEnd ℂ z) = starRingEnd ℂ (doubleLorentzianTenthPoly z) := by
  rw [doubleLorentzianTenthPoly_eq_poly, doubleLorentzianTenthPoly_eq_poly]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]

/-- Exact Taylor coefficients $(c_0, \dots, c_9)$ of `doubleLorentzianTenthPoly` centered at
`z : ℂ`. -/
def doubleLorentzianTenthTaylor (z : ℂ) : Fin 10 → ℂ :=
  ![1000 * z ^ 9 - 8100 * z ^ 8 + 27000 * z ^ 7 - 51420 * z ^ 6 + 71090 * z ^ 5 -
      77821 * z ^ 4 + 56300 * z ^ 3 - 27062 * z ^ 2 + 13766 * z - 2481,
    9000 * z ^ 8 - 64800 * z ^ 7 + 189000 * z ^ 6 - 308520 * z ^ 5 + 355450 * z ^ 4 -
      311284 * z ^ 3 + 168900 * z ^ 2 - 54124 * z + 13766,
    36000 * z ^ 7 - 226800 * z ^ 6 + 567000 * z ^ 5 - 771300 * z ^ 4 + 710900 * z ^ 3 -
      466926 * z ^ 2 + 168900 * z - 27062,
    84000 * z ^ 6 - 453600 * z ^ 5 + 945000 * z ^ 4 - 1028400 * z ^ 3 + 710900 * z ^ 2 -
      311284 * z + 56300,
    126000 * z ^ 5 - 567000 * z ^ 4 + 945000 * z ^ 3 - 771300 * z ^ 2 + 355450 * z - 77821,
    126000 * z ^ 4 - 453600 * z ^ 3 + 567000 * z ^ 2 - 308520 * z + 71090,
    84000 * z ^ 3 - 226800 * z ^ 2 + 189000 * z - 51420,
    36000 * z ^ 2 - 64800 * z + 27000,
    9000 * z - 8100,
    1000]

/-- Definitional unfolding of `doubleLorentzianTenthTaylor`. -/
theorem doubleLorentzianTenthTaylor_def (z : ℂ) :
    doubleLorentzianTenthTaylor z =
      ![1000 * z ^ 9 - 8100 * z ^ 8 + 27000 * z ^ 7 - 51420 * z ^ 6 + 71090 * z ^ 5 -
          77821 * z ^ 4 + 56300 * z ^ 3 - 27062 * z ^ 2 + 13766 * z - 2481,
        9000 * z ^ 8 - 64800 * z ^ 7 + 189000 * z ^ 6 - 308520 * z ^ 5 + 355450 * z ^ 4 -
          311284 * z ^ 3 + 168900 * z ^ 2 - 54124 * z + 13766,
        36000 * z ^ 7 - 226800 * z ^ 6 + 567000 * z ^ 5 - 771300 * z ^ 4 + 710900 * z ^ 3 -
          466926 * z ^ 2 + 168900 * z - 27062,
        84000 * z ^ 6 - 453600 * z ^ 5 + 945000 * z ^ 4 - 1028400 * z ^ 3 + 710900 * z ^ 2 -
          311284 * z + 56300,
        126000 * z ^ 5 - 567000 * z ^ 4 + 945000 * z ^ 3 - 771300 * z ^ 2 + 355450 * z - 77821,
        126000 * z ^ 4 - 453600 * z ^ 3 + 567000 * z ^ 2 - 308520 * z + 71090,
        84000 * z ^ 3 - 226800 * z ^ 2 + 189000 * z - 51420,
        36000 * z ^ 2 - 64800 * z + 27000,
        9000 * z - 8100,
        1000] := by rfl

private def evalPoly9 (c : Fin 10 → ℂ) (u : ℂ) : ℂ :=
  c 0 + c 1 * u + c 2 * u ^ 2 + c 3 * u ^ 3 + c 4 * u ^ 4 +
    c 5 * u ^ 5 + c 6 * u ^ 6 + c 7 * u ^ 7 + c 8 * u ^ 8 + c 9 * u ^ 9

private def diffQuot9 (c : Fin 10 → ℂ) (u v : ℂ) : ℂ :=
  c 1 +
    c 2 * (u + v) +
    c 3 * (u ^ 2 + u * v + v ^ 2) +
    c 4 * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3) +
    c 5 * (u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4) +
    c 6 * (u ^ 5 + u ^ 4 * v + u ^ 3 * v ^ 2 + u ^ 2 * v ^ 3 + u * v ^ 4 + v ^ 5) +
    c 7 * (u ^ 6 + u ^ 5 * v + u ^ 4 * v ^ 2 + u ^ 3 * v ^ 3 + u ^ 2 * v ^ 4 + u * v ^ 5 + v ^ 6) +
    c 8 * (u ^ 7 + u ^ 6 * v + u ^ 5 * v ^ 2 + u ^ 4 * v ^ 3 + u ^ 3 * v ^ 4 + u ^ 2 * v ^ 5 +
      u * v ^ 6 + v ^ 7) +
    c 9 * (u ^ 8 + u ^ 7 * v + u ^ 6 * v ^ 2 + u ^ 5 * v ^ 3 + u ^ 4 * v ^ 4 + u ^ 3 * v ^ 5 +
      u ^ 2 * v ^ 6 + u * v ^ 7 + v ^ 8)

private lemma evalPoly9_sub_eq (c : Fin 10 → ℂ) (u v : ℂ) :
    evalPoly9 c u - evalPoly9 c v = (u - v) * diffQuot9 c u v := by
  dsimp only [evalPoly9, diffQuot9]; ring

private lemma P₀_shift_eq (z₀ u : ℂ) :
    doubleLorentzianTenthPoly (z₀ + u) = evalPoly9 (doubleLorentzianTenthTaylor z₀) u := by
  rw [doubleLorentzianTenthPoly_eq_poly]; dsimp only [evalPoly9, doubleLorentzianTenthTaylor]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma hasDerivAt_P₀_shift (z₀ z : ℂ) :
    HasDerivAt doubleLorentzianTenthPoly
      (diffQuot9 (doubleLorentzianTenthTaylor z₀) (z - z₀) (z - z₀)) z := by
  have hfun : doubleLorentzianTenthPoly =
      fun w ↦ evalPoly9 (doubleLorentzianTenthTaylor z₀) (w - z₀) := by
    ext w; rw [← P₀_shift_eq z₀ (w - z₀), add_sub_cancel]
  rw [hfun]
  let c := doubleLorentzianTenthTaylor z₀
  have hsub : HasDerivAt (fun w : ℂ ↦ w - z₀) 1 z := (hasDerivAt_id z).sub_const z₀
  have hd : HasDerivAt
      (fun w : ℂ ↦ c 0 + c 1 * (w - z₀) + c 2 * (w - z₀) ^ 2 + c 3 * (w - z₀) ^ 3 +
        c 4 * (w - z₀) ^ 4 + c 5 * (w - z₀) ^ 5 + c 6 * (w - z₀) ^ 6 + c 7 * (w - z₀) ^ 7 +
        c 8 * (w - z₀) ^ 8 + c 9 * (w - z₀) ^ 9)
      (c 1 + 2 * c 2 * (z - z₀) + 3 * c 3 * (z - z₀) ^ 2 + 4 * c 4 * (z - z₀) ^ 3 +
        5 * c 5 * (z - z₀) ^ 4 + 6 * c 6 * (z - z₀) ^ 5 + 7 * c 7 * (z - z₀) ^ 6 +
        8 * c 8 * (z - z₀) ^ 7 + 9 * c 9 * (z - z₀) ^ 8) z := by
    have h1 := ((hasDerivAt_const z (c 0)).add (hsub.const_mul (c 1))).add
      ((hsub.pow 2).const_mul (c 2))
    have h2 := ((h1.add ((hsub.pow 3).const_mul (c 3))).add
      ((hsub.pow 4).const_mul (c 4))).add ((hsub.pow 5).const_mul (c 5))
    have h3 := (((h2.add ((hsub.pow 6).const_mul (c 6))).add
      ((hsub.pow 7).const_mul (c 7))).add ((hsub.pow 8).const_mul (c 8))).add
      ((hsub.pow 9).const_mul (c 9))
    exact h3.congr_deriv (by push_cast; ring)
  exact hd.congr_deriv (by dsimp only [diffQuot9, c]; ring)

private lemma norm_pow_mul_pow_le {u v : ℂ} {r : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) (a b : ℕ) :
    ‖u ^ a * v ^ b‖ ≤ r ^ (a + b) := by
  rw [norm_mul, norm_pow, norm_pow, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg u) hu a)
    (pow_le_pow_left₀ (norm_nonneg v) hv b) (pow_nonneg (norm_nonneg v) b)
    (pow_nonneg ((norm_nonneg u).trans hu) a)

private lemma norm_pow_le_r {u : ℂ} {r : ℝ} (hu : ‖u‖ ≤ r) (a : ℕ) : ‖u ^ a‖ ≤ r ^ a := by
  rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg u) hu a

private lemma norm_add_le_step {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) :
    ‖a + b‖ ≤ A + B :=
  (norm_add_le a b).trans (add_le_add ha hb)

private lemma norm_geom_step {a x y : ℂ} {A r : ℝ} {n : ℕ} (ha : ‖a‖ ≤ A)
    (hxy : ‖x * y‖ ≤ r ^ n) : ‖a + x * y‖ ≤ A + r ^ n :=
  norm_add_le_step ha hxy

private lemma norm_mul_geom_le {c s : ℂ} {k : ℝ} {r : ℝ} {n : ℕ}
    (hs : ‖s‖ ≤ k * r ^ n) : ‖c * s‖ ≤ k * ‖c‖ * r ^ n := by
  rw [norm_mul]
  calc ‖c‖ * ‖s‖ ≤ ‖c‖ * (k * r ^ n) := mul_le_mul_of_nonneg_left hs (norm_nonneg c)
    _ = k * ‖c‖ * r ^ n := by ring

private lemma norm_homog2_le {u v : ℂ} {r : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖u + v‖ ≤ 2 * r := by
  linarith [norm_add_le_step hu hv]

private lemma norm_homog3_le {u v : ℂ} {r : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖u ^ 2 + u * v + v ^ 2‖ ≤ 3 * r ^ 2 := by
  have h1 := norm_pow_le_r hu 2
  have h2 : ‖u * v‖ ≤ r ^ 2 := by
    simpa [pow_one, sq] using norm_pow_mul_pow_le hu hv 1 1
  have h3 := norm_pow_le_r hv 2
  linarith [norm_add_le_step (norm_add_le_step h1 h2) h3]

private lemma norm_homog4_le {u v : ℂ} {r : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3‖ ≤ 4 * r ^ 3 := by
  have h0 := norm_pow_le_r hu 3
  have h1 : ‖u ^ 2 * v‖ ≤ r ^ 3 := by simpa [pow_one] using norm_pow_mul_pow_le hu hv 2 1
  have h2 : ‖u * v ^ 2‖ ≤ r ^ 3 := by simpa [pow_one] using norm_pow_mul_pow_le hu hv 1 2
  have h3 := norm_pow_le_r hv 3
  linarith [norm_add_le_step (norm_add_le_step (norm_add_le_step h0 h1) h2) h3]

private lemma norm_homog5_le {u v : ℂ} {r : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4‖ ≤ 5 * r ^ 4 := by
  have h0 := norm_pow_le_r hu 4
  have h1 : ‖u ^ 3 * v‖ ≤ r ^ 4 := by simpa [pow_one] using norm_pow_mul_pow_le hu hv 3 1
  have h2 : ‖u ^ 2 * v ^ 2‖ ≤ r ^ 4 := norm_pow_mul_pow_le hu hv 2 2
  have h3 : ‖u * v ^ 3‖ ≤ r ^ 4 := by simpa [pow_one] using norm_pow_mul_pow_le hu hv 1 3
  have h4 := norm_pow_le_r hv 4
  linarith [norm_add_le_step (norm_add_le_step (norm_add_le_step (norm_add_le_step h0 h1) h2) h3)
    h4]

private lemma norm_homog6_le {u v : ℂ} {r : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖u ^ 5 + u ^ 4 * v + u ^ 3 * v ^ 2 + u ^ 2 * v ^ 3 + u * v ^ 4 + v ^ 5‖ ≤ 6 * r ^ 5 := by
  have h0 := norm_pow_le_r hu 5
  have h1 : ‖u ^ 4 * v‖ ≤ r ^ 5 := by simpa [pow_one] using norm_pow_mul_pow_le hu hv 4 1
  have h2 : ‖u ^ 3 * v ^ 2‖ ≤ r ^ 5 := norm_pow_mul_pow_le hu hv 3 2
  have h3 : ‖u ^ 2 * v ^ 3‖ ≤ r ^ 5 := norm_pow_mul_pow_le hu hv 2 3
  have h4 : ‖u * v ^ 4‖ ≤ r ^ 5 := by simpa [pow_one] using norm_pow_mul_pow_le hu hv 1 4
  have h5 := norm_pow_le_r hv 5
  linarith [norm_add_le_step (norm_add_le_step (norm_add_le_step
    (norm_add_le_step (norm_add_le_step h0 h1) h2) h3) h4) h5]

private lemma norm_homog7_le {u v : ℂ} {r : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖u ^ 6 + u ^ 5 * v + u ^ 4 * v ^ 2 + u ^ 3 * v ^ 3 + u ^ 2 * v ^ 4 + u * v ^ 5 + v ^ 6‖ ≤
      7 * r ^ 6 := by
  have h0 := norm_pow_le_r hu 6
  have h1 : ‖u ^ 5 * v‖ ≤ r ^ 6 := by simpa [pow_one] using norm_pow_mul_pow_le hu hv 5 1
  have h2 : ‖u ^ 4 * v ^ 2‖ ≤ r ^ 6 := norm_pow_mul_pow_le hu hv 4 2
  have h3 : ‖u ^ 3 * v ^ 3‖ ≤ r ^ 6 := norm_pow_mul_pow_le hu hv 3 3
  have h4 : ‖u ^ 2 * v ^ 4‖ ≤ r ^ 6 := norm_pow_mul_pow_le hu hv 2 4
  have h5 : ‖u * v ^ 5‖ ≤ r ^ 6 := by simpa [pow_one] using norm_pow_mul_pow_le hu hv 1 5
  have h6 := norm_pow_le_r hv 6
  linarith [norm_add_le_step (norm_add_le_step (norm_add_le_step (norm_add_le_step
    (norm_add_le_step (norm_add_le_step h0 h1) h2) h3) h4) h5) h6]

private lemma norm_homog8_le {u v : ℂ} {r : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖u ^ 7 + u ^ 6 * v + u ^ 5 * v ^ 2 + u ^ 4 * v ^ 3 + u ^ 3 * v ^ 4 + u ^ 2 * v ^ 5 +
      u * v ^ 6 + v ^ 7‖ ≤ 8 * r ^ 7 := by
  have h0 := norm_pow_le_r hu 7
  have h1 : ‖u ^ 6 * v‖ ≤ r ^ 7 := by simpa [pow_one] using norm_pow_mul_pow_le hu hv 6 1
  have h2 : ‖u ^ 5 * v ^ 2‖ ≤ r ^ 7 := norm_pow_mul_pow_le hu hv 5 2
  have h3 : ‖u ^ 4 * v ^ 3‖ ≤ r ^ 7 := norm_pow_mul_pow_le hu hv 4 3
  have h4 : ‖u ^ 3 * v ^ 4‖ ≤ r ^ 7 := norm_pow_mul_pow_le hu hv 3 4
  have h5 : ‖u ^ 2 * v ^ 5‖ ≤ r ^ 7 := norm_pow_mul_pow_le hu hv 2 5
  have h6 : ‖u * v ^ 6‖ ≤ r ^ 7 := by simpa [pow_one] using norm_pow_mul_pow_le hu hv 1 6
  have h7 := norm_pow_le_r hv 7
  linarith [norm_add_le_step (norm_add_le_step (norm_add_le_step (norm_add_le_step
    (norm_add_le_step (norm_add_le_step (norm_add_le_step h0 h1) h2) h3) h4) h5) h6) h7]

private lemma norm_homog9_le {u v : ℂ} {r : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖u ^ 8 + u ^ 7 * v + u ^ 6 * v ^ 2 + u ^ 5 * v ^ 3 + u ^ 4 * v ^ 4 + u ^ 3 * v ^ 5 +
      u ^ 2 * v ^ 6 + u * v ^ 7 + v ^ 8‖ ≤ 9 * r ^ 8 := by
  have h0 := norm_pow_le_r hu 8
  have h1 : ‖u ^ 7 * v‖ ≤ r ^ 8 := by simpa [pow_one] using norm_pow_mul_pow_le hu hv 7 1
  have h2 : ‖u ^ 6 * v ^ 2‖ ≤ r ^ 8 := norm_pow_mul_pow_le hu hv 6 2
  have h3 : ‖u ^ 5 * v ^ 3‖ ≤ r ^ 8 := norm_pow_mul_pow_le hu hv 5 3
  have h4 : ‖u ^ 4 * v ^ 4‖ ≤ r ^ 8 := norm_pow_mul_pow_le hu hv 4 4
  have h5 : ‖u ^ 3 * v ^ 5‖ ≤ r ^ 8 := norm_pow_mul_pow_le hu hv 3 5
  have h6 : ‖u ^ 2 * v ^ 6‖ ≤ r ^ 8 := norm_pow_mul_pow_le hu hv 2 6
  have h7 : ‖u * v ^ 7‖ ≤ r ^ 8 := by simpa [pow_one] using norm_pow_mul_pow_le hu hv 1 7
  have h8 := norm_pow_le_r hv 8
  linarith [norm_add_le_step (norm_add_le_step (norm_add_le_step (norm_add_le_step
    (norm_add_le_step (norm_add_le_step (norm_add_le_step (norm_add_le_step h0 h1) h2) h3)
      h4) h5) h6) h7) h8]

private lemma norm_diffQuot9_sub_le (c : Fin 10 → ℂ) {u v : ℂ} {r : ℝ}
    (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖diffQuot9 c u v - c 1‖ ≤
      2 * ‖c 2‖ * r + 3 * ‖c 3‖ * r ^ 2 + 4 * ‖c 4‖ * r ^ 3 + 5 * ‖c 5‖ * r ^ 4 +
        6 * ‖c 6‖ * r ^ 5 + 7 * ‖c 7‖ * r ^ 6 + 8 * ‖c 8‖ * r ^ 7 + 9 * ‖c 9‖ * r ^ 8 := by
  have hsub : diffQuot9 c u v - c 1 =
      c 2 * (u + v) + c 3 * (u ^ 2 + u * v + v ^ 2) +
        c 4 * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3) +
        c 5 * (u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4) +
        c 6 * (u ^ 5 + u ^ 4 * v + u ^ 3 * v ^ 2 + u ^ 2 * v ^ 3 + u * v ^ 4 + v ^ 5) +
        c 7 * (u ^ 6 + u ^ 5 * v + u ^ 4 * v ^ 2 + u ^ 3 * v ^ 3 + u ^ 2 * v ^ 4 + u * v ^ 5 +
          v ^ 6) +
        c 8 * (u ^ 7 + u ^ 6 * v + u ^ 5 * v ^ 2 + u ^ 4 * v ^ 3 + u ^ 3 * v ^ 4 + u ^ 2 * v ^ 5 +
          u * v ^ 6 + v ^ 7) +
        c 9 * (u ^ 8 + u ^ 7 * v + u ^ 6 * v ^ 2 + u ^ 5 * v ^ 3 + u ^ 4 * v ^ 4 + u ^ 3 * v ^ 5 +
          u ^ 2 * v ^ 6 + u * v ^ 7 + v ^ 8) := by
    dsimp only [diffQuot9]; ring
  rw [hsub]
  have hn2 : ‖c 2 * (u + v)‖ ≤ 2 * ‖c 2‖ * r := by
    simpa [pow_one] using norm_mul_geom_le (c := c 2) (n :=
      1) (by simpa [pow_one] using norm_homog2_le hu hv)
  have hn3 := norm_mul_geom_le (c := c 3) (norm_homog3_le hu hv)
  have hn4 := norm_mul_geom_le (c := c 4) (norm_homog4_le hu hv)
  have hn5 := norm_mul_geom_le (c := c 5) (norm_homog5_le hu hv)
  have hn6 := norm_mul_geom_le (c := c 6) (norm_homog6_le hu hv)
  have hn7 := norm_mul_geom_le (c := c 7) (norm_homog7_le hu hv)
  have hn8 := norm_mul_geom_le (c := c 8) (norm_homog8_le hu hv)
  have hn9 := norm_mul_geom_le (c := c 9) (norm_homog9_le hu hv)
  exact norm_add_le_step (norm_add_le_step (norm_add_le_step (norm_add_le_step
    (norm_add_le_step (norm_add_le_step (norm_add_le_step hn2 hn3) hn4) hn5) hn6) hn7) hn8) hn9

private lemma norm_complex_le_l1 (w : ℂ) : ‖w‖ ≤ |w.re| + |w.im| := by
  calc ‖w‖ = ‖(w.re : ℂ) + (w.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
    _ ≤ ‖(w.re : ℂ)‖ + ‖(w.im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |w.re| + |w.im| := by simp [Complex.norm_real]

private lemma max_le_norm_complex (w : ℂ) : max |w.re| |w.im| ≤ ‖w‖ :=
  max_le (Complex.abs_re_le_norm w) (Complex.abs_im_le_norm w)

/-- Quantitative Banach / simplified-Newton root localization for `doubleLorentzianTenthPoly` on
`Metric.closedBall z₀ r`, returning existence, uniqueness, coordinate bounds, and simplicity
(nonvanishing derivative) of the localized root. -/
theorem exists_unique_doubleLorentzianTenthPoly_root_closedBall {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hc1 : (doubleLorentzianTenthTaylor z₀ 1) ≠ 0)
    (hlip_rat :
      2 * (|(doubleLorentzianTenthTaylor z₀ 2).re| + |(doubleLorentzianTenthTaylor z₀ 2).im|) * r +
      3 * (|(doubleLorentzianTenthTaylor z₀ 3).re| +
        |(doubleLorentzianTenthTaylor z₀ 3).im|) * r ^ 2 +
      4 * (|(doubleLorentzianTenthTaylor z₀ 4).re| +
        |(doubleLorentzianTenthTaylor z₀ 4).im|) * r ^ 3 +
      5 * (|(doubleLorentzianTenthTaylor z₀ 5).re| +
        |(doubleLorentzianTenthTaylor z₀ 5).im|) * r ^ 4 +
      6 * (|(doubleLorentzianTenthTaylor z₀ 6).re| +
        |(doubleLorentzianTenthTaylor z₀ 6).im|) * r ^ 5 +
      7 * (|(doubleLorentzianTenthTaylor z₀ 7).re| +
        |(doubleLorentzianTenthTaylor z₀ 7).im|) * r ^ 6 +
      8 * (|(doubleLorentzianTenthTaylor z₀ 8).re| +
        |(doubleLorentzianTenthTaylor z₀ 8).im|) * r ^ 7 +
      9 * (|(doubleLorentzianTenthTaylor z₀ 9).re| +
        |(doubleLorentzianTenthTaylor z₀ 9).im|) * r ^ 8 ≤
        (1 / 10 : ℝ) *
          max |(doubleLorentzianTenthTaylor z₀ 1).re| |(doubleLorentzianTenthTaylor z₀ 1).im|)
    (hstep_rat :
      |(doubleLorentzianTenthTaylor z₀ 0).re| + |(doubleLorentzianTenthTaylor z₀ 0).im| ≤
        (9 / 10 : ℝ) * r *
          max |(doubleLorentzianTenthTaylor z₀ 1).re| |(doubleLorentzianTenthTaylor z₀ 1).im|) :
    ∃ z ∈ Metric.closedBall z₀ r, doubleLorentzianTenthPoly z = 0 ∧
      z₀.re - r ≤ z.re ∧ z.re ≤ z₀.re + r ∧
      z₀.im - r ≤ z.im ∧ z.im ≤ z₀.im + r ∧
      (∀ w ∈ Metric.closedBall z₀ r, doubleLorentzianTenthPoly w = 0 → w = z) ∧
      ∃ P', HasDerivAt doubleLorentzianTenthPoly P' z ∧ P' ≠ 0 := by
  let c := doubleLorentzianTenthTaylor z₀
  let Q : ℂ → ℂ → ℂ := fun z w ↦ diffQuot9 c (z - z₀) (w - z₀)
  have hc1_norm : 0 < ‖c 1‖ := norm_pos_iff.mpr hc1
  have hc1_lb : max |(c 1).re| |(c 1).im| ≤ ‖c 1‖ := max_le_norm_complex (c 1)
  have hdiff : ∀ z w,
      doubleLorentzianTenthPoly z - doubleLorentzianTenthPoly w = (z - w) * Q z w := fun z w ↦ by
    rw [show doubleLorentzianTenthPoly z - doubleLorentzianTenthPoly w =
        doubleLorentzianTenthPoly (z₀ + (z - z₀)) - doubleLorentzianTenthPoly (z₀ + (w - z₀))
        by simp,
      P₀_shift_eq, P₀_shift_eq, evalPoly9_sub_eq]
    congr 1; ring
  have hlip_bound : ∀ z ∈ Metric.closedBall z₀ r, ∀ w ∈ Metric.closedBall z₀ r,
      ‖Q z w - c 1‖ ≤ (1 / 10 : ℝ) * ‖c 1‖ := fun z hz w hw ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz hw
    have h1 := norm_diffQuot9_sub_le c hz hw
    have h2 : 2 * ‖c 2‖ * r + 3 * ‖c 3‖ * r ^ 2 + 4 * ‖c 4‖ * r ^ 3 +
        5 * ‖c 5‖ * r ^ 4 + 6 * ‖c 6‖ * r ^ 5 + 7 * ‖c 7‖ * r ^ 6 +
        8 * ‖c 8‖ * r ^ 7 + 9 * ‖c 9‖ * r ^ 8 ≤ (1 / 10 : ℝ) * ‖c 1‖ := by
      have hn := fun k ↦ norm_complex_le_l1 (c k)
      have hl1 : 2 * ‖c 2‖ * r ≤ 2 * (|(c 2).re| + |(c 2).im|) * r := by gcongr; exact hn 2
      have hl2 : 3 * ‖c 3‖ * r ^ 2 ≤ 3 * (|(c 3).re| + |(c 3).im|) * r ^ 2 := by gcongr; exact hn 3
      have hl3 : 4 * ‖c 4‖ * r ^ 3 ≤ 4 * (|(c 4).re| + |(c 4).im|) * r ^ 3 := by gcongr; exact hn 4
      have hl4 : 5 * ‖c 5‖ * r ^ 4 ≤ 5 * (|(c 5).re| + |(c 5).im|) * r ^ 4 := by gcongr; exact hn 5
      have hl5 : 6 * ‖c 6‖ * r ^ 5 ≤ 6 * (|(c 6).re| + |(c 6).im|) * r ^ 5 := by gcongr; exact hn 6
      have hl6 : 7 * ‖c 7‖ * r ^ 6 ≤ 7 * (|(c 7).re| + |(c 7).im|) * r ^ 6 := by gcongr; exact hn 7
      have hl7 : 8 * ‖c 8‖ * r ^ 7 ≤ 8 * (|(c 8).re| + |(c 8).im|) * r ^ 7 := by gcongr; exact hn 8
      have hl8 : 9 * ‖c 9‖ * r ^ 8 ≤ 9 * (|(c 9).re| + |(c 9).im|) * r ^ 8 := by gcongr; exact hn 9
      linarith
    exact h1.trans h2
  have hlip : ∀ z ∈ Metric.closedBall z₀ r, ∀ w ∈ Metric.closedBall z₀ r,
      ‖1 - Q z w / c 1‖ ≤ (1 / 10 : ℝ) := fun z hz w hw ↦ by
    rw [show 1 - Q z w / c 1 = (c 1 - Q z w) / c 1 by rw [sub_div, div_self hc1],
      norm_div, norm_sub_rev]
    exact (div_le_iff₀ hc1_norm).mpr (hlip_bound z hz w hw)
  have hstep : ‖doubleLorentzianTenthPoly z₀ / c 1‖ ≤ (1 - (1 / 10 : ℝ)) * r := by
    have hP0 : doubleLorentzianTenthPoly z₀ = c 0 := by
      have := P₀_shift_eq z₀ 0; simpa [evalPoly9, c] using this
    rw [hP0, norm_div, div_le_iff₀ hc1_norm]
    have h0 := norm_complex_le_l1 (c 0)
    have hr9 : (0 : ℝ) ≤ (9 / 10 : ℝ) * r := by positivity
    nlinarith
  obtain ⟨z, hz_mem, hz_root, hre_lo, hre_hi, him_lo, him_hi, huniq⟩ :=
    exists_unique_root_closedBall_and_bounds hr hc1 (by norm_num : (0 : ℝ) ≤ 1 / 10)
      (by norm_num : (1 / 10 : ℝ) < 1) hdiff hlip hstep
  have hd_ne : Q z z ≠ 0 := fun h0 ↦ by
    have hb := hlip_bound z hz_mem z hz_mem
    rw [h0, zero_sub, norm_neg] at hb
    linarith
  exact ⟨z, hz_mem, hz_root, hre_lo, hre_hi, him_lo, him_hi, huniq,
    Q z z, hasDerivAt_P₀_shift z₀ z, hd_ne⟩

/-- Real-center specialization of `exists_unique_doubleLorentzianTenthPoly_root_closedBall`: by
Schwarz conjugation symmetry, the unique root in a ball centered at `x₀ ∈ ℝ` is strictly real. -/
theorem exists_unique_real_doubleLorentzianTenthPoly_root_closedBall {x₀ : ℝ} {r : ℝ} (hr : 0 < r)
    (hc1 : (doubleLorentzianTenthTaylor (x₀ : ℂ) 1) ≠ 0)
    (hlip_rat :
      2 * (|(doubleLorentzianTenthTaylor (x₀ : ℂ) 2).re| +
        |(doubleLorentzianTenthTaylor (x₀ : ℂ) 2).im|) * r +
      3 * (|(doubleLorentzianTenthTaylor (x₀ : ℂ) 3).re| +
        |(doubleLorentzianTenthTaylor (x₀ : ℂ) 3).im|) * r ^ 2 +
      4 * (|(doubleLorentzianTenthTaylor (x₀ : ℂ) 4).re| +
        |(doubleLorentzianTenthTaylor (x₀ : ℂ) 4).im|) * r ^ 3 +
      5 * (|(doubleLorentzianTenthTaylor (x₀ : ℂ) 5).re| +
        |(doubleLorentzianTenthTaylor (x₀ : ℂ) 5).im|) * r ^ 4 +
      6 * (|(doubleLorentzianTenthTaylor (x₀ : ℂ) 6).re| +
        |(doubleLorentzianTenthTaylor (x₀ : ℂ) 6).im|) * r ^ 5 +
      7 * (|(doubleLorentzianTenthTaylor (x₀ : ℂ) 7).re| +
        |(doubleLorentzianTenthTaylor (x₀ : ℂ) 7).im|) * r ^ 6 +
      8 * (|(doubleLorentzianTenthTaylor (x₀ : ℂ) 8).re| +
        |(doubleLorentzianTenthTaylor (x₀ : ℂ) 8).im|) * r ^ 7 +
      9 * (|(doubleLorentzianTenthTaylor (x₀ : ℂ) 9).re| +
        |(doubleLorentzianTenthTaylor (x₀ : ℂ) 9).im|) * r ^ 8 ≤
        (1 / 10 : ℝ) *
          max |(doubleLorentzianTenthTaylor (x₀ : ℂ) 1).re|
            |(doubleLorentzianTenthTaylor (x₀ : ℂ) 1).im|)
    (hstep_rat :
      |(doubleLorentzianTenthTaylor (x₀ : ℂ) 0).re| +
        |(doubleLorentzianTenthTaylor (x₀ : ℂ) 0).im| ≤
        (9 / 10 : ℝ) * r *
          max |(doubleLorentzianTenthTaylor (x₀ : ℂ) 1).re|
            |(doubleLorentzianTenthTaylor (x₀ : ℂ) 1).im|) :
    ∃ x : ℝ, (x : ℂ) ∈ Metric.closedBall (x₀ : ℂ) r ∧ doubleLorentzianTenthPoly (x : ℂ) = 0 ∧
      x₀ - r ≤ x ∧ x ≤ x₀ + r ∧
      ∃ P', HasDerivAt doubleLorentzianTenthPoly P' (x : ℂ) ∧ P' ≠ 0 := by
  obtain ⟨z, hz_mem, hz_root, hre_lo, hre_hi, -, -, huniq, P', hP', hP'_ne⟩ :=
    exists_unique_doubleLorentzianTenthPoly_root_closedBall hr hc1 hlip_rat hstep_rat
  have hconj_mem : starRingEnd ℂ z ∈ Metric.closedBall (x₀ : ℂ) r := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz_mem ⊢
    rw [show starRingEnd ℂ z - (x₀ : ℂ) = starRingEnd ℂ (z - (x₀ : ℂ)) by simp,
      Complex.norm_conj]
    exact hz_mem
  have hconj_root : doubleLorentzianTenthPoly (starRingEnd ℂ z) = 0 := by
    rw [doubleLorentzianTenthPoly_conj, hz_root, map_zero]
  have him0 : z.im = 0 := Complex.conj_eq_iff_im.mp (huniq _ hconj_mem hconj_root)
  have hz_eq : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl him0.symm
  refine ⟨z.re, ?_, ?_, by simpa using hre_lo, by simpa using hre_hi, P', ?_, hP'_ne⟩
  · rwa [hz_eq]
  · rwa [hz_eq]
  · rwa [hz_eq]

/-- Pole avoidance and explicit Borel-value perturbation bound for `doubleLorentzianPhase (1/10)`
on `Metric.closedBall z₀ r`. -/
theorem delay_tenth_poles_and_borel_dist {z z₀ : ℂ} {r : ℝ} (hz : z ∈ Metric.closedBall z₀ r)
    (hr : 0 ≤ r)
    {d1_lb d2_lb err : ℝ}
    (hd1_pos : 0 < d1_lb)
    (hd1 : max |(1 + z₀ ^ 2).re| |(1 + z₀ ^ 2).im| -
      r * (r + 2 * (|z₀.re| + |z₀.im|)) ≥ d1_lb)
    (hd2_pos : 0 < d2_lb)
    (hd2 : max |(1 + 10 * (z₀ - 2) ^ 2).re| |(1 + 10 * (z₀ - 2) ^ 2).im| -
      10 * r * (r + 2 * (|(z₀ - 2).re| + |(z₀ - 2).im|)) ≥ d2_lb)
    (herr :
      r * (r / 2 + (|(z₀ - (1 / 10 : ℂ)).re| + |(z₀ - (1 / 10 : ℂ)).im|)) +
      r * (r + 2 * (|z₀.re| + |z₀.im|)) /
        (5 * (max |(1 + z₀ ^ 2).re| |(1 + z₀ ^ 2).im|) * d1_lb) +
      20 * r * (r + 2 * (|(z₀ - 2).re| + |(z₀ - 2).im|)) /
        ((max |(1 + 10 * (z₀ - 2) ^ 2).re| |(1 + 10 * (z₀ - 2) ^ 2).im|) * d2_lb) ≤ err) :
    1 + z ^ 2 ≠ 0 ∧ 1 + 10 * (z - 2) ^ 2 ≠ 0 ∧
      |((borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z)).re) -
        (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z₀)).re| ≤ err ∧
      |((borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z)).im) -
        (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z₀)).im| ≤ err := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hz_ub : ‖z₀‖ ≤ |z₀.re| + |z₀.im| := norm_complex_le_l1 z₀
  have hz10_ub : ‖z₀ - (1 / 10 : ℂ)‖ ≤ |(z₀ - (1 / 10 : ℂ)).re| + |(z₀ - (1 / 10 : ℂ)).im| :=
    norm_complex_le_l1 _
  have hz2_ub : ‖z₀ - 2‖ ≤ |(z₀ - 2).re| + |(z₀ - 2).im| := norm_complex_le_l1 _
  have hd1_0_lb : max |(1 + z₀ ^ 2).re| |(1 + z₀ ^ 2).im| ≤ ‖1 + z₀ ^ 2‖ := max_le_norm_complex _
  have hd2_0_lb : max |(1 + 10 * (z₀ - 2) ^ 2).re| |(1 + 10 * (z₀ - 2) ^ 2).im| ≤
      ‖1 + 10 * (z₀ - 2) ^ 2‖ := max_le_norm_complex _
  have hsum_ub : ‖z + z₀‖ ≤ r + 2 * (|z₀.re| + |z₀.im|) := by
    calc ‖z + z₀‖ = ‖(z - z₀) + 2 * z₀‖ := by ring_nf
      _ ≤ ‖z - z₀‖ + ‖2 * z₀‖ := norm_add_le _ _
      _ = ‖z - z₀‖ + 2 * ‖z₀‖ := by rw [norm_mul]; norm_num
      _ ≤ r + 2 * (|z₀.re| + |z₀.im|) := by linarith
  have hsum2_ub : ‖(z - 2) + (z₀ - 2)‖ ≤ r + 2 * (|(z₀ - 2).re| + |(z₀ - 2).im|) := by
    calc ‖(z - 2) + (z₀ - 2)‖ = ‖(z - z₀) + 2 * (z₀ - 2)‖ := by ring_nf
      _ ≤ ‖z - z₀‖ + ‖2 * (z₀ - 2)‖ := norm_add_le _ _
      _ = ‖z - z₀‖ + 2 * ‖z₀ - 2‖ := by rw [norm_mul]; norm_num
      _ ≤ r + 2 * (|(z₀ - 2).re| + |(z₀ - 2).im|) := by linarith
  have hdiff1 : ‖(1 + z ^ 2) - (1 + z₀ ^ 2)‖ ≤ r * (r + 2 * (|z₀.re| + |z₀.im|)) := by
    rw [show (1 + z ^ 2) - (1 + z₀ ^ 2) = (z - z₀) * (z + z₀) by ring, norm_mul]
    exact mul_le_mul hz hsum_ub (norm_nonneg _) hr
  have hd1_norm : d1_lb ≤ ‖1 + z ^ 2‖ := by
    have htri := norm_sub_le (1 + z ^ 2) ((1 + z ^ 2) - (1 + z₀ ^ 2))
    rw [sub_sub_cancel] at htri
    linarith
  have hd1_ne : 1 + z ^ 2 ≠ 0 := norm_pos_iff.mp (hd1_pos.trans_le hd1_norm)
  have hd1_0_ne : 1 + z₀ ^ 2 ≠ 0 :=
    norm_pos_iff.mp (by
      have : 0 < r * (r + 2 * (|z₀.re| + |z₀.im|)) + d1_lb := by positivity
      linarith)
  have hdiff2 : ‖(1 + 10 * (z - 2) ^ 2) - (1 + 10 * (z₀ - 2) ^ 2)‖ ≤
      10 * r * (r + 2 * (|(z₀ - 2).re| + |(z₀ - 2).im|)) := by
    rw [show (1 + 10 * (z - 2) ^ 2) - (1 + 10 * (z₀ - 2) ^ 2) =
      10 * ((z - z₀) * ((z - 2) + (z₀ - 2))) by ring, norm_mul, norm_mul]
    have h10 : ‖(10 : ℂ)‖ = 10 := by norm_num
    rw [h10, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hz hsum2_ub (norm_nonneg _) hr) (by norm_num)
  have hd2_norm : d2_lb ≤ ‖1 + 10 * (z - 2) ^ 2‖ := by
    have htri := norm_sub_le (1 + 10 * (z - 2) ^ 2)
      ((1 + 10 * (z - 2) ^ 2) - (1 + 10 * (z₀ - 2) ^ 2))
    rw [sub_sub_cancel] at htri
    linarith
  have hd2_ne : 1 + 10 * (z - 2) ^ 2 ≠ 0 := norm_pos_iff.mp (hd2_pos.trans_le hd2_norm)
  have hd2_0_ne : 1 + 10 * (z₀ - 2) ^ 2 ≠ 0 :=
    norm_pos_iff.mp (by
      have : 0 < 10 * r * (r + 2 * (|(z₀ - 2).re| + |(z₀ - 2).im|)) + d2_lb := by positivity
      linarith)
  have hT_diff : doubleLorentzianDelay z (1 / 10 : ℂ) - doubleLorentzianDelay z₀ (1 / 10 : ℂ) =
      (z - z₀) * ((z - z₀) + 2 * (z₀ - (1 / 10 : ℂ))) / 2 -
        (z - z₀) * (z + z₀) / (5 * (1 + z ^ 2) * (1 + z₀ ^ 2)) +
        20 * ((z - z₀) * ((z - 2) + (z₀ - 2))) /
          ((1 + 10 * (z - 2) ^ 2) * (1 + 10 * (z₀ - 2) ^ 2)) := by
    simp only [doubleLorentzianDelay_apply]; field_simp [hd1_ne, hd1_0_ne, hd2_ne, hd2_0_ne]; ring
  have hT_err : ‖doubleLorentzianDelay z (1 / 10 : ℂ) - doubleLorentzianDelay z₀ (1 / 10 : ℂ)‖ ≤
      err := by
    have ht1 : ‖(z - z₀) * ((z - z₀) + 2 * (z₀ - (1 / 10 : ℂ))) / 2‖ ≤
        r * (r / 2 + (|(z₀ - (1 / 10 : ℂ)).re| + |(z₀ - (1 / 10 : ℂ)).im|)) := by
      rw [norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hmid : ‖(z - z₀) + 2 * (z₀ - (1 / 10 : ℂ))‖ ≤
          r + 2 * (|(z₀ - (1 / 10 : ℂ)).re| + |(z₀ - (1 / 10 : ℂ)).im|) := by
        calc ‖(z - z₀) + 2 * (z₀ - (1 / 10 : ℂ))‖
            ≤ ‖z - z₀‖ + ‖2 * (z₀ - (1 / 10 : ℂ))‖ := norm_add_le _ _
          _ = ‖z - z₀‖ + 2 * ‖z₀ - (1 / 10 : ℂ)‖ := by rw [norm_mul]; norm_num
          _ ≤ _ := by linarith
      have : ‖z - z₀‖ * ‖(z - z₀) + 2 * (z₀ - (1 / 10 : ℂ))‖ ≤
          r * (r + 2 * (|(z₀ - (1 / 10 : ℂ)).re| + |(z₀ - (1 / 10 : ℂ)).im|)) :=
        mul_le_mul hz hmid (norm_nonneg _) hr
      linarith
    have ht2 : ‖(z - z₀) * (z + z₀) / (5 * (1 + z ^ 2) * (1 + z₀ ^ 2))‖ ≤
        r * (r + 2 * (|z₀.re| + |z₀.im|)) /
          (5 * (max |(1 + z₀ ^ 2).re| |(1 + z₀ ^ 2).im|) * d1_lb) := by
      rw [norm_div, norm_mul, norm_mul, norm_mul, show ‖(5 : ℂ)‖ = 5 by norm_num]
      have hnum : ‖z - z₀‖ * ‖z + z₀‖ ≤ r * (r + 2 * (|z₀.re| + |z₀.im|)) :=
        mul_le_mul hz hsum_ub (norm_nonneg _) hr
      have hden : 5 * (max |(1 + z₀ ^ 2).re| |(1 + z₀ ^ 2).im|) * d1_lb ≤
          5 * ‖1 + z ^ 2‖ * ‖1 + z₀ ^ 2‖ := by
        have hm0 : 0 ≤ max |(1 + z₀ ^ 2).re| |(1 + z₀ ^ 2).im| := by positivity
        calc 5 * (max |(1 + z₀ ^ 2).re| |(1 + z₀ ^ 2).im|) * d1_lb
            = 5 * d1_lb * max |(1 + z₀ ^ 2).re| |(1 + z₀ ^ 2).im| := by ring
          _ ≤ 5 * ‖1 + z ^ 2‖ * ‖1 + z₀ ^ 2‖ := by gcongr
      have hden_pos : 0 < 5 * (max |(1 + z₀ ^ 2).re| |(1 + z₀ ^ 2).im|) * d1_lb := by
        have : 0 ≤ r * (r + 2 * (|z₀.re| + |z₀.im|)) := by positivity
        exact mul_pos (mul_pos (by norm_num) (by linarith)) hd1_pos
      exact div_le_div₀ (by positivity) hnum hden_pos hden
    have ht3 : ‖20 * ((z - z₀) * ((z - 2) + (z₀ - 2))) /
        ((1 + 10 * (z - 2) ^ 2) * (1 + 10 * (z₀ - 2) ^ 2))‖ ≤
        20 * r * (r + 2 * (|(z₀ - 2).re| + |(z₀ - 2).im|)) /
          ((max |(1 + 10 * (z₀ - 2) ^ 2).re| |(1 + 10 * (z₀ - 2) ^ 2).im|) * d2_lb) := by
      rw [norm_div, norm_mul, norm_mul, norm_mul, show ‖(20 : ℂ)‖ = 20 by norm_num]
      have hnum : 20 * (‖z - z₀‖ * ‖(z - 2) + (z₀ - 2)‖) ≤
          20 * r * (r + 2 * (|(z₀ - 2).re| + |(z₀ - 2).im|)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hz hsum2_ub (norm_nonneg _) hr) (by norm_num)
      have hden : (max |(1 + 10 * (z₀ - 2) ^ 2).re| |(1 + 10 * (z₀ - 2) ^ 2).im|) * d2_lb ≤
          ‖1 + 10 * (z - 2) ^ 2‖ * ‖1 + 10 * (z₀ - 2) ^ 2‖ := by
        rw [mul_comm]
        exact mul_le_mul hd2_norm hd2_0_lb (by positivity) (norm_nonneg _)
      have hden_pos :
          0 < (max |(1 + 10 * (z₀ - 2) ^ 2).re| |(1 + 10 * (z₀ - 2) ^ 2).im|) * d2_lb := by
        have : 0 ≤ 10 * r * (r + 2 * (|(z₀ - 2).re| + |(z₀ - 2).im|)) := by positivity
        exact mul_pos (by linarith) hd2_pos
      exact div_le_div₀ (by positivity) hnum hden_pos hden
    rw [hT_diff]
    have htri := norm_add_le
      ((z - z₀) * ((z - z₀) + 2 * (z₀ - (1 / 10 : ℂ))) / 2 -
        (z - z₀) * (z + z₀) / (5 * (1 + z ^ 2) * (1 + z₀ ^ 2)))
      (20 * ((z - z₀) * ((z - 2) + (z₀ - 2))) /
        ((1 + 10 * (z - 2) ^ 2) * (1 + 10 * (z₀ - 2) ^ 2)))
    have htri2 := norm_sub_le
      ((z - z₀) * ((z - z₀) + 2 * (z₀ - (1 / 10 : ℂ))) / 2)
      ((z - z₀) * (z + z₀) / (5 * (1 + z ^ 2) * (1 + z₀ ^ 2)))
    linarith
  have hbv_norm :
      ‖borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z) -
        borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z₀)‖ ≤ err := by
    rw [borelValue_def, borelValue_def, doubleLorentzianPhase_apply, doubleLorentzianPhase_apply,
      show (toLp 2 fun _ ↦ z) 0 = z from rfl, show (toLp 2 fun _ ↦ z₀) 0 = z₀ from rfl,
      show -Complex.I * doubleLorentzianDelay z (1 / 10 : ℂ) -
        -Complex.I * doubleLorentzianDelay z₀ (1 / 10 : ℂ) =
        -Complex.I * (doubleLorentzianDelay z (1 / 10 : ℂ) -
          doubleLorentzianDelay z₀ (1 / 10 : ℂ)) by ring,
      norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact hT_err
  refine ⟨hd1_ne, hd2_ne, ?_, ?_⟩
  · calc |((borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z)).re) -
        (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z₀)).re|
        = |((borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z) -
            borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z₀)).re)| := by
          rw [Complex.sub_re]
      _ ≤ ‖borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z) -
            borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z₀)‖ :=
          Complex.abs_re_le_norm _
      _ ≤ err := hbv_norm
  · calc |((borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z)).im) -
        (borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z₀)).im|
        = |((borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z) -
            borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z₀)).im)| := by
          rw [Complex.sub_im]
      _ ≤ ‖borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z) -
            borelValue (doubleLorentzianPhase (1 / 10 : ℂ)) (toLp 2 fun _ ↦ z₀)‖ :=
          Complex.abs_im_le_norm _
      _ ≤ err := hbv_norm

/-- Schwarz reflection symmetry of `doubleLorentzianDelay` for real source position
$y \in \mathbb{R}$. -/
theorem doubleLorentzianDelay_conj (x : ℂ) (y : ℝ) :
    doubleLorentzianDelay (starRingEnd ℂ x) (y : ℂ) =
      starRingEnd ℂ (doubleLorentzianDelay x (y : ℂ)) := by
  simp only [doubleLorentzianDelay_apply, map_sub, map_add, map_div₀, map_mul, map_pow,
    map_one, map_ofNat, Complex.conj_ofReal]

/-- Under complex conjugation of a saddle, the Borel value of `doubleLorentzianPhase (y : ℂ)`
negates its real part and preserves its imaginary part. -/
theorem borelValue_doubleLorentzian_conj (x : ℂ) (y : ℝ) :
    (borelValue (doubleLorentzianPhase (y : ℂ)) (toLp 2 fun _ ↦ starRingEnd ℂ x)).re =
      -(borelValue (doubleLorentzianPhase (y : ℂ)) (toLp 2 fun _ ↦ x)).re ∧
    (borelValue (doubleLorentzianPhase (y : ℂ)) (toLp 2 fun _ ↦ starRingEnd ℂ x)).im =
      (borelValue (doubleLorentzianPhase (y : ℂ)) (toLp 2 fun _ ↦ x)).im := by
  rw [borelValue_re, borelValue_re, borelValue_im, borelValue_im,
    doubleLorentzianPhase_apply, doubleLorentzianPhase_apply,
    show (toLp 2 fun _ ↦ starRingEnd ℂ x) 0 = starRingEnd ℂ x from rfl,
    show (toLp 2 fun _ ↦ x) 0 = x from rfl,
    doubleLorentzianDelay_conj, Complex.conj_im, Complex.conj_re]
  exact ⟨rfl, rfl⟩

/-! ### 4. Three Real Classical Rays at `y = 1 / 10` -/

/-- At $y = 1 / 10$, the double-Lorentzian time delay possesses three distinct real critical rays
in $(0, 1)$, $(1, 9/5)$, and $(9/5, 11/5)$ (corresponding to saddles $9, 4, 3$). -/
theorem exists_three_real_saddles_doubleLorentzian_tenth :
    ∃ r₁ r₂ r₃ : ℝ, 0 < r₁ ∧ r₁ < 1 ∧ 1 < r₂ ∧ r₂ < 9 / 5 ∧ 9 / 5 < r₃ ∧ r₃ < 11 / 5 ∧
      HasDerivAt (fun w ↦ doubleLorentzianDelay w (1 / 10 : ℂ)) 0 (r₁ : ℂ) ∧
      HasDerivAt (fun w ↦ doubleLorentzianDelay w (1 / 10 : ℂ)) 0 (r₂ : ℂ) ∧
      HasDerivAt (fun w ↦ doubleLorentzianDelay w (1 / 10 : ℂ)) 0 (r₃ : ℂ) := by
  let P : ℝ → ℝ := fun x ↦
    5 * (x - 1 / 10) * (1 + x ^ 2) ^ 2 * (1 + 10 * (x - 2) ^ 2) ^ 2 -
      2 * x * (1 + 10 * (x - 2) ^ 2) ^ 2 + 200 * (x - 2) * (1 + x ^ 2) ^ 2
  have hcont : ContinuousOn P (Set.Icc 0 (11 / 5)) := by dsimp [P]; fun_prop
  obtain ⟨r₁, hr₁, hr₁_eq⟩ := exists_real_root_Ioo (by norm_num : (0 : ℝ) < 1)
    (hcont.mono (Set.Icc_subset_Icc_right (by norm_num)))
    (Or.inl ⟨by dsimp [P]; norm_num, by dsimp [P]; norm_num⟩)
  obtain ⟨r₂, hr₂, hr₂_eq⟩ := exists_real_root_Ioo (by norm_num : (1 : ℝ) < 9 / 5)
    (hcont.mono (Set.Icc_subset_Icc (by norm_num) (by norm_num)))
    (Or.inr ⟨by dsimp [P]; norm_num, by dsimp [P]; norm_num⟩)
  obtain ⟨r₃, hr₃, hr₃_eq⟩ := exists_real_root_Ioo (by norm_num : (9 / 5 : ℝ) < 11 / 5)
    (hcont.mono (Set.Icc_subset_Icc_left (by norm_num)))
    (Or.inl ⟨by dsimp [P]; norm_num, by dsimp [P]; norm_num⟩)
  have hcrit : ∀ r : ℝ, P r = 0 →
      HasDerivAt (fun w ↦ doubleLorentzianDelay w (1 / 10 : ℂ)) 0 (r : ℂ) := fun r hr ↦ by
    have h1 : 1 + (r : ℂ) ^ 2 ≠ 0 := fun h0 ↦ by
      have h := congrArg Complex.re h0; norm_num [sq] at h; nlinarith [sq_nonneg r]
    have h2 : 1 + 10 * ((r : ℂ) - 2) ^ 2 ≠ 0 := fun h0 ↦ by
      have h := congrArg Complex.re h0; norm_num [sq, Complex.sub_re] at h
      nlinarith [sq_nonneg (r - 2)]
    rw [hasDerivAt_doubleLorentzianDelay_zero_iff (1 / 10 : ℂ) (r : ℂ) h1 h2,
      doubleLorentzianCritPoly_apply]
    have hc := congrArg (Complex.ofReal : ℝ → ℂ) hr; dsimp [P] at hc; push_cast at hc ⊢; exact hc
  exact ⟨r₁, r₂, r₃, hr₁.1, hr₁.2, hr₂.1, hr₂.2, hr₃.1, hr₃.2,
    hcrit r₁ hr₁_eq, hcrit r₂ hr₂_eq, hcrit r₃ hr₃_eq⟩

end

end Papers.arxiv_2606_28271
