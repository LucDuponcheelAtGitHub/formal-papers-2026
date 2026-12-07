module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Hernández, Joan Mateu, Laura Prat,
   "Uniform $L^2$-bounds for the $n$-th Calderón commutator on Lipschitz graphs",
   arXiv:2610.20489, https://arxiv.org/abs/2610.20489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20489.CalderonOperator

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Special Keyhole-Lens Contour $\Gamma_\delta$: Jordan and Angular Properties

This module formalizes Definition 10 (`def:contour`), Lemma 11 (`lem:jordan`), and Lemma 12
(`lem:angular`) in Section 6 (lines 875–1017) of Hernández, Mateu, and Prat (`arXiv:2610.20489v3`):

* Fixed entry angle $\varphi_0 = \arctan(1/2) \in (0, \pi/4)$, threshold $M_0 = 2 + \sqrt{5}$, and
  side-entry parameter $s_\delta = 2\delta / \sqrt{5}$.
* **Definition 10** (`def:contour`, `specialContour`): the six-piece positively oriented piecewise
  $C^1$ closed contour $\Gamma_\delta$ joining $\mathcal{A}_R$, $\Sigma_R^+$, $\Sigma_L^+$,
  $\mathcal{A}_L$, $\Sigma_L^-$, and $\Sigma_R^-$.
* **Lemma 11** (`lem:jordan`, `specialContour_isPositivelyOrientedJordanEnclosingUnitSegment`):
  $\Gamma_\delta$ is a positively oriented piecewise $C^1$ Jordan curve in
  $\mathbb{C} \setminus [-1, 1]$ enclosing $[-1, 1]$.
* **Lemma 12** (`lem:angular`, `visualAngle_le_of_mem_specialContour` and
  `graphLipBound_le_M0_of_mem_specialContour`): $\omega(\lambda) \le \pi - \varphi_0$ and
  $M(\lambda) \le M_0 = 2 + \sqrt{5}$ for all $\lambda \in \Gamma_\delta$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2610_20489

/-! ### 1. Constants and Six Pieces of $\Gamma_\delta$ (Definition 10 `def:contour`) -/

/-- Fixed entry angle $\varphi_0 = \arctan(1/2) \in (0, \pi/4)$ (Section 6, line 875). -/
@[expose] noncomputable def phi0 : ℝ := Real.arctan (1 / 2)

/-- Fixed Lipschitz threshold $M_0 = \cot(\varphi_0 / 2) = 2 + \sqrt{5}$ (Section 6, line 881). -/
@[expose] noncomputable def M0 : ℝ := 2 + Real.sqrt 5

/-- Side-entry parameter $s_\delta = \frac{2\delta}{\sqrt{5}}$ (Section 6, line 883). -/
@[expose] noncomputable def sDelta (δ : ℝ) : ℝ := 2 * δ / Real.sqrt 5

theorem sDelta_def (δ : ℝ) : sDelta δ = 2 * δ / Real.sqrt 5 := rfl

theorem phi0_pos : 0 < phi0 := Real.arctan_pos.mpr (by norm_num)

theorem phi0_lt_pi_div_four : phi0 < Real.pi / 4 := by
  rw [phi0, ← Real.arctan_one]
  exact Real.arctan_lt_arctan_iff.mpr (by norm_num)

theorem sin_phi0 : Real.sin phi0 = 1 / Real.sqrt 5 := by
  rw [phi0, Real.sin_arctan]
  have hsq : Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) = Real.sqrt 5 / 2 := by
    have h1 : (1 : ℝ) + (1 / 2 : ℝ) ^ 2 = 5 / 4 := by norm_num
    rw [h1, Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsq]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 5)]

theorem cos_phi0 : Real.cos phi0 = 2 / Real.sqrt 5 := by
  rw [phi0, Real.cos_arctan]
  have hsq : Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) = Real.sqrt 5 / 2 := by
    have h1 : (1 : ℝ) + (1 / 2 : ℝ) ^ 2 = 5 / 4 := by norm_num
    rw [h1, Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsq]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 5)]

theorem tan_phi0 : Real.tan phi0 = 1 / 2 := Real.tan_arctan _

theorem M0_pos : 0 < M0 := by unfold M0; positivity

theorem sDelta_pos {δ : ℝ} (hδ0 : 0 < δ) : 0 < sDelta δ := by unfold sDelta; positivity

theorem sDelta_le_one {δ : ℝ} (hδ1 : δ ≤ 1 / 2) : sDelta δ ≤ 1 := by
  unfold sDelta
  have h2 : (2 : ℝ) ≤ Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  exact div_le_one_of_le₀ (by linarith) (Real.sqrt_nonneg _)

theorem tan_pi_sub_phi0_div_two : Real.tan ((Real.pi - phi0) / 2) = M0 := by
  have h1 : (Real.pi - phi0) / 2 = Real.pi / 2 - phi0 / 2 := by ring
  rw [h1, Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
  have hsin_half : Real.sin (phi0 / 2) ≠ 0 := by
    refine ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
    · linarith [phi0_pos]
    · linarith [phi0_lt_pi_div_four, Real.pi_pos]
  have hcos_half : Real.cos (phi0 / 2) ≠ 0 := by
    refine ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
    · linarith [phi0_pos, Real.pi_pos]
    · linarith [phi0_lt_pi_div_four, Real.pi_pos]
  have hcot : Real.cos (phi0 / 2) / Real.sin (phi0 / 2) = (1 + Real.cos phi0) / Real.sin phi0 := by
    have h2eq : 2 * (phi0 / 2) = phi0 := by ring
    have h1' : Real.sin phi0 = 2 * Real.sin (phi0 / 2) * Real.cos (phi0 / 2) := by
      have hsin2 := Real.sin_two_mul (phi0 / 2)
      rwa [h2eq] at hsin2
    have h2' : Real.cos phi0 = 1 - 2 * Real.sin (phi0 / 2) ^ 2 := by
      have hcos2 := Real.cos_two_mul (phi0 / 2)
      rw [h2eq] at hcos2
      have hsc := Real.sin_sq_add_cos_sq (phi0 / 2)
      linarith
    rw [h1', h2']
    field_simp [hsin_half]
    have hsc := Real.sin_sq_add_cos_sq (phi0 / 2)
    linear_combination 2 * hsc
  rw [hcot, cos_phi0, sin_phi0, M0]
  have hsq5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  field_simp [hsq5]
  linarith

private lemma exp_pi_sub_phi0 :
    Complex.exp (((Real.pi - phi0 : ℝ) : ℂ) * Complex.I) =
      ((-2 / Real.sqrt 5 : ℝ) : ℂ) + ((1 / Real.sqrt 5 : ℝ) : ℂ) * Complex.I := by
  rw [Complex.exp_ofReal_mul_I, Real.cos_pi_sub, Real.sin_pi_sub, cos_phi0, sin_phi0]
  push_cast; ring

private lemma exp_neg_pi_sub_phi0 :
    Complex.exp (((-(Real.pi - phi0) : ℝ) : ℂ) * Complex.I) =
      ((-2 / Real.sqrt 5 : ℝ) : ℂ) - ((1 / Real.sqrt 5 : ℝ) : ℂ) * Complex.I := by
  rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.cos_pi_sub, Real.sin_pi_sub,
    cos_phi0, sin_phi0]
  push_cast; ring

private lemma exp_phi0 :
    Complex.exp ((phi0 : ℂ) * Complex.I) =
      ((2 / Real.sqrt 5 : ℝ) : ℂ) + ((1 / Real.sqrt 5 : ℝ) : ℂ) * Complex.I := by
  rw [Complex.exp_ofReal_mul_I, cos_phi0, sin_phi0]

private lemma exp_two_pi_sub_phi0 :
    Complex.exp (((2 * Real.pi - phi0 : ℝ) : ℂ) * Complex.I) =
      ((2 / Real.sqrt 5 : ℝ) : ℂ) - ((1 / Real.sqrt 5 : ℝ) : ℂ) * Complex.I := by
  rw [Complex.exp_ofReal_mul_I, Real.cos_two_pi_sub, Real.sin_two_pi_sub, cos_phi0, sin_phi0]
  push_cast; ring

private lemma hasDerivAt_ofReal (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 x := by
  simpa using (hasDerivAt_id x).smul_const (1 : ℂ)

/-- Right circular arc $\mathcal{A}_R$ of $\Gamma_\delta$ (Definition 10, item 1). -/
@[expose] noncomputable def pieceAR (δ : ℝ) : SmoothCurvePiece where
  a := -(Real.pi - phi0)
  b := Real.pi - phi0
  hab := by linarith [phi0_lt_pi_div_four, Real.pi_pos]
  γ := fun t ↦ 1 + (δ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  γ' := fun t ↦ (δ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * Complex.I
  hasDeriv := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I t := by
      simpa using (hasDerivAt_ofReal t).mul_const Complex.I
    have h2 := (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp t h1
    simpa [mul_assoc] using (h2.const_mul (δ : ℂ)).const_add (1 : ℂ)
  contDeriv := by fun_prop

/-- Upper right straight segment $\Sigma_R^+$ of $\Gamma_\delta$ (Definition 10, item 2). -/
@[expose] noncomputable def pieceSigmaRPlus (δ : ℝ) (hδ1 : δ ≤ 1 / 2) : SmoothCurvePiece where
  a := sDelta δ
  b := 1
  hab := sDelta_le_one hδ1
  γ := fun s ↦ ((1 - s : ℝ) : ℂ) + (((1 / 2 : ℝ) * s : ℝ) : ℂ) * Complex.I
  γ' := fun _ ↦ (-1 : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I
  hasDeriv := fun s _ ↦ by
    have hre : HasDerivAt (fun u : ℝ ↦ ((1 - u : ℝ) : ℂ)) (-1 : ℂ) s := by
      simpa using (hasDerivAt_ofReal s).const_sub (1 : ℂ)
    have him : HasDerivAt (fun u : ℝ ↦ (((1 / 2 : ℝ) * u : ℝ) : ℂ) * Complex.I)
        (((1 / 2 : ℝ) : ℂ) * Complex.I) s := by
      have := ((hasDerivAt_ofReal s).const_mul ((1 / 2 : ℝ) : ℂ)).mul_const Complex.I
      simpa [mul_assoc] using this
    convert hre.add him using 1
  contDeriv := continuousOn_const

/-- Upper left straight segment $\Sigma_L^+$ of $\Gamma_\delta$ (Definition 10, item 3). -/
@[expose] noncomputable def pieceSigmaLPlus (δ : ℝ) (hδ1 : δ ≤ 1 / 2) : SmoothCurvePiece where
  a := -1
  b := -sDelta δ
  hab := neg_le_neg (sDelta_le_one hδ1)
  γ := fun u ↦ ((-1 - u : ℝ) : ℂ) + (((1 / 2 : ℝ) * (-u) : ℝ) : ℂ) * Complex.I
  γ' := fun _ ↦ (-1 : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I
  hasDeriv := fun u _ ↦ by
    have hre : HasDerivAt (fun w : ℝ ↦ ((-1 - w : ℝ) : ℂ)) (-1 : ℂ) u := by
      convert (hasDerivAt_ofReal u).const_sub (-1 : ℂ) using 1
      ext w; push_cast; ring
    have him : HasDerivAt (fun w : ℝ ↦ (((1 / 2 : ℝ) * (-w) : ℝ) : ℂ) * Complex.I)
        (-(((1 / 2 : ℝ) : ℂ) * Complex.I)) u := by
      have h1 : HasDerivAt (fun w : ℝ ↦ -(w : ℂ)) (-1 : ℂ) u := (hasDerivAt_ofReal u).neg
      convert (h1.const_mul ((1 / 2 : ℝ) : ℂ)).mul_const Complex.I using 1
      · ext w; push_cast; ring
      · ring
    convert hre.add him using 1
  contDeriv := continuousOn_const

/-- Left circular arc $\mathcal{A}_L$ of $\Gamma_\delta$ (Definition 10, item 4). -/
@[expose] noncomputable def pieceAL (δ : ℝ) : SmoothCurvePiece where
  a := phi0
  b := 2 * Real.pi - phi0
  hab := by linarith [phi0_lt_pi_div_four, Real.pi_pos]
  γ := fun t ↦ -1 + (δ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  γ' := fun t ↦ (δ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * Complex.I
  hasDeriv := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I t := by
      simpa using (hasDerivAt_ofReal t).mul_const Complex.I
    have h2 := (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp t h1
    simpa [mul_assoc] using (h2.const_mul (δ : ℂ)).const_add (-1 : ℂ)
  contDeriv := by fun_prop

/-- Lower left straight segment $\Sigma_L^-$ of $\Gamma_\delta$ (Definition 10, item 5). -/
@[expose] noncomputable def pieceSigmaLMinus (δ : ℝ) (hδ1 : δ ≤ 1 / 2) : SmoothCurvePiece where
  a := sDelta δ
  b := 1
  hab := sDelta_le_one hδ1
  γ := fun s ↦ ((-1 + s : ℝ) : ℂ) - (((1 / 2 : ℝ) * s : ℝ) : ℂ) * Complex.I
  γ' := fun _ ↦ (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I
  hasDeriv := fun s _ ↦ by
    have hre : HasDerivAt (fun u : ℝ ↦ ((-1 + u : ℝ) : ℂ)) (1 : ℂ) s := by
      simpa using (hasDerivAt_ofReal s).const_add (-1 : ℂ)
    have him : HasDerivAt (fun u : ℝ ↦ (((1 / 2 : ℝ) * u : ℝ) : ℂ) * Complex.I)
        (((1 / 2 : ℝ) : ℂ) * Complex.I) s := by
      have := ((hasDerivAt_ofReal s).const_mul ((1 / 2 : ℝ) : ℂ)).mul_const Complex.I
      simpa [mul_assoc] using this
    convert hre.sub him using 1
  contDeriv := continuousOn_const

/-- Lower right straight segment $\Sigma_R^-$ of $\Gamma_\delta$ (Definition 10, item 6). -/
@[expose] noncomputable def pieceSigmaRMinus (δ : ℝ) (hδ1 : δ ≤ 1 / 2) : SmoothCurvePiece where
  a := -1
  b := -sDelta δ
  hab := neg_le_neg (sDelta_le_one hδ1)
  γ := fun u ↦ ((1 + u : ℝ) : ℂ) - (((1 / 2 : ℝ) * (-u) : ℝ) : ℂ) * Complex.I
  γ' := fun _ ↦ (1 : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I
  hasDeriv := fun u _ ↦ by
    have hre : HasDerivAt (fun w : ℝ ↦ ((1 + w : ℝ) : ℂ)) (1 : ℂ) u := by
      simpa using (hasDerivAt_ofReal u).const_add (1 : ℂ)
    have him : HasDerivAt (fun w : ℝ ↦ (((1 / 2 : ℝ) * (-w) : ℝ) : ℂ) * Complex.I)
        (-(((1 / 2 : ℝ) : ℂ) * Complex.I)) u := by
      have h1 : HasDerivAt (fun w : ℝ ↦ -(w : ℂ)) (-1 : ℂ) u := (hasDerivAt_ofReal u).neg
      convert (h1.const_mul ((1 / 2 : ℝ) : ℂ)).mul_const Complex.I using 1
      · ext w; push_cast; ring
      · ring
    convert hre.sub him using 1
    ring
  contDeriv := continuousOn_const

theorem pieceAR_a (δ : ℝ) : (pieceAR δ).a = -(Real.pi - phi0) := rfl
theorem pieceAR_b (δ : ℝ) : (pieceAR δ).b = Real.pi - phi0 := rfl
theorem pieceAR_gamma (δ : ℝ) (t : ℝ) :
    (pieceAR δ).γ t = 1 + (δ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := rfl
theorem pieceAR_gamma' (δ : ℝ) (t : ℝ) :
    (pieceAR δ).γ' t = (δ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * Complex.I := rfl

theorem pieceSigmaRPlus_a (δ : ℝ) (hδ1 : δ ≤ 1 / 2) :
    (pieceSigmaRPlus δ hδ1).a = sDelta δ := rfl
theorem pieceSigmaRPlus_b (δ : ℝ) (hδ1 : δ ≤ 1 / 2) :
    (pieceSigmaRPlus δ hδ1).b = 1 := rfl
theorem pieceSigmaRPlus_gamma (δ : ℝ) (hδ1 : δ ≤ 1 / 2) (s : ℝ) :
    (pieceSigmaRPlus δ hδ1).γ s =
      ((1 - s : ℝ) : ℂ) + (((1 / 2 : ℝ) * s : ℝ) : ℂ) * Complex.I := rfl
theorem pieceSigmaRPlus_gamma' (δ : ℝ) (hδ1 : δ ≤ 1 / 2) (s : ℝ) :
    (pieceSigmaRPlus δ hδ1).γ' s = (-1 : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := rfl

theorem pieceSigmaLPlus_a (δ : ℝ) (hδ1 : δ ≤ 1 / 2) :
    (pieceSigmaLPlus δ hδ1).a = -1 := rfl
theorem pieceSigmaLPlus_b (δ : ℝ) (hδ1 : δ ≤ 1 / 2) :
    (pieceSigmaLPlus δ hδ1).b = -sDelta δ := rfl
theorem pieceSigmaLPlus_gamma (δ : ℝ) (hδ1 : δ ≤ 1 / 2) (u : ℝ) :
    (pieceSigmaLPlus δ hδ1).γ u =
      ((-1 - u : ℝ) : ℂ) + (((1 / 2 : ℝ) * (-u) : ℝ) : ℂ) * Complex.I := rfl
theorem pieceSigmaLPlus_gamma' (δ : ℝ) (hδ1 : δ ≤ 1 / 2) (u : ℝ) :
    (pieceSigmaLPlus δ hδ1).γ' u = (-1 : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I := rfl

theorem pieceAL_a (δ : ℝ) : (pieceAL δ).a = phi0 := rfl
theorem pieceAL_b (δ : ℝ) : (pieceAL δ).b = 2 * Real.pi - phi0 := rfl
theorem pieceAL_gamma (δ : ℝ) (t : ℝ) :
    (pieceAL δ).γ t = -1 + (δ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := rfl
theorem pieceAL_gamma' (δ : ℝ) (t : ℝ) :
    (pieceAL δ).γ' t = (δ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * Complex.I := rfl

theorem pieceSigmaLMinus_a (δ : ℝ) (hδ1 : δ ≤ 1 / 2) :
    (pieceSigmaLMinus δ hδ1).a = sDelta δ := rfl
theorem pieceSigmaLMinus_b (δ : ℝ) (hδ1 : δ ≤ 1 / 2) :
    (pieceSigmaLMinus δ hδ1).b = 1 := rfl
theorem pieceSigmaLMinus_gamma (δ : ℝ) (hδ1 : δ ≤ 1 / 2) (s : ℝ) :
    (pieceSigmaLMinus δ hδ1).γ s =
      ((-1 + s : ℝ) : ℂ) - (((1 / 2 : ℝ) * s : ℝ) : ℂ) * Complex.I := rfl
theorem pieceSigmaLMinus_gamma' (δ : ℝ) (hδ1 : δ ≤ 1 / 2) (s : ℝ) :
    (pieceSigmaLMinus δ hδ1).γ' s = (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I := rfl

theorem pieceSigmaRMinus_a (δ : ℝ) (hδ1 : δ ≤ 1 / 2) :
    (pieceSigmaRMinus δ hδ1).a = -1 := rfl
theorem pieceSigmaRMinus_b (δ : ℝ) (hδ1 : δ ≤ 1 / 2) :
    (pieceSigmaRMinus δ hδ1).b = -sDelta δ := rfl
theorem pieceSigmaRMinus_gamma (δ : ℝ) (hδ1 : δ ≤ 1 / 2) (u : ℝ) :
    (pieceSigmaRMinus δ hδ1).γ u =
      ((1 + u : ℝ) : ℂ) - (((1 / 2 : ℝ) * (-u) : ℝ) : ℂ) * Complex.I := rfl
theorem pieceSigmaRMinus_gamma' (δ : ℝ) (hδ1 : δ ≤ 1 / 2) (u : ℝ) :
    (pieceSigmaRMinus δ hδ1).γ' u = (1 : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := rfl

/-- **Definition 10 (`def:contour`)**: The six-piece positively oriented piecewise $C^1$ contour
$\Gamma_\delta$ for $0 < \delta \le 1/2$, joining $\mathcal{A}_R$, $\Sigma_R^+$, $\Sigma_L^+$,
$\mathcal{A}_L$, $\Sigma_L^-$, and $\Sigma_R^-$. -/
@[expose] noncomputable def specialContour (δ : ℝ) (hδ1 : δ ≤ 1 / 2) : PiecewiseC1Contour where
  pieces :=
    [pieceAR δ, pieceSigmaRPlus δ hδ1, pieceSigmaLPlus δ hδ1,
     pieceAL δ, pieceSigmaLMinus δ hδ1, pieceSigmaRMinus δ hδ1]
  closed := by
    simp only [IsClosedChain_cons, IsChain_cons_cons, IsChain_singleton, List.getLastD,
      List.getLast_cons, List.getLast_singleton, ne_eq, reduceCtorEq, not_false_eq_true,
      pieceAR_a, pieceAR_b, pieceAR_gamma,
      pieceSigmaRPlus_a, pieceSigmaRPlus_b, pieceSigmaRPlus_gamma,
      pieceSigmaLPlus_a, pieceSigmaLPlus_b, pieceSigmaLPlus_gamma,
      pieceAL_a, pieceAL_b, pieceAL_gamma,
      pieceSigmaLMinus_a, pieceSigmaLMinus_b, pieceSigmaLMinus_gamma,
      pieceSigmaRMinus_a, pieceSigmaRMinus_b, pieceSigmaRMinus_gamma, sDelta_def,
      exp_pi_sub_phi0, exp_neg_pi_sub_phi0, exp_phi0, exp_two_pi_sub_phi0]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, trivial⟩, ?_⟩ <;> (push_cast; ring)

theorem specialContour_pieces (δ : ℝ) (hδ1 : δ ≤ 1 / 2) :
    (specialContour δ hδ1).pieces =
      [pieceAR δ, pieceSigmaRPlus δ hδ1, pieceSigmaLPlus δ hδ1,
       pieceAL δ, pieceSigmaLMinus δ hδ1, pieceSigmaRMinus δ hδ1] := rfl

/-! ### 2. Lemma 11 (`lem:jordan`): Jordan Curve and Winding Property of $\Gamma_\delta$ -/

private lemma specialContour_disjoint_realUnitSegment {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    Disjoint (specialContour δ hδ1).carrier realUnitSegment := by
  rw [Set.disjoint_left]
  rintro z ⟨p, hp, t, ht, rfl⟩ ⟨a, ha, ha_eq⟩
  have him0 : (p.γ t).im = 0 := by rw [← ha_eq]; simp
  rw [specialContour_pieces] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [pieceAR_gamma, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero, zero_add] at him0
    simp only [pieceAR_a, pieceAR_b] at ht
    have hsin0 : Real.sin t = 0 := (mul_eq_zero.mp him0).resolve_left hδ0.ne'
    have ht0 : t = 0 := by
      rw [Real.sin_eq_zero_iff] at hsin0
      rcases hsin0 with ⟨k, rfl⟩
      have hk1 : k < 1 := by
        by_contra hk; push Not at hk
        have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith [ht.2, phi0_pos, Real.pi_pos]
      have hk2 : -1 < k := by
        by_contra hk; push Not at hk
        have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast hk
        nlinarith [ht.1, phi0_pos, Real.pi_pos]
      interval_cases k; simp
    have hre : ((pieceAR δ).γ t).re = 1 + δ := by simp [pieceAR_gamma, ht0]
    have hre_a : ((a : ℂ)).re = a := rfl
    rw [← ha_eq, hre_a] at hre
    linarith [ha.2]
  · simp only [pieceSigmaRPlus_a, pieceSigmaRPlus_b] at ht
    simp only [pieceSigmaRPlus_gamma, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add] at him0
    linarith [ht.1, sDelta_pos hδ0]
  · simp only [pieceSigmaLPlus_a, pieceSigmaLPlus_b] at ht
    simp only [pieceSigmaLPlus_gamma, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add] at him0
    linarith [ht.2, sDelta_pos hδ0]
  · simp only [pieceAL_gamma, Complex.add_im, Complex.neg_im, Complex.one_im, neg_zero,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
      zero_mul, add_zero, zero_add] at him0
    simp only [pieceAL_a, pieceAL_b] at ht
    have hsin0 : Real.sin t = 0 := (mul_eq_zero.mp him0).resolve_left hδ0.ne'
    have htpi : t = Real.pi := by
      rw [Real.sin_eq_zero_iff] at hsin0
      rcases hsin0 with ⟨k, rfl⟩
      have hk1 : k < 2 := by
        by_contra hk; push Not at hk
        have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith [ht.2, phi0_pos, Real.pi_pos]
      have hk2 : 0 < k := by
        by_contra hk; push Not at hk
        have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
        nlinarith [ht.1, phi0_pos, Real.pi_pos]
      interval_cases k; simp
    have hre : ((pieceAL δ).γ t).re = -1 - δ := by simp [pieceAL_gamma, htpi]; ring
    have hre_a : ((a : ℂ)).re = a := rfl
    rw [← ha_eq, hre_a] at hre
    linarith [ha.1]
  · simp only [pieceSigmaLMinus_a, pieceSigmaLMinus_b] at ht
    simp only [pieceSigmaLMinus_gamma, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_sub, neg_eq_zero] at him0
    linarith [ht.1, sDelta_pos hδ0]
  · simp only [pieceSigmaRMinus_a, pieceSigmaRMinus_b] at ht
    simp only [pieceSigmaRMinus_gamma, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_sub, neg_eq_zero] at him0
    linarith [ht.2, sDelta_pos hδ0]

private lemma specialContour_isJordan {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    IsJordanContour (specialContour δ hδ1) := by
  refine ⟨by rw [specialContour_pieces]; simp, ?_, ?_⟩
  · intro p hp t₁ ht₁ t₂ ht₂ heq
    rw [specialContour_pieces] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · left
      simp only [pieceAR_a, pieceAR_b] at ht₁ ht₂
      simp only [pieceAR_gamma] at heq
      have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ0.ne'
      have hexp : Complex.exp ((t₁ : ℂ) * Complex.I) = Complex.exp ((t₂ : ℂ) * Complex.I) :=
        mul_left_cancel₀ hδc (add_left_cancel heq)
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp
      rcases hexp with ⟨k, hk⟩
      have hreal : t₁ = t₂ + (k : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im hk; simp at him; linarith
      have hk1 : k < 1 := by
        by_contra hk; push Not at hk
        have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith [ht₁.2, ht₂.1, phi0_pos, Real.pi_pos]
      have hk2 : -1 < k := by
        by_contra hk; push Not at hk
        have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast hk
        nlinarith [ht₁.1, ht₂.2, phi0_pos, Real.pi_pos]
      interval_cases k; simpa using hreal
    · left
      have hre := congrArg Complex.re heq
      simp only [pieceSigmaRPlus_gamma, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im] at hre
      linarith
    · left
      have hre := congrArg Complex.re heq
      simp only [pieceSigmaLPlus_gamma, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im] at hre
      linarith
    · left
      simp only [pieceAL_a, pieceAL_b] at ht₁ ht₂
      simp only [pieceAL_gamma] at heq
      have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ0.ne'
      have hexp : Complex.exp ((t₁ : ℂ) * Complex.I) = Complex.exp ((t₂ : ℂ) * Complex.I) :=
        mul_left_cancel₀ hδc (add_left_cancel heq)
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp
      rcases hexp with ⟨k, hk⟩
      have hreal : t₁ = t₂ + (k : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im hk; simp at him; linarith
      have hk1 : k < 1 := by
        by_contra hk; push Not at hk
        have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith [ht₁.2, ht₂.1, phi0_pos, Real.pi_pos]
      have hk2 : -1 < k := by
        by_contra hk; push Not at hk
        have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast hk
        nlinarith [ht₁.1, ht₂.2, phi0_pos, Real.pi_pos]
      interval_cases k; simpa using hreal
    · left
      have hre := congrArg Complex.re heq
      simp only [pieceSigmaLMinus_gamma, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im] at hre
      linarith
    · left
      have hre := congrArg Complex.re heq
      simp only [pieceSigmaRMinus_gamma, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im] at hre
      linarith
  · have harc_seg_s : ∀ {θ s c d : ℝ},
        δ * Real.cos θ = c * s → δ * Real.sin θ = d * s → c ^ 2 + d ^ 2 = 5 / 4 →
        sDelta δ ≤ s → s = sDelta δ := by
      intro θ s c d hcos hsin hcd hs_ge
      have hsδ_pos : 0 < sDelta δ := sDelta_pos hδ0
      have hs_pos : 0 < s := lt_of_lt_of_le hsδ_pos hs_ge
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hsq5_ne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      have htrig := Real.sin_sq_add_cos_sq θ
      have h1 : (δ * Real.sin θ) ^ 2 + (δ * Real.cos θ) ^ 2 = δ ^ 2 := by
        linear_combination δ ^ 2 * htrig
      have h2 : (c * s) ^ 2 + (d * s) ^ 2 = (5 / 4 : ℝ) * s ^ 2 := by
        linear_combination s ^ 2 * hcd
      have h3 : (5 / 4 : ℝ) * (sDelta δ) ^ 2 = δ ^ 2 := by
        simp only [sDelta_def]; field_simp [hsq5_ne]; linarith [h5]
      have hsq_eq : s ^ 2 = (sDelta δ) ^ 2 := by
        linarith [show (c * s) ^ 2 = (δ * Real.cos θ) ^ 2 by rw [hcos],
          show (d * s) ^ 2 = (δ * Real.sin θ) ^ 2 by rw [hsin]]
      exact (sq_eq_sq₀ hs_pos.le hsδ_pos.le).mp hsq_eq
    have harcR_upper : ∀ {θ : ℝ},
        θ ∈ Set.Icc (-(Real.pi - phi0)) (Real.pi - phi0) →
        δ * Real.cos θ = -sDelta δ → δ * Real.sin θ = (1 / 2) * sDelta δ →
        θ = Real.pi - phi0 := by
      intro θ hθ hcos hsin
      have hcos_eq : Real.cos θ = Real.cos (Real.pi - phi0) := by
        rw [Real.cos_pi_sub, cos_phi0]
        apply mul_left_cancel₀ hδ0.ne'
        rw [hcos, sDelta_def]; ring
      have hsin_pos : 0 < Real.sin θ := by
        have h1 : 0 < δ * Real.sin θ := by rw [hsin]; linarith [sDelta_pos hδ0]
        exact (mul_pos_iff_of_pos_left hδ0).mp h1
      have hθ_nn : 0 ≤ θ := by
        by_contra hlt; push Not at hlt
        have hneg : Real.sin θ ≤ 0 := by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -θ) (by linarith)
            (by linarith [hθ.1, phi0_pos])
          rw [Real.sin_neg] at this; linarith
        linarith
      exact Real.injOn_cos ⟨hθ_nn, by linarith [hθ.2, phi0_pos]⟩
        ⟨by linarith [phi0_lt_pi_div_four, Real.pi_pos], by linarith [phi0_pos]⟩ hcos_eq
    have harcL_upper : ∀ {θ : ℝ},
        θ ∈ Set.Icc phi0 (2 * Real.pi - phi0) →
        δ * Real.cos θ = sDelta δ → δ * Real.sin θ = (1 / 2) * sDelta δ →
        θ = phi0 := by
      intro θ hθ hcos hsin
      have hcos_eq : Real.cos θ = Real.cos phi0 := by
        rw [cos_phi0]
        apply mul_left_cancel₀ hδ0.ne'
        rw [hcos, sDelta_def]; ring
      have hsin_pos : 0 < Real.sin θ := by
        have h1 : 0 < δ * Real.sin θ := by rw [hsin]; linarith [sDelta_pos hδ0]
        exact (mul_pos_iff_of_pos_left hδ0).mp h1
      have hθ_le : θ ≤ Real.pi := by
        by_contra hgt; push Not at hgt
        have hneg : Real.sin θ ≤ 0 := by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hgt.le)
            (by linarith [hθ.2, phi0_pos])
          rw [Real.sin_sub_pi] at this; linarith
        linarith
      exact Real.injOn_cos ⟨by linarith [hθ.1, phi0_pos], hθ_le⟩
        ⟨phi0_pos.le, by linarith [phi0_lt_pi_div_four, Real.pi_pos]⟩ hcos_eq
    have hordered : ∀ (i j : ℕ) (hi : i < (specialContour δ hδ1).pieces.length)
        (hj : j < (specialContour δ hδ1).pieces.length), i < j →
        ∀ t₁ ∈ Set.Icc (specialContour δ hδ1).pieces[i].a (specialContour δ hδ1).pieces[i].b,
        ∀ t₂ ∈ Set.Icc (specialContour δ hδ1).pieces[j].a (specialContour δ hδ1).pieces[j].b,
        (specialContour δ hδ1).pieces[i].γ t₁ = (specialContour δ hδ1).pieces[j].γ t₂ →
        t₁ = (specialContour δ hδ1).pieces[i].b ∧ t₂ = (specialContour δ hδ1).pieces[j].a ∨
        t₁ = (specialContour δ hδ1).pieces[i].a ∧ t₂ = (specialContour δ hδ1).pieces[j].b := by
      intro i j hi hj hij t₁ ht₁ t₂ ht₂ heq
      have hre := congrArg Complex.re heq
      have him := congrArg Complex.im heq
      have hsδ : 0 < sDelta δ := sDelta_pos hδ0
      let L := [pieceAR δ, pieceSigmaRPlus δ hδ1, pieceSigmaLPlus δ hδ1,
        pieceAL δ, pieceSigmaLMinus δ hδ1, pieceSigmaRMinus δ hδ1]
      have hL : (specialContour δ hδ1).pieces = L := specialContour_pieces δ hδ1
      have hlen : (specialContour δ hδ1).pieces.length = 6 := by rw [hL]; rfl
      have hget : ∀ (k : ℕ) (hk : k < (specialContour δ hδ1).pieces.length),
          (specialContour δ hδ1).pieces[k] = L.getD k (pieceAR δ) := by
        intro k hk
        have hk6 : k < 6 := hlen ▸ hk
        interval_cases k <;> (simp only [hL]; rfl)
      simp only [hget i hi, hget j hj] at ht₁ ht₂ heq hre him ⊢
      have hi6 : i < 6 := hlen ▸ hi
      have hj6 : j < 6 := hlen ▸ hj
      interval_cases i <;> interval_cases j <;> try omega
      all_goals
        dsimp only [L] at ht₁ ht₂ heq hre him ⊢
        simp only [List.getD_cons_zero, List.getD_cons_succ,
          pieceAR_a, pieceAR_b, pieceAR_gamma,
          pieceSigmaRPlus_a, pieceSigmaRPlus_b, pieceSigmaRPlus_gamma,
          pieceSigmaLPlus_a, pieceSigmaLPlus_b, pieceSigmaLPlus_gamma,
          pieceAL_a, pieceAL_b, pieceAL_gamma,
          pieceSigmaLMinus_a, pieceSigmaLMinus_b, pieceSigmaLMinus_gamma,
          pieceSigmaRMinus_a, pieceSigmaRMinus_b, pieceSigmaRMinus_gamma,
          Complex.add_re, Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.ofReal_re,
          Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im, Complex.one_im,
          Complex.neg_im, Complex.ofReal_im, Complex.mul_im,
          zero_mul, mul_zero, sub_zero, add_zero, zero_add, neg_zero, zero_sub]
          at hre him ht₁ ht₂ ⊢
      · -- (0, 1): pieceAR vs pieceSigmaRPlus
        have hs_eq := harc_seg_s (by linarith : δ * Real.cos t₁ = (-1) * t₂)
          (by linarith : δ * Real.sin t₁ = (1 / 2) * t₂) (by norm_num) ht₂.1
        left; refine ⟨harcR_upper ht₁ (by linarith) (by linarith), hs_eq⟩
      · -- (0, 2): pieceAR vs pieceSigmaLPlus
        exfalso; have := Real.neg_one_le_cos t₁; nlinarith [ht₂.1, hδ1]
      · -- (0, 3): pieceAR vs pieceAL
        exfalso; have := Real.neg_one_le_cos t₁; have := Real.cos_le_one t₂; nlinarith [hδ1]
      · -- (0, 4): pieceAR vs pieceSigmaLMinus
        exfalso; have := Real.neg_one_le_cos t₁; nlinarith [ht₂.2, hδ1]
      · -- (0, 5): pieceAR vs pieceSigmaRMinus
        have hs_eq := harc_seg_s (by linarith : δ * Real.cos t₁ = (-1) * (-t₂))
          (by linarith : δ * Real.sin t₁ = (-1 / 2) * (-t₂)) (by norm_num) (by linarith [ht₂.2])
        have ht1_eq : t₁ = -(Real.pi - phi0) := by
          have h := harcR_upper (θ := -t₁) ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
            (by rw [Real.cos_neg]; linarith) (by rw [Real.sin_neg]; linarith)
          linarith
        right; exact ⟨ht1_eq, by linarith⟩
      · -- (1, 2): pieceSigmaRPlus vs pieceSigmaLPlus
        left; exact ⟨by linarith, by linarith⟩
      · -- (1, 3): pieceSigmaRPlus vs pieceAL
        exfalso; have := Real.cos_le_one t₂; nlinarith [ht₁.2, hδ1]
      · -- (1, 4): pieceSigmaRPlus vs pieceSigmaLMinus
        exfalso; linarith [ht₁.1, ht₂.1]
      · -- (1, 5): pieceSigmaRPlus vs pieceSigmaRMinus
        exfalso; linarith [ht₁.1, ht₂.2]
      · -- (2, 3): pieceSigmaLPlus vs pieceAL
        have hs_eq := harc_seg_s (by linarith : δ * Real.cos t₂ = 1 * (-t₁))
          (by linarith : δ * Real.sin t₂ = (1 / 2) * (-t₁)) (by norm_num) (by linarith [ht₁.2])
        left; refine ⟨by linarith, harcL_upper ht₂ (by linarith) (by linarith)⟩
      · -- (2, 4): pieceSigmaLPlus vs pieceSigmaLMinus
        exfalso; linarith [ht₁.2, ht₂.1]
      · -- (2, 5): pieceSigmaLPlus vs pieceSigmaRMinus
        exfalso; linarith [ht₁.2, ht₂.2]
      · -- (3, 4): pieceAL vs pieceSigmaLMinus
        have hs_eq := harc_seg_s (by linarith : δ * Real.cos t₁ = 1 * t₂)
          (by linarith : δ * Real.sin t₁ = (-1 / 2) * t₂) (by norm_num) ht₂.1
        have ht1_eq : t₁ = 2 * Real.pi - phi0 := by
          have h := harcL_upper (θ := 2 * Real.pi - t₁) ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
            (by rw [Real.cos_two_pi_sub]; linarith) (by rw [Real.sin_two_pi_sub]; linarith)
          linarith
        left; exact ⟨ht1_eq, hs_eq⟩
      · -- (3, 5): pieceAL vs pieceSigmaRMinus
        exfalso; have := Real.cos_le_one t₁; nlinarith [ht₂.1, hδ1]
      · -- (4, 5): pieceSigmaLMinus vs pieceSigmaRMinus
        left; exact ⟨by linarith, by linarith⟩
    intro i j hi hj hij t₁ ht₁ t₂ ht₂ heq
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hordered i j hi hj hlt t₁ ht₁ t₂ ht₂ heq
    · rcases hordered j i hj hi hgt t₂ ht₂ t₁ ht₁ heq.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩

private lemma specialContour_winding_zero {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    contourIntegral (specialContour δ hδ1) (fun lam : ℂ ↦ 1 / lam) =
      2 * (Real.pi : ℂ) * Complex.I := by
  have hlog_piece_pos : ∀ (p : SmoothCurvePiece),
      (∀ t ∈ Set.Icc p.a p.b, p.γ t ∈ Complex.slitPlane) →
      (∫ t in p.a..p.b, (1 / p.γ t) * p.γ' t) = Complex.log (p.γ p.b) - Complex.log (p.γ p.a) := by
    intro p hslit
    have hd : ∀ t ∈ Set.uIcc p.a p.b,
        HasDerivAt (fun s : ℝ ↦ Complex.log (p.γ s)) ((1 / p.γ t) * p.γ' t) t := by
      intro t ht
      rw [Set.uIcc_of_le p.hab] at ht
      have h1 := (Complex.hasDerivAt_log (hslit t ht)).comp t (p.hasDeriv t ht)
      refine h1.congr_deriv ?_
      simp only [div_eq_mul_inv, one_mul]
    have hint : IntervalIntegrable (fun t : ℝ ↦ (1 / p.γ t) * p.γ' t) volume p.a p.b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le p.hab]
      refine ((continuousOn_const.div p.continuousOn fun t ht ↦
        Complex.slitPlane_ne_zero (hslit t ht)).mul p.contDeriv).integrableOn_Icc
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  have hlog_piece_neg : ∀ (p : SmoothCurvePiece),
      (∀ t ∈ Set.Icc p.a p.b, -p.γ t ∈ Complex.slitPlane) →
      (∫ t in p.a..p.b, (1 / p.γ t) * p.γ' t) =
        Complex.log (-p.γ p.b) - Complex.log (-p.γ p.a) := by
    intro p hslit
    have hd : ∀ t ∈ Set.uIcc p.a p.b,
        HasDerivAt (fun s : ℝ ↦ Complex.log (-p.γ s)) ((1 / p.γ t) * p.γ' t) t := by
      intro t ht
      rw [Set.uIcc_of_le p.hab] at ht
      have h1 := (Complex.hasDerivAt_log (hslit t ht)).comp t (p.hasDeriv t ht).neg
      refine h1.congr_deriv ?_
      have hne : p.γ t ≠ 0 := neg_ne_zero.mp (Complex.slitPlane_ne_zero (hslit t ht))
      field_simp [hne]
    have hint : IntervalIntegrable (fun t : ℝ ↦ (1 / p.γ t) * p.γ' t) volume p.a p.b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le p.hab]
      refine ((continuousOn_const.div p.continuousOn fun t ht ↦
        neg_ne_zero.mp (Complex.slitPlane_ne_zero (hslit t ht))).mul p.contDeriv).integrableOn_Icc
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  have hAR_slit : ∀ t ∈ Set.Icc (pieceAR δ).a (pieceAR δ).b,
      (pieceAR δ).γ t ∈ Complex.slitPlane := by
    intro t ht
    rw [Complex.mem_slitPlane_iff]
    left
    simp only [pieceAR_gamma, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      zero_mul, sub_zero]
    have hcos_ge : -1 ≤ Real.cos t := Real.neg_one_le_cos t
    nlinarith
  have hSRPlus_slit : ∀ s ∈ Set.Icc (pieceSigmaRPlus δ hδ1).a (pieceSigmaRPlus δ hδ1).b,
      (pieceSigmaRPlus δ hδ1).γ s ∈ Complex.slitPlane := by
    intro s hs
    rw [Complex.mem_slitPlane_iff]
    rcases hs.2.eq_or_lt with h2 | hlt
    · right
      simp [pieceSigmaRPlus_gamma, h2, pieceSigmaRPlus_b]
    · left
      rw [pieceSigmaRPlus_b] at hlt
      simp only [pieceSigmaRPlus_gamma, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im]
      linarith
  have hSRMinus_slit : ∀ u ∈ Set.Icc (pieceSigmaRMinus δ hδ1).a (pieceSigmaRMinus δ hδ1).b,
      (pieceSigmaRMinus δ hδ1).γ u ∈ Complex.slitPlane := by
    intro u hu
    rw [Complex.mem_slitPlane_iff]
    rcases hu.1.eq_or_lt with h1 | hgt
    · right
      simp [pieceSigmaRMinus_gamma, ← h1, pieceSigmaRMinus_a]
    · left
      rw [pieceSigmaRMinus_a] at hgt
      simp only [pieceSigmaRMinus_gamma, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im]
      linarith
  have hAL_slit : ∀ t ∈ Set.Icc (pieceAL δ).a (pieceAL δ).b,
      -(pieceAL δ).γ t ∈ Complex.slitPlane := by
    intro t ht
    rw [Complex.mem_slitPlane_iff]
    left
    simp only [pieceAL_gamma, Complex.neg_re, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
    have hcos_le : Real.cos t ≤ 1 := Real.cos_le_one t
    nlinarith
  have hSLPlus_slit : ∀ u ∈ Set.Icc (pieceSigmaLPlus δ hδ1).a (pieceSigmaLPlus δ hδ1).b,
      -(pieceSigmaLPlus δ hδ1).γ u ∈ Complex.slitPlane := by
    intro u hu
    rw [Complex.mem_slitPlane_iff]
    rcases hu.1.eq_or_lt with h1 | hgt
    · right
      simp [pieceSigmaLPlus_gamma, ← h1, pieceSigmaLPlus_a]
    · left
      rw [pieceSigmaLPlus_a] at hgt
      simp only [pieceSigmaLPlus_gamma, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im]
      linarith
  have hSLMinus_slit : ∀ s ∈ Set.Icc (pieceSigmaLMinus δ hδ1).a (pieceSigmaLMinus δ hδ1).b,
      -(pieceSigmaLMinus δ hδ1).γ s ∈ Complex.slitPlane := by
    intro s hs
    rw [Complex.mem_slitPlane_iff]
    rcases hs.2.eq_or_lt with h2 | hlt
    · right
      simp [pieceSigmaLMinus_gamma, h2, pieceSigmaLMinus_b]
    · left
      rw [pieceSigmaLMinus_b] at hlt
      simp only [pieceSigmaLMinus_gamma, Complex.neg_re, Complex.sub_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im]
      linarith
  simp only [contourIntegral_def, specialContour_pieces, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rw [hlog_piece_pos _ hAR_slit, hlog_piece_pos _ hSRPlus_slit, hlog_piece_neg _ hSLPlus_slit,
    hlog_piece_neg _ hAL_slit, hlog_piece_neg _ hSLMinus_slit, hlog_piece_pos _ hSRMinus_slit]
  have hcl := (specialContour δ hδ1).closed
  rw [specialContour_pieces] at hcl
  simp only [IsClosedChain_cons, IsChain_cons_cons, IsChain_singleton, List.getLastD,
    List.getLast_cons, List.getLast_singleton, ne_eq, reduceCtorEq, not_false_eq_true] at hcl
  rcases hcl with ⟨⟨h12, h23, h34, h45, h56, _⟩, h61⟩
  rw [h12, ← h34, h45, ← h61]
  have htop :
      (pieceSigmaRPlus δ hδ1).γ (pieceSigmaRPlus δ hδ1).b = ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    simp [pieceSigmaRPlus_b, pieceSigmaRPlus_gamma]
  have htop_neg : -(pieceSigmaLPlus δ hδ1).γ (pieceSigmaLPlus δ hδ1).a =
      -((1 / 2 : ℝ) : ℂ) * Complex.I := by
    simp [pieceSigmaLPlus_a, pieceSigmaLPlus_gamma]
  have hbot : (pieceSigmaRMinus δ hδ1).γ (pieceSigmaRMinus δ hδ1).a =
      -((1 / 2 : ℝ) : ℂ) * Complex.I := by
    simp [pieceSigmaRMinus_a, pieceSigmaRMinus_gamma]
  have hbot_neg : -(pieceSigmaLMinus δ hδ1).γ (pieceSigmaLMinus δ hδ1).b =
      ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    simp [pieceSigmaLMinus_b, pieceSigmaLMinus_gamma]
  rw [htop, htop_neg, hbot, hbot_neg]
  have hlog_diff : Complex.log (((1 / 2 : ℝ) : ℂ) * Complex.I) -
      Complex.log (-((1 / 2 : ℝ) : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
    have harg1 : Complex.arg (((1 / 2 : ℝ) : ℂ) * Complex.I) = Real.pi / 2 := by
      simpa using Complex.arg_real_mul Complex.I (by norm_num : (0 : ℝ) < 1 / 2)
    have harg2 : Complex.arg (-((1 / 2 : ℝ) : ℂ) * Complex.I) = -(Real.pi / 2) := by
      have heq : -((1 / 2 : ℝ) : ℂ) * Complex.I = ((1 / 2 : ℝ) : ℂ) * (-Complex.I) := by ring
      rw [heq]
      simpa using Complex.arg_real_mul (-Complex.I) (by norm_num : (0 : ℝ) < 1 / 2)
    have hnorm_eq : ‖((1 / 2 : ℝ) : ℂ) * Complex.I‖ = ‖-((1 / 2 : ℝ) : ℂ) * Complex.I‖ := by
      have heq : -((1 / 2 : ℝ) : ℂ) * Complex.I = -(((1 / 2 : ℝ) : ℂ) * Complex.I) := by ring
      rw [heq, norm_neg]
    rw [Complex.log, Complex.log, harg1, harg2, hnorm_eq]
    push_cast; ring
  linear_combination 2 * hlog_diff

/-- **Lemma 11 (`lem:jordan`)**: For every $\delta \in (0, 1/2]$, $\Gamma_\delta$ is a positively
oriented piecewise $C^1$ Jordan curve in $\mathbb{C} \setminus [-1, 1]$ enclosing $[-1, 1]$. -/
theorem specialContour_isPositivelyOrientedJordanEnclosingUnitSegment
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    IsPositivelyOrientedJordanEnclosingUnitSegment (specialContour δ hδ1) := by
  have hjordan := specialContour_isJordan hδ0 hδ1
  have hdisj := specialContour_disjoint_realUnitSegment hδ0 hδ1
  refine ⟨hjordan, hdisj, fun q hq ↦ ?_⟩
  let Γ := specialContour δ hδ1
  let I : ℝ → ℂ := fun u ↦ contourIntegral Γ (fun lam : ℂ ↦ 1 / (lam - (u : ℂ)))
  have hderiv_I : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt I (contourIntegral Γ (fun lam : ℂ ↦ 1 / (lam - (u : ℂ)) ^ 2)) u := by
    intro u hu
    have hpiece_deriv : ∀ p ∈ Γ.pieces,
        HasDerivAt (fun s : ℝ ↦ ∫ t in p.a..p.b, (1 / (p.γ t - (s : ℂ))) * p.γ' t)
          (∫ t in p.a..p.b, (1 / (p.γ t - (u : ℂ)) ^ 2) * p.γ' t) u := by
      intro p hp
      have hdist_cont : ContinuousOn (fun t : ℝ ↦ unitSegmentDist (p.γ t)) (Set.Icc p.a p.b) :=
        (Metric.continuous_infDist_pt realUnitSegment).comp_continuousOn p.continuousOn
      obtain ⟨t₀, ht₀, ht₀_min⟩ :=
        isCompact_Icc.exists_isMinOn ⟨p.a, left_mem_Icc.mpr p.hab⟩ hdist_cont
      set d_min : ℝ := unitSegmentDist (p.γ t₀)
      have hd_min : 0 < d_min :=
        unitSegmentDist_pos fun hmem ↦ Set.disjoint_left.mp hdisj ⟨p, hp, t₀, ht₀, rfl⟩ hmem
      obtain ⟨M_sp, hM_sp⟩ := isCompact_Icc.exists_bound_of_continuousOn p.contDeriv
      simp only [intervalIntegral.integral_of_le p.hab]
      let μp : Measure ℝ := volume.restrict (Set.Ioc p.a p.b)
      let F : ℝ → ℝ → ℂ := fun s t ↦ (1 / (p.γ t - (s : ℂ))) * p.γ' t
      let F' : ℝ → ℝ → ℂ := fun s t ↦ (1 / (p.γ t - (s : ℂ)) ^ 2) * p.γ' t
      have hF_meas : ∀ᶠ s in 𝓝 u, AEStronglyMeasurable (F s) μp := by
        refine Filter.Eventually.of_forall fun s ↦ ?_
        have h1 : AEStronglyMeasurable (fun t : ℝ ↦ p.γ t - (s : ℂ)) μp :=
          ((p.continuousOn.sub continuousOn_const).aestronglyMeasurable measurableSet_Icc).mono_set
            Ioc_subset_Icc_self
        exact (aestronglyMeasurable_const.mul h1.aemeasurable.inv.aestronglyMeasurable).mul
          ((p.contDeriv.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self)
      have hF_int : Integrable (F u) μp := by
        have hc : ContinuousOn (fun t : ℝ ↦ (1 / (p.γ t - (u : ℂ))) * p.γ' t) (Set.Icc p.a p.b) :=
          (continuousOn_const.div (p.continuousOn.sub continuousOn_const)
            fun t ht heq ↦ Set.disjoint_left.mp hdisj ⟨p, hp, t, ht, rfl⟩
              ⟨u, hu, (sub_eq_zero.mp heq).symm⟩).mul p.contDeriv
        exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have hF'_meas : AEStronglyMeasurable (F' u) μp := by
        have hc : ContinuousOn (fun t : ℝ ↦ (1 / (p.γ t - (u : ℂ)) ^ 2) * p.γ' t)
            (Set.Icc p.a p.b) :=
          (continuousOn_const.div ((p.continuousOn.sub continuousOn_const).pow 2)
            fun t ht heq ↦ Set.disjoint_left.mp hdisj ⟨p, hp, t, ht, rfl⟩
              ⟨u, hu, (sub_eq_zero.mp (sq_eq_zero_iff.mp heq)).symm⟩).mul p.contDeriv
        exact (hc.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self
      have hbound : ∀ᵐ t ∂μp, ∀ s ∈ Metric.ball u (d_min / 2),
          ‖F' s t‖ ≤ M_sp / (d_min / 2) ^ 2 := by
        refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht s hs ↦ ?_
        have ht_icc : t ∈ Set.Icc p.a p.b := Ioc_subset_Icc_self ht
        have hd_le : d_min ≤ unitSegmentDist (p.γ t) := ht₀_min ht_icc
        have hsp_le : ‖p.γ' t‖ ≤ M_sp := hM_sp t ht_icc
        have hu_dist : unitSegmentDist (p.γ t) ≤ ‖p.γ t - (u : ℂ)‖ :=
          unitSegmentDist_le_norm_sub hu
        have hs_dist : |s - u| < d_min / 2 := by simpa [Real.dist_eq] using hs
        have hsub_ge : d_min / 2 ≤ ‖p.γ t - (s : ℂ)‖ := by
          have htri : ‖p.γ t - (u : ℂ)‖ ≤ ‖p.γ t - (s : ℂ)‖ + ‖(s : ℂ) - (u : ℂ)‖ := by
            have : p.γ t - (u : ℂ) = (p.γ t - (s : ℂ)) + ((s : ℂ) - (u : ℂ)) := by ring
            rw [this]; exact norm_add_le _ _
          have hsu : ‖(s : ℂ) - (u : ℂ)‖ = |s - u| := by
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          linarith
        simp only [F', norm_mul, one_div, norm_inv, norm_pow]
        calc (‖p.γ t - (s : ℂ)‖ ^ 2)⁻¹ * ‖p.γ' t‖
            ≤ ((d_min / 2) ^ 2)⁻¹ * M_sp :=
              mul_le_mul (inv_anti₀ (by positivity)
                (pow_le_pow_left₀ (by positivity) hsub_ge 2)) hsp_le (norm_nonneg _) (by positivity)
          _ = M_sp / (d_min / 2) ^ 2 := by ring
      have hdiff_pt : ∀ᵐ t ∂μp, ∀ s ∈ Metric.ball u (d_min / 2),
          HasDerivAt (fun r : ℝ ↦ F r t) (F' s t) s := by
        refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht s hs ↦ ?_
        have ht_icc : t ∈ Set.Icc p.a p.b := Ioc_subset_Icc_self ht
        have hd_le : d_min ≤ unitSegmentDist (p.γ t) := ht₀_min ht_icc
        have hu_dist : unitSegmentDist (p.γ t) ≤ ‖p.γ t - (u : ℂ)‖ :=
          unitSegmentDist_le_norm_sub hu
        have hs_dist : |s - u| < d_min / 2 := by simpa [Real.dist_eq] using hs
        have hsub_ne : p.γ t - (s : ℂ) ≠ 0 := by
          intro h0
          have htri : ‖p.γ t - (u : ℂ)‖ ≤ ‖p.γ t - (s : ℂ)‖ + ‖(s : ℂ) - (u : ℂ)‖ := by
            have : p.γ t - (u : ℂ) = (p.γ t - (s : ℂ)) + ((s : ℂ) - (u : ℂ)) := by ring
            rw [this]; exact norm_add_le _ _
          have hsu : ‖(s : ℂ) - (u : ℂ)‖ = |s - u| := by
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          rw [h0, norm_zero, zero_add] at htri
          linarith
        have hd1 : HasDerivAt (fun r : ℝ ↦ p.γ t - (r : ℂ)) (-1 : ℂ) s := by
          simpa using (hasDerivAt_ofReal s).const_sub (p.γ t)
        have hd2 := (hd1.inv hsub_ne).mul_const (p.γ' t)
        convert hd2.congr_deriv ?_ using 1
        · ext r; simp [F, one_div]
        · simp only [F', one_div]; ring
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Metric.ball_mem_nhds u (half_pos hd_min))
        hF_meas hF_int hF'_meas hbound
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hdiff_pt).2
    have hsum_d : ∀ ps : List SmoothCurvePiece, (∀ p ∈ ps, p ∈ Γ.pieces) →
        HasDerivAt
          (fun s : ℝ ↦ (ps.map fun p ↦ ∫ t in p.a..p.b, (1 / (p.γ t - (s : ℂ))) * p.γ' t).sum)
          (ps.map fun p ↦ ∫ t in p.a..p.b, (1 / (p.γ t - (u : ℂ)) ^ 2) * p.γ' t).sum u := by
      intro ps hsub
      induction ps with
      | nil => simpa using hasDerivAt_const u (0 : ℂ)
      | cons p rest ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (hpiece_deriv p (hsub p (List.mem_cons_self ..))).add
          (ih fun r hr ↦ hsub r (List.mem_cons_of_mem _ hr))
    exact hsum_d Γ.pieces fun _ hp ↦ hp
  have hderiv_zero : ∀ u ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt I 0 u := by
    intro u hu
    have h0 : contourIntegral Γ (fun lam : ℂ ↦ 1 / (lam - (u : ℂ)) ^ 2) = 0 := by
      simp only [contourIntegral_def]
      have hpiece : (Γ.pieces.map fun p ↦ ∫ t in p.a..p.b, (1 / (p.γ t - (u : ℂ)) ^ 2) * p.γ' t) =
          (Γ.pieces.map fun p ↦ -(1 / (p.γ p.b - (u : ℂ))) - -(1 / (p.γ p.a - (u : ℂ)))) := by
        refine List.map_congr_left fun p hp ↦ ?_
        have hne : ∀ t ∈ Set.Icc p.a p.b, p.γ t - (u : ℂ) ≠ 0 := fun t ht heq ↦
          Set.disjoint_left.mp hdisj ⟨p, hp, t, ht, rfl⟩ ⟨u, hu, (sub_eq_zero.mp heq).symm⟩
        have hd : ∀ t ∈ Set.uIcc p.a p.b,
            HasDerivAt (fun s : ℝ ↦ -(1 / (p.γ s - (u : ℂ))))
              ((1 / (p.γ t - (u : ℂ)) ^ 2) * p.γ' t) t := by
          intro t ht
          rw [Set.uIcc_of_le p.hab] at ht
          have h1 := ((p.hasDeriv t ht).sub_const (u : ℂ)).inv (hne t ht)
          convert h1.neg using 1
          · ext s; simp [one_div]
          · simp only [one_div]; ring
        have hint : IntervalIntegrable (fun t : ℝ ↦ (1 / (p.γ t - (u : ℂ)) ^ 2) * p.γ' t)
            volume p.a p.b := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le p.hab]
          exact ((continuousOn_const.div ((p.continuousOn.sub continuousOn_const).pow 2)
            fun t ht heq ↦ hne t ht (sq_eq_zero_iff.mp heq)).mul p.contDeriv).integrableOn_Icc
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
      rw [hpiece]
      exact Γ.closed.sum_sub_eq_zero (fun z : ℂ ↦ -(1 / (z - (u : ℂ))))
    convert hderiv_I u hu using 1
    exact h0.symm
  have hconst : I q = I 0 :=
    (convex_Icc (-1 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun u hu ↦ (hderiv_zero u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [(hderiv_zero u hu).differentiableAt.fderivWithin
          (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) u hu),
          (hderiv_zero u hu).hasFDerivAt.fderiv]
        simp)
      hq ⟨by norm_num, by norm_num⟩
  have hI0 : I 0 = 2 * (Real.pi : ℂ) * Complex.I := by
    simpa [I, Γ] using specialContour_winding_zero hδ0 hδ1
  rw [show contourIntegral Γ (fun lam : ℂ ↦ 1 / (lam - (q : ℂ))) = I q from rfl, hconst, hI0]
  have h2pi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact inv_mul_cancel₀ h2pi

/-! ### 3. Lemma 12 (`lem:angular`): Angular and Lipschitz Bounds on $\Gamma_\delta$ -/

private lemma visualAngle_sigmaRPlus_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {s : ℝ} (hs : s ∈ Set.Icc (sDelta δ) 1) :
    visualAngle (((pieceSigmaRPlus δ hδ1).γ s)) ≤ Real.pi - phi0 := by
  let lam : ℂ := (pieceSigmaRPlus δ hδ1).γ s
  have hp_mem : pieceSigmaRPlus δ hδ1 ∈ (specialContour δ hδ1).pieces := by
    rw [specialContour_pieces]
    simp
  have hlam_not : lam ∉ realUnitSegment := fun hmem ↦
    Set.disjoint_left.mp (specialContour_disjoint_realUnitSegment hδ0 hδ1)
      ⟨pieceSigmaRPlus δ hδ1, hp_mem, s, hs, rfl⟩ hmem
  have him : 0 ≤ lam.im := by
    simp only [lam, pieceSigmaRPlus_gamma, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
    linarith [hs.1, sDelta_pos hδ0]
  obtain ⟨hangle, _, harg2⟩ := visualAngle_eq_arg_sub_arg hlam_not him
  have harg1_eq : Complex.arg (lam - 1) = Real.pi - phi0 := by
    have hs_pos : 0 < s := lt_of_lt_of_le (sDelta_pos hδ0) hs.1
    have hscale : (s * (Real.sqrt 5 / 2) : ℝ) > 0 := by positivity
    have hvec : lam - 1 =
        ((s * (Real.sqrt 5 / 2) : ℝ) : ℂ) *
          Complex.exp (((Real.pi - phi0 : ℝ) : ℂ) * Complex.I) := by
      rw [exp_pi_sub_phi0]
      simp only [lam, pieceSigmaRPlus_gamma]
      have hsq5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      push_cast
      field_simp [hsq5]
      ring
    rw [hvec, Complex.arg_real_mul _ hscale, Complex.arg_exp_mul_I,
      (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith [phi0_lt_pi_div_four, Real.pi_pos],
        by linarith [phi0_pos, Real.pi_pos]⟩]
  linarith [hangle, harg1_eq, harg2.1]

private lemma visualAngle_arcR_upper_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (Real.pi - phi0)) :
    visualAngle ((pieceAR δ).γ t) ≤ Real.pi - phi0 := by
  let lam : ℂ := (pieceAR δ).γ t
  have hp_mem : pieceAR δ ∈ (specialContour δ hδ1).pieces := by
    rw [specialContour_pieces]
    simp
  have ht_piece : t ∈ Set.Icc (pieceAR δ).a (pieceAR δ).b := by
    simp only [pieceAR_a, pieceAR_b, Set.mem_Icc]
    exact ⟨by linarith [ht.1, ht.2], ht.2⟩
  have hlam_not : lam ∉ realUnitSegment := fun hmem ↦
    Set.disjoint_left.mp (specialContour_disjoint_realUnitSegment hδ0 hδ1)
      ⟨pieceAR δ, hp_mem, t, ht_piece, rfl⟩ hmem
  have him : 0 ≤ lam.im := by
    simp only [lam, pieceAR_gamma, Complex.add_im, Complex.one_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
      zero_mul, add_zero, zero_add]
    exact mul_nonneg hδ0.le
      (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, phi0_pos]))
  obtain ⟨hangle, _, harg2⟩ := visualAngle_eq_arg_sub_arg hlam_not him
  have harg1_eq : Complex.arg (lam - 1) = t := by
    have hvec : lam - 1 = (δ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
      simp [lam, pieceAR_gamma]
    rw [hvec, Complex.arg_real_mul _ hδ0, Complex.arg_exp_mul_I,
      (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith [ht.1, Real.pi_pos],
        by linarith [ht.2, phi0_pos, Real.pi_pos]⟩]
  linarith [hangle, harg1_eq, harg2.1, ht.2]

private lemma visualAngle_sigmaLPlus_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {t : ℝ} (ht : t ∈ Set.Icc (pieceSigmaLPlus δ hδ1).a (pieceSigmaLPlus δ hδ1).b) :
    visualAngle ((pieceSigmaLPlus δ hδ1).γ t) ≤ Real.pi - phi0 := by
  have ht_bounds : -1 ≤ t ∧ t ≤ -sDelta δ := by
    simpa only [pieceSigmaLPlus_a, pieceSigmaLPlus_b, Set.mem_Icc] using ht
  have hneg_conj : -starRingEnd ℂ ((pieceSigmaLPlus δ hδ1).γ t) =
      (pieceSigmaRPlus δ hδ1).γ (-t) := by
    rw [pieceSigmaLPlus_gamma, pieceSigmaRPlus_gamma]
    apply Complex.ext
    · simp; ring
    · simp
  rw [← visualAngle_neg_conj, hneg_conj]
  exact visualAngle_sigmaRPlus_le hδ0 hδ1 ⟨by linarith [ht_bounds.2], by linarith [ht_bounds.1]⟩

private lemma visualAngle_arcL_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {t : ℝ} (ht : t ∈ Set.Icc phi0 (2 * Real.pi - phi0)) :
    visualAngle ((pieceAL δ).γ t) ≤ Real.pi - phi0 := by
  rcases le_total t Real.pi with htpi | htpi
  · have hneg_conj : -starRingEnd ℂ ((pieceAL δ).γ t) = (pieceAR δ).γ (Real.pi - t) := by
      have hexp : Complex.exp (((Real.pi - t : ℝ) : ℂ) * Complex.I) =
          -Complex.exp (-(t : ℂ) * Complex.I) := by
        have h1 : (((Real.pi - t : ℝ) : ℂ) * Complex.I) =
            (Real.pi : ℂ) * Complex.I + (-(t : ℂ) * Complex.I) := by push_cast; ring
        rw [h1, Complex.exp_add, Complex.exp_pi_mul_I]
        simp
      simp only [pieceAL_gamma, pieceAR_gamma, map_add, map_neg, map_one, map_mul,
        Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, mul_neg]
      rw [hexp]
      ring_nf
    rw [← visualAngle_neg_conj, hneg_conj]
    exact visualAngle_arcR_upper_le hδ0 hδ1 ⟨by linarith, by linarith [ht.1]⟩
  · have hneg : -((pieceAL δ).γ t) = (pieceAR δ).γ (t - Real.pi) := by
      have hexp : Complex.exp (((t - Real.pi : ℝ) : ℂ) * Complex.I) =
          -Complex.exp ((t : ℂ) * Complex.I) := by
        have h1 : (((t - Real.pi : ℝ) : ℂ) * Complex.I) =
            -((Real.pi : ℂ) * Complex.I) + (t : ℂ) * Complex.I := by push_cast; ring
        rw [h1, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
        simp
      simp only [pieceAL_gamma, pieceAR_gamma]
      rw [hexp]
      ring
    have hsym : visualAngle ((pieceAL δ).γ t) = visualAngle (-((pieceAL δ).γ t)) := by
      have h1 : -((pieceAL δ).γ t) = -starRingEnd ℂ (starRingEnd ℂ ((pieceAL δ).γ t)) := by
        simp
      rw [h1, visualAngle_neg_conj, visualAngle_conj]
    rw [hsym, hneg]
    exact visualAngle_arcR_upper_le hδ0 hδ1 ⟨by linarith [htpi], by linarith [ht.2]⟩

private lemma visualAngle_sigmaLMinus_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {t : ℝ} (ht : t ∈ Set.Icc (pieceSigmaLMinus δ hδ1).a (pieceSigmaLMinus δ hδ1).b) :
    visualAngle ((pieceSigmaLMinus δ hδ1).γ t) ≤ Real.pi - phi0 := by
  have ht_bounds : sDelta δ ≤ t ∧ t ≤ 1 := by
    simpa only [pieceSigmaLMinus_a, pieceSigmaLMinus_b, Set.mem_Icc] using ht
  have hneg : -((pieceSigmaLMinus δ hδ1).γ t) = (pieceSigmaRPlus δ hδ1).γ t := by
    rw [pieceSigmaLMinus_gamma, pieceSigmaRPlus_gamma]
    apply Complex.ext
    · simp; ring
    · simp
  have hsym : visualAngle ((pieceSigmaLMinus δ hδ1).γ t) =
      visualAngle (-((pieceSigmaLMinus δ hδ1).γ t)) := by
    have h1 : -((pieceSigmaLMinus δ hδ1).γ t) =
        -starRingEnd ℂ (starRingEnd ℂ ((pieceSigmaLMinus δ hδ1).γ t)) := by simp
    rw [h1, visualAngle_neg_conj, visualAngle_conj]
  rw [hsym, hneg]
  exact visualAngle_sigmaRPlus_le hδ0 hδ1 ht_bounds

private lemma visualAngle_sigmaRMinus_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {t : ℝ} (ht : t ∈ Set.Icc (pieceSigmaRMinus δ hδ1).a (pieceSigmaRMinus δ hδ1).b) :
    visualAngle ((pieceSigmaRMinus δ hδ1).γ t) ≤ Real.pi - phi0 := by
  have ht_bounds : -1 ≤ t ∧ t ≤ -sDelta δ := by
    simpa only [pieceSigmaRMinus_a, pieceSigmaRMinus_b, Set.mem_Icc] using ht
  have hconj : starRingEnd ℂ ((pieceSigmaRMinus δ hδ1).γ t) =
      (pieceSigmaRPlus δ hδ1).γ (-t) := by
    rw [pieceSigmaRMinus_gamma, pieceSigmaRPlus_gamma]
    apply Complex.ext
    · simp
    · simp
  rw [← visualAngle_conj, hconj]
  exact visualAngle_sigmaRPlus_le hδ0 hδ1 ⟨by linarith [ht_bounds.2], by linarith [ht_bounds.1]⟩

private lemma visualAngle_arcR_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {t : ℝ} (ht : t ∈ Set.Icc (-(Real.pi - phi0)) (Real.pi - phi0)) :
    visualAngle ((pieceAR δ).γ t) ≤ Real.pi - phi0 := by
  rcases le_total 0 t with ht0 | ht0
  · exact visualAngle_arcR_upper_le hδ0 hδ1 ⟨ht0, ht.2⟩
  · have hconj : starRingEnd ℂ ((pieceAR δ).γ t) = (pieceAR δ).γ (-t) := by
      simp only [pieceAR_gamma, map_add, map_one, map_mul, Complex.conj_ofReal,
        ← Complex.exp_conj, Complex.conj_I, Complex.ofReal_neg, neg_mul, mul_neg]
    rw [← visualAngle_conj, hconj]
    exact visualAngle_arcR_upper_le hδ0 hδ1 ⟨by linarith, by linarith [ht.1]⟩

/-- **Lemma 12 (`lem:angular`)**: For every $\delta \in (0, 1/2]$ and every
$\lambda \in \Gamma_\delta$, $\omega(\lambda) \le \pi - \varphi_0$ and
$M(\lambda) \le M_0 = 2 + \sqrt{5}$. -/
theorem visualAngle_le_of_mem_specialContour {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {lam : ℂ} (hlam : lam ∈ (specialContour δ hδ1).carrier) :
    visualAngle lam ≤ Real.pi - phi0 := by
  rcases hlam with ⟨p, hp, t, ht, rfl⟩
  rw [specialContour_pieces] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact visualAngle_arcR_le hδ0 hδ1 ht
  · exact visualAngle_sigmaRPlus_le hδ0 hδ1 ht
  · exact visualAngle_sigmaLPlus_le hδ0 hδ1 ht
  · exact visualAngle_arcL_le hδ0 hδ1 ht
  · exact visualAngle_sigmaLMinus_le hδ0 hδ1 ht
  · exact visualAngle_sigmaRMinus_le hδ0 hδ1 ht

theorem graphLipBound_le_M0_of_mem_specialContour {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {lam : ℂ} (hlam : lam ∈ (specialContour δ hδ1).carrier) :
    graphLipBound lam ≤ M0 := by
  have hω := visualAngle_le_of_mem_specialContour hδ0 hδ1 hlam
  rw [graphLipBound_def, ← tan_pi_sub_phi0_div_two]
  rcases hω.eq_or_lt with heq | hlt
  · rw [heq]
  · exact (Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two
      (by linarith [visualAngle_nonneg lam]) (by linarith [phi0_pos]) (by linarith)).le

end Papers.arxiv_2610_20489
