module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matvei Fedin, Kirill Gubarev, Andrey
   Morozov, "Limits of the inverse scattering problem", arXiv:2608.13105 (v1),
   https://arxiv.org/abs/2608.13105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13105.Perturbation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Second-Order Perturbative Expansion of $\mathbf{J}_v(L)$ (§3.2)

This module completes the core second-order expansion theorem of Section 3.2 of
`arXiv:2608.13105v1` (`Tomography.tex:480–575`):
- Internal coefficient matching (exposed via `pert_Jv_expansion`) identifying `(y₁, T₀, T₁, y₂, T₂)`
  uniquely with `(pertY1, pertZeroOrderTime, pertT1, pertY2, pertT2)`.
- Main theorem `pert_Jv_expansion`: $\mathbf{J}_v(L) = \mathbf{J}_\infty(L) +
  \epsilon \mathbf{Q}[\mathbf{F}](L) + \epsilon^2 \mathbf{P}[\mathbf{F}](L) + O(\epsilon^3)$.
- Non-vacuity witness `exists_pert_Jv_expansion_witness` for a nonzero constant normal force.
-/

public section

namespace Papers.arxiv_2608_13105

open InnerProductSpace MeasureTheory Filter Topology

section SecondOrderExpansion

private lemma norm_add3_le {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  linarith [norm_add_le (a + b) c, norm_add_le a b]

private lemma abs_add3_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  linarith [abs_add_le (a + b) c, abs_add_le a b]

private lemma abs_add4_le (a b c d : ℝ) :
    |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]

private lemma pert_remS_bound
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x₀ y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {x : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    {T : ℝ → ℝ} {m ε₀ C_x C_T T₀ T₁ T₂ R M₀ M₁ M₂ B_y1 B_y2 : ℝ}
    (hm : 0 < m) (hF : ContDiff ℝ 3 F)
    (hx_exp : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ χ ∈ Set.Icc (0 : ℝ) 1,
      ‖x ε χ - (x₀ χ + ε • y₁ χ + ε ^ 2 • y₂ χ)‖ ≤ C_x * ε ^ 3)
    (hT_exp : ∀ ε ∈ Set.Ioo 0 ε₀,
      |T ε - Real.sqrt ε * (T₀ + ε * T₁ + ε ^ 2 * T₂)| ≤ C_T * ε ^ (7 / 2 : ℝ))
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hBy1_0 : 0 ≤ B_y1) (hBy2_0 : 0 ≤ B_y2) (hCx : 0 ≤ C_x) (hCT : 0 ≤ C_T)
    (hy_bd : ∀ χ ∈ Set.Icc (0 : ℝ) 1, ‖y₁ χ‖ ≤ B_y1 ∧ ‖y₂ χ‖ ≤ B_y2)
    (hx0_R : ∀ χ ∈ Set.Icc (0 : ℝ) 1, x₀ χ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)
    (hx_bd : ∀ ε ∈ Set.Ioo 0 (min ε₀ 1), ∀ χ ∈ Set.Icc (0 : ℝ) 1,
      ‖x ε χ - x₀ χ‖ ≤ (B_y1 + B_y2 + C_x) * ε ∧
      x ε χ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)
    (hz_bd : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      ‖F z‖ ≤ M₀ ∧ ‖fderiv ℝ F z‖ ≤ M₁ ∧ ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M₂) :
    let K_h : ℝ := B_y1 + B_y2 + C_x
    let B_remF : ℝ := M₂ * K_h ^ 2 + M₁ * (B_y2 + C_x)
    let B_T2 : ℝ := m⁻¹ * (|T₁ ^ 2 + 2 * T₀ * T₂| + 2 * |T₀| * C_T + 2 * |T₁ * T₂| +
      T₂ ^ 2 + 2 * |T₁| * C_T + 2 * |T₂| * C_T + C_T ^ 2)
    let K_S : ℝ := |T₀ ^ 2 * m⁻¹| * B_remF + |2 * T₀ * T₁ * m⁻¹| * (M₂ * K_h ^ 2 + M₁ * K_h) +
      B_T2 * M₀
    ∀ ε ∈ Set.Ioo 0 (min ε₀ 1), ∀ η ∈ Set.Icc (0 : ℝ) 1,
      ‖(T ε ^ 2 * m⁻¹) • F (x ε η) -
        (ε • ((T₀ ^ 2 * m⁻¹) • F (x₀ η)) +
          ε ^ 2 • ((T₀ ^ 2 * m⁻¹) • fderiv ℝ F (x₀ η) (y₁ η) +
            (2 * T₀ * T₁ * m⁻¹) • F (x₀ η)))‖ ≤ K_S * ε ^ 3 := by
  intro K_h B_remF B_T2 K_S ε hε η hη
  have hKh0 : 0 ≤ K_h := by dsimp [K_h]; positivity
  have hε1 : ε < 1 := hε.2.trans_le (min_le_right _ _)
  have hε' : ε ∈ Set.Ioo 0 ε₀ := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hε2_e : ε ^ 2 ≤ ε := by nlinarith [hε.1]
  have hε3_2 : ε ^ 3 ≤ ε ^ 2 := by nlinarith [hε.1, sq_nonneg ε]
  have hε2_1 : ε ^ 2 ≤ 1 := by nlinarith [hε.1]
  have hε3_1 : ε ^ 3 ≤ 1 := by nlinarith [hε.1, hε2_1]
  have hx_diff := (hx_bd ε hε η hη).1; have hx_R := (hx_bd ε hε η hη).2
  have hx0_R' := hx0_R η hη
  let rx := (ε ^ 3)⁻¹ • (x ε η - (x₀ η + ε • y₁ η + ε ^ 2 • y₂ η))
  have hrx_eq : x ε η = x₀ η + ε • y₁ η + ε ^ 2 • y₂ η + ε ^ 3 • rx := by
    simp only [rx, smul_inv_smul₀ (pow_pos hε.1 3).ne']; module
  have hrx_bd : ‖rx‖ ≤ C_x := by
    simp only [rx, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (pow_pos hε.1 3)]
    exact (mul_le_mul_of_nonneg_left (hx_exp ε hε' η hη)
      (inv_nonneg.mpr (pow_pos hε.1 3).le)).trans_eq (by field_simp [hε.1.ne'])
  have hxtay_b : ‖F (x ε η) - F (x₀ η) - fderiv ℝ F (x₀ η) (x ε η - x₀ η)‖ ≤
      M₂ * K_h ^ 2 * ε ^ 2 := by
    have hx1_R : x₀ η + (x ε η - x₀ η) ∈ Metric.closedBall 0 R := by
      rw [show x₀ η + (x ε η - x₀ η) = x ε η by module]; exact hx_R
    have hb := taylor_order2_bound (hF.of_le (by norm_num)) (fun z hz ↦ (hz_bd z hz).2.2)
      hx0_R' hx1_R
    rw [show x₀ η + (x ε η - x₀ η) = x ε η by module] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hx_diff 2) hM₂).trans_eq (by ring))
  have hremF_bd : ‖F (x ε η) - F (x₀ η) - ε • fderiv ℝ F (x₀ η) (y₁ η)‖ ≤ B_remF * ε ^ 2 := by
    have hDF_sp : fderiv ℝ F (x₀ η) (x ε η - x₀ η) - ε • fderiv ℝ F (x₀ η) (y₁ η) =
        fderiv ℝ F (x₀ η) (ε ^ 2 • y₂ η + ε ^ 3 • rx) := by
      rw [show x ε η - x₀ η = ε • y₁ η + (ε ^ 2 • y₂ η + ε ^ 3 • rx) by rw [hrx_eq]; module,
        ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul]; module
    have hsum_bd : ‖ε ^ 2 • y₂ η + ε ^ 3 • rx‖ ≤ (B_y2 + C_x) * ε ^ 2 := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε),
        abs_of_pos (pow_pos hε.1 3)]
      have hb_y2 := mul_le_mul_of_nonneg_left (hy_bd η hη).2 (sq_nonneg ε)
      have hb_rx := (mul_le_mul_of_nonneg_left hrx_bd (pow_pos hε.1 3).le).trans
        (mul_le_mul_of_nonneg_right hε3_2 hCx)
      linarith
    have h2 : ‖fderiv ℝ F (x₀ η) (ε ^ 2 • y₂ η + ε ^ 3 • rx)‖ ≤
        M₁ * (B_y2 + C_x) * ε ^ 2 :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul (hz_bd _ hx0_R').2.1 hsum_bd (norm_nonneg _) hM₁).trans_eq (by ring))
    rw [show F (x ε η) - F (x₀ η) - ε • fderiv ℝ F (x₀ η) (y₁ η) =
        (F (x ε η) - F (x₀ η) - fderiv ℝ F (x₀ η) (x ε η - x₀ η)) +
          (fderiv ℝ F (x₀ η) (x ε η - x₀ η) - ε • fderiv ℝ F (x₀ η) (y₁ η)) by module, hDF_sp]
    exact (norm_add_le _ _).trans ((add_le_add hxtay_b h2).trans_eq (by dsimp [B_remF]; ring))
  have hFdiff_bd : ‖F (x ε η) - F (x₀ η)‖ ≤ (M₂ * K_h ^ 2 + M₁ * K_h) * ε := by
    rw [show F (x ε η) - F (x₀ η) =
        (F (x ε η) - F (x₀ η) - fderiv ℝ F (x₀ η) (x ε η - x₀ η)) +
          fderiv ℝ F (x₀ η) (x ε η - x₀ η) by module]
    have h1 : M₂ * K_h ^ 2 * ε ^ 2 ≤ M₂ * K_h ^ 2 * ε :=
      mul_le_mul_of_nonneg_left hε2_e (mul_nonneg hM₂ (sq_nonneg K_h))
    have h2 : ‖fderiv ℝ F (x₀ η) (x ε η - x₀ η)‖ ≤ M₁ * K_h * ε :=
      (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul (hz_bd _ hx0_R').2.1 hx_diff
        (norm_nonneg _) hM₁).trans_eq (by ring))
    exact (norm_add_le _ _).trans ((add_le_add (hxtay_b.trans h1) h2).trans_eq (by ring))
  let rT := (T ε / Real.sqrt ε - (T₀ + ε * T₁ + ε ^ 2 * T₂)) / ε ^ 3
  obtain ⟨hrT_eq, hrT_abs⟩ := rT_split hε.1 (hT_exp ε hε')
  let rT2 := m⁻¹ * ((T₁ ^ 2 + 2 * T₀ * T₂) + ε * (2 * T₀ * rT + 2 * T₁ * T₂ +
    ε * (T₂ ^ 2 + 2 * T₁ * rT) + 2 * ε ^ 2 * T₂ * rT + ε ^ 3 * rT ^ 2))
  have hT2_eq : T ε ^ 2 * m⁻¹ = ε * (T₀ ^ 2 * m⁻¹) + ε ^ 2 * (2 * T₀ * T₁ * m⁻¹) +
      ε ^ 3 * rT2 := by rw [hrT_eq, time_sq_expansion hε.1.le]; dsimp [rT2]; ring
  have hsq_ct : rT ^ 2 ≤ C_T ^ 2 := sq_le_sq' (abs_le.mp hrT_abs).1 (abs_le.mp hrT_abs).2
  have hrT2_bd : |rT2| ≤ B_T2 := by
    have h1 : |2 * T₀ * rT| ≤ 2 * |T₀| * C_T := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left hrT_abs (by positivity)
    have h2 : |2 * T₁ * T₂| = 2 * |T₁ * T₂| := by
      rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h3 : |ε * (T₂ ^ 2 + 2 * T₁ * rT)| ≤ T₂ ^ 2 + 2 * |T₁| * C_T := by
      rw [abs_mul, abs_of_pos hε.1]
      refine (mul_le_of_le_one_left (abs_nonneg _) hε1.le).trans ((abs_add_le _ _).trans ?_)
      rw [abs_of_nonneg (sq_nonneg T₂), abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hrT_abs (by positivity))
    have h4 : |2 * ε ^ 2 * T₂ * rT| ≤ 2 * |T₂| * C_T := by
      rw [show 2 * ε ^ 2 * T₂ * rT = ε ^ 2 * (2 * T₂ * rT) by ring, abs_mul,
        abs_of_nonneg (sq_nonneg ε)]
      refine (mul_le_of_le_one_left (abs_nonneg _) hε2_1).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left hrT_abs (by positivity)
    have h5 : |ε ^ 3 * rT ^ 2| ≤ C_T ^ 2 := by
      rw [abs_mul, abs_of_pos (pow_pos hε.1 3), abs_of_nonneg (sq_nonneg rT)]
      exact (mul_le_of_le_one_left (sq_nonneg rT) hε3_1).trans hsq_ct
    have htr : |2 * T₀ * rT + 2 * T₁ * T₂ + ε * (T₂ ^ 2 + 2 * T₁ * rT) +
        2 * ε ^ 2 * T₂ * rT + ε ^ 3 * rT ^ 2| ≤
        2 * |T₀| * C_T + 2 * |T₁ * T₂| + T₂ ^ 2 + 2 * |T₁| * C_T + 2 * |T₂| * C_T + C_T ^ 2 := by
      have ha5 := abs_add_le (2 * T₀ * rT + 2 * T₁ * T₂ + ε * (T₂ ^ 2 + 2 * T₁ * rT) +
        2 * ε ^ 2 * T₂ * rT) (ε ^ 3 * rT ^ 2)
      have ha4 := abs_add4_le (2 * T₀ * rT) (2 * T₁ * T₂) (ε * (T₂ ^ 2 + 2 * T₁ * rT))
        (2 * ε ^ 2 * T₂ * rT)
      linarith
    have hε_tr : ε * |2 * T₀ * rT + 2 * T₁ * T₂ + ε * (T₂ ^ 2 + 2 * T₁ * rT) +
        2 * ε ^ 2 * T₂ * rT + ε ^ 3 * rT ^ 2| ≤
        2 * |T₀| * C_T + 2 * |T₁ * T₂| + T₂ ^ 2 + 2 * |T₁| * C_T + 2 * |T₂| * C_T + C_T ^ 2 :=
      (mul_le_mul_of_nonneg_left htr hε.1.le).trans (mul_le_of_le_one_left (by positivity) hε1.le)
    dsimp [rT2]; rw [abs_mul, abs_of_pos (inv_pos.mpr hm)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (inv_pos.mpr hm).le
    rw [abs_mul, abs_of_pos hε.1]
    exact (add_le_add le_rfl hε_tr).trans_eq (by ring)
  rw [show (T ε ^ 2 * m⁻¹) • F (x ε η) -
      (ε • ((T₀ ^ 2 * m⁻¹) • F (x₀ η)) +
        ε ^ 2 • ((T₀ ^ 2 * m⁻¹) • fderiv ℝ F (x₀ η) (y₁ η) + (2 * T₀ * T₁ * m⁻¹) • F (x₀ η))) =
      ε • ((T₀ ^ 2 * m⁻¹) • (F (x ε η) - F (x₀ η) - ε • fderiv ℝ F (x₀ η) (y₁ η))) +
      ε ^ 2 • ((2 * T₀ * T₁ * m⁻¹) • (F (x ε η) - F (x₀ η))) +
      ε ^ 3 • (rT2 • F (x ε η)) by rw [hT2_eq]; module]
  refine (norm_add3_le _ _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hε.1, abs_of_nonneg (sq_nonneg ε),
    abs_of_pos (pow_pos hε.1 3)]
  have hb1 : ε * (|T₀ ^ 2 * m⁻¹| * ‖F (x ε η) - F (x₀ η) - ε • fderiv ℝ F (x₀ η) (y₁ η)‖) ≤
      ε * (|T₀ ^ 2 * m⁻¹| * (B_remF * ε ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hremF_bd (abs_nonneg _)) hε.1.le
  have hb2 : ε ^ 2 * (|2 * T₀ * T₁ * m⁻¹| * ‖F (x ε η) - F (x₀ η)‖) ≤
      ε ^ 2 * (|2 * T₀ * T₁ * m⁻¹| * ((M₂ * K_h ^ 2 + M₁ * K_h) * ε)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFdiff_bd (abs_nonneg _)) (sq_nonneg ε)
  have hb3 : ε ^ 3 * (|rT2| * ‖F (x ε η)‖) ≤ ε ^ 3 * (B_T2 * M₀) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hrT2_bd (hz_bd _ hx_R).1 (norm_nonneg _)
      (by dsimp [B_T2]; positivity)) (pow_pos hε.1 3).le
  exact (add_le_add (add_le_add hb1 hb2) hb3).trans_eq (by dsimp [K_S]; ring)

private lemma pert_green_bvp
    {x_in τ : EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    {S : ℝ → EuclideanSpace ℝ (Fin 2)} {S₁s S₂s : ℝ → EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ε : ℝ}
    (hS_c : ContinuousOn S (Set.Icc 0 1))
    (hS1_cont : ContinuousOn S₁s (Set.Icc 0 1))
    (hS2_cont : ContinuousOn S₂s (Set.Icc 0 1))
    (hx_bdy : x 0 = x_in ∧ x 1 = x_in + L • τ)
    (hx_ode : ∀ χ ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ x χ ∧ HasDerivAt (deriv x) (S χ) χ) :
    let x₀ := unperturbedChord x_in τ L
    let remS : ℝ → EuclideanSpace ℝ (Fin 2) := fun η ↦ S η - (ε • S₁s η + ε ^ 2 • S₂s η)
    (∀ χ ∈ Set.Icc (0 : ℝ) 1, x χ = x₀ χ + (ε • pinnedGreenOp S₁s χ +
      ε ^ 2 • pinnedGreenOp S₂s χ + pinnedGreenOp remS χ)) ∧
    deriv x 0 = L • τ + (ε • pinnedGreenOpDerivZero S₁s +
      ε ^ 2 • pinnedGreenOpDerivZero S₂s + pinnedGreenOpDerivZero remS) := by
  intro x₀ remS
  have h12_c : ContinuousOn (fun η ↦ ε • S₁s η + ε ^ 2 • S₂s η) (Set.Icc 0 1) :=
    (hS1_cont.const_smul ε).add (hS2_cont.const_smul (ε ^ 2))
  have hrem_c : ContinuousOn remS (Set.Icc 0 1) := hS_c.sub h12_c
  have hS_eq : S = fun η ↦ (ε • S₁s η + ε ^ 2 • S₂s η) + remS η :=
    funext fun η ↦ (add_sub_cancel _ _).symm
  have hrep := ode_bvp_repr hS_c (fun χ hχ ↦ (hx_ode χ hχ).1) (fun χ hχ ↦ (hx_ode χ hχ).2)
  have hdiff_b : x 1 - x 0 = L • τ := by rw [hx_bdy.1, hx_bdy.2, add_sub_cancel_left]
  refine ⟨fun χ hχ ↦ ?_, ?_⟩
  · rw [hrep.1 χ hχ, hdiff_b, hx_bdy.1, hS_eq, pinnedGreenOp_add_on h12_c hrem_c hχ,
      pinnedGreenOp_add_on (S₁ := fun η ↦ ε • S₁s η) (S₂ := fun η ↦ ε ^ 2 • S₂s η)
        (hS1_cont.const_smul ε) (hS2_cont.const_smul (ε ^ 2)) hχ,
      pinnedGreenOp_smul, pinnedGreenOp_smul]
    simp only [x₀, unperturbedChord_apply, mul_comm L χ, smul_smul]
  · rw [hrep.2, hdiff_b, hS_eq, pinnedGreenOpDerivZero_add_on h12_c hrem_c,
      pinnedGreenOpDerivZero_add_on (S₁ := fun η ↦ ε • S₁s η) (S₂ := fun η ↦ ε ^ 2 • S₂s η)
        (hS1_cont.const_smul ε) (hS2_cont.const_smul (ε ^ 2)),
      pinnedGreenOpDerivZero_smul, pinnedGreenOpDerivZero_smul]

private lemma pert_green_match
    {x_in τ : EuclideanSpace ℝ (Fin 2)} {L ε₀ C_x K_S : ℝ}
    {x S : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {y₁ y₂ S₁s S₂s : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hε₀ : 0 < ε₀)
    (hS_c : ∀ ε ∈ Set.Ioo 0 ε₀, ContinuousOn (S ε) (Set.Icc 0 1))
    (hS1_cont : ContinuousOn S₁s (Set.Icc 0 1))
    (hS2_cont : ContinuousOn S₂s (Set.Icc 0 1))
    (hx_bdy : ∀ ε ∈ Set.Ioo 0 ε₀, x ε 0 = x_in ∧ x ε 1 = x_in + L • τ)
    (hx_ode : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ χ ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (x ε) χ ∧ HasDerivAt (deriv (x ε)) (S ε χ) χ)
    (hx_exp : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ χ ∈ Set.Icc (0 : ℝ) 1,
      ‖x ε χ - (unperturbedChord x_in τ L χ + ε • y₁ χ + ε ^ 2 • y₂ χ)‖ ≤ C_x * ε ^ 3)
    (hCx : 0 ≤ C_x)
    (hremS_bd : ∀ ε ∈ Set.Ioo 0 (min ε₀ 1), ∀ η ∈ Set.Icc (0 : ℝ) 1,
      ‖S ε η - (ε • S₁s η + ε ^ 2 • S₂s η)‖ ≤ K_S * ε ^ 3) :
    (∀ χ ∈ Set.Icc (0 : ℝ) 1, y₁ χ = pinnedGreenOp S₁s χ) ∧
      (∀ χ ∈ Set.Icc (0 : ℝ) 1, y₂ χ = pinnedGreenOp S₂s χ) ∧
      ∃ rx0 : ℝ → EuclideanSpace ℝ (Fin 2),
        (∀ ε ∈ Set.Ioo 0 (min ε₀ 1), ‖rx0 ε‖ ≤ K_S) ∧
        (∀ ε ∈ Set.Ioo 0 (min ε₀ 1),
          deriv (x ε) 0 = L • τ + ε • pinnedGreenOpDerivZero S₁s +
            ε ^ 2 • pinnedGreenOpDerivZero S₂s + ε ^ 3 • rx0 ε) := by
  let x₀ := unperturbedChord x_in τ L
  let ε_b := min ε₀ 1
  have hε_b : 0 < ε_b := lt_min hε₀ zero_lt_one
  let rx_fn : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun ε χ ↦
    (ε ^ 3)⁻¹ • (x ε χ - (x₀ χ + ε • y₁ χ + ε ^ 2 • y₂ χ))
  have hrx_eq : ∀ ε : ℝ, 0 < ε → ∀ χ : ℝ,
      x ε χ = x₀ χ + ε • y₁ χ + ε ^ 2 • y₂ χ + ε ^ 3 • rx_fn ε χ := fun ε hε χ ↦ by
    simp only [rx_fn, smul_inv_smul₀ (pow_pos hε 3).ne']
    exact (add_sub_cancel _ _).symm
  have hrx_bd : ∀ ε ∈ Set.Ioo 0 ε_b, ∀ χ ∈ Set.Icc (0 : ℝ) 1, ‖rx_fn ε χ‖ ≤ C_x :=
    fun ε hε χ hχ ↦ by
      simp only [rx_fn, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (pow_pos hε.1 3)]
      exact (mul_le_mul_of_nonneg_left (hx_exp ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ χ hχ)
        (inv_nonneg.mpr (pow_pos hε.1 3).le)).trans_eq (by field_simp [hε.1.ne'])
  let remS : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun ε η ↦ S ε η - (ε • S₁s η + ε ^ 2 • S₂s η)
  have hbvp : ∀ ε ∈ Set.Ioo 0 ε_b,
      (∀ χ ∈ Set.Icc (0 : ℝ) 1, x ε χ = x₀ χ + (ε • pinnedGreenOp S₁s χ +
        ε ^ 2 • pinnedGreenOp S₂s χ + pinnedGreenOp (remS ε) χ)) ∧
      deriv (x ε) 0 = L • τ + (ε • pinnedGreenOpDerivZero S₁s +
        ε ^ 2 • pinnedGreenOpDerivZero S₂s + pinnedGreenOpDerivZero (remS ε)) :=
    fun ε hε ↦ pert_green_bvp (hS_c ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩) hS1_cont hS2_cont
      (hx_bdy ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩)
      (hx_ode ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩)
  have hy₁_green : ∀ χ ∈ Set.Icc (0 : ℝ) 1, y₁ χ = pinnedGreenOp S₁s χ := fun χ hχ ↦ by
    refine eq_of_norm_pow_smul_sub_le (k := 1) hε_b (C := ‖pinnedGreenOp S₂s χ - y₂ χ‖ +
        2 * K_S + C_x) fun ε hε ↦ ?_
    have hε1 : ε < 1 := hε.2.trans_le (min_le_right _ _)
    have hε3 : ε ^ 3 ≤ ε ^ 2 := by nlinarith [hε.1, sq_nonneg ε]
    have hKS0 : 0 ≤ K_S := nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (hremS_bd ε hε 0 ⟨le_rfl, zero_le_one⟩)) (pow_pos hε.1 3)
    have heq := (hbvp ε hε).1 χ hχ; rw [hrx_eq ε hε.1 χ] at heq
    have hd : ε • y₁ χ - ε • pinnedGreenOp S₁s χ =
        ε ^ 2 • (pinnedGreenOp S₂s χ - y₂ χ) + pinnedGreenOp (remS ε) χ +
          -(ε ^ 3 • rx_fn ε χ) := by
      have h0 := congrArg (· - (x₀ χ + ε • pinnedGreenOp S₁s χ + ε ^ 2 • y₂ χ +
          ε ^ 3 • rx_fn ε χ)) heq
      have hL : (x₀ χ + ε • y₁ χ + ε ^ 2 • y₂ χ + ε ^ 3 • rx_fn ε χ) -
          (x₀ χ + ε • pinnedGreenOp S₁s χ + ε ^ 2 • y₂ χ + ε ^ 3 • rx_fn ε χ) =
          ε • y₁ χ - ε • pinnedGreenOp S₁s χ := by abel
      have hR : (x₀ χ + (ε • pinnedGreenOp S₁s χ + ε ^ 2 • pinnedGreenOp S₂s χ +
            pinnedGreenOp (remS ε) χ)) -
          (x₀ χ + ε • pinnedGreenOp S₁s χ + ε ^ 2 • y₂ χ + ε ^ 3 • rx_fn ε χ) =
          ε ^ 2 • (pinnedGreenOp S₂s χ - y₂ χ) + pinnedGreenOp (remS ε) χ +
            -(ε ^ 3 • rx_fn ε χ) := by rw [smul_sub]; abel
      exact hL.symm.trans (h0.trans hR)
    rw [pow_one, hd]
    refine (norm_add3_le _ _ _).trans ?_
    simp only [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε),
      abs_of_pos (pow_pos hε.1 3)]
    have hg : ‖pinnedGreenOp (remS ε) χ‖ ≤ 2 * K_S * ε ^ 2 :=
      (pinnedGreenOp_norm_le (hremS_bd ε hε) hχ).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε3 hKS0) zero_le_two).trans_eq
          (by ring))
    have hx3 : ε ^ 3 * ‖rx_fn ε χ‖ ≤ C_x * ε ^ 2 :=
      (mul_le_mul_of_nonneg_left (hrx_bd ε hε χ hχ) (pow_pos hε.1 3).le).trans
        ((mul_le_mul_of_nonneg_right hε3 hCx).trans_eq (by ring))
    exact (add_le_add (add_le_add le_rfl hg) hx3).trans_eq (by ring)
  have hy₂_green : ∀ χ ∈ Set.Icc (0 : ℝ) 1, y₂ χ = pinnedGreenOp S₂s χ := fun χ hχ ↦ by
    refine eq_of_norm_pow_smul_sub_le (k := 2) hε_b (C := 2 * K_S + C_x) fun ε hε ↦ ?_
    have heq := (hbvp ε hε).1 χ hχ; rw [hrx_eq ε hε.1 χ, hy₁_green χ hχ] at heq
    have hd : ε ^ 2 • y₂ χ - ε ^ 2 • pinnedGreenOp S₂s χ =
        pinnedGreenOp (remS ε) χ - ε ^ 3 • rx_fn ε χ := by
      have h0 := congrArg (· - (x₀ χ + ε • pinnedGreenOp S₁s χ + ε ^ 2 • pinnedGreenOp S₂s χ +
          ε ^ 3 • rx_fn ε χ)) heq
      have hL : (x₀ χ + ε • pinnedGreenOp S₁s χ + ε ^ 2 • y₂ χ + ε ^ 3 • rx_fn ε χ) -
          (x₀ χ + ε • pinnedGreenOp S₁s χ + ε ^ 2 • pinnedGreenOp S₂s χ +
            ε ^ 3 • rx_fn ε χ) =
          ε ^ 2 • y₂ χ - ε ^ 2 • pinnedGreenOp S₂s χ := by abel
      have hR : (x₀ χ + (ε • pinnedGreenOp S₁s χ + ε ^ 2 • pinnedGreenOp S₂s χ +
            pinnedGreenOp (remS ε) χ)) -
          (x₀ χ + ε • pinnedGreenOp S₁s χ + ε ^ 2 • pinnedGreenOp S₂s χ +
            ε ^ 3 • rx_fn ε χ) =
          pinnedGreenOp (remS ε) χ - ε ^ 3 • rx_fn ε χ := by abel
      exact hL.symm.trans (h0.trans hR)
    rw [hd]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hε.1 3)]
    have hg := pinnedGreenOp_norm_le (hremS_bd ε hε) hχ
    have hx3 := mul_le_mul_of_nonneg_left (hrx_bd ε hε χ hχ) (pow_pos hε.1 3).le
    exact (add_le_add hg hx3).trans_eq (by ring)
  let rx0 : ℝ → EuclideanSpace ℝ (Fin 2) := fun ε ↦ (ε ^ 3)⁻¹ • pinnedGreenOpDerivZero (remS ε)
  refine ⟨hy₁_green, hy₂_green, rx0, fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · simp only [rx0, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (pow_pos hε.1 3)]
    exact (mul_le_mul_of_nonneg_left (pinnedGreenOpDerivZero_norm_le (hremS_bd ε hε))
      (inv_nonneg.mpr (pow_pos hε.1 3).le)).trans_eq (by field_simp [hε.1.ne'])
  · rw [(hbvp ε hε).2]; simp only [rx0, smul_inv_smul₀ (pow_pos hε.1 3).ne', add_assoc]

private lemma pert_T0_match
    {τ y1' y2' : EuclideanSpace ℝ (Fin 2)} {rx0 : ℝ → EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ → ℝ}
    {m δU L ε₀ C_T K_S T₀ T₁ T₂ : ℝ}
    (hm : 0 < m) (hδU : 0 < δU) (hL : 0 < L) (hε₀ : 0 < ε₀) (hτ : ‖τ‖ = 1)
    (hT_pos : ∀ ε ∈ Set.Ioo 0 ε₀, 0 < T ε)
    (hspeed : ∀ ε ∈ Set.Ioo 0 ε₀, ‖(T ε)⁻¹ • deriv (x ε) 0‖ = Real.sqrt (δU / (m * ε)))
    (hT_exp : ∀ ε ∈ Set.Ioo 0 ε₀,
      |T ε - Real.sqrt ε * (T₀ + ε * T₁ + ε ^ 2 * T₂)| ≤ C_T * ε ^ (7 / 2 : ℝ))
    (hCT : 0 ≤ C_T) (hrx0_bd : ∀ ε ∈ Set.Ioo 0 (min ε₀ 1), ‖rx0 ε‖ ≤ K_S)
    (hdx_exp : ∀ ε ∈ Set.Ioo 0 (min ε₀ 1),
      deriv (x ε) 0 = L • τ + ε • y1' + ε ^ 2 • y2' + ε ^ 3 • rx0 ε) :
    T₀ = pertZeroOrderTime m δU L := by
  let ε_b := min ε₀ 1
  have hε_b : 0 < ε_b := lt_min hε₀ zero_lt_one
  let C0 := ‖y1'‖ + ‖y2'‖ + K_S + Real.sqrt (δU / m) * (|T₁| + |T₂| + C_T)
  have hsq_eq : Real.sqrt (δU / m) * T₀ = L := by
    refine eq_of_norm_pow_smul_sub_le (k := 0) hε_b (C := C0) fun ε hε ↦ ?_
    have hε' : ε ∈ Set.Ioo 0 ε₀ := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
    have hε1 : ε < 1 := hε.2.trans_le (min_le_right _ _)
    have hε2_e : ε ^ 2 ≤ ε := by nlinarith [hε.1]
    have hε3_e : ε ^ 3 ≤ ε := by nlinarith [hε.1, sq_nonneg ε]
    have hKS0 : 0 ≤ K_S := (norm_nonneg _).trans (hrx0_bd ε hε)
    have hT_p := hT_pos ε hε'
    have hsp' : ‖deriv (x ε) 0‖ = Real.sqrt (δU / (m * ε)) * T ε := by
      have h1 : ‖deriv (x ε) 0‖ = T ε * ‖(T ε)⁻¹ • deriv (x ε) 0‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hT_p, ← mul_assoc,
          mul_inv_cancel₀ hT_p.ne', one_mul]
      rw [h1, hspeed ε hε', mul_comm]
    let rT := (T ε / Real.sqrt ε - (T₀ + ε * T₁ + ε ^ 2 * T₂)) / ε ^ 3
    obtain ⟨hrT_eq, hrT_abs⟩ := rT_split hε.1 (hT_exp ε hε')
    have hvT : Real.sqrt (δU / (m * ε)) * T ε =
        Real.sqrt (δU / m) * (T₀ + ε * T₁ + ε ^ 2 * T₂ + ε ^ 3 * rT) := by
      rw [hrT_eq, ← mul_assoc, ← Real.sqrt_mul (div_pos hδU (mul_pos hm hε.1)).le,
        show δU / (m * ε) * ε = δU / m by field_simp [hε.1.ne']]
    have hLnorm : ‖L • τ‖ = L := by rw [norm_smul, hτ, mul_one, Real.norm_eq_abs, abs_of_pos hL]
    have hd1 : |‖deriv (x ε) 0‖ - L| ≤ (‖y1'‖ + ‖y2'‖ + K_S) * ε := by
      rw [← hLnorm]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [hdx_exp ε hε, show L • τ + ε • y1' + ε ^ 2 • y2' + ε ^ 3 • rx0 ε - L • τ =
          ε • y1' + ε ^ 2 • y2' + ε ^ 3 • rx0 ε by module]
      refine (norm_add3_le _ _ _).trans ?_
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hε.1, abs_of_nonneg (sq_nonneg ε),
        abs_of_pos (pow_pos hε.1 3)]
      have h2 := mul_le_mul_of_nonneg_right hε2_e (norm_nonneg y2')
      have h3 : ε ^ 3 * ‖rx0 ε‖ ≤ ε * K_S :=
        (mul_le_mul_of_nonneg_left (hrx0_bd ε hε) (pow_pos hε.1 3).le).trans
          (mul_le_mul_of_nonneg_right hε3_e hKS0)
      exact (add_le_add (add_le_add le_rfl h2) h3).trans_eq (by ring)
    have hd2 : |Real.sqrt (δU / (m * ε)) * T ε - Real.sqrt (δU / m) * T₀| ≤
        Real.sqrt (δU / m) * (|T₁| + |T₂| + C_T) * ε := by
      rw [hvT, show Real.sqrt (δU / m) * (T₀ + ε * T₁ + ε ^ 2 * T₂ + ε ^ 3 * rT) -
          Real.sqrt (δU / m) * T₀ = Real.sqrt (δU / m) * (ε * T₁ + ε ^ 2 * T₂ + ε ^ 3 * rT)
          by ring, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsum : |ε * T₁ + ε ^ 2 * T₂ + ε ^ 3 * rT| ≤ (|T₁| + |T₂| + C_T) * ε := by
        refine (abs_add3_le _ _ _).trans ?_
        simp only [abs_mul, abs_of_pos hε.1, abs_of_nonneg (sq_nonneg ε),
          abs_of_pos (pow_pos hε.1 3)]
        have h2 := mul_le_mul_of_nonneg_right hε2_e (abs_nonneg T₂)
        have h3 : ε ^ 3 * |rT| ≤ ε * C_T :=
          (mul_le_mul_of_nonneg_left hrT_abs (pow_pos hε.1 3).le).trans
            (mul_le_mul_of_nonneg_right hε3_e hCT)
        exact (add_le_add (add_le_add le_rfl h2) h3).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)).trans_eq (by ring)
    rw [pow_zero, one_smul, one_smul, pow_one, Real.norm_eq_abs]
    calc |Real.sqrt (δU / m) * T₀ - L|
        = |(Real.sqrt (δU / m) * T₀ - Real.sqrt (δU / (m * ε)) * T ε) +
            (‖deriv (x ε) 0‖ - L)| := by rw [hsp']; congr 1; ring
      _ ≤ |Real.sqrt (δU / (m * ε)) * T ε - Real.sqrt (δU / m) * T₀| +
            |‖deriv (x ε) 0‖ - L| :=
          (abs_add_le _ _).trans_eq (by rw [abs_sub_comm (Real.sqrt (δU / m) * T₀)])
      _ ≤ C0 * ε := by dsimp [C0]; linarith
  have hs_pos : 0 < Real.sqrt (δU / m) := Real.sqrt_pos.mpr (div_pos hδU hm)
  have hinv : Real.sqrt (m / δU) = (Real.sqrt (δU / m))⁻¹ := by rw [← Real.sqrt_inv, inv_div]
  rw [pertZeroOrderTime_apply, hinv]
  calc T₀ = (Real.sqrt (δU / m))⁻¹ * (Real.sqrt (δU / m) * T₀) := by field_simp [hs_pos.ne']
    _ = L * (Real.sqrt (δU / m))⁻¹ := by rw [hsq_eq, mul_comm]

private lemma pert_T1_T2_match
    {n τ y1' y2' : EuclideanSpace ℝ (Fin 2)} {rx0 : ℝ → EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ → ℝ}
    {m δU L ε₀ C_T K_S T₁ T₂ : ℝ}
    (hm : 0 < m) (hδU : 0 < δU) (hL : 0 < L) (hε₀ : 0 < ε₀)
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0)
    (hT_pos : ∀ ε ∈ Set.Ioo 0 ε₀, 0 < T ε)
    (hspeed : ∀ ε ∈ Set.Ioo 0 ε₀, ‖(T ε)⁻¹ • deriv (x ε) 0‖ = Real.sqrt (δU / (m * ε)))
    (hT_exp : ∀ ε ∈ Set.Ioo 0 ε₀,
      |T ε - Real.sqrt ε * (pertZeroOrderTime m δU L + ε * T₁ + ε ^ 2 * T₂)| ≤
        C_T * ε ^ (7 / 2 : ℝ))
    (hCT : 0 ≤ C_T) (hrx0_bd : ∀ ε ∈ Set.Ioo 0 (min ε₀ 1), ‖rx0 ε‖ ≤ K_S)
    (hdx_exp : ∀ ε ∈ Set.Ioo 0 (min ε₀ 1),
      deriv (x ε) 0 = L • τ + ε • y1' + ε ^ 2 • y2' + ε ^ 3 • rx0 ε) :
    let T₀ := pertZeroOrderTime m δU L
    T₁ = (T₀ / L) * ⟪τ, y1'⟫_ℝ ∧
      T₂ = (T₀ / L) * ⟪τ, y2'⟫_ℝ + (T₀ / (2 * L ^ 2)) * ⟪y1', n⟫_ℝ ^ 2 := by
  intro T₀
  let ε_b := min ε₀ 1
  have hε_b : 0 < ε_b := lt_min hε₀ zero_lt_one
  have hT₀_pos : 0 < T₀ := by
    simp only [T₀, pertZeroOrderTime_apply]; exact mul_pos hL (Real.sqrt_pos.mpr (div_pos hm hδU))
  let a := T₁ / T₀; let b := T₂ / T₀
  let ε₂ := min ε_b (1 / (2 * (|a| + |b| + C_T / T₀ + 1)))
  have hε₂ : 0 < ε₂ := lt_min hε_b (by positivity)
  let V₁ := L⁻¹ • y1' - a • τ; let w₂ := L⁻¹ • y2' - (a / L) • y1' + (a ^ 2 - b) • τ
  let B_c := C_T / T₀
  let B_q := |a * (2 * b - a ^ 2)| + B_c + (|b * (b - a ^ 2)| + |a| * B_c) + |b - a ^ 2| * B_c
  let B_vec := 1 + L⁻¹ * ‖y1'‖ + L⁻¹ * ‖y2'‖
  let B_rem := 2 * (L⁻¹ * K_S + B_q * B_vec) + |(a ^ 2 - b) / L| * ‖y1'‖ +
    (|a / L| + |(a ^ 2 - b) / L|) * ‖y2'‖
  have hrem_bd : ∀ ε ∈ Set.Ioo 0 ε₂, ∃ rem : EuclideanSpace ℝ (Fin 2),
      (T ε)⁻¹ • deriv (x ε) 0 =
        Real.sqrt (δU / (m * ε)) • (τ + ε • V₁ + ε ^ 2 • w₂ + ε ^ 3 • rem) ∧
      ‖rem‖ ≤ B_rem := by
    intro ε hε
    let v := Real.sqrt (δU / (m * ε))
    let rT := (T ε / Real.sqrt ε - (T₀ + ε * T₁ + ε ^ 2 * T₂)) / ε ^ 3
    let rem := (1 / (1 + ε * a + ε ^ 2 * b + ε ^ 3 * (rT / T₀))) •
        (L⁻¹ • rx0 ε + (a * (2 * b - a ^ 2) - rT / T₀ +
          ε * (b * (b - a ^ 2) + a * (rT / T₀)) + ε ^ 2 * (b - a ^ 2) * (rT / T₀)) •
          (τ + (ε / L) • y1' + (ε ^ 2 / L) • y2')) +
        ((a ^ 2 - b) / L) • y1' + (-(a / L) + ε * ((a ^ 2 - b) / L)) • y2'
    refine ⟨rem, ?_⟩
    have hεb : ε ∈ Set.Ioo 0 ε_b := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
    have hε' : ε ∈ Set.Ioo 0 ε₀ := ⟨hε.1, hεb.2.trans_le (min_le_left _ _)⟩
    have hε1 : ε < 1 := hεb.2.trans_le (min_le_right _ _)
    have hε2_1 : ε ^ 2 ≤ 1 := by nlinarith [hε.1]
    obtain ⟨hrT_eq, hrT_abs⟩ := rT_split hε.1 (hT_exp ε hε')
    have hT_ne : Real.sqrt ε * (T₀ + ε * T₁ + ε ^ 2 * T₂ + ε ^ 3 * rT) ≠ 0 := by
      rw [← hrT_eq]; exact (hT_pos ε hε').ne'
    have hiv := pert_initial_velocity_expansion (τ := τ) (rx := rx0 ε) (y1' := y1')
      (y2' := y2') hm hδU hL.ne' hε.1 hT_ne
    dsimp only at hiv; rw [← hrT_eq, ← hdx_exp ε hεb] at hiv
    constructor
    · rw [hiv]; simp only [V₁, w₂, rem, a, b, smul_add, smul_sub, smul_smul]; module
    have hc_bd : |rT / T₀| ≤ B_c := by
      rw [abs_div, abs_of_pos hT₀_pos]; exact div_le_div_of_nonneg_right hrT_abs hT₀_pos.le
    have h1d_bd : |1 / (1 + ε * a + ε ^ 2 * b + ε ^ 3 * (rT / T₀))| ≤ 2 := by
      have hp : 0 < |a| + |b| + C_T / T₀ + 1 := by positivity
      have hε_sm : ε * (|a| + |b| + C_T / T₀ + 1) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_right (hε.2.trans_le (min_le_right _ _)).le hp.le).trans_eq
          (by field_simp [hp.ne'])
      have hd_sub : |ε * a + ε ^ 2 * b + ε ^ 3 * (rT / T₀)| ≤ 1 / 2 := by
        refine (abs_add3_le _ _ _).trans ?_
        simp only [abs_mul, abs_of_pos hε.1, abs_of_nonneg (sq_nonneg ε),
          abs_of_pos (pow_pos hε.1 3)]
        have hε2_e : ε ^ 2 ≤ ε := by nlinarith [hε.1]
        have hε3_e : ε ^ 3 ≤ ε := by nlinarith [hε.1, sq_nonneg ε]
        have h2 := mul_le_mul_of_nonneg_right hε2_e (abs_nonneg b)
        have h3 : ε ^ 3 * |rT / T₀| ≤ ε * B_c :=
          (mul_le_mul_of_nonneg_left hc_bd (pow_pos hε.1 3).le).trans
            (mul_le_mul_of_nonneg_right hε3_e (div_nonneg hCT hT₀_pos.le))
        dsimp [B_c] at h3
        nlinarith [hε_sm, h2, h3, hε.1]
      have hd_ge : 1 / 2 ≤ 1 + ε * a + ε ^ 2 * b + ε ^ 3 * (rT / T₀) := by
        linarith [(abs_le.mp hd_sub).1]
      rw [one_div, abs_inv, abs_of_pos (by linarith)]
      exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact hd_ge)
    have hq_bd : |a * (2 * b - a ^ 2) - rT / T₀ +
        ε * (b * (b - a ^ 2) + a * (rT / T₀)) + ε ^ 2 * (b - a ^ 2) * (rT / T₀)| ≤ B_q := by
      have ht1 : |a * (2 * b - a ^ 2) - rT / T₀| ≤ |a * (2 * b - a ^ 2)| + B_c :=
        (abs_sub _ _).trans (add_le_add le_rfl hc_bd)
      have ht2 : |ε * (b * (b - a ^ 2) + a * (rT / T₀))| ≤ |b * (b - a ^ 2)| + |a| * B_c := by
        rw [abs_mul, abs_of_pos hε.1]
        refine (mul_le_of_le_one_left (abs_nonneg _) hε1.le).trans ((abs_add_le _ _).trans ?_)
        rw [abs_mul a (rT / T₀)]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hc_bd (abs_nonneg a))
      have ht3 : |ε ^ 2 * (b - a ^ 2) * (rT / T₀)| ≤ |b - a ^ 2| * B_c := by
        rw [mul_assoc, abs_mul (ε ^ 2), abs_of_nonneg (sq_nonneg ε), abs_mul (b - a ^ 2)]
        exact (mul_le_of_le_one_left (by positivity) hε2_1).trans
          (mul_le_mul_of_nonneg_left hc_bd (abs_nonneg _))
      exact (abs_add3_le _ _ _).trans ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq
        (by dsimp [B_q]))
    have hv_bd : ‖τ + (ε / L) • y1' + (ε ^ 2 / L) • y2'‖ ≤ B_vec := by
      refine (norm_add3_le _ _ _).trans ?_
      rw [hτ, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div,
        abs_of_pos hL, abs_of_pos hε.1, abs_of_nonneg (sq_nonneg ε), div_eq_mul_inv, div_eq_mul_inv]
      have h1' : ε * L⁻¹ * ‖y1'‖ ≤ L⁻¹ * ‖y1'‖ := by
        rw [mul_assoc]; exact mul_le_of_le_one_left (by positivity) hε1.le
      have h2' : ε ^ 2 * L⁻¹ * ‖y2'‖ ≤ L⁻¹ * ‖y2'‖ := by
        rw [mul_assoc]; exact mul_le_of_le_one_left (by positivity) hε2_1
      exact (add_le_add (add_le_add le_rfl h1') h2').trans_eq (by dsimp [B_vec])
    have hB_q0 : 0 ≤ B_q := by dsimp [B_q, B_c]; positivity
    have hL0 : 0 ≤ L⁻¹ := (inv_pos.mpr hL).le
    have hterm1 : ‖(1 / (1 + ε * a + ε ^ 2 * b + ε ^ 3 * (rT / T₀))) •
        (L⁻¹ • rx0 ε + (a * (2 * b - a ^ 2) - rT / T₀ +
          ε * (b * (b - a ^ 2) + a * (rT / T₀)) + ε ^ 2 * (b - a ^ 2) * (rT / T₀)) •
          (τ + (ε / L) • y1' + (ε ^ 2 / L) • y2'))‖ ≤ 2 * (L⁻¹ * K_S + B_q * B_vec) := by
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul h1d_bd ((norm_add_le _ _).trans (add_le_add ?_ ?_))
        (norm_nonneg _) zero_le_two
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hL0]
        exact mul_le_mul_of_nonneg_left (hrx0_bd ε hεb) hL0
      · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hq_bd hv_bd (norm_nonneg _) hB_q0
    have hterm2 : ‖((a ^ 2 - b) / L) • y1'‖ ≤ |(a ^ 2 - b) / L| * ‖y1'‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    have hterm3 : ‖(-(a / L) + ε * ((a ^ 2 - b) / L)) • y2'‖ ≤
        (|a / L| + |(a ^ 2 - b) / L|) * ‖y2'‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add (abs_neg _).le ?_))
        (norm_nonneg _)
      rw [abs_mul, abs_of_pos hε.1]; exact mul_le_of_le_one_left (abs_nonneg _) hε1.le
    exact (norm_add3_le _ _ _).trans ((add_le_add (add_le_add hterm1 hterm2) hterm3).trans_eq
      (by dsimp [B_rem]))
  let C_poly2 : ℝ := 2 * |⟪V₁, w₂⟫_ℝ| + 2 * B_rem + (‖w₂‖ ^ 2 + 2 * ‖V₁‖ * B_rem) +
    2 * ‖w₂‖ * B_rem + B_rem ^ 2
  have hpoly_zero : ∀ ε ∈ Set.Ioo 0 ε₂, ∃ Rv : ℝ, |Rv| ≤ C_poly2 ∧
      ε * (2 * ⟪τ, V₁⟫_ℝ) + ε ^ 2 * (‖V₁‖ ^ 2 + 2 * ⟪τ, w₂⟫_ℝ) + ε ^ 3 * Rv = 0 := by
    intro ε hε
    have hε' : ε ∈ Set.Ioo 0 ε₀ :=
      ⟨hε.1, (hε.2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)⟩
    have hε1 : ε < 1 := (hε.2.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
    have hε2_1 : ε ^ 2 ≤ 1 := by nlinarith [hε.1]
    have hε3_1 : ε ^ 3 ≤ 1 := by nlinarith [hε.1, hε2_1]
    obtain ⟨rem, hvel, hb⟩ := hrem_bd ε hε
    have hB_nonneg : 0 ≤ B_rem := (norm_nonneg _).trans hb
    have hv_pos : 0 < Real.sqrt (δU / (m * ε)) := Real.sqrt_pos.mpr (div_pos hδU (mul_pos hm hε.1))
    have hns : ‖τ + ε • V₁ + ε ^ 2 • w₂ + ε ^ 3 • rem‖ ^ 2 = 1 := by
      have hsp := hspeed ε hε'
      rw [hvel, norm_smul, Real.norm_eq_abs, abs_of_pos hv_pos] at hsp
      rw [mul_left_cancel₀ hv_pos.ne' (hsp.trans (mul_one _).symm), one_pow]
    rw [norm_sq_poly_expansion, hτ, one_pow] at hns
    refine ⟨(2 * ⟪V₁, w₂⟫_ℝ + 2 * ⟪τ, rem⟫_ℝ) + ε * (‖w₂‖ ^ 2 + 2 * ⟪V₁, rem⟫_ℝ) +
        ε ^ 2 * (2 * ⟪w₂, rem⟫_ℝ) + ε ^ 3 * ‖rem‖ ^ 2, ?_, by linarith⟩
    have hcs1 : |⟪τ, rem⟫_ℝ| ≤ B_rem :=
      (abs_real_inner_le_norm _ _).trans (by rw [hτ, one_mul]; exact hb)
    have hcs2 : |⟪V₁, rem⟫_ℝ| ≤ ‖V₁‖ * B_rem :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
    have hcs3 : |⟪w₂, rem⟫_ℝ| ≤ ‖w₂‖ * B_rem :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
    have ht1 : |2 * ⟪V₁, w₂⟫_ℝ + 2 * ⟪τ, rem⟫_ℝ| ≤ 2 * |⟪V₁, w₂⟫_ℝ| + 2 * B_rem := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs1 zero_le_two)
    have ht2 : |ε * (‖w₂‖ ^ 2 + 2 * ⟪V₁, rem⟫_ℝ)| ≤ ‖w₂‖ ^ 2 + 2 * ‖V₁‖ * B_rem := by
      rw [abs_mul, abs_of_pos hε.1]
      refine (mul_le_of_le_one_left (abs_nonneg _) hε1.le).trans ((abs_add_le _ _).trans ?_)
      rw [abs_of_nonneg (sq_nonneg ‖w₂‖), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hcs2 zero_le_two).trans_eq (by ring))
    have ht3 : |ε ^ 2 * (2 * ⟪w₂, rem⟫_ℝ)| ≤ 2 * ‖w₂‖ * B_rem := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ε), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact (mul_le_of_le_one_left (by positivity) hε2_1).trans
        ((mul_le_mul_of_nonneg_left hcs3 zero_le_two).trans_eq (by ring))
    have ht4 : |ε ^ 3 * ‖rem‖ ^ 2| ≤ B_rem ^ 2 := by
      rw [abs_mul, abs_of_pos (pow_pos hε.1 3), abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_of_le_one_left (sq_nonneg _) hε3_1).trans
        (pow_le_pow_left₀ (norm_nonneg _) hb 2)
    exact (abs_add4_le _ _ _ _).trans
      ((add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4).trans_eq (by dsimp [C_poly2]))
  have hV1_orth : ⟪τ, V₁⟫_ℝ = 0 := by
    have h2 : 2 * ⟪τ, V₁⟫_ℝ = 0 := by
      refine eq_of_norm_pow_smul_sub_le (k := 1) hε₂
          (C := ‖V₁‖ ^ 2 + 2 * |⟪τ, w₂⟫_ℝ| + C_poly2) fun ε hε ↦ ?_
      have hε1 : ε < 1 := (hε.2.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
      have hε3_2 : ε ^ 3 ≤ ε ^ 2 := by nlinarith [hε.1, sq_nonneg ε]
      obtain ⟨Rv, hRv, hp⟩ := hpoly_zero ε hε
      rw [pow_one, smul_eq_mul, smul_zero, sub_zero, Real.norm_eq_abs,
        show ε * (2 * ⟪τ, V₁⟫_ℝ) = -(ε ^ 2 * (‖V₁‖ ^ 2 + 2 * ⟪τ, w₂⟫_ℝ) + ε ^ 3 * Rv) by linarith,
        abs_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε), abs_of_pos (pow_pos hε.1 3)]
      have ha : |‖V₁‖ ^ 2 + 2 * ⟪τ, w₂⟫_ℝ| ≤ ‖V₁‖ ^ 2 + 2 * |⟪τ, w₂⟫_ℝ| :=
        (abs_add_le _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)])
      have ht1 := mul_le_mul_of_nonneg_left ha (sq_nonneg ε)
      have ht2 : ε ^ 3 * |Rv| ≤ C_poly2 * ε ^ 2 :=
        (mul_le_mul_of_nonneg_left hRv (pow_pos hε.1 3).le).trans
          ((mul_le_mul_of_nonneg_right hε3_2 (le_trans (abs_nonneg _) hRv)).trans_eq (by ring))
      exact (add_le_add ht1 ht2).trans_eq (by ring)
    linarith
  have ha_eq : a = ⟪τ, y1'⟫_ℝ / L := (pertT1_from_speed_cond hτ hL.ne').1.mp hV1_orth
  have hT₁_eq : T₁ = (T₀ / L) * ⟪τ, y1'⟫_ℝ :=
    (pertT1_from_speed_cond hτ hL.ne').2 hT₀_pos.ne' hV1_orth
  have hw2_cond : ‖V₁‖ ^ 2 + 2 * ⟪τ, w₂⟫_ℝ = 0 := by
    refine eq_of_norm_pow_smul_sub_le (k := 2) hε₂ (C := C_poly2) fun ε hε ↦ ?_
    obtain ⟨Rv, hRv, hp⟩ := hpoly_zero ε hε
    rw [hV1_orth, mul_zero, mul_zero, zero_add] at hp
    rw [smul_eq_mul, smul_zero, sub_zero, Real.norm_eq_abs,
      show ε ^ 2 * (‖V₁‖ ^ 2 + 2 * ⟪τ, w₂⟫_ℝ) = -(ε ^ 3 * Rv) by linarith,
      abs_neg, abs_mul, abs_of_pos (pow_pos hε.1 3)]
    exact (mul_le_mul_of_nonneg_left hRv (pow_pos hε.1 3).le).trans_eq (by ring)
  exact ⟨hT₁_eq, (pertT2_from_speed_cond (y2' := y2') hn hτ hnt hL.ne' ha_eq).2 hT₀_pos.ne'
    hw2_cond⟩

private lemma pert_coeff_match
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x_in τ n : EuclideanSpace ℝ (Fin 2)} {L m δU ε₀ C_x C_T T₀ T₁ T₂ : ℝ}
    {R M₀ M₁ M₂ M₃ B_y1 B_y2 : ℝ}
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ → ℝ}
    (hm : 0 < m) (hδU : 0 < δU) (hL : 0 < L) (hε₀ : 0 < ε₀)
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0) (hF : ContDiff ℝ 3 F)
    (hy₁_cont : ContinuousOn y₁ (Set.Icc 0 1))
    (hx_bdy : ∀ ε ∈ Set.Ioo 0 ε₀, x ε 0 = x_in ∧ x ε 1 = x_in + L • τ)
    (hx_ode : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ χ ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (x ε) χ ∧ HasDerivAt (deriv (x ε)) ((T ε ^ 2 * m⁻¹) • F (x ε χ)) χ)
    (hT_pos : ∀ ε ∈ Set.Ioo 0 ε₀, 0 < T ε)
    (hspeed : ∀ ε ∈ Set.Ioo 0 ε₀, ‖(T ε)⁻¹ • deriv (x ε) 0‖ = Real.sqrt (δU / (m * ε)))
    (hx_exp : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ χ ∈ Set.Icc (0 : ℝ) 1,
      ‖x ε χ - (unperturbedChord x_in τ L χ + ε • y₁ χ + ε ^ 2 • y₂ χ)‖ ≤ C_x * ε ^ 3)
    (hT_exp : ∀ ε ∈ Set.Ioo 0 ε₀,
      |T ε - Real.sqrt ε * (T₀ + ε * T₁ + ε ^ 2 * T₂)| ≤ C_T * ε ^ (7 / 2 : ℝ))
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hBy1_0 : 0 ≤ B_y1) (hBy2_0 : 0 ≤ B_y2) (hCx : 0 ≤ C_x) (hCT : 0 ≤ C_T)
    (hy_bd : ∀ χ ∈ Set.Icc (0 : ℝ) 1, ‖y₁ χ‖ ≤ B_y1 ∧ ‖y₂ χ‖ ≤ B_y2)
    (hx0_R : ∀ χ ∈ Set.Icc (0 : ℝ) 1,
      unperturbedChord x_in τ L χ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)
    (hx_bd : ∀ ε ∈ Set.Ioo 0 (min ε₀ 1), ∀ χ ∈ Set.Icc (0 : ℝ) 1,
      ‖x ε χ - unperturbedChord x_in τ L χ‖ ≤ (B_y1 + B_y2 + C_x) * ε ∧
      x ε χ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)
    (hz_bd : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      ‖F z‖ ≤ M₀ ∧ ‖fderiv ℝ F z‖ ≤ M₁ ∧ ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M₂ ∧
      ∀ u₁ u₂ u₃ : EuclideanSpace ℝ (Fin 2),
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z u₁ u₂ u₃‖ ≤ M₃ * ‖u₁‖ * ‖u₂‖ * ‖u₃‖) :
    (∀ χ ∈ Set.Icc (0 : ℝ) 1, y₁ χ = pertY1 F x_in τ L δU χ) ∧
      T₀ = pertZeroOrderTime m δU L ∧ T₁ = pertT1 F x_in τ L m δU ∧
      (∀ χ ∈ Set.Icc (0 : ℝ) 1, y₂ χ = pertY2 F x_in τ L m δU χ) ∧
      T₂ = pertT2 F x_in τ n L m δU := by
  have hremS := pert_remS_bound (x₀ := unperturbedChord x_in τ L) (T₀ := T₀) (T₁ := T₁)
    (T₂ := T₂) hm hF hx_exp hT_exp hM₁ hM₂ hBy1_0 hBy2_0 hCx hCT hy_bd hx0_R hx_bd
    fun z hz ↦ ⟨(hz_bd z hz).1, (hz_bd z hz).2.1, (hz_bd z hz).2.2.1⟩
  dsimp only at hremS
  let x₀ := unperturbedChord x_in τ L
  have hx0_c : Continuous x₀ := by
    simp only [x₀, unperturbedChord_def]
    exact continuous_const.add ((continuous_const.mul continuous_id').smul continuous_const)
  have hDF1 : Continuous (fderiv ℝ F) := (hF.of_le (by norm_num)).continuous_fderiv one_ne_zero
  let S : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun ε η ↦ (T ε ^ 2 * m⁻¹) • F (x ε η)
  let S₁s : ℝ → EuclideanSpace ℝ (Fin 2) := fun η ↦ (T₀ ^ 2 * m⁻¹) • F (x₀ η)
  let S₂s : ℝ → EuclideanSpace ℝ (Fin 2) := fun η ↦
    (T₀ ^ 2 * m⁻¹) • fderiv ℝ F (x₀ η) (y₁ η) + (2 * T₀ * T₁ * m⁻¹) • F (x₀ η)
  have hS_c : ∀ ε ∈ Set.Ioo 0 ε₀, ContinuousOn (S ε) (Set.Icc 0 1) := fun ε hε ↦
    (continuousOn_const (c := T ε ^ 2 * m⁻¹)).smul
      (hF.continuous.comp_continuousOn fun t ht ↦
        (hx_ode ε hε t ht).1.continuousAt.continuousWithinAt)
  have hS1_cont : ContinuousOn S₁s (Set.Icc 0 1) :=
    (continuousOn_const (c := T₀ ^ 2 * m⁻¹)).smul (hF.continuous.comp hx0_c).continuousOn
  have hS2_cont : ContinuousOn S₂s (Set.Icc 0 1) :=
    ((continuousOn_const (c := T₀ ^ 2 * m⁻¹)).smul
        ((hDF1.comp hx0_c).continuousOn.clm_apply hy₁_cont)).add
      ((continuousOn_const (c := 2 * T₀ * T₁ * m⁻¹)).smul (hF.continuous.comp hx0_c).continuousOn)
  obtain ⟨hy₁_g, hy₂_g, rx0, hrx0_bd, hdx_exp⟩ := pert_green_match hε₀ hS_c hS1_cont hS2_cont
    hx_bdy hx_ode hx_exp hCx hremS
  have hT₀_eq : T₀ = pertZeroOrderTime m δU L :=
    pert_T0_match hm hδU hL hε₀ hτ hT_pos hspeed hT_exp hCT hrx0_bd hdx_exp
  have hT_exp' : ∀ ε ∈ Set.Ioo 0 ε₀,
      |T ε - Real.sqrt ε * (pertZeroOrderTime m δU L + ε * T₁ + ε ^ 2 * T₂)| ≤
        C_T * ε ^ (7 / 2 : ℝ) := by simpa only [← hT₀_eq] using hT_exp
  obtain ⟨hT₁_mid, hT₂_mid⟩ := pert_T1_T2_match hm hδU hL hε₀ hn hτ hnt hT_pos hspeed hT_exp'
    hCT hrx0_bd hdx_exp
  have hS1_eq : S₁s = pertY1Source F x_in τ L δU := by
    ext1 η; simp only [S₁s, x₀, pertY1Source_apply, hT₀_eq, pertZeroOrderTime_apply, mul_pow,
      Real.sq_sqrt (div_pos hm hδU).le]
    congr 1; field_simp [hm.ne', hδU.ne']
  have hy₁_final : ∀ χ ∈ Set.Icc (0 : ℝ) 1, y₁ χ = pertY1 F x_in τ L δU χ := fun χ hχ ↦ by
    rw [hy₁_g χ hχ, hS1_eq, pertY1_apply]
  have hT₁_eq : T₁ = pertT1 F x_in τ L m δU := by
    rw [hT₁_mid, pertT1_apply, ← hT₀_eq, hS1_eq]
  have hS2_eq : ∀ η ∈ Set.Icc (0 : ℝ) 1, S₂s η = pertY2Source F x_in τ L m δU η := fun η hη ↦ by
    simp only [S₂s, x₀, pertY2Source_apply, hy₁_final η hη, hT₁_eq, ← hT₀_eq]
    have hT₀_pos : 0 < T₀ := by
      rw [hT₀_eq, pertZeroOrderTime_apply]; exact mul_pos hL (Real.sqrt_pos.mpr (div_pos hm hδU))
    have hT0sq : T₀ ^ 2 * m⁻¹ = L ^ 2 / δU := by
      rw [hT₀_eq, pertZeroOrderTime_apply, mul_pow, Real.sq_sqrt (div_pos hm hδU).le]
      field_simp [hm.ne', hδU.ne']
    rw [smul_add, smul_smul, ← hT0sq]; congr 2; field_simp [hT₀_pos.ne']
  have hcong := pinnedGreenOp_congr hS2_eq
  refine ⟨hy₁_final, hT₀_eq, hT₁_eq, fun χ hχ ↦ ?_, ?_⟩
  · rw [hy₂_g χ hχ, hcong.1 χ hχ, pertY2_apply]
  · rw [hT₂_mid, pertT2_apply, ← hT₀_eq, ← hcong.2, hS1_eq]

/-- **Main second-order perturbative scattering theorem (`Tomography.tex:537–575`)**: for any
$C^3$ force field $\mathbf{F}$ and family of solutions $(\mathbf{x}_\epsilon, T_\epsilon)$ to the
fixed-endpoint rescaled Newton ODE satisfying $|\mathbf{v}_{\mathrm{in}}| = v$ and admitting
order-$\epsilon^3$ Taylor expansions on $[0, 1]$, the expansion coefficients uniquely match
`(pertY1, pertZeroOrderTime, pertT1, pertY2, pertT2)` and $\mathbf{J}_v(L)$ agrees with
$\mathbf{J}_\infty + \epsilon \mathbf{Q}[\mathbf{F}] + \epsilon^2 \mathbf{P}[\mathbf{F}]$ up to
$O(\epsilon^3)$. -/
theorem pert_Jv_expansion
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x_in τ n : EuclideanSpace ℝ (Fin 2)} {L m δU ε₀ C_x C_T T₀ T₁ T₂ : ℝ}
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {T : ℝ → ℝ}
    (hm : 0 < m) (hδU : 0 < δU) (hL : 0 < L) (hε₀ : 0 < ε₀)
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0)
    (hF : ContDiff ℝ 3 F)
    (hy₁_cont : ContinuousOn y₁ (Set.Icc 0 1)) (hy₂_cont : ContinuousOn y₂ (Set.Icc 0 1))
    (hx_bdy : ∀ ε ∈ Set.Ioo 0 ε₀, x ε 0 = x_in ∧ x ε 1 = x_in + L • τ)
    (hx_ode : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ χ ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (x ε) χ ∧
        HasDerivAt (deriv (x ε)) ((T ε ^ 2 * m⁻¹) • F (x ε χ)) χ)
    (hT_pos : ∀ ε ∈ Set.Ioo 0 ε₀, 0 < T ε)
    (hspeed : ∀ ε ∈ Set.Ioo 0 ε₀,
      ‖(T ε)⁻¹ • deriv (x ε) 0‖ = Real.sqrt (δU / (m * ε)))
    (hx_exp : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ χ ∈ Set.Icc (0 : ℝ) 1,
      ‖x ε χ - (unperturbedChord x_in τ L χ + ε • y₁ χ + ε ^ 2 • y₂ χ)‖ ≤ C_x * ε ^ 3)
    (hT_exp : ∀ ε ∈ Set.Ioo 0 ε₀,
      |T ε - Real.sqrt ε * (T₀ + ε * T₁ + ε ^ 2 * T₂)| ≤ C_T * ε ^ (7 / 2 : ℝ)) :
    (∀ χ ∈ Set.Icc (0 : ℝ) 1, y₁ χ = pertY1 F x_in τ L δU χ) ∧
      T₀ = pertZeroOrderTime m δU L ∧
      T₁ = pertT1 F x_in τ L m δU ∧
      (∀ χ ∈ Set.Icc (0 : ℝ) 1, y₂ χ = pertY2 F x_in τ L m δU χ) ∧
      T₂ = pertT2 F x_in τ n L m δU ∧
      ∃ ε₁ ∈ Set.Ioo 0 ε₀, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Ioo 0 ε₁,
        ‖(Real.sqrt (δU / (m * ε)) * T ε) • (∫ χ in (0 : ℝ)..(1 : ℝ), F (x ε χ)) -
          (infVectorRayIntegral F x_in τ L + ε • pertQ F x_in τ L m δU +
            ε ^ 2 • pertP F x_in τ n L m δU)‖ ≤ C * ε ^ 3 := by
  obtain ⟨R, M₀, M₁, M₂, M₃, B_y1, B_y2, hM₀, hM₁, hM₂, hM₃, hBy1_0, hBy2_0, hCx, hCT,
    hy_bd, hx0_R, hx_bd, hz_bd⟩ :=
    pert_compact_bounds hε₀ hF hy₁_cont hy₂_cont hx_exp hT_exp
  obtain ⟨hy₁_eq, hT₀_eq, hT₁_eq, hy₂_eq, hT₂_eq⟩ := pert_coeff_match hm hδU hL hε₀ hn hτ hnt hF
    hy₁_cont hx_bdy hx_ode hT_pos hspeed hx_exp hT_exp hM₁ hM₂ hBy1_0 hBy2_0 hCx hCT
    hy_bd hx0_R hx_bd hz_bd
  refine ⟨hy₁_eq, hT₀_eq, hT₁_eq, hy₂_eq, hT₂_eq, ?_⟩
  let ε₁ : ℝ := min (ε₀ / 2) 1
  have hε₁_lt : ε₁ < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  let x₀ := unperturbedChord x_in τ L; let K_h : ℝ := B_y1 + B_y2 + C_x
  let I₀ := ∫ χ in (0 : ℝ)..(1 : ℝ), F (x₀ χ)
  let I₁ := ∫ χ in (0 : ℝ)..(1 : ℝ), fderiv ℝ F (x₀ χ) (y₁ χ)
  let I₂ := ∫ χ in (0 : ℝ)..(1 : ℝ), fderiv ℝ F (x₀ χ) (y₂ χ) +
    (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) (x₀ χ) (y₁ χ) (y₁ χ)
  let c₁ := Real.sqrt (δU / m) * T₁; let c₂ := Real.sqrt (δU / m) * T₂
  let B_int : ℝ := M₃ * K_h ^ 3 + M₁ * C_x + (1 / 2 : ℝ) * M₂ * (B_y2 + C_x) * (K_h + B_y1)
  let C : ℝ := (L + |c₁| + |c₂|) * B_int + Real.sqrt (δU / m) * C_T * M₀ +
    |c₁| * ‖I₂‖ + |c₂| * ‖I₁‖ + |c₂| * ‖I₂‖
  have hKh0 : 0 ≤ K_h := by dsimp [K_h]; positivity
  have hC0 : 0 ≤ C := by dsimp [C, B_int]; positivity
  refine ⟨ε₁, ⟨lt_min (half_pos hε₀) zero_lt_one, hε₁_lt⟩, C, hC0, fun ε hε ↦ ?_⟩
  have hε_b : ε ∈ Set.Ioo 0 (min ε₀ 1) :=
    ⟨hε.1, lt_min (hε.2.trans hε₁_lt) (hε.2.trans_le (min_le_right _ _))⟩
  have hε' : ε ∈ Set.Ioo 0 ε₀ := ⟨hε.1, hε.2.trans hε₁_lt⟩
  have hε1 : ε < 1 := hε_b.2.trans_le (min_le_right _ _)
  let rT := (T ε / Real.sqrt ε - (T₀ + ε * T₁ + ε ^ 2 * T₂)) / ε ^ 3
  obtain ⟨hrT_eq, hrT_bd⟩ := rT_split hε.1 (hT_exp ε hε')
  have hvT : Real.sqrt (δU / (m * ε)) * T ε =
      L + ε * c₁ + ε ^ 2 * c₂ + ε ^ 3 * (Real.sqrt (δU / m) * rT) := by
    have hv := pert_vT_expansion (L := L) hm hδU hε.1 (T₁ := T₁) (T₂ := T₂) (rT := rT)
    dsimp only at hv
    have hrT' : T ε = Real.sqrt ε *
        (pertZeroOrderTime m δU L + ε * T₁ + ε ^ 2 * T₂ + ε ^ 3 * rT) := by
      rw [← hT₀_eq]; exact hrT_eq
    rw [hrT', hv]; simp only [c₁, c₂]; ring
  have hx0_c : Continuous x₀ := by
    simp only [x₀, unperturbedChord_def]
    exact continuous_const.add ((continuous_const.mul continuous_id').smul continuous_const)
  have hDF : ContDiff ℝ 2 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hDF1 : Continuous (fderiv ℝ F) := (hF.of_le (by norm_num)).continuous_fderiv one_ne_zero
  have hDF2 : Continuous (fderiv ℝ (fderiv ℝ F)) := hDF.continuous_fderiv (by norm_num)
  have hx_c : ContinuousOn (x ε) (Set.Icc 0 1) := fun t ht ↦
    (hx_ode ε hε' t ht).1.continuousAt.continuousWithinAt
  have hi_Fx : IntervalIntegrable (fun χ ↦ F (x ε χ)) volume 0 1 :=
    ((hF.continuous.comp_continuousOn hx_c).mono
      (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hi_I0 : IntervalIntegrable (fun χ ↦ F (x₀ χ)) volume 0 1 :=
    (hF.continuous.comp hx0_c).intervalIntegrable 0 1
  have hi_I1 : IntervalIntegrable (fun χ ↦ fderiv ℝ F (x₀ χ) (y₁ χ)) volume 0 1 :=
    (((hDF1.comp hx0_c).continuousOn.clm_apply hy₁_cont).mono
      (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hi_I2 : IntervalIntegrable (fun χ ↦ fderiv ℝ F (x₀ χ) (y₂ χ) +
      (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) (x₀ χ) (y₁ χ) (y₁ χ)) volume 0 1 :=
    ((((hDF1.comp hx0_c).continuousOn.clm_apply hy₂_cont).add
      ((continuousOn_const (c := (1 / 2 : ℝ))).smul
        (((hDF2.comp hx0_c).continuousOn.clm_apply hy₁_cont).clm_apply
          hy₁_cont))).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  let J := ∫ χ in (0 : ℝ)..(1 : ℝ), F (x ε χ)
  have hJ_bd : ‖J‖ ≤ M₀ := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := M₀) fun χ hχ ↦ ?_).trans_eq (by simp)
    rw [Set.uIoc_of_le zero_le_one] at hχ
    exact (hz_bd _ (hx_bd ε hε_b χ ⟨hχ.1.le, hχ.2⟩).2).1
  have hJ_rem : ‖J - (I₀ + ε • I₁ + ε ^ 2 • I₂)‖ ≤ B_int * ε ^ 3 := by
    have hcomb : J - (I₀ + ε • I₁ + ε ^ 2 • I₂) = ∫ χ in (0 : ℝ)..(1 : ℝ),
        (F (x ε χ) - (F (x₀ χ) + ε • fderiv ℝ F (x₀ χ) (y₁ χ) +
          ε ^ 2 • (fderiv ℝ F (x₀ χ) (y₂ χ) +
            (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) (x₀ χ) (y₁ χ) (y₁ χ)))) := by
      dsimp [J, I₀, I₁, I₂]
      have hi_eI1 : IntervalIntegrable (fun χ ↦ ε • fderiv ℝ F (x₀ χ) (y₁ χ)) volume 0 1 :=
        hi_I1.smul ε
      have hi_eI2 : IntervalIntegrable (fun χ ↦ ε ^ 2 • (fderiv ℝ F (x₀ χ) (y₂ χ) +
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) (x₀ χ) (y₁ χ) (y₁ χ))) volume 0 1 :=
        hi_I2.smul (ε ^ 2)
      rw [← intervalIntegral.integral_smul ε, ← intervalIntegral.integral_smul (ε ^ 2),
        ← intervalIntegral.integral_add hi_I0 hi_eI1,
        ← intervalIntegral.integral_add (hi_I0.add hi_eI1) hi_eI2,
        ← intervalIntegral.integral_sub hi_Fx ((hi_I0.add hi_eI1).add hi_eI2)]
    rw [hcomb]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := B_int * ε ^ 3) fun χ hχ ↦ ?_).trans_eq (by simp)
    rw [Set.uIoc_of_le zero_le_one] at hχ
    have hχ' : χ ∈ Set.Icc (0 : ℝ) 1 := ⟨hχ.1.le, hχ.2⟩
    let h := x ε χ - x₀ χ
    let rx := (ε ^ 3)⁻¹ • (x ε χ - (x₀ χ + ε • y₁ χ + ε ^ 2 • y₂ χ))
    have hrx_bd' : ‖rx‖ ≤ C_x := by
      simp only [rx, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (pow_pos hε.1 3)]
      exact (mul_le_mul_of_nonneg_left (hx_exp ε hε' χ hχ')
        (inv_nonneg.mpr (pow_pos hε.1 3).le)).trans_eq (by field_simp [hε.1.ne'])
    have hh_eq : h = ε • y₁ χ + ε ^ 2 • y₂ χ + ε ^ 3 • rx := by
      simp only [h, rx, smul_inv_smul₀ (pow_pos hε.1 3).ne']; module
    have hh_bd : ‖h‖ ≤ K_h * ε := (hx_bd ε hε_b χ hχ').1
    have hx_ball : x₀ χ + h ∈ Metric.closedBall 0 R := by
      rw [show x₀ χ + h = x ε χ by dsimp [h]; module]
      exact (hx_bd ε hε_b χ hχ').2
    have ht1_0 := taylor_order3_bound hF (fun z hz ↦ (hz_bd z hz).2.2.2) (hx0_R χ hχ') hx_ball
    rw [show x₀ χ + h = x ε χ by dsimp [h]; module] at ht1_0
    have ht1 : ‖F (x ε χ) - F (x₀ χ) - fderiv ℝ F (x₀ χ) h -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) (x₀ χ) h h‖ ≤ M₃ * K_h ^ 3 * ε ^ 3 :=
      ht1_0.trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hh_bd 3) hM₃).trans_eq (by ring))
    have ht2 : ‖fderiv ℝ F (x₀ χ) h -
        (ε • fderiv ℝ F (x₀ χ) (y₁ χ) + ε ^ 2 • fderiv ℝ F (x₀ χ) (y₂ χ))‖ ≤ M₁ * C_x * ε ^ 3 := by
      rw [show fderiv ℝ F (x₀ χ) h -
          (ε • fderiv ℝ F (x₀ χ) (y₁ χ) + ε ^ 2 • fderiv ℝ F (x₀ χ) (y₂ χ)) =
          ε ^ 3 • fderiv ℝ F (x₀ χ) rx by
        rw [hh_eq, ContinuousLinearMap.map_add, ContinuousLinearMap.map_add,
          ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
        module, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hε.1 3)]
      exact (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hz_bd _ (hx0_R χ hχ')).2.1 hrx_bd' (norm_nonneg _) hM₁))
        (pow_pos hε.1 3).le).trans_eq (by ring)
    have hd_bd : ‖h - ε • y₁ χ‖ ≤ (B_y2 + C_x) * ε ^ 2 := by
      rw [show h - ε • y₁ χ = ε ^ 2 • (y₂ χ + ε • rx) by rw [hh_eq]; module,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
      have h2c : ‖y₂ χ + ε • rx‖ ≤ B_y2 + C_x := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
        have hrx1 : ε * ‖rx‖ ≤ C_x :=
          (mul_le_mul_of_nonneg_left hrx_bd' hε.1.le).trans (mul_le_of_le_one_left hCx hε1.le)
        exact add_le_add (hy_bd χ hχ').2 hrx1
      exact (mul_le_mul_of_nonneg_left h2c (sq_nonneg ε)).trans_eq (by ring)
    have hbil : fderiv ℝ (fderiv ℝ F) (x₀ χ) h h -
        ε ^ 2 • fderiv ℝ (fderiv ℝ F) (x₀ χ) (y₁ χ) (y₁ χ) =
        fderiv ℝ (fderiv ℝ F) (x₀ χ) (h - ε • y₁ χ) h +
          fderiv ℝ (fderiv ℝ F) (x₀ χ) (ε • y₁ χ) (h - ε • y₁ χ) := by
      have h1 : fderiv ℝ (fderiv ℝ F) (x₀ χ) h = fderiv ℝ (fderiv ℝ F) (x₀ χ) (h - ε • y₁ χ) +
          fderiv ℝ (fderiv ℝ F) (x₀ χ) (ε • y₁ χ) := by
        rw [← ContinuousLinearMap.map_add]; congr 1; module
      have h2 : (fderiv ℝ (fderiv ℝ F) (x₀ χ) (ε • y₁ χ)) h =
          (fderiv ℝ (fderiv ℝ F) (x₀ χ) (ε • y₁ χ)) (h - ε • y₁ χ) +
            (fderiv ℝ (fderiv ℝ F) (x₀ χ) (ε • y₁ χ)) (ε • y₁ χ) := by
        rw [← ContinuousLinearMap.map_add]; congr 1; module
      rw [h1, add_apply, h2]; simp only [map_smul, smul_apply, smul_smul, ← sq]; module
    have ht3 : ‖(1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) (x₀ χ) h h -
        ε ^ 2 • ((1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) (x₀ χ) (y₁ χ) (y₁ χ))‖ ≤
        (1 / 2 : ℝ) * M₂ * (B_y2 + C_x) * (K_h + B_y1) * ε ^ 3 := by
      rw [show (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) (x₀ χ) h h -
          ε ^ 2 • ((1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) (x₀ χ) (y₁ χ) (y₁ χ)) =
          (1 / 2 : ℝ) • (fderiv ℝ (fderiv ℝ F) (x₀ χ) h h -
            ε ^ 2 • fderiv ℝ (fderiv ℝ F) (x₀ χ) (y₁ χ) (y₁ χ)) by module,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hbil]
      have hM2_x := (hz_bd _ (hx0_R χ hχ')).2.2.1
      have h1norm : ‖ε • y₁ χ‖ ≤ ε * B_y1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
        exact mul_le_mul_of_nonneg_left (hy_bd χ hχ').1 hε.1.le
      have ha1 : ‖fderiv ℝ (fderiv ℝ F) (x₀ χ) (h - ε • y₁ χ) h‖ ≤
          M₂ * ((B_y2 + C_x) * ε ^ 2) * (K_h * ε) :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hM2_x hd_bd (norm_nonneg _) hM₂))
          hh_bd (norm_nonneg _) (mul_nonneg hM₂ (mul_nonneg (add_nonneg hBy2_0 hCx) (sq_nonneg ε))))
      have ha2 : ‖fderiv ℝ (fderiv ℝ F) (x₀ χ) (ε • y₁ χ) (h - ε • y₁ χ)‖ ≤
          M₂ * (ε * B_y1) * ((B_y2 + C_x) * ε ^ 2) :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hM2_x h1norm (norm_nonneg _) hM₂))
          hd_bd (norm_nonneg _) (mul_nonneg hM₂ (mul_nonneg hε.1.le hBy1_0)))
      exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ha1 ha2))
        (by norm_num)).trans_eq (by ring)
    rw [show F (x ε χ) - (F (x₀ χ) + ε • fderiv ℝ F (x₀ χ) (y₁ χ) +
          ε ^ 2 • (fderiv ℝ F (x₀ χ) (y₂ χ) +
            (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) (x₀ χ) (y₁ χ) (y₁ χ))) =
        (F (x ε χ) - F (x₀ χ) - fderiv ℝ F (x₀ χ) h -
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) (x₀ χ) h h) +
        (fderiv ℝ F (x₀ χ) h -
          (ε • fderiv ℝ F (x₀ χ) (y₁ χ) + ε ^ 2 • fderiv ℝ F (x₀ χ) (y₂ χ))) +
        ((1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) (x₀ χ) h h -
          ε ^ 2 • ((1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) (x₀ χ) (y₁ χ) (y₁ χ))) by module]
    exact (norm_add3_le _ _ _).trans ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq
      (by dsimp [B_int]; ring))
  have hI0_eq : L • I₀ = infVectorRayIntegral F x_in τ L := by
    rw [infVectorRayIntegral_apply, intervalIntegral_comp_const_mul' _ hL.ne']
    congr 1
    exact intervalIntegral.integral_congr fun χ _ ↦ by simp only [x₀, unperturbedChord_apply]
  have hI1_eq : L • I₁ =
      ∫ s in (0 : ℝ)..L, fderiv ℝ F (x_in + s • τ) (pertY1 F x_in τ L δU (s / L)) := by
    rw [intervalIntegral_comp_const_mul' (fun s ↦ fderiv ℝ F (x_in + s • τ)
        (pertY1 F x_in τ L δU (s / L))) hL.ne']
    congr 1; refine intervalIntegral.integral_congr fun χ hχ ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hχ
    rw [mul_div_cancel_left₀ χ hL.ne', ← hy₁_eq χ hχ]; simp only [x₀, unperturbedChord_apply]
  have hI2_eq : L • I₂ = ∫ s in (0 : ℝ)..L,
      fderiv ℝ F (x_in + s • τ) (pertY2 F x_in τ L m δU (s / L)) +
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) (x_in + s • τ)
          (pertY1 F x_in τ L δU (s / L)) (pertY1 F x_in τ L δU (s / L)) := by
    rw [intervalIntegral_comp_const_mul' (fun s ↦ fderiv ℝ F (x_in + s • τ)
        (pertY2 F x_in τ L m δU (s / L)) + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) (x_in + s • τ)
          (pertY1 F x_in τ L δU (s / L)) (pertY1 F x_in τ L δU (s / L))) hL.ne']
    congr 1; refine intervalIntegral.integral_congr fun χ hχ ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hχ
    rw [mul_div_cancel_left₀ χ hL.ne', ← hy₁_eq χ hχ, ← hy₂_eq χ hχ]
    simp only [x₀, unperturbedChord_apply]
  have hQ_eq : L • I₁ + c₁ • I₀ = pertQ F x_in τ L m δU := by
    rw [pertQ_apply, ← hT₁_eq, ← hI1_eq, ← hI0_eq, smul_smul, div_mul_cancel₀ _ hL.ne']
  have hP_eq : L • I₂ + c₁ • I₁ + c₂ • I₀ = pertP F x_in τ n L m δU := by
    rw [pertP_apply, ← hT₁_eq, ← hT₂_eq, ← hI2_eq, ← hI1_eq, ← hI0_eq, smul_smul, smul_smul,
      div_mul_cancel₀ _ hL.ne', div_mul_cancel₀ _ hL.ne']
  rw [← hI0_eq, ← hQ_eq, ← hP_eq, hvT]
  change ‖(L + ε * c₁ + ε ^ 2 * c₂ + ε ^ 3 * (Real.sqrt (δU / m) * rT)) • J -
      (L • I₀ + ε • (L • I₁ + c₁ • I₀) + ε ^ 2 • (L • I₂ + c₁ • I₁ + c₂ • I₀))‖ ≤ C * ε ^ 3
  rw [show (L + ε * c₁ + ε ^ 2 * c₂ + ε ^ 3 * (Real.sqrt (δU / m) * rT)) • J -
      (L • I₀ + ε • (L • I₁ + c₁ • I₀) + ε ^ 2 • (L • I₂ + c₁ • I₁ + c₂ • I₀)) =
      (L + ε * c₁ + ε ^ 2 * c₂) • (J - (I₀ + ε • I₁ + ε ^ 2 • I₂)) +
        (ε ^ 3 * (Real.sqrt (δU / m) * rT)) • J +
        ε ^ 3 • (c₁ • I₂ + c₂ • I₁ + ε • (c₂ • I₂)) by
    simp only [add_smul, smul_add, smul_sub, smul_smul]; module]
  have hb1 : ‖(L + ε * c₁ + ε ^ 2 * c₂) • (J - (I₀ + ε • I₁ + ε ^ 2 • I₂))‖ ≤
      (L + |c₁| + |c₂|) * (B_int * ε ^ 3) := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul ((abs_add3_le _ _ _).trans ?_) hJ_rem (norm_nonneg _) (by positivity)
    simp only [abs_mul, abs_of_pos hL, abs_of_pos hε.1, abs_of_nonneg (sq_nonneg ε)]
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith [hε.1]
    exact add_le_add (add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hε1.le))
      (mul_le_of_le_one_left (abs_nonneg _) hε2)
  have hb2 : ‖(ε ^ 3 * (Real.sqrt (δU / m) * rT)) • J‖ ≤
      Real.sqrt (δU / m) * C_T * M₀ * ε ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hε.1 3), abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hbd_coef : 0 ≤ ε ^ 3 * (Real.sqrt (δU / m) * C_T) :=
      mul_nonneg (pow_pos hε.1 3).le (mul_nonneg (Real.sqrt_nonneg _) hCT)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hrT_bd (Real.sqrt_nonneg _)) (pow_pos hε.1 3).le)
      hJ_bd (norm_nonneg _) hbd_coef).trans_eq (by ring)
  have hb3 : ‖ε ^ 3 • (c₁ • I₂ + c₂ • I₁ + ε • (c₂ • I₂))‖ ≤
      (|c₁| * ‖I₂‖ + |c₂| * ‖I₁‖ + |c₂| * ‖I₂‖) * ε ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hε.1 3)]
    have hsum : ‖c₁ • I₂ + c₂ • I₁ + ε • (c₂ • I₂)‖ ≤
        |c₁| * ‖I₂‖ + |c₂| * ‖I₁‖ + |c₂| * ‖I₂‖ := by
      refine (norm_add3_le _ _ _).trans ?_
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
      exact add_le_add (add_le_add le_rfl le_rfl)
        (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hε1.le)
    exact (mul_le_mul_of_nonneg_left hsum (pow_pos hε.1 3).le).trans_eq (by ring)
  exact (norm_add3_le _ _ _).trans ((add_le_add (add_le_add hb1 hb2) hb3).trans_eq
    (by dsimp [C]; ring))

/-- Non-vacuity witness for `pert_Jv_expansion` on a nonzero constant normal force
$\mathbf{F} \equiv \mathbf{n}(0)$ with $m = 1$, $\delta U = 1$, $L = 1$. -/
theorem exists_pert_Jv_expansion_witness :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ unitNormal 0
    let x_in : EuclideanSpace ℝ (Fin 2) := 0
    let τ := unitTangent 0; let n := unitNormal 0
    let L : ℝ := 1; let m : ℝ := 1; let δU : ℝ := 1; let ε₀ : ℝ := 1 / 2
    let y₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun χ ↦ ((χ ^ 2 - χ) / 2) • n
    let y₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let T₀ : ℝ := 1; let T₁ : ℝ := 0; let T₂ : ℝ := 1 / 8
    F 0 ≠ 0 ∧ pertP F x_in τ n L m δU ≠ 0 ∧
      0 < m ∧ 0 < δU ∧ 0 < L ∧ 0 < ε₀ ∧
      ‖n‖ = 1 ∧ ‖τ‖ = 1 ∧ ⟪n, τ⟫_ℝ = 0 ∧
      ContDiff ℝ 3 F ∧
      ContinuousOn y₁ (Set.Icc 0 1) ∧ ContinuousOn y₂ (Set.Icc 0 1) ∧
      ∃ (C_x C_T : ℝ) (x : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ → ℝ),
        (∀ ε ∈ Set.Ioo 0 ε₀, x ε 0 = x_in ∧ x ε 1 = x_in + L • τ) ∧
        (∀ ε ∈ Set.Ioo 0 ε₀, ∀ χ ∈ Set.Icc (0 : ℝ) 1,
          DifferentiableAt ℝ (x ε) χ ∧
            HasDerivAt (deriv (x ε)) ((T ε ^ 2 * m⁻¹) • F (x ε χ)) χ) ∧
        (∀ ε ∈ Set.Ioo 0 ε₀, 0 < T ε) ∧
        (∀ ε ∈ Set.Ioo 0 ε₀,
          ‖(T ε)⁻¹ • deriv (x ε) 0‖ = Real.sqrt (δU / (m * ε))) ∧
        (∀ ε ∈ Set.Ioo 0 ε₀, ∀ χ ∈ Set.Icc (0 : ℝ) 1,
          ‖x ε χ - (unperturbedChord x_in τ L χ + ε • y₁ χ + ε ^ 2 • y₂ χ)‖ ≤
            C_x * ε ^ 3) ∧
        (∀ ε ∈ Set.Ioo 0 ε₀,
          |T ε - Real.sqrt ε * (T₀ + ε * T₁ + ε ^ 2 * T₂)| ≤ C_T * ε ^ (7 / 2 : ℝ)) ∧
        (∀ χ ∈ Set.Icc (0 : ℝ) 1, y₁ χ = pertY1 F x_in τ L δU χ) ∧
        T₀ = pertZeroOrderTime m δU L ∧
        T₁ = pertT1 F x_in τ L m δU ∧
        (∀ χ ∈ Set.Icc (0 : ℝ) 1, y₂ χ = pertY2 F x_in τ L m δU χ) ∧
        T₂ = pertT2 F x_in τ n L m δU ∧
        ∃ ε₁ ∈ Set.Ioo 0 ε₀, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Ioo 0 ε₁,
          ‖(Real.sqrt (δU / (m * ε)) * T ε) • (∫ χ in (0 : ℝ)..(1 : ℝ), F (x ε χ)) -
            (infVectorRayIntegral F x_in τ L + ε • pertQ F x_in τ L m δU +
              ε ^ 2 • pertP F x_in τ n L m δU)‖ ≤ C * ε ^ 3 := by
  intro F x_in τ n L m δU ε₀ y₁ y₂ T₀ T₁ T₂
  let u : ℝ → ℝ := fun ε ↦ Real.sqrt (1 - ε ^ 2)
  let T : ℝ → ℝ := fun ε ↦ Real.sqrt ε * Real.sqrt (2 / (1 + u ε))
  let x : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun ε χ ↦
    unperturbedChord x_in τ L χ + ((T ε ^ 2 / 2) * (χ ^ 2 - χ)) • n
  have hε₀ : 0 < ε₀ := by norm_num
  have hn : ‖n‖ = 1 := norm_unitNormal 0
  have hτ : ‖τ‖ = 1 := norm_unitTangent 0
  have hnt : ⟪n, τ⟫_ℝ = 0 := inner_unitNormal_unitTangent 0
  have hn0 : n ≠ 0 := by intro h; rw [h, norm_zero] at hn; norm_num at hn
  have hF_cd : ContDiff ℝ 3 F := contDiff_const
  have hy₁_cont : ContinuousOn y₁ (Set.Icc 0 1) :=
    (((continuous_id'.pow 2).sub continuous_id').div_const 2).continuousOn.smul continuousOn_const
  have hy₂_cont : ContinuousOn y₂ (Set.Icc 0 1) := continuousOn_const
  have hu_pos : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < u ε ∧ u ε ≤ 1 := fun ε hε ↦ by
    have h1 : 0 < 1 - ε ^ 2 := by nlinarith [hε.1, hε.2]
    have h2 : 1 - ε ^ 2 ≤ 1 := by linarith [sq_nonneg ε]
    exact ⟨Real.sqrt_pos.mpr h1, Real.sqrt_le_one.mpr h2⟩
  have hT_pos : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < T ε := fun ε hε ↦
    mul_pos (Real.sqrt_pos.mpr hε.1)
      (Real.sqrt_pos.mpr (div_pos two_pos (by linarith [(hu_pos ε hε).1])))
  have hT_sq : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), T ε ^ 2 = 2 * ε / (1 + u ε) := fun ε hε ↦ by
    have h1u : 0 < 1 + u ε := by linarith [(hu_pos ε hε).1]
    dsimp [T]; rw [mul_pow, Real.sq_sqrt hε.1.le, Real.sq_sqrt (div_pos two_pos h1u).le]; ring
  have hT_inv_sum : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (T ε)⁻¹ ^ 2 + (T ε / 2) ^ 2 = 1 / ε := fun ε hε ↦ by
    have h1u : 0 < 1 + u ε := by linarith [(hu_pos ε hε).1]
    have hsq := hT_sq ε hε
    have hu2 : u ε ^ 2 = 1 - ε ^ 2 := Real.sq_sqrt (by nlinarith [hε.1, hε.2])
    have hinv : (T ε)⁻¹ ^ 2 = (1 + u ε) / (2 * ε) := by
      rw [inv_pow, hsq]; field_simp [hε.1.ne', h1u.ne']
    have hdir : (T ε / 2) ^ 2 = (1 - u ε) / (2 * ε) := by
      rw [div_pow, hsq]; field_simp [hε.1.ne', h1u.ne']; nlinarith [hu2]
    rw [hinv, hdir]; field_simp [hε.1.ne']; ring
  have hderiv : ∀ ε χ, HasDerivAt (x ε) (τ + ((T ε ^ 2) * (χ - 1 / 2)) • n) χ := fun ε χ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ unperturbedChord x_in τ L s) τ χ := by
      simp only [unperturbedChord_def, x_in, L, one_mul, zero_add]
      simpa using (hasDerivAt_id' χ).smul_const τ
    have h2 : HasDerivAt (fun s : ℝ ↦ ((T ε ^ 2 / 2) * (s ^ 2 - s)) • n)
        (((T ε ^ 2) * (χ - 1 / 2)) • n) χ := by
      have hd :=
        (((hasDerivAt_pow 2 χ).sub (hasDerivAt_id' χ)).const_mul (T ε ^ 2 / 2)).smul_const n
      convert hd using 1; congr 1; ring
    exact h1.add h2
  have hx_bdy : ∀ ε ∈ Set.Ioo 0 ε₀, x ε 0 = x_in ∧ x ε 1 = x_in + L • τ := fun ε _ ↦
    ⟨by simp [x, x_in], by simp [x, x_in, L]⟩
  have hx_ode : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ χ ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (x ε) χ ∧ HasDerivAt (deriv (x ε)) ((T ε ^ 2 * m⁻¹) • F (x ε χ)) χ := by
    intro ε hε χ _
    refine ⟨(hderiv ε χ).differentiableAt, ?_⟩
    have heq : deriv (x ε) = fun s : ℝ ↦ τ + ((T ε ^ 2) * (s - 1 / 2)) • n :=
      funext fun s ↦ (hderiv ε s).deriv
    rw [heq]
    have hd : HasDerivAt (fun s : ℝ ↦ τ + ((T ε ^ 2) * (s - 1 / 2)) • n) (T ε ^ 2 • n) χ := by
      have hsub : HasDerivAt (fun s : ℝ ↦ (T ε ^ 2) * (s - 1 / 2)) (T ε ^ 2) χ := by
        simpa using ((hasDerivAt_id' χ).sub_const (1 / 2 : ℝ)).const_mul (T ε ^ 2)
      simpa using (hsub.smul_const n).const_add τ
    simpa [F, n, m] using hd
  have hspeed : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ‖(T ε)⁻¹ • deriv (x ε) 0‖ = Real.sqrt (δU / (m * ε)) := fun ε hε ↦ by
    have hTp := hT_pos ε hε
    rw [(hderiv ε 0).deriv, show (T ε ^ 2 * ((0 : ℝ) - 1 / 2)) = -(T ε ^ 2 / 2) by ring,
      smul_add, smul_smul, mul_neg, neg_smul, ← sub_eq_add_neg,
      show (T ε)⁻¹ * (T ε ^ 2 / 2) = T ε / 2 by field_simp [hTp.ne']]
    have hsq : ‖(T ε)⁻¹ • τ - (T ε / 2) • n‖ ^ 2 = δU / (m * ε) := by
      rw [norm_sub_sq_real, inner_smul_left, inner_smul_right,
        show ⟪τ, n⟫_ℝ = ⟪n, τ⟫_ℝ from real_inner_comm _ _, hnt, mul_zero, mul_zero,
        norm_smul, norm_smul, hτ, hn, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, mul_zero, sub_zero, hT_inv_sum ε hε]
      simp [δU, m]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hT2_err : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), |T ε ^ 2 - ε| ≤ ε ^ 3 := fun ε hε ↦ by
    have hu := hu_pos ε hε
    have h1u : 1 ≤ 1 + u ε := by linarith [hu.1]
    have hu2 : 1 - u ε ^ 2 = ε ^ 2 := by
      rw [show u ε ^ 2 = 1 - ε ^ 2 from Real.sq_sqrt (by nlinarith [hε.1, hε.2])]; ring
    have heq : T ε ^ 2 - ε = ε ^ 3 / (1 + u ε) ^ 2 := by
      rw [hT_sq ε hε]
      have h : 2 * ε / (1 + u ε) - ε = ε * (1 - u ε) / (1 + u ε) := by field_simp [h1u]; ring
      rw [h, show 1 - u ε = (1 - u ε ^ 2) / (1 + u ε) by field_simp [h1u]; ring, hu2]
      field_simp [h1u]
    rw [heq, abs_of_nonneg (div_nonneg (pow_pos hε.1 3).le (sq_nonneg _))]
    exact div_le_self (pow_pos hε.1 3).le (by nlinarith)
  have hx_exp : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ χ ∈ Set.Icc (0 : ℝ) 1,
      ‖x ε χ - (unperturbedChord x_in τ L χ + ε • y₁ χ + ε ^ 2 • y₂ χ)‖ ≤ 1 * ε ^ 3 := by
    intro ε hε χ hχ
    rw [show x ε χ - (unperturbedChord x_in τ L χ + ε • y₁ χ + ε ^ 2 • y₂ χ) =
        ((T ε ^ 2 - ε) * ((χ ^ 2 - χ) / 2)) • n by
      simp only [x, y₁, y₂, smul_zero, add_zero, smul_smul]; module,
      norm_smul, hn, mul_one, Real.norm_eq_abs, abs_mul]
    have hχb : |(χ ^ 2 - χ) / 2| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [hχ.1, hχ.2]
    exact (mul_le_mul (hT2_err ε hε) hχb (abs_nonneg _) (pow_pos hε.1 3).le).trans_eq (by ring)
  have hT_exp : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      |T ε - Real.sqrt ε * (T₀ + ε * T₁ + ε ^ 2 * T₂)| ≤ 1 * ε ^ (7 / 2 : ℝ) := by
    intro ε hε
    have hu := hu_pos ε hε
    have h1u : 1 ≤ 1 + u ε := by linarith [hu.1]
    have hu2 : 1 - u ε ^ 2 = ε ^ 2 := by
      rw [show u ε ^ 2 = 1 - ε ^ 2 from Real.sq_sqrt (by nlinarith [hε.1, hε.2])]; ring
    let A := Real.sqrt (2 / (1 + u ε)); let B := 1 + ε ^ 2 / 8
    have hA : 1 ≤ A := Real.one_le_sqrt.mpr ((le_div_iff₀ (by linarith)).mpr (by linarith [hu.2]))
    have hAB : 2 ≤ A + B := by dsimp [B]; linarith [sq_nonneg ε]
    have hA2 : A ^ 2 = 1 + ε ^ 2 / (1 + u ε) ^ 2 := by
      dsimp [A]; rw [Real.sq_sqrt (div_pos two_pos (by linarith)).le]
      field_simp [h1u]
      linarith [hu2]
    have hdiff_sq : |A ^ 2 - B ^ 2| ≤ (65 / 64 : ℝ) * ε ^ 4 := by
      have h4 : 4 - (1 + u ε) ^ 2 = ε ^ 2 * (3 + u ε) / (1 + u ε) := by
        field_simp [h1u]; linear_combination hu2 * (3 + u ε)
      have heq : A ^ 2 - B ^ 2 = ε ^ 4 * ((3 + u ε) / (4 * (1 + u ε) ^ 3) - 1 / 64) := by
        rw [hA2]; dsimp [B]
        have h' : ε ^ 2 / (1 + u ε) ^ 2 - ε ^ 2 / 4 =
            ε ^ 2 * (4 - (1 + u ε) ^ 2) / (4 * (1 + u ε) ^ 2) := by field_simp [h1u]
        rw [show (1 + ε ^ 2 / (1 + u ε) ^ 2) - (1 + ε ^ 2 / 8) ^ 2 =
            (ε ^ 2 / (1 + u ε) ^ 2 - ε ^ 2 / 4) - ε ^ 4 / 64 by ring, h', h4]
        field_simp [h1u]
      rw [heq, abs_mul, abs_of_nonneg (pow_pos hε.1 4).le]
      have h3u : |(3 + u ε) / (4 * (1 + u ε) ^ 3) - 1 / 64| ≤ 65 / 64 := by
        have hp1 : 0 ≤ (3 + u ε) / (4 * (1 + u ε) ^ 3) := by positivity
        have hp2 : (3 + u ε) / (4 * (1 + u ε) ^ 3) ≤ 1 := by
          rw [div_le_one (by positivity)]
          nlinarith [hu.1, hu.2, sq_nonneg (1 + u ε)]
        rw [abs_le]; constructor <;> linarith
      exact (mul_le_mul_of_nonneg_left h3u (pow_pos hε.1 4).le).trans_eq (by ring)
    have hAB_diff : |A - B| ≤ ε ^ 3 := by
      have hmul : |A - B| * (A + B) = |A ^ 2 - B ^ 2| := by
        rw [← abs_of_pos (by linarith : 0 < A + B), ← abs_mul,
          show (A - B) * (A + B) = A ^ 2 - B ^ 2 by ring]
      have h2_bd : 2 * |A - B| ≤ |A - B| * (A + B) :=
        (mul_le_mul_of_nonneg_right hAB (abs_nonneg _)).trans_eq (mul_comm _ _)
      have h1 : |A - B| ≤ (65 / 128 : ℝ) * ε ^ 4 := by linarith
      have h2 : (65 / 128 : ℝ) * ε ^ 4 ≤ ε ^ 3 := by nlinarith [hε.1, hε.2, pow_pos hε.1 3]
      exact h1.trans h2
    have hTeq : T ε - Real.sqrt ε * (T₀ + ε * T₁ + ε ^ 2 * T₂) = Real.sqrt ε * (A - B) := by
      dsimp [T, A, B, T₀, T₁, T₂]; ring
    have hrp : Real.sqrt ε * ε ^ 3 = 1 * ε ^ (7 / 2 : ℝ) := by
      rw [one_mul, Real.sqrt_eq_rpow, ← Real.rpow_natCast ε 3, ← Real.rpow_add hε.1]; norm_num
    rw [hTeq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg ε), ← hrp]
    exact mul_le_mul_of_nonneg_left hAB_diff (Real.sqrt_nonneg ε)
  obtain ⟨hy₁, hT₀, hT₁, hy₂, hT₂, ε₁, hε₁, C, hC, hJv⟩ := pert_Jv_expansion (x_in := x_in)
    (τ := τ) (n := n) (L := L) (m := m) (δU := δU) (ε₀ := ε₀) (C_x := 1) (C_T := 1)
    (T₀ := T₀) (T₁ := T₁) (T₂ := T₂) (x := x) (y₁ := y₁) (y₂ := y₂) (T := T)
    one_pos one_pos one_pos hε₀ hn hτ hnt hF_cd hy₁_cont hy₂_cont
    hx_bdy hx_ode hT_pos hspeed hx_exp hT_exp
  have hP_ne : pertP F x_in τ n L m δU ≠ 0 := by
    have hI0 : infVectorRayIntegral F x_in τ L = n := by
      rw [infVectorRayIntegral_apply]; simp [F, n, L]
    have hDF0 : ∀ z v, fderiv ℝ F z v = 0 := fun z v ↦ by rw [fderiv_const_apply, zero_apply]
    have hD2F0 : ∀ z u v, fderiv ℝ (fderiv ℝ F) z u v = 0 := fun z u v ↦ by
      have hfd : fderiv ℝ F = fun _ ↦
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
        funext fun _ ↦ fderiv_const_apply (unitNormal 0)
      rw [hfd, fderiv_const_apply, zero_apply, zero_apply]
    rw [pertP_apply]
    simp only [hDF0, hD2F0, smul_zero, add_zero, intervalIntegral.integral_zero, zero_add, hI0,
      ← hT₂]
    simp only [T₂, m, δU, L, div_one, Real.sqrt_one, one_mul]
    exact smul_ne_zero (by norm_num) hn0
  exact ⟨hn0, hP_ne, one_pos, one_pos, one_pos, hε₀, hn, hτ, hnt, hF_cd, hy₁_cont, hy₂_cont,
    1, 1, x, T, hx_bdy, hx_ode, hT_pos, hspeed, hx_exp, hT_exp, hy₁, hT₀, hT₁, hy₂, hT₂,
    ε₁, hε₁, C, hC, hJv⟩

end SecondOrderExpansion

end Papers.arxiv_2608_13105
