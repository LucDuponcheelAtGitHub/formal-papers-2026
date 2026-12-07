module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roozbeh Gharakhloo, Nicholas S. Witte, "The
   $2j-k$ and $j-2k$ Bi-orthogonal Polynomials on the Unit Circle: Further Properties and
   Riemann-Hilbert Characterizations", arXiv:2607.00231, https://arxiv.org/abs/2607.00231.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00231.YRHPForward

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Uniqueness, Column Symmetry, and Large-$z$ Orthogonality for the $2j-k$ RHP

Determinant identity $\det \boldsymbol{Y}_m \equiv 1$, uniqueness of solutions to
`IsYRHPSolutionCore`, the $\boldsymbol{L}(z)$ column-intertwining symmetry
$\boldsymbol{Y}_m(z; r) = \boldsymbol{Y}_m(-z; r) \boldsymbol{L}(z)$, and extraction of
$2j-k$ slanted orthogonality from large-$z$ decay of scalar Riemann--Hilbert jump problems,
following Gharakhloo and Witte (`arXiv:2607.00231v1`). All results are proved under standard
Lean axioms.

## Main declarations

* `isYRHPSolutionCore_det_eq_one`, `isYRHPSolutionCore_unique`, `isYRHPSolution_det_eq_one`,
  `isYRHPSolution_unique`, `isYRHPSolutionCore_perturb_row`: Lemma 1
  and row-perturbation stability.
* `isYRHPSolutionCore_intertwine`, `isYRHPSolutionCore_eq_neg_mul_matrixL`,
  `isYRHPSolutionCore_col_one_eq`, `isYRHPSolutionCore_col_one_even`,
  `isYRHPSolutionCore_col_two_even`: Lemma 2.
* `eqOn_circleCauchyTransform_of_slanted_jump`, `circleSlantedPairingPQ_of_jump_decay`,
  `large_z_gives_P_orthogonality`, `slantedKernel_cauchy_props`:
  Lemma 13 and subleading Cauchy-kernel bounds.

## Source correspondence

* Section 1 Lemmas 1 and 2;
  Section 6.2 Lemma 13.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_00231

open Asymptotics Bornology Filter MeasureTheory Metric Set Topology

/-! ### Elementary Helpers for Cobounded Decay, Matrix Regularity, and Hölder Weights -/

section Helpers

private lemma circleMap_zero_one_eq_exp' (θ : ℝ) :
    circleMap (0 : ℂ) 1 θ = Complex.exp (Complex.I * θ) := by
  simp [circleMap, mul_comm]

private lemma exp_I_mul_mem_sphere' (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma exp_I_mul_ne_zero' (θ : ℝ) : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 :=
  Complex.exp_ne_zero _

private lemma continuous_exp_I_mul' :
    Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma continuousOn_of_holder_sphere {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α) :
    ContinuousOn w (sphere (0 : ℂ) 1) := by
  have hH0 : 0 ≤ H := by
    have h := hwH 1 (by simp) (-1) (by simp)
    have hn : (0 : ℝ) < ‖(1 : ℂ) - (-1)‖ ^ α := by
      rw [show (1 : ℂ) - (-1) = 2 by ring, Complex.norm_ofNat]; positivity
    nlinarith [norm_nonneg (w 1 - w (-1))]
  rw [Metric.continuousOn_iff]; intro η hη ε hε
  refine ⟨(ε / (H + 1)) ^ (1 / α), Real.rpow_pos_of_pos (by positivity) _, fun ζ hζ hd ↦ ?_⟩
  rw [dist_eq_norm] at hd ⊢
  calc ‖w ζ - w η‖ ≤ (H + 1) * ‖ζ - η‖ ^ α := (hwH ζ hζ η hη).trans (by gcongr; linarith)
    _ < (H + 1) * ((ε / (H + 1)) ^ (1 / α)) ^ α :=
        mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (norm_nonneg _) hd hα) (by linarith)
    _ = ε := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
        field_simp [(by linarith : (0 : ℝ) < H + 1).ne']

private lemma circleIntegrable_of_holder_sphere {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α) :
    CircleIntegrable w 0 1 :=
  (continuousOn_of_holder_sphere hα hwH).circleIntegrable (by norm_num)

private lemma eventually_norm_gt_cobounded (R : ℝ) :
    ∀ᶠ z : ℂ in cobounded ℂ, R < ‖z‖ := by
  filter_upwards [isBounded_def.mp
    (isBounded_closedBall : Bornology.IsBounded (closedBall (0 : ℂ) R))] with z hz
  simpa [mem_compl_iff, mem_closedBall_zero_iff, not_le] using hz

private lemma eventually_ne_zero_cobounded : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := by
  filter_upwards [eventually_norm_gt_cobounded 1] with z hz
  exact norm_pos_iff.mp (zero_lt_one.trans hz)

private lemma eventually_notMem_sphere_cobounded :
    ∀ᶠ z : ℂ in cobounded ℂ, z ∉ sphere (0 : ℂ) 1 := by
  filter_upwards [eventually_norm_gt_cobounded 1] with z hz
  simp [hz.ne']

private lemma tendsto_zpow_neg_cobounded {k : ℤ} (hk : k < 0) :
    Tendsto (fun z : ℂ ↦ z ^ k) (cobounded ℂ) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  have hR : 1 ≤ max (1 : ℝ) (N : ℝ) := le_max_left _ _
  filter_upwards [eventually_norm_gt_cobounded (max 1 (N : ℝ))] with z hz
  have hz1 : 1 < ‖z‖ := lt_of_le_of_lt hR hz
  have hzpos : 0 < ‖z‖ := zero_lt_one.trans hz1
  rw [dist_zero_right, norm_zpow]
  have hle1 : ‖z‖ ^ k ≤ ‖z‖ ^ (-1 : ℤ) := zpow_le_zpow_right₀ hz1.le (by omega)
  rw [zpow_neg_one] at hle1
  have hltN : (N : ℝ) < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hz
  have hNpos : (0 : ℝ) < N := lt_trans (inv_pos.mpr hε) hN
  have hinv : ‖z‖⁻¹ < ε := by
    calc ‖z‖⁻¹ < (N : ℝ)⁻¹ := inv_strictAnti₀ hNpos hltN
      _ < ε := (inv_lt_comm₀ hε hNpos).mp hN
  exact hle1.trans_lt hinv

private lemma tendsto_zero_of_isBigO_zpow {f : ℂ → ℂ} {k : ℤ} (hk : k < 0)
    (hf : f =O[cobounded ℂ] (fun z : ℂ ↦ z ^ k)) :
    Tendsto f (cobounded ℂ) (nhds 0) := by
  rw [← Asymptotics.isLittleO_one_iff ℂ]
  have hk0 : (fun z : ℂ ↦ z ^ k) =o[cobounded ℂ] (fun _ : ℂ ↦ (1 : ℂ)) := by
    rw [Asymptotics.isLittleO_one_iff]
    exact tendsto_zpow_neg_cobounded hk
  exact hf.trans_isLittleO hk0

private lemma isBigO_cobounded_comp_neg {f g : ℂ → ℂ}
    (hf : f =O[cobounded ℂ] g) :
    (fun z ↦ f (-z)) =O[cobounded ℂ] (fun z ↦ g (-z)) := by
  rw [Asymptotics.isBigO_iff] at hf ⊢
  obtain ⟨c, hc⟩ := hf
  obtain ⟨s, hs, hcs⟩ := hc.exists_mem
  have hb : Bornology.IsBounded sᶜ := isBounded_def.mpr (by simpa only [compl_compl] using hs)
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb
  refine ⟨c, ?_⟩
  filter_upwards [eventually_norm_gt_cobounded R] with z hz
  have hmem : -z ∈ s := by
    by_contra h
    have hle := hR (-z) h
    rw [norm_neg] at hle
    linarith
  exact hcs (-z) hmem

private lemma matrix3_det_differentiableOn {M : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {s : Set ℂ}
    (hM : ∀ i j : Fin 3, DifferentiableOn ℂ (fun z ↦ M z i j) s) :
    DifferentiableOn ℂ (fun z ↦ (M z).det) s := by
  simp_rw [Matrix.det_fin_three]
  exact (((((((hM 0 0).mul (hM 1 1)).mul (hM 2 2)).sub
    (((hM 0 0).mul (hM 1 2)).mul (hM 2 1))).sub
    (((hM 0 1).mul (hM 1 0)).mul (hM 2 2))).add
    (((hM 0 1).mul (hM 1 2)).mul (hM 2 0))).add
    (((hM 0 2).mul (hM 1 0)).mul (hM 2 1))).sub
    (((hM 0 2).mul (hM 1 1)).mul (hM 2 0))

private lemma matrix3_det_continuousOn {M : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {s : Set ℂ}
    (hM : ContinuousOn M s) :
    ContinuousOn (fun z ↦ (M z).det) s := by
  have hE : ∀ i j : Fin 3, ContinuousOn (fun z ↦ M z i j) s := fun i j ↦
    (continuousOn_pi.mp (continuousOn_pi.mp hM i) j)
  simp_rw [Matrix.det_fin_three]
  exact (((((((hE 0 0).mul (hE 1 1)).mul (hE 2 2)).sub
    (((hE 0 0).mul (hE 1 2)).mul (hE 2 1))).sub
    (((hE 0 1).mul (hE 1 0)).mul (hE 2 2))).add
    (((hE 0 1).mul (hE 1 2)).mul (hE 2 0))).add
    (((hE 0 2).mul (hE 1 0)).mul (hE 2 1))).sub
    (((hE 0 2).mul (hE 1 1)).mul (hE 2 0))

private lemma matrix3_det_tendsto {M : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {L : Filter ℂ}
    {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : ∀ i j : Fin 3, Tendsto (fun z ↦ M z i j) L (nhds (A i j))) :
    Tendsto (fun z ↦ (M z).det) L (nhds A.det) := by
  simp_rw [Matrix.det_fin_three]
  exact (((((((hM 0 0).mul (hM 1 1)).mul (hM 2 2)).sub
    (((hM 0 0).mul (hM 1 2)).mul (hM 2 1))).sub
    (((hM 0 1).mul (hM 1 0)).mul (hM 2 2))).add
    (((hM 0 1).mul (hM 1 2)).mul (hM 2 0))).add
    (((hM 0 2).mul (hM 1 0)).mul (hM 2 1))).sub
    (((hM 0 2).mul (hM 1 1)).mul (hM 2 0))

private lemma matrix3_adjugate_differentiableOn {M : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {s : Set ℂ}
    (hM : ∀ i j : Fin 3, DifferentiableOn ℂ (fun z ↦ M z i j) s) (i j : Fin 3) :
    DifferentiableOn ℂ (fun z ↦ (M z).adjugate i j) s := by
  simp_rw [Matrix.adjugate_apply]
  refine matrix3_det_differentiableOn fun a b ↦ ?_
  by_cases ha : a = j
  · subst ha; simpa only [Matrix.updateRow_self] using differentiableOn_const _
  · simpa only [Matrix.updateRow_ne ha] using hM a b

private lemma matrix3_adjugate_continuousOn {M : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {s : Set ℂ}
    (hM : ContinuousOn M s) :
    ContinuousOn (fun z ↦ (M z).adjugate) s := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  simp_rw [Matrix.adjugate_apply]
  refine matrix3_det_continuousOn (continuousOn_pi.mpr fun a ↦ continuousOn_pi.mpr fun b ↦ ?_)
  by_cases ha : a = j
  · subst ha; simpa only [Matrix.updateRow_self] using continuousOn_const
  · simpa only [Matrix.updateRow_ne ha] using continuousOn_pi.mp (continuousOn_pi.mp hM a) b

private lemma matrix3_adjugate_tendsto {M : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {L : Filter ℂ}
    {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : ∀ i j : Fin 3, Tendsto (fun z ↦ M z i j) L (nhds (A i j))) (i j : Fin 3) :
    Tendsto (fun z ↦ (M z).adjugate i j) L (nhds (A.adjugate i j)) := by
  simp_rw [Matrix.adjugate_apply]
  refine matrix3_det_tendsto fun a b ↦ ?_
  by_cases ha : a = j
  · subst ha; simpa only [Matrix.updateRow_self] using tendsto_const_nhds
  · simpa only [Matrix.updateRow_ne ha] using hM a b

private lemma matrix_inv_eq_adjugate_of_det_eq_one {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hdet : A.det = 1) : A⁻¹ = A.adjugate :=
  Matrix.inv_eq_right_inv (by rw [Matrix.mul_adjugate, hdet, one_smul])

private lemma matrix_mul_differentiableOn {M N : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {s : Set ℂ}
    (hM : ∀ i j : Fin 3, DifferentiableOn ℂ (fun z ↦ M z i j) s)
    (hN : ∀ i j : Fin 3, DifferentiableOn ℂ (fun z ↦ N z i j) s) (i j : Fin 3) :
    DifferentiableOn ℂ (fun z ↦ (M z * N z) i j) s := by
  simp_rw [Matrix.mul_apply]
  exact DifferentiableOn.fun_sum fun k _ ↦ (hM i k).mul (hN k j)

private lemma matrix_mul_continuousOn {M N : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {s : Set ℂ}
    (hM : ContinuousOn M s) (hN : ContinuousOn N s) :
    ContinuousOn (fun z ↦ M z * N z) s := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  simp_rw [Matrix.mul_apply]
  exact continuousOn_finsetSum Finset.univ fun k _ ↦
    (continuousOn_pi.mp (continuousOn_pi.mp hM i) k).mul
      (continuousOn_pi.mp (continuousOn_pi.mp hN k) j)

end Helpers

/-! ### Lemma 1: Determinant One and Uniqueness -/

section YUniqueness

private lemma isYRHPSolutionCore_det_eq_one_full {w : ℂ → ℂ} {m : ℕ} {r : ℤ}
    {Y Yp Ym : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hY : IsYRHPSolutionCore w m r Y)
    (hYp_cont : ContinuousOn Yp (closedBall (0 : ℂ) 1)) (hYp_eq : EqOn Yp Y (ball (0 : ℂ) 1))
    (hYm_cont : ContinuousOn Ym (ball (0 : ℂ) 1)ᶜ) (hYm_eq : EqOn Ym Y (closedBall (0 : ℂ) 1)ᶜ)
    (hjump : ∀ ζ ∈ sphere (0 : ℂ) 1, Yp ζ = Ym ζ * jumpMatrixY w m r ζ) :
    (∀ z ∉ sphere (0 : ℂ) 1, (Y z).det = 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, (Yp z).det = 1) ∧
      (∀ z ∈ (ball (0 : ℂ) 1)ᶜ, (Ym z).det = 1) := by
  rw [IsYRHPSolutionCore_def] at hY
  rcases hY with ⟨_, hdiff, _, hO⟩
  have hF_diff : DifferentiableOn ℂ (fun z ↦ (Y z).det) (sphere (0 : ℂ) 1)ᶜ :=
    matrix3_det_differentiableOn hdiff
  have hFp_cont : ContinuousOn (fun z ↦ (Yp z).det) (closedBall (0 : ℂ) 1) :=
    matrix3_det_continuousOn hYp_cont
  have hFm_cont : ContinuousOn (fun z ↦ (Ym z).det) (ball (0 : ℂ) 1)ᶜ :=
    matrix3_det_continuousOn hYm_cont
  have hFp_eq : EqOn (fun z ↦ (Yp z).det) (fun z ↦ (Y z).det) (ball (0 : ℂ) 1) :=
    fun z hz ↦ congrArg Matrix.det (hYp_eq hz)
  have hFm_eq : EqOn (fun z ↦ (Ym z).det) (fun z ↦ (Y z).det) (closedBall (0 : ℂ) 1)ᶜ :=
    fun z hz ↦ congrArg Matrix.det (hYm_eq hz)
  have hdet_jump : EqOn (fun z ↦ (Yp z).det) (fun z ↦ (Ym z).det) (sphere (0 : ℂ) 1) := by
    intro ζ hζ
    dsimp only
    rw [hjump ζ hζ, Matrix.det_mul, jumpMatrixY_det, mul_one]
  obtain ⟨hE_diff, hE_off⟩ := Complex.differentiable_piecewise_sphere
    hF_diff hFp_cont hFp_eq hFm_cont hFm_eq hdet_jump
  let E : ℂ → ℂ := fun z ↦ if ‖z‖ ≤ 1 then (Yp z).det else (Ym z).det
  have hW_lim : ∀ i j : Fin 3,
      Tendsto (fun z : ℂ ↦ (Y z * (matrixLambda m z)⁻¹) i j) (cobounded ℂ)
        (nhds ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)) := fun i j ↦ by
    have h1 := tendsto_zero_of_isBigO_zpow (by norm_num : (-2 : ℤ) < 0) (hO i j)
    have h2 : Tendsto (fun z : ℂ ↦ (1 + z⁻¹ • matrixY1Inf) i j) (cobounded ℂ)
        (nhds ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)) := by
      have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) (cobounded ℂ) (nhds 0) := by
        simpa only [zpow_neg_one] using tendsto_zpow_neg_cobounded (by norm_num : (-1 : ℤ) < 0)
      simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
        tendsto_const_nhds.add (hinv.mul_const (matrixY1Inf i j))
    simpa only [Matrix.sub_apply, sub_add_cancel, zero_add] using h1.add h2
  have hE_lim : Tendsto E (cocompact ℂ) (nhds 1) := by
    rw [← Metric.cobounded_eq_cocompact]
    have hWdet : Tendsto (fun z : ℂ ↦ (Y z * (matrixLambda m z)⁻¹).det) (cobounded ℂ) (nhds 1) := by
      simpa only [Matrix.det_one] using matrix3_det_tendsto hW_lim
    refine hWdet.congr' ?_
    filter_upwards [eventually_ne_zero_cobounded, eventually_notMem_sphere_cobounded] with z hz0 hzs
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, matrixLambda_det m hz0, Ring.inverse_one, mul_one]
    exact (hE_off hzs).symm
  have hE1 : ∀ z : ℂ, E z = 1 := fun z ↦ hE_diff.apply_eq_of_tendsto_cocompact z hE_lim
  refine ⟨fun z hz ↦ (hE_off hz).symm.trans (hE1 z), fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hle : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    simpa only [E, hle, ↓reduceIte] using hE1 z
  · rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
    rcases eq_or_lt_of_le hz with h1 | hgt
    · have hmem : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr h1.symm
      have hd := hdet_jump hmem; dsimp only at hd; rw [← hd]
      simpa only [E, h1.symm, le_rfl, ↓reduceIte] using hE1 z
    · have hf := hFm_eq (by rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; exact hgt)
      dsimp only at hf; rw [hf]
      exact (hE_off (by simp [hgt.ne'])).symm.trans (hE1 z)

/-- Lemma 1 (part 1): any solution to `IsYRHPSolutionCore` has
determinant identically equal to `1` on `(Metric.sphere 0 1)ᶜ`. -/
theorem isYRHPSolutionCore_det_eq_one {w : ℂ → ℂ} {m : ℕ} {r : ℤ}
    {Y : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hY : IsYRHPSolutionCore w m r Y) :
    ∀ z ∉ sphere (0 : ℂ) 1, (Y z).det = 1 := by
  have hY' := hY
  rw [IsYRHPSolutionCore_def] at hY'
  rcases hY' with ⟨_, _, ⟨Yp, Ym, hYp_c, hYp_e, hYm_c, hYm_e, hj⟩, _⟩
  exact (isYRHPSolutionCore_det_eq_one_full hY hYp_c hYp_e hYm_c hYm_e hj).1

/-- Corollary of `isYRHPSolutionCore_det_eq_one` for full `IsYRHPSolution`. -/
theorem isYRHPSolution_det_eq_one {w : ℂ → ℂ} {m : ℕ} {r : ℤ}
    {Y : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hY : IsYRHPSolution w m r Y) :
    ∀ z ∉ sphere (0 : ℂ) 1, (Y z).det = 1 :=
  isYRHPSolutionCore_det_eq_one hY.toCore

/-- Lemma 1 (part 2): solutions to `IsYRHPSolutionCore` are unique on
`(Metric.sphere 0 1)ᶜ`. -/
theorem isYRHPSolutionCore_unique {w : ℂ → ℂ} {m : ℕ} {r : ℤ}
    {Y₁ Y₂ : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (h₁ : IsYRHPSolutionCore w m r Y₁) (h₂ : IsYRHPSolutionCore w m r Y₂) :
    Set.EqOn Y₁ Y₂ (sphere (0 : ℂ) 1)ᶜ := by
  have h₁' := h₁; have h₂' := h₂
  rw [IsYRHPSolutionCore_def] at h₁' h₂'
  rcases h₁' with ⟨_, hdiff₁, ⟨Yp₁, Ym₁, hYp₁_c, hYp₁_e, hYm₁_c, hYm₁_e, hj₁⟩, hO₁⟩
  rcases h₂' with ⟨_, hdiff₂, ⟨Yp₂, Ym₂, hYp₂_c, hYp₂_e, hYm₂_c, hYm₂_e, hj₂⟩, hO₂⟩
  obtain ⟨hdetY₂, hdetYp₂, hdetYm₂⟩ :=
    isYRHPSolutionCore_det_eq_one_full h₂ hYp₂_c hYp₂_e hYm₂_c hYm₂_e hj₂
  let Q : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun z ↦ Y₁ z * (Y₂ z).adjugate
  let Qp : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun z ↦ Yp₁ z * (Yp₂ z).adjugate
  let Qm : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun z ↦ Ym₁ z * (Ym₂ z).adjugate
  have hQ_diff : ∀ i j : Fin 3, DifferentiableOn ℂ (fun z ↦ Q z i j) (sphere (0 : ℂ) 1)ᶜ :=
    matrix_mul_differentiableOn hdiff₁ (matrix3_adjugate_differentiableOn hdiff₂)
  have hQp_cont : ContinuousOn Qp (closedBall (0 : ℂ) 1) :=
    matrix_mul_continuousOn hYp₁_c (matrix3_adjugate_continuousOn hYp₂_c)
  have hQm_cont : ContinuousOn Qm (ball (0 : ℂ) 1)ᶜ :=
    matrix_mul_continuousOn hYm₁_c (matrix3_adjugate_continuousOn hYm₂_c)
  have hQjump : ∀ ζ ∈ sphere (0 : ℂ) 1, Qp ζ = Qm ζ := fun ζ hζ ↦ by
    have hζp : ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr
      (mem_sphere_zero_iff_norm.mp hζ).le
    have hζm : ζ ∈ (ball (0 : ℂ) 1)ᶜ := by
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
      exact (mem_sphere_zero_iff_norm.mp hζ).ge
    have hinv_p : (Yp₂ ζ).adjugate = (Yp₂ ζ)⁻¹ :=
      (matrix_inv_eq_adjugate_of_det_eq_one (hdetYp₂ ζ hζp)).symm
    have hinv_m : (Ym₂ ζ).adjugate = (Ym₂ ζ)⁻¹ :=
      (matrix_inv_eq_adjugate_of_det_eq_one (hdetYm₂ ζ hζm)).symm
    have hJinv : jumpMatrixY w m r ζ * (jumpMatrixY w m r ζ)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (by rw [jumpMatrixY_det]; exact isUnit_one)
    have hinv_prod : (Ym₂ ζ * jumpMatrixY w m r ζ)⁻¹ = (jumpMatrixY w m r ζ)⁻¹ * (Ym₂ ζ)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (jumpMatrixY w m r ζ), hJinv, Matrix.one_mul,
        Matrix.mul_nonsing_inv _ (by rw [hdetYm₂ ζ hζm]; exact isUnit_one)]
    dsimp only [Qp, Qm]
    rw [hinv_p, hinv_m, hj₁ ζ hζ, hj₂ ζ hζ, hinv_prod, Matrix.mul_assoc,
      ← Matrix.mul_assoc (jumpMatrixY w m r ζ), hJinv, Matrix.one_mul]
  have hW_lim : ∀ (Y : ℂ → Matrix (Fin 3) (Fin 3) ℂ),
      (∀ i j : Fin 3, (fun z : ℂ ↦ (Y z * (matrixLambda m z)⁻¹ - (1 + z⁻¹ • matrixY1Inf)) i j)
        =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 : ℤ))) →
      ∀ i j : Fin 3, Tendsto (fun z : ℂ ↦ (Y z * (matrixLambda m z)⁻¹) i j) (cobounded ℂ)
        (nhds ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)) := fun Y hO i j ↦ by
    have h1 := tendsto_zero_of_isBigO_zpow (by norm_num : (-2 : ℤ) < 0) (hO i j)
    have h2 : Tendsto (fun z : ℂ ↦ (1 + z⁻¹ • matrixY1Inf) i j) (cobounded ℂ)
        (nhds ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)) := by
      have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) (cobounded ℂ) (nhds 0) := by
        simpa only [zpow_neg_one] using tendsto_zpow_neg_cobounded (by norm_num : (-1 : ℤ) < 0)
      simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
        tendsto_const_nhds.add (hinv.mul_const (matrixY1Inf i j))
    simpa only [Matrix.sub_apply, sub_add_cancel, zero_add] using h1.add h2
  have hW₁_lim := hW_lim Y₁ hO₁
  have hW₂_lim := hW_lim Y₂ hO₂
  have hQ_lim : ∀ i j : Fin 3,
      Tendsto (fun z : ℂ ↦ Q z i j) (cobounded ℂ)
        (nhds ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)) := fun i j ↦ by
    have hmul_lim : Tendsto (fun z : ℂ ↦
        ((Y₁ z * (matrixLambda m z)⁻¹) * (Y₂ z * (matrixLambda m z)⁻¹).adjugate) i j)
        (cobounded ℂ) (nhds ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)) := by
      have h1 : (1 : Matrix (Fin 3) (Fin 3) ℂ) i j =
          ((1 : Matrix (Fin 3) (Fin 3) ℂ) * (1 : Matrix (Fin 3) (Fin 3) ℂ).adjugate) i j := by
        simp
      rw [h1, Matrix.mul_apply]
      simp_rw [Matrix.mul_apply]
      exact tendsto_finsetSum Finset.univ fun k _ ↦
        (hW₁_lim i k).mul (matrix3_adjugate_tendsto hW₂_lim k j)
    refine hmul_lim.congr' ?_
    filter_upwards [eventually_ne_zero_cobounded, eventually_notMem_sphere_cobounded] with z hz0 hzs
    have hLunit : IsUnit (matrixLambda m z).det := by rw [matrixLambda_det m hz0]; exact isUnit_one
    have hW₂det : (Y₂ z * (matrixLambda m z)⁻¹).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, matrixLambda_det m hz0, Ring.inverse_one,
        mul_one, hdetY₂ z hzs]
    have hinv2 : (Y₂ z * (matrixLambda m z)⁻¹).adjugate =
        matrixLambda m z * (Y₂ z).adjugate := by
      rw [← matrix_inv_eq_adjugate_of_det_eq_one hW₂det,
        ← matrix_inv_eq_adjugate_of_det_eq_one (hdetY₂ z hzs)]
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (matrixLambda m z)⁻¹,
        Matrix.nonsing_inv_mul _ hLunit, Matrix.one_mul,
        Matrix.mul_nonsing_inv _ (by rw [hdetY₂ z hzs]; exact isUnit_one)]
    rw [hinv2, Matrix.mul_assoc, ← Matrix.mul_assoc (matrixLambda m z)⁻¹,
      Matrix.nonsing_inv_mul _ hLunit, Matrix.one_mul]
  have hQ_eq : ∀ z ∉ sphere (0 : ℂ) 1, Q z = 1 := by
    have hent : ∀ i j : Fin 3, ∀ z ∉ sphere (0 : ℂ) 1,
        Q z i j = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j := fun i j ↦ by
      obtain ⟨hE_diff, hE_off⟩ := Complex.differentiable_piecewise_sphere
        (hQ_diff i j) (continuousOn_pi.mp (continuousOn_pi.mp hQp_cont i) j)
        (fun z hz ↦ by dsimp only [Qp, Q]; rw [hYp₁_e hz, hYp₂_e hz])
        (continuousOn_pi.mp (continuousOn_pi.mp hQm_cont i) j)
        (fun z hz ↦ by dsimp only [Qm, Q]; rw [hYm₁_e hz, hYm₂_e hz])
        (fun ζ hζ ↦ congrFun (congrFun (hQjump ζ hζ) i) j)
      let E : ℂ → ℂ := fun z ↦ if ‖z‖ ≤ 1 then Qp z i j else Qm z i j
      have hE_lim : Tendsto E (cocompact ℂ) (nhds ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)) := by
        rw [← Metric.cobounded_eq_cocompact]
        refine (hQ_lim i j).congr' ?_
        filter_upwards [eventually_notMem_sphere_cobounded] with z hz
        exact (hE_off hz).symm
      intro z hz
      exact (hE_off hz).symm.trans (hE_diff.apply_eq_of_tendsto_cocompact z hE_lim)
    intro z hz; ext i j; exact hent i j z hz
  intro z hz
  have hq : Y₁ z * (Y₂ z).adjugate = 1 := hQ_eq z hz
  calc Y₁ z = (Y₁ z * (Y₂ z).adjugate) * Y₂ z := by
        rw [Matrix.mul_assoc, Matrix.adjugate_mul, hdetY₂ z hz, one_smul, Matrix.mul_one]
    _ = Y₂ z := by rw [hq, Matrix.one_mul]

/-- Corollary of `isYRHPSolutionCore_unique` for full `IsYRHPSolution`. -/
theorem isYRHPSolution_unique {w : ℂ → ℂ} {m : ℕ} {r : ℤ}
    {Y₁ Y₂ : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (h₁ : IsYRHPSolution w m r Y₁) (h₂ : IsYRHPSolution w m r Y₂) :
    Set.EqOn Y₁ Y₂ (sphere (0 : ℂ) 1)ᶜ :=
  isYRHPSolutionCore_unique h₁.toCore h₂.toCore

/-- Row-perturbation stability for `IsYRHPSolutionCore`: replacing row `t₀` by a linear
combination of rows plus `(h, oddPartQuot h, z ^ d * G)` preserves `IsYRHPSolutionCore` whenever
the perturbed row satisfies the large-$z$ normalization. -/
theorem isYRHPSolutionCore_perturb_row {w : ℂ → ℂ} {m : ℕ} {r : ℤ}
    {Y Yp Ym : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (hm : 1 ≤ m)
    (hdiff : ∀ i j : Fin 3, DifferentiableOn ℂ (fun z ↦ Y z i j) (sphere (0 : ℂ) 1)ᶜ)
    (hYp_c : ContinuousOn Yp (closedBall (0 : ℂ) 1)) (hYp_e : EqOn Yp Y (ball (0 : ℂ) 1))
    (hYm_c : ContinuousOn Ym (ball (0 : ℂ) 1)ᶜ) (hYm_e : EqOn Ym Y (closedBall (0 : ℂ) 1)ᶜ)
    (hY_jump : ∀ ζ ∈ sphere (0 : ℂ) 1, Yp ζ = Ym ζ * jumpMatrixY w m r ζ)
    (hY_O : ∀ i j : Fin 3,
      (fun z : ℂ ↦ (Y z * (matrixLambda m z)⁻¹ - (1 + z⁻¹ • matrixY1Inf)) i j)
        =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 : ℤ)))
    (t₀ : Fin 3) (a₀ a₁ a₂ ε : ℂ) (h : Polynomial ℂ) (n d : ℕ)
    (hnd : 2 * (n : ℤ) - (d : ℤ) = 4 * (m : ℤ) - 4)
    {G Gp Gm : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (sphere (0 : ℂ) 1)ᶜ)
    (hGp_c : ContinuousOn Gp (closedBall (0 : ℂ) 1)) (hGp_e : EqOn Gp G (ball (0 : ℂ) 1))
    (hGm_c : ContinuousOn Gm (ball (0 : ℂ) 1)ᶜ) (hGm_e : EqOn Gm G (closedBall (0 : ℂ) 1)ᶜ)
    (hG_jump : ∀ ζ ∈ sphere (0 : ℂ) 1, Gp ζ - Gm ζ = ζ ^ (-2 * (n : ℤ) - r) *
      (h.eval ζ * w ζ + (-1 : ℂ) ^ r * h.eval (-ζ) * w (-ζ)))
    (Ytilde : ℂ → Matrix (Fin 3) (Fin 3) ℂ)
    (hYt_eq : ∀ z i j, Ytilde z i j = if i = t₀ then
      (a₀ * Y z 0 j + a₁ * Y z 1 j + a₂ * Y z 2 j) +
        ε * match j with | 0 => h.eval z | 1 => (oddPartQuot h).eval z | 2 => z ^ d * G z
      else Y z i j)
    (hOt0 : ∀ j : Fin 3,
      (fun z : ℂ ↦ (Ytilde z * (matrixLambda m z)⁻¹ - (1 + z⁻¹ • matrixY1Inf)) t₀ j)
        =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 : ℤ))) :
    IsYRHPSolutionCore w m r Ytilde := by
  let Ytp : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun z ↦ Matrix.of fun i j : Fin 3 ↦
    if i = t₀ then (a₀ * Yp z 0 j + a₁ * Yp z 1 j + a₂ * Yp z 2 j) +
      ε * match j with | 0 => h.eval z | 1 => (oddPartQuot h).eval z | 2 => z ^ d * Gp z
    else Yp z i j
  let Ytm : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun z ↦ Matrix.of fun i j : Fin 3 ↦
    if i = t₀ then (a₀ * Ym z 0 j + a₁ * Ym z 1 j + a₂ * Ym z 2 j) +
      ε * match j with | 0 => h.eval z | 1 => (oddPartQuot h).eval z | 2 => z ^ d * Gm z
    else Ym z i j
  rw [IsYRHPSolutionCore_def]
  refine ⟨hm, ?_, ⟨Ytp, Ytm, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j
    have heq : (fun z ↦ Ytilde z i j) = fun z ↦ if i = t₀ then
        (a₀ * Y z 0 j + a₁ * Y z 1 j + a₂ * Y z 2 j) +
          ε * match j with | 0 => h.eval z | 1 => (oddPartQuot h).eval z | 2 => z ^ d * G z
        else Y z i j := funext fun z ↦ hYt_eq z i j
    rw [heq]
    by_cases hi : i = t₀
    · simp only [hi, ↓reduceIte]
      refine ((((differentiableOn_const _).mul (hdiff 0 j)).add
        ((differentiableOn_const _).mul (hdiff 1 j))).add
        ((differentiableOn_const _).mul (hdiff 2 j))).add ((differentiableOn_const _).mul ?_)
      fin_cases j
      · exact h.differentiableOn
      · exact (oddPartQuot h).differentiableOn
      · exact (differentiable_pow d).differentiableOn.mul hG
    · simp only [hi, ↓reduceIte]; exact hdiff i j
  · refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    have hYpE : ∀ a b : Fin 3, ContinuousOn (fun z ↦ Yp z a b) (closedBall (0 : ℂ) 1) :=
      fun a b ↦ continuousOn_pi.mp (continuousOn_pi.mp hYp_c a) b
    simp only [Ytp, Matrix.of_apply]
    by_cases hi : i = t₀
    · simp only [hi, ↓reduceIte]
      refine ((((continuousOn_const.mul (hYpE 0 j)).add
        (continuousOn_const.mul (hYpE 1 j))).add
        (continuousOn_const.mul (hYpE 2 j))).add (continuousOn_const.mul ?_))
      fin_cases j
      · exact h.differentiable.continuous.continuousOn
      · exact (oddPartQuot h).differentiable.continuous.continuousOn
      · exact (continuous_pow d).continuousOn.mul hGp_c
    · simp only [hi, ↓reduceIte]; exact hYpE i j
  · intro z hz; ext i j
    simp only [Ytp, Matrix.of_apply, hYt_eq z i j]
    split_ifs
    · simp only [hYp_e hz, hGp_e hz]
    · exact hYp_e hz ▸ rfl
  · refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    have hYmE : ∀ a b : Fin 3, ContinuousOn (fun z ↦ Ym z a b) (ball (0 : ℂ) 1)ᶜ :=
      fun a b ↦ continuousOn_pi.mp (continuousOn_pi.mp hYm_c a) b
    simp only [Ytm, Matrix.of_apply]
    by_cases hi : i = t₀
    · simp only [hi, ↓reduceIte]
      refine ((((continuousOn_const.mul (hYmE 0 j)).add
        (continuousOn_const.mul (hYmE 1 j))).add
        (continuousOn_const.mul (hYmE 2 j))).add (continuousOn_const.mul ?_))
      fin_cases j
      · exact h.differentiable.continuous.continuousOn
      · exact (oddPartQuot h).differentiable.continuous.continuousOn
      · exact (continuous_pow d).continuousOn.mul hGm_c
    · simp only [hi, ↓reduceIte]; exact hYmE i j
  · intro z hz; ext i j
    simp only [Ytm, Matrix.of_apply, hYt_eq z i j]
    split_ifs
    · simp only [hYm_e hz, hGm_e hz]
    · exact hYm_e hz ▸ rfl
  · intro ζ hζ
    have hζ0 : ζ ≠ 0 :=
      norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hζ]; exact zero_lt_one)
    have hrow : ∀ r₀ : Fin 3, Yp ζ r₀ 0 = Ym ζ r₀ 0 ∧ Yp ζ r₀ 1 = Ym ζ r₀ 1 ∧
        Yp ζ r₀ 2 = Ym ζ r₀ 0 * jumpJ1 w m r ζ + Ym ζ r₀ 1 * jumpJ2 w m r ζ + Ym ζ r₀ 2 := by
      intro r₀
      have h0 := congrFun (congrFun (hY_jump ζ hζ) r₀) 0
      have h1 := congrFun (congrFun (hY_jump ζ hζ) r₀) 1
      have h2 := congrFun (congrFun (hY_jump ζ hζ) r₀) 2
      simp only [Matrix.mul_apply, Fin.sum_univ_three, jumpMatrixY_apply] at h0 h1 h2
      exact ⟨by linear_combination h0, by linear_combination h1, by linear_combination h2⟩
    have hGp_eq : ζ ^ d * Gp ζ =
        h.eval ζ * jumpJ1 w m r ζ + (oddPartQuot h).eval ζ * jumpJ2 w m r ζ + ζ ^ d * Gm ζ := by
      have hexp1 : ζ ^ d * ζ ^ (-2 * (n : ℤ) - r) = ζ ^ (-4 * (m : ℤ) - r + 4) := by
        rw [← zpow_natCast ζ d, ← zpow_add₀ hζ0]; congr 1; omega
      have hexp2 : ζ ^ (-4 * (m : ℤ) - r + 5) * ζ⁻¹ = ζ ^ (-4 * (m : ℤ) - r + 4) := by
        rw [← zpow_neg_one, ← zpow_add₀ hζ0]; congr 1; ring
      have hpowr : (-1 : ℂ) ^ (r + 1) = -((-1 : ℂ) ^ r) := by
        rw [zpow_add₀ (by norm_num), zpow_one]; ring
      have hdiff_g : ζ ^ d * (Gp ζ - Gm ζ) =
          h.eval ζ * jumpJ1 w m r ζ + (oddPartQuot h).eval ζ * jumpJ2 w m r ζ := by
        rw [hG_jump ζ hζ, oddPartQuot_eval_eq_sub_div h hζ0, jumpJ1_def, jumpJ2_def,
          ← mul_assoc (ζ ^ d), hexp1,
          show (h.eval ζ - h.eval (-ζ)) / (2 * ζ) *
            (2 * (-1 : ℂ) ^ (r + 1) * ζ ^ (-4 * (m : ℤ) - r + 5) * w (-ζ)) =
            (h.eval ζ - h.eval (-ζ)) * (-1 : ℂ) ^ (r + 1) *
              (ζ ^ (-4 * (m : ℤ) - r + 5) * ζ⁻¹) * w (-ζ) by field_simp [hζ0],
          hexp2, hpowr]
        ring
      linear_combination hdiff_g
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Ytp, Ytm, Matrix.of_apply, jumpMatrixY_apply]
    by_cases hi : i = t₀
    · simp only [hi, ↓reduceIte]
      fin_cases j
      · simp [(hrow 0).1, (hrow 1).1, (hrow 2).1]
      · simp [(hrow 0).2.1, (hrow 1).2.1, (hrow 2).2.1]
      · simp [(hrow 0).2.2, (hrow 1).2.2, (hrow 2).2.2, hGp_eq]; ring
    · simp only [hi, ↓reduceIte]
      fin_cases j
      · simp [(hrow i).1]
      · simp [(hrow i).2.1]
      · simp [(hrow i).2.2]
  · intro i j
    by_cases hi : i = t₀
    · subst hi; exact hOt0 j
    · refine (hY_O i j).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [eventually_ne_zero_cobounded] with z hz0
      simp [Matrix.mul_apply, Fin.sum_univ_three, matrixLambda_inv m hz0, hYt_eq z i, hi]

end YUniqueness

/-! ### Lemma 2: Column Symmetry via `matrixL` -/

section YColumnSymmetry

/-- The intertwined matrix `z ↦ Y (-z) * matrixL z` also solves `IsYRHPSolutionCore`. -/
theorem isYRHPSolutionCore_intertwine {w : ℂ → ℂ} {m : ℕ} {r : ℤ}
    {Y : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hY : IsYRHPSolutionCore w m r Y) :
    IsYRHPSolutionCore w m r (fun z ↦ Y (-z) * matrixL z) := by
  rw [IsYRHPSolutionCore_def] at hY ⊢
  rcases hY with ⟨hm, hdiff, ⟨Yp, Ym, hYp_c, hYp_e, hYm_c, hYm_e, hj⟩, hO⟩
  have hneg_sphere : ∀ {z : ℂ}, z ∉ sphere (0 : ℂ) 1 → -z ∉ sphere (0 : ℂ) 1 := by
    intro z hz; simpa [mem_sphere_zero_iff_norm] using hz
  have hL_diff : ∀ i j : Fin 3, DifferentiableOn ℂ (fun z ↦ matrixL z i j) (sphere (0 : ℂ) 1)ᶜ :=
    fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp only [matrixL_apply]
      · exact differentiableOn_const _
      · exact differentiableOn_const _
      · exact differentiableOn_const _
      · exact differentiableOn_id.const_mul 2
      · exact differentiableOn_const _
      · exact differentiableOn_const _
      · exact differentiableOn_const _
      · exact differentiableOn_const _
      · exact differentiableOn_const _
  have hL_cont : Continuous (fun z ↦ matrixL z) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [matrixL_apply]
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const.mul continuous_id
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  refine ⟨hm, ?_, ?_, ?_⟩
  · refine matrix_mul_differentiableOn (fun i j ↦ ?_) hL_diff
    exact (hdiff i j).comp differentiable_neg.differentiableOn fun z hz ↦ hneg_sphere hz
  · refine ⟨fun z ↦ Yp (-z) * matrixL z, fun z ↦ Ym (-z) * matrixL z, ?_, ?_, ?_, ?_, ?_⟩
    · exact matrix_mul_continuousOn
        (hYp_c.comp continuous_neg.continuousOn fun z hz ↦ by
          simpa [mem_closedBall_zero_iff] using hz)
        hL_cont.continuousOn
    · intro z hz
      have hnz : -z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
      simp only [hYp_e hnz]
    · exact matrix_mul_continuousOn
        (hYm_c.comp continuous_neg.continuousOn fun z hz ↦ by
          simpa [mem_compl_iff, mem_ball_zero_iff] using hz)
        hL_cont.continuousOn
    · intro z hz
      have hnz : -z ∈ (closedBall (0 : ℂ) 1)ᶜ := by
        simpa [mem_compl_iff, mem_closedBall_zero_iff] using hz
      simp only [hYm_e hnz]
    · intro ζ hζ
      have hζ0 : ζ ≠ 0 := by
        rw [mem_sphere_zero_iff_norm] at hζ
        exact norm_pos_iff.mp (by rw [hζ]; exact zero_lt_one)
      have hnζ : -ζ ∈ sphere (0 : ℂ) 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
      dsimp only
      rw [hj (-ζ) hnζ, Matrix.mul_assoc, jumpMatrixY_intertwine w m r hζ0, ← Matrix.mul_assoc]
  · intro i j
    let W : ℂ → Matrix (Fin 3) (Fin 3) ℂ :=
      fun z ↦ Y z * (matrixLambda m z)⁻¹ - (1 + z⁻¹ • matrixY1Inf)
    have hE21sq : matrixY1Inf * matrixY1Inf = 0 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]
    have hO_neg : ∀ a b : Fin 3,
        (fun z : ℂ ↦ W (-z) a b) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 : ℤ)) := fun a b ↦ by
      have h1 := isBigO_cobounded_comp_neg (hO a b)
      have hev : (fun z : ℂ ↦ (-z) ^ (-2 : ℤ)) = (fun z : ℂ ↦ z ^ (-2 : ℤ)) := by
        ext z; rw [neg_eq_neg_one_mul, mul_zpow, (Even.neg_one_zpow ⟨-1, by omega⟩), one_mul]
      simpa only [hev] using h1
    have hmul_O : (fun z : ℂ ↦ ∑ k : Fin 3,
        W (-z) i k * (1 + (2 * z⁻¹) • matrixY1Inf) k j) =O[cobounded ℂ]
        (fun z : ℂ ↦ z ^ (-2 : ℤ)) := by
      have hK : ∀ k : Fin 3, (fun z : ℂ ↦ (1 + (2 * z⁻¹) • matrixY1Inf) k j) =O[cobounded ℂ]
          (fun _ : ℂ ↦ (1 : ℂ)) := fun k ↦ by
        rw [Asymptotics.isBigO_iff]; refine ⟨3, ?_⟩
        filter_upwards [eventually_norm_gt_cobounded 1] with z hz
        have hinv : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz.le
        fin_cases k <;> fin_cases j <;> simp [Matrix.add_apply, Matrix.smul_apply]; linarith
      have hsum : (∑ k : Fin 3, fun z : ℂ ↦
          W (-z) i k * (1 + (2 * z⁻¹) • matrixY1Inf) k j) =O[cobounded ℂ]
          (fun z : ℂ ↦ z ^ (-2 : ℤ)) :=
        Asymptotics.IsBigO.sum fun k _ ↦ by
          simpa only [mul_one] using (hO_neg i k).mul (hK k)
      have heq : (fun z : ℂ ↦ ∑ k : Fin 3, W (-z) i k * (1 + (2 * z⁻¹) • matrixY1Inf) k j) =
          ∑ k : Fin 3, fun z : ℂ ↦ W (-z) i k * (1 + (2 * z⁻¹) • matrixY1Inf) k j := by
        ext z; simp
      rw [heq]; exact hsum
    refine hmul_O.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ne_zero_cobounded] with z hz0
    have hLdet : IsUnit (matrixLambda m z).det := by rw [matrixLambda_det m hz0]; exact isUnit_one
    have hconj : Y (-z) * matrixL z * (matrixLambda m z)⁻¹ =
        (Y (-z) * (matrixLambda m (-z))⁻¹) * (1 + (2 * z⁻¹) • matrixY1Inf) := by
      calc Y (-z) * matrixL z * (matrixLambda m z)⁻¹
          = Y (-z) * (1 * (matrixL z * (matrixLambda m z)⁻¹)) := by
            rw [Matrix.one_mul, Matrix.mul_assoc]
        _ = Y (-z) * (((matrixLambda m z)⁻¹ * matrixLambda m z) *
              (matrixL z * (matrixLambda m z)⁻¹)) := by
            rw [Matrix.nonsing_inv_mul _ hLdet]
        _ = Y (-z) * (matrixLambda m (-z))⁻¹ *
              (matrixLambda m z * matrixL z * (matrixLambda m z)⁻¹) := by
            rw [matrixLambda_neg m z]; simp only [Matrix.mul_assoc]
        _ = (Y (-z) * (matrixLambda m (-z))⁻¹) * (1 + (2 * z⁻¹) • matrixY1Inf) := by
            rw [matrixLambda_mul_matrixL_mul_inv m hz0]
    have hYneg : Y (-z) * (matrixLambda m (-z))⁻¹ =
        W (-z) + (1 + (-z)⁻¹ • matrixY1Inf) := by
      simp only [W, sub_add_cancel]
    have hid : (1 + (-z)⁻¹ • matrixY1Inf) * (1 + (2 * z⁻¹) • matrixY1Inf) =
        1 + z⁻¹ • matrixY1Inf := by
      rw [mul_add, add_mul, add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_smul, Matrix.one_mul, smul_smul, hE21sq, smul_zero, add_zero,
        inv_neg, add_assoc, ← add_smul]
      congr 2; ring
    have hdiff_eq : Y (-z) * matrixL z * (matrixLambda m z)⁻¹ - (1 + z⁻¹ • matrixY1Inf) =
        W (-z) * (1 + (2 * z⁻¹) • matrixY1Inf) := by
      rw [hconj, hYneg, add_mul, hid, add_sub_cancel_right]
    rw [hdiff_eq, Matrix.mul_apply]

/-- Lemma 2 (Eq. (32)): any solution `Y` of
`IsYRHPSolutionCore` satisfies `Y z = Y (-z) * matrixL z` for all `z ∉ Metric.sphere 0 1`. -/
theorem isYRHPSolutionCore_eq_neg_mul_matrixL {w : ℂ → ℂ} {m : ℕ} {r : ℤ}
    {Y : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hY : IsYRHPSolutionCore w m r Y) :
    ∀ z ∉ sphere (0 : ℂ) 1, Y z = Y (-z) * matrixL z :=
  fun _ hz ↦ isYRHPSolutionCore_unique hY (isYRHPSolutionCore_intertwine hY) hz

/-- Lemma 2 (column 2 evenness): `Y z j 1 = Y (-z) j 1` for all
`z ∉ Metric.sphere 0 1` and `j : Fin 3`. -/
theorem isYRHPSolutionCore_col_one_even {w : ℂ → ℂ} {m : ℕ} {r : ℤ}
    {Y : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hY : IsYRHPSolutionCore w m r Y) :
    ∀ z ∉ sphere (0 : ℂ) 1, ∀ j : Fin 3, Y z j 1 = Y (-z) j 1 := by
  intro z hz j
  have h := congrFun (congrFun (isYRHPSolutionCore_eq_neg_mul_matrixL hY z hz) j) 1
  simpa [Matrix.mul_apply, Fin.sum_univ_three] using h

/-- Lemma 2 (Eq. (33)):
`Y z j 1 = (Y z j 0 - Y (-z) j 0) / (2 * z)` for all `z ∉ Metric.sphere 0 1`, `z ≠ 0`, `j : Fin 3`.
-/
theorem isYRHPSolutionCore_col_one_eq {w : ℂ → ℂ} {m : ℕ} {r : ℤ}
    {Y : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hY : IsYRHPSolutionCore w m r Y) :
    ∀ z ∉ sphere (0 : ℂ) 1, z ≠ 0 → ∀ j : Fin 3,
      Y z j 1 = (Y z j 0 - Y (-z) j 0) / (2 * z) := by
  intro z hz hz0 j
  have h0 := congrFun (congrFun (isYRHPSolutionCore_eq_neg_mul_matrixL hY z hz) j) 0
  have hev := isYRHPSolutionCore_col_one_even hY z hz j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, matrixL_apply, mul_one, mul_zero,
    add_zero] at h0
  rw [← hev] at h0
  exact eq_div_of_mul_eq (mul_ne_zero two_ne_zero hz0) (by linear_combination -h0)

/-- Lemma 2 (column 3 evenness): `Y z j 2 = Y (-z) j 2` for all
`z ∉ Metric.sphere 0 1` and `j : Fin 3`. -/
theorem isYRHPSolutionCore_col_two_even {w : ℂ → ℂ} {m : ℕ} {r : ℤ}
    {Y : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hY : IsYRHPSolutionCore w m r Y) :
    ∀ z ∉ sphere (0 : ℂ) 1, ∀ j : Fin 3, Y z j 2 = Y (-z) j 2 := by
  intro z hz j
  have h := congrFun (congrFun (isYRHPSolutionCore_eq_neg_mul_matrixL hY z hz) j) 2
  simpa [Matrix.mul_apply, Fin.sum_univ_three] using h

end YColumnSymmetry

/-! ### Lemma 13 -/

section LargeZOrthogonality

private lemma holderOn_sphere_slantedJump {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (r : ℤ) (n : ℕ) (F : Polynomial ℂ) :
    ∃ HΔ : ℝ, ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖ζ ^ (-2 * (n : ℤ) - r) * (F.eval ζ * w ζ + (-1 : ℂ) ^ r * F.eval (-ζ) * w (-ζ)) -
        η ^ (-2 * (n : ℤ) - r) * (F.eval η * w η + (-1 : ℂ) ^ r * F.eval (-η) * w (-η))‖ ≤
        HΔ * ‖ζ - η‖ ^ α := by
  obtain ⟨HF, hHF⟩ := Complex.holderOn_sphere_polynomial F hα hα1
  obtain ⟨HFw, hHFw⟩ := Complex.holderOn_sphere_mul hα hHF hwH
  have hneg : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖F.eval (-ζ) * w (-ζ) - F.eval (-η) * w (-η)‖ ≤ HFw * ‖ζ - η‖ ^ α :=
    Complex.holderOn_sphere_comp_neg hHFw
  have hsmul := Complex.holderOn_sphere_smul ((-1 : ℂ) ^ r) hneg
  have hsum := Complex.holderOn_sphere_add hHFw hsmul
  obtain ⟨Hz, hHz⟩ := Complex.holderOn_sphere_zpow (-2 * (n : ℤ) - r) hα hα1
  obtain ⟨HΔ, hHΔ⟩ := Complex.holderOn_sphere_mul hα hHz hsum
  exact ⟨HΔ, fun ζ hζ η hη ↦ by simpa [mul_assoc] using hHΔ ζ hζ η hη⟩

/-- Lemma 13 (part 1): Cauchy-transform identification
for `G` on `(Metric.sphere 0 1)ᶜ`. The source hypothesis `F.natDegree ≤ n` is not required here and
is omitted. -/
theorem eqOn_circleCauchyTransform_of_slanted_jump {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α)
    (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    {r : ℤ} {n : ℕ} (hn : 1 ≤ n) (F : Polynomial ℂ)
    {G Gp Gm : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (sphere (0 : ℂ) 1)ᶜ)
    (hGp_c : ContinuousOn Gp (closedBall (0 : ℂ) 1)) (hGp_e : EqOn Gp G (ball (0 : ℂ) 1))
    (hGm_c : ContinuousOn Gm (ball (0 : ℂ) 1)ᶜ) (hGm_e : EqOn Gm G (closedBall (0 : ℂ) 1)ᶜ)
    (hjump : ∀ ζ ∈ sphere (0 : ℂ) 1, Gp ζ - Gm ζ = ζ ^ (-2 * (n : ℤ) - r) *
      (F.eval ζ * w ζ + (-1 : ℂ) ^ r * F.eval (-ζ) * w (-ζ)))
    (hdecay : G =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 * (n : ℤ) - 1))) :
    EqOn G (Complex.circleCauchyTransform fun ζ ↦ ζ ^ (-2 * (n : ℤ) - r) *
      (F.eval ζ * w ζ + (-1 : ℂ) ^ r * F.eval (-ζ) * w (-ζ))) (sphere (0 : ℂ) 1)ᶜ := by
  obtain ⟨HΔ, hΔ⟩ := holderOn_sphere_slantedJump hα hα1 hwH r n F
  have hinf : Tendsto G (cobounded ℂ) (nhds 0) :=
    tendsto_zero_of_isBigO_zpow (by omega) hdecay
  exact Complex.eqOn_circleCauchyTransform_of_jump hα hα1 hΔ hG hGp_c hGp_e hGm_c hGm_e hjump hinf

/-- Lemma 13 (part 2): vanishing of the slanted
orthogonal pairings `circleSlantedPairingPQ w r F (Polynomial.X ^ k)` for `k < n`. The source
hypothesis `F.natDegree ≤ n` is not required here and is omitted. -/
theorem circleSlantedPairingPQ_of_jump_decay {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α)
    (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    {r : ℤ} {n : ℕ} (hn : 1 ≤ n) (F : Polynomial ℂ)
    {G Gp Gm : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (sphere (0 : ℂ) 1)ᶜ)
    (hGp_c : ContinuousOn Gp (closedBall (0 : ℂ) 1)) (hGp_e : EqOn Gp G (ball (0 : ℂ) 1))
    (hGm_c : ContinuousOn Gm (ball (0 : ℂ) 1)ᶜ) (hGm_e : EqOn Gm G (closedBall (0 : ℂ) 1)ᶜ)
    (hjump : ∀ ζ ∈ sphere (0 : ℂ) 1, Gp ζ - Gm ζ = ζ ^ (-2 * (n : ℤ) - r) *
      (F.eval ζ * w ζ + (-1 : ℂ) ^ r * F.eval (-ζ) * w (-ζ)))
    (hdecay : G =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 * (n : ℤ) - 1))) :
    ∀ k < n, circleSlantedPairingPQ w r F (Polynomial.X ^ k) = 0 := by
  let Δ : ℂ → ℂ := fun ζ ↦ ζ ^ (-2 * (n : ℤ) - r) *
    (F.eval ζ * w ζ + (-1 : ℂ) ^ r * F.eval (-ζ) * w (-ζ))
  have hEq := eqOn_circleCauchyTransform_of_slanted_jump hα hα1 hwH hn F hG hGp_c hGp_e hGm_c
    hGm_e hjump hdecay
  obtain ⟨HΔ, hΔ⟩ := holderOn_sphere_slantedJump hα hα1 hwH r n F
  have hΔ_cont : ContinuousOn Δ (sphere (0 : ℂ) 1) := continuousOn_of_holder_sphere hα hΔ
  have hΔ_int : CircleIntegrable Δ 0 1 := circleIntegrable_of_holder_sphere hα hΔ
  have hΔ_exp : Continuous fun θ : ℝ ↦ Δ (Complex.exp (Complex.I * θ)) :=
    hΔ_cont.comp_continuous continuous_exp_I_mul' exp_I_mul_mem_sphere'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * Real.pi)) hΔ_exp.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, by positivity⟩)
  have hcoeff : ∀ ℓ : ℕ, ℓ < 2 * n →
      Complex.circleFourierCoeff Δ (-((ℓ + 1 : ℕ) : ℤ)) = 0 := by
    intro ℓ
    induction ℓ using Nat.strong_induction_on with
    | ind ℓ ih =>
      intro hℓ
      have hprev : ∀ j : ℕ, j < ℓ →
          Complex.circleFourierCoeff Δ (-((j + 1 : ℕ) : ℤ)) = 0 :=
        fun j hj ↦ ih j hj (hj.trans hℓ)
      have hG_lim : Tendsto (fun z : ℂ ↦ z ^ ((ℓ + 1 : ℕ) : ℤ) * G z) (cobounded ℂ) (nhds 0) := by
        have hO : (fun z : ℂ ↦ z ^ ((ℓ + 1 : ℕ) : ℤ) * G z) =O[cobounded ℂ]
            (fun z : ℂ ↦ z ^ (-1 : ℤ)) := by
          have h1 := (Asymptotics.isBigO_refl (fun z : ℂ ↦ z ^ ((ℓ + 1 : ℕ) : ℤ)) _).mul hdecay
          refine h1.trans ?_
          rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
          filter_upwards [eventually_norm_gt_cobounded 1] with z hz
          have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
          rw [one_mul, ← zpow_add₀ hz0, norm_zpow, norm_zpow]
          exact zpow_le_zpow_right₀ hz.le (by omega)
        exact tendsto_zero_of_isBigO_zpow (by norm_num) hO
      have hRem_lim : Tendsto (fun z : ℂ ↦ (2 * Real.pi : ℂ)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), Δ (Complex.exp (Complex.I * θ)) *
            ((Complex.exp (Complex.I * θ)) ^ ((ℓ + 2 : ℕ) : ℤ) /
              (Complex.exp (Complex.I * θ) - z))) (cobounded ℂ) (nhds 0) := by
        have hO : (fun z : ℂ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Δ (Complex.exp (Complex.I * θ)) *
              ((Complex.exp (Complex.I * θ)) ^ ((ℓ + 2 : ℕ) : ℤ) /
                (Complex.exp (Complex.I * θ) - z))) =O[cobounded ℂ]
            (fun z : ℂ ↦ z ^ (-1 : ℤ)) := by
          rw [Asymptotics.isBigO_iff]; refine ⟨2 * M, ?_⟩
          filter_upwards [eventually_norm_gt_cobounded 2] with z hz
          have hzpos : 0 < ‖z‖ := by linarith
          have hzs : z ∉ sphere (0 : ℂ) 1 := by simp [(by linarith : ‖z‖ ≠ 1)]
          have hsub_ne : ∀ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) - z ≠ 0 := fun θ h ↦
            hzs ((sub_eq_zero.mp h).symm ▸ exp_I_mul_mem_sphere' θ)
          have hbd : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), Δ (Complex.exp (Complex.I * θ)) *
              ((Complex.exp (Complex.I * θ)) ^ ((ℓ + 2 : ℕ) : ℤ) /
                (Complex.exp (Complex.I * θ) - z))‖ ≤ (2 * Real.pi) * (2 * M / ‖z‖) := by
            calc _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Δ (Complex.exp (Complex.I * θ)) *
                    ((Complex.exp (Complex.I * θ)) ^ ((ℓ + 2 : ℕ) : ℤ) /
                      (Complex.exp (Complex.I * θ) - z))‖ :=
                  intervalIntegral.norm_integral_le_integral_norm (by positivity)
              _ ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (2 * M / ‖z‖) := by
                  refine intervalIntegral.integral_mono_on (by positivity)
                    ((hΔ_exp.mul ((continuous_exp_I_mul'.zpow₀ _ fun θ ↦
                      Or.inl (exp_I_mul_ne_zero' θ)).div
                      (continuous_exp_I_mul'.sub continuous_const) hsub_ne)).norm.intervalIntegrable
                      _ _) intervalIntegrable_const fun θ hθ ↦ ?_
                  have hnorm : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
                    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
                  rw [norm_mul, norm_div, norm_zpow, hnorm, one_zpow, one_div]
                  have hden : ‖z‖ / 2 ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) - z‖ := by
                    have h1 := norm_sub_norm_le z (Complex.exp (Complex.I * (θ : ℂ)))
                    rw [norm_sub_rev, hnorm] at h1; linarith
                  have hinv : ‖Complex.exp (Complex.I * (θ : ℂ)) - z‖⁻¹ ≤ 2 / ‖z‖ := by
                    rw [inv_le_comm₀ (norm_pos_iff.mpr (hsub_ne θ)) (by positivity)]
                    simpa [inv_div] using hden
                  calc ‖Δ (Complex.exp (Complex.I * θ))‖ * _
                      ≤ M * (2 / ‖z‖) := mul_le_mul (hM θ hθ) hinv (by positivity) hM0
                    _ = 2 * M / ‖z‖ := by ring
              _ = (2 * Real.pi) * (2 * M / ‖z‖) := by
                  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          rw [norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, norm_zpow, zpow_neg_one]
          calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), _‖
              ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * (2 * M / ‖z‖)) := by gcongr
            _ = 2 * M * ‖z‖⁻¹ := by field_simp [Real.pi_pos.ne']
        exact tendsto_zero_of_isBigO_zpow (by norm_num) hO
      have hEq_lim : Tendsto (fun z : ℂ ↦ z ^ ((ℓ + 1 : ℕ) : ℤ) * G z -
          (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Δ (Complex.exp (Complex.I * θ)) *
              ((Complex.exp (Complex.I * θ)) ^ ((ℓ + 2 : ℕ) : ℤ) /
                (Complex.exp (Complex.I * θ) - z)))
          (cobounded ℂ) (nhds (-Complex.circleFourierCoeff Δ (-((ℓ + 1 : ℕ) : ℤ)))) := by
        have hconst : Tendsto (fun _ : ℂ ↦ -Complex.circleFourierCoeff Δ (-((ℓ + 1 : ℕ) : ℤ)))
            (cobounded ℂ) (nhds (-Complex.circleFourierCoeff Δ (-((ℓ + 1 : ℕ) : ℤ)))) :=
          tendsto_const_nhds
        refine hconst.congr' ?_
        filter_upwards [eventually_norm_gt_cobounded 1] with z hz
        have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
        have hzs : z ∉ sphere (0 : ℂ) 1 := by simp [hz.ne']
        have hsub_ne : ∀ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) - z ≠ 0 := fun θ h ↦
          hzs ((sub_eq_zero.mp h).symm ▸ exp_I_mul_mem_sphere' θ)
        rw [hEq hzs,
          Complex.circleCauchyTransform_eq_zpow_mul_of_coeff_eq_zero hΔ_int hprev hzs hz0,
          ← mul_assoc,
          show z ^ ((ℓ + 1 : ℕ) : ℤ) * z ^ (-(ℓ : ℤ)) = z from by
            rw [← zpow_add₀ hz0, show ((ℓ + 1 : ℕ) : ℤ) + -(ℓ : ℤ) = 1 by omega, zpow_one],
          mul_left_comm z (2 * Real.pi : ℂ)⁻¹, ← intervalIntegral.integral_const_mul z]
        have hi1 : IntervalIntegrable (fun θ : ℝ ↦ z * (Δ (Complex.exp (Complex.I * θ)) *
            ((Complex.exp (Complex.I * θ)) ^ ((ℓ + 1 : ℕ) : ℤ) /
              (Complex.exp (Complex.I * θ) - z)))) volume 0 (2 * Real.pi) :=
          ((hΔ_exp.mul ((continuous_exp_I_mul'.zpow₀ _ fun θ ↦
            Or.inl (exp_I_mul_ne_zero' θ)).div
            (continuous_exp_I_mul'.sub continuous_const) hsub_ne)).const_mul z).intervalIntegrable
            _ _
        have hi2 : IntervalIntegrable (fun θ : ℝ ↦ Δ (Complex.exp (Complex.I * θ)) *
            ((Complex.exp (Complex.I * θ)) ^ ((ℓ + 2 : ℕ) : ℤ) /
              (Complex.exp (Complex.I * θ) - z))) volume 0 (2 * Real.pi) :=
          (hΔ_exp.mul ((continuous_exp_I_mul'.zpow₀ _ fun θ ↦
            Or.inl (exp_I_mul_ne_zero' θ)).div
            (continuous_exp_I_mul'.sub continuous_const) hsub_ne)).intervalIntegrable _ _
        rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hi2, Complex.circleFourierCoeff_def,
          neg_neg, ← mul_neg, ← intervalIntegral.integral_neg]
        congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        set ζ := Complex.exp (Complex.I * (θ : ℂ))
        have hζp : ζ ^ ((ℓ + 2 : ℕ) : ℤ) = ζ ^ ((ℓ + 1 : ℕ) : ℤ) * ζ := by
          rw [← zpow_add_one₀ (exp_I_mul_ne_zero' θ)]; congr 1
        have hfrac : z / (ζ - z) - ζ / (ζ - z) = -1 := by
          rw [← sub_div, div_eq_iff (hsub_ne θ)]; ring
        rw [hζp]
        calc -(Δ ζ * ζ ^ ((ℓ + 1 : ℕ) : ℤ))
            = Δ ζ * ζ ^ ((ℓ + 1 : ℕ) : ℤ) * (z / (ζ - z) - ζ / (ζ - z)) := by
              rw [hfrac]; ring
          _ = _ := by ring
      have hzero := hG_lim.sub hRem_lim
      rw [sub_zero] at hzero
      exact neg_eq_zero.mp (tendsto_nhds_unique hEq_lim hzero)
  intro k hk
  have hℓ := hcoeff (2 * n - 2 * k - 1) (by omega)
  have heq_idx : -(((2 * n - 2 * k - 1 + 1 : ℕ) : ℤ)) = 2 * (k : ℤ) - 2 * (n : ℤ) := by omega
  rw [heq_idx, Complex.circleFourierCoeff_def] at hℓ
  have hcm := circleMoment_comp_neg (fun ζ ↦ F.eval ζ * w ζ) (2 * (k : ℤ) + r)
  simp only [circleMoment_def, Complex.circleFourierCoeff_def] at hcm
  have hpow1 : (-1 : ℂ) ^ (2 * (k : ℤ) + r) = (-1 : ℂ) ^ r := by
    rw [zpow_add₀ (by norm_num), Even.neg_one_zpow ⟨(k : ℤ), by omega⟩, one_mul]
  have hr2 : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
    rw [← zpow_add₀ (by norm_num), Even.neg_one_zpow ⟨r, by omega⟩]
  have hsplit : (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Δ (Complex.exp (Complex.I * θ)) *
        (Complex.exp (Complex.I * θ)) ^ (-(2 * (k : ℤ) - 2 * (n : ℤ))) =
      2 * circleSlantedPairingPQ w r F (Polynomial.X ^ k) := by
    have hiA : IntervalIntegrable (fun θ : ℝ ↦ F.eval (Complex.exp (Complex.I * θ)) *
        w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (-(2 * (k : ℤ) + r)))
        volume 0 (2 * Real.pi) :=
      ((F.differentiable.continuous.comp continuous_exp_I_mul').continuousOn.mul
        ((continuousOn_of_holder_sphere hα hwH).comp continuous_exp_I_mul'.continuousOn
          fun θ _ ↦ exp_I_mul_mem_sphere' θ)).mul
        ((continuous_exp_I_mul'.zpow₀ _ fun θ ↦
          Or.inl (exp_I_mul_ne_zero' θ)).continuousOn) |>.intervalIntegrable_of_Icc
          (by positivity)
    have hiB : IntervalIntegrable (fun θ : ℝ ↦ (-1 : ℂ) ^ r *
        (F.eval (-Complex.exp (Complex.I * θ)) * w (-Complex.exp (Complex.I * θ)) *
          (Complex.exp (Complex.I * θ)) ^ (-(2 * (k : ℤ) + r))))
        volume 0 (2 * Real.pi) := by
      have hneg_cont : Continuous fun θ : ℝ ↦ -Complex.exp (Complex.I * (θ : ℂ)) :=
        continuous_exp_I_mul'.neg
      have hneg_mem : ∀ θ : ℝ, -Complex.exp (Complex.I * (θ : ℂ)) ∈ sphere (0 : ℂ) 1 := fun θ ↦ by
        simp
      exact (((F.differentiable.continuous.comp hneg_cont).continuousOn.mul
        ((continuousOn_of_holder_sphere hα hwH).comp hneg_cont.continuousOn
          fun θ _ ↦ hneg_mem θ)).mul
        ((continuous_exp_I_mul'.zpow₀ _ fun θ ↦
          Or.inl (exp_I_mul_ne_zero' θ)).continuousOn)).const_mul _ |>.intervalIntegrable_of_Icc
          (by positivity)
    have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi), Δ (Complex.exp (Complex.I * θ)) *
          (Complex.exp (Complex.I * θ)) ^ (-(2 * (k : ℤ) - 2 * (n : ℤ))) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), F.eval (Complex.exp (Complex.I * θ)) *
          w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (-(2 * (k : ℤ) + r))) +
        (-1 : ℂ) ^ r * (∫ θ in (0 : ℝ)..(2 * Real.pi), F.eval (-Complex.exp (Complex.I * θ)) *
          w (-Complex.exp (Complex.I * θ)) *
          (Complex.exp (Complex.I * θ)) ^ (-(2 * (k : ℤ) + r))) := by
      rw [← intervalIntegral.integral_const_mul ((-1 : ℂ) ^ r),
        ← intervalIntegral.integral_add hiA hiB]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      set ζ := Complex.exp (Complex.I * (θ : ℂ))
      have hpow : ζ ^ (-2 * (n : ℤ) - r) * ζ ^ (-(2 * (k : ℤ) - 2 * (n : ℤ))) =
          ζ ^ (-(2 * (k : ℤ) + r)) := by
        rw [← zpow_add₀ (exp_I_mul_ne_zero' θ)]; congr 1; ring
      calc Δ ζ * ζ ^ (-(2 * (k : ℤ) - 2 * (n : ℤ)))
          = (F.eval ζ * w ζ + (-1 : ℂ) ^ r * F.eval (-ζ) * w (-ζ)) *
              (ζ ^ (-2 * (n : ℤ) - r) * ζ ^ (-(2 * (k : ℤ) - 2 * (n : ℤ)))) := by
              dsimp only [Δ]; ring
        _ = _ := by rw [hpow]; ring
    rw [hcongr, mul_add, mul_left_comm (2 * Real.pi : ℂ)⁻¹ ((-1 : ℂ) ^ r), hcm, hpow1,
      ← mul_assoc ((-1 : ℂ) ^ r), hr2, one_mul, circleSlantedPairingPQ_def,
      Complex.circleFourierCoeff_def]
    simp only [neg_zero, zpow_zero, mul_one, Polynomial.eval_pow, Polynomial.eval_X]
    have heq2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), F.eval (Complex.exp (Complex.I * θ)) *
        ((Complex.exp (Complex.I * θ)) ^ (-2 : ℤ)) ^ k * w (Complex.exp (Complex.I * θ)) *
        (Complex.exp (Complex.I * θ)) ^ (-r) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), F.eval (Complex.exp (Complex.I * θ)) *
          w (Complex.exp (Complex.I * θ)) *
          (Complex.exp (Complex.I * θ)) ^ (-(2 * (k : ℤ) + r)) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hp : ((Complex.exp (Complex.I * θ)) ^ (-2 : ℤ)) ^ k *
          (Complex.exp (Complex.I * θ)) ^ (-r) =
          (Complex.exp (Complex.I * θ)) ^ (-(2 * (k : ℤ) + r)) := by
        rw [← zpow_natCast ((Complex.exp (Complex.I * θ)) ^ (-2 : ℤ)), ← zpow_mul,
          ← zpow_add₀ (exp_I_mul_ne_zero' θ)]; congr 1; ring
      linear_combination F.eval (Complex.exp (Complex.I * θ)) * w (Complex.exp (Complex.I * θ)) *
        hp
    rw [heq2]; ring
  rw [hℓ] at hsplit
  exact (mul_eq_zero.mp hsplit.symm).resolve_left two_ne_zero

/-- Combined statement of Lemma 13: Cauchy-transform
identification and slanted orthogonality for `k < n`. The source hypothesis `F.natDegree ≤ n` is
not required and is omitted. -/
theorem large_z_gives_P_orthogonality {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    {r : ℤ} {n : ℕ} (hn : 1 ≤ n) (F : Polynomial ℂ)
    {G Gp Gm : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (sphere (0 : ℂ) 1)ᶜ)
    (hGp_c : ContinuousOn Gp (closedBall (0 : ℂ) 1)) (hGp_e : EqOn Gp G (ball (0 : ℂ) 1))
    (hGm_c : ContinuousOn Gm (ball (0 : ℂ) 1)ᶜ) (hGm_e : EqOn Gm G (closedBall (0 : ℂ) 1)ᶜ)
    (hjump : ∀ ζ ∈ sphere (0 : ℂ) 1, Gp ζ - Gm ζ = ζ ^ (-2 * (n : ℤ) - r) *
      (F.eval ζ * w ζ + (-1 : ℂ) ^ r * F.eval (-ζ) * w (-ζ)))
    (hdecay : G =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 * (n : ℤ) - 1))) :
    EqOn G (Complex.circleCauchyTransform fun ζ ↦ ζ ^ (-2 * (n : ℤ) - r) *
      (F.eval ζ * w ζ + (-1 : ℂ) ^ r * F.eval (-ζ) * w (-ζ))) (sphere (0 : ℂ) 1)ᶜ ∧
    ∀ k < n, circleSlantedPairingPQ w r F (Polynomial.X ^ k) = 0 :=
  ⟨eqOn_circleCauchyTransform_of_slanted_jump hα hα1 hwH hn F hG hGp_c hGp_e hGm_c hGm_e
      hjump hdecay,
   circleSlantedPairingPQ_of_jump_decay hα hα1 hwH hn F hG hGp_c hGp_e hGm_c hGm_e
      hjump hdecay⟩

/-- Subleading Cauchy-transform expansion for a slanted orthogonal kernel `h`: if
`circleSlantedPairingPQ w r h (X ^ k) = 0` for all `k < n`, then the Cauchy transform of the
slanted jump satisfies `G z - γ * z ^ (-(2 * n + 2)) = O(z ^ (-(2 * n + 4)))` as `z → ∞`. -/
theorem slantedKernel_cauchy_props {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    {r : ℤ} {n : ℕ} (h : Polynomial ℂ)
    (horth : ∀ k < n, circleSlantedPairingPQ w r h (Polynomial.X ^ k) = 0) :
    let Δ : ℂ → ℂ := fun ζ ↦ ζ ^ (-2 * (n : ℤ) - r) *
      (h.eval ζ * w ζ + (-1 : ℂ) ^ r * h.eval (-ζ) * w (-ζ))
    let G : ℂ → ℂ := Complex.circleCauchyTransform Δ
    let Gp : ℂ → ℂ := Complex.circleCauchyExtPlus Δ
    let Gm : ℂ → ℂ := Complex.circleCauchyExtMinus Δ
    let γ : ℂ := -Complex.circleFourierCoeff Δ (-(2 * (n : ℤ) + 2))
    DifferentiableOn ℂ G (sphere (0 : ℂ) 1)ᶜ ∧
    ContinuousOn Gp (closedBall (0 : ℂ) 1) ∧ EqOn Gp G (ball (0 : ℂ) 1) ∧
    ContinuousOn Gm (ball (0 : ℂ) 1)ᶜ ∧ EqOn Gm G (closedBall (0 : ℂ) 1)ᶜ ∧
    (∀ ζ ∈ sphere (0 : ℂ) 1, Gp ζ - Gm ζ = Δ ζ) ∧
    (fun z : ℂ ↦ G z - γ * z ^ (-(2 * (n : ℤ) + 2))) =O[cobounded ℂ]
      (fun z : ℂ ↦ z ^ (-(2 * (n : ℤ) + 4))) := by
  intro Δ G Gp Gm γ
  obtain ⟨HΔ, hΔ⟩ := holderOn_sphere_slantedJump hα hα1 hwH r n h
  have hΔ_cont : ContinuousOn Δ (sphere (0 : ℂ) 1) := continuousOn_of_holder_sphere hα hΔ
  have hΔ_int : CircleIntegrable Δ 0 1 := circleIntegrable_of_holder_sphere hα hΔ
  have hG_diff := Complex.differentiableOn_circleCauchyTransform_compl_sphere hΔ_int
  have hGp_c := Complex.continuousOn_circleCauchyExtPlus hα hα1 hΔ
  have hGm_c := Complex.continuousOn_circleCauchyExtMinus hα hα1 hΔ
  have hGp_e : EqOn Gp G (ball (0 : ℂ) 1) := fun z hz ↦
    Complex.circleCauchyExtPlus_of_norm_lt_one Δ (mem_ball_zero_iff.mp hz)
  have hGm_e : EqOn Gm G (closedBall (0 : ℂ) 1)ᶜ := fun z hz ↦
    Complex.circleCauchyExtMinus_of_one_lt_norm Δ
      (by rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz; exact hz)
  have hjump : ∀ ζ ∈ sphere (0 : ℂ) 1, Gp ζ - Gm ζ = Δ ζ := fun ζ hζ ↦ by
    have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    dsimp only [Gp, Gm]
    rw [Complex.circleCauchyExtPlus_of_one_le_norm Δ hζ1.ge,
      Complex.circleCauchyExtMinus_of_norm_le_one Δ hζ1.le]
    exact Complex.circleCauchyBdryPlus_sub_circleCauchyBdryMinus hα hα1 hΔ hζ
  have hw_cont := continuousOn_of_holder_sphere hα hwH
  have hsp : ∀ ζ ∈ sphere (0 : ℂ) 1, ζ ≠ 0 := fun ζ hζ ↦
    norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hζ]; exact zero_lt_one)
  have hci1 : CircleIntegrable (fun ζ : ℂ ↦ h.eval ζ * w ζ * ζ ^ (-2 * (n : ℤ) - r)) 0 1 :=
    ((h.differentiable.continuous.continuousOn.mul hw_cont).mul
      (continuousOn_id.zpow₀ _ fun ζ hζ ↦ Or.inl (hsp ζ hζ))).circleIntegrable (by norm_num)
  have hci2 : CircleIntegrable
      (fun ζ : ℂ ↦ (-1 : ℂ) ^ r * (h.eval (-ζ) * w (-ζ)) * ζ ^ (-2 * (n : ℤ) - r)) 0 1 := by
    have hneg_cont : ContinuousOn (fun ζ : ℂ ↦ h.eval (-ζ) * w (-ζ)) (sphere (0 : ℂ) 1) :=
      (h.differentiable.continuous.comp continuous_neg).continuousOn.mul
        (hw_cont.comp continuous_neg.continuousOn fun ζ hζ ↦ by
          simpa [mem_sphere_zero_iff_norm] using hζ)
    exact ((continuousOn_const.mul hneg_cont).mul
      (continuousOn_id.zpow₀ _ fun ζ hζ ↦ Or.inl (hsp ζ hζ))).circleIntegrable (by norm_num)
  have hcoeff_formula : ∀ m : ℤ, Complex.circleFourierCoeff Δ m =
      (1 + (-1 : ℂ) ^ r * (-1 : ℂ) ^ (m + 2 * (n : ℤ) + r)) *
        circleMoment (fun ζ ↦ h.eval ζ * w ζ) (m + 2 * (n : ℤ) + r) := fun m ↦ by
    rw [← circleMoment_def]
    have hΔ_split : Δ = fun ζ ↦ h.eval ζ * w ζ * ζ ^ (-2 * (n : ℤ) - r) +
        (-1 : ℂ) ^ r * (h.eval (-ζ) * w (-ζ)) * ζ ^ (-2 * (n : ℤ) - r) := by
      ext ζ; dsimp only [Δ]; ring
    have h2 : (fun ζ : ℂ ↦ (-1 : ℂ) ^ r * (h.eval (-ζ) * w (-ζ)) * ζ ^ (-2 * (n : ℤ) - r)) =
        fun ζ ↦ (-1 : ℂ) ^ r * (h.eval (-ζ) * w (-ζ) * ζ ^ (-2 * (n : ℤ) - r)) := by
      ext ζ; ring
    have hneg_fn : (fun ζ : ℂ ↦ h.eval (-ζ) * w (-ζ)) =
        fun ζ ↦ (fun u ↦ h.eval u * w u) (-ζ) := rfl
    rw [hΔ_split, circleMoment_add hci1 hci2, circleMoment_mul_zpow, h2, circleMoment_smul,
      circleMoment_mul_zpow, hneg_fn,
      circleMoment_comp_neg (fun u ↦ h.eval u * w u) (m - (-2 * (n : ℤ) - r)),
      show m - (-2 * (n : ℤ) - r) = m + 2 * (n : ℤ) + r by ring]
    ring
  have hodd_vanish : ∀ m : ℤ, Odd m → Complex.circleFourierCoeff Δ m = 0 := fun m hm ↦ by
    rw [hcoeff_formula m]
    have hodd' : Odd (m + 2 * (n : ℤ) + r) ↔ Even r := by
      rcases hm with ⟨k, rfl⟩
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨j - k - n, by omega⟩, fun ⟨j, hj⟩ ↦ ⟨k + n + j, by omega⟩⟩
    have hsign : (-1 : ℂ) ^ r * (-1 : ℂ) ^ (m + 2 * (n : ℤ) + r) = -1 := by
      by_cases hr : Even r
      · rw [hr.neg_one_zpow, (hodd'.mpr hr).neg_one_zpow]; ring
      · have hor : Odd r := Int.not_even_iff_odd.mp hr
        have hev : Even (m + 2 * (n : ℤ) + r) := Int.not_odd_iff_even.mp (fun h ↦ hr (hodd'.mp h))
        rw [hor.neg_one_zpow, hev.neg_one_zpow]; ring
    rw [hsign, add_neg_cancel, zero_mul]
  have hcoeff_vanish : ∀ ℓ : ℕ, ℓ < 2 * n + 1 →
      Complex.circleFourierCoeff Δ (-((ℓ + 1 : ℕ) : ℤ)) = 0 := fun ℓ hℓ ↦ by
    by_cases hev : Even ℓ
    · apply hodd_vanish; rcases hev with ⟨a, rfl⟩; exact ⟨-(a : ℤ) - 1, by omega⟩
    · rcases Nat.not_even_iff_odd.mp hev with ⟨a, rfl⟩
      have hpair := horth (n - 1 - a) (by omega)
      rw [circleSlantedPairingPQ_def] at hpair
      simp only [Polynomial.eval_pow, Polynomial.eval_X, ← circleMoment_def] at hpair
      have hcm_eq : circleMoment (fun ζ ↦ h.eval ζ * (ζ ^ (-2 : ℤ)) ^ (n - 1 - a) * w ζ *
          ζ ^ (-r)) 0 =
          circleMoment (fun ζ ↦ (h.eval ζ * w ζ) * ζ ^ (-(2 * ((n - 1 - a : ℕ) : ℤ) + r))) 0 := by
        refine circleMoment_congr_sphere (fun ζ hζ ↦ ?_) 0
        rw [← zpow_natCast (ζ ^ (-2 : ℤ)), ← zpow_mul]
        calc h.eval ζ * ζ ^ (-2 * ((n - 1 - a : ℕ) : ℤ)) * w ζ * ζ ^ (-r)
            = (h.eval ζ * w ζ) * (ζ ^ (-2 * ((n - 1 - a : ℕ) : ℤ)) * ζ ^ (-r)) := by ring
          _ = _ := by rw [← zpow_add₀ (hsp ζ hζ)]; congr 2; ring
      rw [hcm_eq, circleMoment_mul_zpow, zero_sub, neg_neg] at hpair
      rw [hcoeff_formula, show -(((2 * a + 1 + 1 : ℕ) : ℤ)) + 2 * (n : ℤ) + r =
          2 * ((n - 1 - a : ℕ) : ℤ) + r by omega, hpair, mul_zero]
  let M : ℕ := 2 * n + 2
  let a : ℤ → ℂ := fun k ↦ if k = -(2 * (n : ℤ) + 2) then γ else 0
  let Δ' : ℂ → ℂ := fun ζ ↦ Δ ζ + ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * ζ ^ k
  have hsum_eq : (fun ζ : ℂ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * ζ ^ k) =
      fun ζ ↦ γ * ζ ^ (-(2 * (n : ℤ) + 2)) := by
    ext ζ; rw [Finset.sum_eq_single (-(2 * (n : ℤ) + 2))]
    · dsimp only [a]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · intro k _ hk; dsimp only [a]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, zero_mul]
    · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hmem
  have ha_cont : ContinuousOn (fun ζ : ℂ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * ζ ^ k)
      (sphere (0 : ℂ) 1) := by
    rw [hsum_eq]
    exact continuousOn_const.mul (continuousOn_id.zpow₀ _ fun ζ hζ ↦ Or.inl (hsp ζ hζ))
  have ha_int : CircleIntegrable (fun ζ : ℂ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * ζ ^ k) 0 1 :=
    ha_cont.circleIntegrable (by norm_num)
  have ha_coeff : ∀ m : ℤ,
      Complex.circleFourierCoeff (fun ζ : ℂ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * ζ ^ k) m =
        a m := fun m ↦ by
    rw [← circleMoment_def, hsum_eq]
    have hm1 : (fun ζ : ℂ ↦ γ * ζ ^ (-(2 * (n : ℤ) + 2))) =
        fun ζ : ℂ ↦ γ * ((1 : ℂ) * ζ ^ (-(2 * (n : ℤ) + 2))) := by ext ζ; ring
    rw [hm1, circleMoment_smul, circleMoment_mul_zpow, circleMoment_const]
    dsimp only [a]
    by_cases hm : m = -(2 * (n : ℤ) + 2)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hm h), mul_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by omega) hm),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hm), mul_zero]
  have hΔ'_coeff : ∀ k : ℕ, k < 2 * n + 3 →
      Complex.circleFourierCoeff Δ' (-((k + 1 : ℕ) : ℤ)) = 0 := fun k hk ↦ by
    have hadd : Complex.circleFourierCoeff Δ' (-((k + 1 : ℕ) : ℤ)) =
        Complex.circleFourierCoeff Δ (-((k + 1 : ℕ) : ℤ)) +
          Complex.circleFourierCoeff (fun ζ ↦ ∑ j ∈ Finset.Icc (-(M : ℤ)) M, a j * ζ ^ j)
            (-((k + 1 : ℕ) : ℤ)) := by
      rw [← circleMoment_def, ← circleMoment_def, ← circleMoment_def]
      exact circleMoment_add hΔ_int ha_int _
    rw [hadd, ha_coeff]; dsimp only [a]
    rcases lt_trichotomy k (2 * n + 1) with hk1 | hk1 | hk1
    · rw [hcoeff_vanish k hk1, zero_add, ite_eq_right_iff.mpr fun h ↦ by omega]
    · subst hk1; dsimp only [γ]; split_ifs with h
      · rw [show (-((2 * n + 1 + 1 : ℕ) : ℤ)) = -(2 * (n : ℤ) + 2) by omega]; ring
      · exact absurd (by omega) h
    · rw [show k = 2 * n + 2 by omega, hodd_vanish _ ⟨-(n : ℤ) - 2, by omega⟩, zero_add,
        ite_eq_right_iff.mpr fun h ↦ by omega]
  have hO_Δ' := Complex.isBigO_circleCauchyTransform_cobounded_of_coeff_eq_zero
    (hΔ_cont.add ha_cont) hΔ'_coeff
  have hO_fin : (fun z : ℂ ↦ G z - γ * z ^ (-(2 * (n : ℤ) + 2))) =O[cobounded ℂ]
      (fun z : ℂ ↦ z ^ (-(2 * (n : ℤ) + 4))) := by
    have hcongr : (fun z : ℂ ↦ Complex.circleCauchyTransform Δ' z) =ᶠ[cobounded ℂ]
        (fun z : ℂ ↦ G z - γ * z ^ (-(2 * (n : ℤ) + 2))) := by
      filter_upwards [eventually_norm_gt_cobounded 1] with z hz
      have hzs : z ∉ sphere (0 : ℂ) 1 := by simp [hz.ne']
      rw [Complex.circleCauchyTransform_add hΔ_int ha_int hzs,
        (Complex.circleCauchyTransform_laurentPoly M a).2 z hz]
      have hsum_z : ∑ k ∈ Finset.Icc 1 M, a (-(k : ℤ)) * z ^ (-(k : ℤ)) =
          γ * z ^ (-(2 * (n : ℤ) + 2)) := by
        rw [Finset.sum_eq_single (2 * n + 2)]
        · dsimp only [a]
          rw [show (-((2 * n + 2 : ℕ) : ℤ)) = -(2 * (n : ℤ) + 2) by omega,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · intro k _ hk; dsimp only [a]; rw [ite_eq_right_iff.mpr fun h ↦ by omega, zero_mul]
        · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hmem
      rw [hsum_z]; dsimp only [G]; ring
    have hexp : (-((2 * n + 3 + 1 : ℕ) : ℤ)) = -(2 * (n : ℤ) + 4) := by omega
    rw [← hexp]
    exact hO_Δ'.congr' hcongr (Eventually.of_forall fun _ ↦ rfl)
  exact ⟨hG_diff, hGp_c, hGp_e, hGm_c, hGm_e, hjump, hO_fin⟩

end LargeZOrthogonality

end Papers.arxiv_2607_00231
