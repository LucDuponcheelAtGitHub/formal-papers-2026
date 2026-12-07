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

public import Papers.arxiv_2607_00231.AssocHCauchy
public import Papers.arxiv_2607_00231.XRHPForward

import PaperLib.Analysis.Complex.CircleCauchyTransform
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Uniqueness, Column Symmetry, and Large-$z$ Orthogonality for the $j-2k$ RHP

Determinant identity $\det \boldsymbol{X}_m \equiv 1$, uniqueness of solutions to
`IsXRHPSolutionCore`, the $\boldsymbol{L}(z)$ column-intertwining symmetry
$\boldsymbol{X}_m(z; s) = \boldsymbol{X}_m(-z; s) \boldsymbol{L}(z)$, extraction of $j-2k$
slanted orthogonality for $S_n = \mathrm{recipPoly}_n(q_n)$ from large-$z$ decay of scalar
Riemann--Hilbert jump problems, and generalized Cauchy transforms `assocHGen` for arbitrary
polynomials, following Gharakhloo and Witte (`arXiv:2607.00231v1`). All results are proved under
standard Lean axioms.

## Main declarations

* `isXRHPSolutionCore_det_eq_one`, `isXRHPSolutionCore_unique`, `isXRHPSolution_det_eq_one`,
  `isXRHPSolution_unique`: Lemma 3.
* `jumpMatrixX_intertwine`, `isXRHPSolutionCore_intertwine`,
  `isXRHPSolutionCore_eq_neg_mul_matrixL`, `isXRHPSolutionCore_col_one_even`,
  `isXRHPSolutionCore_col_one_eq`, `isXRHPSolutionCore_col_two_even`:
  Lemma 4.
* `eqOn_circleCauchyTransform_of_slantedRS_jump`, `circleSlantedPairingRS_of_jump_decay`,
  `large_z_gives_S_orthogonality`: Lemma 15.
* `hS0Gen`, `assocHGen`, `assocHGenPlus`, `assocHGenMinus`, `assocHGen_isBigO_cobounded`:
  generalized Cauchy transforms and large-$z$ asymptotics for arbitrary orthogonal kernels.

## Source correspondence

* Section 1 Lemmas 3 and 4;
  Section 7.2 Lemma 15.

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

private lemma norm_exp_I_mul' (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma exp_I_mul_mem_sphere' (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_exp_I_mul']

private lemma exp_I_mul_ne_zero' (θ : ℝ) : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 :=
  Complex.exp_ne_zero _

private lemma continuous_exp_I_mul' :
    Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma exp_I_mul_sub_ne_zero' {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) - z ≠ 0 := fun h ↦
  hz ((sub_eq_zero.mp h).symm ▸ exp_I_mul_mem_sphere' θ)

private lemma exp_I_mul_sq_sub_sq_ne_zero' {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) (θ : ℝ) :
    (Complex.exp (Complex.I * (θ : ℂ))) ^ 2 - z ^ 2 ≠ 0 := by
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) - z ≠ 0 := exp_I_mul_sub_ne_zero' hz θ
  have h2 : Complex.exp (Complex.I * (θ : ℂ)) + z ≠ 0 := by
    have hz' : -z ∉ sphere (0 : ℂ) 1 := by simpa [mem_sphere_zero_iff_norm] using hz
    simpa [sub_neg_eq_add] using exp_I_mul_sub_ne_zero' hz' θ
  rw [sq_sub_sq]; exact mul_ne_zero h2 h1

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
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  have hR : 1 ≤ max (1 : ℝ) (N : ℝ) := le_max_left _ _
  filter_upwards [eventually_norm_gt_cobounded (max 1 (N : ℝ))] with z hz
  have hz1 : 1 < ‖z‖ := lt_of_le_of_lt hR hz
  rw [dist_zero_right, norm_zpow]
  have hle1 : ‖z‖ ^ k ≤ ‖z‖ ^ (-1 : ℤ) := zpow_le_zpow_right₀ hz1.le (by omega)
  rw [zpow_neg_one] at hle1
  have hltN : (N : ℝ) < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hz
  have hNpos : (0 : ℝ) < N := lt_trans (inv_pos.mpr hε) hN
  exact hle1.trans_lt ((inv_strictAnti₀ hNpos hltN).trans ((inv_lt_comm₀ hε hNpos).mp hN))

private lemma tendsto_zero_of_isBigO_zpow {f : ℂ → ℂ} {k : ℤ} (hk : k < 0)
    (hf : f =O[cobounded ℂ] (fun z : ℂ ↦ z ^ k)) :
    Tendsto f (cobounded ℂ) (nhds 0) := by
  rw [← Asymptotics.isLittleO_one_iff ℂ]
  have hk0 : (fun z : ℂ ↦ z ^ k) =o[cobounded ℂ] (fun _ : ℂ ↦ (1 : ℂ)) := by
    rw [Asymptotics.isLittleO_one_iff]; exact tendsto_zpow_neg_cobounded hk
  exact hf.trans_isLittleO hk0

private lemma isBigO_cobounded_comp_neg {f g : ℂ → ℂ} (hf : f =O[cobounded ℂ] g) :
    (fun z ↦ f (-z)) =O[cobounded ℂ] (fun z ↦ g (-z)) := by
  rw [Asymptotics.isBigO_iff] at hf ⊢
  obtain ⟨c, hc⟩ := hf
  obtain ⟨s, hs, hcs⟩ := hc.exists_mem
  have hb : Bornology.IsBounded sᶜ := isBounded_def.mpr (by simpa only [compl_compl] using hs)
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb
  refine ⟨c, ?_⟩
  filter_upwards [eventually_norm_gt_cobounded R] with z hz
  have hmem : -z ∈ s := by
    by_contra h; have hle := hR (-z) h; rw [norm_neg] at hle; linarith
  exact hcs (-z) hmem

private lemma isBigO_const_mul_zpow_cobounded (c : ℂ) {a b : ℤ} (hab : a ≤ b) :
    (fun z : ℂ ↦ c * z ^ a) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ b) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨‖c‖, ?_⟩
  filter_upwards [eventually_norm_gt_cobounded 1] with z hz
  rw [norm_mul, norm_zpow, norm_zpow]
  exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hz.le hab) (norm_nonneg c)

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
    continuousOn_pi.mp (continuousOn_pi.mp hM i) j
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

/-! ### Lemma 3: Determinant One and Uniqueness -/

section XUniqueness

private lemma isXRHPSolutionCore_det_eq_one_full {w : ℂ → ℂ} {m : ℕ} {s : ℤ}
    {X Xp Xm : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hX : IsXRHPSolutionCore w m s X)
    (hXp_cont : ContinuousOn Xp (closedBall (0 : ℂ) 1)) (hXp_eq : EqOn Xp X (ball (0 : ℂ) 1))
    (hXm_cont : ContinuousOn Xm (ball (0 : ℂ) 1)ᶜ) (hXm_eq : EqOn Xm X (closedBall (0 : ℂ) 1)ᶜ)
    (hjump : ∀ ζ ∈ sphere (0 : ℂ) 1, Xp ζ = Xm ζ * jumpMatrixX w m s ζ) :
    (∀ z ∉ sphere (0 : ℂ) 1, (X z).det = 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, (Xp z).det = 1) ∧
      (∀ z ∈ (ball (0 : ℂ) 1)ᶜ, (Xm z).det = 1) := by
  rw [IsXRHPSolutionCore_def] at hX
  rcases hX with ⟨_, hdiff, _, hO⟩
  have hF_diff : DifferentiableOn ℂ (fun z ↦ (X z).det) (sphere (0 : ℂ) 1)ᶜ :=
    matrix3_det_differentiableOn hdiff
  have hFp_cont : ContinuousOn (fun z ↦ (Xp z).det) (closedBall (0 : ℂ) 1) :=
    matrix3_det_continuousOn hXp_cont
  have hFm_cont : ContinuousOn (fun z ↦ (Xm z).det) (ball (0 : ℂ) 1)ᶜ :=
    matrix3_det_continuousOn hXm_cont
  have hFp_eq : EqOn (fun z ↦ (Xp z).det) (fun z ↦ (X z).det) (ball (0 : ℂ) 1) :=
    fun z hz ↦ congrArg Matrix.det (hXp_eq hz)
  have hFm_eq : EqOn (fun z ↦ (Xm z).det) (fun z ↦ (X z).det) (closedBall (0 : ℂ) 1)ᶜ :=
    fun z hz ↦ congrArg Matrix.det (hXm_eq hz)
  have hdet_jump : EqOn (fun z ↦ (Xp z).det) (fun z ↦ (Xm z).det) (sphere (0 : ℂ) 1) := by
    intro ζ hζ; dsimp only; rw [hjump ζ hζ, Matrix.det_mul, jumpMatrixX_det, mul_one]
  obtain ⟨hE_diff, hE_off⟩ := Complex.differentiable_piecewise_sphere
    hF_diff hFp_cont hFp_eq hFm_cont hFm_eq hdet_jump
  let E : ℂ → ℂ := fun z ↦ if ‖z‖ ≤ 1 then (Xp z).det else (Xm z).det
  have hW_lim : ∀ i j : Fin 3,
      Tendsto (fun z : ℂ ↦ (X z * (matrixLambda m z)⁻¹) i j) (cobounded ℂ)
        (nhds ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)) := fun i j ↦ by
    have h1 := tendsto_zero_of_isBigO_zpow (by norm_num : (-2 : ℤ) < 0) (hO i j)
    have h2 : Tendsto (fun z : ℂ ↦ (1 + z⁻¹ • matrixX1Inf) i j) (cobounded ℂ)
        (nhds ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)) := by
      have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) (cobounded ℂ) (nhds 0) := by
        simpa only [zpow_neg_one] using tendsto_zpow_neg_cobounded (by norm_num : (-1 : ℤ) < 0)
      simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
        tendsto_const_nhds.add (hinv.mul_const (matrixX1Inf i j))
    simpa only [Matrix.sub_apply, sub_add_cancel, zero_add] using h1.add h2
  have hE_lim : Tendsto E (cocompact ℂ) (nhds 1) := by
    rw [← Metric.cobounded_eq_cocompact]
    have hWdet : Tendsto (fun z : ℂ ↦ (X z * (matrixLambda m z)⁻¹).det) (cobounded ℂ) (nhds 1) := by
      simpa only [Matrix.det_one] using matrix3_det_tendsto hW_lim
    refine hWdet.congr' ?_
    filter_upwards [eventually_ne_zero_cobounded, eventually_notMem_sphere_cobounded] with z hz0 hzs
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, matrixLambda_det m hz0, Ring.inverse_one, mul_one]
    exact (hE_off hzs).symm
  have hE1 : ∀ z : ℂ, E z = 1 := fun z ↦ hE_diff.apply_eq_of_tendsto_cocompact z hE_lim
  refine ⟨fun z hz ↦ (hE_off hz).symm.trans (hE1 z), fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · simpa only [E, mem_closedBall_zero_iff.mp hz, ↓reduceIte] using hE1 z
  · rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
    rcases eq_or_lt_of_le hz with h1 | hgt
    · have hmem : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr h1.symm
      have hd := hdet_jump hmem; dsimp only at hd; rw [← hd]
      simpa only [E, h1.symm, le_rfl, ↓reduceIte] using hE1 z
    · have hf := hFm_eq (by rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; exact hgt)
      dsimp only at hf; rw [hf]
      exact (hE_off (by simp [hgt.ne'])).symm.trans (hE1 z)

/-- Lemma 3 (part 1): any solution to `IsXRHPSolutionCore` has
determinant identically equal to `1` on `(Metric.sphere 0 1)ᶜ`. -/
theorem isXRHPSolutionCore_det_eq_one {w : ℂ → ℂ} {m : ℕ} {s : ℤ}
    {X : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hX : IsXRHPSolutionCore w m s X) :
    ∀ z ∉ sphere (0 : ℂ) 1, (X z).det = 1 := by
  have hX' := hX; rw [IsXRHPSolutionCore_def] at hX'
  rcases hX' with ⟨_, _, ⟨Xp, Xm, hXp_c, hXp_e, hXm_c, hXm_e, hj⟩, _⟩
  exact (isXRHPSolutionCore_det_eq_one_full hX hXp_c hXp_e hXm_c hXm_e hj).1

/-- Corollary of `isXRHPSolutionCore_det_eq_one` for full `IsXRHPSolution`. -/
theorem isXRHPSolution_det_eq_one {w : ℂ → ℂ} {m : ℕ} {s : ℤ}
    {X : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hX : IsXRHPSolution w m s X) :
    ∀ z ∉ sphere (0 : ℂ) 1, (X z).det = 1 :=
  isXRHPSolutionCore_det_eq_one hX.toCore

/-- Lemma 3 (part 2): solutions to `IsXRHPSolutionCore` are unique on
`(Metric.sphere 0 1)ᶜ`. -/
theorem isXRHPSolutionCore_unique {w : ℂ → ℂ} {m : ℕ} {s : ℤ}
    {X₁ X₂ : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (h₁ : IsXRHPSolutionCore w m s X₁) (h₂ : IsXRHPSolutionCore w m s X₂) :
    Set.EqOn X₁ X₂ (sphere (0 : ℂ) 1)ᶜ := by
  have h₁' := h₁; have h₂' := h₂
  rw [IsXRHPSolutionCore_def] at h₁' h₂'
  rcases h₁' with ⟨_, hdiff₁, ⟨Xp₁, Xm₁, hXp₁_c, hXp₁_e, hXm₁_c, hXm₁_e, hj₁⟩, hO₁⟩
  rcases h₂' with ⟨_, hdiff₂, ⟨Xp₂, Xm₂, hXp₂_c, hXp₂_e, hXm₂_c, hXm₂_e, hj₂⟩, hO₂⟩
  obtain ⟨hdetX₂, hdetXp₂, hdetXm₂⟩ :=
    isXRHPSolutionCore_det_eq_one_full h₂ hXp₂_c hXp₂_e hXm₂_c hXm₂_e hj₂
  let Q : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun z ↦ X₁ z * (X₂ z).adjugate
  let Qp : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun z ↦ Xp₁ z * (Xp₂ z).adjugate
  let Qm : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun z ↦ Xm₁ z * (Xm₂ z).adjugate
  have hQ_diff : ∀ i j : Fin 3, DifferentiableOn ℂ (fun z ↦ Q z i j) (sphere (0 : ℂ) 1)ᶜ :=
    matrix_mul_differentiableOn hdiff₁ (matrix3_adjugate_differentiableOn hdiff₂)
  have hQp_cont : ContinuousOn Qp (closedBall (0 : ℂ) 1) :=
    matrix_mul_continuousOn hXp₁_c (matrix3_adjugate_continuousOn hXp₂_c)
  have hQm_cont : ContinuousOn Qm (ball (0 : ℂ) 1)ᶜ :=
    matrix_mul_continuousOn hXm₁_c (matrix3_adjugate_continuousOn hXm₂_c)
  have hQjump : ∀ ζ ∈ sphere (0 : ℂ) 1, Qp ζ = Qm ζ := fun ζ hζ ↦ by
    have hζp : ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr
      (mem_sphere_zero_iff_norm.mp hζ).le
    have hζm : ζ ∈ (ball (0 : ℂ) 1)ᶜ := by
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt]; exact (mem_sphere_zero_iff_norm.mp hζ).ge
    have hinv_p : (Xp₂ ζ).adjugate = (Xp₂ ζ)⁻¹ :=
      (matrix_inv_eq_adjugate_of_det_eq_one (hdetXp₂ ζ hζp)).symm
    have hinv_m : (Xm₂ ζ).adjugate = (Xm₂ ζ)⁻¹ :=
      (matrix_inv_eq_adjugate_of_det_eq_one (hdetXm₂ ζ hζm)).symm
    have hJinv : jumpMatrixX w m s ζ * (jumpMatrixX w m s ζ)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (by rw [jumpMatrixX_det]; exact isUnit_one)
    have hinv_prod : (Xm₂ ζ * jumpMatrixX w m s ζ)⁻¹ =
        (jumpMatrixX w m s ζ)⁻¹ * (Xm₂ ζ)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (jumpMatrixX w m s ζ), hJinv, Matrix.one_mul,
        Matrix.mul_nonsing_inv _ (by rw [hdetXm₂ ζ hζm]; exact isUnit_one)]
    dsimp only [Qp, Qm]
    rw [hinv_p, hinv_m, hj₁ ζ hζ, hj₂ ζ hζ, hinv_prod, Matrix.mul_assoc,
      ← Matrix.mul_assoc (jumpMatrixX w m s ζ), hJinv, Matrix.one_mul]
  have hW_lim : ∀ (X : ℂ → Matrix (Fin 3) (Fin 3) ℂ),
      (∀ i j : Fin 3, (fun z : ℂ ↦ (X z * (matrixLambda m z)⁻¹ - (1 + z⁻¹ • matrixX1Inf)) i j)
        =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 : ℤ))) →
      ∀ i j : Fin 3, Tendsto (fun z : ℂ ↦ (X z * (matrixLambda m z)⁻¹) i j) (cobounded ℂ)
        (nhds ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)) := fun X hO i j ↦ by
    have h1 := tendsto_zero_of_isBigO_zpow (by norm_num : (-2 : ℤ) < 0) (hO i j)
    have h2 : Tendsto (fun z : ℂ ↦ (1 + z⁻¹ • matrixX1Inf) i j) (cobounded ℂ)
        (nhds ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)) := by
      have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) (cobounded ℂ) (nhds 0) := by
        simpa only [zpow_neg_one] using tendsto_zpow_neg_cobounded (by norm_num : (-1 : ℤ) < 0)
      simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
        tendsto_const_nhds.add (hinv.mul_const (matrixX1Inf i j))
    simpa only [Matrix.sub_apply, sub_add_cancel, zero_add] using h1.add h2
  have hW₁_lim := hW_lim X₁ hO₁
  have hW₂_lim := hW_lim X₂ hO₂
  have hQ_lim : ∀ i j : Fin 3,
      Tendsto (fun z : ℂ ↦ Q z i j) (cobounded ℂ)
        (nhds ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)) := fun i j ↦ by
    have hmul_lim : Tendsto (fun z : ℂ ↦
        ((X₁ z * (matrixLambda m z)⁻¹) * (X₂ z * (matrixLambda m z)⁻¹).adjugate) i j)
        (cobounded ℂ) (nhds ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)) := by
      have h1 : (1 : Matrix (Fin 3) (Fin 3) ℂ) i j =
          ((1 : Matrix (Fin 3) (Fin 3) ℂ) * (1 : Matrix (Fin 3) (Fin 3) ℂ).adjugate) i j := by
        simp
      rw [h1, Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
      exact tendsto_finsetSum Finset.univ fun k _ ↦
        (hW₁_lim i k).mul (matrix3_adjugate_tendsto hW₂_lim k j)
    refine hmul_lim.congr' ?_
    filter_upwards [eventually_ne_zero_cobounded, eventually_notMem_sphere_cobounded] with z hz0 hzs
    have hLunit : IsUnit (matrixLambda m z).det := by rw [matrixLambda_det m hz0]; exact isUnit_one
    have hW₂det : (X₂ z * (matrixLambda m z)⁻¹).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, matrixLambda_det m hz0, Ring.inverse_one,
        mul_one, hdetX₂ z hzs]
    have hinv2 : (X₂ z * (matrixLambda m z)⁻¹).adjugate =
        matrixLambda m z * (X₂ z).adjugate := by
      rw [← matrix_inv_eq_adjugate_of_det_eq_one hW₂det,
        ← matrix_inv_eq_adjugate_of_det_eq_one (hdetX₂ z hzs)]
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (matrixLambda m z)⁻¹,
        Matrix.nonsing_inv_mul _ hLunit, Matrix.one_mul,
        Matrix.mul_nonsing_inv _ (by rw [hdetX₂ z hzs]; exact isUnit_one)]
    rw [hinv2, Matrix.mul_assoc, ← Matrix.mul_assoc (matrixLambda m z)⁻¹,
      Matrix.nonsing_inv_mul _ hLunit, Matrix.one_mul]
  have hQ_eq : ∀ z ∉ sphere (0 : ℂ) 1, Q z = 1 := by
    intro z hz; ext i j
    obtain ⟨hE_diff, hE_off⟩ := Complex.differentiable_piecewise_sphere
      (hQ_diff i j) (continuousOn_pi.mp (continuousOn_pi.mp hQp_cont i) j)
      (fun w hw ↦ by dsimp only [Qp, Q]; rw [hXp₁_e hw, hXp₂_e hw])
      (continuousOn_pi.mp (continuousOn_pi.mp hQm_cont i) j)
      (fun w hw ↦ by dsimp only [Qm, Q]; rw [hXm₁_e hw, hXm₂_e hw])
      (fun ζ hζ ↦ congrFun (congrFun (hQjump ζ hζ) i) j)
    let E : ℂ → ℂ := fun w ↦ if ‖w‖ ≤ 1 then Qp w i j else Qm w i j
    have hE_lim : Tendsto E (cocompact ℂ) (nhds ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)) := by
      rw [← Metric.cobounded_eq_cocompact]
      refine (hQ_lim i j).congr' ?_
      filter_upwards [eventually_notMem_sphere_cobounded] with w hw
      exact (hE_off hw).symm
    exact (hE_off hz).symm.trans (hE_diff.apply_eq_of_tendsto_cocompact z hE_lim)
  intro z hz
  have hq : X₁ z * (X₂ z).adjugate = 1 := hQ_eq z hz
  calc X₁ z = (X₁ z * (X₂ z).adjugate) * X₂ z := by
        rw [Matrix.mul_assoc, Matrix.adjugate_mul, hdetX₂ z hz, one_smul, Matrix.mul_one]
    _ = X₂ z := by rw [hq, Matrix.one_mul]

/-- Corollary of `isXRHPSolutionCore_unique` for full `IsXRHPSolution`. -/
theorem isXRHPSolution_unique {w : ℂ → ℂ} {m : ℕ} {s : ℤ}
    {X₁ X₂ : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (h₁ : IsXRHPSolution w m s X₁) (h₂ : IsXRHPSolution w m s X₂) :
    Set.EqOn X₁ X₂ (sphere (0 : ℂ) 1)ᶜ :=
  isXRHPSolutionCore_unique h₁.toCore h₂.toCore

end XUniqueness

/-! ### Lemma 4: Column Symmetry via `matrixL` -/

section XColumnSymmetry

private lemma neg_zpow_of_even' (z : ℂ) {n : ℤ} (hn : Even n) : (-z) ^ n = z ^ n := by
  rw [neg_eq_neg_one_mul, mul_zpow, hn.neg_one_zpow, one_mul]

private lemma neg_zpow_of_odd' (z : ℂ) {n : ℤ} (hn : Odd n) : (-z) ^ n = -(z ^ n) := by
  rw [neg_eq_neg_one_mul, mul_zpow, hn.neg_one_zpow, neg_one_mul]

/-- Jump intertwining identity $\boldsymbol{J}_X(-z) \boldsymbol{L}(z) =
\boldsymbol{L}(z) \boldsymbol{J}_X(z)$ for $z \neq 0$. -/
theorem jumpMatrixX_intertwine (w : ℂ → ℂ) (m : ℕ) (s : ℤ) {z : ℂ} (hz : z ≠ 0) :
    jumpMatrixX w m s (-z) * matrixL z = matrixL z * jumpMatrixX w m s z := by
  have hk1 : jumpK1 w m s (-z) = jumpK1 w m s z := by
    rw [jumpK1_def, jumpK1_def, neg_neg]
    have hev : Even (-2 * (m : ℤ) - s - 2) ↔ Even s :=
      ⟨fun ⟨k, hk⟩ ↦ ⟨-k - m - 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨-k - m - 1, by omega⟩⟩
    by_cases hs : Even s
    · rw [neg_zpow_of_even' z (hev.mpr hs), hs.neg_one_zpow]; ring
    · have hodd : Odd s := Int.not_even_iff_odd.mp hs
      have hodd2 : Odd (-2 * (m : ℤ) - s - 2) := by
        rw [← Int.not_even_iff_odd, hev]; exact hs
      rw [neg_zpow_of_odd' z hodd2, hodd.neg_one_zpow]; ring
  have hk2 : jumpK2 w m s (-z) = jumpK2 w m s z + 2 * z * jumpK1 w m s z := by
    rw [jumpK2_def, jumpK2_def, jumpK1_def, neg_neg]
    have hev2 : Even (-2 * (m : ℤ) - s - 1) ↔ Odd s :=
      ⟨fun ⟨k, hk⟩ ↦ ⟨-k - m - 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨-k - m - 1, by omega⟩⟩
    have hzpow : z ^ (-2 * (m : ℤ) - s - 1) = z * z ^ (-2 * (m : ℤ) - s - 2) := by
      rw [show (-2 * (m : ℤ) - s - 1) = 1 + (-2 * (m : ℤ) - s - 2) by ring,
        zpow_add₀ hz, zpow_one]
    have hpow1 : (-1 : ℂ) ^ (s + 1) = -((-1 : ℂ) ^ s) := by
      rw [zpow_add₀ (by norm_num), zpow_one]; ring
    by_cases hs : Even s
    · have hodd2 : Odd (-2 * (m : ℤ) - s - 1) := by
        rw [← Int.not_even_iff_odd, hev2]; exact Int.not_odd_iff_even.mpr hs
      rw [neg_zpow_of_odd' z hodd2, hpow1, hs.neg_one_zpow, hzpow]; ring
    · have ho : Odd s := Int.not_even_iff_odd.mp hs
      rw [neg_zpow_of_even' z (hev2.mpr ho), hpow1, ho.neg_one_zpow, hzpow]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, hk1, hk2]; ring

/-- The intertwined matrix `z ↦ X (-z) * matrixL z` also solves `IsXRHPSolutionCore`. -/
theorem isXRHPSolutionCore_intertwine {w : ℂ → ℂ} {m : ℕ} {s : ℤ}
    {X : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hX : IsXRHPSolutionCore w m s X) :
    IsXRHPSolutionCore w m s (fun z ↦ X (-z) * matrixL z) := by
  rw [IsXRHPSolutionCore_def] at hX ⊢
  rcases hX with ⟨hm, hdiff, ⟨Xp, Xm, hXp_c, hXp_e, hXm_c, hXm_e, hj⟩, hO⟩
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
  · refine ⟨fun z ↦ Xp (-z) * matrixL z, fun z ↦ Xm (-z) * matrixL z, ?_, ?_, ?_, ?_, ?_⟩
    · exact matrix_mul_continuousOn
        (hXp_c.comp continuous_neg.continuousOn fun z hz ↦ by
          simpa [mem_closedBall_zero_iff] using hz)
        hL_cont.continuousOn
    · intro z hz
      have hnz : -z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
      simp only [hXp_e hnz]
    · exact matrix_mul_continuousOn
        (hXm_c.comp continuous_neg.continuousOn fun z hz ↦ by
          simpa [mem_compl_iff, mem_ball_zero_iff] using hz)
        hL_cont.continuousOn
    · intro z hz
      have hnz : -z ∈ (closedBall (0 : ℂ) 1)ᶜ := by
        simpa [mem_compl_iff, mem_closedBall_zero_iff] using hz
      simp only [hXm_e hnz]
    · intro ζ hζ
      have hζ0 : ζ ≠ 0 := by
        rw [mem_sphere_zero_iff_norm] at hζ
        exact norm_pos_iff.mp (by rw [hζ]; exact zero_lt_one)
      have hnζ : -ζ ∈ sphere (0 : ℂ) 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
      dsimp only
      rw [hj (-ζ) hnζ, Matrix.mul_assoc, jumpMatrixX_intertwine w m s hζ0, ← Matrix.mul_assoc]
  · intro i j
    have hXY_inf : matrixX1Inf = matrixY1Inf := by
      ext a b; simp [matrixX1Inf_apply, matrixY1Inf_apply]
    let W : ℂ → Matrix (Fin 3) (Fin 3) ℂ :=
      fun z ↦ X z * (matrixLambda m z)⁻¹ - (1 + z⁻¹ • matrixX1Inf)
    have hE21sq : matrixX1Inf * matrixX1Inf = 0 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]
    have hO_neg : ∀ a b : Fin 3,
        (fun z : ℂ ↦ W (-z) a b) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 : ℤ)) := fun a b ↦ by
      have h1 := isBigO_cobounded_comp_neg (hO a b)
      have hev : (fun z : ℂ ↦ (-z) ^ (-2 : ℤ)) = (fun z : ℂ ↦ z ^ (-2 : ℤ)) := by
        ext z; rw [neg_eq_neg_one_mul, mul_zpow, (Even.neg_one_zpow ⟨-1, by omega⟩), one_mul]
      simpa only [hev] using h1
    have hmul_O : (fun z : ℂ ↦ ∑ k : Fin 3,
        W (-z) i k * (1 + (2 * z⁻¹) • matrixX1Inf) k j) =O[cobounded ℂ]
        (fun z : ℂ ↦ z ^ (-2 : ℤ)) := by
      have hK : ∀ k : Fin 3, (fun z : ℂ ↦ (1 + (2 * z⁻¹) • matrixX1Inf) k j) =O[cobounded ℂ]
          (fun _ : ℂ ↦ (1 : ℂ)) := fun k ↦ by
        rw [Asymptotics.isBigO_iff]; refine ⟨3, ?_⟩
        filter_upwards [eventually_norm_gt_cobounded 1] with z hz
        have hinv : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz.le
        fin_cases k <;> fin_cases j <;> simp [Matrix.add_apply, Matrix.smul_apply]; linarith
      have hsum : (∑ k : Fin 3, fun z : ℂ ↦
          W (-z) i k * (1 + (2 * z⁻¹) • matrixX1Inf) k j) =O[cobounded ℂ]
          (fun z : ℂ ↦ z ^ (-2 : ℤ)) :=
        Asymptotics.IsBigO.sum fun k _ ↦ by
          simpa only [mul_one] using (hO_neg i k).mul (hK k)
      have heq : (fun z : ℂ ↦ ∑ k : Fin 3, W (-z) i k * (1 + (2 * z⁻¹) • matrixX1Inf) k j) =
          ∑ k : Fin 3, fun z : ℂ ↦ W (-z) i k * (1 + (2 * z⁻¹) • matrixX1Inf) k j := by
        ext z; simp
      rw [heq]; exact hsum
    refine hmul_O.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ne_zero_cobounded] with z hz0
    have hLdet : IsUnit (matrixLambda m z).det := by rw [matrixLambda_det m hz0]; exact isUnit_one
    have hconj : X (-z) * matrixL z * (matrixLambda m z)⁻¹ =
        (X (-z) * (matrixLambda m (-z))⁻¹) * (1 + (2 * z⁻¹) • matrixX1Inf) := by
      calc X (-z) * matrixL z * (matrixLambda m z)⁻¹
          = X (-z) * (1 * (matrixL z * (matrixLambda m z)⁻¹)) := by
            rw [Matrix.one_mul, Matrix.mul_assoc]
        _ = X (-z) * (((matrixLambda m z)⁻¹ * matrixLambda m z) *
              (matrixL z * (matrixLambda m z)⁻¹)) := by
            rw [Matrix.nonsing_inv_mul _ hLdet]
        _ = X (-z) * (matrixLambda m (-z))⁻¹ *
              (matrixLambda m z * matrixL z * (matrixLambda m z)⁻¹) := by
            rw [matrixLambda_neg m z]; simp only [Matrix.mul_assoc]
        _ = (X (-z) * (matrixLambda m (-z))⁻¹) * (1 + (2 * z⁻¹) • matrixX1Inf) := by
            rw [matrixLambda_mul_matrixL_mul_inv m hz0, hXY_inf]
    have hXneg : X (-z) * (matrixLambda m (-z))⁻¹ =
        W (-z) + (1 + (-z)⁻¹ • matrixX1Inf) := by
      simp only [W, sub_add_cancel]
    have hid : (1 + (-z)⁻¹ • matrixX1Inf) * (1 + (2 * z⁻¹) • matrixX1Inf) =
        1 + z⁻¹ • matrixX1Inf := by
      rw [mul_add, add_mul, add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_smul, Matrix.one_mul, smul_smul, hE21sq, smul_zero, add_zero,
        inv_neg, add_assoc, ← add_smul]
      congr 2; ring
    have hdiff_eq : X (-z) * matrixL z * (matrixLambda m z)⁻¹ - (1 + z⁻¹ • matrixX1Inf) =
        W (-z) * (1 + (2 * z⁻¹) • matrixX1Inf) := by
      rw [hconj, hXneg, add_mul, hid, add_sub_cancel_right]
    rw [hdiff_eq, Matrix.mul_apply]

/-- Lemma 4 (Eq. (45)): any solution `X` of
`IsXRHPSolutionCore` satisfies `X z = X (-z) * matrixL z` for all `z ∉ Metric.sphere 0 1`. -/
theorem isXRHPSolutionCore_eq_neg_mul_matrixL {w : ℂ → ℂ} {m : ℕ} {s : ℤ}
    {X : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hX : IsXRHPSolutionCore w m s X) :
    ∀ z ∉ sphere (0 : ℂ) 1, X z = X (-z) * matrixL z :=
  fun _ hz ↦ isXRHPSolutionCore_unique hX (isXRHPSolutionCore_intertwine hX) hz

/-- Lemma 4 (column 2 evenness): `X z j 1 = X (-z) j 1` for all
`z ∉ Metric.sphere 0 1` and `j : Fin 3`. -/
theorem isXRHPSolutionCore_col_one_even {w : ℂ → ℂ} {m : ℕ} {s : ℤ}
    {X : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hX : IsXRHPSolutionCore w m s X) :
    ∀ z ∉ sphere (0 : ℂ) 1, ∀ j : Fin 3, X z j 1 = X (-z) j 1 := by
  intro z hz j
  have h := congrFun (congrFun (isXRHPSolutionCore_eq_neg_mul_matrixL hX z hz) j) 1
  simpa [Matrix.mul_apply, Fin.sum_univ_three] using h

/-- Lemma 4 (Eq. (46)):
`X z j 1 = (X z j 0 - X (-z) j 0) / (2 * z)` for all `z ∉ Metric.sphere 0 1`, `z ≠ 0`, `j : Fin 3`.
-/
theorem isXRHPSolutionCore_col_one_eq {w : ℂ → ℂ} {m : ℕ} {s : ℤ}
    {X : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hX : IsXRHPSolutionCore w m s X) :
    ∀ z ∉ sphere (0 : ℂ) 1, z ≠ 0 → ∀ j : Fin 3,
      X z j 1 = (X z j 0 - X (-z) j 0) / (2 * z) := by
  intro z hz hz0 j
  have h0 := congrFun (congrFun (isXRHPSolutionCore_eq_neg_mul_matrixL hX z hz) j) 0
  have hev := isXRHPSolutionCore_col_one_even hX z hz j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, matrixL_apply, mul_one, mul_zero,
    add_zero] at h0
  rw [← hev] at h0
  exact eq_div_of_mul_eq (mul_ne_zero two_ne_zero hz0) (by linear_combination -h0)

/-- Lemma 4 (column 3 evenness): `X z j 2 = X (-z) j 2` for all
`z ∉ Metric.sphere 0 1` and `j : Fin 3`. -/
theorem isXRHPSolutionCore_col_two_even {w : ℂ → ℂ} {m : ℕ} {s : ℤ}
    {X : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hX : IsXRHPSolutionCore w m s X) :
    ∀ z ∉ sphere (0 : ℂ) 1, ∀ j : Fin 3, X z j 2 = X (-z) j 2 := by
  intro z hz j
  have h := congrFun (congrFun (isXRHPSolutionCore_eq_neg_mul_matrixL hX z hz) j) 2
  simpa [Matrix.mul_apply, Fin.sum_univ_three] using h

end XColumnSymmetry

/-! ### Lemma 15 -/

section LargeZSOrthogonality

/-- If `q.natDegree ≤ n` and `q.eval 0 = 1`, then `recipPoly n q` is monic of `natDegree = n`. -/
theorem recipPoly_monic_and_natDegree {n : ℕ} {q : Polynomial ℂ} (hqdeg : q.natDegree ≤ n)
    (hq0 : q.eval 0 = 1) :
    (recipPoly n q).Monic ∧ (recipPoly n q).natDegree = n := by
  have hdeg : (recipPoly n q).natDegree ≤ n := natDegree_recipPoly_le hqdeg
  have hcoeff : (recipPoly n q).coeff n = 1 := by
    rw [coeff_recipPoly, Polynomial.revAt_le le_rfl, Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero, hq0]
  have hmon : (recipPoly n q).Monic :=
    Polynomial.monic_of_natDegree_le_of_coeff_eq_one n hdeg hcoeff
  have hnat : (recipPoly n q).natDegree = n :=
    le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))
  exact ⟨hmon, hnat⟩

private lemma holderOn_sphere_slantedRSJump {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (s : ℤ) (m : ℕ) (F : Polynomial ℂ) :
    ∃ HΔ : ℝ, ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖ζ ^ (-2 * (m : ℤ) - s - 2) * (F.eval ζ * w ζ + (-1 : ℂ) ^ s * F.eval (-ζ) * w (-ζ)) -
        η ^ (-2 * (m : ℤ) - s - 2) *
          (F.eval η * w η + (-1 : ℂ) ^ s * F.eval (-η) * w (-η))‖ ≤
        HΔ * ‖ζ - η‖ ^ α := by
  obtain ⟨HF, hHF⟩ := Complex.holderOn_sphere_polynomial F hα hα1
  obtain ⟨HFw, hHFw⟩ := Complex.holderOn_sphere_mul hα hHF hwH
  have hneg : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖F.eval (-ζ) * w (-ζ) - F.eval (-η) * w (-η)‖ ≤ HFw * ‖ζ - η‖ ^ α :=
    Complex.holderOn_sphere_comp_neg hHFw
  have hsmul := Complex.holderOn_sphere_smul ((-1 : ℂ) ^ s) hneg
  have hsum := Complex.holderOn_sphere_add hHFw hsmul
  obtain ⟨Hz, hHz⟩ := Complex.holderOn_sphere_zpow (-2 * (m : ℤ) - s - 2) hα hα1
  obtain ⟨HΔ, hHΔ⟩ := Complex.holderOn_sphere_mul hα hHz hsum
  exact ⟨HΔ, fun ζ hζ η hη ↦ by simpa [mul_assoc] using hHΔ ζ hζ η hη⟩

/-- Lemma 15 (part 1): Cauchy-transform identification
for `H` on `(Metric.sphere 0 1)ᶜ`. -/
theorem eqOn_circleCauchyTransform_of_slantedRS_jump {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α)
    (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    {s : ℤ} (m : ℕ) {n : ℕ} (F : Polynomial ℂ)
    {Hfn Hp Hm : ℂ → ℂ}
    (hH : DifferentiableOn ℂ Hfn (sphere (0 : ℂ) 1)ᶜ)
    (hHp_c : ContinuousOn Hp (closedBall (0 : ℂ) 1)) (hHp_e : EqOn Hp Hfn (ball (0 : ℂ) 1))
    (hHm_c : ContinuousOn Hm (ball (0 : ℂ) 1)ᶜ) (hHm_e : EqOn Hm Hfn (closedBall (0 : ℂ) 1)ᶜ)
    (hjump : ∀ ζ ∈ sphere (0 : ℂ) 1, Hp ζ - Hm ζ = ζ ^ (-2 * (m : ℤ) - s - 2) *
      (F.eval ζ * w ζ + (-1 : ℂ) ^ s * F.eval (-ζ) * w (-ζ)))
    (hdecay : Hfn =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 * (n : ℤ) - 2))) :
    EqOn Hfn (Complex.circleCauchyTransform fun ζ ↦ ζ ^ (-2 * (m : ℤ) - s - 2) *
      (F.eval ζ * w ζ + (-1 : ℂ) ^ s * F.eval (-ζ) * w (-ζ))) (sphere (0 : ℂ) 1)ᶜ := by
  obtain ⟨HΔ, hΔ⟩ := holderOn_sphere_slantedRSJump hα hα1 hwH s m F
  have hinf : Tendsto Hfn (cobounded ℂ) (nhds 0) :=
    tendsto_zero_of_isBigO_zpow (by omega) hdecay
  exact Complex.eqOn_circleCauchyTransform_of_jump hα hα1 hΔ hH hHp_c hHp_e hHm_c hHm_e hjump hinf

/-- Lemma 15 (part 2): vanishing of the slanted
orthogonal pairings `circleSlantedPairingRS w s (Polynomial.X ^ k) (recipPoly (2 * m - t) q)`
for `k < 2 * m - t`. -/
theorem circleSlantedPairingRS_of_jump_decay {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α)
    (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    {s : ℤ} {m t : ℕ} (hm : 1 ≤ m) (ht : t ≤ 2) {q : Polynomial ℂ}
    (hqdeg : q.natDegree ≤ 2 * m - t)
    {Hfn Hp Hm : ℂ → ℂ}
    (hH : DifferentiableOn ℂ Hfn (sphere (0 : ℂ) 1)ᶜ)
    (hHp_c : ContinuousOn Hp (closedBall (0 : ℂ) 1)) (hHp_e : EqOn Hp Hfn (ball (0 : ℂ) 1))
    (hHm_c : ContinuousOn Hm (ball (0 : ℂ) 1)ᶜ) (hHm_e : EqOn Hm Hfn (closedBall (0 : ℂ) 1)ᶜ)
    (hjump : ∀ ζ ∈ sphere (0 : ℂ) 1, Hp ζ - Hm ζ = ζ ^ (-2 * (m : ℤ) - s - 2) *
      ((Polynomial.X ^ t * q).eval ζ * w ζ +
        (-1 : ℂ) ^ s * (Polynomial.X ^ t * q).eval (-ζ) * w (-ζ)))
    (hdecay : Hfn =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 * ((2 * m - t : ℕ) : ℤ) - 2))) :
    ∀ k < 2 * m - t,
      circleSlantedPairingRS w s (Polynomial.X ^ k) (recipPoly (2 * m - t) q) = 0 := by
  let n : ℕ := 2 * m - t
  let F : Polynomial ℂ := Polynomial.X ^ t * q
  let S : Polynomial ℂ := recipPoly n q
  let Δ : ℂ → ℂ := fun ζ ↦ ζ ^ (-2 * (m : ℤ) - s - 2) *
    (F.eval ζ * w ζ + (-1 : ℂ) ^ s * F.eval (-ζ) * w (-ζ))
  have hEq := eqOn_circleCauchyTransform_of_slantedRS_jump hα hα1 hwH m F hH hHp_c hHp_e hHm_c
    hHm_e hjump hdecay
  obtain ⟨HΔ, hΔ⟩ := holderOn_sphere_slantedRSJump hα hα1 hwH s m F
  have hΔ_cont : ContinuousOn Δ (sphere (0 : ℂ) 1) := continuousOn_of_holder_sphere hα hΔ
  have hΔ_int : CircleIntegrable Δ 0 1 := circleIntegrable_of_holder_sphere hα hΔ
  have hΔ_exp : Continuous fun θ : ℝ ↦ Δ (Complex.exp (Complex.I * θ)) :=
    hΔ_cont.comp_continuous continuous_exp_I_mul' exp_I_mul_mem_sphere'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * Real.pi)) hΔ_exp.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, by positivity⟩)
  have hcoeff : ∀ ℓ : ℕ, ℓ < 2 * n + 1 →
      Complex.circleFourierCoeff Δ (-((ℓ + 1 : ℕ) : ℤ)) = 0 := by
    intro ℓ
    induction ℓ using Nat.strong_induction_on with
    | ind ℓ ih =>
      intro hℓ
      have hprev : ∀ j : ℕ, j < ℓ →
          Complex.circleFourierCoeff Δ (-((j + 1 : ℕ) : ℤ)) = 0 :=
        fun j hj ↦ ih j hj (hj.trans hℓ)
      have hH_lim : Tendsto (fun z : ℂ ↦ z ^ ((ℓ + 1 : ℕ) : ℤ) * Hfn z) (cobounded ℂ) (nhds 0) := by
        have hO : (fun z : ℂ ↦ z ^ ((ℓ + 1 : ℕ) : ℤ) * Hfn z) =O[cobounded ℂ]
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
                  rw [norm_mul, norm_div, norm_zpow, norm_exp_I_mul', one_zpow, one_div]
                  have hden : ‖z‖ / 2 ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) - z‖ := by
                    have h1 := norm_sub_norm_le z (Complex.exp (Complex.I * (θ : ℂ)))
                    rw [norm_sub_rev, norm_exp_I_mul'] at h1; linarith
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
      have hEq_lim : Tendsto (fun z : ℂ ↦ z ^ ((ℓ + 1 : ℕ) : ℤ) * Hfn z -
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
            = Δ ζ * ζ ^ ((ℓ + 1 : ℕ) : ℤ) * (z / (ζ - z) - ζ / (ζ - z)) := by rw [hfrac]; ring
          _ = _ := by ring
      have hzero := hH_lim.sub hRem_lim
      rw [sub_zero] at hzero
      exact neg_eq_zero.mp (tendsto_nhds_unique hEq_lim hzero)
  intro k hk
  have hℓ := hcoeff (2 * k + 1) (by omega)
  have heq_idx : -(((2 * k + 1 + 1 : ℕ) : ℤ)) = -(2 * (k : ℤ) + 2) := by omega
  rw [heq_idx] at hℓ
  have htm : t ≤ 2 * m := ht.trans (Nat.le_mul_of_pos_right 2 hm)
  have hF_eval : ∀ ζ : ℂ, ζ ≠ 0 → F.eval ζ = ζ ^ (2 * m) * S.eval ζ⁻¹ := fun ζ hζ0 ↦ by
    dsimp only [F, S]
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      eval_recipPoly_eq_pow_mul_eval_inv hqdeg (inv_ne_zero hζ0), inv_inv]
    calc ζ ^ t * q.eval ζ = ζ ^ t * (ζ * ζ⁻¹) ^ n * q.eval ζ := by
          rw [mul_inv_cancel₀ hζ0, one_pow, mul_one]
      _ = (ζ ^ t * ζ ^ n) * ((ζ⁻¹) ^ n * q.eval ζ) := by rw [mul_pow]; ring
      _ = ζ ^ (2 * m) * ((ζ⁻¹) ^ n * q.eval ζ) := by
          rw [← pow_add, show t + n = 2 * m from Nat.add_sub_of_le htm]
  have hF_neg_eval : ∀ ζ : ℂ, ζ ≠ 0 → F.eval (-ζ) = ζ ^ (2 * m) * S.eval (-ζ)⁻¹ := fun ζ hζ0 ↦ by
    have hpow : (-ζ) ^ (2 * m) = ζ ^ (2 * m) := by rw [pow_mul, neg_sq, ← pow_mul]
    rw [hF_eval (-ζ) (neg_ne_zero.mpr hζ0), hpow]
  have hwC := continuousOn_of_holder_sphere hα hwH
  have hsp : ∀ ζ ∈ sphere (0 : ℂ) 1, ζ ≠ 0 := fun ζ hζ ↦
    norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hζ]; exact zero_lt_one)
  have hgC : ContinuousOn (fun ζ : ℂ ↦ S.eval ζ⁻¹ * w ζ) (sphere (0 : ℂ) 1) :=
    (S.differentiable.continuous.comp_continuousOn
      (continuousOn_inv₀.mono fun ζ hζ ↦ hsp ζ hζ)).mul hwC
  have hzpowC : ContinuousOn (fun ζ : ℂ ↦ ζ ^ (-s - 2)) (sphere (0 : ℂ) 1) :=
    continuousOn_id.zpow₀ _ fun ζ hζ ↦ Or.inl (hsp ζ hζ)
  have hci1 : CircleIntegrable (fun ζ ↦ S.eval ζ⁻¹ * w ζ * ζ ^ (-s - 2)) 0 1 :=
    (hgC.mul hzpowC).circleIntegrable (by norm_num)
  have hci2 : CircleIntegrable
      (fun ζ ↦ (-1 : ℂ) ^ s * (S.eval (-ζ)⁻¹ * w (-ζ)) * ζ ^ (-s - 2)) 0 1 := by
    have hnegC : ContinuousOn (fun ζ : ℂ ↦ S.eval (-ζ)⁻¹ * w (-ζ)) (sphere (0 : ℂ) 1) :=
      hgC.comp continuous_neg.continuousOn fun ζ hζ ↦ by
        simpa [mem_sphere_zero_iff_norm] using hζ
    exact ((continuousOn_const.mul hnegC).mul hzpowC).circleIntegrable (by norm_num)
  let Δ' : ℂ → ℂ := fun ζ ↦
    S.eval ζ⁻¹ * w ζ * ζ ^ (-s - 2) + (-1 : ℂ) ^ s * (S.eval (-ζ)⁻¹ * w (-ζ)) * ζ ^ (-s - 2)
  have hcongr_Δ : EqOn Δ Δ' (sphere (0 : ℂ) 1) := fun ζ hζ ↦ by
    have hζ0 := hsp ζ hζ
    have hexp : ζ ^ (-2 * (m : ℤ) - s - 2) * ζ ^ (2 * m) = ζ ^ (-s - 2) := by
      rw [← zpow_natCast ζ (2 * m), ← zpow_add₀ hζ0]; congr 1; omega
    dsimp only [Δ, Δ']
    rw [hF_eval ζ hζ0, hF_neg_eval ζ hζ0]
    linear_combination (S.eval ζ⁻¹ * w ζ + (-1 : ℂ) ^ s * S.eval (-ζ)⁻¹ * w (-ζ)) * hexp
  have hcm1 : Complex.circleFourierCoeff Δ (-(2 * (k : ℤ) + 2)) =
      circleMoment Δ' (-(2 * (k : ℤ) + 2)) := by
    rw [← circleMoment_def]; exact circleMoment_congr_sphere hcongr_Δ _
  have h2 : (fun ζ ↦ (-1 : ℂ) ^ s * (S.eval (-ζ)⁻¹ * w (-ζ)) * ζ ^ (-s - 2)) =
      fun ζ ↦ (-1 : ℂ) ^ s * (S.eval (-ζ)⁻¹ * w (-ζ) * ζ ^ (-s - 2)) := by ext ζ; ring
  have hcm_eq : circleMoment Δ' (-(2 * (k : ℤ) + 2)) =
      2 * circleMoment (fun ζ ↦ S.eval ζ⁻¹ * w ζ) (-(2 * (k : ℤ) - s)) := by
    dsimp only [Δ']
    have hneg_cm := circleMoment_comp_neg (fun u ↦ S.eval u⁻¹ * w u)
      (-(2 * (k : ℤ) + 2) - (-s - 2))
    have hneg_fn : (fun ζ ↦ S.eval (-ζ)⁻¹ * w (-ζ)) = fun ζ ↦ (fun u ↦ S.eval u⁻¹ * w u) (-ζ) :=
      rfl
    rw [circleMoment_add hci1 hci2, circleMoment_mul_zpow, h2, circleMoment_smul,
      circleMoment_mul_zpow, hneg_fn, hneg_cm]
    have hidx : -(2 * (k : ℤ) + 2) - (-s - 2) = -(2 * (k : ℤ) - s) := by ring
    have hsign : (-1 : ℂ) ^ s * (-1 : ℂ) ^ (-(2 * (k : ℤ) - s)) = 1 := by
      rw [← zpow_add₀ (by norm_num)]; exact Even.neg_one_zpow ⟨s - k, by omega⟩
    rw [hidx, ← mul_assoc, hsign, one_mul]; ring
  have hpair_eq : circleMoment (fun ζ ↦ S.eval ζ⁻¹ * w ζ) (-(2 * (k : ℤ) - s)) =
      circleSlantedPairingRS w s (Polynomial.X ^ k) S := by
    rw [circleSlantedPairingRS_def, ← circleMoment_def,
      show -(2 * (k : ℤ) - s) = 0 - (2 * (k : ℤ) - s) by ring, ← circleMoment_mul_zpow]
    refine circleMoment_congr_sphere (fun ζ hζ ↦ ?_) 0
    have hζ0 := hsp ζ hζ
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    have hpow : (ζ ^ 2) ^ k * S.eval ζ⁻¹ * w ζ * ζ ^ (-s) =
        S.eval ζ⁻¹ * w ζ * ζ ^ (2 * (k : ℤ) - s) := by
      rw [← pow_mul, ← zpow_natCast ζ (2 * k), Nat.cast_mul, Nat.cast_ofNat]
      calc ζ ^ (2 * (k : ℤ)) * S.eval ζ⁻¹ * w ζ * ζ ^ (-s)
          = S.eval ζ⁻¹ * w ζ * (ζ ^ (2 * (k : ℤ)) * ζ ^ (-s)) := by ring
        _ = _ := by rw [← zpow_add₀ hζ0, ← sub_eq_add_neg]
    exact hpow.symm
  rw [hℓ, hcm_eq, hpair_eq] at hcm1
  exact (mul_eq_zero.mp hcm1.symm).resolve_left two_ne_zero

/-- Combined statement of Lemma 15: `S := recipPoly n q`
is monic of degree `n = 2 * m - t` and satisfies `circleSlantedPairingRS w s (X ^ k) S = 0`
for all `k < n`. -/
theorem large_z_gives_S_orthogonality {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    {s : ℤ} {m t : ℕ} (hm : 1 ≤ m) (ht : t ≤ 2) {q : Polynomial ℂ}
    (hqdeg : q.natDegree ≤ 2 * m - t) (hq0 : q.eval 0 = 1)
    {Hfn Hp Hm : ℂ → ℂ}
    (hH : DifferentiableOn ℂ Hfn (sphere (0 : ℂ) 1)ᶜ)
    (hHp_c : ContinuousOn Hp (closedBall (0 : ℂ) 1)) (hHp_e : EqOn Hp Hfn (ball (0 : ℂ) 1))
    (hHm_c : ContinuousOn Hm (ball (0 : ℂ) 1)ᶜ) (hHm_e : EqOn Hm Hfn (closedBall (0 : ℂ) 1)ᶜ)
    (hjump : ∀ ζ ∈ sphere (0 : ℂ) 1, Hp ζ - Hm ζ = ζ ^ (-2 * (m : ℤ) - s - 2) *
      ((Polynomial.X ^ t * q).eval ζ * w ζ +
        (-1 : ℂ) ^ s * (Polynomial.X ^ t * q).eval (-ζ) * w (-ζ)))
    (hdecay : Hfn =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 * ((2 * m - t : ℕ) : ℤ) - 2))) :
    let n : ℕ := 2 * m - t
    let S : Polynomial ℂ := recipPoly n q
    S.Monic ∧ S.natDegree = n ∧ ∀ k < n, circleSlantedPairingRS w s (Polynomial.X ^ k) S = 0 :=
  ⟨(recipPoly_monic_and_natDegree hqdeg hq0).1,
   (recipPoly_monic_and_natDegree hqdeg hq0).2,
   circleSlantedPairingRS_of_jump_decay hα hα1 hwH hm ht hqdeg hH hHp_c hHp_e hHm_c hHm_e
     hjump hdecay⟩

end LargeZSOrthogonality

/-! ### Generalized Associated Cauchy Transforms for Arbitrary Polynomials -/

section AssocHGen

/-- Generalized Cauchy density `P(ζ⁻¹) w(ζ) ζ^(-s - 2)` for an arbitrary polynomial `P`. -/
noncomputable def hS0Gen (w : ℂ → ℂ) (s : ℤ) (P : Polynomial ℂ) (ζ : ℂ) : ℂ :=
  P.eval ζ⁻¹ * w ζ * ζ ^ (-s - 2)

/-- Definitional formula for `hS0Gen`. -/
theorem hS0Gen_def (w : ℂ → ℂ) (s : ℤ) (P : Polynomial ℂ) :
    hS0Gen w s P = fun ζ ↦ P.eval ζ⁻¹ * w ζ * ζ ^ (-s - 2) := by
  unfold hS0Gen; rfl

/-- Pointwise evaluation of `hS0Gen`. -/
@[simp, grind =] theorem hS0Gen_apply (w : ℂ → ℂ) (s : ℤ) (P : Polynomial ℂ) (ζ : ℂ) :
    hS0Gen w s P ζ = P.eval ζ⁻¹ * w ζ * ζ ^ (-s - 2) := by
  unfold hS0Gen; rfl

/-- Generalized associated transform for an arbitrary polynomial `P`, defined off `sphere 0 1`
via the additive unit-circle Cauchy transform. -/
noncomputable def assocHGen (w : ℂ → ℂ) (s : ℤ) (P : Polynomial ℂ) (z : ℂ) : ℂ :=
  Complex.circleCauchyTransform (hS0Gen w s P) z +
    Complex.circleCauchyTransform (hS0Gen w s P) (-z)

/-- Definitional formula for `assocHGen`. -/
theorem assocHGen_def (w : ℂ → ℂ) (s : ℤ) (P : Polynomial ℂ) :
    assocHGen w s P = fun z ↦ Complex.circleCauchyTransform (hS0Gen w s P) z +
      Complex.circleCauchyTransform (hS0Gen w s P) (-z) := by
  unfold assocHGen; rfl

/-- Pointwise evaluation of `assocHGen`. -/
@[simp, grind =] theorem assocHGen_apply (w : ℂ → ℂ) (s : ℤ) (P : Polynomial ℂ) (z : ℂ) :
    assocHGen w s P z = Complex.circleCauchyTransform (hS0Gen w s P) z +
      Complex.circleCauchyTransform (hS0Gen w s P) (-z) := by
  unfold assocHGen; rfl

/-- Continuous interior extension of `assocHGen w s P` to `Metric.closedBall 0 1`. -/
noncomputable def assocHGenPlus (w : ℂ → ℂ) (s : ℤ) (P : Polynomial ℂ) (z : ℂ) : ℂ :=
  Complex.circleCauchyExtPlus (hS0Gen w s P) z +
    Complex.circleCauchyExtPlus (hS0Gen w s P) (-z)

/-- Definitional formula for `assocHGenPlus`. -/
theorem assocHGenPlus_def (w : ℂ → ℂ) (s : ℤ) (P : Polynomial ℂ) :
    assocHGenPlus w s P = fun z ↦ Complex.circleCauchyExtPlus (hS0Gen w s P) z +
      Complex.circleCauchyExtPlus (hS0Gen w s P) (-z) := by
  unfold assocHGenPlus; rfl

/-- Pointwise evaluation of `assocHGenPlus`. -/
@[simp, grind =] theorem assocHGenPlus_apply (w : ℂ → ℂ) (s : ℤ) (P : Polynomial ℂ) (z : ℂ) :
    assocHGenPlus w s P z = Complex.circleCauchyExtPlus (hS0Gen w s P) z +
      Complex.circleCauchyExtPlus (hS0Gen w s P) (-z) := by
  unfold assocHGenPlus; rfl

/-- Continuous exterior extension of `assocHGen w s P` to `(Metric.ball 0 1)ᶜ`. -/
noncomputable def assocHGenMinus (w : ℂ → ℂ) (s : ℤ) (P : Polynomial ℂ) (z : ℂ) : ℂ :=
  Complex.circleCauchyExtMinus (hS0Gen w s P) z +
    Complex.circleCauchyExtMinus (hS0Gen w s P) (-z)

/-- Definitional formula for `assocHGenMinus`. -/
theorem assocHGenMinus_def (w : ℂ → ℂ) (s : ℤ) (P : Polynomial ℂ) :
    assocHGenMinus w s P = fun z ↦ Complex.circleCauchyExtMinus (hS0Gen w s P) z +
      Complex.circleCauchyExtMinus (hS0Gen w s P) (-z) := by
  unfold assocHGenMinus; rfl

/-- Pointwise evaluation of `assocHGenMinus`. -/
@[simp, grind =] theorem assocHGenMinus_apply (w : ℂ → ℂ) (s : ℤ) (P : Polynomial ℂ) (z : ℂ) :
    assocHGenMinus w s P z = Complex.circleCauchyExtMinus (hS0Gen w s P) z +
      Complex.circleCauchyExtMinus (hS0Gen w s P) (-z) := by
  unfold assocHGenMinus; rfl

/-- Identification `assocHGen w s (polyS (circleMoment w) s n) z = assocH w s n z` off
`Metric.sphere 0 1`. -/
theorem assocHGen_eq_assocH {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) (s : ℤ) (n : ℕ)
    {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) :
    assocHGen w s (polyS (circleMoment w) s n) z = assocH w s n z := by
  have hS : hS0Gen w s (polyS (circleMoment w) s n) = hS0 w s n := by
    ext ζ; rw [hS0Gen_apply, hS0_apply]
  rw [assocHGen_apply, hS, ← assocH_eq_circleCauchyTransform_add_alt hw s n hz]

private lemma intervalIntegrable_poly_inv_w_zpow_mul' {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (P : Polynomial ℂ) (k : ℤ) {G : ℝ → ℂ} (hG : Continuous G) :
    IntervalIntegrable (fun θ : ℝ ↦ P.eval (Complex.exp (Complex.I * θ))⁻¹ *
      w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ k * G θ)
      volume 0 (2 * Real.pi) := by
  have hw' : IntervalIntegrable (fun θ : ℝ ↦ w (Complex.exp (Complex.I * θ)))
      volume 0 (2 * Real.pi) :=
    ((circleIntegrable_def w 0 1).mp hw).congr fun θ _ ↦ by rw [circleMap_zero_one_eq_exp']
  have hPG : Continuous fun θ : ℝ ↦ P.eval (Complex.exp (Complex.I * θ))⁻¹ *
      (Complex.exp (Complex.I * θ)) ^ k * G θ :=
    ((P.differentiable.continuous.comp (continuous_exp_I_mul'.inv₀ exp_I_mul_ne_zero')).mul
      (continuous_exp_I_mul'.zpow₀ k fun θ ↦ Or.inl (exp_I_mul_ne_zero' θ))).mul hG
  exact (hw'.mul_continuousOn hPG.continuousOn).congr fun θ _ ↦ by ring

private lemma circleIntegrable_hS0Gen {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) (s : ℤ)
    (P : Polynomial ℂ) : CircleIntegrable (hS0Gen w s P) 0 1 := by
  rw [circleIntegrable_def]
  exact (intervalIntegrable_poly_inv_w_zpow_mul' hw P (-s - 2) continuous_const).congr
    fun θ _ ↦ by rw [circleMap_zero_one_eq_exp', hS0Gen_apply, mul_one]

private lemma holderOn_sphere_poly_inv' (p : Polynomial ℂ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ H : ℝ, ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖p.eval ζ⁻¹ - p.eval η⁻¹‖ ≤ H * ‖ζ - η‖ ^ α := by
  obtain ⟨Hp, hHp⟩ := Complex.holderOn_sphere_polynomial p hα hα1
  refine ⟨Hp, fun ζ hζ η hη ↦ ?_⟩
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hη1 : ‖η‖ = 1 := mem_sphere_zero_iff_norm.mp hη
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by rw [hζ1]; exact zero_lt_one)
  have hη0 : η ≠ 0 := norm_pos_iff.mp (by rw [hη1]; exact zero_lt_one)
  have hdist : ‖ζ⁻¹ - η⁻¹‖ = ‖ζ - η‖ := by
    rw [show ζ⁻¹ - η⁻¹ = (η - ζ) / (ζ * η) by field_simp [hζ0, hη0], norm_div, norm_mul,
      hζ1, hη1, mul_one, div_one, norm_sub_rev]
  simpa only [hdist] using hHp ζ⁻¹ (by simp [hζ1]) η⁻¹ (by simp [hη1])

private lemma holderOn_sphere_hS0Gen {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (s : ℤ) (P : Polynomial ℂ) :
    ∃ Hs : ℝ, ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖hS0Gen w s P ζ - hS0Gen w s P η‖ ≤ Hs * ‖ζ - η‖ ^ α := by
  obtain ⟨H1, hH1⟩ := holderOn_sphere_poly_inv' P hα hα1
  obtain ⟨H2, hH2⟩ := Complex.holderOn_sphere_mul hα hH1 hwH
  obtain ⟨H3, hH3⟩ := Complex.holderOn_sphere_zpow (-s - 2) hα hα1
  obtain ⟨Hs, hHs⟩ := Complex.holderOn_sphere_mul hα hH2 hH3
  exact ⟨Hs, fun ζ hζ η hη ↦ by simpa only [hS0Gen_apply] using hHs ζ hζ η hη⟩

/-- Holomorphicity of `assocHGen w s P` on `(Metric.sphere 0 1)ᶜ`. -/
theorem differentiableOn_assocHGen {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) (s : ℤ)
    (P : Polynomial ℂ) :
    DifferentiableOn ℂ (assocHGen w s P) (sphere (0 : ℂ) 1)ᶜ := by
  have hc := Complex.differentiableOn_circleCauchyTransform_compl_sphere
    (circleIntegrable_hS0Gen hw s P)
  have hc_neg : DifferentiableOn ℂ (fun z ↦ Complex.circleCauchyTransform (hS0Gen w s P) (-z))
      (sphere (0 : ℂ) 1)ᶜ :=
    hc.comp differentiable_neg.differentiableOn fun z hz ↦ by
      simpa [mem_sphere_zero_iff_norm] using hz
  exact (hc.add hc_neg).congr fun z _ ↦ by simp [assocHGen_apply]

/-- Continuity of `assocHGenPlus w s P` on `Metric.closedBall 0 1`. -/
theorem continuousOn_assocHGenPlus {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (s : ℤ) (P : Polynomial ℂ) :
    ContinuousOn (assocHGenPlus w s P) (closedBall (0 : ℂ) 1) := by
  obtain ⟨Hs, hHs⟩ := holderOn_sphere_hS0Gen hα hα1 hwH s P
  have h1 := Complex.continuousOn_circleCauchyExtPlus hα hα1 hHs
  exact h1.add (h1.comp continuous_neg.continuousOn fun z hz ↦ by
    simpa [mem_closedBall_zero_iff] using hz)

/-- Agreement `assocHGenPlus w s P = assocHGen w s P` on `Metric.ball 0 1`. -/
theorem eqOn_assocHGenPlus (w : ℂ → ℂ) (s : ℤ) (P : Polynomial ℂ) :
    Set.EqOn (assocHGenPlus w s P) (assocHGen w s P) (ball (0 : ℂ) 1) := by
  intro z hz; have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [assocHGenPlus_apply, Complex.circleCauchyExtPlus_of_norm_lt_one _ hlt,
    Complex.circleCauchyExtPlus_of_norm_lt_one _ (by simpa using hlt), assocHGen_apply]

/-- Continuity of `assocHGenMinus w s P` on `(Metric.ball 0 1)ᶜ`. -/
theorem continuousOn_assocHGenMinus {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (s : ℤ) (P : Polynomial ℂ) :
    ContinuousOn (assocHGenMinus w s P) (ball (0 : ℂ) 1)ᶜ := by
  obtain ⟨Hs, hHs⟩ := holderOn_sphere_hS0Gen hα hα1 hwH s P
  have h1 := Complex.continuousOn_circleCauchyExtMinus hα hα1 hHs
  exact h1.add (h1.comp continuous_neg.continuousOn fun z hz ↦ by
    simpa [mem_compl_iff, mem_ball_zero_iff] using hz)

/-- Agreement `assocHGenMinus w s P = assocHGen w s P` on `(Metric.closedBall 0 1)ᶜ`. -/
theorem eqOn_assocHGenMinus (w : ℂ → ℂ) (s : ℤ) (P : Polynomial ℂ) :
    Set.EqOn (assocHGenMinus w s P) (assocHGen w s P) (closedBall (0 : ℂ) 1)ᶜ := by
  intro z hz; rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
  rw [assocHGenMinus_apply, Complex.circleCauchyExtMinus_of_one_lt_norm _ hz,
    Complex.circleCauchyExtMinus_of_one_lt_norm _ (by simpa using hz), assocHGen_apply]

/-- Pointwise Plemelj--Sokhotskii additive jump formula for `assocHGen` on `Metric.sphere 0 1`. -/
theorem assocHGenPlus_sub_assocHGenMinus {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (s : ℤ) (P : Polynomial ℂ) {η : ℂ} (hη : η ∈ sphere (0 : ℂ) 1) :
    assocHGenPlus w s P η - assocHGenMinus w s P η = η ^ (-s - 2) *
      (P.eval η⁻¹ * w η + (-1 : ℂ) ^ s * P.eval (-η)⁻¹ * w (-η)) := by
  obtain ⟨Hs, hHs⟩ := holderOn_sphere_hS0Gen hα hα1 hwH s P
  have hη1 : ‖η‖ = 1 := mem_sphere_zero_iff_norm.mp hη
  have hneg : -η ∈ sphere (0 : ℂ) 1 := by simpa [mem_sphere_zero_iff_norm] using hη1
  have hneg1 : ‖-η‖ = 1 := mem_sphere_zero_iff_norm.mp hneg
  have hj1 := Complex.circleCauchyBdryPlus_sub_circleCauchyBdryMinus hα hα1 hHs hη
  have hj2 := Complex.circleCauchyBdryPlus_sub_circleCauchyBdryMinus hα hα1 hHs hneg
  have hsub : assocHGenPlus w s P η - assocHGenMinus w s P η =
      hS0Gen w s P η + hS0Gen w s P (-η) := by
    rw [assocHGenPlus_apply, assocHGenMinus_apply,
      Complex.circleCauchyExtPlus_of_one_le_norm _ hη1.ge,
      Complex.circleCauchyExtPlus_of_one_le_norm _ hneg1.ge,
      Complex.circleCauchyExtMinus_of_norm_le_one _ hη1.le,
      Complex.circleCauchyExtMinus_of_norm_le_one _ hneg1.le]
    linear_combination hj1 + hj2
  have hpow : (-η) ^ (-s - 2) = (-1 : ℂ) ^ s * η ^ (-s - 2) := by
    have h1 : (-1 : ℂ) ^ (-s) = (-1 : ℂ) ^ s := by rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
    have h2 : (-1 : ℂ) ^ (-2 : ℤ) = 1 := Even.neg_one_zpow ⟨-1, by omega⟩
    rw [neg_eq_neg_one_mul, mul_zpow, show -s - 2 = -s + (-2 : ℤ) by ring,
      zpow_add₀ (by norm_num), h1, h2, mul_one, show -s + (-2 : ℤ) = -s - 2 by ring]
  rw [hsub, hS0Gen_apply, hS0Gen_apply, hpow]; ring

private lemma assocHGen_eq_integral {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) (s : ℤ)
    (P : Polynomial ℂ) {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) :
    assocHGen w s P z = 2 * ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      P.eval (Complex.exp (Complex.I * θ))⁻¹ * w (Complex.exp (Complex.I * θ)) *
        (Complex.exp (Complex.I * θ)) ^ (-s) *
        (1 / ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2))) := by
  have hns : -z ∉ sphere (0 : ℂ) 1 := by simpa [mem_sphere_zero_iff_norm] using hz
  have hkerC : ∀ {z' : ℂ}, z' ∉ sphere (0 : ℂ) 1 →
      Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * θ) / (Complex.exp (Complex.I * θ) - z') :=
    fun hz' ↦ continuous_exp_I_mul'.div (continuous_exp_I_mul'.sub continuous_const)
      (exp_I_mul_sub_ne_zero' hz')
  have hi1 : IntervalIntegrable (fun θ : ℝ ↦ hS0Gen w s P (Complex.exp (Complex.I * θ)) *
      (Complex.exp (Complex.I * θ) / (Complex.exp (Complex.I * θ) - z)))
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_poly_inv_w_zpow_mul' hw P (-s - 2) (hkerC hz)).congr fun θ _ ↦ by
      rw [hS0Gen_apply]
  have hi2 : IntervalIntegrable (fun θ : ℝ ↦ hS0Gen w s P (Complex.exp (Complex.I * θ)) *
      (Complex.exp (Complex.I * θ) / (Complex.exp (Complex.I * θ) - -z)))
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_poly_inv_w_zpow_mul' hw P (-s - 2) (hkerC hns)).congr fun θ _ ↦ by
      rw [hS0Gen_apply]
  rw [assocHGen_apply, Complex.circleCauchyTransform_def, Complex.circleCauchyTransform_def,
    ← mul_add, ← intervalIntegral.integral_add hi1 hi2,
    mul_left_comm (2 : ℂ) (2 * Real.pi : ℂ)⁻¹ _, ← intervalIntegral.integral_const_mul (2 : ℂ)]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  set ζ := Complex.exp (Complex.I * (θ : ℂ))
  have hζ0 : ζ ≠ 0 := exp_I_mul_ne_zero' θ
  have hsq : ζ ^ 2 - z ^ 2 ≠ 0 := exp_I_mul_sq_sub_sq_ne_zero' hz θ
  have h1 : ζ - z ≠ 0 := exp_I_mul_sub_ne_zero' hz θ
  have h2 : ζ + z ≠ 0 := by simpa [sub_neg_eq_add] using exp_I_mul_sub_ne_zero' hns θ
  have hpow : ζ ^ (-s - 2) * ζ ^ 2 = ζ ^ (-s) := by
    rw [← zpow_natCast ζ 2, ← zpow_add₀ hζ0]; congr 1; ring
  have hrat : ζ / (ζ - z) + ζ / (ζ + z) = ζ ^ 2 * (2 / (ζ ^ 2 - z ^ 2)) := by
    field_simp [h1, h2, hsq]; ring
  have halg : ζ ^ (-s - 2) * (ζ / (ζ - z)) + ζ ^ (-s - 2) * (ζ / (ζ + z)) =
      2 * (ζ ^ (-s) * (1 / (ζ ^ 2 - z ^ 2))) := by
    calc ζ ^ (-s - 2) * (ζ / (ζ - z)) + ζ ^ (-s - 2) * (ζ / (ζ + z))
        = ζ ^ (-s - 2) * (ζ / (ζ - z) + ζ / (ζ + z)) := by ring
      _ = (ζ ^ (-s - 2) * ζ ^ 2) * (2 / (ζ ^ 2 - z ^ 2)) := by rw [hrat]; ring
      _ = 2 * (ζ ^ (-s) * (1 / (ζ ^ 2 - z ^ 2))) := by rw [hpow]; ring
  rw [hS0Gen_apply, sub_neg_eq_add]
  rw [show 2 * (P.eval ζ⁻¹ * w ζ * ζ ^ (-s) * (1 / (ζ ^ 2 - z ^ 2))) =
      P.eval ζ⁻¹ * w ζ * (2 * (ζ ^ (-s) * (1 / (ζ ^ 2 - z ^ 2)))) by ring, ← halg]
  ring

private lemma inv_sq_sub_sq_eq_sum_add' {ζ z : ℂ} (hz0 : z ≠ 0) (hsq : ζ ^ 2 - z ^ 2 ≠ 0)
    (N : ℕ) :
    1 / (ζ ^ 2 - z ^ 2) =
      -(∑ l ∈ Finset.range N, z ^ (-2 * (l : ℤ) - 2) * ζ ^ (2 * l)) +
        z ^ (-2 * (N : ℤ)) * ζ ^ (2 * N) / (ζ ^ 2 - z ^ 2) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpz : z ^ (-2 * ((k + 1 : ℕ) : ℤ)) = z ^ (-2 * (k : ℤ) - 2) := by congr 1; omega
    have hpow : z ^ (-2 * (k : ℤ) - 2) = z ^ (-2 * (k : ℤ)) * (z ^ 2)⁻¹ := by
      rw [← zpow_natCast z 2, ← zpow_neg, ← zpow_add₀ hz0]; rfl
    have hζ : ζ ^ (2 * (k + 1)) = ζ ^ (2 * k) * ζ ^ 2 := by ring
    rw [hpz, hpow, hζ]; field_simp [pow_ne_zero 2 hz0, hsq]; ring

/-- Large-`z` expansion for `assocHGen w s P` when `P` is orthogonal to `X ^ l` for `l < n`. -/
theorem assocHGen_isBigO_cobounded {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) {s : ℤ} {n : ℕ}
    {P : Polynomial ℂ} (horth : ∀ l < n, circleSlantedPairingRS w s (Polynomial.X ^ l) P = 0) :
    (fun z : ℂ ↦ assocHGen w s P z -
        (-2 * circleSlantedPairingRS w s (Polynomial.X ^ n) P) * z ^ (-2 * (n : ℤ) - 2))
      =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 * (n : ℤ) - 4)) := by
  have hint_norm : IntervalIntegrable (fun θ : ℝ ↦
      ‖P.eval (Complex.exp (Complex.I * θ))⁻¹ * w (Complex.exp (Complex.I * θ))‖)
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_poly_inv_w_zpow_mul' hw P 0
      (continuous_const (y := (1 : ℂ)))).norm.congr fun θ _ ↦ by simp
  let I0 : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ‖P.eval (Complex.exp (Complex.I * θ))⁻¹ * w (Complex.exp (Complex.I * θ))‖
  rw [Asymptotics.isBigO_iff]; refine ⟨4 * (2 * Real.pi)⁻¹ * I0, ?_⟩
  filter_upwards [eventually_norm_gt_cobounded 2] with z hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hzs : z ∉ sphere (0 : ℂ) 1 := by simp [(by linarith : ‖z‖ ≠ 1)]
  have hdenC : Continuous fun θ : ℝ ↦ (Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2 :=
    (continuous_exp_I_mul'.pow 2).sub continuous_const
  let J : ℂ := ∫ θ in (0 : ℝ)..(2 * Real.pi), P.eval (Complex.exp (Complex.I * θ))⁻¹ *
    w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (2 * (n : ℤ) + 2 - s) *
    (z ^ (-2 * (n : ℤ) - 2) / ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2))
  have hrem_int : IntervalIntegrable (fun θ : ℝ ↦ P.eval (Complex.exp (Complex.I * θ))⁻¹ *
      w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (2 * (n : ℤ) + 2 - s) *
      (z ^ (-2 * (n : ℤ) - 2) / ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2)))
      volume 0 (2 * Real.pi) :=
    intervalIntegrable_poly_inv_w_zpow_mul' hw P (2 * (n : ℤ) + 2 - s)
      ((continuous_const (y := z ^ (-2 * (n : ℤ) - 2))).div hdenC
        (exp_I_mul_sq_sub_sq_ne_zero' hzs))
  let Fterm : ℕ → ℝ → ℂ := fun l θ ↦ z ^ (-2 * (l : ℤ) - 2) *
    (P.eval (Complex.exp (Complex.I * θ))⁻¹ * w (Complex.exp (Complex.I * θ)) *
      (Complex.exp (Complex.I * θ)) ^ (2 * (l : ℤ) - s))
  have hF_int : ∀ l : ℕ, IntervalIntegrable (Fterm l) volume 0 (2 * Real.pi) := fun l ↦
    (intervalIntegrable_poly_inv_w_zpow_mul' hw P (2 * (l : ℤ) - s) continuous_const).const_mul
      _ |>.congr fun θ _ ↦ by dsimp only [Fterm]; rw [mul_one]
  have hsum_neg : IntervalIntegrable (fun θ : ℝ ↦ -∑ l ∈ Finset.range (n + 1), Fterm l θ)
      volume 0 (2 * Real.pi) :=
    ((IntervalIntegrable.sum (Finset.range (n + 1)) fun l _ ↦ hF_int l).congr
      fun θ _ ↦ Finset.sum_apply θ _ _).neg
  have hker : ∫ θ in (0 : ℝ)..(2 * Real.pi), P.eval (Complex.exp (Complex.I * θ))⁻¹ *
      w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (-s) *
      (1 / ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2)) =
      -(∑ l ∈ Finset.range (n + 1), z ^ (-2 * (l : ℤ) - 2) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), P.eval (Complex.exp (Complex.I * θ))⁻¹ *
          w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (2 * (l : ℤ) - s)) +
      J := by
    have hsum_eq : -(∑ l ∈ Finset.range (n + 1), z ^ (-2 * (l : ℤ) - 2) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), P.eval (Complex.exp (Complex.I * θ))⁻¹ *
          w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (2 * (l : ℤ) - s)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), -(∑ l ∈ Finset.range (n + 1), Fterm l θ) := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_finsetSum fun l _ ↦ hF_int l]
      congr 1; refine Finset.sum_congr rfl fun l _ ↦ (intervalIntegral.integral_const_mul _ _).symm
    rw [hsum_eq, ← intervalIntegral.integral_add hsum_neg hrem_int]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    set ζ := Complex.exp (Complex.I * (θ : ℂ))
    have hζ0 := exp_I_mul_ne_zero' θ
    have hsq := exp_I_mul_sq_sub_sq_ne_zero' hzs θ
    have hinv := inv_sq_sub_sq_eq_sum_add' hz0 hsq (n + 1)
    have hpowL : ∀ l : ℕ, ζ ^ (-s) * ζ ^ (2 * l) = ζ ^ (2 * (l : ℤ) - s) := fun l ↦ by
      rw [← zpow_natCast ζ (2 * l), ← zpow_add₀ hζ0]; congr 1; push_cast; ring
    have hpowR : ζ ^ (-s) * ζ ^ (2 * (n + 1)) = ζ ^ (2 * (n : ℤ) + 2 - s) := by
      rw [← zpow_natCast ζ (2 * (n + 1)), ← zpow_add₀ hζ0]; congr 1; push_cast; ring
    have hpowZ : z ^ (-2 * ((n + 1 : ℕ) : ℤ)) = z ^ (-2 * (n : ℤ) - 2) := by congr 1; omega
    calc P.eval ζ⁻¹ * w ζ * ζ ^ (-s) * (1 / (ζ ^ 2 - z ^ 2))
        = P.eval ζ⁻¹ * w ζ * ζ ^ (-s) * (-(∑ l ∈ Finset.range (n + 1),
            z ^ (-2 * (l : ℤ) - 2) * ζ ^ (2 * l)) +
            z ^ (-2 * (n : ℤ) - 2) * ζ ^ (2 * (n + 1)) / (ζ ^ 2 - z ^ 2)) := by
            rw [hinv, hpowZ]
      _ = -(∑ l ∈ Finset.range (n + 1), z ^ (-2 * (l : ℤ) - 2) *
            (P.eval ζ⁻¹ * w ζ * (ζ ^ (-s) * ζ ^ (2 * l)))) +
            P.eval ζ⁻¹ * w ζ * (ζ ^ (-s) * ζ ^ (2 * (n + 1))) *
              (z ^ (-2 * (n : ℤ) - 2) / (ζ ^ 2 - z ^ 2)) := by
            rw [mul_add, mul_neg, Finset.mul_sum]; congr 1
            · congr 1; refine Finset.sum_congr rfl fun l _ ↦ by ring
            · ring
      _ = -(∑ l ∈ Finset.range (n + 1), Fterm l θ) +
            P.eval ζ⁻¹ * w ζ * ζ ^ (2 * (n : ℤ) + 2 - s) *
              (z ^ (-2 * (n : ℤ) - 2) / (ζ ^ 2 - z ^ 2)) := by
            rw [hpowR]; simp_rw [hpowL]; rfl
  have hpair : ∀ l : ℕ,
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), P.eval (Complex.exp (Complex.I * θ))⁻¹ *
        w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (2 * (l : ℤ) - s) =
      circleSlantedPairingRS w s (Polynomial.X ^ l) P := fun l ↦ by
    rw [circleSlantedPairingRS_def, Complex.circleFourierCoeff_def]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    set ζ := Complex.exp (Complex.I * (θ : ℂ))
    have hζ0 := exp_I_mul_ne_zero' θ
    have hpow : (ζ ^ 2) ^ l * ζ ^ (-s) = ζ ^ (2 * (l : ℤ) - s) := by
      rw [← pow_mul, ← zpow_natCast ζ (2 * l), ← zpow_add₀ hζ0,
        show ((2 * l : ℕ) : ℤ) + -s = 2 * (l : ℤ) - s by push_cast; ring]
    rw [Polynomial.eval_pow, Polynomial.eval_X, neg_zero, zpow_zero, mul_one, ← hpow]; ring
  have hsum_eval : 2 * ((2 * Real.pi : ℂ)⁻¹ * -(∑ l ∈ Finset.range (n + 1),
      z ^ (-2 * (l : ℤ) - 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        P.eval (Complex.exp (Complex.I * θ))⁻¹ * w (Complex.exp (Complex.I * θ)) *
          (Complex.exp (Complex.I * θ)) ^ (2 * (l : ℤ) - s))) =
      (-2 * circleSlantedPairingRS w s (Polynomial.X ^ n) P) * z ^ (-2 * (n : ℤ) - 2) := by
    rw [mul_neg, Finset.mul_sum, Finset.sum_range_succ]
    have hlow : ∑ l ∈ Finset.range n, (2 * Real.pi : ℂ)⁻¹ * (z ^ (-2 * (l : ℤ) - 2) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), P.eval (Complex.exp (Complex.I * θ))⁻¹ *
          w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (2 * (l : ℤ) - s)) =
        0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [mul_left_comm, hpair l, horth l (Finset.mem_range.mp hl), mul_zero]
    rw [hlow, zero_add, mul_left_comm (2 * Real.pi : ℂ)⁻¹, hpair n]; ring
  have hdiff : assocHGen w s P z -
      (-2 * circleSlantedPairingRS w s (Polynomial.X ^ n) P) * z ^ (-2 * (n : ℤ) - 2) =
      2 * ((2 * Real.pi : ℂ)⁻¹ * J) := by
    rw [assocHGen_eq_integral hw s P hzs, hker, mul_add, mul_add, hsum_eval]; ring
  have hbd : ‖J‖ ≤ (2 * ‖z‖ ^ (-2 * (n : ℤ) - 4)) * I0 := by
    calc ‖J‖ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖P.eval (Complex.exp (Complex.I * θ))⁻¹ *
            w (Complex.exp (Complex.I * θ)) *
            (Complex.exp (Complex.I * θ)) ^ (2 * (n : ℤ) + 2 - s) *
            (z ^ (-2 * (n : ℤ) - 2) / ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by positivity)
      _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * ‖z‖ ^ (-2 * (n : ℤ) - 4)) *
            ‖P.eval (Complex.exp (Complex.I * θ))⁻¹ * w (Complex.exp (Complex.I * θ))‖ := by
          refine intervalIntegral.integral_mono_on (by positivity) hrem_int.norm
            (hint_norm.const_mul _) fun θ _ ↦ ?_
          rw [norm_mul, norm_mul, norm_div, norm_zpow, norm_exp_I_mul', one_zpow, mul_one,
            norm_zpow]
          have h1 := norm_sub_norm_le (z ^ 2) ((Complex.exp (Complex.I * (θ : ℂ))) ^ 2)
          rw [norm_sub_rev, norm_pow, norm_pow, norm_exp_I_mul', one_pow] at h1
          have hden_ge : ‖z‖ ^ 2 / 2 ≤ ‖(Complex.exp (Complex.I * (θ : ℂ))) ^ 2 - z ^ 2‖ := by
            have : 4 < ‖z‖ ^ 2 := by nlinarith
            linarith
          have hden_pos : 0 < ‖(Complex.exp (Complex.I * (θ : ℂ))) ^ 2 - z ^ 2‖ :=
            norm_pos_iff.mpr (exp_I_mul_sq_sub_sq_ne_zero' hzs θ)
          have hinv : (‖(Complex.exp (Complex.I * (θ : ℂ))) ^ 2 - z ^ 2‖)⁻¹ ≤
              2 * ‖z‖ ^ (-2 : ℤ) := by
            rw [zpow_neg, zpow_two, ← sq, inv_le_iff_one_le_mul₀ hden_pos]
            calc (1 : ℝ) = (2 * (‖z‖ ^ 2)⁻¹) * (‖z‖ ^ 2 / 2) := by
                  field_simp [(by positivity : ‖z‖ ^ 2 ≠ 0)]
              _ ≤ (2 * (‖z‖ ^ 2)⁻¹) * ‖(Complex.exp (Complex.I * (θ : ℂ))) ^ 2 - z ^ 2‖ := by
                  gcongr
          have hdiv_le : ‖z‖ ^ (-2 * (n : ℤ) - 2) /
              ‖(Complex.exp (Complex.I * (θ : ℂ))) ^ 2 - z ^ 2‖ ≤
              2 * ‖z‖ ^ (-2 * (n : ℤ) - 4) := by
            rw [div_eq_mul_inv]
            calc ‖z‖ ^ (-2 * (n : ℤ) - 2) *
                  (‖(Complex.exp (Complex.I * (θ : ℂ))) ^ 2 - z ^ 2‖)⁻¹
                ≤ ‖z‖ ^ (-2 * (n : ℤ) - 2) * (2 * ‖z‖ ^ (-2 : ℤ)) := by gcongr
              _ = 2 * ‖z‖ ^ (-2 * (n : ℤ) - 4) := by
                  rw [mul_left_comm, ← zpow_add₀ (by positivity : (‖z‖ : ℝ) ≠ 0)]; congr 2; ring
          calc ‖P.eval (Complex.exp (Complex.I * θ))⁻¹ * w (Complex.exp (Complex.I * θ))‖ * _
              ≤ ‖P.eval (Complex.exp (Complex.I * θ))⁻¹ * w (Complex.exp (Complex.I * θ))‖ *
                  (2 * ‖z‖ ^ (-2 * (n : ℤ) - 4)) := by gcongr
            _ = _ := by ring
      _ = (2 * ‖z‖ ^ (-2 * (n : ℤ) - 4)) * I0 := intervalIntegral.integral_const_mul _ _
  have h2pi : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [hdiff, norm_mul, norm_mul, Complex.norm_ofNat, h2pi]
  calc 2 * ((2 * Real.pi)⁻¹ * ‖J‖)
      ≤ 2 * ((2 * Real.pi)⁻¹ * ((2 * ‖z‖ ^ (-2 * (n : ℤ) - 4)) * I0)) := by gcongr
    _ = 4 * (2 * Real.pi)⁻¹ * I0 * ‖z ^ (-2 * (n : ℤ) - 4)‖ := by rw [norm_zpow]; ring

/-- Leading cobounded decay `assocHGen w s P =O[cobounded ℂ] (fun z ↦ z ^ (-2 * n - 2))` when
`P` is orthogonal to `X ^ l` for `l < n`. -/
theorem assocHGen_isBigO_zpow_cobounded {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) {s : ℤ}
    {n : ℕ} {P : Polynomial ℂ}
    (horth : ∀ l < n, circleSlantedPairingRS w s (Polynomial.X ^ l) P = 0) :
    assocHGen w s P =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 * (n : ℤ) - 2)) := by
  have h1 := (assocHGen_isBigO_cobounded hw horth).trans
    (by
      have hev : (fun z : ℂ ↦ (1 : ℂ) * z ^ (-2 * (n : ℤ) - 4)) =
          fun z : ℂ ↦ z ^ (-2 * (n : ℤ) - 4) := by ext z; ring
      simpa [hev] using
        isBigO_const_mul_zpow_cobounded 1 (by omega : -2 * (n : ℤ) - 4 ≤ -2 * n - 2))
  have h2 := isBigO_const_mul_zpow_cobounded
    (-2 * circleSlantedPairingRS w s (Polynomial.X ^ n) P) (le_refl (-2 * (n : ℤ) - 2))
  refine (h1.add h2).congr' (Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  ring

end AssocHGen

end Papers.arxiv_2607_00231

