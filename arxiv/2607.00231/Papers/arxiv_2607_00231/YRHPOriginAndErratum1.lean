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

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Origin Nondegeneracy and Erratum 1 Counterexample for the $2j-k$ RHP

Explicit counterexample to the unguarded converse Theorem 4
(`thmYConverse_counterexample`) and forward verification of the origin nondegeneracy conditions for
`matrixY w r m` (`matrixY_origin_nondegeneracy`), following Gharakhloo and Witte
(`arXiv:2607.00231v1`). All results are proved under standard Lean axioms.

## Main declarations

* `erratum1Weight`, `erratum1Yp`, `erratum1Ym`, `erratum1Y`, `erratum1Weight_holder`,
  `erratum1Weight_norm_ge_one`, `circleMoment_erratum1Weight`, `erratum1_detD_two_eq_zero`,
  `erratum1Y_isYRHPSolution`, `thmYConverse_counterexample`: explicit $m = 1$, $r = 0$,
  $w(\zeta) = 2 + \zeta^{-2}$ counterexample showing `IsYRHPSolution` alone does not imply
  $D_2^{(0)} \neq 0$.
* `matrixY_origin_nondegeneracy`: forward verification that `matrixY w r m` satisfies
  $Y_{33}(0) \neq 0$ and the $2\times 2$ origin determinant condition.

## Source correspondence

* Section 1 Theorem 4, Section 6.2 lines 2700--3056.

## Formalization notes

* Section 1 Theorem 4 and Section 6.2: the source claim omits the origin
  nondegeneracy hypotheses $Y_{33}(0) \neq 0$ and $Y_{23}(0) (Y_{33}''(0)/2) -
  (Y_{23}''(0)/2) Y_{33}(0) \neq 0$; `thmYConverse_counterexample` refutes the unguarded claim,
  while `matrixY_origin_nondegeneracy` verifies these conditions on the forward solution.
-/

public section

namespace Papers.arxiv_2607_00231

open Asymptotics Bornology Filter MeasureTheory Metric Set Topology

/-! ### Local Helpers for Cobounded Decay and Origin Second Derivatives -/

section Helpers

private lemma eventually_norm_gt_cobounded (R : ℝ) :
    ∀ᶠ z : ℂ in cobounded ℂ, R < ‖z‖ := by
  filter_upwards [isBounded_def.mp
    (isBounded_closedBall : Bornology.IsBounded (closedBall (0 : ℂ) R))] with z hz
  simpa [mem_compl_iff, mem_closedBall_zero_iff, not_le] using hz

private lemma ball_subset_compl_sphere : ball (0 : ℂ) 1 ⊆ (sphere (0 : ℂ) 1)ᶜ := fun _ hz hzs ↦
  (mem_ball_zero_iff.mp hz).ne (mem_sphere_zero_iff_norm.mp hzs)

private lemma iteratedDeriv_two_sq_mul {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    iteratedDeriv 2 (fun z ↦ z ^ 2 * g z) 0 = 2 * g 0 := by
  have hga : AnalyticAt ℂ g 0 := (hg.analyticOnNhd isOpen_ball) 0 (mem_ball_self zero_lt_one)
  have hdg : DifferentiableAt ℂ (deriv g) 0 := hga.deriv.differentiableAt
  let h : ℂ → ℂ := fun z ↦ 2 * z * g z + z ^ 2 * deriv g z
  have heq : deriv (fun z ↦ z ^ 2 * g z) =ᶠ[nhds 0] h := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
    have hgz := hg.differentiableAt (isOpen_ball.mem_nhds hz)
    have hpow : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by
      simpa using hasDerivAt_pow 2 z
    exact (hpow.mul hgz.hasDerivAt).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq]
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ 2 * w * g w) 0 :=
    (differentiableAt_id.const_mul 2).mul hga.differentiableAt
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ 2 * deriv g w) 0 :=
    (differentiableAt_id.pow 2).mul hdg
  have hd1 : deriv (fun w : ℂ ↦ 2 * w * g w) 0 = 2 * g 0 := by
    have h2id : HasDerivAt (fun w : ℂ ↦ 2 * w) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul 2
    have ht : HasDerivAt (fun w : ℂ ↦ 2 * w * g w)
        (2 * g 0 + 2 * 0 * deriv g 0) 0 := h2id.mul hga.differentiableAt.hasDerivAt
    simpa using ht.deriv
  have hd2 : deriv (fun w : ℂ ↦ w ^ 2 * deriv g w) 0 = 0 := by
    have hpow : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * (0 : ℂ)) 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℂ)
    have ht : HasDerivAt (fun w : ℂ ↦ w ^ 2 * deriv g w)
        (2 * 0 * deriv g 0 + 0 ^ 2 * deriv (deriv g) 0) 0 := hpow.mul hdg.hasDerivAt
    simpa using ht.deriv
  dsimp only [h]
  rw [deriv_fun_add h1 h2, hd1, hd2, add_zero]

private lemma iteratedDeriv_two_add {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    iteratedDeriv 2 (fun z ↦ f z + g z) 0 = iteratedDeriv 2 f 0 + iteratedDeriv 2 g 0 :=
  iteratedDeriv_add
    ((hf.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)).contDiffAt (n := 2))
    ((hg.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)).contDiffAt (n := 2))

private lemma iteratedDeriv_two_const_mul (c : ℂ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    iteratedDeriv 2 (fun z ↦ c * f z) 0 = c * iteratedDeriv 2 f 0 :=
  iteratedDeriv_const_mul c
    ((hf.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)).contDiffAt (n := 2))

end Helpers

/-! ### Verified Erratum 1: Counterexample to Unguarded Converse Theorem -/

section Erratum1Counterexample

/-- Explicit smooth nonvanishing unit-circle weight $w(\zeta) = 2 + \zeta^{-2}$ for the
$m = 1$, $r = 0$ counterexample to the unguarded converse Theorem 4.
-/
noncomputable def erratum1Weight (ζ : ℂ) : ℂ := 2 + ζ ^ (-2 : ℤ)

/-- Definitional formula for `erratum1Weight`. -/
theorem erratum1Weight_def : erratum1Weight = fun ζ : ℂ ↦ 2 + ζ ^ (-2 : ℤ) := by
  unfold erratum1Weight; rfl

/-- Pointwise evaluation of `erratum1Weight`. -/
@[simp, grind =] theorem erratum1Weight_apply (ζ : ℂ) :
    erratum1Weight ζ = 2 + ζ ^ (-2 : ℤ) := by
  unfold erratum1Weight; rfl

/-- Interior continuous piece of `erratum1Y` on `Metric.closedBall 0 1`. -/
noncomputable def erratum1Yp (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 0 => z ^ 2       | 0, 1 => 0 | 0, 2 => 4 * z ^ 2 + 2
    | 1, 0 => z           | 1, 1 => 1 | 1, 2 => 0
    | 2, 0 => -(2 : ℂ)⁻¹  | 2, 1 => 0 | 2, 2 => -2

/-- Definitional formula for `erratum1Yp`. -/
theorem erratum1Yp_def (z : ℂ) :
    erratum1Yp z = Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => z ^ 2       | 0, 1 => 0 | 0, 2 => 4 * z ^ 2 + 2
      | 1, 0 => z           | 1, 1 => 1 | 1, 2 => 0
      | 2, 0 => -(2 : ℂ)⁻¹  | 2, 1 => 0 | 2, 2 => -2 := by
  unfold erratum1Yp; rfl

/-- Entrywise evaluation of `erratum1Yp`. -/
@[simp, grind =] theorem erratum1Yp_apply (z : ℂ) (i j : Fin 3) :
    erratum1Yp z i j = match i, j with
      | 0, 0 => z ^ 2       | 0, 1 => 0 | 0, 2 => 4 * z ^ 2 + 2
      | 1, 0 => z           | 1, 1 => 1 | 1, 2 => 0
      | 2, 0 => -(2 : ℂ)⁻¹  | 2, 1 => 0 | 2, 2 => -2 := by
  unfold erratum1Yp; rfl

/-- Exterior continuous piece of `erratum1Y` on `(Metric.ball 0 1)ᶜ`. -/
noncomputable def erratum1Ym (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 0 => z ^ 2       | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => z           | 1, 1 => 1 | 1, 2 => 0
    | 2, 0 => -(2 : ℂ)⁻¹  | 2, 1 => 0 | 2, 2 => z ^ (-2 : ℤ)

/-- Definitional formula for `erratum1Ym`. -/
theorem erratum1Ym_def (z : ℂ) :
    erratum1Ym z = Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => z ^ 2       | 0, 1 => 0 | 0, 2 => 0
      | 1, 0 => z           | 1, 1 => 1 | 1, 2 => 0
      | 2, 0 => -(2 : ℂ)⁻¹  | 2, 1 => 0 | 2, 2 => z ^ (-2 : ℤ) := by
  unfold erratum1Ym; rfl

/-- Entrywise evaluation of `erratum1Ym`. -/
@[simp, grind =] theorem erratum1Ym_apply (z : ℂ) (i j : Fin 3) :
    erratum1Ym z i j = match i, j with
      | 0, 0 => z ^ 2       | 0, 1 => 0 | 0, 2 => 0
      | 1, 0 => z           | 1, 1 => 1 | 1, 2 => 0
      | 2, 0 => -(2 : ℂ)⁻¹  | 2, 1 => 0 | 2, 2 => z ^ (-2 : ℤ) := by
  unfold erratum1Ym; rfl

/-- Explicit $3\times 3$ Riemann--Hilbert solution `erratum1Y` for `erratum1Weight`, `m = 1`,
`r = 0`, even though $D_2^{(0)} = 0$. -/
noncomputable def erratum1Y (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  if ‖z‖ ≤ 1 then erratum1Yp z else erratum1Ym z

/-- Definitional formula for `erratum1Y`. -/
theorem erratum1Y_def (z : ℂ) :
    erratum1Y z = if ‖z‖ ≤ 1 then erratum1Yp z else erratum1Ym z := by
  unfold erratum1Y; rfl

/-- Evaluation of `erratum1Y` on `‖z‖ ≤ 1`. -/
@[simp, grind =] theorem erratum1Y_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    erratum1Y z = erratum1Yp z := by
  rw [erratum1Y_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hz)]

/-- Evaluation of `erratum1Y` on `1 < ‖z‖`. -/
@[simp, grind =] theorem erratum1Y_of_one_lt_norm {z : ℂ} (hz : 1 < ‖z‖) :
    erratum1Y z = erratum1Ym z := by
  rw [erratum1Y_def, ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hz h)]

/-- `erratum1Weight` is `(1 / 2)`-Hölder continuous on `Metric.sphere 0 1`. -/
theorem erratum1Weight_holder :
    ∃ H : ℝ, ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖erratum1Weight ζ - erratum1Weight η‖ ≤ H * ‖ζ - η‖ ^ ((1 : ℝ) / 2) := by
  obtain ⟨Hz, hHz⟩ := Complex.holderOn_sphere_zpow (-2) (α := (1 : ℝ) / 2) (by norm_num)
    (by norm_num)
  exact ⟨Hz, fun ζ hζ η hη ↦ by simpa [erratum1Weight_apply] using hHz ζ hζ η hη⟩

/-- `erratum1Weight` is strictly nonvanishing (`1 ≤ ‖erratum1Weight ζ‖`) on `Metric.sphere 0 1`.
-/
theorem erratum1Weight_norm_ge_one :
    ∀ ζ ∈ sphere (0 : ℂ) 1, 1 ≤ ‖erratum1Weight ζ‖ := fun ζ hζ ↦ by
  have hinv : ‖ζ ^ (-2 : ℤ)‖ = 1 := by
    rw [norm_zpow, mem_sphere_zero_iff_norm.mp hζ, one_zpow]
  have htri := norm_sub_norm_le (2 : ℂ) (-(ζ ^ (-2 : ℤ)))
  rw [sub_neg_eq_add, norm_neg, Complex.norm_ofNat, hinv] at htri
  rw [erratum1Weight_apply]
  linarith [htri]

/-- Exact unit-circle moments of `erratum1Weight`. -/
theorem circleMoment_erratum1Weight (ℓ : ℤ) :
    circleMoment erratum1Weight ℓ = (if ℓ = 0 then 2 else 0) + (if ℓ = -2 then 1 else 0) := by
  have hci1 : CircleIntegrable (fun _ : ℂ ↦ (2 : ℂ)) 0 1 :=
    continuousOn_const.circleIntegrable (by norm_num)
  have hci2 : CircleIntegrable (fun ζ : ℂ ↦ ζ ^ (-2 : ℤ)) 0 1 :=
    (continuousOn_id.zpow₀ (-2) fun ζ hζ ↦ Or.inl (norm_pos_iff.mp
      (by rw [id_eq, mem_sphere_zero_iff_norm.mp hζ]; exact zero_lt_one))).circleIntegrable
      (by norm_num)
  rw [erratum1Weight_def, circleMoment_add hci1 hci2, circleMoment_const]
  have hm2 : circleMoment (fun ζ : ℂ ↦ ζ ^ (-2 : ℤ)) ℓ =
      circleMoment (fun ζ : ℂ ↦ (1 : ℂ) * ζ ^ (-2 : ℤ)) ℓ := by
    congr 1; ext ζ; simp
  rw [hm2, circleMoment_mul_zpow, circleMoment_const]
  split_ifs with h1 h2 <;> first | (exfalso; omega) | ring

/-- Vanishing of $D_2^{(0)}$ for `erratum1Weight`. -/
theorem erratum1_detD_two_eq_zero : detD (circleMoment erratum1Weight) 0 2 = 0 := by
  rw [detD_def, Matrix.det_fin_two]
  simp [momentMatD_apply, circleMoment_erratum1Weight]

/-- `erratum1Y` solves the full `IsYRHPSolution erratum1Weight 1 0` problem. -/
theorem erratum1Y_isYRHPSolution : IsYRHPSolution erratum1Weight 1 0 erratum1Y := by
  rw [IsYRHPSolution_def]
  refine ⟨le_rfl, ?_, ⟨erratum1Yp, erratum1Ym, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j z hz
    rw [mem_compl_iff, mem_sphere_zero_iff_norm] at hz
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · have hcongr : (fun w ↦ erratum1Y w i j) =ᶠ[nhds z] (fun w ↦ erratum1Yp w i j) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt)] with w hw
        rw [erratum1Y_of_norm_le (mem_ball_zero_iff.mp hw).le]
      refine (DifferentiableAt.congr_of_eventuallyEq ?_ hcongr).differentiableWithinAt
      fin_cases i <;> fin_cases j <;> simp only [erratum1Yp_apply] <;> fun_prop
    · have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hgt)
      have hcongr : (fun w ↦ erratum1Y w i j) =ᶠ[nhds z] (fun w ↦ erratum1Ym w i j) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds
          (by rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; exact hgt)] with w hw
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hw
        rw [erratum1Y_of_one_lt_norm hw]
      refine (DifferentiableAt.congr_of_eventuallyEq ?_ hcongr).differentiableWithinAt
      fin_cases i <;> fin_cases j <;> simp only [erratum1Ym_apply] <;>
        first
        | exact differentiableAt_const _
        | exact differentiableAt_id
        | exact differentiableAt_id.pow 2
        | exact differentiableAt_id.zpow (Or.inl hz0)
  · refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [erratum1Yp_apply] <;> fun_prop
  · intro z hz
    exact (erratum1Y_of_norm_le (mem_ball_zero_iff.mp hz).le).symm
  · refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    have hne : ∀ z ∈ (ball (0 : ℂ) 1)ᶜ, z ≠ 0 := fun z hz h0 ↦ hz (by subst h0; simp)
    fin_cases i <;> fin_cases j <;> simp only [erratum1Ym_apply] <;>
      first
      | exact continuousOn_const
      | exact continuous_id.continuousOn
      | exact (continuous_pow 2).continuousOn
      | exact continuousOn_id.zpow₀ (-2) fun z hz ↦ Or.inl (hne z hz)
  · intro z hz
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
    exact (erratum1Y_of_one_lt_norm hz).symm
  · intro ζ hζ
    have hζ0 : ζ ≠ 0 :=
      norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hζ]; exact zero_lt_one)
    have hneg_sq : (-ζ) ^ (-2 : ℤ) = ζ ^ (-2 : ℤ) := by
      rw [neg_eq_neg_one_mul ζ, mul_zpow]; norm_num
    have hz_m1 : ζ * ζ ^ (-2 : ℤ) = ζ⁻¹ := by
      calc ζ * ζ ^ (-2 : ℤ) = ζ ^ (1 : ℤ) * ζ ^ (-2 : ℤ) := by rw [zpow_one]
        _ = ζ ^ (-1 : ℤ) := by rw [← zpow_add₀ hζ0]; norm_num
        _ = ζ⁻¹ := zpow_neg_one ζ
    have hj1 : jumpJ1 erratum1Weight 1 0 ζ = 4 + 2 * ζ ^ (-2 : ℤ) := by
      rw [jumpJ1_def, erratum1Weight_apply, erratum1Weight_apply, hneg_sq]
      simp; ring
    have hj2 : jumpJ2 erratum1Weight 1 0 ζ = -4 * ζ - 2 * ζ⁻¹ := by
      rw [jumpJ2_def, erratum1Weight_apply, hneg_sq, show (0 : ℤ) + 1 = 1 by norm_num, zpow_one,
        show -4 * ((1 : ℕ) : ℤ) - 0 + 5 = 1 by norm_num, zpow_one]
      calc 2 * (-1 : ℂ) * ζ * (2 + ζ ^ (-2 : ℤ))
          = -4 * ζ - 2 * (ζ * ζ ^ (-2 : ℤ)) := by ring
        _ = -4 * ζ - 2 * ζ⁻¹ := by rw [hz_m1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_three, erratum1Yp_apply, erratum1Ym_apply,
        jumpMatrixY_apply, hj1, hj2, zpow_neg] <;>
      field_simp [hζ0] <;> ring
  · let Y2 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j : Fin 3 ↦
      match i, j with | 2, 0 => -(2 : ℂ)⁻¹ | _, _ => 0
    refine ⟨Y2, by simp [Y2], fun i j ↦ ?_⟩
    refine (Asymptotics.isBigO_zero (fun z : ℂ ↦ z ^ (-3 : ℤ)) (cobounded ℂ)).congr' ?_
      (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_norm_gt_cobounded 1] with z hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
    rw [erratum1Y_of_one_lt_norm hz, matrixLambda_inv 1 hz0]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, erratum1Ym_apply, matrixY1Inf_apply, Y2] <;>
      field_simp [hz0] <;> ring

/-- **Verified Erratum 1 (Theorem 4)**: there exist an explicit
$(1/2)$-Hölder, strictly nonvanishing unit-circle weight `w` and a $3\times 3$ matrix `Y` solving
`IsYRHPSolution w 1 0 Y` for which `detD (circleMoment w) 0 2 = 0`. -/
theorem thmYConverse_counterexample :
    ∃ (w : ℂ → ℂ) (Y : ℂ → Matrix (Fin 3) (Fin 3) ℂ),
      (∃ H : ℝ, ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
        ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ ((1 : ℝ) / 2)) ∧
      (∀ ζ ∈ sphere (0 : ℂ) 1, 1 ≤ ‖w ζ‖) ∧
      IsYRHPSolution w 1 0 Y ∧
      detD (circleMoment w) 0 2 = 0 :=
  ⟨erratum1Weight, erratum1Y, erratum1Weight_holder, erratum1Weight_norm_ge_one,
    erratum1Y_isYRHPSolution, erratum1_detD_two_eq_zero⟩

end Erratum1Counterexample

/-! ### Forward Verification of Origin Nondegeneracy Conditions -/

section ForwardOrigin

/-- Forward verification that under the hypotheses of Theorem 3, `matrixY w r m`
satisfies both origin nondegeneracy conditions required for the sharp converse theorem. -/
theorem matrixY_origin_nondegeneracy {w : ℂ → ℂ} {r : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hw : CircleIntegrable w 0 1)
    (hD0 : detD (circleMoment w) r (2 * m) ≠ 0)
    (hD1 : detD (circleMoment w) r (2 * m - 1) ≠ 0)
    (hD2 : detD (circleMoment w) r (2 * m - 2) ≠ 0)
    (hDr2 : detD (circleMoment w) (r - 2) (2 * m - 1) ≠ 0) :
    matrixY w r m 0 2 2 =
      2 * normH (circleMoment w) r (2 * m - 2) / gCoeff (circleMoment w) r (2 * m - 2) ∧
    matrixY w r m 0 2 2 ≠ 0 ∧
    matrixY w r m 0 1 2 * ((2 : ℂ)⁻¹ * iteratedDeriv 2 (fun z ↦ matrixY w r m z 2 2) 0) -
      ((2 : ℂ)⁻¹ * iteratedDeriv 2 (fun z ↦ matrixY w r m z 1 2) 0) * matrixY w r m 0 2 2 =
      -4 * normH (circleMoment w) r (2 * m - 1) * normH (circleMoment w) r (2 * m - 2) /
        gCoeff (circleMoment w) r (2 * m - 2) ∧
    matrixY w r m 0 1 2 * ((2 : ℂ)⁻¹ * iteratedDeriv 2 (fun z ↦ matrixY w r m z 2 2) 0) -
      ((2 : ℂ)⁻¹ * iteratedDeriv 2 (fun z ↦ matrixY w r m z 1 2) 0) * matrixY w r m 0 2 2 ≠ 0 := by
  have hg : gCoeff (circleMoment w) r (2 * m - 2) ≠ 0 :=
    gCoeff_two_mul_sub_two_ne_zero hm hDr2 hD2
  have hh1 : normH (circleMoment w) r (2 * m - 1) ≠ 0 := by
    rw [normH_def, show 2 * m - 1 + 1 = 2 * m by omega]; exact div_ne_zero hD0 hD1
  have hh2 : normH (circleMoment w) r (2 * m - 2) ≠ 0 := by
    rw [normH_def, show 2 * m - 2 + 1 = 2 * m - 1 by omega]; exact div_ne_zero hD1 hD2
  let β : ℂ := (gCoeff (circleMoment w) r (2 * m - 2))⁻¹
  let c : ℂ := -gCoeff (circleMoment w) r (2 * m - 1) / gCoeff (circleMoment w) r (2 * m - 2)
  have hY22 : ∀ z : ℂ, matrixY w r m z 2 2 = β * assocG w r (2 * m - 2) z := fun z ↦ by
    rw [matrixY_def, matrixA_inv_eq hg, Matrix.mul_apply, Fin.sum_univ_three]
    simp [matrixAInv_apply, matrixXi_apply, β]
  have hY12 : ∀ z : ℂ, matrixY w r m z 1 2 =
      z ^ 2 * assocG w r (2 * m - 1) z + c * assocG w r (2 * m - 2) z := fun z ↦ by
    rw [matrixY_def, matrixA_inv_eq hg, Matrix.mul_apply, Fin.sum_univ_three]
    simp [matrixAInv_apply, matrixXi_apply, c]
  have hG1_ball : DifferentiableOn ℂ (assocG w r (2 * m - 1)) (ball (0 : ℂ) 1) :=
    (differentiableOn_assocG hw hD1).mono ball_subset_compl_sphere
  have hG2_ball : DifferentiableOn ℂ (assocG w r (2 * m - 2)) (ball (0 : ℂ) 1) :=
    (differentiableOn_assocG hw hD2).mono ball_subset_compl_sphere
  have hval22 : matrixY w r m 0 2 2 =
      2 * normH (circleMoment w) r (2 * m - 2) / gCoeff (circleMoment w) r (2 * m - 2) := by
    rw [hY22 0, assocG_zero_eq_two_mul_normH hw hD2]; dsimp only [β]; ring
  have hval12 : matrixY w r m 0 1 2 = c * (2 * normH (circleMoment w) r (2 * m - 2)) := by
    rw [hY12 0, assocG_zero_eq_two_mul_normH hw hD2]; simp
  have hd22 : iteratedDeriv 2 (fun z ↦ matrixY w r m z 2 2) 0 =
      β * iteratedDeriv 2 (assocG w r (2 * m - 2)) 0 := by
    simp_rw [hY22]; exact iteratedDeriv_two_const_mul β hG2_ball
  have hd12 : iteratedDeriv 2 (fun z ↦ matrixY w r m z 1 2) 0 =
      2 * (2 * normH (circleMoment w) r (2 * m - 1)) +
        c * iteratedDeriv 2 (assocG w r (2 * m - 2)) 0 := by
    simp_rw [hY12]
    have hsq_diff : DifferentiableOn ℂ (fun z ↦ z ^ 2 * assocG w r (2 * m - 1) z)
        (ball (0 : ℂ) 1) := (differentiable_pow 2).differentiableOn.mul hG1_ball
    have hcm_diff : DifferentiableOn ℂ (fun z ↦ c * assocG w r (2 * m - 2) z)
        (ball (0 : ℂ) 1) := (differentiableOn_const _).mul hG2_ball
    rw [iteratedDeriv_two_add hsq_diff hcm_diff, iteratedDeriv_two_sq_mul hG1_ball,
      iteratedDeriv_two_const_mul c hG2_ball, assocG_zero_eq_two_mul_normH hw hD1]
  have hdet_eq : matrixY w r m 0 1 2 *
      ((2 : ℂ)⁻¹ * iteratedDeriv 2 (fun z ↦ matrixY w r m z 2 2) 0) -
      ((2 : ℂ)⁻¹ * iteratedDeriv 2 (fun z ↦ matrixY w r m z 1 2) 0) * matrixY w r m 0 2 2 =
      -4 * normH (circleMoment w) r (2 * m - 1) * normH (circleMoment w) r (2 * m - 2) /
        gCoeff (circleMoment w) r (2 * m - 2) := by
    rw [hval12, hval22, hd22, hd12]; dsimp only [β]; ring
  refine ⟨hval22, ?_, hdet_eq, ?_⟩
  · rw [hval22]; exact div_ne_zero (mul_ne_zero two_ne_zero hh2) hg
  · rw [hdet_eq]; exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hh1) hh2) hg

end ForwardOrigin

end Papers.arxiv_2607_00231
