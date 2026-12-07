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

public import Papers.arxiv_2607_00231.BiOrthogonalExistence
public import Papers.arxiv_2607_00231.RHPDefs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Forward $2j-k$ Riemann--Hilbert Characterization

Cauchy-transform representation, holomorphicity, zero-limit and large-$z$ asymptotic expansions,
boundary extensions, and Plemelj--Sokhotskii jump for `assocG`, explicit inversion of `matrixA`,
recovery of $h_{2m-1}^{(r)}$ and $h_{2m-2}^{(r)}$ at $z = 0$, the explicit subleading matrix
`matrixY2Exact` at infinity, and the proof that `matrixY` solves `IsYRHPSolution`, following
Gharakhloo and Witte (`arXiv:2607.00231v1`). All results are proved under standard Lean axioms.

## Main declarations

* `hP`, `assocG_eq_circleCauchyTransform_add`, `assocG_eq_zpow_mul_circleCauchyTransform_sub`,
  `assocG_zero_eq_add_circleCauchyTransform_sub`: unit-circle Cauchy-transform representations of
  $G_n(z; r)$.
* `differentiableOn_assocG`, `assocG_zero_eq_two_mul_normH`, `tendsto_assocG_nhds_zero`,
  `assocG_isBigO_cobounded`: holomorphy off $\mathbb{T}$, $z \to 0$ limit, and large-$z$ expansion.
* `assocGPlus`, `assocGMinus`, `continuousOn_assocGPlus`, `eqOn_assocGPlus`,
  `continuousOn_assocGMinus`, `eqOn_assocGMinus`, `assocGPlus_sub_assocGMinus`: continuous
  extensions and additive jump on the unit circle.
* `matrixAInv`, `matrixA_mul_inv_eq_one`, `matrixA_mul_matrixY`,
  `tendsto_zpow_neg_two_mul_matrixA_mul_matrixY`, `matrixA_mul_matrixY_zero_22`: explicit inverse
  of $\boldsymbol{A}_m(r)$ and zero-limit norm recovery.
* `matrixY2Exact`, `matrixY_asymptotic_with_Y2`, `matrixY_isYRHPSolution`: exact $O(z^{-2})$
  coefficient matrix at infinity and verification of **RH-Y1**--**RH-Y3**.

## Source correspondence

* Section 1 Theorem 3, Section 2 Eqs. (52)--(53),
  Section 6.1 Eqs. (188)--(218).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_00231

open Asymptotics Bornology Filter MeasureTheory Metric Set Topology

/-! ### Elementary Circle-Integral, Kernel, and Asymptotic Helpers -/

section Helpers

private lemma circleMap_zero_one_eq_exp (θ : ℝ) :
    circleMap (0 : ℂ) 1 θ = Complex.exp (Complex.I * θ) := by
  simp [circleMap, mul_comm]

private lemma norm_exp_I_mul (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma exp_I_mul_mem_sphere (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_exp_I_mul]

private lemma exp_I_mul_ne_zero (θ : ℝ) : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 :=
  Complex.exp_ne_zero _

private lemma continuous_exp_I_mul : Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma exp_I_mul_sub_ne_zero {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) - z ≠ 0 := fun h ↦
  hz ((sub_eq_zero.mp h).symm ▸ exp_I_mul_mem_sphere θ)

private lemma exp_I_mul_sq_sub_sq_ne_zero {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) (θ : ℝ) :
    (Complex.exp (Complex.I * (θ : ℂ))) ^ 2 - z ^ 2 ≠ 0 := by
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) - z ≠ 0 := exp_I_mul_sub_ne_zero hz θ
  have h2 : Complex.exp (Complex.I * (θ : ℂ)) + z ≠ 0 := by
    have hz' : -z ∉ sphere (0 : ℂ) 1 := by simpa [mem_sphere_zero_iff_norm] using hz
    simpa [sub_neg_eq_add] using exp_I_mul_sub_ne_zero hz' θ
  rw [sq_sub_sq]; exact mul_ne_zero h2 h1

private lemma intervalIntegrable_poly_w_zpow_mul {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (P : Polynomial ℂ) (k : ℤ) {G : ℝ → ℂ} (hG : Continuous G) :
    IntervalIntegrable (fun θ : ℝ ↦ P.eval (Complex.exp (Complex.I * θ)) *
      w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ k * G θ)
      volume 0 (2 * Real.pi) := by
  have hw' : IntervalIntegrable (fun θ : ℝ ↦ w (Complex.exp (Complex.I * θ)))
      volume 0 (2 * Real.pi) :=
    ((circleIntegrable_def w 0 1).mp hw).congr fun θ _ ↦ by rw [circleMap_zero_one_eq_exp]
  have hPG : Continuous fun θ : ℝ ↦ P.eval (Complex.exp (Complex.I * θ)) *
      (Complex.exp (Complex.I * θ)) ^ k * G θ :=
    ((P.differentiable.continuous.comp continuous_exp_I_mul).mul
      (continuous_exp_I_mul.zpow₀ k fun θ ↦ Or.inl (exp_I_mul_ne_zero θ))).mul hG
  exact (hw'.mul_continuousOn hPG.continuousOn).congr fun θ _ ↦ by ring

private lemma intervalIntegrable_poly_w_zpow {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (P : Polynomial ℂ) (k : ℤ) :
    IntervalIntegrable (fun θ : ℝ ↦ P.eval (Complex.exp (Complex.I * θ)) *
      w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ k)
      volume 0 (2 * Real.pi) :=
  (intervalIntegrable_poly_w_zpow_mul hw P k continuous_const).congr fun θ _ ↦ by rw [mul_one]

private lemma circleIntegrable_of_holder {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α) :
    CircleIntegrable w 0 1 := by
  have hH0 : 0 ≤ H := by
    have h := hwH 1 (by simp) (-1) (by simp)
    have hn : (0 : ℝ) < ‖(1 : ℂ) - (-1)‖ ^ α := by
      rw [show (1 : ℂ) - (-1) = 2 by ring, Complex.norm_ofNat]; positivity
    nlinarith [norm_nonneg (w 1 - w (-1))]
  have hc : ContinuousOn w (sphere (0 : ℂ) 1) := by
    rw [Metric.continuousOn_iff]; intro η hη ε hε
    refine ⟨(ε / (H + 1)) ^ (1 / α), Real.rpow_pos_of_pos (by positivity) _, fun ζ hζ hd ↦ ?_⟩
    rw [dist_eq_norm] at hd ⊢
    calc ‖w ζ - w η‖ ≤ (H + 1) * ‖ζ - η‖ ^ α := (hwH ζ hζ η hη).trans (by gcongr; linarith)
      _ < (H + 1) * ((ε / (H + 1)) ^ (1 / α)) ^ α :=
          mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (norm_nonneg _) hd hα) (by linarith)
      _ = ε := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
          field_simp [(by linarith : (0 : ℝ) < H + 1).ne']
  exact hc.circleIntegrable (by norm_num)

private lemma eventually_norm_gt_cobounded (R : ℝ) :
    ∀ᶠ z : ℂ in cobounded ℂ, R < ‖z‖ := by
  filter_upwards [isBounded_def.mp
    (isBounded_closedBall : Bornology.IsBounded (closedBall (0 : ℂ) R))] with z hz
  simpa [mem_compl_iff, mem_closedBall_zero_iff, not_le] using hz

private lemma eventually_ne_zero_cobounded : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := by
  filter_upwards [eventually_norm_gt_cobounded 1] with z hz
  exact norm_pos_iff.mp (zero_lt_one.trans hz)

private lemma isBigO_const_mul_zpow_cobounded (c : ℂ) {a b : ℤ} (hab : a ≤ b) :
    (fun z : ℂ ↦ c * z ^ a) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ b) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨‖c‖, ?_⟩
  filter_upwards [eventually_norm_gt_cobounded 1] with z hz
  rw [norm_mul, norm_zpow, norm_zpow]
  exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hz.le hab) (norm_nonneg c)

private lemma isBigO_sum_cobounded {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀ i ∈ s, (f i) =O[cobounded ℂ] g) :
    (fun z ↦ ∑ i ∈ s, f i z) =O[cobounded ℂ] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Asymptotics.isBigO_zero g (cobounded ℂ))
  | insert a s ha ih =>
    have hsum : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end Helpers

/-! ### Cauchy-Transform Representation, Holomorphy, and Asymptotics of `assocG` -/

section AssocGCauchy

/-- The unit-circle Cauchy density $P_n(\zeta; r) w(\zeta) \zeta^{-(r + 2n)}$ associated with
$G_n(z; r)$. -/
noncomputable def hP (w : ℂ → ℂ) (r : ℤ) (n : ℕ) (ζ : ℂ) : ℂ :=
  (polyP (circleMoment w) r n).eval ζ * w ζ * ζ ^ (-(r + 2 * (n : ℤ)))

/-- Definitional formula for `hP`. -/
theorem hP_def (w : ℂ → ℂ) (r : ℤ) (n : ℕ) :
    hP w r n = fun ζ ↦ (polyP (circleMoment w) r n).eval ζ * w ζ * ζ ^ (-(r + 2 * (n : ℤ))) := by
  unfold hP; rfl

/-- Pointwise evaluation of `hP`. -/
@[simp, grind =] theorem hP_apply (w : ℂ → ℂ) (r : ℤ) (n : ℕ) (ζ : ℂ) :
    hP w r n ζ = (polyP (circleMoment w) r n).eval ζ * w ζ * ζ ^ (-(r + 2 * (n : ℤ))) := by
  unfold hP; rfl

private lemma circleIntegrable_hP {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) (r : ℤ) (n : ℕ) :
    CircleIntegrable (hP w r n) 0 1 := by
  rw [circleIntegrable_def]
  exact (intervalIntegrable_poly_w_zpow hw (polyP (circleMoment w) r n)
    (-(r + 2 * (n : ℤ)))).congr fun θ _ ↦ by rw [circleMap_zero_one_eq_exp, hP_apply]

private lemma holderOn_sphere_hP {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (r : ℤ) (n : ℕ) :
    ∃ Hp : ℝ, ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖hP w r n ζ - hP w r n η‖ ≤ Hp * ‖ζ - η‖ ^ α := by
  obtain ⟨H1, hH1⟩ := Complex.holderOn_sphere_polynomial (polyP (circleMoment w) r n) hα hα1
  obtain ⟨H2, hH2⟩ := Complex.holderOn_sphere_mul hα hH1 hwH
  obtain ⟨H3, hH3⟩ := Complex.holderOn_sphere_zpow (-(r + 2 * (n : ℤ))) hα hα1
  obtain ⟨Hp, hHp⟩ := Complex.holderOn_sphere_mul hα hH2 hH3
  exact ⟨Hp, fun ζ hζ η hη ↦ by simpa only [hP_apply] using hHp ζ hζ η hη⟩

/-- Partial-fraction kernel identity $2\zeta^2 / (\zeta^2 - z^2) = \zeta / (\zeta - z) +
\zeta / (\zeta + z)$. -/
theorem two_mul_sq_div_sq_sub_sq {ζ z : ℂ} (h : ζ ^ 2 - z ^ 2 ≠ 0) :
    2 * ζ ^ 2 / (ζ ^ 2 - z ^ 2) = ζ / (ζ - z) + ζ / (ζ + z) := by
  have hmul : (ζ + z) * (ζ - z) ≠ 0 := by simpa [sq_sub_sq] using h
  field_simp [h, right_ne_zero_of_mul hmul, left_ne_zero_of_mul hmul]; ring

/-- Alternative partial-fraction kernel identity $2\zeta^2 / (\zeta^2 - z^2) = 2 +
z / (\zeta - z) - z / (\zeta + z)$. -/
theorem two_mul_sq_div_sq_sub_sq_alt {ζ z : ℂ} (h : ζ ^ 2 - z ^ 2 ≠ 0) :
    2 * ζ ^ 2 / (ζ ^ 2 - z ^ 2) = 2 + z / (ζ - z) - z / (ζ + z) := by
  have hmul : (ζ + z) * (ζ - z) ≠ 0 := by simpa [sq_sub_sq] using h
  field_simp [h, right_ne_zero_of_mul hmul, left_ne_zero_of_mul hmul]; ring

private lemma zpow_sub_kernel_sum {ζ z : ℂ} (hζ : ζ ≠ 0) (hz : z ≠ 0) (hsq : ζ ^ 2 - z ^ 2 ≠ 0)
    (n : ℕ) :
    (z ^ (-2 * (n : ℤ)) - ζ ^ (-2 * (n : ℤ))) * (ζ ^ 2 / (ζ ^ 2 - z ^ 2)) =
      ∑ j ∈ Finset.range n, z ^ (2 * (j : ℤ) - 2 * (n : ℤ)) * ζ ^ (-2 * (j : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ j ∈ Finset.range n, z ^ (2 * (j : ℤ) - 2 * ((n + 1 : ℕ) : ℤ)) *
        ζ ^ (-2 * (j : ℤ)) =
        z ^ (-2 : ℤ) * ∑ j ∈ Finset.range n,
          z ^ (2 * (j : ℤ) - 2 * (n : ℤ)) * ζ ^ (-2 * (j : ℤ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, ← zpow_add₀ hz]; congr 2; omega
    have hpz : z ^ (-2 * ((n + 1 : ℕ) : ℤ)) = z ^ (-2 : ℤ) * z ^ (-2 * (n : ℤ)) := by
      rw [← zpow_add₀ hz]; congr 1; omega
    have hpζ : ζ ^ (-2 * ((n + 1 : ℕ) : ℤ)) = ζ ^ (-2 : ℤ) * ζ ^ (-2 * (n : ℤ)) := by
      rw [← zpow_add₀ hζ]; congr 1; omega
    have hzn : z ^ (2 * (n : ℤ) - 2 * ((n + 1 : ℕ) : ℤ)) = z ^ (-2 : ℤ) := by congr 1; omega
    rw [hsplit, ← ih, hpz, hpζ, hzn, show z ^ (-2 : ℤ) = (z ^ 2)⁻¹ by rw [zpow_neg, zpow_two, sq],
      show ζ ^ (-2 : ℤ) = (ζ ^ 2)⁻¹ by rw [zpow_neg, zpow_two, sq]]
    field_simp [pow_ne_zero 2 hz, pow_ne_zero 2 hζ, hsq]; ring

/-- Uniform unit-circle Cauchy-transform representation of `assocG w r n z` for all `n : ℕ`
(including `n = 0`) and all `z ∉ Metric.sphere 0 1` (including `z = 0`). -/
theorem assocG_eq_circleCauchyTransform_add {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    {r : ℤ} {n : ℕ} (hDn : detD (circleMoment w) r n ≠ 0) {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) :
    assocG w r n z =
      Complex.circleCauchyTransform (hP w r n) z +
        Complex.circleCauchyTransform (hP w r n) (-z) := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [assocG_eval_zero, neg_zero, Complex.circleCauchyTransform_zero_pt, two_mul, hP_def]
  have hns : -z ∉ sphere (0 : ℂ) 1 := by simpa [mem_sphere_zero_iff_norm] using hz
  let p := polyP (circleMoment w) r n
  have hkerC : ∀ {z' : ℂ}, z' ∉ sphere (0 : ℂ) 1 →
      Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * θ) / (Complex.exp (Complex.I * θ) - z') :=
    fun hz' ↦ continuous_exp_I_mul.div (continuous_exp_I_mul.sub continuous_const)
      (exp_I_mul_sub_ne_zero hz')
  have hsqC : Continuous fun θ : ℝ ↦
      (Complex.exp (Complex.I * θ)) ^ 2 / ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2) :=
    (continuous_exp_I_mul.pow 2).div ((continuous_exp_I_mul.pow 2).sub continuous_const)
      (exp_I_mul_sq_sub_sq_ne_zero hz)
  have hi1 : IntervalIntegrable (fun θ : ℝ ↦ hP w r n (Complex.exp (Complex.I * θ)) *
      (Complex.exp (Complex.I * θ) / (Complex.exp (Complex.I * θ) - z)))
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_poly_w_zpow_mul hw p (-(r + 2 * (n : ℤ))) (hkerC hz)).congr
      fun θ _ ↦ by simp only [p, hP_apply]
  have hi2 : IntervalIntegrable (fun θ : ℝ ↦ hP w r n (Complex.exp (Complex.I * θ)) *
      (Complex.exp (Complex.I * θ) / (Complex.exp (Complex.I * θ) - (-z))))
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_poly_w_zpow_mul hw p (-(r + 2 * (n : ℤ))) (hkerC hns)).congr
      fun θ _ ↦ by simp only [p, hP_apply]
  have hiL : IntervalIntegrable (fun θ : ℝ ↦ p.eval (Complex.exp (Complex.I * θ)) *
      w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (-r) *
      (2 * z ^ (-2 * (n : ℤ)) *
        ((Complex.exp (Complex.I * θ)) ^ 2 / ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2))))
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_poly_w_zpow_mul hw p (-r)
      ((continuous_const (y := 2 * z ^ (-2 * (n : ℤ)))).mul hsqC)).congr fun θ _ ↦ by
        simp only [Pi.mul_apply]
  have hiR : IntervalIntegrable (fun θ : ℝ ↦ hP w r n (Complex.exp (Complex.I * θ)) *
      (2 * (Complex.exp (Complex.I * θ)) ^ 2 / ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2)))
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_poly_w_zpow_mul hw p (-(r + 2 * (n : ℤ)))
      ((continuous_const (y := (2 : ℂ))).mul hsqC)).congr fun θ _ ↦ by
        simp only [p, hP_apply, Pi.mul_apply]; ring
  have hrhs : Complex.circleCauchyTransform (hP w r n) z +
      Complex.circleCauchyTransform (hP w r n) (-z) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        hP w r n (Complex.exp (Complex.I * θ)) * (2 * (Complex.exp (Complex.I * θ)) ^ 2 /
          ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2)) := by
    rw [Complex.circleCauchyTransform_def, Complex.circleCauchyTransform_def, ← mul_add,
      ← intervalIntegral.integral_add hi1 hi2]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [sub_neg_eq_add, ← mul_add, ← two_mul_sq_div_sq_sub_sq (exp_I_mul_sq_sub_sq_ne_zero hz θ)]
  have hlhs : assocG w r n z = (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      p.eval (Complex.exp (Complex.I * θ)) * w (Complex.exp (Complex.I * θ)) *
        (Complex.exp (Complex.I * θ)) ^ (-r) * (2 * z ^ (-2 * (n : ℤ)) *
          ((Complex.exp (Complex.I * θ)) ^ 2 / ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2))) := by
    rw [assocG_of_ne_zero w r n hz0, show ∀ I : ℂ, 2 * z ^ (-2 * (n : ℤ)) *
        ((2 * Real.pi : ℂ)⁻¹ * I) = (2 * Real.pi : ℂ)⁻¹ * (2 * z ^ (-2 * (n : ℤ)) * I)
        from fun _ ↦ by ring, ← intervalIntegral.integral_const_mul]
    congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp only [p]; ring
  apply sub_eq_zero.mp
  rw [hlhs, hrhs, ← mul_sub, ← intervalIntegral.integral_sub hiL hiR]
  have hdiff : (fun θ : ℝ ↦ p.eval (Complex.exp (Complex.I * θ)) * w (Complex.exp (Complex.I * θ)) *
      (Complex.exp (Complex.I * θ)) ^ (-r) * (2 * z ^ (-2 * (n : ℤ)) *
        ((Complex.exp (Complex.I * θ)) ^ 2 / ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2))) -
      hP w r n (Complex.exp (Complex.I * θ)) * (2 * (Complex.exp (Complex.I * θ)) ^ 2 /
        ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2))) =
      fun θ : ℝ ↦ ∑ j ∈ Finset.range n, (2 * z ^ (2 * (j : ℤ) - 2 * (n : ℤ))) *
        (p.eval (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (-2 * (j : ℤ)) *
          w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (-r)) := by
    ext θ; set ζ := Complex.exp (Complex.I * (θ : ℂ)); have hζ0 := exp_I_mul_ne_zero θ
    have hpow : ζ ^ (-(r + 2 * (n : ℤ))) = ζ ^ (-r) * ζ ^ (-2 * (n : ℤ)) := by
      rw [← zpow_add₀ hζ0]; congr 1; ring
    calc p.eval ζ * w ζ * ζ ^ (-r) * (2 * z ^ (-2 * (n : ℤ)) * (ζ ^ 2 / (ζ ^ 2 - z ^ 2))) -
          hP w r n ζ * (2 * ζ ^ 2 / (ζ ^ 2 - z ^ 2))
        = 2 * (p.eval ζ * w ζ * ζ ^ (-r)) *
            ((z ^ (-2 * (n : ℤ)) - ζ ^ (-2 * (n : ℤ))) * (ζ ^ 2 / (ζ ^ 2 - z ^ 2))) := by
            rw [hP_apply, hpow]; ring
      _ = 2 * (p.eval ζ * w ζ * ζ ^ (-r)) *
            ∑ j ∈ Finset.range n, z ^ (2 * (j : ℤ) - 2 * (n : ℤ)) * ζ ^ (-2 * (j : ℤ)) := by
            rw [zpow_sub_kernel_sum hζ0 hz0 (exp_I_mul_sq_sub_sq_ne_zero hz θ) n]
      _ = ∑ j ∈ Finset.range n, (2 * z ^ (2 * (j : ℤ) - 2 * (n : ℤ))) *
            (p.eval ζ * ζ ^ (-2 * (j : ℤ)) * w ζ * ζ ^ (-r)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hj_int : ∀ j ∈ Finset.range n, IntervalIntegrable (fun θ : ℝ ↦
      (2 * z ^ (2 * (j : ℤ) - 2 * (n : ℤ))) * (p.eval (Complex.exp (Complex.I * θ)) *
        (Complex.exp (Complex.I * θ)) ^ (-2 * (j : ℤ)) * w (Complex.exp (Complex.I * θ)) *
        (Complex.exp (Complex.I * θ)) ^ (-r))) volume 0 (2 * Real.pi) := fun j _ ↦
    ((intervalIntegrable_poly_w_zpow hw p (-2 * (j : ℤ) - r)).const_mul
      (2 * z ^ (2 * (j : ℤ) - 2 * (n : ℤ)))).congr fun θ _ ↦ by
        have hp : (Complex.exp (Complex.I * θ)) ^ (-2 * (j : ℤ) - r) =
            (Complex.exp (Complex.I * θ)) ^ (-2 * (j : ℤ)) *
              (Complex.exp (Complex.I * θ)) ^ (-r) := by
          rw [← zpow_add₀ (exp_I_mul_ne_zero θ)]; congr 1
        rw [hp]; ring
  rw [hdiff, intervalIntegral.integral_finsetSum hj_int, Finset.mul_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjlt : j < n := Finset.mem_range.mp hj
  have ho := circleSlantedPairingPQ_polyP_X_pow hw hDn hjlt.le
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjlt.ne), circleSlantedPairingPQ_def,
    Complex.circleFourierCoeff_def] at ho
  rw [intervalIntegral.integral_const_mul]
  have hpair : (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      p.eval (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (-2 * (j : ℤ)) *
        w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (-r) = 0 := by
    simpa only [neg_zero, zpow_zero, mul_one, Polynomial.eval_pow, Polynomial.eval_X,
      ← zpow_natCast ((Complex.exp (Complex.I * _)) ^ (-2 : ℤ)), ← zpow_mul,
      show (-2 : ℤ) * (j : ℤ) = -2 * (j : ℤ) by ring] using ho
  linear_combination (2 * z ^ (2 * (j : ℤ) - 2 * (n : ℤ))) * hpair

private lemma assocG_eq_zpow_mul_add_sub {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) (r : ℤ) (n : ℕ)
    {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) (hz0 : z ≠ 0) :
    assocG w r n z = z ^ (-2 * (n : ℤ)) * (2 * Complex.circleFourierCoeff
        (fun ζ ↦ (polyP (circleMoment w) r n).eval ζ * w ζ * ζ ^ (-r)) 0 +
      z * (Complex.circleCauchyTransform
          (fun ζ ↦ (polyP (circleMoment w) r n).eval ζ * w ζ * ζ ^ (-r - 1)) z -
        Complex.circleCauchyTransform
          (fun ζ ↦ (polyP (circleMoment w) r n).eval ζ * w ζ * ζ ^ (-r - 1)) (-z))) := by
  have hns : -z ∉ sphere (0 : ℂ) 1 := by simpa [mem_sphere_zero_iff_norm] using hz
  let p := polyP (circleMoment w) r n
  let g1 : ℂ → ℂ := fun ζ ↦ p.eval ζ * w ζ * ζ ^ (-r - 1)
  have h0int := intervalIntegrable_poly_w_zpow hw p (-r)
  have hkerC : ∀ {z' : ℂ}, z' ∉ sphere (0 : ℂ) 1 →
      Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * θ) / (Complex.exp (Complex.I * θ) - z') :=
    fun hz' ↦ continuous_exp_I_mul.div (continuous_exp_I_mul.sub continuous_const)
      (exp_I_mul_sub_ne_zero hz')
  have hi1 := (intervalIntegrable_poly_w_zpow_mul hw p (-r - 1) (hkerC hz)).congr
    fun θ _ ↦ by dsimp only [g1]
  have hi2 := (intervalIntegrable_poly_w_zpow_mul hw p (-r - 1) (hkerC hns)).congr
    fun θ _ ↦ by dsimp only [g1]
  have hker : (∫ θ in (0 : ℝ)..(2 * Real.pi), p.eval (Complex.exp (Complex.I * θ)) *
      w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (-r) *
      ((Complex.exp (Complex.I * θ)) ^ 2 / ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2))) =
      (2 : ℂ)⁻¹ * (2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), p.eval (Complex.exp (Complex.I * θ)) *
          w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (-r)) +
        z * (∫ θ in (0 : ℝ)..(2 * Real.pi), g1 (Complex.exp (Complex.I * θ)) *
          (Complex.exp (Complex.I * θ) / (Complex.exp (Complex.I * θ) - z))) -
        z * (∫ θ in (0 : ℝ)..(2 * Real.pi), g1 (Complex.exp (Complex.I * θ)) *
          (Complex.exp (Complex.I * θ) / (Complex.exp (Complex.I * θ) - (-z))))) := by
    rw [← intervalIntegral.integral_const_mul 2, ← intervalIntegral.integral_const_mul z,
      ← intervalIntegral.integral_const_mul z,
      ← intervalIntegral.integral_add (h0int.const_mul 2) (hi1.const_mul z),
      ← intervalIntegral.integral_sub ((h0int.const_mul 2).add (hi1.const_mul z)) (hi2.const_mul z),
      ← intervalIntegral.integral_const_mul (2 : ℂ)⁻¹]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    set ζ := Complex.exp (Complex.I * (θ : ℂ))
    have h1 : ζ ^ (-r - 1) * ζ = ζ ^ (-r) := by
      rw [← zpow_add_one₀ (exp_I_mul_ne_zero θ)]; congr 1; ring
    have h2 := two_mul_sq_div_sq_sub_sq_alt (exp_I_mul_sq_sub_sq_ne_zero hz θ)
    calc p.eval ζ * w ζ * ζ ^ (-r) * (ζ ^ 2 / (ζ ^ 2 - z ^ 2))
        = (2 : ℂ)⁻¹ * (p.eval ζ * w ζ * ζ ^ (-r) * (2 * ζ ^ 2 / (ζ ^ 2 - z ^ 2))) := by ring
      _ = (2 : ℂ)⁻¹ * (p.eval ζ * w ζ * ζ ^ (-r) * (2 + z / (ζ - z) - z / (ζ + z))) := by rw [h2]
      _ = (2 : ℂ)⁻¹ * (2 * (p.eval ζ * w ζ * ζ ^ (-r)) +
            z * (p.eval ζ * w ζ * (ζ ^ (-r - 1) * ζ) / (ζ - z)) -
            z * (p.eval ζ * w ζ * (ζ ^ (-r - 1) * ζ) / (ζ + z))) := by rw [h1]; ring
      _ = (2 : ℂ)⁻¹ * (2 * (p.eval ζ * w ζ * ζ ^ (-r)) + z * (g1 ζ * (ζ / (ζ - z))) -
            z * (g1 ζ * (ζ / (ζ - (-z))))) := by simp only [g1, sub_neg_eq_add]; ring
  rw [assocG_of_ne_zero w r n hz0]
  dsimp only [p] at hker ⊢
  rw [hker, Complex.circleCauchyTransform_def, Complex.circleCauchyTransform_def,
    Complex.circleFourierCoeff_def]
  simp only [neg_zero, zpow_zero, mul_one, g1, p]; ring

/-- Difference-of-Cauchy-transforms representation of `assocG w r n z` for `1 ≤ n` and `z ≠ 0`. -/
theorem assocG_eq_zpow_mul_circleCauchyTransform_sub {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    {r : ℤ} {n : ℕ} (hn : 1 ≤ n) (hDn : detD (circleMoment w) r n ≠ 0) {z : ℂ}
    (hz : z ∉ sphere (0 : ℂ) 1) (hz0 : z ≠ 0) :
    assocG w r n z = z ^ (-2 * (n : ℤ) + 1) *
      (Complex.circleCauchyTransform
          (fun ζ ↦ (polyP (circleMoment w) r n).eval ζ * w ζ * ζ ^ (-r - 1)) z -
        Complex.circleCauchyTransform
          (fun ζ ↦ (polyP (circleMoment w) r n).eval ζ * w ζ * ζ ^ (-r - 1)) (-z)) := by
  have hcoeff0 : Complex.circleFourierCoeff
      (fun ζ ↦ (polyP (circleMoment w) r n).eval ζ * w ζ * ζ ^ (-r)) 0 = 0 := by
    have ho := circleSlantedPairingPQ_polyP_X_pow hw hDn (Nat.zero_le n)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), circleSlantedPairingPQ_def,
      Complex.circleFourierCoeff_def] at ho
    simpa [Complex.circleFourierCoeff_def] using ho
  rw [assocG_eq_zpow_mul_add_sub hw r n hz hz0, hcoeff0, mul_zero, zero_add,
    zpow_add₀ hz0, zpow_one]; ring

/-- For `n = 0`, the difference-of-Cauchy-transforms representation of `assocG` carries the
constant shift `2 * circleMoment w r` for all `z ∉ Metric.sphere 0 1`. -/
theorem assocG_zero_eq_add_circleCauchyTransform_sub {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (r : ℤ) {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) :
    assocG w r 0 z = 2 * circleMoment w r + z *
      (Complex.circleCauchyTransform (fun ζ ↦ w ζ * ζ ^ (-r - 1)) z -
        Complex.circleCauchyTransform (fun ζ ↦ w ζ * ζ ^ (-r - 1)) (-z)) := by
  have hcm : Complex.circleFourierCoeff (fun ζ ↦ w ζ * ζ ^ (-r)) 0 = circleMoment w r := by
    rw [← circleMoment_def, circleMoment_mul_zpow, zero_sub, neg_neg]
  by_cases hz0 : z = 0
  · subst hz0
    simp only [assocG_eval_zero, polyP_zero, Polynomial.eval_one, one_mul, Nat.cast_zero, mul_zero,
      add_zero, zero_mul, hcm]
  · rw [assocG_eq_zpow_mul_add_sub hw r 0 hz hz0]
    simp only [polyP_zero, Polynomial.eval_one, one_mul, Nat.cast_zero, mul_zero, zpow_zero, hcm]

/-- Holomorphicity of `assocG w r n` on `(Metric.sphere 0 1)ᶜ`. -/
theorem differentiableOn_assocG {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) {r : ℤ} {n : ℕ}
    (hDn : detD (circleMoment w) r n ≠ 0) :
    DifferentiableOn ℂ (assocG w r n) (sphere (0 : ℂ) 1)ᶜ := by
  have hc := Complex.differentiableOn_circleCauchyTransform_compl_sphere
    (circleIntegrable_hP hw r n)
  have hc_neg : DifferentiableOn ℂ (fun z ↦ Complex.circleCauchyTransform (hP w r n) (-z))
      (sphere (0 : ℂ) 1)ᶜ :=
    hc.comp differentiable_neg.differentiableOn fun z hz ↦ by
      simpa [mem_sphere_zero_iff_norm] using hz
  exact (hc.add hc_neg).congr fun z hz ↦ by
    dsimp only [Pi.add_apply]; exact assocG_eq_circleCauchyTransform_add hw hDn hz

/-- Value at zero `assocG w r n 0 = 2 * normH (circleMoment w) r n`. -/
theorem assocG_zero_eq_two_mul_normH {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) {r : ℤ} {n : ℕ}
    (hDn : detD (circleMoment w) r n ≠ 0) :
    assocG w r n 0 = 2 * normH (circleMoment w) r n := by
  rw [assocG_eval_zero]
  have ho := circleSlantedPairingPQ_polyP_X_pow hw hDn le_rfl
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), circleSlantedPairingPQ_def,
    Complex.circleFourierCoeff_def] at ho
  rw [Complex.circleFourierCoeff_def, ← ho]; congr 2
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hpow : (Complex.exp (Complex.I * θ)) ^ (-(r + 2 * (n : ℤ))) =
      ((Complex.exp (Complex.I * θ)) ^ (-2 : ℤ)) ^ n * (Complex.exp (Complex.I * θ)) ^ (-r) := by
    rw [← zpow_natCast ((Complex.exp (Complex.I * θ)) ^ (-2 : ℤ)), ← zpow_mul,
      ← zpow_add₀ (exp_I_mul_ne_zero θ)]; congr 1; ring
  simp only [neg_zero, zpow_zero, mul_one, Polynomial.eval_pow, Polynomial.eval_X, hpow]; ring

/-- Continuity limit `Tendsto (assocG w r n) (nhds 0) (nhds (2 * normH (circleMoment w) r n))`. -/
theorem tendsto_assocG_nhds_zero {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) {r : ℤ} {n : ℕ}
    (hDn : detD (circleMoment w) r n ≠ 0) :
    Tendsto (assocG w r n) (nhds 0) (nhds (2 * normH (circleMoment w) r n)) := by
  have hcont : ContinuousAt (assocG w r n) 0 :=
    (differentiableOn_assocG hw hDn).continuousOn.continuousAt
      (isClosed_sphere.isOpen_compl.mem_nhds (by simp))
  simpa only [assocG_zero_eq_two_mul_normH hw hDn] using hcont.tendsto

/-- Large-`z` asymptotic expansion of `assocG w r n z` up to `O(z ^ (-2 * n - 6))`. -/
theorem assocG_isBigO_cobounded {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) {r : ℤ} {n : ℕ}
    (hDn : detD (circleMoment w) r n ≠ 0) :
    (fun z : ℂ ↦ assocG w r n z - gCoeff (circleMoment w) r n * z ^ (-2 * (n : ℤ) - 2) -
        hCoeff (circleMoment w) r n * z ^ (-2 * (n : ℤ) - 4))
      =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 * (n : ℤ) - 6)) := by
  let p := polyP (circleMoment w) r n
  have hint_norm : IntervalIntegrable (fun θ : ℝ ↦
      ‖p.eval (Complex.exp (Complex.I * θ)) * w (Complex.exp (Complex.I * θ))‖)
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_poly_w_zpow hw p 0).norm.congr fun θ _ ↦ by simp
  let I0 : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ‖p.eval (Complex.exp (Complex.I * θ)) * w (Complex.exp (Complex.I * θ))‖
  rw [Asymptotics.isBigO_iff]; refine ⟨4 * (2 * Real.pi)⁻¹ * I0, ?_⟩
  filter_upwards [eventually_norm_gt_cobounded 2] with z hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hzs : z ∉ sphere (0 : ℂ) 1 := by simp [(by linarith : ‖z‖ ≠ 1)]
  have hdenC : Continuous fun θ : ℝ ↦ (Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2 :=
    (continuous_exp_I_mul.pow 2).sub continuous_const
  have h0_int : IntervalIntegrable (fun θ : ℝ ↦ p.eval (Complex.exp (Complex.I * θ)) *
      w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (-r) *
      ((Complex.exp (Complex.I * θ)) ^ 2 / ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2)))
      volume 0 (2 * Real.pi) :=
    intervalIntegrable_poly_w_zpow_mul hw p (-r)
      ((continuous_exp_I_mul.pow 2).div hdenC (exp_I_mul_sq_sub_sq_ne_zero hzs))
  have h1_int := intervalIntegrable_poly_w_zpow hw p (2 - r)
  have h2_int := intervalIntegrable_poly_w_zpow hw p (4 - r)
  have hrem_int : IntervalIntegrable (fun θ : ℝ ↦ p.eval (Complex.exp (Complex.I * θ)) *
      w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (6 - r) *
      (z ^ (-4 : ℤ) / ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2)))
      volume 0 (2 * Real.pi) :=
    intervalIntegrable_poly_w_zpow_mul hw p (6 - r)
      ((continuous_const (y := z ^ (-4 : ℤ))).div hdenC (exp_I_mul_sq_sub_sq_ne_zero hzs))
  let J : ℂ := ∫ θ in (0 : ℝ)..(2 * Real.pi), p.eval (Complex.exp (Complex.I * θ)) *
    w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (6 - r) *
    (z ^ (-4 : ℤ) / ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2))
  have hker : J = (∫ θ in (0 : ℝ)..(2 * Real.pi), p.eval (Complex.exp (Complex.I * θ)) *
        w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (-r) *
        ((Complex.exp (Complex.I * θ)) ^ 2 / ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2))) +
      z ^ (-2 : ℤ) * (∫ θ in (0 : ℝ)..(2 * Real.pi), p.eval (Complex.exp (Complex.I * θ)) *
        w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (2 - r)) +
      z ^ (-4 : ℤ) * (∫ θ in (0 : ℝ)..(2 * Real.pi), p.eval (Complex.exp (Complex.I * θ)) *
        w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (4 - r)) := by
    rw [← intervalIntegral.integral_const_mul (z ^ (-2 : ℤ)),
      ← intervalIntegral.integral_const_mul (z ^ (-4 : ℤ)),
      ← intervalIntegral.integral_add h0_int (h1_int.const_mul _),
      ← intervalIntegral.integral_add (h0_int.add (h1_int.const_mul _)) (h2_int.const_mul _)]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    set ζ := Complex.exp (Complex.I * (θ : ℂ)); have hζ0 := exp_I_mul_ne_zero θ
    have hζsq : ζ ^ 2 - z ^ 2 ≠ 0 := exp_I_mul_sq_sub_sq_ne_zero hzs θ
    have hp : ∀ k : ℕ, ζ ^ (-r) * ζ ^ k = ζ ^ ((k : ℤ) - r) := fun k ↦ by
      rw [← zpow_natCast, ← zpow_add₀ hζ0]; congr 1; ring
    have hp6 : ζ ^ (-r) * ζ ^ 6 = ζ ^ (6 - r) := by simpa using hp 6
    have hp2 : ζ ^ (-r) * ζ ^ 2 = ζ ^ (2 - r) := by simpa using hp 2
    have hp4 : ζ ^ (-r) * ζ ^ 4 = ζ ^ (4 - r) := by simpa using hp 4
    have halg : ζ ^ 2 / (ζ ^ 2 - z ^ 2) + z ^ (-2 : ℤ) * ζ ^ 2 + z ^ (-4 : ℤ) * ζ ^ 4 =
        z ^ (-4 : ℤ) * ζ ^ 6 / (ζ ^ 2 - z ^ 2) := by
      rw [show z ^ (-2 : ℤ) = (z ^ 2)⁻¹ by rw [zpow_neg, zpow_two, ← sq],
        show z ^ (-4 : ℤ) = (z ^ 4)⁻¹ by rw [zpow_neg]; norm_cast]
      field_simp [pow_ne_zero 2 hz0, pow_ne_zero 4 hz0, hζsq]; ring
    calc p.eval ζ * w ζ * ζ ^ (6 - r) * (z ^ (-4 : ℤ) / (ζ ^ 2 - z ^ 2))
        = p.eval ζ * w ζ * ζ ^ (-r) * (z ^ (-4 : ℤ) * ζ ^ 6 / (ζ ^ 2 - z ^ 2)) := by
            rw [← hp6]; ring
      _ = p.eval ζ * w ζ * ζ ^ (-r) *
            (ζ ^ 2 / (ζ ^ 2 - z ^ 2) + z ^ (-2 : ℤ) * ζ ^ 2 + z ^ (-4 : ℤ) * ζ ^ 4) := by
            rw [← halg]
      _ = _ := by rw [← hp2, ← hp4]; ring
  have hdiff : assocG w r n z - gCoeff (circleMoment w) r n * z ^ (-2 * (n : ℤ) - 2) -
      hCoeff (circleMoment w) r n * z ^ (-2 * (n : ℤ) - 4) =
      2 * z ^ (-2 * (n : ℤ)) * ((2 * Real.pi : ℂ)⁻¹ * J) := by
    have hz2 : z ^ (-2 * (n : ℤ) - 2) = z ^ (-2 * (n : ℤ)) * z ^ (-2 : ℤ) := by
      rw [← zpow_add₀ hz0]; congr 1
    have hz4 : z ^ (-2 * (n : ℤ) - 4) = z ^ (-2 * (n : ℤ)) * z ^ (-4 : ℤ) := by
      rw [← zpow_add₀ hz0]; congr 1
    rw [assocG_of_ne_zero w r n hz0, gCoeff_eq_circleFourierCoeff hw hDn,
      hCoeff_eq_circleFourierCoeff hw hDn, Complex.circleFourierCoeff_def,
      Complex.circleFourierCoeff_def, hz2, hz4]
    dsimp only [p] at hker; rw [hker]
    simp only [neg_zero, zpow_zero, mul_one]; ring
  have hbd : ‖J‖ ≤ (2 * ‖z‖ ^ (-6 : ℤ)) * I0 := by
    calc ‖J‖ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖p.eval (Complex.exp (Complex.I * θ)) *
            w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (6 - r) *
            (z ^ (-4 : ℤ) / ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by positivity)
      _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * ‖z‖ ^ (-6 : ℤ)) *
            ‖p.eval (Complex.exp (Complex.I * θ)) * w (Complex.exp (Complex.I * θ))‖ := by
          refine intervalIntegral.integral_mono_on (by positivity) hrem_int.norm
            (hint_norm.const_mul _) fun θ _ ↦ ?_
          rw [norm_mul, norm_mul, norm_div, norm_zpow, norm_exp_I_mul, one_zpow, mul_one, norm_zpow]
          have h1 := norm_sub_norm_le (z ^ 2) ((Complex.exp (Complex.I * (θ : ℂ))) ^ 2)
          rw [norm_sub_rev, norm_pow, norm_pow, norm_exp_I_mul, one_pow] at h1
          have hden_ge : ‖z‖ ^ 2 / 2 ≤ ‖(Complex.exp (Complex.I * (θ : ℂ))) ^ 2 - z ^ 2‖ := by
            have : 4 < ‖z‖ ^ 2 := by nlinarith
            linarith
          have hden_pos : 0 < ‖(Complex.exp (Complex.I * (θ : ℂ))) ^ 2 - z ^ 2‖ :=
            norm_pos_iff.mpr (exp_I_mul_sq_sub_sq_ne_zero hzs θ)
          have hinv : (‖(Complex.exp (Complex.I * (θ : ℂ))) ^ 2 - z ^ 2‖)⁻¹ ≤
              2 * ‖z‖ ^ (-2 : ℤ) := by
            rw [zpow_neg, zpow_two, ← sq, inv_le_iff_one_le_mul₀ hden_pos]
            calc (1 : ℝ) = (2 * (‖z‖ ^ 2)⁻¹) * (‖z‖ ^ 2 / 2) := by
                  field_simp [(by positivity : ‖z‖ ^ 2 ≠ 0)]
              _ ≤ (2 * (‖z‖ ^ 2)⁻¹) * ‖(Complex.exp (Complex.I * (θ : ℂ))) ^ 2 - z ^ 2‖ := by
                  gcongr
          have hdiv_le : ‖z‖ ^ (-4 : ℤ) / ‖(Complex.exp (Complex.I * (θ : ℂ))) ^ 2 - z ^ 2‖ ≤
              2 * ‖z‖ ^ (-6 : ℤ) := by
            rw [div_eq_mul_inv]
            calc ‖z‖ ^ (-4 : ℤ) * (‖(Complex.exp (Complex.I * (θ : ℂ))) ^ 2 - z ^ 2‖)⁻¹
                ≤ ‖z‖ ^ (-4 : ℤ) * (2 * ‖z‖ ^ (-2 : ℤ)) := by gcongr
              _ = 2 * ‖z‖ ^ (-6 : ℤ) := by
                  rw [mul_left_comm, ← zpow_add₀ (by positivity : (‖z‖ : ℝ) ≠ 0)]; norm_num
          calc ‖p.eval (Complex.exp (Complex.I * θ)) * w (Complex.exp (Complex.I * θ))‖ * _
              ≤ ‖p.eval (Complex.exp (Complex.I * θ)) * w (Complex.exp (Complex.I * θ))‖ *
                  (2 * ‖z‖ ^ (-6 : ℤ)) := by gcongr
            _ = _ := by ring
      _ = (2 * ‖z‖ ^ (-6 : ℤ)) * I0 := intervalIntegral.integral_const_mul _ _
  have h2pi : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hnorm_zpow : ‖z ^ (-2 * (n : ℤ))‖ * ‖z‖ ^ (-6 : ℤ) = ‖z ^ (-2 * (n : ℤ) - 6)‖ := by
    rw [norm_zpow, norm_zpow, ← zpow_add₀ (by positivity : (‖z‖ : ℝ) ≠ 0)]; congr 2
  rw [hdiff, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, h2pi]
  calc 2 * ‖z ^ (-2 * (n : ℤ))‖ * ((2 * Real.pi)⁻¹ * ‖J‖)
      ≤ 2 * ‖z ^ (-2 * (n : ℤ))‖ * ((2 * Real.pi)⁻¹ * ((2 * ‖z‖ ^ (-6 : ℤ)) * I0)) := by gcongr
    _ = 4 * (2 * Real.pi)⁻¹ * I0 * (‖z ^ (-2 * (n : ℤ))‖ * ‖z‖ ^ (-6 : ℤ)) := by ring
    _ = 4 * (2 * Real.pi)⁻¹ * I0 * ‖z ^ (-2 * (n : ℤ) - 6)‖ := by rw [hnorm_zpow]

end AssocGCauchy

/-! ### Continuous Extensions and Plemelj--Sokhotskii Jump of `assocG` -/

section AssocGBoundary

/-- Continuous interior extension $G_{n,+}(z; r)$ of `assocG w r n` to `Metric.closedBall 0 1`. -/
noncomputable def assocGPlus (w : ℂ → ℂ) (r : ℤ) (n : ℕ) (z : ℂ) : ℂ :=
  Complex.circleCauchyExtPlus (hP w r n) z + Complex.circleCauchyExtPlus (hP w r n) (-z)

/-- Definitional formula for `assocGPlus`. -/
theorem assocGPlus_def (w : ℂ → ℂ) (r : ℤ) (n : ℕ) :
    assocGPlus w r n = fun z ↦
      Complex.circleCauchyExtPlus (hP w r n) z + Complex.circleCauchyExtPlus (hP w r n) (-z) := by
  unfold assocGPlus; rfl

/-- Pointwise evaluation of `assocGPlus`. -/
@[simp, grind =] theorem assocGPlus_apply (w : ℂ → ℂ) (r : ℤ) (n : ℕ) (z : ℂ) :
    assocGPlus w r n z =
      Complex.circleCauchyExtPlus (hP w r n) z + Complex.circleCauchyExtPlus (hP w r n) (-z) := by
  unfold assocGPlus; rfl

/-- Continuous exterior extension $G_{n,-}(z; r)$ of `assocG w r n` to `(Metric.ball 0 1)ᶜ`. -/
noncomputable def assocGMinus (w : ℂ → ℂ) (r : ℤ) (n : ℕ) (z : ℂ) : ℂ :=
  Complex.circleCauchyExtMinus (hP w r n) z + Complex.circleCauchyExtMinus (hP w r n) (-z)

/-- Definitional formula for `assocGMinus`. -/
theorem assocGMinus_def (w : ℂ → ℂ) (r : ℤ) (n : ℕ) :
    assocGMinus w r n = fun z ↦
      Complex.circleCauchyExtMinus (hP w r n) z + Complex.circleCauchyExtMinus (hP w r n) (-z) := by
  unfold assocGMinus; rfl

/-- Pointwise evaluation of `assocGMinus`. -/
@[simp, grind =] theorem assocGMinus_apply (w : ℂ → ℂ) (r : ℤ) (n : ℕ) (z : ℂ) :
    assocGMinus w r n z =
      Complex.circleCauchyExtMinus (hP w r n) z + Complex.circleCauchyExtMinus (hP w r n) (-z) := by
  unfold assocGMinus; rfl

/-- Continuity of `assocGPlus w r n` on `Metric.closedBall 0 1`. -/
theorem continuousOn_assocGPlus {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (r : ℤ) (n : ℕ) :
    ContinuousOn (assocGPlus w r n) (closedBall (0 : ℂ) 1) := by
  obtain ⟨Hp, hHp⟩ := holderOn_sphere_hP hα hα1 hwH r n
  have h1 := Complex.continuousOn_circleCauchyExtPlus hα hα1 hHp
  exact h1.add (h1.comp continuous_neg.continuousOn fun z hz ↦ by
    simpa [mem_closedBall_zero_iff] using hz)

/-- Agreement `assocGPlus w r n = assocG w r n` on `Metric.ball 0 1`. -/
theorem eqOn_assocGPlus {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    {r : ℤ} {n : ℕ} (hDn : detD (circleMoment w) r n ≠ 0) :
    Set.EqOn (assocGPlus w r n) (assocG w r n) (ball (0 : ℂ) 1) := by
  have hw := circleIntegrable_of_holder hα hwH
  intro z hz; have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [assocGPlus_apply, Complex.circleCauchyExtPlus_of_norm_lt_one _ hlt,
    Complex.circleCauchyExtPlus_of_norm_lt_one _ (by simpa using hlt),
    assocG_eq_circleCauchyTransform_add hw hDn (by simp [hlt.ne])]

/-- Continuity of `assocGMinus w r n` on `(Metric.ball 0 1)ᶜ`. -/
theorem continuousOn_assocGMinus {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (r : ℤ) (n : ℕ) :
    ContinuousOn (assocGMinus w r n) (ball (0 : ℂ) 1)ᶜ := by
  obtain ⟨Hp, hHp⟩ := holderOn_sphere_hP hα hα1 hwH r n
  have h1 := Complex.continuousOn_circleCauchyExtMinus hα hα1 hHp
  exact h1.add (h1.comp continuous_neg.continuousOn fun z hz ↦ by
    simpa [mem_compl_iff, mem_ball_zero_iff] using hz)

/-- Agreement `assocGMinus w r n = assocG w r n` on `(Metric.closedBall 0 1)ᶜ`. -/
theorem eqOn_assocGMinus {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    {r : ℤ} {n : ℕ} (hDn : detD (circleMoment w) r n ≠ 0) :
    Set.EqOn (assocGMinus w r n) (assocG w r n) (closedBall (0 : ℂ) 1)ᶜ := by
  have hw := circleIntegrable_of_holder hα hwH
  intro z hz; rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
  rw [assocGMinus_apply, Complex.circleCauchyExtMinus_of_one_lt_norm _ hz,
    Complex.circleCauchyExtMinus_of_one_lt_norm _ (by simpa using hz),
    assocG_eq_circleCauchyTransform_add hw hDn (by simp [hz.ne'])]

/-- Pointwise Plemelj--Sokhotskii additive jump formula for `assocG` on `Metric.sphere 0 1`. -/
theorem assocGPlus_sub_assocGMinus {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (r : ℤ) (n : ℕ) {η : ℂ} (hη : η ∈ sphere (0 : ℂ) 1) :
    assocGPlus w r n η - assocGMinus w r n η = η ^ (-2 * (n : ℤ) - r) *
      ((polyP (circleMoment w) r n).eval η * w η +
        (-1 : ℂ) ^ r * (polyP (circleMoment w) r n).eval (-η) * w (-η)) := by
  obtain ⟨Hp, hHp⟩ := holderOn_sphere_hP hα hα1 hwH r n
  have hη1 : ‖η‖ = 1 := mem_sphere_zero_iff_norm.mp hη
  have hneg : -η ∈ sphere (0 : ℂ) 1 := by simpa [mem_sphere_zero_iff_norm] using hη1
  have hneg1 : ‖-η‖ = 1 := mem_sphere_zero_iff_norm.mp hneg
  have hj1 := Complex.circleCauchyBdryPlus_sub_circleCauchyBdryMinus hα hα1 hHp hη
  have hj2 := Complex.circleCauchyBdryPlus_sub_circleCauchyBdryMinus hα hα1 hHp hneg
  have hsub : assocGPlus w r n η - assocGMinus w r n η = hP w r n η + hP w r n (-η) := by
    rw [assocGPlus_apply, assocGMinus_apply,
      Complex.circleCauchyExtPlus_of_one_le_norm _ hη1.ge,
      Complex.circleCauchyExtPlus_of_one_le_norm _ hneg1.ge,
      Complex.circleCauchyExtMinus_of_norm_le_one _ hη1.le,
      Complex.circleCauchyExtMinus_of_norm_le_one _ hneg1.le]
    linear_combination hj1 + hj2
  have hpow : (-η) ^ (-(r + 2 * (n : ℤ))) = (-1 : ℂ) ^ r * η ^ (-2 * (n : ℤ) - r) := by
    have h1 : (-1 : ℂ) ^ (-r) = (-1 : ℂ) ^ r := by rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
    have h2 : (-1 : ℂ) ^ (-2 * (n : ℤ)) = 1 := Even.neg_one_zpow ⟨-(n : ℤ), by omega⟩
    rw [neg_eq_neg_one_mul, mul_zpow, show -(r + 2 * (n : ℤ)) = -r + -2 * (n : ℤ) by ring,
      zpow_add₀ (by norm_num), h1, h2, mul_one, show -r + -2 * (n : ℤ) = -2 * (n : ℤ) - r by ring]
  rw [hsub, hP_apply, hP_apply, hpow, show -(r + 2 * (n : ℤ)) = -2 * (n : ℤ) - r by ring]; ring

end AssocGBoundary

/-! ### Normalization Matrix Inverse, Zero-Limit Norms, and Exact Infinity Expansion -/

section MatrixAAndY2

/-- Explicit inverse of the upper-triangular normalization matrix `matrixA w r m`. -/
noncomputable def matrixAInv {K : Type*} [Field K] (w : ℤ → K) (r : ℤ) (m : ℕ) :
    Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => -subLeadP w r (2 * m) 1
    | 0, 2 => (subLeadP w r (2 * m) 1 * gCoeff w r (2 * m - 1) - gCoeff w r (2 * m)) /
        gCoeff w r (2 * m - 2)
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => -gCoeff w r (2 * m - 1) / gCoeff w r (2 * m - 2)
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => (gCoeff w r (2 * m - 2))⁻¹

/-- Definitional formula for `matrixAInv`. -/
theorem matrixAInv_def {K : Type*} [Field K] (w : ℤ → K) (r : ℤ) (m : ℕ) :
    matrixAInv w r m = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => 1
      | 0, 1 => -subLeadP w r (2 * m) 1
      | 0, 2 => (subLeadP w r (2 * m) 1 * gCoeff w r (2 * m - 1) - gCoeff w r (2 * m)) /
          gCoeff w r (2 * m - 2)
      | 1, 0 => 0
      | 1, 1 => 1
      | 1, 2 => -gCoeff w r (2 * m - 1) / gCoeff w r (2 * m - 2)
      | 2, 0 => 0
      | 2, 1 => 0
      | 2, 2 => (gCoeff w r (2 * m - 2))⁻¹ := by
  unfold matrixAInv; rfl

/-- Entrywise evaluation of `matrixAInv`. -/
@[simp, grind =] theorem matrixAInv_apply {K : Type*} [Field K] (w : ℤ → K) (r : ℤ) (m : ℕ)
    (i j : Fin 3) :
    matrixAInv w r m i j =
      match i, j with
      | 0, 0 => 1
      | 0, 1 => -subLeadP w r (2 * m) 1
      | 0, 2 => (subLeadP w r (2 * m) 1 * gCoeff w r (2 * m - 1) - gCoeff w r (2 * m)) /
          gCoeff w r (2 * m - 2)
      | 1, 0 => 0
      | 1, 1 => 1
      | 1, 2 => -gCoeff w r (2 * m - 1) / gCoeff w r (2 * m - 2)
      | 2, 0 => 0
      | 2, 1 => 0
      | 2, 2 => (gCoeff w r (2 * m - 2))⁻¹ := by
  unfold matrixAInv; rfl

/-- Right inverse identity `matrixA w r m * matrixAInv w r m = 1`. -/
theorem matrixA_mul_inv_eq_one {K : Type*} [Field K] {w : ℤ → K} {r : ℤ} {m : ℕ}
    (hg : gCoeff w r (2 * m - 2) ≠ 0) : matrixA w r m * matrixAInv w r m = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hg] <;> ring

/-- Left inverse identity `matrixAInv w r m * matrixA w r m = 1`. -/
theorem matrixAInv_mul_matrixA_eq_one {K : Type*} [Field K] {w : ℤ → K} {r : ℤ} {m : ℕ}
    (hg : gCoeff w r (2 * m - 2) ≠ 0) : matrixAInv w r m * matrixA w r m = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hg] <;> ring

/-- Invertibility of `matrixA w r m` when `gCoeff w r (2 * m - 2) ≠ 0`. -/
theorem isUnit_matrixA_det {K : Type*} [Field K] {w : ℤ → K} {r : ℤ} {m : ℕ}
    (hg : gCoeff w r (2 * m - 2) ≠ 0) : IsUnit (matrixA w r m).det := by
  rw [matrixA_det]; exact isUnit_iff_ne_zero.mpr hg

/-- Identification `(matrixA w r m)⁻¹ = matrixAInv w r m`. -/
theorem matrixA_inv_eq {K : Type*} [Field K] {w : ℤ → K} {r : ℤ} {m : ℕ}
    (hg : gCoeff w r (2 * m - 2) ≠ 0) : (matrixA w r m)⁻¹ = matrixAInv w r m :=
  Matrix.inv_eq_right_inv (matrixA_mul_inv_eq_one hg)

/-- Nonvanishing of `gCoeff w r (2 * m - 2)` from `detD w (r - 2) (2 * m - 1) ≠ 0` and
`detD w r (2 * m - 2) ≠ 0` for `1 ≤ m`. -/
theorem gCoeff_two_mul_sub_two_ne_zero {K : Type*} [Field K] [CharZero K] {w : ℤ → K} {r : ℤ}
    {m : ℕ} (hm : 1 ≤ m) (hDr2 : detD w (r - 2) (2 * m - 1) ≠ 0)
    (hD2 : detD w r (2 * m - 2) ≠ 0) : gCoeff w r (2 * m - 2) ≠ 0 := by
  rw [gCoeff_def, show 2 * m - 2 + 1 = 2 * m - 1 by omega]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero)
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) (div_ne_zero hDr2 hD2)

/-- Recovery `matrixA (circleMoment w) r m * matrixY w r m z = matrixXi w r m z`. -/
theorem matrixA_mul_matrixY (w : ℂ → ℂ) {r : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hDr2 : detD (circleMoment w) (r - 2) (2 * m - 1) ≠ 0)
    (hD2 : detD (circleMoment w) r (2 * m - 2) ≠ 0) (z : ℂ) :
    matrixA (circleMoment w) r m * matrixY w r m z = matrixXi w r m z := by
  have hg := gCoeff_two_mul_sub_two_ne_zero hm hDr2 hD2
  rw [matrixY_def, ← Matrix.mul_assoc, matrixA_inv_eq hg, matrixA_mul_inv_eq_one hg, Matrix.one_mul]

/-- Norm recovery `Tendsto (fun z ↦ z ^ (-2 : ℤ) * (matrixA ... * matrixY ... z) 1 2)
(nhdsWithin 0 {0}ᶜ) (nhds (2 * normH (circleMoment w) r (2 * m - 1)))`. -/
theorem tendsto_zpow_neg_two_mul_matrixA_mul_matrixY {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    {r : ℤ} {m : ℕ} (hm : 1 ≤ m) (hD1 : detD (circleMoment w) r (2 * m - 1) ≠ 0)
    (hD2 : detD (circleMoment w) r (2 * m - 2) ≠ 0)
    (hDr2 : detD (circleMoment w) (r - 2) (2 * m - 1) ≠ 0) :
    Tendsto (fun z : ℂ ↦ z ^ (-2 : ℤ) * (matrixA (circleMoment w) r m * matrixY w r m z) 1 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (2 * normH (circleMoment w) r (2 * m - 1))) := by
  refine ((tendsto_assocG_nhds_zero hw hD1).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [matrixA_mul_matrixY w hm hDr2 hD2 z, matrixXi_apply]
  have hzinv : z ^ (-2 : ℤ) * z ^ 2 = 1 := by rw [← zpow_natCast z 2, ← zpow_add₀ hz]; simp
  linear_combination -assocG w r (2 * m - 1) z * hzinv

/-- Norm recovery `(matrixA (circleMoment w) r m * matrixY w r m 0) 2 2 =
2 * normH (circleMoment w) r (2 * m - 2)`. -/
theorem matrixA_mul_matrixY_zero_22 {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) {r : ℤ} {m : ℕ}
    (hm : 1 ≤ m) (hD2 : detD (circleMoment w) r (2 * m - 2) ≠ 0)
    (hDr2 : detD (circleMoment w) (r - 2) (2 * m - 1) ≠ 0) :
    (matrixA (circleMoment w) r m * matrixY w r m 0) 2 2 =
      2 * normH (circleMoment w) r (2 * m - 2) := by
  rw [matrixA_mul_matrixY w hm hDr2 hD2 0, matrixXi_apply]
  exact assocG_zero_eq_two_mul_normH hw hD2

/-- Exact subleading $O(z^{-2})$ coefficient matrix $\overset{\infty}{\boldsymbol{Y}}_2(m, r)$ in
the large-$z$ expansion of $\boldsymbol{Y}_m(z; r) \boldsymbol{\Lambda}_m(z)^{-1}$. -/
noncomputable def matrixY2Exact (w : ℂ → ℂ) (r : ℤ) (m : ℕ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    let c : ℂ := (subLeadP (circleMoment w) r (2 * m) 1 * gCoeff (circleMoment w) r (2 * m - 1) -
      gCoeff (circleMoment w) r (2 * m)) / gCoeff (circleMoment w) r (2 * m - 2)
    let p1 := subLeadP (circleMoment w) r (2 * m) 1
    let gr := gCoeff (circleMoment w) r (2 * m - 1) / gCoeff (circleMoment w) r (2 * m - 2)
    match i, j with
    | 0, 0 => subLeadP (circleMoment w) r (2 * m) 2 -
        p1 * subLeadP (circleMoment w) r (2 * m - 1) 1 + c
    | 0, 1 => subLeadP (circleMoment w) r (2 * m) 3 -
        p1 * subLeadP (circleMoment w) r (2 * m - 1) 2 +
        c * subLeadP (circleMoment w) r (2 * m - 2) 1
    | 0, 2 => hCoeff (circleMoment w) r (2 * m) -
        p1 * hCoeff (circleMoment w) r (2 * m - 1) + c * hCoeff (circleMoment w) r (2 * m - 2)
    | 1, 0 => subLeadP (circleMoment w) r (2 * m - 1) 1 - gr
    | 1, 1 => subLeadP (circleMoment w) r (2 * m - 1) 2 -
        gr * subLeadP (circleMoment w) r (2 * m - 2) 1
    | 1, 2 => hCoeff (circleMoment w) r (2 * m - 1) - gr * hCoeff (circleMoment w) r (2 * m - 2)
    | 2, 0 => (gCoeff (circleMoment w) r (2 * m - 2))⁻¹
    | 2, 1 => subLeadP (circleMoment w) r (2 * m - 2) 1 / gCoeff (circleMoment w) r (2 * m - 2)
    | 2, 2 => hCoeff (circleMoment w) r (2 * m - 2) / gCoeff (circleMoment w) r (2 * m - 2)

/-- Definitional formula for `matrixY2Exact`. -/
theorem matrixY2Exact_def (w : ℂ → ℂ) (r : ℤ) (m : ℕ) :
    matrixY2Exact w r m = Matrix.of fun i j : Fin 3 ↦
      let c : ℂ := (subLeadP (circleMoment w) r (2 * m) 1 * gCoeff (circleMoment w) r (2 * m - 1) -
        gCoeff (circleMoment w) r (2 * m)) / gCoeff (circleMoment w) r (2 * m - 2)
      let p1 := subLeadP (circleMoment w) r (2 * m) 1
      let gr := gCoeff (circleMoment w) r (2 * m - 1) / gCoeff (circleMoment w) r (2 * m - 2)
      match i, j with
      | 0, 0 => subLeadP (circleMoment w) r (2 * m) 2 -
          p1 * subLeadP (circleMoment w) r (2 * m - 1) 1 + c
      | 0, 1 => subLeadP (circleMoment w) r (2 * m) 3 -
          p1 * subLeadP (circleMoment w) r (2 * m - 1) 2 +
          c * subLeadP (circleMoment w) r (2 * m - 2) 1
      | 0, 2 => hCoeff (circleMoment w) r (2 * m) -
          p1 * hCoeff (circleMoment w) r (2 * m - 1) + c * hCoeff (circleMoment w) r (2 * m - 2)
      | 1, 0 => subLeadP (circleMoment w) r (2 * m - 1) 1 - gr
      | 1, 1 => subLeadP (circleMoment w) r (2 * m - 1) 2 -
          gr * subLeadP (circleMoment w) r (2 * m - 2) 1
      | 1, 2 => hCoeff (circleMoment w) r (2 * m - 1) - gr * hCoeff (circleMoment w) r (2 * m - 2)
      | 2, 0 => (gCoeff (circleMoment w) r (2 * m - 2))⁻¹
      | 2, 1 => subLeadP (circleMoment w) r (2 * m - 2) 1 / gCoeff (circleMoment w) r (2 * m - 2)
      | 2, 2 => hCoeff (circleMoment w) r (2 * m - 2) / gCoeff (circleMoment w) r (2 * m - 2) := by
  unfold matrixY2Exact; rfl

/-- Entrywise evaluation of `matrixY2Exact`. -/
@[simp, grind =] theorem matrixY2Exact_apply (w : ℂ → ℂ) (r : ℤ) (m : ℕ) (i j : Fin 3) :
    matrixY2Exact w r m i j =
      let c : ℂ := (subLeadP (circleMoment w) r (2 * m) 1 * gCoeff (circleMoment w) r (2 * m - 1) -
        gCoeff (circleMoment w) r (2 * m)) / gCoeff (circleMoment w) r (2 * m - 2)
      let p1 := subLeadP (circleMoment w) r (2 * m) 1
      let gr := gCoeff (circleMoment w) r (2 * m - 1) / gCoeff (circleMoment w) r (2 * m - 2)
      match i, j with
      | 0, 0 => subLeadP (circleMoment w) r (2 * m) 2 -
          p1 * subLeadP (circleMoment w) r (2 * m - 1) 1 + c
      | 0, 1 => subLeadP (circleMoment w) r (2 * m) 3 -
          p1 * subLeadP (circleMoment w) r (2 * m - 1) 2 +
          c * subLeadP (circleMoment w) r (2 * m - 2) 1
      | 0, 2 => hCoeff (circleMoment w) r (2 * m) -
          p1 * hCoeff (circleMoment w) r (2 * m - 1) + c * hCoeff (circleMoment w) r (2 * m - 2)
      | 1, 0 => subLeadP (circleMoment w) r (2 * m - 1) 1 - gr
      | 1, 1 => subLeadP (circleMoment w) r (2 * m - 1) 2 -
          gr * subLeadP (circleMoment w) r (2 * m - 2) 1
      | 1, 2 => hCoeff (circleMoment w) r (2 * m - 1) - gr * hCoeff (circleMoment w) r (2 * m - 2)
      | 2, 0 => (gCoeff (circleMoment w) r (2 * m - 2))⁻¹
      | 2, 1 => subLeadP (circleMoment w) r (2 * m - 2) 1 / gCoeff (circleMoment w) r (2 * m - 2)
      | 2, 2 => hCoeff (circleMoment w) r (2 * m - 2) / gCoeff (circleMoment w) r (2 * m - 2) := by
  unfold matrixY2Exact; rfl

/-- Explicit `(1, 0)` entry of `matrixY2Exact`. -/
theorem matrixY2Exact_10 (w : ℂ → ℂ) (r : ℤ) (m : ℕ) :
    matrixY2Exact w r m 1 0 = subLeadP (circleMoment w) r (2 * m - 1) 1 -
      gCoeff (circleMoment w) r (2 * m - 1) / gCoeff (circleMoment w) r (2 * m - 2) := by
  simp [matrixY2Exact_apply]

/-- Explicit `(1, 1)` entry of `matrixY2Exact`. -/
theorem matrixY2Exact_11 (w : ℂ → ℂ) (r : ℤ) (m : ℕ) :
    matrixY2Exact w r m 1 1 = subLeadP (circleMoment w) r (2 * m - 1) 2 -
      (gCoeff (circleMoment w) r (2 * m - 1) / gCoeff (circleMoment w) r (2 * m - 2)) *
        subLeadP (circleMoment w) r (2 * m - 2) 1 := by
  simp [matrixY2Exact_apply]

/-- Explicit `(1, 2)` entry of `matrixY2Exact`. -/
theorem matrixY2Exact_12 (w : ℂ → ℂ) (r : ℤ) (m : ℕ) :
    matrixY2Exact w r m 1 2 = hCoeff (circleMoment w) r (2 * m - 1) -
      (gCoeff (circleMoment w) r (2 * m - 1) / gCoeff (circleMoment w) r (2 * m - 2)) *
        hCoeff (circleMoment w) r (2 * m - 2) := by
  simp [matrixY2Exact_apply]

/-- Nonvanishing of `(matrixY2Exact w r m) 2 0`. -/
theorem matrixY2Exact_20_ne_zero {w : ℂ → ℂ} {r : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hDr2 : detD (circleMoment w) (r - 2) (2 * m - 1) ≠ 0)
    (hD2 : detD (circleMoment w) r (2 * m - 2) ≠ 0) : matrixY2Exact w r m 2 0 ≠ 0 := by
  simp only [matrixY2Exact_apply]; exact inv_ne_zero (gCoeff_two_mul_sub_two_ne_zero hm hDr2 hD2)

private lemma poly_eval_eq_sum_range_of_le {P : Polynomial ℂ} {n : ℕ} (hdeg : P.natDegree ≤ n)
    (z : ℂ) : P.eval z = ∑ j ∈ Finset.range (n + 1), P.coeff j * z ^ j := by
  rw [Polynomial.eval_eq_sum_range]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) fun j _ hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

private lemma isBigO_zpow_poly_cobounded {P : Polynomial ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hdeg : P.natDegree ≤ 2 * m) :
    (fun z : ℂ ↦ z ^ (-2 * (m : ℤ)) * P.eval z -
        (P.coeff (2 * m) + P.coeff (2 * m - 1) * z⁻¹ + P.coeff (2 * m - 2) * z ^ (-2 : ℤ)))
      =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-3 : ℤ)) := by
  have hsum := isBigO_sum_cobounded (Finset.range (2 * m - 2)) (f := fun j z ↦
    P.coeff j * z ^ ((j : ℤ) - 2 * (m : ℤ))) (g := fun z ↦ z ^ (-3 : ℤ)) fun j hj ↦
      isBigO_const_mul_zpow_cobounded (P.coeff j) (by have := Finset.mem_range.mp hj; omega)
  refine hsum.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ne_zero_cobounded] with z hz0
  rw [poly_eval_eq_sum_range_of_le hdeg z, show 2 * m + 1 = (2 * m - 2) + 3 by omega,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    show 2 * m - 2 + 1 = 2 * m - 1 by omega, show 2 * m - 2 + 2 = 2 * m by omega,
    mul_add, mul_add, mul_add, Finset.mul_sum]
  have hp : ∀ (k : ℕ) (e : ℤ), e = (k : ℤ) - 2 * (m : ℤ) →
      z ^ (-2 * (m : ℤ)) * (P.coeff k * z ^ k) = P.coeff k * z ^ e := fun k e he ↦ by
    rw [mul_left_comm, ← zpow_natCast z k, ← zpow_add₀ hz0, he]; congr 2; ring
  rw [hp (2 * m) 0 (by omega), zpow_zero, mul_one, hp (2 * m - 1) (-1) (by omega), zpow_neg_one,
    hp (2 * m - 2) (-2) (by omega), Finset.sum_congr rfl fun j _ ↦ hp j _ rfl]; ring

private lemma isBigO_zpow_oddPartQuot_cobounded {P : Polynomial ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hdeg : P.natDegree ≤ 2 * m) :
    (fun z : ℂ ↦ z ^ (-2 * (m : ℤ) + 2) * (oddPartQuot P).eval z -
        (P.coeff (2 * m - 1) + (if 2 ≤ m then P.coeff (2 * m - 3) else 0) * z ^ (-2 : ℤ)))
      =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-3 : ℤ)) := by
  have hQdeg : (oddPartQuot P).natDegree ≤ 2 * m - 1 :=
    (natDegree_oddPartQuot_le P).trans (by omega)
  by_cases hm1 : m = 1
  · subst hm1
    have heq : ∀ z : ℂ, z ^ (-2 * ((1 : ℕ) : ℤ) + 2) * (oddPartQuot P).eval z -
        (P.coeff 1 + (if (2 : ℕ) ≤ 1 then P.coeff (2 * 1 - 3) else 0) * z ^ (-2 : ℤ)) = 0 :=
      fun z ↦ by
        rw [poly_eval_eq_sum_range_of_le hQdeg z, Finset.sum_range_succ, Finset.sum_range_one]
        simp [coeff_oddPartQuot]
    simp_rw [heq]; exact Asymptotics.isBigO_zero _ _
  · have hm2 : 2 ≤ m := by omega
    have hsum := isBigO_sum_cobounded (Finset.range (2 * m - 4)) (f := fun j z ↦
      (oddPartQuot P).coeff j * z ^ ((j : ℤ) - (2 * (m : ℤ) - 2)))
      (g := fun z ↦ z ^ (-3 : ℤ)) fun j hj ↦
        isBigO_const_mul_zpow_cobounded ((oddPartQuot P).coeff j)
          (by have := Finset.mem_range.mp hj; omega)
    refine hsum.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ne_zero_cobounded] with z hz0
    rw [poly_eval_eq_sum_range_of_le hQdeg z, show 2 * m - 1 + 1 = (2 * m - 4) + 4 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      show 2 * m - 4 + 1 = 2 * m - 3 by omega, show 2 * m - 4 + 2 = 2 * m - 2 by omega,
      show 2 * m - 4 + 3 = 2 * m - 1 by omega, mul_add, mul_add, mul_add, mul_add, Finset.mul_sum]
    have hodd1 : (oddPartQuot P).coeff (2 * m - 1) = 0 := by
      rw [coeff_oddPartQuot, ite_eq_right_iff.mpr (fun ⟨k, hk⟩ ↦ by omega)]
    have hodd3 : (oddPartQuot P).coeff (2 * m - 3) = 0 := by
      rw [coeff_oddPartQuot, ite_eq_right_iff.mpr (fun ⟨k, hk⟩ ↦ by omega)]
    have hev2 : (oddPartQuot P).coeff (2 * m - 2) = P.coeff (2 * m - 1) := by
      rw [coeff_oddPartQuot, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m - 1, by omega⟩ h),
        show 2 * m - 2 + 1 = 2 * m - 1 by omega]
    have hev4 : (oddPartQuot P).coeff (2 * m - 4) = P.coeff (2 * m - 3) := by
      rw [coeff_oddPartQuot, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m - 2, by omega⟩ h),
        show 2 * m - 4 + 1 = 2 * m - 3 by omega]
    have hp : ∀ (k : ℕ) (e : ℤ), e = (k : ℤ) - (2 * (m : ℤ) - 2) →
        z ^ (-2 * (m : ℤ) + 2) * ((oddPartQuot P).coeff k * z ^ k) =
          (oddPartQuot P).coeff k * z ^ e := fun k e he ↦ by
      rw [mul_left_comm, ← zpow_natCast z k, ← zpow_add₀ hz0, he]; congr 2; ring
    rw [hp (2 * m - 2) 0 (by omega), zpow_zero, mul_one, hp (2 * m - 4) (-2) (by omega),
      Finset.sum_congr rfl fun j _ ↦ hp j ((j : ℤ) - (2 * (m : ℤ) - 2)) rfl,
      hodd1, hodd3, hev2, hev4, ite_eq_left_iff.mpr (fun h ↦ absurd hm2 h)]
    ring

private lemma isBigO_zpow_mul_assocG_cobounded {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    {r : ℤ} (n : ℕ) (hDn : detD (circleMoment w) r n ≠ 0) :
    (fun z : ℂ ↦ z ^ (2 * (n : ℤ) + 2) * assocG w r n z -
        (gCoeff (circleMoment w) r n + hCoeff (circleMoment w) r n * z ^ (-2 : ℤ)))
      =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-3 : ℤ)) := by
  have h1 : (fun z : ℂ ↦ z ^ (2 * (n : ℤ) + 2) * (assocG w r n z -
      gCoeff (circleMoment w) r n * z ^ (-2 * (n : ℤ) - 2) -
      hCoeff (circleMoment w) r n * z ^ (-2 * (n : ℤ) - 4))) =ᶠ[cobounded ℂ]
      (fun z : ℂ ↦ z ^ (2 * (n : ℤ) + 2) * assocG w r n z -
        (gCoeff (circleMoment w) r n + hCoeff (circleMoment w) r n * z ^ (-2 : ℤ))) := by
    filter_upwards [eventually_ne_zero_cobounded] with z hz0
    have ha : z ^ (2 * (n : ℤ) + 2) * z ^ (-2 * (n : ℤ) - 2) = 1 := by
      rw [← zpow_add₀ hz0, ← zpow_zero z]; congr 1; ring
    have hb : z ^ (2 * (n : ℤ) + 2) * z ^ (-2 * (n : ℤ) - 4) = z ^ (-2 : ℤ) := by
      rw [← zpow_add₀ hz0]; congr 1; ring
    linear_combination -gCoeff (circleMoment w) r n * ha - hCoeff (circleMoment w) r n * hb
  have h2 : (fun z : ℂ ↦ z ^ (2 * (n : ℤ) + 2) * z ^ (-2 * (n : ℤ) - 6)) =O[cobounded ℂ]
      (fun z : ℂ ↦ z ^ (-3 : ℤ)) := by
    have hcongr : (fun z : ℂ ↦ z ^ (2 * (n : ℤ) + 2) * z ^ (-2 * (n : ℤ) - 6)) =ᶠ[cobounded ℂ]
        (fun z : ℂ ↦ (1 : ℂ) * z ^ (-4 : ℤ)) := by
      filter_upwards [eventually_ne_zero_cobounded] with z hz0
      rw [one_mul, ← zpow_add₀ hz0]; congr 1; ring
    exact (isBigO_const_mul_zpow_cobounded 1 (by norm_num : (-4 : ℤ) ≤ -3)).congr'
      hcongr.symm (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact ((Asymptotics.isBigO_refl (fun z : ℂ ↦ z ^ (2 * (n : ℤ) + 2)) _).mul
    (assocG_isBigO_cobounded hw hDn)).congr' h1 (Filter.Eventually.of_forall fun _ ↦ rfl)
    |>.trans h2

/-- Full large-`z` $O(z^{-3})$ asymptotic expansion of
`matrixY w r m z * (matrixLambda m z)⁻¹` with explicit `matrixY2Exact w r m`. -/
theorem matrixY_asymptotic_with_Y2 {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) {r : ℤ} {m : ℕ}
    (hm : 1 ≤ m) (hD0 : detD (circleMoment w) r (2 * m) ≠ 0)
    (hD1 : detD (circleMoment w) r (2 * m - 1) ≠ 0)
    (hD2 : detD (circleMoment w) r (2 * m - 2) ≠ 0)
    (hDr2 : detD (circleMoment w) (r - 2) (2 * m - 1) ≠ 0) :
    ∀ i j : Fin 3,
      (fun z : ℂ ↦ (matrixY w r m z * (matrixLambda m z)⁻¹ -
        (1 + z⁻¹ • matrixY1Inf + z ^ (-2 : ℤ) • matrixY2Exact w r m)) i j)
        =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-3 : ℤ)) := by
  let A := matrixA (circleMoment w) r m
  let Ainv := matrixAInv (circleMoment w) r m
  let Xi2 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => subLeadP (circleMoment w) r (2 * m) 2
    | 0, 1 => subLeadP (circleMoment w) r (2 * m) 3
    | 0, 2 => hCoeff (circleMoment w) r (2 * m)
    | 1, 0 => subLeadP (circleMoment w) r (2 * m - 1) 1
    | 1, 1 => subLeadP (circleMoment w) r (2 * m - 1) 2
    | 1, 2 => hCoeff (circleMoment w) r (2 * m - 1)
    | 2, 0 => 1
    | 2, 1 => subLeadP (circleMoment w) r (2 * m - 2) 1
    | 2, 2 => hCoeff (circleMoment w) r (2 * m - 2)
  have hg := gCoeff_two_mul_sub_two_ne_zero hm hDr2 hD2
  have hY2 : matrixY2Exact w r m = Ainv * Xi2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [matrixY2Exact_apply, Ainv, matrixAInv_apply, Xi2, Matrix.mul_apply,
        Fin.sum_univ_three, Matrix.of_apply] <;> ring
  have hP0_deg : (polyP (circleMoment w) r (2 * m)).natDegree ≤ 2 * m := polyP_natDegree_le _ _ _
  have hP1_deg : (polyP (circleMoment w) r (2 * m - 1)).natDegree ≤ 2 * m :=
    (polyP_natDegree_le _ _ _).trans (by omega)
  have hP2_deg : (polyP (circleMoment w) r (2 * m - 2)).natDegree ≤ 2 * m :=
    (polyP_natDegree_le _ _ _).trans (by omega)
  have hXi_O : ∀ i j : Fin 3,
      (fun z : ℂ ↦ (matrixXi w r m z * (matrixLambda m z)⁻¹ -
        (A + z⁻¹ • (A * matrixY1Inf) + z ^ (-2 : ℤ) • Xi2)) i j)
        =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-3 : ℤ)) := by
    have hc00 : (polyP (circleMoment w) r (2 * m)).coeff (2 * m) = 1 := polyP_coeff_self hD0
    have hc01 : (polyP (circleMoment w) r (2 * m)).coeff (2 * m - 1) =
        subLeadP (circleMoment w) r (2 * m) 1 := (subLeadP_of_le _ _ (by omega)).symm
    have hc02 : (polyP (circleMoment w) r (2 * m)).coeff (2 * m - 2) =
        subLeadP (circleMoment w) r (2 * m) 2 := (subLeadP_of_le _ _ (by omega)).symm
    have hc10 : (polyP (circleMoment w) r (2 * m - 1)).coeff (2 * m) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt ((polyP_natDegree_le _ _ _).trans_lt (by omega))
    have hc11 : (polyP (circleMoment w) r (2 * m - 1)).coeff (2 * m - 1) = 1 := polyP_coeff_self hD1
    have hc12 : (polyP (circleMoment w) r (2 * m - 1)).coeff (2 * m - 2) =
        subLeadP (circleMoment w) r (2 * m - 1) 1 := by
      rw [subLeadP_of_le _ _ (by omega), show 2 * m - 1 - 1 = 2 * m - 2 by omega]
    have hc20 : (polyP (circleMoment w) r (2 * m - 2)).coeff (2 * m) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt ((polyP_natDegree_le _ _ _).trans_lt (by omega))
    have hc21 : (polyP (circleMoment w) r (2 * m - 2)).coeff (2 * m - 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt ((polyP_natDegree_le _ _ _).trans_lt (by omega))
    have hc22 : (polyP (circleMoment w) r (2 * m - 2)).coeff (2 * m - 2) = 1 := polyP_coeff_self hD2
    have hq0 : (if 2 ≤ m then (polyP (circleMoment w) r (2 * m)).coeff (2 * m - 3) else 0) =
        subLeadP (circleMoment w) r (2 * m) 3 := by
      split_ifs with hm2
      · rw [subLeadP_of_le _ _ (by omega)]
      · rw [subLeadP_of_gt _ _ (by omega)]
    have hq1 : (if 2 ≤ m then (polyP (circleMoment w) r (2 * m - 1)).coeff (2 * m - 3) else 0) =
        subLeadP (circleMoment w) r (2 * m - 1) 2 := by
      split_ifs with hm2
      · rw [subLeadP_of_le _ _ (by omega), show 2 * m - 1 - 2 = 2 * m - 3 by omega]
      · rw [subLeadP_of_gt _ _ (by omega)]
    have hq2 : (if 2 ≤ m then (polyP (circleMoment w) r (2 * m - 2)).coeff (2 * m - 3) else 0) =
        subLeadP (circleMoment w) r (2 * m - 2) 1 := by
      split_ifs with hm2
      · rw [subLeadP_of_le _ _ (by omega), show 2 * m - 2 - 1 = 2 * m - 3 by omega]
      · rw [subLeadP_of_gt _ _ (by omega)]
    have hsub : ∀ f g : ℂ → ℂ, f =ᶠ[cobounded ℂ] g →
        g =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-3 : ℤ)) →
        f =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-3 : ℤ)) := fun f g hfg hgO ↦
      hgO.congr' hfg.symm (Filter.Eventually.of_forall fun _ ↦ rfl)
    intro i j; fin_cases i <;> fin_cases j
    · refine hsub _ _ ?_ (by simpa [hc00, hc01, hc02] using isBigO_zpow_poly_cobounded hm hP0_deg)
      filter_upwards [eventually_ne_zero_cobounded] with z hz0
      simp [A, matrixLambda_inv m hz0, Matrix.mul_apply, Fin.sum_univ_three, Xi2]; ring
    · refine hsub _ _ ?_ (by simpa [hc01, hq0] using isBigO_zpow_oddPartQuot_cobounded hm hP0_deg)
      filter_upwards [eventually_ne_zero_cobounded] with z hz0
      simp [A, matrixLambda_inv m hz0, Matrix.mul_apply, Fin.sum_univ_three, Xi2]; ring
    · refine hsub _ _ ?_ (isBigO_zpow_mul_assocG_cobounded hw (2 * m) hD0)
      filter_upwards [eventually_ne_zero_cobounded] with z hz0
      have h2 : ∀ h, (⟨2, h⟩ : Fin 3) = 2 := fun _ ↦ rfl
      have hz4 : z ^ 4 * z ^ (4 * (m : ℤ) - 2) = z ^ (2 * (2 * (m : ℤ)) + 2) := by
        rw [← zpow_natCast z 4, ← zpow_add₀ hz0]; congr 1; ring
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Fin.sum_univ_three, Fin.isValue, h2, matrixXi_apply, matrixLambda_inv m hz0,
        Matrix.of_apply, A, matrixA_apply, matrixY1Inf_apply, Xi2, smul_eq_mul, mul_zero,
        add_zero, zero_add, one_mul, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
      rw [mul_right_comm (z ^ 4) _ (z ^ (4 * (m : ℤ) - 2)), hz4]; ring
    · refine hsub _ _ ?_ (by simpa [hc10, hc11, hc12] using isBigO_zpow_poly_cobounded hm hP1_deg)
      filter_upwards [eventually_ne_zero_cobounded] with z hz0
      simp [A, matrixLambda_inv m hz0, Matrix.mul_apply, Fin.sum_univ_three, Xi2]; ring
    · refine hsub _ _ ?_ (by simpa [hc11, hq1] using isBigO_zpow_oddPartQuot_cobounded hm hP1_deg)
      filter_upwards [eventually_ne_zero_cobounded] with z hz0
      simp [A, matrixLambda_inv m hz0, Matrix.mul_apply, Fin.sum_univ_three, Xi2]; ring
    · refine hsub _ _ ?_ (isBigO_zpow_mul_assocG_cobounded hw (2 * m - 1) hD1)
      filter_upwards [eventually_ne_zero_cobounded] with z hz0
      have h2 : ∀ h, (⟨2, h⟩ : Fin 3) = 2 := fun _ ↦ rfl
      have hz2 : z ^ 2 * z ^ (4 * (m : ℤ) - 2) = z ^ (2 * ((2 * m - 1 : ℕ) : ℤ) + 2) := by
        rw [← zpow_natCast z 2, ← zpow_add₀ hz0]; congr 1; omega
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Fin.sum_univ_three, Fin.isValue, h2, matrixXi_apply, matrixLambda_inv m hz0,
        Matrix.of_apply, A, matrixA_apply, matrixY1Inf_apply, Xi2, smul_eq_mul, mul_zero,
        zero_mul, add_zero, zero_add, one_mul, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
      rw [mul_right_comm (z ^ 2) _ (z ^ (4 * (m : ℤ) - 2)), hz2]; ring
    · refine hsub _ _ ?_ (by simpa [hc20, hc21, hc22] using isBigO_zpow_poly_cobounded hm hP2_deg)
      filter_upwards [eventually_ne_zero_cobounded] with z hz0
      simp [A, matrixLambda_inv m hz0, Matrix.mul_apply, Fin.sum_univ_three, Xi2]; ring
    · refine hsub _ _ ?_ (by simpa [hc21, hq2] using isBigO_zpow_oddPartQuot_cobounded hm hP2_deg)
      filter_upwards [eventually_ne_zero_cobounded] with z hz0
      simp [A, matrixLambda_inv m hz0, Matrix.mul_apply, Fin.sum_univ_three, Xi2]; ring
    · refine hsub _ _ ?_ (isBigO_zpow_mul_assocG_cobounded hw (2 * m - 2) hD2)
      filter_upwards [eventually_ne_zero_cobounded] with z hz0
      have h2 : ∀ h, (⟨2, h⟩ : Fin 3) = 2 := fun _ ↦ rfl
      have hz0' : z ^ (4 * (m : ℤ) - 2) = z ^ (2 * ((2 * m - 2 : ℕ) : ℤ) + 2) := by
        congr 1; omega
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Fin.sum_univ_three, Fin.isValue, h2, matrixXi_apply, matrixLambda_inv m hz0,
        Matrix.of_apply, A, matrixA_apply, matrixY1Inf_apply, Xi2, smul_eq_mul, mul_zero,
        zero_mul, add_zero, zero_add, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
      rw [hz0']; ring
  intro i j
  have hmul : ∀ z : ℂ, (matrixY w r m z * (matrixLambda m z)⁻¹ -
      (1 + z⁻¹ • matrixY1Inf + z ^ (-2 : ℤ) • matrixY2Exact w r m)) i j =
      ∑ k : Fin 3, Ainv i k *
        (matrixXi w r m z * (matrixLambda m z)⁻¹ -
          (A + z⁻¹ • (A * matrixY1Inf) + z ^ (-2 : ℤ) • Xi2)) k j := fun z ↦ by
    have hfactor : matrixY w r m z * (matrixLambda m z)⁻¹ -
        (1 + z⁻¹ • matrixY1Inf + z ^ (-2 : ℤ) • matrixY2Exact w r m) =
        Ainv * (matrixXi w r m z * (matrixLambda m z)⁻¹ -
          (A + z⁻¹ • (A * matrixY1Inf) + z ^ (-2 : ℤ) • Xi2)) := by
      have hY : matrixY w r m z = Ainv * matrixXi w r m z := by rw [matrixY_def, matrixA_inv_eq hg]
      have hI : (1 : Matrix (Fin 3) (Fin 3) ℂ) = Ainv * A := (matrixAInv_mul_matrixA_eq_one hg).symm
      rw [hY, hY2, mul_sub, Matrix.mul_assoc, mul_add, mul_add, ← hI,
        Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc Ainv A, ← hI, Matrix.one_mul]
    rw [hfactor, Matrix.mul_apply]
  simp_rw [hmul]
  exact isBigO_sum_cobounded Finset.univ fun k _ ↦ (hXi_O k j).const_mul_left (Ainv i k)

end MatrixAAndY2

/-! ### Forward Verification of Theorem 3 (`matrixY_isYRHPSolution`) -/

section ForwardTheorem

private noncomputable def matrixXiExt (w : ℂ → ℂ) (r : ℤ) (m : ℕ) (G : ℕ → ℂ → ℂ) (z : ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => (polyP (circleMoment w) r (2 * m)).eval z
    | 0, 1 => (oddPartQuot (polyP (circleMoment w) r (2 * m))).eval z
    | 0, 2 => z ^ 4 * G (2 * m) z
    | 1, 0 => (polyP (circleMoment w) r (2 * m - 1)).eval z
    | 1, 1 => (oddPartQuot (polyP (circleMoment w) r (2 * m - 1))).eval z
    | 1, 2 => z ^ 2 * G (2 * m - 1) z
    | 2, 0 => (polyP (circleMoment w) r (2 * m - 2)).eval z
    | 2, 1 => (oddPartQuot (polyP (circleMoment w) r (2 * m - 2))).eval z
    | 2, 2 => G (2 * m - 2) z

private lemma continuousOn_matrixXiExt {w : ℂ → ℂ} {r : ℤ} {m : ℕ} {G : ℕ → ℂ → ℂ}
    {s : Set ℂ} (hG0 : ContinuousOn (G (2 * m)) s) (hG1 : ContinuousOn (G (2 * m - 1)) s)
    (hG2 : ContinuousOn (G (2 * m - 2)) s) (i j : Fin 3) :
    ContinuousOn (fun z ↦ matrixXiExt w r m G z i j) s := by
  fin_cases i <;> fin_cases j <;> simp only [matrixXiExt, Matrix.of_apply]
  · exact (polyP (circleMoment w) r (2 * m)).differentiable.continuous.continuousOn
  · exact (oddPartQuot (polyP (circleMoment w) r (2 * m))).differentiable.continuous.continuousOn
  · exact (continuous_pow 4).continuousOn.mul hG0
  · exact (polyP (circleMoment w) r (2 * m - 1)).differentiable.continuous.continuousOn
  · exact
      (oddPartQuot (polyP (circleMoment w) r (2 * m - 1))).differentiable.continuous.continuousOn
  · exact (continuous_pow 2).continuousOn.mul hG1
  · exact (polyP (circleMoment w) r (2 * m - 2)).differentiable.continuous.continuousOn
  · exact
      (oddPartQuot (polyP (circleMoment w) r (2 * m - 2))).differentiable.continuous.continuousOn
  · exact hG2

private lemma eqOn_matrixXiExt {w : ℂ → ℂ} {r : ℤ} {m : ℕ} {G : ℕ → ℂ → ℂ} {s : Set ℂ}
    (hG0 : Set.EqOn (G (2 * m)) (assocG w r (2 * m)) s)
    (hG1 : Set.EqOn (G (2 * m - 1)) (assocG w r (2 * m - 1)) s)
    (hG2 : Set.EqOn (G (2 * m - 2)) (assocG w r (2 * m - 2)) s) {z : ℂ} (hz : z ∈ s) :
    matrixXiExt w r m G z = matrixXi w r m z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [matrixXiExt, matrixXi_apply, Matrix.of_apply]
  · rw [hG0 hz]
  · rw [hG1 hz]
  · rw [hG2 hz]

private lemma matrixXiPlus_eq_matrixXiMinus_mul_jump {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α)
    (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    {r : ℤ} {m : ℕ} (hm : 1 ≤ m) {η : ℂ} (hη : η ∈ sphere (0 : ℂ) 1) :
    matrixXiExt w r m (assocGPlus w r) η =
      matrixXiExt w r m (assocGMinus w r) η * jumpMatrixY w m r η := by
  have hη0 : η ≠ 0 := by
    rw [mem_sphere_zero_iff_norm] at hη
    exact norm_pos_iff.mp (by rw [hη]; exact zero_lt_one)
  have hrow : ∀ (k d0 : ℕ), 2 * (k : ℤ) - (d0 : ℤ) = 4 * (m : ℤ) - 4 →
      η ^ d0 * assocGPlus w r k η =
        (polyP (circleMoment w) r k).eval η * jumpJ1 w m r η +
          (oddPartQuot (polyP (circleMoment w) r k)).eval η * jumpJ2 w m r η +
          η ^ d0 * assocGMinus w r k η := by
    intro k d0 hk
    have hG := assocGPlus_sub_assocGMinus hα hα1 hwH r k hη
    have hD := oddPartQuot_eval_eq_sub_div (polyP (circleMoment w) r k) hη0
    have hexp1 : η ^ d0 * η ^ (-2 * (k : ℤ) - r) = η ^ (-4 * (m : ℤ) - r + 4) := by
      rw [← zpow_natCast η d0, ← zpow_add₀ hη0]; congr 1; omega
    have hexp2 : η ^ (-4 * (m : ℤ) - r + 5) * η⁻¹ = η ^ (-4 * (m : ℤ) - r + 4) := by
      rw [← zpow_neg_one, ← zpow_add₀ hη0]; congr 1; ring
    have hpowr : (-1 : ℂ) ^ (r + 1) = -((-1 : ℂ) ^ r) := by
      rw [zpow_add₀ (by norm_num), zpow_one]; ring
    have hdiff : η ^ d0 * (assocGPlus w r k η - assocGMinus w r k η) =
        (polyP (circleMoment w) r k).eval η * jumpJ1 w m r η +
          (oddPartQuot (polyP (circleMoment w) r k)).eval η * jumpJ2 w m r η := by
      rw [hG, hD, jumpJ1_def, jumpJ2_def, ← mul_assoc (η ^ d0), hexp1,
        show ((polyP (circleMoment w) r k).eval η - (polyP (circleMoment w) r k).eval (-η)) /
          (2 * η) * (2 * (-1 : ℂ) ^ (r + 1) * η ^ (-4 * (m : ℤ) - r + 5) * w (-η)) =
          ((polyP (circleMoment w) r k).eval η - (polyP (circleMoment w) r k).eval (-η)) *
            (-1 : ℂ) ^ (r + 1) * (η ^ (-4 * (m : ℤ) - r + 5) * η⁻¹) * w (-η) by
          field_simp [hη0], hexp2, hpowr]; ring
    linear_combination hdiff
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [matrixXiExt, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      jumpMatrixY_apply]
  · ring
  · ring
  · have h := hrow (2 * m) 4 (by omega); linear_combination h
  · ring
  · ring
  · have h := hrow (2 * m - 1) 2 (by omega); linear_combination h
  · ring
  · ring
  · simpa using hrow (2 * m - 2) 0 (by omega)

/-- **RH-Y1**: Holomorphicity of `matrixY w r m` on `(Metric.sphere 0 1)ᶜ`. -/
theorem matrixY_differentiableOn {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) {r : ℤ} {m : ℕ}
    (hD0 : detD (circleMoment w) r (2 * m) ≠ 0)
    (hD1 : detD (circleMoment w) r (2 * m - 1) ≠ 0)
    (hD2 : detD (circleMoment w) r (2 * m - 2) ≠ 0) :
    ∀ i j : Fin 3,
      DifferentiableOn ℂ (fun z ↦ matrixY w r m z i j) (sphere (0 : ℂ) 1)ᶜ := by
  have hXi : ∀ i j : Fin 3,
      DifferentiableOn ℂ (fun z ↦ matrixXi w r m z i j) (sphere (0 : ℂ) 1)ᶜ := by
    intro i j; fin_cases i <;> fin_cases j <;> simp only [matrixXi_apply]
    · exact (polyP (circleMoment w) r (2 * m)).differentiableOn
    · exact (oddPartQuot (polyP (circleMoment w) r (2 * m))).differentiableOn
    · exact ((differentiable_pow 4).differentiableOn).mul (differentiableOn_assocG hw hD0)
    · exact (polyP (circleMoment w) r (2 * m - 1)).differentiableOn
    · exact (oddPartQuot (polyP (circleMoment w) r (2 * m - 1))).differentiableOn
    · exact ((differentiable_pow 2).differentiableOn).mul (differentiableOn_assocG hw hD1)
    · exact (polyP (circleMoment w) r (2 * m - 2)).differentiableOn
    · exact (oddPartQuot (polyP (circleMoment w) r (2 * m - 2))).differentiableOn
    · exact differentiableOn_assocG hw hD2
  intro i j
  have hfun : (fun z ↦ matrixY w r m z i j) =
      fun z ↦ ∑ k : Fin 3, (matrixA (circleMoment w) r m)⁻¹ i k * matrixXi w r m z k j := by
    ext z; simp [matrixY_def, Matrix.mul_apply]
  rw [hfun]
  exact DifferentiableOn.fun_sum fun k _ ↦ (differentiableOn_const _).mul (hXi k j)

/-- Theorem 3: when the four moment determinants `detD ... (2 * m)`,
`detD ... (2 * m - 1)`, `detD ... (2 * m - 2)`, and `detD ... (r - 2) (2 * m - 1)` are nonzero
for an `α`-Hölder weight `w` with `α ∈ (0, 1)` and `1 ≤ m`, `matrixY w r m` satisfies
`IsYRHPSolution w m r`. -/
theorem matrixY_isYRHPSolution {w : ℂ → ℂ} {r : ℤ} {m : ℕ} (hm : 1 ≤ m) {α H : ℝ} (hα : 0 < α)
    (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (hD0 : detD (circleMoment w) r (2 * m) ≠ 0)
    (hD1 : detD (circleMoment w) r (2 * m - 1) ≠ 0)
    (hD2 : detD (circleMoment w) r (2 * m - 2) ≠ 0)
    (hDr2 : detD (circleMoment w) (r - 2) (2 * m - 1) ≠ 0) :
    IsYRHPSolution w m r (matrixY w r m) := by
  have hw := circleIntegrable_of_holder hα hwH
  rw [IsYRHPSolution_def]
  refine ⟨hm, matrixY_differentiableOn hw hD0 hD1 hD2, ?_, matrixY2Exact w r m,
    matrixY2Exact_20_ne_zero hm hDr2 hD2, matrixY_asymptotic_with_Y2 hw hm hD0 hD1 hD2 hDr2⟩
  let Ainv := (matrixA (circleMoment w) r m)⁻¹
  have hcont_mul : ∀ {s : Set ℂ} {M : ℂ → Matrix (Fin 3) (Fin 3) ℂ},
      (∀ i j : Fin 3, ContinuousOn (fun z ↦ M z i j) s) →
      ContinuousOn (fun z ↦ Ainv * M z) s := fun {s M} hM ↦ by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    simp_rw [Matrix.mul_apply]
    exact continuousOn_finsetSum Finset.univ fun k _ ↦ continuousOn_const.mul (hM k j)
  refine ⟨fun z ↦ Ainv * matrixXiExt w r m (assocGPlus w r) z,
    fun z ↦ Ainv * matrixXiExt w r m (assocGMinus w r) z, ?_, ?_, ?_, ?_, ?_⟩
  · exact hcont_mul (continuousOn_matrixXiExt (continuousOn_assocGPlus hα hα1 hwH r (2 * m))
      (continuousOn_assocGPlus hα hα1 hwH r (2 * m - 1))
      (continuousOn_assocGPlus hα hα1 hwH r (2 * m - 2)))
  · intro z hz; dsimp only
    rw [matrixY_def, eqOn_matrixXiExt (eqOn_assocGPlus hα hwH hD0)
      (eqOn_assocGPlus hα hwH hD1) (eqOn_assocGPlus hα hwH hD2) hz]
  · exact hcont_mul (continuousOn_matrixXiExt (continuousOn_assocGMinus hα hα1 hwH r (2 * m))
      (continuousOn_assocGMinus hα hα1 hwH r (2 * m - 1))
      (continuousOn_assocGMinus hα hα1 hwH r (2 * m - 2)))
  · intro z hz; dsimp only
    rw [matrixY_def, eqOn_matrixXiExt (eqOn_assocGMinus hα hwH hD0)
      (eqOn_assocGMinus hα hwH hD1) (eqOn_assocGMinus hα hwH hD2) hz]
  · intro η hη
    rw [Matrix.mul_assoc, ← matrixXiPlus_eq_matrixXiMinus_mul_jump hα hα1 hwH hm hη]

end ForwardTheorem

end Papers.arxiv_2607_00231
