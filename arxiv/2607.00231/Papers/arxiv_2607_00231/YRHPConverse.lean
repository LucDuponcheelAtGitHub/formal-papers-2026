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

public import Papers.arxiv_2607_00231.YRHPOriginAndErratum1
public import Papers.arxiv_2607_00231.YRHPUniqueness

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Converse $2j-k$ Riemann--Hilbert Characterization

Sharp repaired converse Theorem 4
(`matrixY_converse_of_isYRHPSolution`), together with re-exports of the uniqueness, column-symmetry,
large-$z$ orthogonality, forward origin-nondegeneracy, and Erratum 1 counterexample results
(`YRHPUniqueness` and `YRHPOriginAndErratum1`), following Gharakhloo and Witte
(`arXiv:2607.00231v1`). All results are proved under standard Lean axioms.

## Main declarations

* `matrixY_converse_of_isYRHPSolution`: sharp repaired Theorem 4
  under the origin nondegeneracy hypotheses $Y_{33}(0) \neq 0$ and
  $Y_{23}(0) (Y_{33}''(0)/2) - (Y_{23}''(0)/2) Y_{33}(0) \neq 0$.

## Source correspondence

* Section 1 Theorem 4, Section 6.2 lines 2700--3056.

## Formalization notes

* Section 1 Theorem 4 and Section 6.2: the printed statement omits the origin nondegeneracy
  hypotheses $Y_{33}(0) \neq 0$ and $Y_{23}(0) (Y_{33}''(0)/2) -
  (Y_{23}''(0)/2) Y_{33}(0) \neq 0$; `thmYConverse_counterexample` exhibits a smooth
  strictly nonvanishing counterexample to the unguarded statement, while
  `matrixY_origin_nondegeneracy` and `matrixY_converse_of_isYRHPSolution` verify and prove
  the sharp repaired equivalence.
-/

public section

namespace Papers.arxiv_2607_00231

open Asymptotics Bornology Filter MeasureTheory Metric Set Topology

/-! ### Shared Asymptotic, Continuity, Gluing, and Origin-Derivative Helpers -/

section Helpers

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

private lemma isBigO_zpow_cobounded {a b : ℤ} (hab : a ≤ b) :
    (fun z : ℂ ↦ z ^ a) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ b) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
  filter_upwards [eventually_norm_gt_cobounded 1] with z hz
  rw [one_mul, norm_zpow, norm_zpow]
  exact zpow_le_zpow_right₀ hz.le hab

private lemma isBigO_const_mul_zpow_cobounded (c : ℂ) {a b : ℤ} (hab : a ≤ b) :
    (fun z : ℂ ↦ c * z ^ a) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ b) :=
  (isBigO_zpow_cobounded hab).const_mul_left c

private lemma isBigO_mul_zpow_right {f : ℂ → ℂ} {a b c : ℤ} (hab : a + b ≤ c)
    (hf : f =O[cobounded ℂ] (fun z : ℂ ↦ z ^ a)) :
    (fun z : ℂ ↦ f z * z ^ b) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ c) := by
  refine (hf.mul (Asymptotics.isBigO_refl (fun z : ℂ ↦ z ^ b) _)).trans ?_
  have h1 : (fun z : ℂ ↦ z ^ a * z ^ b) =ᶠ[cobounded ℂ] (fun z : ℂ ↦ z ^ (a + b)) := by
    filter_upwards [eventually_ne_zero_cobounded] with z hz0
    rw [← zpow_add₀ hz0]
  exact (isBigO_zpow_cobounded hab).congr' h1.symm (Eventually.of_forall fun _ ↦ rfl)

private lemma continuousOn_of_holder_sphere' {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α)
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

private lemma circleIntegrable_of_holder_sphere' {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α) :
    CircleIntegrable w 0 1 :=
  (continuousOn_of_holder_sphere' hα hwH).circleIntegrable (by norm_num)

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

private lemma entry_entire_of_eqOn_sphere {f fp fm : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (sphere (0 : ℂ) 1)ᶜ)
    (hfp_c : ContinuousOn fp (closedBall (0 : ℂ) 1)) (hfp_e : EqOn fp f (ball (0 : ℂ) 1))
    (hfm_c : ContinuousOn fm (ball (0 : ℂ) 1)ᶜ) (hfm_e : EqOn fm f (closedBall (0 : ℂ) 1)ᶜ)
    (hjump : EqOn fp fm (sphere (0 : ℂ) 1)) :
    let E : ℂ → ℂ := fun z ↦ if ‖z‖ ≤ 1 then fp z else fm z
    Differentiable ℂ E ∧ EqOn E f (sphere (0 : ℂ) 1)ᶜ ∧
      EqOn E fp (closedBall (0 : ℂ) 1) ∧ EqOn E fm (ball (0 : ℂ) 1)ᶜ := by
  intro E
  obtain ⟨hE_diff, hE_off⟩ := Complex.differentiable_piecewise_sphere hf hfp_c hfp_e hfm_c
    hfm_e hjump
  refine ⟨hE_diff, hE_off, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · dsimp only [E]; exact ite_eq_left_iff.mpr fun h ↦ absurd (mem_closedBall_zero_iff.mp hz) h
  · rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
    dsimp only [E]
    rcases eq_or_lt_of_le hz with h1 | hgt
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1.ge h]
      exact hjump (mem_sphere_zero_iff_norm.mpr h1.symm)
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)

end Helpers

/-! ### Repaired Converse Theorem 4 -/

section ConverseTheorem

private lemma isBigO_poly_eval_zpow_cobounded (p : Polynomial ℂ) {n : ℕ} {d : ℤ}
    (hp : p.natDegree ≤ n) (hd : (n : ℤ) ≤ d) :
    (fun z : ℂ ↦ p.eval z) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ d) := by
  have heq : (fun z : ℂ ↦ p.eval z) =
      ∑ k ∈ Finset.range (p.natDegree + 1), fun z : ℂ ↦ p.coeff k * z ^ (k : ℤ) := by
    ext z; simp [Polynomial.eval_eq_sum_range]
  rw [heq]
  refine Asymptotics.IsBigO.sum fun k hk ↦ ?_
  have := Finset.mem_range.mp hk
  exact isBigO_const_mul_zpow_cobounded (p.coeff k) (by omega)

private lemma tendsto_zpow_neg_natDegree_mul_poly_eval (p : Polynomial ℂ) :
    Tendsto (fun z : ℂ ↦ z ^ (-(p.natDegree : ℤ)) * p.eval z)
      (cobounded ℂ) (nhds p.leadingCoeff) := by
  have hsum : (fun z : ℂ ↦ ∑ k ∈ Finset.range p.natDegree,
      p.coeff k * z ^ ((k : ℤ) - (p.natDegree : ℤ))) =O[cobounded ℂ]
      (fun z : ℂ ↦ z ^ (-1 : ℤ)) := by
    have heq : (fun z : ℂ ↦ ∑ k ∈ Finset.range p.natDegree,
        p.coeff k * z ^ ((k : ℤ) - (p.natDegree : ℤ))) =
        ∑ k ∈ Finset.range p.natDegree, fun z : ℂ ↦
          p.coeff k * z ^ ((k : ℤ) - (p.natDegree : ℤ)) := by
      ext z; simp
    rw [heq]
    exact Asymptotics.IsBigO.sum fun k hk ↦
      isBigO_const_mul_zpow_cobounded (p.coeff k) (by have := Finset.mem_range.mp hk; omega)
  have h0 : Tendsto (fun z : ℂ ↦ p.leadingCoeff + ∑ k ∈ Finset.range p.natDegree,
      p.coeff k * z ^ ((k : ℤ) - (p.natDegree : ℤ))) (cobounded ℂ) (nhds p.leadingCoeff) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_zero_of_isBigO_zpow (by norm_num) hsum)
  refine h0.congr' ?_
  filter_upwards [eventually_ne_zero_cobounded] with z hz0
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree,
    mul_add, Finset.mul_sum]
  have hlead : z ^ (-(p.natDegree : ℤ)) * (p.leadingCoeff * z ^ p.natDegree) = p.leadingCoeff := by
    rw [mul_left_comm, ← zpow_natCast z p.natDegree, ← zpow_add₀ hz0, neg_add_cancel, zpow_zero,
      mul_one]
  rw [hlead, add_comm]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_left_comm, ← zpow_natCast z k, ← zpow_add₀ hz0, sub_eq_add_neg, add_comm]

private lemma poly_eq_zero_of_eq_zero_compl_sphere {p : Polynomial ℂ}
    (hp : ∀ z ∉ sphere (0 : ℂ) 1, p.eval z = 0) : p = 0 := by
  by_contra hn0
  have hlim := tendsto_zpow_neg_natDegree_mul_poly_eval p
  have hlim0 : Tendsto (fun z : ℂ ↦ z ^ (-(p.natDegree : ℤ)) * p.eval z)
      (cobounded ℂ) (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_notMem_sphere_cobounded] with z hz
    rw [hp z hz, mul_zero]
  exact (Polynomial.leadingCoeff_ne_zero.mpr hn0) (tendsto_nhds_unique hlim hlim0)

private lemma coeff_eq_zero_of_poly_isBigO_zpow {p : Polynomial ℂ} {d : ℤ}
    (hp : (fun z : ℂ ↦ p.eval z) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ d)) :
    ∀ k : ℕ, d < (k : ℤ) → p.coeff k = 0 := by
  by_cases hp0 : p = 0
  · subst hp0; intro k _; simp
  have hdeg : (p.natDegree : ℤ) ≤ d := by
    by_contra hgt
    have hO : (fun z : ℂ ↦ z ^ (-(p.natDegree : ℤ)) * p.eval z) =O[cobounded ℂ]
        (fun z : ℂ ↦ z ^ (d - (p.natDegree : ℤ))) := by
      have h1 := (Asymptotics.isBigO_refl (fun z : ℂ ↦ z ^ (-(p.natDegree : ℤ))) _).mul hp
      refine h1.trans ?_
      have heq : (fun z : ℂ ↦ z ^ (-(p.natDegree : ℤ)) * z ^ d) =ᶠ[cobounded ℂ]
          (fun z : ℂ ↦ z ^ (d - (p.natDegree : ℤ))) := by
        filter_upwards [eventually_ne_zero_cobounded] with z hz0
        rw [← zpow_add₀ hz0, sub_eq_add_neg, add_comm]
      exact (isBigO_zpow_cobounded le_rfl).congr' heq.symm (Eventually.of_forall fun _ ↦ rfl)
    exact (Polynomial.leadingCoeff_ne_zero.mpr hp0) (tendsto_nhds_unique
      (tendsto_zpow_neg_natDegree_mul_poly_eval p) (tendsto_zero_of_isBigO_zpow (by omega) hO))
  intro k hk
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma oddPartQuot_sub_C_mul (f g : Polynomial ℂ) (c : ℂ) :
    oddPartQuot (f - Polynomial.C c * g) = oddPartQuot f - Polynomial.C c * oddPartQuot g := by
  ext k
  simp only [coeff_oddPartQuot, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  split_ifs <;> ring

private lemma oddPartQuot_isBigO_zpow_neg_two {f : Polynomial ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hf : f.natDegree ≤ 2 * m - 2) :
    (fun z : ℂ ↦ (oddPartQuot f).eval z * z ^ (-2 * (m : ℤ) + 2)) =O[cobounded ℂ]
      (fun z : ℂ ↦ z ^ (-2 : ℤ)) := by
  by_cases hm1 : m = 1
  · subst hm1
    have hq0 : oddPartQuot f = 0 := by
      rw [oddPartQuot_def, show (f.natDegree + 1) / 2 = 0 by omega, Finset.range_zero,
        Finset.sum_empty]
    rw [hq0]; simp only [Polynomial.eval_zero, zero_mul]
    exact Asymptotics.isBigO_zero _ _
  · have hq_deg : (oddPartQuot f).natDegree ≤ 2 * m - 4 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      rw [coeff_oddPartQuot]
      split_ifs with hev
      · rcases eq_or_lt_of_le (by omega : 2 * m - 3 ≤ k) with hk3 | hk2
        · exfalso; rcases hev with ⟨j, hj⟩; omega
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · rfl
    exact isBigO_mul_zpow_right (b := -2 * (m : ℤ) + 2) (by omega)
      (isBigO_poly_eval_zpow_cobounded (oddPartQuot f) hq_deg le_rfl)

private lemma ker_poly_of_detD_eq_zero {w : ℂ → ℂ} {r : ℤ} (hw : CircleIntegrable w 0 1)
    {n : ℕ} (hn : 1 ≤ n) (hDn : detD (circleMoment w) r n = 0) :
    ∃ h : Polynomial ℂ, h ≠ 0 ∧ h.natDegree < n ∧
      ∀ k < n, circleSlantedPairingPQ w r h (Polynomial.X ^ k) = 0 := by
  rw [detD_def] at hDn
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDn
  let h : Polynomial ℂ := ∑ k : Fin n, v k • Polynomial.X ^ (k : ℕ)
  have hcoeff : ∀ j : ℕ, h.coeff j = if hj : j < n then v ⟨j, hj⟩ else 0 := fun j ↦ by
    have hsum : h.coeff j = ∑ k : Fin n, (v k • Polynomial.X ^ (k : ℕ)).coeff j := by
      change Polynomial.lcoeff ℂ j (∑ k : Fin n, v k • Polynomial.X ^ (k : ℕ)) = _
      exact map_sum (Polynomial.lcoeff ℂ j) _ _
    rw [hsum]
    simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hj : j < n
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro k _ hk; simp [show j ≠ (k : ℕ) by intro hkj; exact hk (Fin.ext hkj.symm)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_zero]
      intro k _; simp [show j ≠ (k : ℕ) by have := k.isLt; omega]
  have hne : h ≠ 0 := by
    have hv' : ∃ j : Fin n, v j ≠ 0 := by
      by_contra hnone; apply hv0; ext j; by_contra hne'; exact hnone ⟨j, hne'⟩
    obtain ⟨j, hj⟩ := hv'
    intro h0
    have hcj := congr_arg (fun p : Polynomial ℂ ↦ p.coeff j) h0
    rw [hcoeff j] at hcj
    suffices v j = 0 from hj this
    simpa only [j.isLt, ↓reduceDIte, Fin.eta, Polynomial.coeff_zero] using hcj
  have hdeg : h.natDegree < n := by
    have hle : h.natDegree ≤ n - 1 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
      rw [hcoeff j]; simp [show ¬ j < n by omega]
    omega
  have horth : ∀ k < n, circleSlantedPairingPQ w r h (Polynomial.X ^ k) = 0 := fun k hk ↦ by
    rw [circleSlantedPairingPQ_eq_slantedPairingPQ hw]
    have hsum : slantedPairingPQ (circleMoment w) r h (Polynomial.X ^ k) =
        ∑ j : Fin n, slantedPairingPQ (circleMoment w) r (v j • Polynomial.X ^ (j : ℕ))
          (Polynomial.X ^ k) := by
      let L : Polynomial ℂ →ₗ[ℂ] ℂ :=
        ⟨⟨fun f ↦ slantedPairingPQ (circleMoment w) r f (Polynomial.X ^ k),
          fun f₁ f₂ ↦ slantedPairingPQ_add_left _ _ _ _ _⟩,
          fun c f ↦ slantedPairingPQ_smul_left _ _ _ _ _⟩
      exact map_sum L _ _
    rw [hsum]
    have hmul := congrFun hv ⟨k, hk⟩
    simp only [Matrix.mulVec, dotProduct, momentMatD_apply, Pi.zero_apply] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [slantedPairingPQ_smul_left, slantedPairingPQ_X_pow, mul_comm]
  exact ⟨h, hne, hdeg, horth⟩

private lemma converse_col_structure {w : ℂ → ℂ} {m : ℕ} {r : ℤ}
    {Y Yp Ym : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {Y2 : Matrix (Fin 3) (Fin 3) ℂ}
    (hm : 1 ≤ m) (hCore : IsYRHPSolutionCore w m r Y)
    (hdiff : ∀ i j : Fin 3, DifferentiableOn ℂ (fun z ↦ Y z i j) (sphere (0 : ℂ) 1)ᶜ)
    (hYp_c : ContinuousOn Yp (closedBall (0 : ℂ) 1)) (hYp_e : EqOn Yp Y (ball (0 : ℂ) 1))
    (hYm_c : ContinuousOn Ym (ball (0 : ℂ) 1)ᶜ) (hYm_e : EqOn Ym Y (closedBall (0 : ℂ) 1)ᶜ)
    (hY_jump : ∀ ζ ∈ sphere (0 : ℂ) 1, Yp ζ = Ym ζ * jumpMatrixY w m r ζ)
    (hY_O : ∀ i j : Fin 3,
      (fun z : ℂ ↦ (Y z * (matrixLambda m z)⁻¹ - (1 + z⁻¹ • matrixY1Inf)) i j)
        =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 : ℤ)))
    (hO3 : ∀ i j : Fin 3,
      (fun z : ℂ ↦ (Y z * (matrixLambda m z)⁻¹ - (1 + z⁻¹ • matrixY1Inf +
        z ^ (-2 : ℤ) • Y2)) i j) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-3 : ℤ))) :
    ∃ P : Fin 3 → Polynomial ℂ,
      (P 0).Monic ∧ (P 0).natDegree = 2 * m ∧
      (P 1).Monic ∧ (P 1).natDegree = 2 * m - 1 ∧
      (P 2).natDegree ≤ 2 * m - 2 ∧ (P 2).coeff (2 * m - 2) = Y2 2 0 ∧
      (∀ j : Fin 3, ∀ z ∉ sphere (0 : ℂ) 1, Y z j 0 = (P j).eval z) ∧
      (∀ j : Fin 3, ∀ z ∈ (ball (0 : ℂ) 1)ᶜ, Ym z j 0 = (P j).eval z) ∧
      (∀ j : Fin 3, ∀ z ∉ sphere (0 : ℂ) 1, Y z j 1 = (oddPartQuot (P j)).eval z) ∧
      (∀ j : Fin 3, ∀ z ∈ (ball (0 : ℂ) 1)ᶜ, Ym z j 1 = (oddPartQuot (P j)).eval z) ∧
      (∀ j : Fin 3, j ≠ 2 →
        (fun z : ℂ ↦ Y z j 2) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-4 * (m : ℤ)))) ∧
      (fun z : ℂ ↦ Y z 2 2 - z ^ (-4 * (m : ℤ) + 2)) =O[cobounded ℂ]
        (fun z : ℂ ↦ z ^ (-4 * (m : ℤ))) ∧
      (fun z : ℂ ↦ Y z 2 2) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-4 * (m : ℤ) + 2)) ∧
      (fun z : ℂ ↦ Y z 2 0 * z ^ (-2 * (m : ℤ))) =O[cobounded ℂ]
        (fun z : ℂ ↦ z ^ (-2 : ℤ)) ∧
      (fun z : ℂ ↦ Y z 2 1 * z ^ (-2 * (m : ℤ) + 2)) =O[cobounded ℂ]
        (fun z : ℂ ↦ z ^ (-2 : ℤ)) := by
  have hent_col : ∀ j c : Fin 3, c ≠ 2 →
      let E : ℂ → ℂ := fun z ↦ if ‖z‖ ≤ 1 then Yp z j c else Ym z j c
      Differentiable ℂ E ∧ EqOn E (fun z ↦ Y z j c) (sphere (0 : ℂ) 1)ᶜ ∧
        EqOn E (fun z ↦ Yp z j c) (closedBall (0 : ℂ) 1) ∧
        EqOn E (fun z ↦ Ym z j c) (ball (0 : ℂ) 1)ᶜ := fun j c hc ↦ by
    refine entry_entire_of_eqOn_sphere (hdiff j c)
      (continuousOn_pi.mp (continuousOn_pi.mp hYp_c j) c)
      (fun z hz ↦ congrFun (congrFun (hYp_e hz) j) c)
      (continuousOn_pi.mp (continuousOn_pi.mp hYm_c j) c)
      (fun z hz ↦ congrFun (congrFun (hYm_e hz) j) c)
      fun ζ hζ ↦ ?_
    have hj := congrFun (congrFun (hY_jump ζ hζ) j) c
    fin_cases c
    · simpa [Matrix.mul_apply, Fin.sum_univ_three] using hj
    · simpa [Matrix.mul_apply, Fin.sum_univ_three] using hj
    · exact absurd rfl hc
  have hcol0_poly : ∀ j : Fin 3, ∃ P : Polynomial ℂ, P.natDegree ≤ 2 * m ∧
      (∀ z ∉ sphere (0 : ℂ) 1, Y z j 0 = P.eval z) ∧
      (∀ z ∈ (ball (0 : ℂ) 1)ᶜ, Ym z j 0 = P.eval z) := by
    intro j
    obtain ⟨hE_diff, hE_off, _, hE_m⟩ := hent_col j 0 (by decide)
    let E : ℂ → ℂ := fun z ↦ if ‖z‖ ≤ 1 then Yp z j 0 else Ym z j 0
    have hE_O : E =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (2 * m)) := by
      have hW : (fun z : ℂ ↦ (Y z * (matrixLambda m z)⁻¹) j 0) =O[cobounded ℂ]
          (fun _ : ℂ ↦ (1 : ℂ)) := by
        have h1 : (fun z : ℂ ↦ (1 + z⁻¹ • matrixY1Inf) j 0) =O[cobounded ℂ]
            (fun _ : ℂ ↦ (1 : ℂ)) := by
          rw [Asymptotics.isBigO_iff]; refine ⟨2, ?_⟩
          filter_upwards [eventually_norm_gt_cobounded 1] with z hz
          have hinv : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz.le
          fin_cases j <;> simp [Matrix.add_apply, Matrix.smul_apply]; linarith
        refine ((hY_O j 0).trans (isBigO_zpow_cobounded (by norm_num : (-2 : ℤ) ≤ 0))).add h1
          |>.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
        filter_upwards with z; simp
      have hE_eq : E =ᶠ[cobounded ℂ] (fun z : ℂ ↦ (Y z * (matrixLambda m z)⁻¹) j 0 * z ^ (2 * m)) :=
        by
          filter_upwards [eventually_notMem_sphere_cobounded, eventually_ne_zero_cobounded]
            with z hzs hz0
          have hEz : E z = Y z j 0 := hE_off hzs
          rw [hEz]
          simp only [Matrix.mul_apply, Fin.sum_univ_three, matrixLambda_inv m hz0, Matrix.of_apply,
            mul_zero, add_zero]
          have hp : z ^ (-2 * (m : ℤ)) * z ^ (2 * m) = 1 := by
            rw [← zpow_natCast z (2 * m), ← zpow_add₀ hz0,
              show -2 * (m : ℤ) + ↑(2 * m) = 0 by push_cast; ring, zpow_zero]
          rw [mul_assoc, hp, mul_one]
      exact (hW.mul (Asymptotics.isBigO_refl (fun z : ℂ ↦ z ^ (2 * m)) _)).congr'
        hE_eq.symm (Eventually.of_forall fun z ↦ by simp)
    obtain ⟨P, hPdeg, hPE⟩ := hE_diff.exists_eq_polynomial_eval_of_isBigO_pow hE_O
    exact ⟨P, hPdeg, fun z hz ↦ (hE_off hz).symm.trans (congrFun hPE z),
      fun z hz ↦ (hE_m hz).symm.trans (congrFun hPE z)⟩
  choose P hPdeg hPY hPYm using hcol0_poly
  have hY_col0_exp : ∀ j : Fin 3,
      (fun z : ℂ ↦ (P j).eval z - ((if j = 0 then (1 : ℂ) else 0) * z ^ (2 * (m : ℤ)) +
        matrixY1Inf j 0 * z ^ (2 * (m : ℤ) - 1) + Y2 j 0 * z ^ (2 * (m : ℤ) - 2)))
        =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (2 * (m : ℤ) - 3)) := fun j ↦ by
    have hO := isBigO_mul_zpow_right (b := 2 * (m : ℤ)) (c := 2 * (m : ℤ) - 3)
      (by omega) (hO3 j 0)
    refine hO.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_notMem_sphere_cobounded, eventually_ne_zero_cobounded]
      with z hzs hz0
    rw [← hPY j z hzs]
    have hp0 : z ^ (-2 * (m : ℤ)) * z ^ (2 * (m : ℤ)) = 1 := by
      rw [← zpow_add₀ hz0, show -2 * (m : ℤ) + 2 * (m : ℤ) = 0 by ring, zpow_zero]
    have hp1 : z⁻¹ * z ^ (2 * (m : ℤ)) = z ^ (2 * (m : ℤ) - 1) := by
      rw [← zpow_neg_one, ← zpow_add₀ hz0, show (-1 : ℤ) + 2 * (m : ℤ) = 2 * (m : ℤ) - 1 by ring]
    have hp2 : z ^ (-2 : ℤ) * z ^ (2 * (m : ℤ)) = z ^ (2 * (m : ℤ) - 2) := by
      rw [← zpow_add₀ hz0, show (-2 : ℤ) + 2 * (m : ℤ) = 2 * (m : ℤ) - 2 by ring]
    have hmul : (Y z * (matrixLambda m z)⁻¹) j 0 = Y z j 0 * z ^ (-2 * (m : ℤ)) := by
      simp [Matrix.mul_apply, Fin.sum_univ_three, matrixLambda_inv m hz0]
    have h1 : (1 + z⁻¹ • matrixY1Inf + z ^ (-2 : ℤ) • Y2) j 0 =
        (if j = 0 then (1 : ℂ) else 0) + z⁻¹ * matrixY1Inf j 0 + z ^ (-2 : ℤ) * Y2 j 0 := by
      fin_cases j <;> simp
    rw [Matrix.sub_apply, hmul, h1, sub_mul, add_mul, add_mul, mul_assoc (Y z j 0), hp0, mul_one,
      mul_right_comm z⁻¹ (matrixY1Inf j 0), hp1, mul_right_comm (z ^ (-2 : ℤ)) (Y2 j 0), hp2]
    ring
  have hP0_mon : (P 0).Monic ∧ (P 0).natDegree = 2 * m := by
    have hdiff_O : (fun z : ℂ ↦ (P 0 - Polynomial.X ^ (2 * m)).eval z) =O[cobounded ℂ]
        (fun z : ℂ ↦ z ^ (2 * (m : ℤ) - 2)) := by
      have h1 := (hY_col0_exp 0).trans
        (isBigO_zpow_cobounded (by omega : 2 * (m : ℤ) - 3 ≤ 2 * (m : ℤ) - 2))
      have h2 := isBigO_const_mul_zpow_cobounded (Y2 0 0) (le_rfl : 2 * (m : ℤ) - 2 ≤ _)
      refine (h1.add h2).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [eventually_ne_zero_cobounded] with z hz0
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, one_mul,
        matrixY1Inf_apply, Fin.isValue, zero_ne_one, false_and, ↓reduceIte, zero_mul, add_zero]
      rw [← zpow_natCast z (2 * m)]; push_cast; ring
    have hc : (P 0 - Polynomial.X ^ (2 * m)).coeff (2 * m) = 0 :=
      coeff_eq_zero_of_poly_isBigO_zpow hdiff_O (2 * m) (by omega)
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte, sub_eq_zero] at hc
    exact ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one (2 * m) (hPdeg 0) hc,
      le_antisymm (hPdeg 0) (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; norm_num))⟩
  have hP1_mon : (P 1).Monic ∧ (P 1).natDegree = 2 * m - 1 := by
    have hdiff_O : (fun z : ℂ ↦ (P 1 - Polynomial.X ^ (2 * m - 1)).eval z) =O[cobounded ℂ]
        (fun z : ℂ ↦ z ^ (2 * (m : ℤ) - 2)) := by
      have h1 := (hY_col0_exp 1).trans
        (isBigO_zpow_cobounded (by omega : 2 * (m : ℤ) - 3 ≤ 2 * (m : ℤ) - 2))
      have h2 := isBigO_const_mul_zpow_cobounded (Y2 1 0) (le_rfl : 2 * (m : ℤ) - 2 ≤ _)
      refine (h1.add h2).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [eventually_ne_zero_cobounded] with z hz0
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Fin.isValue,
        one_ne_zero, ↓reduceIte, zero_mul, matrixY1Inf_apply, and_self, one_mul, zero_add]
      rw [← zpow_natCast z (2 * m - 1), show ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 by omega]
      ring
    have hle : (P 1).natDegree ≤ 2 * m - 1 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      fun k hk ↦ by
        have hc := coeff_eq_zero_of_poly_isBigO_zpow hdiff_O k (by omega)
        rwa [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega),
          sub_zero] at hc
    have hc : (P 1).coeff (2 * m - 1) = 1 := by
      have hc0 := coeff_eq_zero_of_poly_isBigO_zpow hdiff_O (2 * m - 1) (by omega)
      simpa only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte, sub_eq_zero] using hc0
    exact ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one (2 * m - 1) hle hc,
      le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; norm_num))⟩
  have hP2_deg : (P 2).natDegree ≤ 2 * m - 2 ∧ (P 2).coeff (2 * m - 2) = Y2 2 0 := by
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    have hO2 : (fun z : ℂ ↦ (P 2).eval z) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (2 * (m : ℤ) - 2)) := by
      have h1 := (hY_col0_exp 2).trans
        (isBigO_zpow_cobounded (by omega : 2 * (m : ℤ) - 3 ≤ 2 * (m : ℤ) - 2))
      have h2 := isBigO_const_mul_zpow_cobounded (Y2 2 0) (le_rfl : 2 * (m : ℤ) - 2 ≤ _)
      refine (h1.add h2).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards with z; simp [matrixY1Inf_apply, h20, h21]
    have hle : (P 2).natDegree ≤ 2 * m - 2 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦
        coeff_eq_zero_of_poly_isBigO_zpow hO2 k (by omega)
    have hdiff_O : (fun z : ℂ ↦ (P 2 - Polynomial.C (Y2 2 0) * Polynomial.X ^ (2 * m - 2)).eval z)
        =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (2 * (m : ℤ) - 3)) := by
      refine (hY_col0_exp 2).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards with z
      have h1_20 : matrixY1Inf 2 0 = 0 := by simp [matrixY1Inf_apply, h21]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, h1_20, zero_add,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, ← zpow_natCast z (2 * m - 2),
        show ((2 * m - 2 : ℕ) : ℤ) = 2 * (m : ℤ) - 2 by omega]
    have hc := coeff_eq_zero_of_poly_isBigO_zpow hdiff_O (2 * m - 2) (by omega)
    have hc' : (P 2).coeff (2 * m - 2) = Y2 2 0 := by
      simpa only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, ↓reduceIte,
        sub_eq_zero] using hc
    exact ⟨hle, hc'⟩
  have hcol1_all : ∀ j : Fin 3,
      (∀ z ∉ sphere (0 : ℂ) 1, Y z j 1 = (oddPartQuot (P j)).eval z) ∧
      (∀ z ∈ (ball (0 : ℂ) 1)ᶜ, Ym z j 1 = (oddPartQuot (P j)).eval z) := by
    intro j
    obtain ⟨hE_diff, hE_off, _, hE_m⟩ := hent_col j 1 (by decide)
    let E : ℂ → ℂ := fun z ↦ if ‖z‖ ≤ 1 then Yp z j 1 else Ym z j 1
    let D : ℂ → ℂ := fun z ↦ E z - (oddPartQuot (P j)).eval z
    have hD_zero : EqOn D 0 (ball (0 : ℂ) 1 \ {0}) := fun z hz ↦ by
      have hzs : z ∉ sphere (0 : ℂ) 1 := ball_subset_compl_sphere hz.1
      rw [Pi.zero_apply]; dsimp only [D]
      have hEz : E z = Y z j 1 := hE_off hzs
      rw [hEz, isYRHPSolutionCore_col_one_eq hCore z hzs hz.2 j,
        hPY j z hzs, hPY j (-z) (by simpa [mem_sphere_zero_iff_norm] using hzs),
        oddPartQuot_eval_eq_sub_div (P j) hz.2, sub_self]
    have hD_lim : Tendsto D (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)),
        self_mem_nhdsWithin] with z hzb hz0
      exact (hD_zero ⟨hzb, hz0⟩).symm
    have hD0 : D 0 = 0 := tendsto_nhds_unique
      ((hE_diff.sub (oddPartQuot (P j)).differentiable).continuous.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds) hD_lim
    have hD_all : ∀ z : ℂ, D z = 0 := fun z ↦
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        ((hE_diff.sub (oddPartQuot (P j)).differentiable).differentiableOn.analyticOnNhd
          isOpen_univ)
        isPreconnected_univ (mem_univ 0) (Filter.eventually_of_mem
          (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) fun w hw ↦ by
            by_cases hw0 : w = 0
            · subst hw0; exact hD0
            · exact hD_zero ⟨hw, hw0⟩) (mem_univ z)
    exact ⟨fun z hzs ↦ (hE_off hzs).symm.trans (sub_eq_zero.mp (hD_all z)),
      fun z hz ↦ (hE_m hz).symm.trans (sub_eq_zero.mp (hD_all z))⟩
  have hYj2_O : ∀ j : Fin 3, j ≠ 2 →
      (fun z : ℂ ↦ Y z j 2) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-4 * (m : ℤ))) := fun j hj ↦ by
    have h1 : (fun z : ℂ ↦ (Y z * (matrixLambda m z)⁻¹) j 2) =O[cobounded ℂ]
        (fun z : ℂ ↦ z ^ (-2 : ℤ)) := by
      have h2 := (hO3 j 2).trans (isBigO_zpow_cobounded (by norm_num : (-3 : ℤ) ≤ -2))
      have h3 := isBigO_const_mul_zpow_cobounded (Y2 j 2) (le_rfl : (-2 : ℤ) ≤ -2)
      refine (h2.add h3).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards with z; fin_cases j <;> simp_all [matrixY1Inf_apply] <;> ring
    refine (isBigO_mul_zpow_right (b := -4 * (m : ℤ) + 2) (c := -4 * (m : ℤ)) (by omega) h1).congr'
      ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ne_zero_cobounded] with z hz0
    have hmul : (Y z * (matrixLambda m z)⁻¹) j 2 = Y z j 2 * z ^ (4 * (m : ℤ) - 2) := by
      simp [Matrix.mul_apply, Fin.sum_univ_three, matrixLambda_inv m hz0]
    have hp : z ^ (4 * (m : ℤ) - 2) * z ^ (-4 * (m : ℤ) + 2) = 1 := by
      rw [← zpow_add₀ hz0, show 4 * (m : ℤ) - 2 + (-4 * (m : ℤ) + 2) = 0 by ring, zpow_zero]
    rw [hmul, mul_assoc, hp, mul_one]
  have hY22_sub_O : (fun z : ℂ ↦ Y z 2 2 - z ^ (-4 * (m : ℤ) + 2)) =O[cobounded ℂ]
      (fun z : ℂ ↦ z ^ (-4 * (m : ℤ))) := by
    have h1 : (fun z : ℂ ↦ (Y z * (matrixLambda m z)⁻¹) 2 2 - 1) =O[cobounded ℂ]
        (fun z : ℂ ↦ z ^ (-2 : ℤ)) := by
      have h2 := (hO3 2 2).trans (isBigO_zpow_cobounded (by norm_num : (-3 : ℤ) ≤ -2))
      have h3 := isBigO_const_mul_zpow_cobounded (Y2 2 2) (le_rfl : (-2 : ℤ) ≤ -2)
      refine (h2.add h3).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards with z; simp [matrixY1Inf_apply]; ring
    refine (isBigO_mul_zpow_right (b := -4 * (m : ℤ) + 2) (c := -4 * (m : ℤ)) (by omega) h1).congr'
      ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ne_zero_cobounded] with z hz0
    have hmul : (Y z * (matrixLambda m z)⁻¹) 2 2 = Y z 2 2 * z ^ (4 * (m : ℤ) - 2) := by
      simp [Matrix.mul_apply, Fin.sum_univ_three, matrixLambda_inv m hz0]
    have hp : z ^ (4 * (m : ℤ) - 2) * z ^ (-4 * (m : ℤ) + 2) = 1 := by
      rw [← zpow_add₀ hz0, show 4 * (m : ℤ) - 2 + (-4 * (m : ℤ) + 2) = 0 by ring, zpow_zero]
    rw [sub_mul, hmul, mul_assoc, hp, mul_one, one_mul]
  have hY22_O : (fun z : ℂ ↦ Y z 2 2) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-4 * (m : ℤ) + 2)) := by
    have h1 := hY22_sub_O.trans (isBigO_zpow_cobounded (by omega : -4 * (m : ℤ) ≤ -4 * (m : ℤ) + 2))
    have h2 := isBigO_const_mul_zpow_cobounded (1 : ℂ) (le_rfl : -4 * (m : ℤ) + 2 ≤ _)
    refine (h1.add h2).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards with z; simp
  have hY20_O : (fun z : ℂ ↦ Y z 2 0 * z ^ (-2 * (m : ℤ))) =O[cobounded ℂ]
      (fun z : ℂ ↦ z ^ (-2 : ℤ)) := by
    refine (hY_O 2 0).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ne_zero_cobounded] with z hz0
    simp [Matrix.mul_apply, Fin.sum_univ_three, matrixLambda_inv m hz0, matrixY1Inf_apply]
  have hY21_O : (fun z : ℂ ↦ Y z 2 1 * z ^ (-2 * (m : ℤ) + 2)) =O[cobounded ℂ]
      (fun z : ℂ ↦ z ^ (-2 : ℤ)) := by
    refine (hY_O 2 1).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ne_zero_cobounded] with z hz0
    simp [Matrix.mul_apply, Fin.sum_univ_three, matrixLambda_inv m hz0, matrixY1Inf_apply]
  exact ⟨P, hP0_mon.1, hP0_mon.2, hP1_mon.1, hP1_mon.2, hP2_deg.1, hP2_deg.2, hPY, hPYm,
    fun j ↦ (hcol1_all j).1, fun j ↦ (hcol1_all j).2, hYj2_O, hY22_sub_O, hY22_O, hY20_O, hY21_O⟩

private lemma converse_detD_sub_two_ne_zero {w : ℂ → ℂ} {m : ℕ} {r : ℤ}
    {Y Yp Ym : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (hw : CircleIntegrable w 0 1) (hm : 1 ≤ m) (hCore : IsYRHPSolutionCore w m r Y)
    (hdiff : ∀ i j : Fin 3, DifferentiableOn ℂ (fun z ↦ Y z i j) (sphere (0 : ℂ) 1)ᶜ)
    (hYp_c : ContinuousOn Yp (closedBall (0 : ℂ) 1)) (hYp_e : EqOn Yp Y (ball (0 : ℂ) 1))
    (hYm_c : ContinuousOn Ym (ball (0 : ℂ) 1)ᶜ) (hYm_e : EqOn Ym Y (closedBall (0 : ℂ) 1)ᶜ)
    (hY_jump : ∀ ζ ∈ sphere (0 : ℂ) 1, Yp ζ = Ym ζ * jumpMatrixY w m r ζ)
    (hY_O : ∀ i j : Fin 3,
      (fun z : ℂ ↦ (Y z * (matrixLambda m z)⁻¹ - (1 + z⁻¹ • matrixY1Inf)) i j)
        =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 : ℤ)))
    {Y2_20 : ℂ} (hY2_20 : Y2_20 ≠ 0) (P2 : Polynomial ℂ) (hP2_c : P2.coeff (2 * m - 2) = Y2_20)
    (hPY2 : ∀ z ∉ sphere (0 : ℂ) 1, Y z 2 0 = P2.eval z)
    (hY22_sub_O : (fun z : ℂ ↦ Y z 2 2 - z ^ (-4 * (m : ℤ) + 2)) =O[cobounded ℂ]
      (fun z : ℂ ↦ z ^ (-4 * (m : ℤ))))
    (hY20_O : (fun z : ℂ ↦ Y z 2 0 * z ^ (-2 * (m : ℤ))) =O[cobounded ℂ]
      (fun z : ℂ ↦ z ^ (-2 : ℤ)))
    (hY21_O : (fun z : ℂ ↦ Y z 2 1 * z ^ (-2 * (m : ℤ) + 2)) =O[cobounded ℂ]
      (fun z : ℂ ↦ z ^ (-2 : ℤ))) :
    detD (circleMoment w) r (2 * m - 2) ≠ 0 := by
  by_cases hm1 : m = 1
  · subst hm1; simp
  · intro hzero
    obtain ⟨h, hne, hdeg, horth⟩ := ker_poly_of_detD_eq_zero hw (by omega) hzero
    obtain ⟨hG_diff, hGp_c, hGp_e, hGm_c, hGm_e, hG_jump, hO_fin⟩ :=
      slantedKernel_cauchy_props hα hα1 hwH h horth
    set γ := -Complex.circleFourierCoeff (fun ζ ↦ ζ ^ (-2 * ((2 * m - 2 : ℕ) : ℤ) - r) *
      (h.eval ζ * w ζ + (-1 : ℂ) ^ r * h.eval (-ζ) * w (-ζ)))
      (-(2 * ((2 * m - 2 : ℕ) : ℤ) + 2))
    let G := Complex.circleCauchyTransform (fun ζ ↦ ζ ^ (-2 * ((2 * m - 2 : ℕ) : ℤ) - r) *
      (h.eval ζ * w ζ + (-1 : ℂ) ^ r * h.eval (-ζ) * w (-ζ)))
    let ε : ℂ := if γ = 0 then 1 else (2 * γ)⁻¹
    let a₂ : ℂ := 1 - ε * γ
    let Ytilde (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j : Fin 3 ↦
      if i = 2 then a₂ * Y z 2 j +
        ε * match j with | 0 => h.eval z | 1 => (oddPartQuot h).eval z | 2 => z ^ 0 * G z
      else Y z i j
    have hOt0 : ∀ j : Fin 3,
        (fun z : ℂ ↦ (Ytilde z * (matrixLambda m z)⁻¹ - (1 + z⁻¹ • matrixY1Inf)) 2 j)
          =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 : ℤ)) := fun j ↦ by
      fin_cases j
      · have h1 := (hY20_O.const_mul_left a₂).add
          ((isBigO_mul_zpow_right (b := -2 * (m : ℤ)) (c := (-2 : ℤ)) (by omega)
            (isBigO_poly_eval_zpow_cobounded h (n := 2 * m - 2) (d := 2 * (m : ℤ) - 2)
              (by omega) (by omega))).const_mul_left ε)
        refine h1.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
        filter_upwards [eventually_ne_zero_cobounded] with z hz0
        simp [Matrix.mul_apply, Fin.sum_univ_three, matrixLambda_inv m hz0, Ytilde,
          matrixY1Inf_apply]; ring
      · have h1 := (hY21_O.const_mul_left a₂).add
          ((oddPartQuot_isBigO_zpow_neg_two hm (by omega : h.natDegree ≤ 2 * m - 2)).const_mul_left
            ε)
        refine h1.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
        filter_upwards [eventually_ne_zero_cobounded] with z hz0
        simp [Matrix.mul_apply, Fin.sum_univ_three, matrixLambda_inv m hz0, Ytilde,
          matrixY1Inf_apply]; ring
      · have hG_O := isBigO_mul_zpow_right (b := 4 * (m : ℤ) - 2) (c := (-2 : ℤ))
          (by omega) hO_fin
        have hY_O' := isBigO_mul_zpow_right (b := 4 * (m : ℤ) - 2) (c := (-2 : ℤ))
          (by omega) hY22_sub_O
        refine ((hY_O'.const_mul_left a₂).add (hG_O.const_mul_left ε)).congr' ?_
          (Eventually.of_forall fun _ ↦ rfl)
        filter_upwards [eventually_ne_zero_cobounded] with z hz0
        have hp : z ^ (-4 * (m : ℤ) + 2) * z ^ (4 * (m : ℤ) - 2) = 1 := by
          rw [← zpow_add₀ hz0, show -4 * (m : ℤ) + 2 + (4 * (m : ℤ) - 2) = 0 by ring, zpow_zero]
        have hpow1 : -(2 * ((2 * m - 2 : ℕ) : ℤ) + 2) = -4 * (m : ℤ) + 2 := by omega
        have hY' : (Y z 2 2 - z ^ (-4 * (m : ℤ) + 2)) * z ^ (4 * (m : ℤ) - 2) =
            Y z 2 2 * z ^ (4 * (m : ℤ) - 2) - 1 := by rw [sub_mul, hp]
        have hG' : (G z - γ * z ^ (-4 * (m : ℤ) + 2)) * z ^ (4 * (m : ℤ) - 2) =
            G z * z ^ (4 * (m : ℤ) - 2) - γ := by rw [sub_mul, mul_assoc, hp, mul_one]
        change _ = (Ytilde z * (matrixLambda m z)⁻¹ - (1 + z⁻¹ • matrixY1Inf)) 2 2
        have hYt22 : (Ytilde z * (matrixLambda m z)⁻¹) 2 2 =
            (a₂ * Y z 2 2 + ε * G z) * z ^ (4 * (m : ℤ) - 2) := by
          simp [Matrix.mul_apply, Fin.sum_univ_three, matrixLambda_inv m hz0, Ytilde]
        have h1_22 : (1 + z⁻¹ • matrixY1Inf : Matrix (Fin 3) (Fin 3) ℂ) 2 2 = 1 := by
          simp [matrixY1Inf_apply]
        rw [hpow1, Matrix.sub_apply, hYt22, h1_22, hY', hG']
        dsimp only [a₂]; ring
    have hYtCore := isYRHPSolutionCore_perturb_row hm hdiff hYp_c hYp_e hYm_c hYm_e hY_jump
      hY_O 2 0 0 a₂ ε h (2 * m - 2) 0 (by omega) hG_diff hGp_c hGp_e hGm_c hGm_e hG_jump
      Ytilde (fun z i j ↦ by
        dsimp only [Ytilde, G, Matrix.of_apply]
        split_ifs with hi
        · fin_cases j
          · dsimp only; ring
          · dsimp only; ring
          · dsimp only; rw [pow_zero, one_mul]; ring
        · rfl) hOt0
    have hEq := isYRHPSolutionCore_unique hCore hYtCore
    let diffP : Polynomial ℂ := (a₂ - 1) • P2 + ε • h
    have hdiffP0 : diffP = 0 := poly_eq_zero_of_eq_zero_compl_sphere fun z hz ↦ by
      have h20 := congrFun (congrFun (hEq hz) 2) 0
      simp only [Ytilde, Matrix.of_apply, ↓reduceIte] at h20
      rw [hPY2 z hz] at h20
      simp only [diffP, Polynomial.eval_add, Polynomial.smul_eq_C_mul, Polynomial.eval_mul,
        Polynomial.eval_C]
      linear_combination -h20
    have hc := congr_arg (fun p : Polynomial ℂ ↦ p.coeff (2 * m - 2)) hdiffP0
    rw [Polynomial.coeff_add, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hP2_c,
      Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero,
      add_zero, Polynomial.coeff_zero] at hc
    by_cases hγ : γ = 0
    · have ha1 : a₂ = 1 := by simp [a₂, hγ]
      have hε1 : ε = 1 := by simp [ε, hγ]
      dsimp only [diffP] at hdiffP0
      rw [ha1, hε1, sub_self, zero_smul, zero_add, one_smul] at hdiffP0
      exact hne hdiffP0
    · have hε_eq : ε * γ = (2 : ℂ)⁻¹ := by
        dsimp only [ε]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hγ]; field_simp [hγ]
      have ha_eq : a₂ - 1 = -(2 : ℂ)⁻¹ := by dsimp only [a₂]; rw [hε_eq]; ring
      rw [ha_eq] at hc
      exact (mul_ne_zero (by norm_num) hY2_20) hc

private lemma converse_detD_sub_one_ne_zero {w : ℂ → ℂ} {m : ℕ} {r : ℤ}
    {Y Yp Ym : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (hw : CircleIntegrable w 0 1) (hm : 1 ≤ m) (hCore : IsYRHPSolutionCore w m r Y)
    (hdiff : ∀ i j : Fin 3, DifferentiableOn ℂ (fun z ↦ Y z i j) (sphere (0 : ℂ) 1)ᶜ)
    (hYp_c : ContinuousOn Yp (closedBall (0 : ℂ) 1)) (hYp_e : EqOn Yp Y (ball (0 : ℂ) 1))
    (hYm_c : ContinuousOn Ym (ball (0 : ℂ) 1)ᶜ) (hYm_e : EqOn Ym Y (closedBall (0 : ℂ) 1)ᶜ)
    (hY_jump : ∀ ζ ∈ sphere (0 : ℂ) 1, Yp ζ = Ym ζ * jumpMatrixY w m r ζ)
    (hY_O : ∀ i j : Fin 3,
      (fun z : ℂ ↦ (Y z * (matrixLambda m z)⁻¹ - (1 + z⁻¹ • matrixY1Inf)) i j)
        =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 : ℤ)))
    (hu3 : Y 0 2 2 ≠ 0)
    (hY22_sub_O : (fun z : ℂ ↦ Y z 2 2 - z ^ (-4 * (m : ℤ) + 2)) =O[cobounded ℂ]
      (fun z : ℂ ↦ z ^ (-4 * (m : ℤ))))
    (hY20_O : (fun z : ℂ ↦ Y z 2 0 * z ^ (-2 * (m : ℤ))) =O[cobounded ℂ]
      (fun z : ℂ ↦ z ^ (-2 : ℤ)))
    (hY21_O : (fun z : ℂ ↦ Y z 2 1 * z ^ (-2 * (m : ℤ) + 2)) =O[cobounded ℂ]
      (fun z : ℂ ↦ z ^ (-2 : ℤ))) :
    detD (circleMoment w) r (2 * m - 1) ≠ 0 := by
  intro hzero
  obtain ⟨h, hne, _, horth⟩ := ker_poly_of_detD_eq_zero hw (by omega) hzero
  obtain ⟨hG_diff, hGp_c, hGp_e, hGm_c, hGm_e, hG_jump, hO_fin⟩ :=
    slantedKernel_cauchy_props hα hα1 hwH h horth
  set γ := -Complex.circleFourierCoeff (fun ζ ↦ ζ ^ (-2 * ((2 * m - 1 : ℕ) : ℤ) - r) *
    (h.eval ζ * w ζ + (-1 : ℂ) ^ r * h.eval (-ζ) * w (-ζ)))
    (-(2 * ((2 * m - 1 : ℕ) : ℤ) + 2))
  let G := Complex.circleCauchyTransform (fun ζ ↦ ζ ^ (-2 * ((2 * m - 1 : ℕ) : ℤ) - r) *
    (h.eval ζ * w ζ + (-1 : ℂ) ^ r * h.eval (-ζ) * w (-ζ)))
  let Ytilde (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j : Fin 3 ↦
    if i = 1 then (Y z 1 j - γ * Y z 2 j) +
      match j with | 0 => h.eval z | 1 => (oddPartQuot h).eval z | 2 => z ^ 2 * G z
    else Y z i j
  have hOt0 : ∀ j : Fin 3,
      (fun z : ℂ ↦ (Ytilde z * (matrixLambda m z)⁻¹ - (1 + z⁻¹ • matrixY1Inf)) 1 j)
        =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 : ℤ)) := fun j ↦ by
    fin_cases j
    · have h1 := ((hY_O 1 0).sub (hY20_O.const_mul_left γ)).add
        (isBigO_mul_zpow_right (b := -2 * (m : ℤ)) (c := (-2 : ℤ)) (by omega)
          (isBigO_poly_eval_zpow_cobounded h (n := 2 * m - 2) (d := 2 * (m : ℤ) - 2)
            (by omega) (by omega)))
      refine h1.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [eventually_ne_zero_cobounded] with z hz0
      simp [Matrix.mul_apply, Fin.sum_univ_three, matrixLambda_inv m hz0, Ytilde,
        matrixY1Inf_apply]; ring
    · have h1 := ((hY_O 1 1).sub (hY21_O.const_mul_left γ)).add
        (oddPartQuot_isBigO_zpow_neg_two hm (by omega : h.natDegree ≤ 2 * m - 2))
      refine h1.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [eventually_ne_zero_cobounded] with z hz0
      simp [Matrix.mul_apply, Fin.sum_univ_three, matrixLambda_inv m hz0, Ytilde,
        matrixY1Inf_apply]; ring
    · have hG_O : (fun z : ℂ ↦ z ^ 2 * G z - γ * z ^ (-4 * (m : ℤ) + 2)) =O[cobounded ℂ]
          (fun z : ℂ ↦ z ^ (-4 * (m : ℤ))) := by
        have hpow1 : -(2 * ((2 * m - 1 : ℕ) : ℤ) + 2) = -4 * (m : ℤ) := by omega
        have hpow2 : -(2 * ((2 * m - 1 : ℕ) : ℤ) + 4) = -4 * (m : ℤ) - 2 := by omega
        rw [hpow1, hpow2] at hO_fin
        refine (isBigO_mul_zpow_right (b := 2) (c := -4 * (m : ℤ)) (by omega) hO_fin).congr'
          ?_ (Eventually.of_forall fun _ ↦ rfl)
        filter_upwards [eventually_ne_zero_cobounded] with z hz0
        have hp : z ^ (-4 * (m : ℤ)) * z ^ (2 : ℤ) = z ^ (-4 * (m : ℤ) + 2) := by
          rw [← zpow_add₀ hz0]
        dsimp only [G]
        rw [sub_mul, ← zpow_natCast z 2, mul_assoc γ, hp, mul_comm _ (z ^ (2 : ℤ)), zpow_natCast]
        rfl
      have h1 := (hY_O 1 2).add (isBigO_mul_zpow_right (b := 4 * (m : ℤ) - 2) (c := (-2 : ℤ))
        (by omega) (hG_O.sub (hY22_sub_O.const_mul_left γ)))
      refine h1.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [eventually_ne_zero_cobounded] with z hz0
      simp [Matrix.mul_apply, Fin.sum_univ_three, matrixLambda_inv m hz0, Ytilde,
        matrixY1Inf_apply]; ring
  have hYtCore := isYRHPSolutionCore_perturb_row hm hdiff hYp_c hYp_e hYm_c hYm_e hY_jump
    hY_O 1 0 1 (-γ) 1 h (2 * m - 1) 2 (by omega) hG_diff hGp_c hGp_e hGm_c hGm_e hG_jump
    Ytilde (fun z i j ↦ by
      dsimp only [Ytilde, G, Matrix.of_apply]
      split_ifs with hi
      · fin_cases j <;> dsimp only <;> ring
      · rfl) hOt0
  have hEq := isYRHPSolutionCore_unique hCore hYtCore
  have h0_12 := congrFun (congrFun (hEq (by simp : (0 : ℂ) ∉ sphere (0 : ℂ) 1)) 1) 2
  simp only [Ytilde, Matrix.of_apply, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, add_zero] at h0_12
  have hγ0 : γ = 0 :=
    (mul_eq_zero.mp (by linear_combination h0_12 : γ * Y 0 2 2 = 0)).resolve_right hu3
  exact hne (poly_eq_zero_of_eq_zero_compl_sphere fun z hz ↦ by
    have h10 := congrFun (congrFun (hEq hz) 1) 0
    simp only [Ytilde, Matrix.of_apply, ↓reduceIte, hγ0, zero_mul, sub_zero] at h10
    linear_combination -h10)

private lemma converse_detD_ne_zero {w : ℂ → ℂ} {m : ℕ} {r : ℤ}
    {Y Yp Ym : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (hw : CircleIntegrable w 0 1) (hm : 1 ≤ m) (hCore : IsYRHPSolutionCore w m r Y)
    (hdiff : ∀ i j : Fin 3, DifferentiableOn ℂ (fun z ↦ Y z i j) (sphere (0 : ℂ) 1)ᶜ)
    (hYp_c : ContinuousOn Yp (closedBall (0 : ℂ) 1)) (hYp_e : EqOn Yp Y (ball (0 : ℂ) 1))
    (hYm_c : ContinuousOn Ym (ball (0 : ℂ) 1)ᶜ) (hYm_e : EqOn Ym Y (closedBall (0 : ℂ) 1)ᶜ)
    (hY_jump : ∀ ζ ∈ sphere (0 : ℂ) 1, Yp ζ = Ym ζ * jumpMatrixY w m r ζ)
    (hY_O : ∀ i j : Fin 3,
      (fun z : ℂ ↦ (Y z * (matrixLambda m z)⁻¹ - (1 + z⁻¹ • matrixY1Inf)) i j)
        =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 : ℤ)))
    (hu3 : Y 0 2 2 ≠ 0)
    (hdet23 : Y 0 1 2 * ((2 : ℂ)⁻¹ * iteratedDeriv 2 (fun z ↦ Y z 2 2) 0) -
      ((2 : ℂ)⁻¹ * iteratedDeriv 2 (fun z ↦ Y z 1 2) 0) * Y 0 2 2 ≠ 0)
    (P1 : Polynomial ℂ) (hP1_mon : P1.Monic ∧ P1.natDegree = 2 * m - 1)
    (hPY1 : ∀ z ∉ sphere (0 : ℂ) 1, Y z 1 0 = P1.eval z)
    (hcol1_1 : ∀ z ∉ sphere (0 : ℂ) 1, Y z 1 1 = (oddPartQuot P1).eval z)
    (hYj2_O : ∀ j : Fin 3, j ≠ 2 →
      (fun z : ℂ ↦ Y z j 2) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-4 * (m : ℤ))))
    (hY22_sub_O : (fun z : ℂ ↦ Y z 2 2 - z ^ (-4 * (m : ℤ) + 2)) =O[cobounded ℂ]
      (fun z : ℂ ↦ z ^ (-4 * (m : ℤ))))
    (hY20_O : (fun z : ℂ ↦ Y z 2 0 * z ^ (-2 * (m : ℤ))) =O[cobounded ℂ]
      (fun z : ℂ ↦ z ^ (-2 : ℤ)))
    (hY21_O : (fun z : ℂ ↦ Y z 2 1 * z ^ (-2 * (m : ℤ) + 2)) =O[cobounded ℂ]
      (fun z : ℂ ↦ z ^ (-2 : ℤ))) :
    detD (circleMoment w) r (2 * m) ≠ 0 := by
  intro hzero
  obtain ⟨h, hne, hdeg, horth⟩ := ker_poly_of_detD_eq_zero hw (by omega) hzero
  obtain ⟨hG_diff, hGp_c, hGp_e, hGm_c, hGm_e, hG_jump, hO_fin⟩ :=
    slantedKernel_cauchy_props hα hα1 hwH h horth
  set c : ℂ := h.coeff (2 * m - 1)
  set γ := -Complex.circleFourierCoeff (fun ζ ↦ ζ ^ (-2 * ((2 * m : ℕ) : ℤ) - r) *
    (h.eval ζ * w ζ + (-1 : ℂ) ^ r * h.eval (-ζ) * w (-ζ)))
    (-(2 * ((2 * m : ℕ) : ℤ) + 2))
  let G := Complex.circleCauchyTransform (fun ζ ↦ ζ ^ (-2 * ((2 * m : ℕ) : ℤ) - r) *
    (h.eval ζ * w ζ + (-1 : ℂ) ^ r * h.eval (-ζ) * w (-ζ)))
  let Ytilde (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j : Fin 3 ↦
    if i = 0 then (Y z 0 j - c * Y z 1 j - γ * Y z 2 j) +
      match j with | 0 => h.eval z | 1 => (oddPartQuot h).eval z | 2 => z ^ 4 * G z
    else Y z i j
  let q : Polynomial ℂ := h - Polynomial.C c * P1
  have hq_deg : q.natDegree ≤ 2 * m - 2 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rcases eq_or_lt_of_le (by omega : 2 * m - 1 ≤ k) with hk1 | hk2
    · have hlead1 : P1.coeff (2 * m - 1) = 1 := hP1_mon.2 ▸ hP1_mon.1.leadingCoeff
      rw [show k = 2 * m - 1 by omega, hlead1, mul_one, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
  have hOt0 : ∀ j : Fin 3,
      (fun z : ℂ ↦ (Ytilde z * (matrixLambda m z)⁻¹ - (1 + z⁻¹ • matrixY1Inf)) 0 j)
        =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 : ℤ)) := fun j ↦ by
    fin_cases j
    · have h1 := ((hY_O 0 0).sub (hY20_O.const_mul_left γ)).add
        (isBigO_mul_zpow_right (b := -2 * (m : ℤ)) (c := (-2 : ℤ)) (by omega)
          (isBigO_poly_eval_zpow_cobounded q (n := 2 * m - 2) (d := 2 * (m : ℤ) - 2)
            hq_deg (by omega)))
      refine h1.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [eventually_notMem_sphere_cobounded, eventually_ne_zero_cobounded]
        with z hzs hz0
      simp [Matrix.mul_apply, Fin.sum_univ_three, matrixLambda_inv m hz0, Ytilde,
        matrixY1Inf_apply, q, hPY1 z hzs]
      ring
    · have h1 := ((hY_O 0 1).sub (hY21_O.const_mul_left γ)).add
        (oddPartQuot_isBigO_zpow_neg_two hm hq_deg)
      refine h1.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [eventually_notMem_sphere_cobounded, eventually_ne_zero_cobounded]
        with z hzs hz0
      simp [Matrix.mul_apply, Fin.sum_univ_three, matrixLambda_inv m hz0, Ytilde,
        matrixY1Inf_apply, q, oddPartQuot_sub_C_mul, hcol1_1 z hzs]
      ring
    · have hG_O : (fun z : ℂ ↦ z ^ 4 * G z - γ * z ^ (-4 * (m : ℤ) + 2)) =O[cobounded ℂ]
          (fun z : ℂ ↦ z ^ (-4 * (m : ℤ))) := by
        have hpow1 : -(2 * ((2 * m : ℕ) : ℤ) + 2) = -4 * (m : ℤ) - 2 := by omega
        have hpow2 : -(2 * ((2 * m : ℕ) : ℤ) + 4) = -4 * (m : ℤ) - 4 := by omega
        rw [hpow1, hpow2] at hO_fin
        refine (isBigO_mul_zpow_right (b := 4) (c := -4 * (m : ℤ)) (by omega) hO_fin).congr'
          ?_ (Eventually.of_forall fun _ ↦ rfl)
        filter_upwards [eventually_ne_zero_cobounded] with z hz0
        have hp : z ^ (-4 * (m : ℤ) - 2) * z ^ (4 : ℤ) = z ^ (-4 * (m : ℤ) + 2) := by
          rw [← zpow_add₀ hz0]; congr 1; ring
        dsimp only [G]
        rw [sub_mul, ← zpow_natCast z 4, mul_assoc γ, hp, mul_comm _ (z ^ (4 : ℤ)), zpow_natCast]
        rfl
      have h1 := (hY_O 0 2).sub
        (isBigO_mul_zpow_right (b := 4 * (m : ℤ) - 2) (c := (-2 : ℤ)) (by omega)
          ((hYj2_O 1 (by decide)).const_mul_left c)) |>.add
        (isBigO_mul_zpow_right (b := 4 * (m : ℤ) - 2) (c := (-2 : ℤ)) (by omega)
          (hG_O.sub (hY22_sub_O.const_mul_left γ)))
      refine h1.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [eventually_ne_zero_cobounded] with z hz0
      simp [Matrix.mul_apply, Fin.sum_univ_three, matrixLambda_inv m hz0, Ytilde,
        matrixY1Inf_apply]; ring
  have hYtCore := isYRHPSolutionCore_perturb_row hm hdiff hYp_c hYp_e hYm_c hYm_e hY_jump
    hY_O 0 1 (-c) (-γ) 1 h (2 * m) 4 (by omega) hG_diff hGp_c hGp_e hGm_c hGm_e hG_jump
    Ytilde (fun z i j ↦ by
      dsimp only [Ytilde, G, Matrix.of_apply]
      split_ifs with hi
      · fin_cases j <;> dsimp only <;> ring
      · rfl) hOt0
  have hEq := isYRHPSolutionCore_unique hCore hYtCore
  have h_ball : EqOn (fun z : ℂ ↦ z ^ 4 * G z - c * Y z 1 2 - γ * Y z 2 2) 0 (ball (0 : ℂ) 1) :=
    fun z hz ↦ by
      have h02 := congrFun (congrFun (hEq (ball_subset_compl_sphere hz)) 0) 2
      simp only [Ytilde, Matrix.of_apply, ↓reduceIte] at h02
      rw [Pi.zero_apply]
      linear_combination -h02
  have h0_eq : c * Y 0 1 2 + γ * Y 0 2 2 = 0 := by
    have hz := h_ball (mem_ball_self zero_lt_one)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      Pi.zero_apply] at hz
    linear_combination -hz
  have hd_eq : c * ((2 : ℂ)⁻¹ * iteratedDeriv 2 (fun z ↦ Y z 1 2) 0) +
      γ * ((2 : ℂ)⁻¹ * iteratedDeriv 2 (fun z ↦ Y z 2 2) 0) = 0 := by
    have hzG_ball : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ 2 * G z) (ball (0 : ℂ) 1) :=
      (differentiable_pow 2).differentiableOn.mul (hG_diff.mono ball_subset_compl_sphere)
    have hz4G_ball : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ 4 * G z) (ball (0 : ℂ) 1) :=
      (differentiable_pow 4).differentiableOn.mul (hG_diff.mono ball_subset_compl_sphere)
    have hY12_ball : DifferentiableOn ℂ (fun z ↦ Y z 1 2) (ball (0 : ℂ) 1) :=
      (hdiff 1 2).mono ball_subset_compl_sphere
    have hY22_ball : DifferentiableOn ℂ (fun z ↦ Y z 2 2) (ball (0 : ℂ) 1) :=
      (hdiff 2 2).mono ball_subset_compl_sphere
    have hderiv_z4G : iteratedDeriv 2 (fun z : ℂ ↦ z ^ 4 * G z) 0 = 0 := by
      have hrew : (fun z : ℂ ↦ z ^ 4 * G z) = fun z ↦ z ^ 2 * (z ^ 2 * G z) := by ext z; ring
      rw [hrew, iteratedDeriv_two_sq_mul hzG_ball]; simp
    have hev_ball : (fun z : ℂ ↦ z ^ 4 * G z - c * Y z 1 2 - γ * Y z 2 2) =ᶠ[nhds 0]
        (fun _ : ℂ ↦ (0 : ℂ)) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
      exact h_ball hz
    have h2 := hev_ball.iteratedDeriv_eq 2
    have hsum_d : iteratedDeriv 2 (fun z : ℂ ↦ z ^ 4 * G z - c * Y z 1 2 - γ * Y z 2 2) 0 =
        iteratedDeriv 2 (fun z : ℂ ↦ z ^ 4 * G z) 0 +
          (-c * iteratedDeriv 2 (fun z ↦ Y z 1 2) 0 +
            -γ * iteratedDeriv 2 (fun z ↦ Y z 2 2) 0) := by
      have hd1 : DifferentiableOn ℂ (fun z : ℂ ↦ -c * Y z 1 2) (ball (0 : ℂ) 1) :=
        hY12_ball.const_mul (-c)
      have hd2 : DifferentiableOn ℂ (fun z : ℂ ↦ -γ * Y z 2 2) (ball (0 : ℂ) 1) :=
        hY22_ball.const_mul (-γ)
      have hd12 : DifferentiableOn ℂ (fun z : ℂ ↦ -c * Y z 1 2 + -γ * Y z 2 2)
          (ball (0 : ℂ) 1) := hd1.add hd2
      have hrew : (fun z : ℂ ↦ z ^ 4 * G z - c * Y z 1 2 - γ * Y z 2 2) =
          fun z ↦ z ^ 4 * G z + (-c * Y z 1 2 + -γ * Y z 2 2) := by ext z; ring
      rw [hrew, iteratedDeriv_two_add hz4G_ball hd12,
        iteratedDeriv_two_add hd1 hd2, iteratedDeriv_two_const_mul (-c) hY12_ball,
        iteratedDeriv_two_const_mul (-γ) hY22_ball]
    rw [hsum_d, hderiv_z4G, iteratedDeriv_const] at h2
    simp only [zero_add, OfNat.ofNat_ne_zero, ↓reduceIte] at h2
    linear_combination -(2 : ℂ)⁻¹ * h2
  have hc_mul : c * (Y 0 1 2 * ((2 : ℂ)⁻¹ * iteratedDeriv 2 (fun z ↦ Y z 2 2) 0) -
      ((2 : ℂ)⁻¹ * iteratedDeriv 2 (fun z ↦ Y z 1 2) 0) * Y 0 2 2) = 0 := by
    linear_combination h0_eq * ((2 : ℂ)⁻¹ * iteratedDeriv 2 (fun z ↦ Y z 2 2) 0) -
      hd_eq * Y 0 2 2
  have hc0 : c = 0 := (mul_eq_zero.mp hc_mul).resolve_right hdet23
  have hγ0 : γ = 0 :=
    (mul_eq_zero.mp (by linear_combination h0_eq - hc0 * Y 0 1 2 : γ * Y 0 2 2 = 0)).resolve_right
      hu3
  exact hne (poly_eq_zero_of_eq_zero_compl_sphere fun z hz ↦ by
    have h00 := congrFun (congrFun (hEq hz) 0) 0
    simp only [Ytilde, Matrix.of_apply, ↓reduceIte, hc0, hγ0, zero_mul, sub_zero] at h00
    linear_combination -h00)

private lemma converse_gCoeff_ne_zero {w : ℂ → ℂ} {m : ℕ} {r : ℤ}
    {Y Yp Ym : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (hw : CircleIntegrable w 0 1) (hm : 1 ≤ m)
    (hdiff : ∀ i j : Fin 3, DifferentiableOn ℂ (fun z ↦ Y z i j) (sphere (0 : ℂ) 1)ᶜ)
    (hYp_c : ContinuousOn Yp (closedBall (0 : ℂ) 1)) (hYp_e : EqOn Yp Y (ball (0 : ℂ) 1))
    (hYm_c : ContinuousOn Ym (ball (0 : ℂ) 1)ᶜ) (hYm_e : EqOn Ym Y (closedBall (0 : ℂ) 1)ᶜ)
    (hY_jump : ∀ ζ ∈ sphere (0 : ℂ) 1, Yp ζ = Ym ζ * jumpMatrixY w m r ζ)
    {Y2_20 : ℂ} (hY2_20 : Y2_20 ≠ 0) (hD2 : detD (circleMoment w) r (2 * m - 2) ≠ 0)
    (P2 : Polynomial ℂ) (hP2_deg : P2.natDegree ≤ 2 * m - 2 ∧ P2.coeff (2 * m - 2) = Y2_20)
    (hPYm2 : ∀ z ∈ (ball (0 : ℂ) 1)ᶜ, Ym z 2 0 = P2.eval z)
    (hcol1_m2 : ∀ z ∈ (ball (0 : ℂ) 1)ᶜ, Ym z 2 1 = (oddPartQuot P2).eval z)
    (hY22_O : (fun z : ℂ ↦ Y z 2 2) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-4 * (m : ℤ) + 2)))
    (hY22_sub_O : (fun z : ℂ ↦ Y z 2 2 - z ^ (-4 * (m : ℤ) + 2)) =O[cobounded ℂ]
      (fun z : ℂ ↦ z ^ (-4 * (m : ℤ)))) :
    gCoeff (circleMoment w) r (2 * m - 2) ≠ 0 := by
  have hrow2_jump : ∀ ζ ∈ sphere (0 : ℂ) 1, Yp ζ 2 2 - Ym ζ 2 2 =
      ζ ^ (-2 * ((2 * m - 2 : ℕ) : ℤ) - r) *
        (P2.eval ζ * w ζ + (-1 : ℂ) ^ r * P2.eval (-ζ) * w (-ζ)) := fun ζ hζ ↦ by
    have hζ1 := mem_sphere_zero_iff_norm.mp hζ
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by rw [hζ1]; exact zero_lt_one)
    have hζ_mem : ζ ∈ (ball (0 : ℂ) 1)ᶜ := by
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt]; exact hζ1.ge
    have h2 := congrFun (congrFun (hY_jump ζ hζ) 2) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, jumpMatrixY_apply] at h2
    have hYm20 : Ym ζ 2 0 = P2.eval ζ := hPYm2 ζ hζ_mem
    have hYm21 : Ym ζ 2 1 = (P2.eval ζ - P2.eval (-ζ)) / (2 * ζ) := by
      rw [hcol1_m2 ζ hζ_mem, oddPartQuot_eval_eq_sub_div P2 hζ0]
    have hj_pow1 : ζ ^ (-4 * (m : ℤ) - r + 4) = ζ ^ (-2 * ((2 * m - 2 : ℕ) : ℤ) - r) := by
      congr 1; omega
    have hj_pow2 : ζ ^ (-4 * (m : ℤ) - r + 5) * ζ⁻¹ =
        ζ ^ (-2 * ((2 * m - 2 : ℕ) : ℤ) - r) := by
      rw [← zpow_neg_one, ← zpow_add₀ hζ0]; congr 1; omega
    have hpowr : (-1 : ℂ) ^ (r + 1) = -((-1 : ℂ) ^ r) := by
      rw [zpow_add₀ (by norm_num), zpow_one]; ring
    rw [h2, hYm20, hYm21, jumpJ1_def, jumpJ2_def, hj_pow1,
      show (P2.eval ζ - P2.eval (-ζ)) / (2 * ζ) *
        (2 * (-1 : ℂ) ^ (r + 1) * ζ ^ (-4 * (m : ℤ) - r + 5) * w (-ζ)) =
        (P2.eval ζ - P2.eval (-ζ)) * (-1 : ℂ) ^ (r + 1) *
          (ζ ^ (-4 * (m : ℤ) - r + 5) * ζ⁻¹) * w (-ζ) by field_simp [hζ0],
      hj_pow2, hpowr]
    ring
  let β : ℂ := Y2_20⁻¹
  have hβ0 : β ≠ 0 := inv_ne_zero hY2_20
  let F₂ : Polynomial ℂ := Polynomial.C β * P2
  have hF2_mon : F₂.Monic ∧ F₂.natDegree = 2 * m - 2 := by
    have hle : F₂.natDegree ≤ 2 * m - 2 := (Polynomial.natDegree_C_mul_le β P2).trans hP2_deg.1
    have hc : F₂.coeff (2 * m - 2) = 1 := by
      rw [Polynomial.coeff_C_mul, hP2_deg.2]; exact inv_mul_cancel₀ hY2_20
    exact ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one (2 * m - 2) hle hc,
      le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; norm_num))⟩
  have hF2_eq : F₂ = polyP (circleMoment w) r (2 * m - 2) := by
    by_cases hm1 : m = 1
    · subst hm1
      have hF2_1 : F₂ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hF2_mon.1 hF2_mon.2
      simp [hF2_1]
    · have hm2 : 1 ≤ 2 * m - 2 := by omega
      let G₂ : ℂ → ℂ := fun z ↦ β * Y z 2 2
      let G₂p : ℂ → ℂ := fun z ↦ β * Yp z 2 2
      let G₂m : ℂ → ℂ := fun z ↦ β * Ym z 2 2
      have hG2_diff : DifferentiableOn ℂ G₂ (sphere (0 : ℂ) 1)ᶜ :=
        (hdiff 2 2).const_mul β
      have hG2p_c : ContinuousOn G₂p (closedBall (0 : ℂ) 1) :=
        continuousOn_const.mul (continuousOn_pi.mp (continuousOn_pi.mp hYp_c 2) 2)
      have hG2p_e : EqOn G₂p G₂ (ball (0 : ℂ) 1) := fun z hz ↦ by
        dsimp only [G₂p, G₂]; rw [congrFun (congrFun (hYp_e hz) 2) 2]
      have hG2m_c : ContinuousOn G₂m (ball (0 : ℂ) 1)ᶜ :=
        continuousOn_const.mul (continuousOn_pi.mp (continuousOn_pi.mp hYm_c 2) 2)
      have hG2m_e : EqOn G₂m G₂ (closedBall (0 : ℂ) 1)ᶜ := fun z hz ↦ by
        dsimp only [G₂m, G₂]; rw [congrFun (congrFun (hYm_e hz) 2) 2]
      have hG2_jump : ∀ ζ ∈ sphere (0 : ℂ) 1, G₂p ζ - G₂m ζ =
          ζ ^ (-2 * ((2 * m - 2 : ℕ) : ℤ) - r) *
            (F₂.eval ζ * w ζ + (-1 : ℂ) ^ r * F₂.eval (-ζ) * w (-ζ)) := fun ζ hζ ↦ by
        dsimp only [G₂p, G₂m]
        rw [← mul_sub, hrow2_jump ζ hζ]; simp only [F₂, Polynomial.eval_mul, Polynomial.eval_C]
        ring
      have hG2_decay : G₂ =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 * ((2 * m - 2 : ℕ) : ℤ) - 1)) :=
        (hY22_O.const_mul_left β).trans (isBigO_zpow_cobounded (by omega))
      have horth2 := circleSlantedPairingPQ_of_jump_decay hα hα1 hwH hm2 F₂
        hG2_diff hG2p_c hG2p_e hG2m_c hG2m_e hG2_jump hG2_decay
      refine eq_polyP_of_orth hD2 hF2_mon.1 hF2_mon.2 fun k hk ↦ ?_
      rw [← circleSlantedPairingPQ_eq_slantedPairingPQ hw]
      exact horth2 k hk
  have hG2_eq_assocG : ∀ z ∉ sphere (0 : ℂ) 1, β * Y z 2 2 = assocG w r (2 * m - 2) z := by
    let D : ℂ → ℂ := fun z ↦ β * Y z 2 2 - assocG w r (2 * m - 2) z
    let Dp : ℂ → ℂ := fun z ↦ β * Yp z 2 2 - assocGPlus w r (2 * m - 2) z
    let Dm : ℂ → ℂ := fun z ↦ β * Ym z 2 2 - assocGMinus w r (2 * m - 2) z
    have hD_jump : EqOn Dp Dm (sphere (0 : ℂ) 1) := fun ζ hζ ↦ by
      have hF2_eval : ∀ z : ℂ, β * P2.eval z = (polyP (circleMoment w) r (2 * m - 2)).eval z :=
        fun z ↦ by rw [← hF2_eq]; simp [F₂]
      have hstep : β * (Yp ζ 2 2 - Ym ζ 2 2) = ζ ^ (-2 * ((2 * m - 2 : ℕ) : ℤ) - r) *
          ((polyP (circleMoment w) r (2 * m - 2)).eval ζ * w ζ +
            (-1 : ℂ) ^ r * (polyP (circleMoment w) r (2 * m - 2)).eval (-ζ) * w (-ζ)) := by
        rw [hrow2_jump ζ hζ, ← hF2_eval ζ, ← hF2_eval (-ζ)]; ring
      have hA := assocGPlus_sub_assocGMinus hα hα1 hwH r (2 * m - 2) hζ
      dsimp only [Dp, Dm]
      linear_combination hstep - hA
    have hD_inf : Tendsto D (cobounded ℂ) (nhds 0) := by
      have h1 : Tendsto (fun z : ℂ ↦ β * Y z 2 2) (cobounded ℂ) (nhds 0) :=
        tendsto_zero_of_isBigO_zpow (by omega) (hY22_O.const_mul_left β)
      have h2 : Tendsto (assocG w r (2 * m - 2)) (cobounded ℂ) (nhds 0) := by
        have haO := assocG_isBigO_cobounded hw hD2
        have hbO : (fun z : ℂ ↦ gCoeff (circleMoment w) r (2 * m - 2) *
            z ^ (-2 * ((2 * m - 2 : ℕ) : ℤ) - 2) +
            hCoeff (circleMoment w) r (2 * m - 2) *
              z ^ (-2 * ((2 * m - 2 : ℕ) : ℤ) - 4)) =O[cobounded ℂ]
            (fun z : ℂ ↦ z ^ (-2 : ℤ)) :=
          (isBigO_const_mul_zpow_cobounded _ (by omega)).add
            (isBigO_const_mul_zpow_cobounded _ (by omega))
        have hcO := (haO.trans (isBigO_zpow_cobounded (by omega))).add hbO
        exact tendsto_zero_of_isBigO_zpow (by norm_num) (hcO.congr'
          (Eventually.of_forall fun z ↦ by ring) (Eventually.of_forall fun _ ↦ rfl))
      simpa only [sub_zero] using h1.sub h2
    have hD_diff : DifferentiableOn ℂ D (sphere (0 : ℂ) 1)ᶜ :=
      ((hdiff 2 2).const_mul β).sub (differentiableOn_assocG hw hD2)
    have hDp_c : ContinuousOn Dp (closedBall (0 : ℂ) 1) :=
      (continuousOn_const.mul (continuousOn_pi.mp (continuousOn_pi.mp hYp_c 2) 2)).sub
        (continuousOn_assocGPlus hα hα1 hwH r (2 * m - 2))
    have hDp_e : EqOn Dp D (ball (0 : ℂ) 1) := fun w hwz ↦ by
      dsimp only [Dp, D]; rw [congrFun (congrFun (hYp_e hwz) 2) 2, eqOn_assocGPlus hα hwH hD2 hwz]
    have hDm_c : ContinuousOn Dm (ball (0 : ℂ) 1)ᶜ :=
      (continuousOn_const.mul (continuousOn_pi.mp (continuousOn_pi.mp hYm_c 2) 2)).sub
        (continuousOn_assocGMinus hα hα1 hwH r (2 * m - 2))
    have hDm_e : EqOn Dm D (closedBall (0 : ℂ) 1)ᶜ := fun w hwz ↦ by
      dsimp only [Dm, D]
      rw [congrFun (congrFun (hYm_e hwz) 2) 2, eqOn_assocGMinus hα hwH hD2 hwz]
    intro z hz
    exact sub_eq_zero.mp (Complex.eq_zero_of_circle_no_jump
      hD_diff hDp_c hDp_e hDm_c hDm_e hD_jump hD_inf hz)
  have hg_eq_β : gCoeff (circleMoment w) r (2 * m - 2) = β := by
    have hlim_Y : Tendsto (fun z : ℂ ↦ z ^ (4 * (m : ℤ) - 2) * (β * Y z 2 2))
        (cobounded ℂ) (nhds β) := by
      have h0 : Tendsto (fun z : ℂ ↦ β * (z ^ (4 * (m : ℤ) - 2) *
          (Y z 2 2 - z ^ (-4 * (m : ℤ) + 2)))) (cobounded ℂ) (nhds 0) :=
        tendsto_zero_of_isBigO_zpow (by norm_num : (-2 : ℤ) < 0)
          ((isBigO_mul_zpow_right (b := 4 * (m : ℤ) - 2) (c := (-2 : ℤ)) (by omega)
            hY22_sub_O).const_mul_left β |>.congr'
            (Eventually.of_forall fun z ↦ by ring) (Eventually.of_forall fun _ ↦ rfl))
      have h1 : Tendsto (fun z : ℂ ↦ β + β * (z ^ (4 * (m : ℤ) - 2) *
          (Y z 2 2 - z ^ (-4 * (m : ℤ) + 2)))) (cobounded ℂ) (nhds β) := by
        simpa only [add_zero] using tendsto_const_nhds.add h0
      refine h1.congr' ?_
      filter_upwards [eventually_ne_zero_cobounded] with z hz0
      have hp : z ^ (4 * (m : ℤ) - 2) * z ^ (-4 * (m : ℤ) + 2) = 1 := by
        rw [← zpow_add₀ hz0, show 4 * (m : ℤ) - 2 + (-4 * (m : ℤ) + 2) = 0 by ring, zpow_zero]
      linear_combination -β * hp
    have hlim_G : Tendsto (fun z : ℂ ↦ z ^ (4 * (m : ℤ) - 2) * assocG w r (2 * m - 2) z)
        (cobounded ℂ) (nhds (gCoeff (circleMoment w) r (2 * m - 2))) := by
      have hO := isBigO_mul_zpow_right (b := 4 * (m : ℤ) - 2) (c := (-2 : ℤ)) (by omega)
        (assocG_isBigO_cobounded hw hD2)
      have hrem : Tendsto (fun z : ℂ ↦ hCoeff (circleMoment w) r (2 * m - 2) * z ^ (-2 : ℤ) +
          (assocG w r (2 * m - 2) z - gCoeff (circleMoment w) r (2 * m - 2) *
            z ^ (-2 * ((2 * m - 2 : ℕ) : ℤ) - 2) -
            hCoeff (circleMoment w) r (2 * m - 2) *
              z ^ (-2 * ((2 * m - 2 : ℕ) : ℤ) - 4)) * z ^ (4 * (m : ℤ) - 2))
          (cobounded ℂ) (nhds 0) :=
        tendsto_zero_of_isBigO_zpow (by norm_num)
          ((isBigO_const_mul_zpow_cobounded (hCoeff (circleMoment w) r (2 * m - 2))
            (le_rfl : (-2 : ℤ) ≤ -2)).add hO)
      have h1 : Tendsto (fun z : ℂ ↦ gCoeff (circleMoment w) r (2 * m - 2) +
          (hCoeff (circleMoment w) r (2 * m - 2) * z ^ (-2 : ℤ) +
            (assocG w r (2 * m - 2) z - gCoeff (circleMoment w) r (2 * m - 2) *
              z ^ (-2 * ((2 * m - 2 : ℕ) : ℤ) - 2) -
              hCoeff (circleMoment w) r (2 * m - 2) *
                z ^ (-2 * ((2 * m - 2 : ℕ) : ℤ) - 4)) * z ^ (4 * (m : ℤ) - 2)))
          (cobounded ℂ) (nhds (gCoeff (circleMoment w) r (2 * m - 2))) := by
        simpa only [add_zero] using tendsto_const_nhds.add hrem
      refine h1.congr' ?_
      filter_upwards [eventually_ne_zero_cobounded] with z hz0
      have hp1 : z ^ (-2 * ((2 * m - 2 : ℕ) : ℤ) - 2) * z ^ (4 * (m : ℤ) - 2) = 1 := by
        rw [← zpow_add₀ hz0, show -2 * ((2 * m - 2 : ℕ) : ℤ) - 2 + (4 * (m : ℤ) - 2) = 0 by omega,
          zpow_zero]
      have hp2 : z ^ (-2 * ((2 * m - 2 : ℕ) : ℤ) - 4) * z ^ (4 * (m : ℤ) - 2) = z ^ (-2 : ℤ) := by
        rw [← zpow_add₀ hz0]; congr 1; omega
      linear_combination -gCoeff (circleMoment w) r (2 * m - 2) * hp1 -
        hCoeff (circleMoment w) r (2 * m - 2) * hp2
    have hlim_G' : Tendsto (fun z : ℂ ↦ z ^ (4 * (m : ℤ) - 2) * assocG w r (2 * m - 2) z)
        (cobounded ℂ) (nhds β) := by
      refine hlim_Y.congr' ?_
      filter_upwards [eventually_notMem_sphere_cobounded] with z hzs
      rw [hG2_eq_assocG z hzs]
    exact tendsto_nhds_unique hlim_G hlim_G'
  rw [hg_eq_β]; exact hβ0

/-- Sharp repaired Theorem 4: assuming `IsYRHPSolution w m r Y` for
an `α`-Hölder weight `w` (`α ∈ (0, 1)`) together with the origin nondegeneracy conditions
`Y 0 2 2 ≠ 0` and
`Y 0 1 2 * (2⁻¹ * iteratedDeriv 2 (fun z ↦ Y z 2 2) 0) -`
`(2⁻¹ * iteratedDeriv 2 (fun z ↦ Y z 1 2) 0) * Y 0 2 2 ≠ 0`,
all four moment determinants `detD ... (2*m)`, `detD ... (2*m-1)`, `detD ... (2*m-2)`,
`detD ... (r-2) (2*m-1)` and `gCoeff ... (2*m-2)` are nonzero, `matrixA` is invertible,
`matrixA (circleMoment w) r m * Y z = matrixXi w r m z`, and `Y z = matrixY w r m z` on
`(Metric.sphere 0 1)ᶜ`. -/
theorem matrixY_converse_of_isYRHPSolution {w : ℂ → ℂ} {m : ℕ} {r : ℤ}
    {Y : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hY : IsYRHPSolution w m r Y) {α H : ℝ} (hα : 0 < α)
    (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (hu3 : Y 0 2 2 ≠ 0)
    (hdet23 : Y 0 1 2 * ((2 : ℂ)⁻¹ * iteratedDeriv 2 (fun z ↦ Y z 2 2) 0) -
      ((2 : ℂ)⁻¹ * iteratedDeriv 2 (fun z ↦ Y z 1 2) 0) * Y 0 2 2 ≠ 0) :
    detD (circleMoment w) r (2 * m) ≠ 0 ∧
    detD (circleMoment w) r (2 * m - 1) ≠ 0 ∧
    detD (circleMoment w) r (2 * m - 2) ≠ 0 ∧
    detD (circleMoment w) (r - 2) (2 * m - 1) ≠ 0 ∧
    gCoeff (circleMoment w) r (2 * m - 2) ≠ 0 ∧
    IsUnit (matrixA (circleMoment w) r m).det ∧
    (∀ z ∉ sphere (0 : ℂ) 1, matrixA (circleMoment w) r m * Y z = matrixXi w r m z) ∧
    (∀ z ∉ sphere (0 : ℂ) 1, Y z = matrixY w r m z) := by
  have hCore : IsYRHPSolutionCore w m r Y := hY.toCore
  have hw : CircleIntegrable w 0 1 := circleIntegrable_of_holder_sphere' hα hwH
  have hY' := hY; rw [IsYRHPSolution_def] at hY'
  rcases hY' with ⟨hm, hdiff, ⟨Yp, Ym, hYp_c, hYp_e, hYm_c, hYm_e, hY_jump⟩, Y2, hY2_20, hO3⟩
  have hCore' := hCore; rw [IsYRHPSolutionCore_def] at hCore'
  rcases hCore' with ⟨_, _, _, hY_O⟩
  obtain ⟨P, _, _, hP1_m, hP1_d, hP2_deg, hP2_c, hPY, hPYm, hcol1_eq, hcol1_m, hYj2_O,
    hY22_sub_O, hY22_O, hY20_O, hY21_O⟩ :=
    converse_col_structure hm hCore hdiff hYp_c hYp_e hYm_c hYm_e hY_jump hY_O hO3
  have hD2 := converse_detD_sub_two_ne_zero hα hα1 hwH hw hm hCore hdiff hYp_c hYp_e hYm_c hYm_e
    hY_jump hY_O hY2_20 (P 2) hP2_c (hPY 2) hY22_sub_O hY20_O hY21_O
  have hD1 := converse_detD_sub_one_ne_zero hα hα1 hwH hw hm hCore hdiff hYp_c hYp_e hYm_c hYm_e
    hY_jump hY_O hu3 hY22_sub_O hY20_O hY21_O
  have hD0 := converse_detD_ne_zero hα hα1 hwH hw hm hCore hdiff hYp_c hYp_e hYm_c hYm_e hY_jump
    hY_O hu3 hdet23 (P 1) ⟨hP1_m, hP1_d⟩ (hPY 1) (hcol1_eq 1) hYj2_O hY22_sub_O hY20_O hY21_O
  have hg_ne := converse_gCoeff_ne_zero hα hα1 hwH hw hm hdiff hYp_c hYp_e hYm_c hYm_e hY_jump
    hY2_20 hD2 (P 2) ⟨hP2_deg, hP2_c⟩ (hPYm 2) (hcol1_m 2) hY22_O hY22_sub_O
  have hDr2 : detD (circleMoment w) (r - 2) (2 * m - 1) ≠ 0 := by
    intro hzero
    have hg0 : gCoeff (circleMoment w) r (2 * m - 2) = 0 := by
      rw [gCoeff_def, show 2 * m - 2 + 1 = 2 * m - 1 by omega, hzero, zero_div, mul_zero]
    exact hg_ne hg0
  have hY_sol := matrixY_isYRHPSolution hm hα hα1 hwH hD0 hD1 hD2 hDr2
  have hY_eq : ∀ z ∉ sphere (0 : ℂ) 1, Y z = matrixY w r m z := fun z hz ↦
    isYRHPSolution_unique hY hY_sol hz
  have hAY_eq : ∀ z ∉ sphere (0 : ℂ) 1,
      matrixA (circleMoment w) r m * Y z = matrixXi w r m z := fun z hz ↦ by
    rw [hY_eq z hz, matrixA_mul_matrixY w hm hDr2 hD2 z]
  exact ⟨hD0, hD1, hD2, hDr2, hg_ne, isUnit_matrixA_det hg_ne, hAY_eq, hY_eq⟩

end ConverseTheorem

end Papers.arxiv_2607_00231
