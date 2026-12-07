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

public import Papers.arxiv_2607_00231.DodgsonCondensation
public import Papers.arxiv_2607_00231.PureRecurrences
public import Papers.arxiv_2607_00231.YRHPForward
public import Papers.arxiv_2607_00231.YRHPUniqueness

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Recurrence Relations from the $2j-k$ Riemann--Hilbert Formulation

Polynomial evaluation of the comparison matrix `matrixPsi`, derivation of the four-term pure-degree
recurrence Eq. (273) and auxiliary equation Eq. (287) from
Eq. (272), the repaired ratio identity Eq. (274), the explicit
identifications Eq. (276), Eq. (279), and Eq. (281), full term-by-term
equivalence with Theorem 8, and the Section 8
$\overset{\circ}{D}_n^{(r)}$-to-$Q'_n(0; r-4)$ derivation of Eq. (284), following
Gharakhloo and Witte (`arXiv:2607.00231v1`, Section 8). All results are proved under standard
Lean axioms.

## Main declarations

* `matrixPsiPoly`, `matrixPsi_eq_matrixPsiPoly`: explicit quadratic matrix polynomial
  representation of $\boldsymbol{\Psi}_m(z)$ via Liouville's theorem.
* `matrixY_succ_eq_matrixPsiPoly_mul`, `matrixXi_succ_eq_mul_matrixPsiPoly`,
  `rhp_four_term_recurrence`: Eq. (272) and the $(2, 1)$-entry four-term
  recurrence Eq. (273) in `Polynomial ℂ`.
* `rhp_aux_equation`, `matrixY2Exact_succ_20`, `matrixY2Exact_succ_21`,
  `rhp_aux_equation_coeff_match`: Remark 4 (Eq. (287)) and coefficient matching from the
  $(3, 1)$ entry.
* `gCoeff_div_gCoeff_eq_delta_add_eta`, `gCoeff_div_gCoeff_two_mul_sub_two`,
  `delta21_eq_recCoeffDelta_sub_recCoeffEta`, `gCoeff_div_add_delta21`,
  `delta22_eq_subLeadP_mul_delta21_sub`, `subLeadP_mul_delta21_sub_delta22`,
  `section8_y23_eq_zero`, `rhp_four_term_lhs_eq_pure_recurrence_lhs`,
  `polyP_pure_recurrence_even_of_rhp`: repaired Eq. (274), coefficient identifications
  Eqs. (276)--(281), and equivalence with `polyP_pure_recurrence`.
* `section8_circDetD_eq_mul_polyQ_deriv`, `section8_sixTerm_of_polyQ_deriv`,
  `section8_circDetD_dodgson_from_polyQ_deriv`: Section 8 relation between
  $\overset{\circ}{D}_n^{(r)}$ and $Q'_n(0; r-4)$ and derivation of Eq. (284).

## Source correspondence

* Section 8 (`GW2.tex:4289--4623`): Eqs. (260)--(287).

## Formalization notes

* Section 8 Eq. (274) (`GW2.tex:4513`): the printed right-hand side writes
  $\delta_{2m}^{(r)} + \eta_{2m}^{(r-2)}$ instead of
  $\delta_{2m-2}^{(r)} + \eta_{2m-2}^{(r-2)}$ for $\mathfrak{g}_{2m-1}^{(r)} /
  \mathfrak{g}_{2m-2}^{(r)}$ (`gCoeff_div_gCoeff_two_mul_sub_two`); the misprint is refuted on an
  explicit smooth unit-circle weight in `WitnessAndErratum2.lean`.
-/

public section

namespace Papers.arxiv_2607_00231

open Asymptotics Bornology Filter MeasureTheory Metric Set Topology

/-! ### Elementary Helpers for Cobounded Decay, Matrix Adjugates, and Boundary Determinants -/

section Helpers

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

private lemma isBigO_zpow_cobounded {a b : ℤ} (hab : a ≤ b) :
    (fun z : ℂ ↦ z ^ a) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ b) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
  filter_upwards [eventually_norm_gt_cobounded 1] with z hz
  rw [one_mul, norm_zpow, norm_zpow]
  exact zpow_le_zpow_right₀ hz.le hab

private lemma isBigO_const_mul_zpow_cobounded (c : ℂ) {a b : ℤ} (hab : a ≤ b) :
    (fun z : ℂ ↦ c * z ^ a) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ b) :=
  (isBigO_zpow_cobounded hab).const_mul_left c

private lemma isBigO_mul_cobounded {f g : ℂ → ℂ} {a b c : ℤ} (hab : a + b ≤ c)
    (hf : f =O[cobounded ℂ] (fun z : ℂ ↦ z ^ a))
    (hg : g =O[cobounded ℂ] (fun z : ℂ ↦ z ^ b)) :
    (fun z : ℂ ↦ f z * g z) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ c) := by
  refine (hf.mul hg).trans ?_
  have h1 : (fun z : ℂ ↦ z ^ a * z ^ b) =ᶠ[cobounded ℂ] (fun z : ℂ ↦ z ^ (a + b)) := by
    filter_upwards [eventually_ne_zero_cobounded] with z hz0
    rw [← zpow_add₀ hz0]
  exact (isBigO_zpow_cobounded hab).congr' h1.symm (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma matrix3_det_continuousOn {M : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {s : Set ℂ}
    (hM : ContinuousOn M s) : ContinuousOn (fun z ↦ (M z).det) s := by
  have hE : ∀ i j : Fin 3, ContinuousOn (fun z ↦ M z i j) s := fun i j ↦
    continuousOn_pi.mp (continuousOn_pi.mp hM i) j
  simp_rw [Matrix.det_fin_three]
  exact (((((((hE 0 0).mul (hE 1 1)).mul (hE 2 2)).sub
    (((hE 0 0).mul (hE 1 2)).mul (hE 2 1))).sub
    (((hE 0 1).mul (hE 1 0)).mul (hE 2 2))).add
    (((hE 0 1).mul (hE 1 2)).mul (hE 2 0))).add
    (((hE 0 2).mul (hE 1 0)).mul (hE 2 1))).sub
    (((hE 0 2).mul (hE 1 1)).mul (hE 2 0))

private lemma matrix3_adjugate_continuousOn {M : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {s : Set ℂ}
    (hM : ContinuousOn M s) : ContinuousOn (fun z ↦ (M z).adjugate) s := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  simp_rw [Matrix.adjugate_apply]
  refine matrix3_det_continuousOn (continuousOn_pi.mpr fun a ↦ continuousOn_pi.mpr fun b ↦ ?_)
  by_cases ha : a = j
  · subst ha; simpa only [Matrix.updateRow_self] using continuousOn_const
  · simpa only [Matrix.updateRow_ne ha] using continuousOn_pi.mp (continuousOn_pi.mp hM a) b

private lemma matrix3_adjugate_differentiableOn {M : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {s : Set ℂ}
    (hM : ∀ i j : Fin 3, DifferentiableOn ℂ (fun z ↦ M z i j) s) (i j : Fin 3) :
    DifferentiableOn ℂ (fun z ↦ (M z).adjugate i j) s := by
  have hdet : ∀ {N : ℂ → Matrix (Fin 3) (Fin 3) ℂ},
      (∀ a b : Fin 3, DifferentiableOn ℂ (fun z ↦ N z a b) s) →
      DifferentiableOn ℂ (fun z ↦ (N z).det) s := fun hN ↦ by
    simp_rw [Matrix.det_fin_three]
    exact (((((((hN 0 0).mul (hN 1 1)).mul (hN 2 2)).sub
      (((hN 0 0).mul (hN 1 2)).mul (hN 2 1))).sub
      (((hN 0 1).mul (hN 1 0)).mul (hN 2 2))).add
      (((hN 0 1).mul (hN 1 2)).mul (hN 2 0))).add
      (((hN 0 2).mul (hN 1 0)).mul (hN 2 1))).sub
      (((hN 0 2).mul (hN 1 1)).mul (hN 2 0))
  simp_rw [Matrix.adjugate_apply]
  refine hdet fun a b ↦ ?_
  by_cases ha : a = j
  · subst ha; simpa only [Matrix.updateRow_self] using differentiableOn_const _
  · simpa only [Matrix.updateRow_ne ha] using hM a b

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

private lemma matrix_inv_eq_adjugate_of_det_eq_one {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hdet : A.det = 1) : A⁻¹ = A.adjugate :=
  Matrix.inv_eq_right_inv (by rw [Matrix.mul_adjugate, hdet, one_smul])

private lemma isBigO_adjugate_one_of_isBigO_one {M : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (hM : ∀ i j : Fin 3, (fun z : ℂ ↦ M z i j) =O[cobounded ℂ] (fun _ : ℂ ↦ (1 : ℂ))) :
    ∀ i j : Fin 3, (fun z : ℂ ↦ (M z).adjugate i j) =O[cobounded ℂ] (fun _ : ℂ ↦ (1 : ℂ)) := by
  intro i j
  have hE : ∀ a b : Fin 3,
      (fun z : ℂ ↦ (M z).updateRow j (Pi.single i (1 : ℂ)) a b) =O[cobounded ℂ]
        (fun _ : ℂ ↦ (1 : ℂ)) := fun a b ↦ by
    by_cases ha : a = j
    · subst ha; simp only [Matrix.updateRow_self, Pi.single_apply]
      split_ifs
      · simpa using isBigO_const_mul_zpow_cobounded (1 : ℂ) (le_refl (0 : ℤ))
      · exact Asymptotics.isBigO_zero _ _
    · simp only [Matrix.updateRow_ne ha]; exact hM a b
  have hmul : ∀ {f g h : ℂ → ℂ},
      f =O[cobounded ℂ] (fun _ : ℂ ↦ (1 : ℂ)) →
      g =O[cobounded ℂ] (fun _ : ℂ ↦ (1 : ℂ)) →
      h =O[cobounded ℂ] (fun _ : ℂ ↦ (1 : ℂ)) →
      (fun z ↦ f z * g z * h z) =O[cobounded ℂ] (fun _ : ℂ ↦ (1 : ℂ)) := fun hf hg hh ↦ by
    simpa only [mul_one] using (hf.mul hg).mul hh
  simp_rw [Matrix.adjugate_apply, Matrix.det_fin_three]
  exact ((((((hmul (hE 0 0) (hE 1 1) (hE 2 2)).sub (hmul (hE 0 0) (hE 1 2) (hE 2 1))).sub
    (hmul (hE 0 1) (hE 1 0) (hE 2 2))).add (hmul (hE 0 1) (hE 1 2) (hE 2 0))).add
    (hmul (hE 0 2) (hE 1 0) (hE 2 1))).sub (hmul (hE 0 2) (hE 1 1) (hE 2 0)))

private lemma bdry_det_eq_one_of_isYRHPSolutionCore {w : ℂ → ℂ} {m : ℕ} {r : ℤ}
    {Y Yp Ym : ℂ → Matrix (Fin 3) (Fin 3) ℂ} (hY : IsYRHPSolutionCore w m r Y)
    (hYp_c : ContinuousOn Yp (closedBall (0 : ℂ) 1)) (hYp_e : EqOn Yp Y (ball (0 : ℂ) 1))
    (hYm_c : ContinuousOn Ym (ball (0 : ℂ) 1)ᶜ) (hYm_e : EqOn Ym Y (closedBall (0 : ℂ) 1)ᶜ) :
    (∀ z ∉ sphere (0 : ℂ) 1, (Y z).det = 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, (Yp z).det = 1) ∧
      (∀ z ∈ (ball (0 : ℂ) 1)ᶜ, (Ym z).det = 1) := by
  have hYdet := isYRHPSolutionCore_det_eq_one hY
  refine ⟨hYdet, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [mem_closedBall_zero_iff] at hz
    rcases eq_or_lt_of_le hz with h1 | hlt
    · let seq : ℕ → ℂ := fun n ↦ (((1 : ℝ) - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * z
      have hseq_mem : ∀ n : ℕ, seq n ∈ ball (0 : ℂ) 1 := fun n ↦ by
        have hpos : (0 : ℝ) ≤ 1 - ((n : ℝ) + 2)⁻¹ := by
          have : ((n : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          linarith
        have hlt1 : 1 - ((n : ℝ) + 2)⁻¹ < 1 := by
          have : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
          linarith
        dsimp only [seq]
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos, h1, mul_one]
        exact hlt1
      have hseq_lim : Tendsto seq atTop (nhds z) := by
        have ht0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (nhds (1 : ℝ)) := by
          simpa using tendsto_const_nhds.sub ht0
        simpa [seq] using (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul_const z
      have hcont : ContinuousWithinAt (fun w ↦ (Yp w).det) (closedBall (0 : ℂ) 1) z :=
        (matrix3_det_continuousOn hYp_c) z (mem_closedBall_zero_iff.mpr h1.le)
      have hdet_lim : Tendsto (fun n ↦ (Yp (seq n)).det) atTop (nhds (Yp z).det) :=
        hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
          (Filter.Eventually.of_forall fun n ↦ ball_subset_closedBall (hseq_mem n)))
      have hdet_const : Tendsto (fun n ↦ (Yp (seq n)).det) atTop (nhds 1) := by
        refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
        dsimp only
        rw [hYp_e (hseq_mem n), hYdet _ (fun hs ↦
          (mem_ball_zero_iff.mp (hseq_mem n)).ne (mem_sphere_zero_iff_norm.mp hs))]
      exact tendsto_nhds_unique hdet_lim hdet_const
    · have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hlt
      rw [hYp_e hzb, hYdet z (by simp [hlt.ne])]
  · rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
    rcases eq_or_lt_of_le hz with h1 | hgt
    · let seq : ℕ → ℂ := fun n ↦ (((1 : ℝ) + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * z
      have hseq_mem : ∀ n : ℕ, seq n ∈ (closedBall (0 : ℂ) 1)ᶜ := fun n ↦ by
        have hpos : (0 : ℝ) < 1 + ((n : ℝ) + 1)⁻¹ := by positivity
        have hgt1 : 1 < 1 + ((n : ℝ) + 1)⁻¹ := by
          have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
          linarith
        dsimp only [seq]
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hpos.le, ← h1, mul_one]
        exact hgt1
      have hseq_lim : Tendsto seq atTop (nhds z) := by
        have ht0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (nhds (1 : ℝ)) := by
          simpa using tendsto_const_nhds.add ht0
        simpa [seq] using (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul_const z
      have hcont : ContinuousWithinAt (fun w ↦ (Ym w).det) (ball (0 : ℂ) 1)ᶜ z :=
        (matrix3_det_continuousOn hYm_c) z (by
          rw [mem_compl_iff, mem_ball_zero_iff, not_lt]; exact h1.le)
      have hdet_lim : Tendsto (fun n ↦ (Ym (seq n)).det) atTop (nhds (Ym z).det) :=
        hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
          (Filter.Eventually.of_forall fun n ↦
            compl_subset_compl.mpr ball_subset_closedBall (hseq_mem n)))
      have hdet_const : Tendsto (fun n ↦ (Ym (seq n)).det) atTop (nhds 1) := by
        refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
        have hgt' : 1 < ‖seq n‖ := by
          have hm := hseq_mem n; rwa [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hm
        dsimp only
        rw [hYm_e (hseq_mem n), hYdet _ (by simp [hgt'.ne'])]
      exact tendsto_nhds_unique hdet_lim hdet_const
    · have hzc : z ∈ (closedBall (0 : ℂ) 1)ᶜ := by
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; exact hgt
      rw [hYm_e hzc, hYdet z (by simp [hgt.ne'])]

private lemma infinite_ball_diff_zero :
    Set.Infinite {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ z ≠ 0} := by
  let f : ℕ → ℂ := fun n ↦ ((n + 2 : ℕ) : ℂ)⁻¹
  have hinj : Function.Injective f := fun a b hab ↦ by
    have h := congrArg (fun z : ℂ ↦ z⁻¹) hab
    simp only [f, inv_inv] at h
    exact by have := Nat.cast_injective (R := ℂ) h; omega
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro z ⟨n, rfl⟩
  have hnorm : ‖((n + 2 : ℕ) : ℂ)‖ = (n : ℝ) + 2 := by
    rw [Complex.norm_natCast]; push_cast; ring
  refine ⟨?_, inv_ne_zero (by norm_cast)⟩
  rw [mem_ball_zero_iff, norm_inv, hnorm, inv_lt_one_iff₀]
  right; linarith

private lemma polynomial_eq_of_eval_compl_sphere_ne_zero {P Q : Polynomial ℂ}
    (h : ∀ z ∉ sphere (0 : ℂ) 1, z ≠ 0 → P.eval z = Q.eval z) : P = Q := by
  refine Polynomial.eq_of_infinite_eval_eq P Q (infinite_ball_diff_zero.mono fun z hz ↦ ?_)
  exact h z (fun hs ↦ (mem_ball_zero_iff.mp hz.1).ne (mem_sphere_zero_iff_norm.mp hs)) hz.2

end Helpers

/-! ### Polynomial Representation of `matrixPsi` (`GW2.tex:4318--4470`) -/

section MatrixPsiPolynomial

/-- Explicit quadratic matrix polynomial $\boldsymbol{\Psi}_m(z)$ matching
`matrixPsi Y1 Y0 z` (`GW2.tex:4465--4470`). -/
noncomputable def matrixPsiPoly (Y2_1 Y2_0 : Matrix (Fin 3) (Fin 3) ℂ) (z : ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    let d : Fin 3 → Fin 3 → ℂ := fun a b ↦ Y2_1 a b - Y2_0 a b
    match i, j with
    | 0, 0 => z ^ 2 + d 0 0
    | 0, 1 => d 0 1
    | 0, 2 => -Y2_0 0 2
    | 1, 0 => d 1 0
    | 1, 1 => z ^ 2 + d 1 1
    | 1, 2 => -Y2_0 1 2
    | 2, 0 => Y2_1 2 0
    | 2, 1 => Y2_1 2 1
    | 2, 2 => 1

/-- Definitional formula for `matrixPsiPoly`. -/
theorem matrixPsiPoly_def (Y2_1 Y2_0 : Matrix (Fin 3) (Fin 3) ℂ) (z : ℂ) :
    matrixPsiPoly Y2_1 Y2_0 z = Matrix.of fun i j : Fin 3 ↦
      let d : Fin 3 → Fin 3 → ℂ := fun a b ↦ Y2_1 a b - Y2_0 a b
      match i, j with
      | 0, 0 => z ^ 2 + d 0 0
      | 0, 1 => d 0 1
      | 0, 2 => -Y2_0 0 2
      | 1, 0 => d 1 0
      | 1, 1 => z ^ 2 + d 1 1
      | 1, 2 => -Y2_0 1 2
      | 2, 0 => Y2_1 2 0
      | 2, 1 => Y2_1 2 1
      | 2, 2 => 1 := by
  unfold matrixPsiPoly; rfl

/-- Entrywise evaluation of `matrixPsiPoly`. -/
@[simp, grind =] theorem matrixPsiPoly_apply (Y2_1 Y2_0 : Matrix (Fin 3) (Fin 3) ℂ) (z : ℂ)
    (i j : Fin 3) :
    matrixPsiPoly Y2_1 Y2_0 z i j =
      let d : Fin 3 → Fin 3 → ℂ := fun a b ↦ Y2_1 a b - Y2_0 a b
      match i, j with
      | 0, 0 => z ^ 2 + d 0 0
      | 0, 1 => d 0 1
      | 0, 2 => -Y2_0 0 2
      | 1, 0 => d 1 0
      | 1, 1 => z ^ 2 + d 1 1
      | 1, 2 => -Y2_0 1 2
      | 2, 0 => Y2_1 2 0
      | 2, 1 => Y2_1 2 1
      | 2, 2 => 1 := by
  unfold matrixPsiPoly; rfl

private noncomputable def diagZ2Z2One (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦ if i = j then (if i = 2 then 1 else z ^ 2) else 0

private lemma matrixPsiPoly_lead_asymptotic (Y2_1 Y2_0 : Matrix (Fin 3) (Fin 3) ℂ) :
    ∀ i j : Fin 3,
      (fun z : ℂ ↦
        ((1 + z⁻¹ • matrixY1Inf + z ^ (-2 : ℤ) • Y2_1) * diagZ2Z2One z -
          matrixPsiPoly Y2_1 Y2_0 z * (1 + z⁻¹ • matrixY1Inf + z ^ (-2 : ℤ) • Y2_0)) i j)
        =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-1 : ℤ)) := by
  let M1 (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := 1 + z⁻¹ • matrixY1Inf + z ^ (-2 : ℤ) • Y2_1
  let M0 (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := 1 + z⁻¹ • matrixY1Inf + z ^ (-2 : ℤ) • Y2_0
  let P0 : Matrix (Fin 3) (Fin 3) ℂ := matrixPsiPoly Y2_1 Y2_0 0
  let E3 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j : Fin 3 ↦ if i = 2 ∧ j = 2 then 1 else 0
  let A : Matrix (Fin 3) (Fin 3) ℂ := -(P0 * matrixY1Inf)
  let B : Matrix (Fin 3) (Fin 3) ℂ := Y2_1 * E3 - P0 * Y2_0
  have hid : ∀ z : ℂ, z ≠ 0 →
      M1 z * diagZ2Z2One z - matrixPsiPoly Y2_1 Y2_0 z * M0 z =
        z⁻¹ • A + z ^ (-2 : ℤ) • B := fun z hz0 ↦ by
    have hzinv2 : z ^ (-2 : ℤ) = (z ^ 2)⁻¹ := by rw [zpow_neg, zpow_two, sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [M1, M0, P0, E3, A, B, diagZ2Z2One, matrixPsiPoly_apply, Matrix.sub_apply,
        Matrix.add_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.of_apply, matrixY1Inf_apply, Fin.sum_univ_three, smul_eq_mul, hzinv2, Fin.isValue,
        Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, ite_true, ite_false,
        and_true, and_false, false_and, true_and, one_mul, mul_one, mul_zero, add_zero,
        zero_add, neg_zero, zero_sub, mul_neg, neg_mul,
        OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
        zero_pow (by decide : 2 ≠ 0)]
       norm_num; field_simp [hz0]; ring)
  intro i j
  have ha : (fun z : ℂ ↦ A i j * z⁻¹) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-1 : ℤ)) := by
    simpa only [zpow_neg_one] using isBigO_const_mul_zpow_cobounded (A i j) (le_refl (-1 : ℤ))
  have hb : (fun z : ℂ ↦ B i j * z ^ (-2 : ℤ)) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-1 : ℤ)) :=
    isBigO_const_mul_zpow_cobounded (B i j) (by norm_num : (-2 : ℤ) ≤ -1)
  refine (ha.add hb).congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ne_zero_cobounded] with z hz0
  have he := congrFun (congrFun (hid z hz0) i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at he
  rw [he]; ring

/-- Polynomial form Eq. (262) (`GW2.tex:4465--4470`): for any core solutions `Y0` (at
degree index `m`) and `Y1` (at `m + 1`) having `O(z^{-3})` infinity expansions with subleading
matrices `Y2_0` and `Y2_1`, `matrixPsi Y1 Y0 z = matrixPsiPoly Y2_1 Y2_0 z` for all
`z ∉ Metric.sphere 0 1`. -/
theorem matrixPsi_eq_matrixPsiPoly {w : ℂ → ℂ} {m : ℕ} {r : ℤ}
    {Y0 Y1 : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {Y2_0 Y2_1 : Matrix (Fin 3) (Fin 3) ℂ}
    (hY0 : IsYRHPSolutionCore w m r Y0) (hY1 : IsYRHPSolutionCore w (m + 1) r Y1)
    (hO0 : ∀ i j : Fin 3,
      (fun z : ℂ ↦ (Y0 z * (matrixLambda m z)⁻¹ -
        (1 + z⁻¹ • matrixY1Inf + z ^ (-2 : ℤ) • Y2_0)) i j)
        =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-3 : ℤ)))
    (hO1 : ∀ i j : Fin 3,
      (fun z : ℂ ↦ (Y1 z * (matrixLambda (m + 1) z)⁻¹ -
        (1 + z⁻¹ • matrixY1Inf + z ^ (-2 : ℤ) • Y2_1)) i j)
        =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-3 : ℤ))) :
    ∀ z ∉ sphere (0 : ℂ) 1, matrixPsi Y1 Y0 z = matrixPsiPoly Y2_1 Y2_0 z := by
  have hY0' := hY0; have hY1' := hY1
  rw [IsYRHPSolutionCore_def] at hY0' hY1'
  rcases hY0' with ⟨_, hdiff0, ⟨Y0p, Y0m, hY0p_c, hY0p_e, hY0m_c, hY0m_e, hj0⟩, _⟩
  rcases hY1' with ⟨_, hdiff1, ⟨Y1p, Y1m, hY1p_c, hY1p_e, hY1m_c, hY1m_e, hj1⟩, _⟩
  obtain ⟨hdet0, hdet0p, hdet0m⟩ :=
    bdry_det_eq_one_of_isYRHPSolutionCore hY0 hY0p_c hY0p_e hY0m_c hY0m_e
  let D4 (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j : Fin 3 ↦ if i = j then (if i = 2 then z ^ 4 else 1) else 0
  have hD4_diff : ∀ i j : Fin 3, DifferentiableOn ℂ (fun z ↦ D4 z i j) (sphere (0 : ℂ) 1)ᶜ := by
    intro i j; fin_cases i <;> fin_cases j <;> simp only [D4, Matrix.of_apply] <;>
      first | exact differentiableOn_const _ | exact (differentiable_pow 4).differentiableOn
  have hD4_cont : Continuous D4 := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [D4, Matrix.of_apply] <;>
      first | exact continuous_const | exact continuous_pow 4
  let Ψp (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := Y1p z * D4 z * (Y0p z).adjugate
  let Ψm (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := Y1m z * D4 z * (Y0m z).adjugate
  have hΨ_diff : ∀ i j : Fin 3,
      DifferentiableOn ℂ (fun z ↦ matrixPsi Y1 Y0 z i j) (sphere (0 : ℂ) 1)ᶜ := by
    have hinv_diff : ∀ i j : Fin 3,
        DifferentiableOn ℂ (fun z ↦ (Y0 z)⁻¹ i j) (sphere (0 : ℂ) 1)ᶜ := fun i j ↦
      (matrix3_adjugate_differentiableOn hdiff0 i j).congr fun z hz ↦ by
        simp [matrix_inv_eq_adjugate_of_det_eq_one (hdet0 z hz)]
    have hmul_diff := matrix_mul_differentiableOn
      (matrix_mul_differentiableOn hdiff1 hD4_diff) hinv_diff
    intro i j
    exact (hmul_diff i j).congr fun z _ ↦ by rw [matrixPsi_def]
  have hΨp_cont : ContinuousOn Ψp (closedBall (0 : ℂ) 1) :=
    matrix_mul_continuousOn (matrix_mul_continuousOn hY1p_c hD4_cont.continuousOn)
      (matrix3_adjugate_continuousOn hY0p_c)
  have hΨm_cont : ContinuousOn Ψm (ball (0 : ℂ) 1)ᶜ :=
    matrix_mul_continuousOn (matrix_mul_continuousOn hY1m_c hD4_cont.continuousOn)
      (matrix3_adjugate_continuousOn hY0m_c)
  have hΨp_eq : EqOn Ψp (matrixPsi Y1 Y0) (ball (0 : ℂ) 1) := fun z hz ↦ by
    have hzs : z ∉ sphere (0 : ℂ) 1 := fun hs ↦
      (mem_ball_zero_iff.mp hz).ne (mem_sphere_zero_iff_norm.mp hs)
    dsimp only [Ψp]
    rw [hY1p_e hz, hY0p_e hz, ← matrix_inv_eq_adjugate_of_det_eq_one (hdet0 z hzs), matrixPsi_def]
  have hΨm_eq : EqOn Ψm (matrixPsi Y1 Y0) (closedBall (0 : ℂ) 1)ᶜ := fun z hz ↦ by
    have hgt : 1 < ‖z‖ := by rwa [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
    have hzs : z ∉ sphere (0 : ℂ) 1 := by simp [hgt.ne']
    dsimp only [Ψm]
    rw [hY1m_e hz, hY0m_e hz, ← matrix_inv_eq_adjugate_of_det_eq_one (hdet0 z hzs), matrixPsi_def]
  have hΨjump : ∀ ζ ∈ sphere (0 : ℂ) 1, Ψp ζ = Ψm ζ := fun ζ hζ ↦ by
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hζ]; exact zero_lt_one)
    have hζp : ζ ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp hζ).le
    have hζm : ζ ∈ (ball (0 : ℂ) 1)ᶜ := by
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt]; exact (mem_sphere_zero_iff_norm.mp hζ).ge
    have hinv_p : (Y0p ζ).adjugate = (Y0p ζ)⁻¹ :=
      (matrix_inv_eq_adjugate_of_det_eq_one (hdet0p ζ hζp)).symm
    have hinv_m : (Y0m ζ).adjugate = (Y0m ζ)⁻¹ :=
      (matrix_inv_eq_adjugate_of_det_eq_one (hdet0m ζ hζm)).symm
    have hJinv : jumpMatrixY w m r ζ * (jumpMatrixY w m r ζ)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (by rw [jumpMatrixY_det]; exact isUnit_one)
    have hinv_prod : (Y0m ζ * jumpMatrixY w m r ζ)⁻¹ = (jumpMatrixY w m r ζ)⁻¹ * (Y0m ζ)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (jumpMatrixY w m r ζ), hJinv, Matrix.one_mul,
        Matrix.mul_nonsing_inv _ (by rw [hdet0m ζ hζm]; exact isUnit_one)]
    have hJD : jumpMatrixY w (m + 1) r ζ * D4 ζ = D4 ζ * jumpMatrixY w m r ζ := by
      have hj1 : jumpJ1 w (m + 1) r ζ * ζ ^ 4 = jumpJ1 w m r ζ := by
        rw [jumpJ1_def, jumpJ1_def, mul_right_comm, ← zpow_natCast ζ 4, ← zpow_add₀ hζ0]
        congr 2; push_cast; ring
      have hj2 : jumpJ2 w (m + 1) r ζ * ζ ^ 4 = jumpJ2 w m r ζ := by
        rw [jumpJ2_def, jumpJ2_def, mul_assoc _ (w (-ζ)) (ζ ^ 4), mul_comm (w (-ζ)) (ζ ^ 4),
          ← mul_assoc, mul_assoc _ (ζ ^ _) (ζ ^ 4), ← zpow_natCast ζ 4, ← zpow_add₀ hζ0]
        congr 2; push_cast; ring
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, jumpMatrixY_apply, D4, hj1, hj2, Fin.isValue]
    dsimp only [Ψp, Ψm]
    rw [hinv_p, hinv_m, hj1 ζ hζ, hj0 ζ hζ, hinv_prod, Matrix.mul_assoc (Y1m ζ), hJD]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (jumpMatrixY w m r ζ), hJinv, Matrix.one_mul]
  let Ψ_ent : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun z ↦ if ‖z‖ ≤ 1 then Ψp z else Ψm z
  have hΨ_ent : (∀ i j : Fin 3, Differentiable ℂ (fun z ↦ Ψ_ent z i j)) ∧
      (∀ z ∉ sphere (0 : ℂ) 1, Ψ_ent z = matrixPsi Y1 Y0 z) := by
    have hent : ∀ i j : Fin 3, Differentiable ℂ (fun z ↦ Ψ_ent z i j) ∧
        EqOn (fun z ↦ Ψ_ent z i j) (fun z ↦ matrixPsi Y1 Y0 z i j) (sphere (0 : ℂ) 1)ᶜ :=
      fun i j ↦ by
        have hp := Complex.differentiable_piecewise_sphere (hΨ_diff i j)
          (continuousOn_pi.mp (continuousOn_pi.mp hΨp_cont i) j)
          (fun z hz ↦ congrFun (congrFun (hΨp_eq hz) i) j)
          (continuousOn_pi.mp (continuousOn_pi.mp hΨm_cont i) j)
          (fun z hz ↦ congrFun (congrFun (hΨm_eq hz) i) j)
          (fun ζ hζ ↦ congrFun (congrFun (hΨjump ζ hζ) i) j)
        have heq : (fun z ↦ if ‖z‖ ≤ 1 then Ψp z i j else Ψm z i j) =
            (fun z ↦ Ψ_ent z i j) := by
          ext z; dsimp only [Ψ_ent]; split_ifs <;> rfl
        rwa [heq] at hp
    exact ⟨fun i j ↦ (hent i j).1, fun z hz ↦ by ext i j; exact (hent i j).2 hz⟩
  let D : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun z ↦ Ψ_ent z - matrixPsiPoly Y2_1 Y2_0 z
  have hD_diff : ∀ i j : Fin 3, Differentiable ℂ (fun z ↦ D z i j) := fun i j ↦ by
    have hP_diff : Differentiable ℂ (fun z ↦ matrixPsiPoly Y2_1 Y2_0 z i j) := by
      fin_cases i <;> fin_cases j <;> simp only [matrixPsiPoly_apply, Fin.isValue] <;>
        first
        | exact (differentiable_pow 2).add (differentiable_const _)
        | exact differentiable_const _
    exact (hΨ_ent.1 i j).sub hP_diff
  let W0 : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun z ↦ Y0 z * (matrixLambda m z)⁻¹
  let W1 : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun z ↦ Y1 z * (matrixLambda (m + 1) z)⁻¹
  let M0 : ℂ → Matrix (Fin 3) (Fin 3) ℂ :=
    fun z ↦ 1 + z⁻¹ • matrixY1Inf + z ^ (-2 : ℤ) • Y2_0
  let M1 : ℂ → Matrix (Fin 3) (Fin 3) ℂ :=
    fun z ↦ 1 + z⁻¹ • matrixY1Inf + z ^ (-2 : ℤ) • Y2_1
  let R0 : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun z ↦ W0 z - M0 z
  let R1 : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun z ↦ W1 z - M1 z
  have hDW0_eq : ∀ z ∉ sphere (0 : ℂ) 1, z ≠ 0 →
      D z * W0 z = W1 z * diagZ2Z2One z - matrixPsiPoly Y2_1 Y2_0 z * W0 z := fun z hzs hz0 ↦ by
    have hΨz : Ψ_ent z = matrixPsi Y1 Y0 z := hΨ_ent.2 z hzs
    have hY0inv : (Y0 z)⁻¹ * Y0 z = 1 :=
      Matrix.nonsing_inv_mul _ (by rw [hdet0 z hzs]; exact isUnit_one)
    have hD4L : D4 z * (matrixLambda m z)⁻¹ = (matrixLambda (m + 1) z)⁻¹ * diagZ2Z2One z := by
      have h00 : (z ^ (2 * (m : ℤ)))⁻¹ = (z ^ (2 * ((m + 1 : ℕ) : ℤ)))⁻¹ * z ^ 2 := by
        rw [← zpow_neg, ← zpow_neg, ← zpow_natCast z 2, ← zpow_add₀ hz0]
        congr 1; push_cast; ring
      have h11 : z ^ (-(2 * (m : ℤ)) + 2) = z ^ (-(2 * ((m : ℤ) + 1)) + 2) * z ^ 2 := by
        rw [← zpow_natCast z 2, ← zpow_add₀ hz0]; congr 1; ring
      have h22 : z ^ 4 * z ^ (4 * (m : ℤ) - 2) = z ^ (4 * ((m + 1 : ℕ) : ℤ) - 2) := by
        rw [← zpow_natCast z 4, ← zpow_add₀ hz0]; congr 1; push_cast; ring
      rw [matrixLambda_inv m hz0, matrixLambda_inv (m + 1) hz0]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [D4, diagZ2Z2One, Matrix.mul_apply, h00, h11, h22]
    dsimp only [D, W0, W1]
    rw [sub_mul, hΨz, matrixPsi_def]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Y0 z)⁻¹ (Y0 z), hY0inv, Matrix.one_mul, hD4L]
  have hDW0_O : ∀ i j : Fin 3,
      (fun z : ℂ ↦ (D z * W0 z) i j) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-1 : ℤ)) := by
    have hR1D : ∀ i j : Fin 3,
        (fun z : ℂ ↦ (R1 z * diagZ2Z2One z) i j) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-1 : ℤ)) :=
      fun i j ↦ by
        have hD_O : ∀ k : Fin 3,
            (fun z : ℂ ↦ diagZ2Z2One z k j) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (2 : ℤ)) := fun k ↦ by
          fin_cases k <;> fin_cases j <;> simp only [diagZ2Z2One, Matrix.of_apply, Fin.isValue] <;>
            first
            | exact Asymptotics.isBigO_zero _ _
            | simpa using isBigO_const_mul_zpow_cobounded 1 (le_refl (2 : ℤ))
            | simpa using isBigO_const_mul_zpow_cobounded 1 (by norm_num : (0 : ℤ) ≤ 2)
        have hsum : (∑ k : Fin 3, fun z : ℂ ↦ R1 z i k * diagZ2Z2One z k j) =O[cobounded ℂ]
            (fun z : ℂ ↦ z ^ (-1 : ℤ)) :=
          Asymptotics.IsBigO.sum fun k _ ↦
            isBigO_mul_cobounded (a := -3) (b := 2) (by omega) (hO1 i k) (hD_O k)
        have heq : (fun z : ℂ ↦ (R1 z * diagZ2Z2One z) i j) =
            ∑ k : Fin 3, fun z : ℂ ↦ R1 z i k * diagZ2Z2One z k j := by
          ext z; simp [Matrix.mul_apply]
        rw [heq]; exact hsum
    have hPR0 : ∀ i j : Fin 3,
        (fun z : ℂ ↦ (matrixPsiPoly Y2_1 Y2_0 z * R0 z) i j) =O[cobounded ℂ]
          (fun z : ℂ ↦ z ^ (-1 : ℤ)) := fun i j ↦ by
      have hP_O : ∀ k : Fin 3,
          (fun z : ℂ ↦ matrixPsiPoly Y2_1 Y2_0 z i k) =O[cobounded ℂ]
            (fun z : ℂ ↦ z ^ (2 : ℤ)) := fun k ↦ by
        have hconst : ∀ c : ℂ, (fun _ : ℂ ↦ c) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (2 : ℤ)) :=
          fun c ↦ by simpa using isBigO_const_mul_zpow_cobounded c (by norm_num : (0 : ℤ) ≤ 2)
        have hsq : ∀ c : ℂ, (fun z : ℂ ↦ z ^ 2 + c) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (2 : ℤ)) :=
          fun c ↦
            (by simpa using isBigO_const_mul_zpow_cobounded 1 (le_refl (2 : ℤ)) :
              (fun z : ℂ ↦ z ^ 2) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (2 : ℤ))).add (hconst c)
        fin_cases i <;> fin_cases k <;> simp only [matrixPsiPoly_apply, Fin.isValue] <;>
          first | exact hsq _ | exact hconst _
      have hsum : (∑ k : Fin 3, fun z : ℂ ↦ matrixPsiPoly Y2_1 Y2_0 z i k * R0 z k j)
          =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-1 : ℤ)) :=
        Asymptotics.IsBigO.sum fun k _ ↦
          isBigO_mul_cobounded (a := 2) (b := -3) (by omega) (hP_O k) (hO0 k j)
      have heq : (fun z : ℂ ↦ (matrixPsiPoly Y2_1 Y2_0 z * R0 z) i j) =
          ∑ k : Fin 3, fun z : ℂ ↦ matrixPsiPoly Y2_1 Y2_0 z i k * R0 z k j := by
        ext z; simp [Matrix.mul_apply]
      rw [heq]; exact hsum
    intro i j
    have hsplit := ((matrixPsiPoly_lead_asymptotic Y2_1 Y2_0 i j).add (hR1D i j)).sub (hPR0 i j)
    refine hsplit.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_notMem_sphere_cobounded, eventually_ne_zero_cobounded]
      with z hzs hz0
    have hmat : M1 z * diagZ2Z2One z - matrixPsiPoly Y2_1 Y2_0 z * M0 z +
        R1 z * diagZ2Z2One z - matrixPsiPoly Y2_1 Y2_0 z * R0 z =
        W1 z * diagZ2Z2One z - matrixPsiPoly Y2_1 Y2_0 z * W0 z := by
      dsimp only [R0, R1]
      rw [sub_mul, mul_sub]; abel
    rw [hDW0_eq z hzs hz0, ← hmat]
    simp only [M1, M0, Matrix.sub_apply, Matrix.add_apply]
  have hW0_O : ∀ i j : Fin 3,
      (fun z : ℂ ↦ W0 z i j) =O[cobounded ℂ] (fun _ : ℂ ↦ (1 : ℂ)) := fun i j ↦ by
    have hM0_O : (fun z : ℂ ↦ M0 z i j) =O[cobounded ℂ] (fun _ : ℂ ↦ (1 : ℂ)) := by
      have h1 := isBigO_const_mul_zpow_cobounded ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)
        (le_refl (0 : ℤ))
      have h2 : (fun z : ℂ ↦ z⁻¹ * matrixY1Inf i j) =O[cobounded ℂ] (fun _ : ℂ ↦ (1 : ℂ)) := by
        have hc := isBigO_const_mul_zpow_cobounded (matrixY1Inf i j) (by norm_num : (-1 : ℤ) ≤ 0)
        simpa [zpow_neg_one, mul_comm] using hc
      have h3 : (fun z : ℂ ↦ z ^ (-2 : ℤ) * Y2_0 i j) =O[cobounded ℂ]
          (fun _ : ℂ ↦ (1 : ℂ)) := by
        have hc := isBigO_const_mul_zpow_cobounded (Y2_0 i j) (by norm_num : (-2 : ℤ) ≤ 0)
        simpa [mul_comm] using hc
      simpa [M0] using (h1.add h2).add h3
    have hR0_O : (fun z : ℂ ↦ R0 z i j) =O[cobounded ℂ] (fun _ : ℂ ↦ (1 : ℂ)) :=
      (hO0 i j).trans (by simpa using isBigO_zpow_cobounded (by norm_num : (-3 : ℤ) ≤ 0))
    simpa [R0] using hR0_O.add hM0_O
  have hadj_O := isBigO_adjugate_one_of_isBigO_one hW0_O
  have hD_O : ∀ i j : Fin 3,
      (fun z : ℂ ↦ D z i j) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-1 : ℤ)) := fun i j ↦ by
    have hsum : (∑ k : Fin 3, fun z : ℂ ↦ (D z * W0 z) i k * (W0 z).adjugate k j)
        =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-1 : ℤ)) :=
      Asymptotics.IsBigO.sum fun k _ ↦
        isBigO_mul_cobounded (a := -1) (b := 0) (by omega) (hDW0_O i k)
          (by simpa only [zpow_zero] using hadj_O k j)
    refine hsum.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_notMem_sphere_cobounded, eventually_ne_zero_cobounded]
      with z hzs hz0
    have hW0det : (W0 z).det = 1 := by
      dsimp only [W0]
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, matrixLambda_det m hz0, Ring.inverse_one,
        mul_one, hdet0 z hzs]
    have hprod : D z = (D z * W0 z) * (W0 z).adjugate := by
      rw [Matrix.mul_assoc, Matrix.mul_adjugate, hW0det, one_smul, Matrix.mul_one]
    conv_rhs => rw [hprod]
    simp [Matrix.mul_apply]
  have hD_zero : ∀ z : ℂ, D z = 0 := fun z ↦ by
    ext i j
    have hlim : Tendsto (fun w : ℂ ↦ D w i j) (cocompact ℂ) (nhds 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_zero_of_isBigO_zpow (by norm_num : (-1 : ℤ) < 0) (hD_O i j)
    exact (hD_diff i j).apply_eq_of_tendsto_cocompact z hlim
  intro z hz
  rw [← hΨ_ent.2 z hz]
  exact sub_eq_zero.mp (hD_zero z)

end MatrixPsiPolynomial

/-! ### Source Equation, Four-Term Recurrence, and Remark 4 (Eq. (287)) -/

section SourceEqnAndRHPFourTerm

private lemma diagZ4Inv_mul (z : ℂ) (hz : z ≠ 0) :
    (Matrix.of fun i j : Fin 3 ↦ if i = j then (if i = 2 then z ^ 4 else 1) else 0) *
      (Matrix.of fun i j : Fin 3 ↦ if i = j then (if i = 2 then z ^ (-4 : ℤ) else 1) else 0) =
      1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, mul_inv_cancel₀ (pow_ne_zero 4 hz)]

/-- Source equation Eq. (272) (`GW2.tex:4480--4495`) in `matrixY` form:
$\boldsymbol{A}_{m+1}^{-1}(r) \boldsymbol{\Xi}_{m+1}(z; r) = \boldsymbol{\Psi}_m(z)
\boldsymbol{A}_m^{-1}(r) \boldsymbol{\Xi}_m(z; r) \mathrm{diag}(1, 1, z^{-4})$ for
$z \notin \mathbb{T}$, $z \neq 0$. -/
theorem matrixY_succ_eq_matrixPsiPoly_mul {w : ℂ → ℂ} {r : ℤ} {m : ℕ} (hm : 1 ≤ m)
    {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (hD0 : detD (circleMoment w) r (2 * m) ≠ 0)
    (hD1 : detD (circleMoment w) r (2 * m - 1) ≠ 0)
    (hD2 : detD (circleMoment w) r (2 * m - 2) ≠ 0)
    (hDr2 : detD (circleMoment w) (r - 2) (2 * m - 1) ≠ 0)
    (hD0s : detD (circleMoment w) r (2 * m + 2) ≠ 0)
    (hD1s : detD (circleMoment w) r (2 * m + 1) ≠ 0)
    (hDr2s : detD (circleMoment w) (r - 2) (2 * m + 1) ≠ 0)
    {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) (hz0 : z ≠ 0) :
    (matrixA (circleMoment w) r (m + 1))⁻¹ * matrixXi w r (m + 1) z =
      matrixPsiPoly (matrixY2Exact w r (m + 1)) (matrixY2Exact w r m) z *
        (matrixA (circleMoment w) r m)⁻¹ * matrixXi w r m z *
        (Matrix.of fun i j : Fin 3 ↦ if i = j then (if i = 2 then z ^ (-4 : ℤ) else 1) else 0) := by
  have hw := circleIntegrable_of_holder hα hwH
  have hY0 := matrixY_isYRHPSolution hm hα hα1 hwH hD0 hD1 hD2 hDr2
  have hY1 := matrixY_isYRHPSolution (m := m + 1) (by omega) hα hα1 hwH
    (by simpa [mul_add] using hD0s) (by simpa [mul_add] using hD1s)
    (by simpa [mul_add] using hD0) (by simpa [mul_add] using hDr2s)
  have hO0 := matrixY_asymptotic_with_Y2 hw hm hD0 hD1 hD2 hDr2
  have hO1 := matrixY_asymptotic_with_Y2 hw (m := m + 1) (by omega)
    (by simpa [mul_add] using hD0s) (by simpa [mul_add] using hD1s)
    (by simpa [mul_add] using hD0) (by simpa [mul_add] using hDr2s)
  have hPsi := matrixPsi_eq_matrixPsiPoly hY0.toCore hY1.toCore hO0 hO1 z hz
  have hdet0 := isYRHPSolutionCore_det_eq_one hY0.toCore z hz
  have hY0inv : (matrixY w r m z)⁻¹ * matrixY w r m z = 1 :=
    Matrix.nonsing_inv_mul _ (by rw [hdet0]; exact isUnit_one)
  calc (matrixA (circleMoment w) r (m + 1))⁻¹ * matrixXi w r (m + 1) z
    _ = matrixY w r (m + 1) z := (matrixY_def w r (m + 1) z).symm
    _ = matrixY w r (m + 1) z *
          ((Matrix.of fun i j : Fin 3 ↦ if i = j then (if i = 2 then z ^ 4 else 1) else 0) *
          (Matrix.of fun i j : Fin 3 ↦
            if i = j then (if i = 2 then z ^ (-4 : ℤ) else 1) else 0)) := by
        rw [diagZ4Inv_mul z hz0, Matrix.mul_one]
    _ = matrixY w r (m + 1) z *
          (Matrix.of fun i j : Fin 3 ↦ if i = j then (if i = 2 then z ^ 4 else 1) else 0) *
          ((matrixY w r m z)⁻¹ * matrixY w r m z) *
          (Matrix.of fun i j : Fin 3 ↦
            if i = j then (if i = 2 then z ^ (-4 : ℤ) else 1) else 0) := by
        rw [hY0inv, Matrix.mul_one, Matrix.mul_assoc]
    _ = matrixPsi (matrixY w r (m + 1)) (matrixY w r m) z * matrixY w r m z *
          (Matrix.of fun i j : Fin 3 ↦
            if i = j then (if i = 2 then z ^ (-4 : ℤ) else 1) else 0) := by
        rw [matrixPsi_def]; simp only [Matrix.mul_assoc]
    _ = matrixPsiPoly (matrixY2Exact w r (m + 1)) (matrixY2Exact w r m) z *
          (matrixA (circleMoment w) r m)⁻¹ * matrixXi w r m z *
          (Matrix.of fun i j : Fin 3 ↦
            if i = j then (if i = 2 then z ^ (-4 : ℤ) else 1) else 0) := by
        rw [hPsi, matrixY_def]; simp only [Matrix.mul_assoc]

/-- Unnormalized form of Eq. (272) (`GW2.tex:4480--4495`):
$\boldsymbol{\Xi}_{m+1}(z; r) = \boldsymbol{A}_{m+1}(r) \boldsymbol{\Psi}_m(z)
\boldsymbol{A}_m(r)^{-1} \boldsymbol{\Xi}_m(z; r) \mathrm{diag}(1, 1, z^{-4})$ for
$z \notin \mathbb{T}$, $z \neq 0$. -/
theorem matrixXi_succ_eq_mul_matrixPsiPoly {w : ℂ → ℂ} {r : ℤ} {m : ℕ} (hm : 1 ≤ m)
    {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (hD0 : detD (circleMoment w) r (2 * m) ≠ 0)
    (hD1 : detD (circleMoment w) r (2 * m - 1) ≠ 0)
    (hD2 : detD (circleMoment w) r (2 * m - 2) ≠ 0)
    (hDr2 : detD (circleMoment w) (r - 2) (2 * m - 1) ≠ 0)
    (hD0s : detD (circleMoment w) r (2 * m + 2) ≠ 0)
    (hD1s : detD (circleMoment w) r (2 * m + 1) ≠ 0)
    (hDr2s : detD (circleMoment w) (r - 2) (2 * m + 1) ≠ 0)
    {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) (hz0 : z ≠ 0) :
    matrixXi w r (m + 1) z =
      matrixA (circleMoment w) r (m + 1) *
        matrixPsiPoly (matrixY2Exact w r (m + 1)) (matrixY2Exact w r m) z *
        (matrixA (circleMoment w) r m)⁻¹ * matrixXi w r m z *
        (Matrix.of fun i j : Fin 3 ↦ if i = j then (if i = 2 then z ^ (-4 : ℤ) else 1) else 0) := by
  have hg1 : gCoeff (circleMoment w) r (2 * m) ≠ 0 := by
    simpa [mul_add] using gCoeff_two_mul_sub_two_ne_zero (m := m + 1) (by omega)
      (by simpa [mul_add] using hDr2s) hD0
  have hAm1 : matrixA (circleMoment w) r (m + 1) * (matrixA (circleMoment w) r (m + 1))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (by rw [matrixA_det]; simpa [mul_add] using isUnit_iff_ne_zero.mpr hg1)
  have hY := matrixY_succ_eq_matrixPsiPoly_mul hm hα hα1 hwH hD0 hD1 hD2 hDr2 hD0s hD1s hDr2s hz hz0
  have hmul := congrArg (fun M ↦ matrixA (circleMoment w) r (m + 1) * M) hY
  rw [← Matrix.mul_assoc, hAm1, Matrix.one_mul] at hmul
  simpa only [Matrix.mul_assoc] using hmul

/-- Four-term recurrence relation Eq. (273) (`GW2.tex:4498--4506`) extracted
from the `(1, 0)` (1-indexed `(2, 1)`) entry of Eq. (272). -/
theorem rhp_four_term_recurrence {w : ℂ → ℂ} {r : ℤ} {m : ℕ} (hm : 1 ≤ m)
    {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (hD0 : detD (circleMoment w) r (2 * m) ≠ 0)
    (hD1 : detD (circleMoment w) r (2 * m - 1) ≠ 0)
    (hD2 : detD (circleMoment w) r (2 * m - 2) ≠ 0)
    (hDr2 : detD (circleMoment w) (r - 2) (2 * m - 1) ≠ 0)
    (hD0s : detD (circleMoment w) r (2 * m + 2) ≠ 0)
    (hD1s : detD (circleMoment w) r (2 * m + 1) ≠ 0)
    (hDr2s : detD (circleMoment w) (r - 2) (2 * m + 1) ≠ 0) :
    let mw := circleMoment w
    let Y2_0 := matrixY2Exact w r m
    let Y2_1 := matrixY2Exact w r (m + 1)
    let d21 := Y2_1 1 0 - Y2_0 1 0
    let d22 := Y2_1 1 1 - Y2_0 1 1
    let y23 := Y2_0 1 2
    polyP mw r (2 * m + 1) -
      Polynomial.C (gCoeff mw r (2 * m + 1) / gCoeff mw r (2 * m) + d21) *
        polyP mw r (2 * m) +
      (Polynomial.C (subLeadP mw r (2 * m) 1 * d21 - d22) - Polynomial.X ^ 2) *
        polyP mw r (2 * m - 1) +
      Polynomial.C ((d21 * (-subLeadP mw r (2 * m) 1 * gCoeff mw r (2 * m - 1) +
          gCoeff mw r (2 * m)) + gCoeff mw r (2 * m - 1) * d22 + y23) /
          gCoeff mw r (2 * m - 2)) *
        polyP mw r (2 * m - 2) +
      Polynomial.C (gCoeff mw r (2 * m - 1) / gCoeff mw r (2 * m - 2)) *
        Polynomial.X ^ 2 * polyP mw r (2 * m - 2) = 0 := by
  intro mw Y2_0 Y2_1 d21 d22 y23
  have hg0 : gCoeff mw r (2 * m - 2) ≠ 0 := gCoeff_two_mul_sub_two_ne_zero hm hDr2 hD2
  have hg1 : gCoeff mw r (2 * m) ≠ 0 := by
    simpa [mul_add] using gCoeff_two_mul_sub_two_ne_zero (m := m + 1) (by omega)
      (by simpa [mul_add] using hDr2s) hD0
  refine polynomial_eq_of_eval_compl_sphere_ne_zero fun z hz hz0 ↦ ?_
  have hsrc := congrFun (congrFun (matrixY_succ_eq_matrixPsiPoly_mul hm hα hα1 hwH
    hD0 hD1 hD2 hDr2 hD0s hD1s hDr2s hz hz0) 1) 0
  rw [matrixA_inv_eq hg0, matrixA_inv_eq (by simpa [mul_add] using hg1)] at hsrc
  simp only [Fin.isValue, Matrix.mul_apply, matrixAInv_apply, matrixXi_apply, Fin.sum_univ_three,
    zero_mul, one_mul, zero_add, Int.reduceNeg, zpow_neg, zpow_ofNat, matrixPsiPoly_apply,
    neg_mul, mul_one, mul_zero, add_zero, neg_zero, mul_neg, Matrix.of_apply, mul_ite,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.reduceEq] at hsrc
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) - 2 = 2 * m by omega] at hsrc
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
  have hfac : ((subLeadP mw r (2 * m) 1 * gCoeff mw r (2 * m - 1) - gCoeff mw r (2 * m)) /
        gCoeff mw r (2 * m - 2) * d21 -
      gCoeff mw r (2 * m - 1) / gCoeff mw r (2 * m - 2) * (z ^ 2 + d22) -
      y23 * (gCoeff mw r (2 * m - 2))⁻¹) =
      -((d21 * (-subLeadP mw r (2 * m) 1 * gCoeff mw r (2 * m - 1) + gCoeff mw r (2 * m)) +
          gCoeff mw r (2 * m - 1) * d22 + y23) / gCoeff mw r (2 * m - 2)) -
        gCoeff mw r (2 * m - 1) / gCoeff mw r (2 * m - 2) * z ^ 2 := by
    field_simp [hg0]; ring
  dsimp only [mw, Y2_0, Y2_1, d21, d22, y23] at hfac ⊢
  linear_combination hsrc + (polyP (circleMoment w) r (2 * m - 2)).eval z * hfac

/-- Remark 4 (Eq. (287)) (`GW2.tex:4605--4613`): extracting the `(2, 0)` (1-indexed `(3, 1)`)
entry of Eq. (272). -/
theorem rhp_aux_equation {w : ℂ → ℂ} {r : ℤ} {m : ℕ} (hm : 1 ≤ m)
    {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (hD0 : detD (circleMoment w) r (2 * m) ≠ 0)
    (hD1 : detD (circleMoment w) r (2 * m - 1) ≠ 0)
    (hD2 : detD (circleMoment w) r (2 * m - 2) ≠ 0)
    (hDr2 : detD (circleMoment w) (r - 2) (2 * m - 1) ≠ 0)
    (hD0s : detD (circleMoment w) r (2 * m + 2) ≠ 0)
    (hD1s : detD (circleMoment w) r (2 * m + 1) ≠ 0)
    (hDr2s : detD (circleMoment w) (r - 2) (2 * m + 1) ≠ 0) :
    let mw := circleMoment w
    let Y2_1 := matrixY2Exact w r (m + 1)
    Polynomial.C (gCoeff mw r (2 * m))⁻¹ * polyP mw r (2 * m) =
      Polynomial.C (Y2_1 2 0) * polyP mw r (2 * m) +
      Polynomial.C (Y2_1 2 1 - subLeadP mw r (2 * m) 1 * Y2_1 2 0) * polyP mw r (2 * m - 1) +
      Polynomial.C ((Y2_1 2 0 * (subLeadP mw r (2 * m) 1 * gCoeff mw r (2 * m - 1) -
          gCoeff mw r (2 * m)) - Y2_1 2 1 * gCoeff mw r (2 * m - 1) + 1) /
          gCoeff mw r (2 * m - 2)) * polyP mw r (2 * m - 2) := by
  intro mw Y2_1
  have hg0 : gCoeff mw r (2 * m - 2) ≠ 0 := gCoeff_two_mul_sub_two_ne_zero hm hDr2 hD2
  have hg1 : gCoeff mw r (2 * m) ≠ 0 := by
    simpa [mul_add] using gCoeff_two_mul_sub_two_ne_zero (m := m + 1) (by omega)
      (by simpa [mul_add] using hDr2s) hD0
  refine polynomial_eq_of_eval_compl_sphere_ne_zero fun z hz hz0 ↦ ?_
  have hsrc := congrFun (congrFun (matrixY_succ_eq_matrixPsiPoly_mul hm hα hα1 hwH
    hD0 hD1 hD2 hDr2 hD0s hD1s hDr2s hz hz0) 2) 0
  rw [matrixA_inv_eq hg0, matrixA_inv_eq (by simpa [mul_add] using hg1)] at hsrc
  simp only [Fin.isValue, Matrix.mul_apply, matrixAInv_apply, matrixXi_apply, Fin.sum_univ_three,
    zero_mul, add_zero, zero_add, Int.reduceNeg, zpow_neg, zpow_ofNat, matrixPsiPoly_apply,
    one_mul, mul_one, mul_zero, mul_neg, Matrix.of_apply, mul_ite, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Fin.reduceEq] at hsrc
  rw [show 2 * (m + 1) - 2 = 2 * m by omega] at hsrc
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  have hfac : (Y2_1 2 0 * ((subLeadP mw r (2 * m) 1 * gCoeff mw r (2 * m - 1) -
      gCoeff mw r (2 * m)) / gCoeff mw r (2 * m - 2)) +
      Y2_1 2 1 * (-gCoeff mw r (2 * m - 1) / gCoeff mw r (2 * m - 2)) +
      (gCoeff mw r (2 * m - 2))⁻¹) =
      (Y2_1 2 0 * (subLeadP mw r (2 * m) 1 * gCoeff mw r (2 * m - 1) - gCoeff mw r (2 * m)) -
        Y2_1 2 1 * gCoeff mw r (2 * m - 1) + 1) / gCoeff mw r (2 * m - 2) := by
    field_simp [hg0]; ring
  dsimp only [mw, Y2_1] at hfac ⊢
  linear_combination hsrc + (polyP (circleMoment w) r (2 * m - 2)).eval z * hfac

/-- Remark 4 (Eq. (287)) (`GW2.tex:4616`): explicit formula for
`matrixY2Exact w r (m + 1) 2 0`. -/
theorem matrixY2Exact_succ_20 (w : ℂ → ℂ) (r : ℤ) (m : ℕ) :
    matrixY2Exact w r (m + 1) 2 0 = (gCoeff (circleMoment w) r (2 * m))⁻¹ := by
  simp [matrixY2Exact_apply, show 2 * (m + 1) - 2 = 2 * m by omega]

/-- Remark 4 (Eq. (287)) (`GW2.tex:4617`): explicit formula for
`matrixY2Exact w r (m + 1) 2 1`. -/
theorem matrixY2Exact_succ_21 (w : ℂ → ℂ) (r : ℤ) (m : ℕ) :
    matrixY2Exact w r (m + 1) 2 1 =
      subLeadP (circleMoment w) r (2 * m) 1 / gCoeff (circleMoment w) r (2 * m) := by
  simp [matrixY2Exact_apply, show 2 * (m + 1) - 2 = 2 * m by omega]

/-- Remark 4 (Eq. (287)) (`GW2.tex:4614--4622`): matching the leading `z^(2m)` and
`z^(2m-1)` coefficients in Eq. (287) recovers `Y2_1 2 0 = (gCoeff ... (2*m))⁻¹`,
`Y2_1 2 1 = subLeadP ... (2*m) 1 / gCoeff ... (2*m)`, and forces the `P_{2m-2}` coefficient to
vanish. -/
theorem rhp_aux_equation_coeff_match {w : ℂ → ℂ} {r : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hD0 : detD (circleMoment w) r (2 * m) ≠ 0)
    (hD1 : detD (circleMoment w) r (2 * m - 1) ≠ 0)
    (hD2 : detD (circleMoment w) r (2 * m - 2) ≠ 0)
    (hDr2 : detD (circleMoment w) (r - 2) (2 * m - 1) ≠ 0)
    (hDr2s : detD (circleMoment w) (r - 2) (2 * m + 1) ≠ 0)
    {Y2_1 : Matrix (Fin 3) (Fin 3) ℂ}
    (haux :
      let mw := circleMoment w
      Polynomial.C (gCoeff mw r (2 * m))⁻¹ * polyP mw r (2 * m) =
        Polynomial.C (Y2_1 2 0) * polyP mw r (2 * m) +
        Polynomial.C (Y2_1 2 1 - subLeadP mw r (2 * m) 1 * Y2_1 2 0) * polyP mw r (2 * m - 1) +
        Polynomial.C ((Y2_1 2 0 * (subLeadP mw r (2 * m) 1 * gCoeff mw r (2 * m - 1) -
            gCoeff mw r (2 * m)) - Y2_1 2 1 * gCoeff mw r (2 * m - 1) + 1) /
            gCoeff mw r (2 * m - 2)) * polyP mw r (2 * m - 2)) :
    let mw := circleMoment w
    Y2_1 2 0 = (gCoeff mw r (2 * m))⁻¹ ∧
    Y2_1 2 1 = subLeadP mw r (2 * m) 1 / gCoeff mw r (2 * m) ∧
    (Y2_1 2 0 * (subLeadP mw r (2 * m) 1 * gCoeff mw r (2 * m - 1) - gCoeff mw r (2 * m)) -
      Y2_1 2 1 * gCoeff mw r (2 * m - 1) + 1) / gCoeff mw r (2 * m - 2) = 0 := by
  intro mw
  dsimp only at haux
  have hg0 : gCoeff mw r (2 * m - 2) ≠ 0 := gCoeff_two_mul_sub_two_ne_zero hm hDr2 hD2
  have hg1 : gCoeff mw r (2 * m) ≠ 0 := by
    simpa [mul_add] using gCoeff_two_mul_sub_two_ne_zero (m := m + 1) (by omega)
      (by simpa [mul_add] using hDr2s) hD0
  have hc2m := congr_arg (fun p : Polynomial ℂ ↦ p.coeff (2 * m)) haux
  have h1z : (polyP mw r (2 * m - 1)).coeff (2 * m) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt ((polyP_natDegree_le mw r _).trans_lt (by omega))
  have h2z : (polyP mw r (2 * m - 2)).coeff (2 * m) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt ((polyP_natDegree_le mw r _).trans_lt (by omega))
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, polyP_coeff_self hD0, h1z, h2z] at hc2m
  have h31 : Y2_1 2 0 = (gCoeff mw r (2 * m))⁻¹ := by linear_combination -hc2m
  have hc2m1 := congr_arg (fun p : Polynomial ℂ ↦ p.coeff (2 * m - 1)) haux
  have h2z1 : (polyP mw r (2 * m - 2)).coeff (2 * m - 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt ((polyP_natDegree_le mw r _).trans_lt (by omega))
  have hp1_eq : (polyP mw r (2 * m)).coeff (2 * m - 1) = subLeadP mw r (2 * m) 1 :=
    (subLeadP_of_le mw r (by omega)).symm
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hp1_eq, polyP_coeff_self hD1, h2z1,
    h31] at hc2m1
  have h32 : Y2_1 2 1 = subLeadP mw r (2 * m) 1 / gCoeff mw r (2 * m) := by
    rw [div_eq_mul_inv]; linear_combination -hc2m1
  refine ⟨h31, h32, ?_⟩
  rw [h31, h32]
  field_simp [hg0, hg1]; ring

end SourceEqnAndRHPFourTerm

/-! ### Coefficient Identifications, Repaired Eq. (274), and Eq. (284) -/

section CoefficientIdentifications

/-- Repaired ratio identity Eq. (274) (`GW2.tex:4513`, general `n : ℕ`):
$\mathfrak{g}_{n+1}^{(r)} / \mathfrak{g}_n^{(r)} = \delta_n^{(r)} + \eta_n^{(r-2)}$. -/
theorem gCoeff_div_gCoeff_eq_delta_add_eta {K : Type*} [Field K] [CharZero K] (w : ℤ → K)
    (r : ℤ) (n : ℕ) (hDm1n : detD w (r - 1) n ≠ 0) (hDr1 : detD w r (n + 1) ≠ 0)
    (hDm21 : detD w (r - 2) (n + 1) ≠ 0) (hDr0 : detD w r n ≠ 0) :
    gCoeff w r (n + 1) / gCoeff w r n = recCoeffDelta w r n + recCoeffEta w (r - 2) n := by
  rw [recCoeffDelta_add_recCoeffEta w r n hDm1n hDr1 hDm21 hDr0, gCoeff_def, gCoeff_def,
    normH_def, normH_def, pow_succ]
  have hh : detD w r (n + 1) / detD w r n ≠ 0 := div_ne_zero hDr1 hDr0
  field_simp [hDm1n, hDr1, hDm21, hDr0, hh]

/-- Repaired Section 8 Eq. (274) (`GW2.tex:4513`, `1 ≤ m`):
$\mathfrak{g}_{2m-1}^{(r)} / \mathfrak{g}_{2m-2}^{(r)} =
\delta_{2m-2}^{(r)} + \eta_{2m-2}^{(r-2)}$ (correcting the printed index `2m` in `GW2.tex:4513`).
-/
theorem gCoeff_div_gCoeff_two_mul_sub_two {K : Type*} [Field K] [CharZero K] (w : ℤ → K)
    (r : ℤ) {m : ℕ} (hm : 1 ≤ m)
    (hDm1 : detD w (r - 1) (2 * m - 2) ≠ 0) (hDr1 : detD w r (2 * m - 1) ≠ 0)
    (hDm2 : detD w (r - 2) (2 * m - 1) ≠ 0) (hDr0 : detD w r (2 * m - 2) ≠ 0) :
    gCoeff w r (2 * m - 1) / gCoeff w r (2 * m - 2) =
      recCoeffDelta w r (2 * m - 2) + recCoeffEta w (r - 2) (2 * m - 2) := by
  rcases Nat.exists_eq_add_of_le' hm with ⟨k, rfl⟩
  simpa only [show 2 * (k + 1) - 2 = 2 * k by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    using gCoeff_div_gCoeff_eq_delta_add_eta w r (2 * k)
      (by simpa [show 2 * (k + 1) - 2 = 2 * k by omega] using hDm1)
      (by simpa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using hDr1)
      (by simpa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using hDm2)
      (by simpa [show 2 * (k + 1) - 2 = 2 * k by omega] using hDr0)

/-- Identification Eq. (276) (`GW2.tex:4524`):
$\triangle_{21}(m) = \delta_{2m-1}^{(r-1)} - \eta_{2m}^{(r-2)}$. -/
theorem delta21_eq_recCoeffDelta_sub_recCoeffEta (w : ℂ → ℂ) (r : ℤ) {m : ℕ} (hm : 1 ≤ m)
    (hDr0 : detD (circleMoment w) r (2 * m - 2) ≠ 0)
    (hDr1 : detD (circleMoment w) r (2 * m - 1) ≠ 0)
    (hDr2 : detD (circleMoment w) r (2 * m) ≠ 0)
    (hDr3 : detD (circleMoment w) r (2 * m + 1) ≠ 0)
    (hDm10 : detD (circleMoment w) (r - 1) (2 * m - 2) ≠ 0)
    (hDm11 : detD (circleMoment w) (r - 1) (2 * m - 1) ≠ 0)
    (hDm12 : detD (circleMoment w) (r - 1) (2 * m) ≠ 0)
    (hDm21 : detD (circleMoment w) (r - 2) (2 * m - 1) ≠ 0)
    (hDm23 : detD (circleMoment w) (r - 2) (2 * m + 1) ≠ 0) :
    matrixY2Exact w r (m + 1) 1 0 - matrixY2Exact w r m 1 0 =
      recCoeffDelta (circleMoment w) (r - 1) (2 * m - 1) -
        recCoeffEta (circleMoment w) (r - 2) (2 * m) := by
  rcases Nat.exists_eq_add_of_le' hm with ⟨k, rfl⟩
  have he1 : 2 * (k + 1) - 2 = 2 * k := by omega
  have he2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have he3 : 2 * (k + 1) = 2 * k + 2 := by omega
  have he4 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
  rw [he1] at hDr0 hDm10; rw [he2] at hDr1 hDm11 hDm21
  rw [he3] at hDr2 hDm12; rw [he4] at hDr3 hDm23
  have hsub := subLeadP_succ3_sub_one (circleMoment w) r (2 * k)
    hDr0 hDr1 hDr2 hDr3 hDm10 hDm11 hDm12 hDm21
  have hg_lo := gCoeff_div_gCoeff_eq_delta_add_eta (circleMoment w) r (2 * k)
    hDm10 hDr1 hDm21 hDr0
  have hg_hi := gCoeff_div_gCoeff_eq_delta_add_eta (circleMoment w) r (2 * k + 2)
    hDm12 hDr3 hDm23 hDr2
  rw [matrixY2Exact_10, matrixY2Exact_10, show 2 * (k + 1 + 1) - 2 = 2 * k + 2 by omega,
    show 2 * (k + 1 + 1) - 1 = 2 * k + 3 by omega, he1, he2]
  linear_combination hsub - hg_hi + hg_lo

/-- Coefficient of $P_{2m}(z; r)$ in Eq. (273) (`GW2.tex:4528`):
$\mathfrak{g}_{2m+1}^{(r)} / \mathfrak{g}_{2m}^{(r)} + \triangle_{21}(m) =
\delta_{2m}^{(r)} + \delta_{2m-1}^{(r-1)}$. -/
theorem gCoeff_div_add_delta21 (w : ℂ → ℂ) (r : ℤ) {m : ℕ} (hm : 1 ≤ m)
    (hDr0 : detD (circleMoment w) r (2 * m - 2) ≠ 0)
    (hDr1 : detD (circleMoment w) r (2 * m - 1) ≠ 0)
    (hDr2 : detD (circleMoment w) r (2 * m) ≠ 0)
    (hDr3 : detD (circleMoment w) r (2 * m + 1) ≠ 0)
    (hDm10 : detD (circleMoment w) (r - 1) (2 * m - 2) ≠ 0)
    (hDm11 : detD (circleMoment w) (r - 1) (2 * m - 1) ≠ 0)
    (hDm12 : detD (circleMoment w) (r - 1) (2 * m) ≠ 0)
    (hDm21 : detD (circleMoment w) (r - 2) (2 * m - 1) ≠ 0)
    (hDm23 : detD (circleMoment w) (r - 2) (2 * m + 1) ≠ 0) :
    gCoeff (circleMoment w) r (2 * m + 1) / gCoeff (circleMoment w) r (2 * m) +
        (matrixY2Exact w r (m + 1) 1 0 - matrixY2Exact w r m 1 0) =
      recCoeffDelta (circleMoment w) r (2 * m) +
        recCoeffDelta (circleMoment w) (r - 1) (2 * m - 1) := by
  have hd21 := delta21_eq_recCoeffDelta_sub_recCoeffEta w r hm
    hDr0 hDr1 hDr2 hDr3 hDm10 hDm11 hDm12 hDm21 hDm23
  have hg := gCoeff_div_gCoeff_eq_delta_add_eta (circleMoment w) r (2 * m) hDm12 hDr3 hDm23 hDr2
  linear_combination hg + hd21

/-- Identification Eq. (279) (`GW2.tex:4538`):
$\triangle_{22}(m) = p_{2m,1}^{(r)} (\delta_{2m-1}^{(r-1)} - \eta_{2m}^{(r-2)}) -
\delta_{2m-1}^{(r-1)} \delta_{2m-1}^{(r)}$. -/
theorem delta22_eq_subLeadP_mul_delta21_sub (w : ℂ → ℂ) (r : ℤ) {m : ℕ} (hm : 1 ≤ m)
    (hDr0 : detD (circleMoment w) r (2 * m - 2) ≠ 0)
    (hDr1 : detD (circleMoment w) r (2 * m - 1) ≠ 0)
    (hDr2 : detD (circleMoment w) r (2 * m) ≠ 0)
    (hDr3 : detD (circleMoment w) r (2 * m + 1) ≠ 0)
    (hDm10 : detD (circleMoment w) (r - 1) (2 * m - 2) ≠ 0)
    (hDm11 : detD (circleMoment w) (r - 1) (2 * m - 1) ≠ 0)
    (hDm12 : detD (circleMoment w) (r - 1) (2 * m) ≠ 0)
    (hDm21 : detD (circleMoment w) (r - 2) (2 * m - 1) ≠ 0)
    (hDm23 : detD (circleMoment w) (r - 2) (2 * m + 1) ≠ 0) :
    matrixY2Exact w r (m + 1) 1 1 - matrixY2Exact w r m 1 1 =
      subLeadP (circleMoment w) r (2 * m) 1 *
          (recCoeffDelta (circleMoment w) (r - 1) (2 * m - 1) -
            recCoeffEta (circleMoment w) (r - 2) (2 * m)) -
        recCoeffDelta (circleMoment w) (r - 1) (2 * m - 1) *
          recCoeffDelta (circleMoment w) r (2 * m - 1) := by
  rcases Nat.exists_eq_add_of_le' hm with ⟨k, rfl⟩
  have he1 : 2 * (k + 1) - 2 = 2 * k := by omega
  have he2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have he3 : 2 * (k + 1) = 2 * k + 2 := by omega
  have he4 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
  rw [he1] at hDr0 hDm10; rw [he2] at hDr1 hDm11 hDm21
  rw [he3] at hDr2 hDm12; rw [he4] at hDr3 hDm23
  have hsub := subLeadP_succ3_sub_two (circleMoment w) r (2 * k)
    hDr0 hDr1 hDr2 hDr3 hDm10 hDm11 hDm12 hDm21
  have hg_lo := gCoeff_div_gCoeff_eq_delta_add_eta (circleMoment w) r (2 * k)
    hDm10 hDr1 hDm21 hDr0
  have hg_hi := gCoeff_div_gCoeff_eq_delta_add_eta (circleMoment w) r (2 * k + 2)
    hDm12 hDr3 hDm23 hDr2
  rw [matrixY2Exact_11, matrixY2Exact_11, show 2 * (k + 1 + 1) - 2 = 2 * k + 2 by omega,
    show 2 * (k + 1 + 1) - 1 = 2 * k + 3 by omega, he1, he2]
  linear_combination hsub - subLeadP (circleMoment w) r (2 * k + 2) 1 * hg_hi +
    subLeadP (circleMoment w) r (2 * k) 1 * hg_lo

/-- Coefficient of $P_{2m-1}(z; r)$ in Eq. (273) (`GW2.tex:4542`):
$p_{2m,1}^{(r)} \triangle_{21}(m) - \triangle_{22}(m) =
\delta_{2m-1}^{(r-1)} \delta_{2m-1}^{(r)}$. -/
theorem subLeadP_mul_delta21_sub_delta22 (w : ℂ → ℂ) (r : ℤ) {m : ℕ} (hm : 1 ≤ m)
    (hDr0 : detD (circleMoment w) r (2 * m - 2) ≠ 0)
    (hDr1 : detD (circleMoment w) r (2 * m - 1) ≠ 0)
    (hDr2 : detD (circleMoment w) r (2 * m) ≠ 0)
    (hDr3 : detD (circleMoment w) r (2 * m + 1) ≠ 0)
    (hDm10 : detD (circleMoment w) (r - 1) (2 * m - 2) ≠ 0)
    (hDm11 : detD (circleMoment w) (r - 1) (2 * m - 1) ≠ 0)
    (hDm12 : detD (circleMoment w) (r - 1) (2 * m) ≠ 0)
    (hDm21 : detD (circleMoment w) (r - 2) (2 * m - 1) ≠ 0)
    (hDm23 : detD (circleMoment w) (r - 2) (2 * m + 1) ≠ 0) :
    subLeadP (circleMoment w) r (2 * m) 1 *
          (matrixY2Exact w r (m + 1) 1 0 - matrixY2Exact w r m 1 0) -
        (matrixY2Exact w r (m + 1) 1 1 - matrixY2Exact w r m 1 1) =
      recCoeffDelta (circleMoment w) (r - 1) (2 * m - 1) *
        recCoeffDelta (circleMoment w) r (2 * m - 1) := by
  have hd21 := delta21_eq_recCoeffDelta_sub_recCoeffEta w r hm
    hDr0 hDr1 hDr2 hDr3 hDm10 hDm11 hDm12 hDm21 hDm23
  have hd22 := delta22_eq_subLeadP_mul_delta21_sub w r hm
    hDr0 hDr1 hDr2 hDr3 hDm10 hDm11 hDm12 hDm21 hDm23
  linear_combination subLeadP (circleMoment w) r (2 * m) 1 * hd21 - hd22

/-- Vanishing of the $P_{2m-2}(z; r)$ numerator in Eq. (273) (Eq. (281),
`GW2.tex:4548--4568`). -/
theorem section8_y23_eq_zero (w : ℂ → ℂ) (r : ℤ) {m : ℕ} (hm : 1 ≤ m)
    (hDr0 : detD (circleMoment w) r (2 * m - 2) ≠ 0)
    (hDr1 : detD (circleMoment w) r (2 * m - 1) ≠ 0)
    (hDr2 : detD (circleMoment w) r (2 * m) ≠ 0)
    (hDr3 : detD (circleMoment w) r (2 * m + 1) ≠ 0)
    (hDm10 : detD (circleMoment w) (r - 1) (2 * m - 2) ≠ 0)
    (hDm11 : detD (circleMoment w) (r - 1) (2 * m - 1) ≠ 0)
    (hDm12 : detD (circleMoment w) (r - 1) (2 * m) ≠ 0)
    (hDm21 : detD (circleMoment w) (r - 2) (2 * m - 1) ≠ 0)
    (hDm23 : detD (circleMoment w) (r - 2) (2 * m + 1) ≠ 0) :
    let mw := circleMoment w
    let d21 := matrixY2Exact w r (m + 1) 1 0 - matrixY2Exact w r m 1 0
    let d22 := matrixY2Exact w r (m + 1) 1 1 - matrixY2Exact w r m 1 1
    d21 * (-subLeadP mw r (2 * m) 1 * gCoeff mw r (2 * m - 1) + gCoeff mw r (2 * m)) +
      gCoeff mw r (2 * m - 1) * d22 + matrixY2Exact w r m 1 2 = 0 := by
  intro mw d21 d22
  have hd21 := delta21_eq_recCoeffDelta_sub_recCoeffEta w r hm
    hDr0 hDr1 hDr2 hDr3 hDm10 hDm11 hDm12 hDm21 hDm23
  have hd22 := delta22_eq_subLeadP_mul_delta21_sub w r hm
    hDr0 hDr1 hDr2 hDr3 hDm10 hDm11 hDm12 hDm21 hDm23
  have hfive := section8_fiveTerm_even_eq_zero mw r hm hDr1 hDm21 hDr2 hDm12
  have hodd : (-1 : ℂ) ^ (2 * m - 1) = -1 := by
    rcases Nat.exists_eq_add_of_le' hm with ⟨k, rfl⟩
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, pow_add, pow_mul]; norm_num
  have heven1 : (-1 : ℂ) ^ (2 * m - 2) = 1 := by
    rcases Nat.exists_eq_add_of_le' hm with ⟨k, rfl⟩
    rw [show 2 * (k + 1) - 2 = 2 * k by omega, pow_mul]; norm_num
  have heven2 : (-1 : ℂ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
  have hy23_def : matrixY2Exact w r m 1 2 = hCoeff mw r (2 * m - 1) -
      (gCoeff mw r (2 * m - 1) / gCoeff mw r (2 * m - 2)) * hCoeff mw r (2 * m - 2) :=
    matrixY2Exact_12 w r m
  have hstep : d21 * (-subLeadP mw r (2 * m) 1 * gCoeff mw r (2 * m - 1) + gCoeff mw r (2 * m)) +
      gCoeff mw r (2 * m - 1) * d22 + matrixY2Exact w r m 1 2 =
      hCoeff mw r (2 * m - 1) -
        (gCoeff mw r (2 * m - 1) / gCoeff mw r (2 * m - 2)) * hCoeff mw r (2 * m - 2) -
        gCoeff mw r (2 * m - 1) * recCoeffDelta mw (r - 1) (2 * m - 1) *
          recCoeffDelta mw r (2 * m - 1) +
        gCoeff mw r (2 * m) * (recCoeffDelta mw (r - 1) (2 * m - 1) -
          recCoeffEta mw (r - 2) (2 * m)) := by
    dsimp only [mw, d21, d22] at hd21 hd22 hy23_def ⊢
    linear_combination (gCoeff mw r (2 * m) - subLeadP mw r (2 * m) 1 *
      gCoeff mw r (2 * m - 1)) * hd21 + gCoeff mw r (2 * m - 1) * hd22 + hy23_def
  rw [hstep]
  dsimp only [mw]
  have hRHS :
      hCoeff (circleMoment w) r (2 * m - 1) -
        gCoeff (circleMoment w) r (2 * m - 1) / gCoeff (circleMoment w) r (2 * m - 2) *
          hCoeff (circleMoment w) r (2 * m - 2) -
        gCoeff (circleMoment w) r (2 * m - 1) *
          recCoeffDelta (circleMoment w) (r - 1) (2 * m - 1) *
          recCoeffDelta (circleMoment w) r (2 * m - 1) +
        gCoeff (circleMoment w) r (2 * m) *
          (recCoeffDelta (circleMoment w) (r - 1) (2 * m - 1) -
            recCoeffEta (circleMoment w) (r - 2) (2 * m)) =
      2 * (circDetD (circleMoment w) r (2 * m) / detD (circleMoment w) r (2 * m - 1) -
        detD (circleMoment w) (r - 2) (2 * m) / detD (circleMoment w) (r - 2) (2 * m - 1) *
          (circDetD (circleMoment w) r (2 * m - 1) / detD (circleMoment w) r (2 * m - 1)) +
        detD (circleMoment w) (r - 2) (2 * m + 1) * detD (circleMoment w) (r - 2) (2 * m) *
          detD (circleMoment w) (r - 1) (2 * m - 1) /
          (detD (circleMoment w) r (2 * m) * detD (circleMoment w) (r - 2) (2 * m - 1) *
            detD (circleMoment w) (r - 1) (2 * m)) +
        detD (circleMoment w) (r - 3) (2 * m + 1) / detD (circleMoment w) (r - 1) (2 * m) -
        detD (circleMoment w) (r - 2) (2 * m) ^ 2 /
          (detD (circleMoment w) (r - 2) (2 * m - 1) * detD (circleMoment w) r (2 * m))) := by
    simp only [gCoeff_def, hCoeff_def, recCoeffDelta_def, recCoeffEta_def, normH_def,
      show 2 * m - 2 + 1 = 2 * m - 1 by omega, show 2 * m - 1 + 1 = 2 * m by omega,
      show r - 1 - 1 = r - 2 by ring, show r - 2 + 2 = r by ring,
      show r - 2 - 1 = r - 3 by ring, show r - 2 + 1 = r - 1 by ring, hodd, heven1, heven2]
    have hh1 : detD (circleMoment w) (r - 1) (2 * m) /
        detD (circleMoment w) (r - 1) (2 * m - 1) ≠ 0 := div_ne_zero hDm12 hDm11
    have hh2 : detD (circleMoment w) r (2 * m) /
        detD (circleMoment w) r (2 * m - 1) ≠ 0 := div_ne_zero hDr2 hDr1
    have hh3 : -2 * 1 * (detD (circleMoment w) (r - 2) (2 * m - 1) /
        detD (circleMoment w) r (2 * m - 2)) ≠ 0 :=
      mul_ne_zero (by norm_num) (div_ne_zero hDm21 hDr0)
    field_simp [hDr0, hDr1, hDr2, hDm11, hDm12, hDm21, hDm23, hh1, hh2, hh3]
    ring
  rw [hRHS, hfive, mul_zero]

/-- Term-by-term algebraic equality between the polynomial LHS of Eq. (273)
(`GW2.tex:4498--4506`) and `polyP_pure_recurrence` (Eq. (260)) at `n = 2 * m - 2`.
-/
theorem rhp_four_term_lhs_eq_pure_recurrence_lhs (w : ℂ → ℂ) (r : ℤ) {m : ℕ} (hm : 1 ≤ m)
    (hDr0 : detD (circleMoment w) r (2 * m - 2) ≠ 0)
    (hDr1 : detD (circleMoment w) r (2 * m - 1) ≠ 0)
    (hDr2 : detD (circleMoment w) r (2 * m) ≠ 0)
    (hDr3 : detD (circleMoment w) r (2 * m + 1) ≠ 0)
    (hDm10 : detD (circleMoment w) (r - 1) (2 * m - 2) ≠ 0)
    (hDm11 : detD (circleMoment w) (r - 1) (2 * m - 1) ≠ 0)
    (hDm12 : detD (circleMoment w) (r - 1) (2 * m) ≠ 0)
    (hDm21 : detD (circleMoment w) (r - 2) (2 * m - 1) ≠ 0)
    (hDm23 : detD (circleMoment w) (r - 2) (2 * m + 1) ≠ 0) :
    let mw := circleMoment w
    let Y2_0 := matrixY2Exact w r m
    let Y2_1 := matrixY2Exact w r (m + 1)
    let d21 := Y2_1 1 0 - Y2_0 1 0
    let d22 := Y2_1 1 1 - Y2_0 1 1
    let y23 := Y2_0 1 2
    polyP mw r (2 * m + 1) -
      Polynomial.C (gCoeff mw r (2 * m + 1) / gCoeff mw r (2 * m) + d21) *
        polyP mw r (2 * m) +
      (Polynomial.C (subLeadP mw r (2 * m) 1 * d21 - d22) - Polynomial.X ^ 2) *
        polyP mw r (2 * m - 1) +
      Polynomial.C ((d21 * (-subLeadP mw r (2 * m) 1 * gCoeff mw r (2 * m - 1) +
          gCoeff mw r (2 * m)) + gCoeff mw r (2 * m - 1) * d22 + y23) /
          gCoeff mw r (2 * m - 2)) *
        polyP mw r (2 * m - 2) +
      Polynomial.C (gCoeff mw r (2 * m - 1) / gCoeff mw r (2 * m - 2)) *
        Polynomial.X ^ 2 * polyP mw r (2 * m - 2) =
    polyP mw r (2 * m - 2 + 3) -
      Polynomial.C (recCoeffDelta mw r (2 * m - 2 + 2) +
        recCoeffDelta mw (r - 1) (2 * m - 2 + 1)) * polyP mw r (2 * m - 2 + 2) +
      (Polynomial.C (recCoeffDelta mw (r - 1) (2 * m - 2 + 1) *
        recCoeffDelta mw r (2 * m - 2 + 1)) - Polynomial.X ^ 2) * polyP mw r (2 * m - 2 + 1) +
      Polynomial.C (recCoeffDelta mw r (2 * m - 2) + recCoeffEta mw (r - 2) (2 * m - 2)) *
        Polynomial.X ^ 2 * polyP mw r (2 * m - 2) := by
  intro mw Y2_0 Y2_1 d21 d22 y23
  have hc1 := gCoeff_div_add_delta21 w r hm hDr0 hDr1 hDr2 hDr3 hDm10 hDm11 hDm12 hDm21 hDm23
  have hc2 := subLeadP_mul_delta21_sub_delta22 w r hm
    hDr0 hDr1 hDr2 hDr3 hDm10 hDm11 hDm12 hDm21 hDm23
  have hc3 : (d21 * (-subLeadP mw r (2 * m) 1 * gCoeff mw r (2 * m - 1) + gCoeff mw r (2 * m)) +
      gCoeff mw r (2 * m - 1) * d22 + y23) / gCoeff mw r (2 * m - 2) = 0 := by
    rw [section8_y23_eq_zero w r hm hDr0 hDr1 hDr2 hDr3 hDm10 hDm11 hDm12 hDm21 hDm23, zero_div]
  have hc4 := gCoeff_div_gCoeff_two_mul_sub_two mw r hm hDm10 hDr1 hDm21 hDr0
  dsimp only [mw, Y2_0, Y2_1, d21, d22, y23] at hc1 hc2 hc3 ⊢
  rw [hc1, hc2, hc3, hc4, Polynomial.C_0, zero_mul, add_zero,
    show 2 * m - 2 + 3 = 2 * m + 1 by omega, show 2 * m - 2 + 2 = 2 * m by omega,
    show 2 * m - 2 + 1 = 2 * m - 1 by omega]

/-- Derivation of Theorem 8 (Eq. (260)) at `n = 2*m - 2`
directly from the Riemann--Hilbert recurrence `rhp_four_term_recurrence`. -/
theorem polyP_pure_recurrence_even_of_rhp (w : ℂ → ℂ) (r : ℤ) {m : ℕ} (hm : 1 ≤ m)
    {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (hDr0 : detD (circleMoment w) r (2 * m - 2) ≠ 0)
    (hDr1 : detD (circleMoment w) r (2 * m - 1) ≠ 0)
    (hDr2 : detD (circleMoment w) r (2 * m) ≠ 0)
    (hDr3 : detD (circleMoment w) r (2 * m + 1) ≠ 0)
    (hDr4 : detD (circleMoment w) r (2 * m + 2) ≠ 0)
    (hDm10 : detD (circleMoment w) (r - 1) (2 * m - 2) ≠ 0)
    (hDm11 : detD (circleMoment w) (r - 1) (2 * m - 1) ≠ 0)
    (hDm12 : detD (circleMoment w) (r - 1) (2 * m) ≠ 0)
    (hDm21 : detD (circleMoment w) (r - 2) (2 * m - 1) ≠ 0)
    (hDm23 : detD (circleMoment w) (r - 2) (2 * m + 1) ≠ 0) :
    let mw := circleMoment w
    polyP mw r (2 * m - 2 + 3) -
      Polynomial.C (recCoeffDelta mw r (2 * m - 2 + 2) +
        recCoeffDelta mw (r - 1) (2 * m - 2 + 1)) * polyP mw r (2 * m - 2 + 2) +
      (Polynomial.C (recCoeffDelta mw (r - 1) (2 * m - 2 + 1) *
        recCoeffDelta mw r (2 * m - 2 + 1)) - Polynomial.X ^ 2) * polyP mw r (2 * m - 2 + 1) +
      Polynomial.C (recCoeffDelta mw r (2 * m - 2) + recCoeffEta mw (r - 2) (2 * m - 2)) *
        Polynomial.X ^ 2 * polyP mw r (2 * m - 2) = 0 := by
  have hrhp := rhp_four_term_recurrence hm hα hα1 hwH hDr2 hDr1 hDr0 hDm21 hDr4 hDr3 hDm23
  have hlhs := rhp_four_term_lhs_eq_pure_recurrence_lhs w r hm
    hDr0 hDr1 hDr2 hDr3 hDm10 hDm11 hDm12 hDm21 hDm23
  dsimp only at hrhp hlhs ⊢
  rw [hlhs] at hrhp
  exact hrhp

/-- Section 8 (`GW2.tex:4573`): expression of $\overset{\circ}{D}_n^{(r)}$ in terms of
$Q'_n(0; r - 4)$. -/
theorem section8_circDetD_eq_mul_polyQ_deriv {K : Type*} [Field K] {w : ℤ → K} {r : ℤ} {n : ℕ}
    (hn : 1 ≤ n) (hD : detD w (r - 4) n ≠ 0) :
    circDetD w r n =
      (-1 : K) ^ (n + 1) * detD w (r - 4) n * (polyQ w (r - 4) n).derivative.eval 0 :=
  circDetD_eq_mul_polyQ_derivative_zero hn hD

/-- Section 8 (`GW2.tex:4576--4592`): derivation of the six-term determinant relation from
`polyQ_derivative_eval_zero_recurrence`, `polyQ_eval_zero`, and `circDetD_eq_mul_polyQ_deriv`. -/
theorem section8_sixTerm_of_polyQ_deriv {K : Type*} [Field K] (w : ℤ → K) (r : ℤ) {n : ℕ}
    (hn : 3 ≤ n)
    (hDr40 : detD w (r - 4) (n - 3) ≠ 0) (hDr41 : detD w (r - 4) (n - 2) ≠ 0)
    (hDr42 : detD w (r - 4) (n - 1) ≠ 0) (hDr43 : detD w (r - 4) n ≠ 0)
    (hDr31 : detD w (r - 3) (n - 2) ≠ 0) (hDr32 : detD w (r - 3) (n - 1) ≠ 0)
    (hDr20 : detD w (r - 2) (n - 3) ≠ 0) (hDr21 : detD w (r - 2) (n - 2) ≠ 0)
    (hDr22 : detD w (r - 2) (n - 1) ≠ 0) (hDr11 : detD w (r - 1) (n - 2) ≠ 0)
    (hDr1 : detD w r (n - 1) ≠ 0) :
    circDetD w r n / detD w r (n - 1) -
        detD w (r - 2) n / detD w (r - 2) (n - 1) *
          (circDetD w r (n - 1) / detD w r (n - 1)) -
        detD w (r - 2) (n - 1) / detD w r (n - 1) *
          (detD w (r - 4) n / detD w (r - 4) (n - 1)) +
        detD w (r - 3) n / detD w (r - 3) (n - 1) *
          (detD w (r - 4) n / detD w (r - 4) (n - 1)) *
          (detD w (r - 2) (n - 2) / detD w r (n - 1)) +
        detD w (r - 3) (n - 2) / detD w (r - 3) (n - 1) *
          (detD w (r - 2) n / detD w (r - 2) (n - 1)) *
          (detD w (r - 4) n / detD w (r - 4) (n - 2)) *
          (detD w (r - 2) (n - 2) / detD w r (n - 1)) -
        detD w (r - 4) n / detD w (r - 4) (n - 2) *
          (detD w (r - 2) n / detD w (r - 2) (n - 1)) *
          (detD w (r - 2) (n - 3) / detD w r (n - 1)) = 0 := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
  simp only [show k + 3 - 3 = k by omega, show k + 3 - 2 = k + 1 by omega,
      show k + 3 - 1 = k + 2 by omega]
    at hDr40 hDr41 hDr42 hDr43 hDr31 hDr32 hDr20 hDr21 hDr22 hDr11 hDr1 ⊢
  have hrec := polyQ_derivative_eval_zero_recurrence w (r - 4) k hDr40 hDr41 hDr42 hDr43
    (by simpa [show r - 4 + 1 = r - 3 by ring] using hDr31)
    (by simpa [show r - 4 + 1 = r - 3 by ring] using hDr32)
    (by simpa [show r - 4 + 2 = r - 2 by ring] using hDr20)
    (by simpa [show r - 4 + 2 = r - 2 by ring] using hDr21)
    (by simpa [show r - 4 + 2 = r - 2 by ring] using hDr22)
    (by simpa [show r - 4 + 3 = r - 1 by ring] using hDr11)
  have hdn : (polyQ w (r - 4) (k + 3)).derivative.eval 0 =
      (-1 : K) ^ (k + 3 + 1) * circDetD w r (k + 3) / detD w (r - 4) (k + 3) := by
    rw [polyQ_derivative_eval_zero (by omega) hDr43, show r - 4 + 4 = r by ring]
  have hdm : (polyQ w (r - 4) (k + 2)).derivative.eval 0 =
      (-1 : K) ^ (k + 2 + 1) * circDetD w r (k + 2) / detD w (r - 4) (k + 2) := by
    rw [polyQ_derivative_eval_zero (by omega) hDr42, show r - 4 + 4 = r by ring]
  have hq2 := polyQ_eval_zero hDr42
  have hq1 := polyQ_eval_zero hDr41
  have hq0 := polyQ_eval_zero hDr40
  simp only [show r - 4 + 2 = r - 2 by ring, show r - 4 + 1 = r - 3 by ring] at hrec hq2 hq1 hq0
  rw [hdn, hdm, hq2, hq1, hq0] at hrec
  simp only [normH_def, show k + 1 + 1 = k + 2 by omega, show k + 2 + 1 = k + 3 by omega] at hrec
  have hp4 : (-1 : K) ^ (k + 4) = (-1 : K) ^ k := by rw [pow_add]; norm_num
  have hp3 : (-1 : K) ^ (k + 3) = -((-1 : K) ^ k) := by rw [pow_add]; norm_num
  have hp2 : (-1 : K) ^ (k + 2) = (-1 : K) ^ k := by rw [pow_add]; norm_num
  have hp1 : (-1 : K) ^ (k + 1) = -((-1 : K) ^ k) := by rw [pow_add]; norm_num
  rw [show k + 3 + 1 = k + 4 by omega, hp4, hp3, hp2, hp1] at hrec
  have hno_k :
      circDetD w r (k + 3) / detD w (r - 4) (k + 3) -
          detD w (r - 2) (k + 3) / detD w (r - 2) (k + 2) /
            (detD w (r - 4) (k + 3) / detD w (r - 4) (k + 2)) *
            (circDetD w r (k + 2) / detD w (r - 4) (k + 2)) =
        detD w (r - 2) (k + 2) / detD w (r - 4) (k + 2) -
          (detD w (r - 3) (k + 3) / detD w (r - 3) (k + 2) /
              (detD w (r - 4) (k + 2) / detD w (r - 4) (k + 1)) +
            detD w (r - 2) (k + 3) / detD w (r - 2) (k + 2) /
              (detD w (r - 3) (k + 2) / detD w (r - 3) (k + 1))) *
            (detD w (r - 2) (k + 1) / detD w (r - 4) (k + 1)) +
          detD w (r - 2) (k + 3) / detD w (r - 2) (k + 2) /
            (detD w (r - 4) (k + 1) / detD w (r - 4) k) *
            (detD w (r - 2) k / detD w (r - 4) k) := by
    refine mul_left_cancel₀ (pow_ne_zero k (by norm_num : (-1 : K) ≠ 0)) ?_
    linear_combination hrec
  have hh1 : detD w (r - 4) (k + 3) / detD w (r - 4) (k + 2) ≠ 0 := div_ne_zero hDr43 hDr42
  have hh2 : detD w (r - 4) (k + 2) / detD w (r - 4) (k + 1) ≠ 0 := div_ne_zero hDr42 hDr41
  have hh3 : detD w (r - 3) (k + 2) / detD w (r - 3) (k + 1) ≠ 0 := div_ne_zero hDr32 hDr31
  have hh4 : detD w (r - 4) (k + 1) / detD w (r - 4) k ≠ 0 := div_ne_zero hDr41 hDr40
  have hratio :
      circDetD w r (k + 3) / detD w r (k + 2) -
          detD w (r - 2) (k + 3) / detD w (r - 2) (k + 2) *
            (circDetD w r (k + 2) / detD w r (k + 2)) -
          detD w (r - 2) (k + 2) / detD w r (k + 2) *
            (detD w (r - 4) (k + 3) / detD w (r - 4) (k + 2)) +
          detD w (r - 3) (k + 3) / detD w (r - 3) (k + 2) *
            (detD w (r - 4) (k + 3) / detD w (r - 4) (k + 2)) *
            (detD w (r - 2) (k + 1) / detD w r (k + 2)) +
          detD w (r - 3) (k + 1) / detD w (r - 3) (k + 2) *
            (detD w (r - 2) (k + 3) / detD w (r - 2) (k + 2)) *
            (detD w (r - 4) (k + 3) / detD w (r - 4) (k + 1)) *
            (detD w (r - 2) (k + 1) / detD w r (k + 2)) -
          detD w (r - 4) (k + 3) / detD w (r - 4) (k + 1) *
            (detD w (r - 2) (k + 3) / detD w (r - 2) (k + 2)) *
            (detD w (r - 2) k / detD w r (k + 2)) =
        detD w (r - 4) (k + 3) / detD w r (k + 2) *
          ((circDetD w r (k + 3) / detD w (r - 4) (k + 3) -
            detD w (r - 2) (k + 3) / detD w (r - 2) (k + 2) /
              (detD w (r - 4) (k + 3) / detD w (r - 4) (k + 2)) *
              (circDetD w r (k + 2) / detD w (r - 4) (k + 2))) -
          (detD w (r - 2) (k + 2) / detD w (r - 4) (k + 2) -
            (detD w (r - 3) (k + 3) / detD w (r - 3) (k + 2) /
                (detD w (r - 4) (k + 2) / detD w (r - 4) (k + 1)) +
              detD w (r - 2) (k + 3) / detD w (r - 2) (k + 2) /
                (detD w (r - 3) (k + 2) / detD w (r - 3) (k + 1))) *
              (detD w (r - 2) (k + 1) / detD w (r - 4) (k + 1)) +
            detD w (r - 2) (k + 3) / detD w (r - 2) (k + 2) /
              (detD w (r - 4) (k + 1) / detD w (r - 4) k) *
              (detD w (r - 2) k / detD w (r - 4) k))) := by
    field_simp [hDr40, hDr41, hDr42, hDr43, hDr31, hDr32, hDr22, hDr1, hh1, hh2, hh3, hh4]
    ring
  rw [hratio, hno_k, sub_self, mul_zero]

/-- Section 8 (`GW2.tex:4571--4600`): deriving Eq. (284) from `Q'`-recurrence and
three-variation Dodgson condensation. -/
theorem section8_circDetD_dodgson_from_polyQ_deriv {K : Type*} [Field K] (w : ℤ → K) (r : ℤ)
    {n : ℕ} (hn : 3 ≤ n)
    (hDr40 : detD w (r - 4) (n - 3) ≠ 0) (hDr41 : detD w (r - 4) (n - 2) ≠ 0)
    (hDr42 : detD w (r - 4) (n - 1) ≠ 0) (hDr43 : detD w (r - 4) n ≠ 0)
    (hDr31 : detD w (r - 3) (n - 2) ≠ 0) (hDr32 : detD w (r - 3) (n - 1) ≠ 0)
    (hDr20 : detD w (r - 2) (n - 3) ≠ 0) (hDr21 : detD w (r - 2) (n - 2) ≠ 0)
    (hDr22 : detD w (r - 2) (n - 1) ≠ 0) (hDr11 : detD w (r - 1) (n - 2) ≠ 0)
    (hDr1 : detD w r (n - 1) ≠ 0) :
    circDetD w r n * detD w (r - 2) (n - 1) -
      circDetD w r (n - 1) * detD w (r - 2) n -
      detD w (r - 4) n * detD w r (n - 1) = 0 := by
  have h6 := section8_sixTerm_of_polyQ_deriv w r hn hDr40 hDr41 hDr42 hDr43 hDr31 hDr32
    hDr20 hDr21 hDr22 hDr11 hDr1
  rw [section8_sixTerm_eq_circDetD_ratio w r hn hDr1 hDr22 hDr42 hDr32 hDr41] at h6
  exact div_eq_zero_iff.mp h6 |>.resolve_right (mul_ne_zero hDr1 hDr22)

end CoefficientIdentifications

end Papers.arxiv_2607_00231
