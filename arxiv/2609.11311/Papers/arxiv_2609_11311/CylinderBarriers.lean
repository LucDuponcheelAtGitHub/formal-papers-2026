/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frida Fejne, "On an evolutionary equation
   involving the nonlocal infinity Laplacian", arXiv:2609.11311,
   https://arxiv.org/abs/2609.11311. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11311.BarriersAndExistence
public import Papers.arxiv_2609_11311.Semibarriers

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Cylindrical Barriers, General Slab Barriers, and Existence on Cylinders

Formalization of Section 4.3 (Lemma 4.7, Corollary 4.8, Lemma 4.9)
of Fejne (`arXiv:2609.11311`):
* `parabolicCylReducedBoundary` and `exists_barrier_parabolicCyl`: explicit bottom quadratic-linear
  and lateral Hölder-quadratic barriers for space-time cylinders $\mathcal{Q}_T = E \times (T_0, T)$
  (Lemma 4.7).
* `existence_uniqueness_viscositySol_parabolicCyl`: unconditional existence and uniqueness of
  viscosity solutions on space-time cylinders (Corollary 4.8).
* `exists_barrier_general`: bottom and lateral barriers for general bounded open subsets
  $\Omega \subseteq E \times (T_0, T)$ (Lemma 4.9).
* `nonvacuity_unit_interval_cyl`: concrete non-vacuity witness instantiating
  `existence_uniqueness_viscositySol_parabolicCyl` on
  $B_1(0) \times (0, 1) \subset \mathbb{R}^1 \times \mathbb{R}$.
* `not_isRegularBoundaryPoint_of_literal_barrier`: counterexample refuting literal Proposition 4.3
  under literal Definition 4.2 when $\lim_{\xi \in \Omega, \xi \to \xi_0} \psi(\xi) = 0$ is
  omitted (`README.md#formalization-notes` §3).
-/

public section

noncomputable section

open Filter Metric Set Topology

namespace Papers.arxiv_2609_11311

section ClassicalSubSupersol

variable {n : ℕ}

private lemma isViscositySubsol_of_classical {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu_cont : ContinuousOn u (parabolicDomain Ω))
    (hu_growth : HasSubAlphaGrowth α (timeInf Ω) (timeSup Ω) u)
    (hu_cd : ContDiffOn ℝ 1 u Ω)
    (hu_pde : ∀ x₀ t₀, (x₀, t₀) ∈ Ω →
      deriv (fun t ↦ u (x₀, t)) t₀ - nonlocalInfLap α u x₀ t₀ ≤ 0) :
    IsViscositySubsol α Ω 0 u := by
  refine ⟨hu_cont.upperSemicontinuousOn.mono (subset_parabolicDomain hopen hbdd), hu_growth, ?_⟩
  intro x₀ t₀ hΩ N I hN hI hxI hsubΩ φ hφ heq hle hSN
  obtain ⟨r_b, hr_b, hcb_b⟩ := exists_closed_nbhdCyl_subset hN hI hxI
  have hsub_u : Metric.ball x₀ r_b ×ˢ Set.Ioo (t₀ - r_b) (t₀ + r_b) ⊆ Ω :=
    ((Set.prod_mono Metric.ball_subset_closedBall Set.Ioo_subset_Icc_self).trans hcb_b).trans hsubΩ
  have hmin_t : IsLocalMin (fun t ↦ φ (x₀, t) - u (x₀, t)) t₀ := by
    refine Filter.eventually_of_mem (hI.mem_nhds hxI.2) fun t ht ↦ ?_
    have h1 := hle (x₀, t) ⟨hxI.1, ht⟩
    dsimp only
    linarith [heq]
  have hd_φ : DifferentiableAt ℝ (fun t ↦ φ (x₀, t)) t₀ :=
    differentiableAt_snd_of_contDiffOn hI hφ hxI
  have hd_u : DifferentiableAt ℝ (fun t ↦ u (x₀, t)) t₀ :=
    differentiableAt_snd_of_contDiffOn isOpen_Ioo (hu_cd.mono hsub_u)
      (mem_nbhdCyl_self x₀ t₀ hr_b)
  have hderiv_sub : deriv (fun t ↦ φ (x₀, t)) t₀ - deriv (fun t ↦ u (x₀, t)) t₀ = 0 := by
    rw [← (hd_φ.hasDerivAt.sub hd_u.hasDerivAt).deriv]
    exact IsLocalMin.deriv_eq_zero hmin_t
  have hbnd_u_below : BddBelow ((fun y ↦ (u (y, t₀) - u (x₀, t₀)) / ‖x₀ - y‖ ^ α) ''
      {y | y ≠ x₀}) := by
    have hcb_b' : closure (nbhdCyl x₀ t₀ r_b) ⊆ N ×ˢ I := by
      rw [closure_nbhdCyl_eq x₀ t₀ hr_b]; exact hcb_b
    have hbnd_loc := bdd_diffQuot_patchTestFun_any hα0 hα1 hu_growth hr_b
      (subset_parabolicDomain hopen hbdd hΩ).2 (hu_cd.mono (hcb_b'.trans hsubΩ))
    obtain ⟨Lb, hLb⟩ := hbnd_loc.2
    refine ⟨Lb, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have h1 := hLb ⟨y, hy, rfl⟩
    dsimp only at h1 ⊢
    rw [patchTestFun_of_mem (mem_nbhdCyl_self x₀ t₀ hr_b)] at h1
    by_cases hy_b : y ∈ Metric.ball x₀ r_b
    · rw [patchTestFun_of_mem ⟨hy_b, (mem_nbhdCyl_self x₀ t₀ hr_b).2⟩] at h1
      exact h1
    · rw [patchTestFun_of_notMem (fun h ↦ hy_b h.1)] at h1
      exact h1
  have hlap_le : nonlocalInfLap α u x₀ t₀ ≤ nonlocalInfLap α (patchTestFun u N I φ) x₀ t₀ := by
    refine nonlocalInfLap_le_of_pointwise_le
      (by rw [patchTestFun_of_mem hxI, heq]) (fun y ↦ ?_) hbnd_u_below hSN
    by_cases hyN : y ∈ N
    · rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩]
      exact hle (y, t₀) ⟨hyN, hxI.2⟩
    · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1)]
  linarith [hu_pde x₀ t₀ hΩ]

private lemma isViscositySupersol_of_classical {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hv_cont : ContinuousOn v (parabolicDomain Ω))
    (hv_growth : HasSubAlphaGrowth α (timeInf Ω) (timeSup Ω) v)
    (hv_cd : ContDiffOn ℝ 1 v Ω)
    (hv_pde : ∀ x₀ t₀, (x₀, t₀) ∈ Ω →
      0 ≤ deriv (fun t ↦ v (x₀, t)) t₀ - nonlocalInfLap α v x₀ t₀) :
    IsViscositySupersol α Ω 0 v := by
  rw [isViscositySupersol_def, neg_zero]
  have hneg_growth : HasSubAlphaGrowth α (timeInf Ω) (timeSup Ω) (-v) := by
    obtain ⟨C, hC, β, hβ0, hβα, hb⟩ := hv_growth
    exact ⟨C, hC, β, hβ0, hβα, fun x t ht ↦ by simpa [abs_neg] using hb x t ht⟩
  refine isViscositySubsol_of_classical hα0 hα1 hopen hbdd hv_cont.neg hneg_growth
    hv_cd.neg ?_
  intro x₀ t₀ hΩ
  obtain ⟨r_b, hr_b, hcb_b⟩ := exists_closed_nbhdCyl_subset_open hopen hΩ
  have hsub_v : Metric.ball x₀ r_b ×ˢ Set.Ioo (t₀ - r_b) (t₀ + r_b) ⊆ Ω :=
    (Set.prod_mono Metric.ball_subset_closedBall Set.Ioo_subset_Icc_self).trans hcb_b
  have hd_v : DifferentiableAt ℝ (fun t ↦ v (x₀, t)) t₀ :=
    differentiableAt_snd_of_contDiffOn isOpen_Ioo (hv_cd.mono hsub_v)
      (mem_nbhdCyl_self x₀ t₀ hr_b)
  have hderiv_neg : deriv (fun t ↦ (-v) (x₀, t)) t₀ = -deriv (fun t ↦ v (x₀, t)) t₀ :=
    hd_v.hasDerivAt.neg.deriv
  rw [hderiv_neg, nonlocalInfLap_neg]
  linarith [hv_pde x₀ t₀ hΩ]

end ClassicalSubSupersol


section RadialHolderCone

variable {n : ℕ}

private lemma exists_rpow_ratio_bound {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hβα : β < α) :
    ∃ M : ℝ, M < 1 ∧ ∀ r : ℝ, 1 < r → (r ^ β - 1) / (r - 1) ^ α ≤ M := by
  have hαmβ : 0 < α - β := sub_pos.2 hβα
  let r₁ : ℝ := max 2 ((2 : ℝ) ^ ((1 + α) / (α - β)))
  have hr₁_ge2 : 2 ≤ r₁ := le_max_left 2 _
  have hr₁_pos : 0 < r₁ := by linarith
  have hcont_f : ContinuousOn (fun r : ℝ ↦ (r ^ β - 1) / (r - 1) ^ α) (Set.Icc 2 r₁) := by
    refine ContinuousOn.div ?_ ?_ (fun r hr ↦ (Real.rpow_pos_of_pos (by linarith [hr.1]) α).ne')
    · exact (continuousOn_id.rpow_const
        (fun r hr ↦ Or.inl (by dsimp at *; linarith [hr.1]))).sub continuousOn_const
    · exact (continuousOn_id.sub continuousOn_const).rpow_const
        (fun r hr ↦ Or.inl (by dsimp at *; linarith [hr.1]))
  obtain ⟨r_star, hr_star_mem, hr_star_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(2 : ℝ), le_rfl, hr₁_ge2⟩ hcont_f
  let M₂ := (r_star ^ β - 1) / (r_star - 1) ^ α
  have hM₂_lt1 : M₂ < 1 := by
    have hr_gt1 : 1 < r_star := by linarith [hr_star_mem.1]
    have hrs_pos : 0 < r_star - 1 := sub_pos.2 hr_gt1
    have hsubadd : r_star ^ α ≤ 1 + (r_star - 1) ^ α := by
      have h1 := Real.rpow_add_le_add_rpow zero_le_one hrs_pos.le hα0.le hα1
      simpa [add_sub_cancel] using h1
    have hlt_pow : r_star ^ β < r_star ^ α := Real.rpow_lt_rpow_of_exponent_lt hr_gt1 hβα
    rw [div_lt_one (Real.rpow_pos_of_pos hrs_pos α)]
    linarith
  refine ⟨max β (max M₂ (1 / 2)),
    max_lt (by linarith) (max_lt hM₂_lt1 (by norm_num)), fun r hr ↦ ?_⟩
  by_cases hr2 : r ≤ 2
  · let s := r - 1
    have hs_pos : 0 < s := sub_pos.2 hr
    have hs_le1 : s ≤ 1 := by dsimp [s]; linarith
    have hbern : r ^ β ≤ 1 + s * β := by
      have h1 := rpow_one_add_le_one_add_mul_self (s := s) (by linarith) hβ0.le
        (by linarith)
      simpa [s, add_sub_cancel, mul_comm β] using h1
    have hs_pow : s ≤ s ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hs_pos hs_le1 hα1
    have hdiv_le : (r ^ β - 1) / s ^ α ≤ β := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hs_pos α)]
      nlinarith
    exact hdiv_le.trans (le_max_left _ _)
  · push Not at hr2
    by_cases hrr₁ : r ≤ r₁
    · exact (hr_star_max ⟨hr2.le, hrr₁⟩).trans
        ((le_max_left M₂ (1 / 2)).trans (le_max_right _ _))
    · push Not at hrr₁
      have hr_pos : 0 < r := by linarith
      have hrs_ge : r / 2 ≤ r - 1 := by linarith
      have hden : (r / 2) ^ α ≤ (r - 1) ^ α :=
        Real.rpow_le_rpow (by positivity) hrs_ge hα0.le
      have hnum : r ^ β - 1 ≤ r ^ β := by linarith
      have hdiv_le1 : (r ^ β - 1) / (r - 1) ^ α ≤ r ^ β / (r / 2) ^ α :=
        div_le_div₀ (Real.rpow_nonneg hr_pos.le β) hnum
          (Real.rpow_pos_of_pos (by positivity) α) hden
      have hrew : r ^ β / (r / 2) ^ α = (2 : ℝ) ^ α * r ^ (β - α) := by
        rw [Real.div_rpow hr_pos.le zero_le_two, div_div_eq_mul_div, mul_comm (r ^ β),
          mul_div_assoc, ← Real.rpow_sub hr_pos]
      have hpow_neg : r ^ (β - α) ≤ ((2 : ℝ) ^ ((1 + α) / (α - β))) ^ (β - α) :=
        Real.rpow_le_rpow_of_nonpos (by positivity)
          ((le_max_right 2 _).trans hrr₁.le) (by linarith)
      have hpow_simp : ((2 : ℝ) ^ ((1 + α) / (α - β))) ^ (β - α) =
          (2 : ℝ) ^ (-(1 + α)) := by
        rw [← Real.rpow_mul zero_le_two]
        congr 1
        field_simp [hαmβ.ne']
        ring
      have hprod : (2 : ℝ) ^ α * r ^ (β - α) ≤ 1 / 2 := by
        calc (2 : ℝ) ^ α * r ^ (β - α)
            ≤ (2 : ℝ) ^ α * (2 : ℝ) ^ (-(1 + α)) :=
              mul_le_mul_of_nonneg_left (hpow_neg.trans_eq hpow_simp)
                (Real.rpow_nonneg zero_le_two α)
          _ = (2 : ℝ) ^ (α + -(1 + α)) := (Real.rpow_add zero_lt_two _ _).symm
          _ = (2 : ℝ) ^ (-1 : ℝ) := by congr 1; ring
          _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
      exact (hdiv_le1.trans (hrew ▸ hprod)).trans
        ((le_max_right M₂ (1 / 2)).trans (le_max_right _ _))

/-- Radial Hölder cone estimate (cf. Chambolle–Lindgren–Monneau 2012, Lemma 8.3, used in
Lemma 4.7): for $0 < \beta < \alpha \le 1$, $R > 0$, and
$0 < \|x - x_0\| < R$,
$(\mathcal{L}_\infty)^\alpha \min(\|\cdot - x_0\|^\beta, R^\beta)(x, t) \le
-C(\alpha, \beta) \|x - x_0\|^{\beta - \alpha}$ for an explicit constant $C(\alpha, \beta) > 0$. -/
theorem nonlocalInfLap_min_rpow_le {α β R : ℝ} (hn : 0 < n) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hβα : β < α) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ x : EuclideanSpace ℝ (Fin n)),
      x ∈ Metric.ball x₀ R → x ≠ x₀ → ∀ t : ℝ,
      nonlocalInfLap α (fun p ↦ min (‖p.1 - x₀‖ ^ β) (R ^ β)) x t ≤
        -C * ‖x - x₀‖ ^ (β - α) := by
  obtain ⟨M, hM_lt1, hM_bound⟩ := exists_rpow_ratio_bound hα0 hα1 hβ0 hβα
  refine ⟨1 - M, sub_pos.2 hM_lt1, fun x₀ x hx hx₀ t ↦ ?_⟩
  have hd_pos : 0 < ‖x - x₀‖ := norm_sub_pos_iff.2 hx₀
  have hd_lt_R : ‖x - x₀‖ < R := by simpa [dist_eq_norm] using hx
  have hval_x : min (‖x - x₀‖ ^ β) (R ^ β) = ‖x - x₀‖ ^ β :=
    min_eq_left (Real.rpow_le_rpow hd_pos.le hd_lt_R.le hβ0.le)
  have hneg_le : nonlocalInfLapNeg α (fun p ↦ min (‖p.1 - x₀‖ ^ β) (R ^ β)) x t ≤
      -‖x - x₀‖ ^ (β - α) := by
    rw [nonlocalInfLapNeg_def]
    have hbb : BddBelow ((fun y ↦
        (min (‖y - x₀‖ ^ β) (R ^ β) - min (‖x - x₀‖ ^ β) (R ^ β)) / ‖x - y‖ ^ α) ''
        {y | y ≠ x}) := by
      refine ⟨-‖x - x₀‖ ^ (β - α), ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      rw [hval_x]
      have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.2 (Ne.symm hy)
      by_cases hy_ge : ‖x - x₀‖ ≤ ‖y - x₀‖
      · have hnum : 0 ≤ min (‖y - x₀‖ ^ β) (R ^ β) - ‖x - x₀‖ ^ β :=
          sub_nonneg.2 (le_min (Real.rpow_le_rpow hd_pos.le hy_ge hβ0.le)
            (Real.rpow_le_rpow hd_pos.le hd_lt_R.le hβ0.le))
        exact (neg_nonpos.2 (Real.rpow_nonneg hd_pos.le _)).trans
          (div_nonneg hnum (Real.rpow_nonneg hxy_pos.le α))
      · push Not at hy_ge
        have hds_pos : 0 < ‖x - x₀‖ - ‖y - x₀‖ := sub_pos.2 hy_ge
        have hds_le_xy : ‖x - x₀‖ - ‖y - x₀‖ ≤ ‖x - y‖ := by
          have htri : ‖x - x₀‖ ≤ ‖x - y‖ + ‖y - x₀‖ := by
            simpa using norm_add_le (x - y) (y - x₀)
          linarith
        dsimp only
        rw [min_eq_left (Real.rpow_le_rpow (norm_nonneg _) (by linarith) hβ0.le)]
        have hnum_le : ‖x - x₀‖ ^ β - ‖y - x₀‖ ^ β ≤
            ‖x - x₀‖ ^ (β - α) * (‖x - x₀‖ - ‖y - x₀‖) ^ α := by
          by_cases hy0 : y = x₀
          · subst hy0
            rw [sub_self, norm_zero, Real.zero_rpow hβ0.ne', sub_zero, sub_zero,
              ← Real.rpow_add hd_pos, sub_add_cancel]
          · have hy_pos : 0 < ‖y - x₀‖ := norm_sub_pos_iff.2 hy0
            let t := ‖y - x₀‖ / ‖x - x₀‖
            have ht0 : 0 < t := div_pos hy_pos hd_pos
            have ht1 : t ≤ 1 := (div_le_one hd_pos).2 hy_ge.le
            have ht_rpow : t ≤ t ^ β := by
              simpa using Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith : β ≤ 1)
            let u := (‖x - x₀‖ - ‖y - x₀‖) / ‖x - x₀‖
            have hu0 : 0 < u := div_pos hds_pos hd_pos
            have hu1 : u ≤ 1 := (div_le_one hd_pos).2 (sub_le_self _ (norm_nonneg _))
            have hu_rpow : u ≤ u ^ α := by
              simpa using Real.rpow_le_rpow_of_exponent_ge hu0 hu1 hα1
            have htu : 1 - t ^ β ≤ u ^ α := by
              have htu_eq : 1 - t = u := by dsimp [t, u]; field_simp [hd_pos.ne']
              linarith
            have hmul := mul_le_mul_of_nonneg_left htu (Real.rpow_nonneg hd_pos.le β)
            have hlhs : ‖x - x₀‖ ^ β * (1 - t ^ β) = ‖x - x₀‖ ^ β - ‖y - x₀‖ ^ β := by
              dsimp [t]
              rw [Real.div_rpow (norm_nonneg _) hd_pos.le, mul_sub, mul_one,
                mul_div_cancel₀ _ (Real.rpow_pos_of_pos hd_pos β).ne']
            have hrhs : ‖x - x₀‖ ^ β * u ^ α =
                ‖x - x₀‖ ^ (β - α) * (‖x - x₀‖ - ‖y - x₀‖) ^ α := by
              dsimp [u]
              rw [Real.div_rpow hds_pos.le hd_pos.le, Real.rpow_sub hd_pos]
              field_simp [(Real.rpow_pos_of_pos hd_pos α).ne']
            linarith
        have hden_le : (‖x - x₀‖ - ‖y - x₀‖) ^ α ≤ ‖x - y‖ ^ α :=
          Real.rpow_le_rpow hds_pos.le hds_le_xy hα0.le
        rw [← neg_le_neg_iff, neg_neg, ← neg_div, neg_sub]
        calc (‖x - x₀‖ ^ β - ‖y - x₀‖ ^ β) / ‖x - y‖ ^ α
            ≤ (‖x - x₀‖ ^ (β - α) * (‖x - x₀‖ - ‖y - x₀‖) ^ α) / ‖x - y‖ ^ α :=
              div_le_div_of_nonneg_right hnum_le (Real.rpow_nonneg hxy_pos.le α)
          _ ≤ (‖x - x₀‖ ^ (β - α) * ‖x - y‖ ^ α) / ‖x - y‖ ^ α :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hden_le
                (Real.rpow_nonneg hd_pos.le _)) (Real.rpow_nonneg hxy_pos.le α)
          _ = ‖x - x₀‖ ^ (β - α) := by
              field_simp [(Real.rpow_pos_of_pos hxy_pos α).ne']
    refine (csInf_le hbb ⟨x₀, Ne.symm hx₀, rfl⟩).trans_eq ?_
    dsimp only
    rw [hval_x, sub_self, norm_zero, Real.zero_rpow hβ0.ne', min_eq_left (Real.rpow_nonneg hR.le β),
      zero_sub, neg_div, ← Real.rpow_sub hd_pos]
  have hpos_le : nonlocalInfLapPos α (fun p ↦ min (‖p.1 - x₀‖ ^ β) (R ^ β)) x t ≤
      M * ‖x - x₀‖ ^ (β - α) := by
    rw [nonlocalInfLapPos_def]
    obtain ⟨y₀, hy₀⟩ := nonempty_ne_point hn x
    refine csSup_le ⟨_, ⟨y₀, hy₀, rfl⟩⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [hval_x]
    have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.2 (Ne.symm hy)
    by_cases hy_le : ‖y - x₀‖ ≤ ‖x - x₀‖
    · have hnum : min (‖y - x₀‖ ^ β) (R ^ β) - ‖x - x₀‖ ^ β ≤ 0 :=
        sub_nonpos.2 ((min_le_left _ _).trans (Real.rpow_le_rpow (norm_nonneg _) hy_le hβ0.le))
      have hM_nonneg : 0 ≤ M := by
        have h2 := hM_bound 2 one_lt_two
        have hpos2 : 0 < ((2 : ℝ) ^ β - 1) / (2 - 1) ^ α := by
          have h1 : (1 : ℝ) < (2 : ℝ) ^ β := Real.one_lt_rpow one_lt_two hβ0
          positivity
        linarith
      exact (div_nonpos_of_nonpos_of_nonneg hnum (Real.rpow_nonneg hxy_pos.le α)).trans
        (mul_nonneg hM_nonneg (Real.rpow_nonneg hd_pos.le _))
    · push Not at hy_le
      let s := min ‖y - x₀‖ R
      have hs_gt : ‖x - x₀‖ < s := lt_min hy_le hd_lt_R
      have hxy_ge : s - ‖x - x₀‖ ≤ ‖x - y‖ := by
        have htri : ‖y - x₀‖ ≤ ‖y - x‖ + ‖x - x₀‖ := by
          simpa using norm_add_le (y - x) (x - x₀)
        rw [norm_sub_rev y x] at htri
        have hs_le : s ≤ ‖y - x₀‖ := min_le_left _ _
        linarith
      have hmin_eq : min (‖y - x₀‖ ^ β) (R ^ β) = s ^ β := by
        dsimp [s]
        rcases le_total ‖y - x₀‖ R with h | h
        · rw [min_eq_left (Real.rpow_le_rpow (norm_nonneg _) h hβ0.le), min_eq_left h]
        · rw [min_eq_right (Real.rpow_le_rpow hR.le h hβ0.le), min_eq_right h]
      rw [hmin_eq]
      let r := s / ‖x - x₀‖
      have hr_gt1 : 1 < r := (one_lt_div hd_pos).2 hs_gt
      have hnum_eq : s ^ β - ‖x - x₀‖ ^ β = ‖x - x₀‖ ^ β * (r ^ β - 1) := by
        dsimp [r]
        rw [Real.div_rpow (by linarith) hd_pos.le]
        field_simp [(Real.rpow_pos_of_pos hd_pos β).ne']
      have hden_ge : ‖x - x₀‖ ^ α * (r - 1) ^ α ≤ ‖x - y‖ ^ α := by
        have h1 : ‖x - x₀‖ * (r - 1) = s - ‖x - x₀‖ := by
          dsimp [r]; field_simp [hd_pos.ne']
        rw [← Real.mul_rpow hd_pos.le (sub_nonneg.2 hr_gt1.le), h1]
        exact Real.rpow_le_rpow (sub_nonneg.2 hs_gt.le) hxy_ge hα0.le
      calc (s ^ β - ‖x - x₀‖ ^ β) / ‖x - y‖ ^ α
          ≤ (‖x - x₀‖ ^ β * (r ^ β - 1)) / (‖x - x₀‖ ^ α * (r - 1) ^ α) := by
            rw [hnum_eq]
            exact div_le_div_of_nonneg_left
              (mul_nonneg (Real.rpow_nonneg hd_pos.le β)
                (sub_nonneg.2 (Real.one_le_rpow hr_gt1.le hβ0.le)))
              (mul_pos (Real.rpow_pos_of_pos hd_pos α)
                (Real.rpow_pos_of_pos (sub_pos.2 hr_gt1) α)) hden_ge
        _ = ((r ^ β - 1) / (r - 1) ^ α) * ‖x - x₀‖ ^ (β - α) := by
            rw [Real.rpow_sub hd_pos]
            field_simp [(Real.rpow_pos_of_pos hd_pos α).ne',
              (Real.rpow_pos_of_pos (sub_pos.2 hr_gt1) α).ne']
        _ ≤ M * ‖x - x₀‖ ^ (β - α) :=
            mul_le_mul_of_nonneg_right (hM_bound r hr_gt1) (Real.rpow_nonneg hd_pos.le _)
  rw [nonlocalInfLap_def]
  linarith

end RadialHolderCone

section CylinderAndGeneralBarriers

variable {n : ℕ}

/-- Reduced parabolic boundary $\partial \tilde{Q}_T = \overline{E} \times \{T_0\} \cup
\partial E \times (T_0, T]$ of $\mathcal{Q}_T = E \times (T_0, T)$ (Section 4.3). -/
@[expose, nolint defsWithUnderscore]
def parabolicCylReducedBoundary (E : Set (EuclideanSpace ℝ (Fin n))) (T₀ T : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  closure E ×ˢ {T₀} ∪ frontier E ×ˢ Set.Ioc T₀ T

theorem parabolicCylReducedBoundary_def (E : Set (EuclideanSpace ℝ (Fin n))) (T₀ T : ℝ) :
    parabolicCylReducedBoundary E T₀ T =
      closure E ×ˢ {T₀} ∪ frontier E ×ˢ Set.Ioc T₀ T := rfl

/-- Bottom quadratic-linear barrier Eq. (4.8) for any bounded open
$\Omega \subseteq E \times (T_0, T)$ with $T_0 \le \mathrm{timeInf}\,\Omega$ and
$\mathrm{timeSup}\,\Omega \le T$ at
$(x_0, T_0) \in \partial \Omega \cap (\overline{E} \times \{T_0\})$. -/
theorem exists_bottom_barrier_on_slab {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hbddE : Bornology.IsBounded E)
    {T₀ T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hsubE : Ω ⊆ parabolicCyl E T₀ T)
    (hT₀_le : T₀ ≤ timeInf Ω) (hT_ge : timeSup Ω ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ closure E)
    (hfr : (x₀, T₀) ∈ frontier Ω) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, IsBarrier α Ω (x₀, T₀) ψ := by
  let R := Metric.diam E + 2
  have hR_pos : 0 < R := by linarith [Metric.diam_nonneg (s := E)]
  let cα := (R + Metric.diam E) * R ^ (1 - α)
  have hcα_pos : 0 < cα := by
    have : 0 < R + Metric.diam E := by linarith [Metric.diam_nonneg (s := E)]
    positivity
  let ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun p ↦ min (‖p.1 - x₀‖ ^ 2) (R ^ 2) + cα * (p.2 - T₀)
  have hψ_cont : Continuous ψ :=
    ((continuous_fst.sub continuous_const).norm.pow 2 |>.min continuous_const).add
      (continuous_const.mul (continuous_snd.sub continuous_const))
  have hψ_nonneg : ∀ p ∈ parabolicDomain Ω, 0 ≤ ψ p := by
    intro p hp
    dsimp [ψ]
    have ht : 0 ≤ p.2 - T₀ := sub_nonneg.2 (hT₀_le.trans hp.2.1)
    exact add_nonneg (le_min (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hcα_pos.le ht)
  have hψ_bnd : ∃ Mψ : ℝ, ∀ p ∈ parabolicDomain Ω, |ψ p| ≤ Mψ := by
    refine ⟨R ^ 2 + cα * (T - T₀), fun p hp ↦ ?_⟩
    rw [abs_of_nonneg (hψ_nonneg p hp)]
    dsimp [ψ]
    have ht : p.2 - T₀ ≤ T - T₀ := sub_le_sub_right (hp.2.2.trans hT_ge) T₀
    exact add_le_add (min_le_right _ _) (mul_le_mul_of_nonneg_left ht hcα_pos.le)
  have hψ_cd : ContDiffOn ℝ 1 ψ Ω := by
    intro p hp
    have hpE : p.1 ∈ E := (hsubE hp).1
    have hd_le : ‖p.1 - x₀‖ ≤ Metric.diam E := by
      rw [← dist_eq_norm, ← Metric.diam_closure]
      exact Metric.dist_le_diam_of_mem hbddE.closure (subset_closure hpE) hx₀
    have hd_lt : ‖p.1 - x₀‖ < R := by dsimp [R]; linarith
    have hopen_ball : {q : EuclideanSpace ℝ (Fin n) × ℝ | ‖q.1 - x₀‖ < R} ∈ 𝓝 p :=
      (isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const).mem_nhds hd_lt
    have heq_ball : ∀ q ∈ {q : EuclideanSpace ℝ (Fin n) × ℝ | ‖q.1 - x₀‖ < R},
        ψ q = ‖q.1 - x₀‖ ^ 2 + cα * (q.2 - T₀) := fun q hq ↦ by
      dsimp [ψ]; rw [min_eq_left (pow_le_pow_left₀ (norm_nonneg _) hq.le 2)]
    have hsmooth : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ‖q.1 - x₀‖ ^ 2 + cα * (q.2 - T₀)) :=
      ((contDiff_fst.sub contDiff_const).norm_sq ℝ).add
        (contDiff_const.mul (contDiff_snd.sub contDiff_const))
    exact (hsmooth.contDiffAt.congr_of_eventuallyEq
      (Filter.Eventually.mono hopen_ball heq_ball)).contDiffWithinAt
  have hψ_sup : IsViscositySupersol α Ω 0 ψ := by
    refine isViscositySupersol_of_classical hα0 hα1 hopen hbdd hψ_cont.continuousOn
      (hasSubAlphaGrowth_of_bdd hα0 (fun x t ht ↦ hψ_bnd.choose_spec (x, t) ⟨trivial, ht⟩))
      hψ_cd ?_
    intro x t hxt
    have hderiv_t : deriv (fun s ↦ ψ (x, s)) t = cα := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ cα * (s - T₀)) (cα * 1) t :=
        ((hasDerivAt_id t).sub_const T₀).const_mul cα
      have hd2 := (hasDerivAt_const t (min (‖x - x₀‖ ^ 2) (R ^ 2))).add hd1
      have hderiv_eq : deriv (fun s ↦ ψ (x, s)) t =
          deriv ((fun _ : ℝ ↦ min (‖x - x₀‖ ^ 2) (R ^ 2)) + fun s : ℝ ↦ cα * (s - T₀)) t := rfl
      rw [hderiv_eq, hd2.deriv]; ring
    have hlap_eq : nonlocalInfLap α ψ x t =
        nonlocalInfLap α (fun q ↦ min (‖q.1 - x₀‖ ^ 2) (R ^ 2)) x t := by
      rw [nonlocalInfLap_def, nonlocalInfLap_def, nonlocalInfLapPos_def, nonlocalInfLapPos_def,
        nonlocalInfLapNeg_def, nonlocalInfLapNeg_def]
      have hdiff : ∀ y : EuclideanSpace ℝ (Fin n),
          ψ (y, t) - ψ (x, t) =
            min (‖y - x₀‖ ^ 2) (R ^ 2) - min (‖x - x₀‖ ^ 2) (R ^ 2) := by
        intro y; dsimp [ψ]; ring
      simp only [hdiff]
    have hlap_le : nonlocalInfLap α ψ x t ≤ cα := by
      rw [hlap_eq]
      by_cases hn : n = 0
      · subst hn; rw [nonlocalInfLap_zero_dim]; exact hcα_pos.le
      · have hxE : x ∈ E := (hsubE hxt).1
        have hd_le : ‖x - x₀‖ ≤ Metric.diam E := by
          rw [← dist_eq_norm, ← Metric.diam_closure]
          exact Metric.dist_le_diam_of_mem hbddE.closure (subset_closure hxE) hx₀
        have hd_lt : ‖x - x₀‖ < R := by dsimp [R]; linarith
        rw [nonlocalInfLap_min_sq (Nat.pos_of_ne_zero hn) hα0 hα1 hR_pos x₀ x
          (Metric.mem_ball.2 (by rwa [dist_eq_norm])) t]
        have hcone := one_lt_coneAux_le_two hα0 hα1
        have hpow1 : (R - ‖x - x₀‖) ^ (1 - α) ≤ R ^ (1 - α) :=
          Real.rpow_le_rpow (by linarith) (by linarith [norm_nonneg (x - x₀)]) (by linarith)
        have h1 : (R + ‖x - x₀‖) * (R - ‖x - x₀‖) ^ (1 - α) ≤ cα :=
          mul_le_mul (by dsimp [R]; linarith) hpow1
            (Real.rpow_nonneg (by linarith) _)
            (by dsimp [R]; linarith [Metric.diam_nonneg (s := E)])
        have h2 : 0 ≤ ‖x - x₀‖ ^ (2 - α) * coneAux α :=
          mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by linarith)
        linarith
    linarith
  have hψ_zero : ψ (x₀, T₀) = 0 := by
    dsimp [ψ]
    rw [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      min_eq_left (sq_nonneg R), sub_self]
    ring
  refine ⟨ψ, (isBarrier_iff α Ω (x₀, T₀) ψ).2 ⟨hfr, hψ_nonneg, hψ_cont.continuousOn,
    hψ_sup, fun δ hδ ↦ ?_, hψ_zero, hψ_zero ▸ hψ_cont.continuousAt.continuousWithinAt⟩⟩
  let δ₁ := min (δ / 2) 1
  have hδ₁ : 0 < δ₁ := lt_min (half_pos hδ) zero_lt_one
  refine ⟨min (δ₁ ^ 2) (cα * δ₁), by positivity, fun p hp hdist ↦ ?_⟩
  by_cases hx_far : δ₁ ≤ ‖p.1 - x₀‖
  · have hδ₁_le_R : δ₁ ≤ R := by
      have h1 : δ₁ ≤ 1 := min_le_right _ _
      have h2 : 0 ≤ Metric.diam E := Metric.diam_nonneg
      dsimp [R]; linarith
    have hsq : δ₁ ^ 2 ≤ min (‖p.1 - x₀‖ ^ 2) (R ^ 2) :=
      le_min (pow_le_pow_left₀ hδ₁.le hx_far 2) (pow_le_pow_left₀ hδ₁.le hδ₁_le_R 2)
    have ht_nonneg : 0 ≤ cα * (p.2 - T₀) :=
      mul_nonneg hcα_pos.le (sub_nonneg.2 (hT₀_le.trans hp.2.1))
    exact (min_le_left _ _).trans (by dsimp [ψ]; linarith)
  · push Not at hx_far
    have hδ₁_lt : δ₁ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have ht_far : δ₁ ≤ p.2 - T₀ := by
      rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq] at hdist
      dsimp only at hdist
      have hge0 : 0 ≤ p.2 - T₀ := sub_nonneg.2 (hT₀_le.trans hp.2.1)
      rw [abs_of_nonneg hge0] at hdist
      rcases le_max_iff.1 hdist with hx | ht
      · linarith
      · linarith
    exact (min_le_right _ _).trans
      (by dsimp [ψ]; nlinarith [le_min (sq_nonneg ‖p.1 - x₀‖) (sq_nonneg R)])

/-- Lateral Hölder-quadratic barrier Eq. (4.9) for any bounded open
$\Omega \subseteq E \times (T_0, T)$ ($E$ open, $n \ge 1$) with
$T_0 \le \mathrm{timeInf}\,\Omega$ and $\mathrm{timeSup}\,\Omega \le T$ at
$(x_0, t_0) \in \partial \Omega \cap (\partial E \times (T_0, T])$. -/
theorem exists_lateral_barrier_on_slab {α : ℝ} (hn : 0 < n) (hα0 : 0 < α) (hα1 : α ≤ 1)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hopenE : IsOpen E) (hbddE : Bornology.IsBounded E)
    {T₀ T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hsubE : Ω ⊆ parabolicCyl E T₀ T)
    (hT₀_le : T₀ ≤ timeInf Ω) (hT_ge : timeSup Ω ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (hx₀ : x₀ ∈ frontier E) (ht₀ : t₀ ∈ Set.Ioc T₀ T)
    (hfr : (x₀, t₀) ∈ frontier Ω) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, IsBarrier α Ω (x₀, t₀) ψ := by
  let β := α / 2
  have hβ0 : 0 < β := half_pos hα0
  have hβα : β < α := half_lt_self hα0
  let R := Metric.diam E + 2
  have hR_pos : 0 < R := by linarith [Metric.diam_nonneg (s := E)]
  obtain ⟨C, hC_pos, hcone_est⟩ := nonlocalInfLap_min_rpow_le hn hα0 hα1 hβ0 hβα hR_pos
  have hT_lt : T₀ < T := lt_of_lt_of_le ht₀.1 ht₀.2
  let kβ := C * R ^ (β - α) / (2 * (T - T₀) + 1)
  have hkβ_pos : 0 < kβ := div_pos (mul_pos hC_pos (Real.rpow_pos_of_pos hR_pos _)) (by linarith)
  let ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun p ↦ min (‖p.1 - x₀‖ ^ β) (R ^ β) + kβ * (p.2 - t₀) ^ 2
  have hψ_cont : Continuous ψ :=
    (((continuous_fst.sub continuous_const).norm.rpow_const
      (fun _ ↦ Or.inr hβ0.le)).min continuous_const).add
      (continuous_const.mul ((continuous_snd.sub continuous_const).pow 2))
  have hψ_nonneg : ∀ p, 0 ≤ ψ p := fun p ↦ by
    dsimp [ψ]
    exact add_nonneg (le_min (Real.rpow_nonneg (norm_nonneg _) β) (Real.rpow_nonneg hR_pos.le β))
      (mul_nonneg hkβ_pos.le (sq_nonneg _))
  have hψ_bnd : ∃ Mψ : ℝ, ∀ p ∈ parabolicDomain Ω, |ψ p| ≤ Mψ := by
    refine ⟨R ^ β + kβ * (T - T₀) ^ 2, fun p hp ↦ ?_⟩
    rw [abs_of_nonneg (hψ_nonneg p)]
    dsimp [ψ]
    have ht1 : |p.2 - t₀| ≤ T - T₀ := by
      have hp1 : T₀ ≤ p.2 := hT₀_le.trans hp.2.1
      have hp2 : p.2 ≤ T := hp.2.2.trans hT_ge
      rw [abs_le]; constructor <;> linarith [ht₀.1, ht₀.2]
    have ht2 : (p.2 - t₀) ^ 2 ≤ (T - T₀) ^ 2 := by
      nlinarith [sq_abs (p.2 - t₀), abs_nonneg (p.2 - t₀)]
    exact add_le_add (min_le_right _ _) (mul_le_mul_of_nonneg_left ht2 hkβ_pos.le)
  have hx₀_notE : x₀ ∉ E := fun hxE ↦ hx₀.2 (by rw [hopenE.interior_eq]; exact hxE)
  have hψ_cd : ContDiffOn ℝ 1 ψ Ω := by
    intro p hp
    have hpE : p.1 ∈ E := (hsubE hp).1
    have hp_ne : p.1 ≠ x₀ := fun h ↦ hx₀_notE (h ▸ hpE)
    have hd_pos : 0 < ‖p.1 - x₀‖ := norm_sub_pos_iff.2 hp_ne
    have hd_le : ‖p.1 - x₀‖ ≤ Metric.diam E := by
      rw [← dist_eq_norm, ← Metric.diam_closure]
      exact Metric.dist_le_diam_of_mem hbddE.closure (subset_closure hpE) hx₀.1
    have hd_lt : ‖p.1 - x₀‖ < R := by dsimp [R]; linarith
    have hopen_ann : {q : EuclideanSpace ℝ (Fin n) × ℝ |
        0 < ‖q.1 - x₀‖ ∧ ‖q.1 - x₀‖ < R} ∈ 𝓝 p :=
      Filter.inter_mem
        ((isOpen_lt continuous_const (continuous_fst.sub continuous_const).norm).mem_nhds hd_pos)
        ((isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const).mem_nhds hd_lt)
    have heq_ann : ∀ q ∈ {q : EuclideanSpace ℝ (Fin n) × ℝ |
        0 < ‖q.1 - x₀‖ ∧ ‖q.1 - x₀‖ < R},
        ψ q = (‖q.1 - x₀‖ ^ 2) ^ (β / 2) + kβ * (q.2 - t₀) ^ 2 := by
      intro q hq
      dsimp [ψ]
      have hpow_eq : (‖q.1 - x₀‖ ^ 2) ^ (β / 2) = ‖q.1 - x₀‖ ^ β := by
        rw [← Real.rpow_natCast ‖q.1 - x₀‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
        congr 1; ring
      rw [min_eq_left (Real.rpow_le_rpow (norm_nonneg _) hq.2.le hβ0.le), hpow_eq]
    have hsmooth_at : ContDiffAt ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (‖q.1 - x₀‖ ^ 2) ^ (β / 2) + kβ * (q.2 - t₀) ^ 2) p := by
      have h1 : ContDiffAt ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ ‖q.1 - x₀‖ ^ 2) p :=
        ((contDiff_fst.sub contDiff_const).norm_sq ℝ).contDiffAt
      have h2 : ContDiffAt ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
          (‖q.1 - x₀‖ ^ 2) ^ (β / 2)) p := by
        exact (Real.contDiffAt_rpow_const_of_ne (p := β / 2)
          (sq_pos_of_pos hd_pos).ne').comp p h1
      have h3 : ContDiffAt ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
          kβ * (q.2 - t₀) ^ 2) p :=
        (contDiff_const.mul ((contDiff_snd.sub contDiff_const).pow 2)).contDiffAt
      exact h2.add h3
    exact (hsmooth_at.congr_of_eventuallyEq
      (Filter.Eventually.mono hopen_ann heq_ann)).contDiffWithinAt
  have hψ_sup : IsViscositySupersol α Ω 0 ψ := by
    refine isViscositySupersol_of_classical hα0 hα1 hopen hbdd hψ_cont.continuousOn
      (hasSubAlphaGrowth_of_bdd hα0 (fun x t ht ↦ hψ_bnd.choose_spec (x, t) ⟨trivial, ht⟩))
      hψ_cd ?_
    intro x t hxt
    have hxE : x ∈ E := (hsubE hxt).1
    have hx_ne : x ≠ x₀ := fun h ↦ hx₀_notE (h ▸ hxE)
    have hd_pos : 0 < ‖x - x₀‖ := norm_sub_pos_iff.2 hx_ne
    have hd_le : ‖x - x₀‖ ≤ Metric.diam E := by
      rw [← dist_eq_norm, ← Metric.diam_closure]
      exact Metric.dist_le_diam_of_mem hbddE.closure (subset_closure hxE) hx₀.1
    have hd_lt : ‖x - x₀‖ < R := by dsimp [R]; linarith
    have hderiv_t : deriv (fun s ↦ ψ (x, s)) t = 2 * kβ * (t - t₀) := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ kβ * (s - t₀) ^ 2)
          (kβ * (2 * (t - t₀) ^ 1 * 1)) t :=
        (((hasDerivAt_id t).sub_const t₀).pow 2).const_mul kβ
      have hd2 := (hasDerivAt_const t (min (‖x - x₀‖ ^ β) (R ^ β))).add hd1
      have hderiv_eq : deriv (fun s ↦ ψ (x, s)) t =
          deriv ((fun _ : ℝ ↦ min (‖x - x₀‖ ^ β) (R ^ β)) +
            fun s : ℝ ↦ kβ * (s - t₀) ^ 2) t := rfl
      rw [hderiv_eq, hd2.deriv]; ring
    have hlap_eq : nonlocalInfLap α ψ x t =
        nonlocalInfLap α (fun q ↦ min (‖q.1 - x₀‖ ^ β) (R ^ β)) x t := by
      rw [nonlocalInfLap_def, nonlocalInfLap_def, nonlocalInfLapPos_def, nonlocalInfLapPos_def,
        nonlocalInfLapNeg_def, nonlocalInfLapNeg_def]
      have hdiff : ∀ y : EuclideanSpace ℝ (Fin n),
          ψ (y, t) - ψ (x, t) =
            min (‖y - x₀‖ ^ β) (R ^ β) - min (‖x - x₀‖ ^ β) (R ^ β) := by
        intro y; dsimp [ψ]; ring
      simp only [hdiff]
    have hlap_le := hcone_est x₀ x (Metric.mem_ball.2 (by rwa [dist_eq_norm])) hx_ne t
    have hpow_ge : R ^ (β - α) ≤ ‖x - x₀‖ ^ (β - α) :=
      Real.rpow_le_rpow_of_nonpos hd_pos hd_lt.le (by linarith)
    have ht_ge : -(T - T₀) ≤ t - t₀ := by
      have ht_slab := (subset_parabolicDomain hopen hbdd hxt).2
      linarith [hT₀_le.trans ht_slab.1, ht₀.2]
    have hdt_ge : -2 * kβ * (T - T₀) ≤ deriv (fun s ↦ ψ (x, s)) t := by
      rw [hderiv_t]
      nlinarith
    have hkβ_bound : 2 * kβ * (T - T₀) ≤ C * R ^ (β - α) := by
      have hnum_pos : 0 < C * R ^ (β - α) :=
        mul_pos hC_pos (Real.rpow_pos_of_pos hR_pos (β - α))
      dsimp [kβ]
      rw [show 2 * (C * R ^ (β - α) / (2 * (T - T₀) + 1)) * (T - T₀) =
          C * R ^ (β - α) * (2 * (T - T₀)) / (2 * (T - T₀) + 1) by ring,
        div_le_iff₀ (by linarith)]
      nlinarith
    rw [hlap_eq]
    nlinarith
  have hψ_zero : ψ (x₀, t₀) = 0 := by
    dsimp [ψ]
    rw [sub_self, norm_zero, Real.zero_rpow hβ0.ne', min_eq_left (Real.rpow_nonneg hR_pos.le β),
      sub_self]
    ring
  refine ⟨ψ, (isBarrier_iff α Ω (x₀, t₀) ψ).2 ⟨hfr, fun p _ ↦ hψ_nonneg p,
    hψ_cont.continuousOn, hψ_sup, fun δ hδ ↦ ?_, hψ_zero,
    hψ_zero ▸ hψ_cont.continuousAt.continuousWithinAt⟩⟩
  let δ₁ := min (δ / 2) 1
  have hδ₁ : 0 < δ₁ := lt_min (half_pos hδ) zero_lt_one
  refine ⟨min (δ₁ ^ β) (kβ * δ₁ ^ 2), by positivity, fun p _ hdist ↦ ?_⟩
  by_cases hx_far : δ₁ ≤ ‖p.1 - x₀‖
  · have hδ₁_le_R : δ₁ ≤ R := by
      have h1 : δ₁ ≤ 1 := min_le_right _ _
      have h2 : 0 ≤ Metric.diam E := Metric.diam_nonneg
      dsimp [R]; linarith
    have hpow : δ₁ ^ β ≤ min (‖p.1 - x₀‖ ^ β) (R ^ β) :=
      le_min (Real.rpow_le_rpow hδ₁.le hx_far hβ0.le)
        (Real.rpow_le_rpow hδ₁.le hδ₁_le_R hβ0.le)
    have ht_nonneg : 0 ≤ kβ * (p.2 - t₀) ^ 2 := mul_nonneg hkβ_pos.le (sq_nonneg _)
    exact (min_le_left _ _).trans (by dsimp [ψ]; linarith)
  · push Not at hx_far
    have hδ₁_lt : δ₁ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have ht_far : δ₁ ≤ |p.2 - t₀| := by
      rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq] at hdist
      dsimp only at hdist
      rcases le_max_iff.1 hdist with hx | ht
      · linarith
      · linarith
    have htsq : δ₁ ^ 2 ≤ (p.2 - t₀) ^ 2 := by
      nlinarith [sq_abs (p.2 - t₀), abs_nonneg (p.2 - t₀)]
    have h0 : 0 ≤ min (‖p.1 - x₀‖ ^ β) (R ^ β) :=
      le_min (Real.rpow_nonneg (norm_nonneg _) β) (Real.rpow_nonneg hR_pos.le β)
    exact (min_le_right _ _).trans (by dsimp [ψ]; nlinarith)

/-- Lemma 4.7: For $0 < \alpha \le 1$ and a bounded open cylinder
$\mathcal{Q}_T = E \times (T_0, T)$ ($E \neq \emptyset$, $T_0 < T$), there exists a barrier at
every reduced boundary point $(x_0, t_0) \in \partial \tilde{Q}_T = \overline{E} \times \{T_0\} \cup
\partial E \times (T_0, T]$. -/
theorem exists_barrier_parabolicCyl {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {E : Set (EuclideanSpace ℝ (Fin n))}
    (hneE : E.Nonempty) (hopenE : IsOpen E) (hbddE : Bornology.IsBounded E)
    {T₀ T : ℝ} (hT : T₀ < T)
    {ξ₀ : EuclideanSpace ℝ (Fin n) × ℝ}
    (hξ₀ : ξ₀ ∈ parabolicCylReducedBoundary E T₀ T) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      IsBarrier α (parabolicCyl E T₀ T) ξ₀ ψ := by
  let Ω := parabolicCyl E T₀ T
  have hopen : IsOpen Ω := hopenE.prod isOpen_Ioo
  have hbdd : Bornology.IsBounded Ω := hbddE.prod (Metric.isBounded_Ioo T₀ T)
  have hT₀_eq : timeInf Ω = T₀ := timeInf_parabolicCyl hneE hT
  have hT_eq : timeSup Ω = T := timeSup_parabolicCyl hneE hT
  have hfr_eq : frontier Ω =
      closure E ×ˢ closure (Set.Ioo T₀ T) \ E ×ˢ Set.Ioo T₀ T := by
    dsimp [Ω]
    rw [frontier, parabolicCyl_def, closure_prod_eq, (hopenE.prod isOpen_Ioo).interior_eq]
  rcases hξ₀ with ⟨hx₀, ht₀⟩ | ⟨hx₀, ht₀⟩
  · rw [Set.mem_singleton_iff] at ht₀
    have hfr : ξ₀ ∈ frontier Ω := by
      rw [hfr_eq, closure_Ioo hT.ne]
      refine ⟨⟨hx₀, by rw [ht₀]; exact left_mem_Icc.2 hT.le⟩, fun h ↦ ?_⟩
      have : T₀ < T₀ := ht₀ ▸ h.2.1
      exact lt_irrefl T₀ this
    have hξ₀_eq : ξ₀ = (ξ₀.1, T₀) := Prod.ext rfl ht₀
    rw [hξ₀_eq]
    exact exists_bottom_barrier_on_slab hα0 hα1 hbddE hopen hbdd Subset.rfl
      hT₀_eq.ge hT_eq.le hx₀ (hξ₀_eq ▸ hfr)
  · have hn : 0 < n := by
      by_contra hn0
      have h0 : n = 0 := Nat.eq_zero_of_not_pos hn0
      subst h0
      obtain ⟨y₀, hy₀⟩ := hneE
      have huniv : E = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y y₀ ▸ hy₀
      rw [huniv, frontier_univ] at hx₀
      exact hx₀
    have hfr : ξ₀ ∈ frontier Ω := by
      rw [hfr_eq, closure_Ioo hT.ne]
      refine ⟨⟨hx₀.1, Set.Ioc_subset_Icc_self ht₀⟩, fun h ↦ ?_⟩
      have : ξ₀.1 ∈ interior E := by rw [hopenE.interior_eq]; exact h.1
      exact hx₀.2 this
    exact exists_lateral_barrier_on_slab hn hα0 hα1 hopenE hbddE hopen hbdd Subset.rfl
      hT₀_eq.ge hT_eq.le hx₀ ht₀ hfr

/-- Corollary 4.8: Let $0 < \alpha < 1$, $\mathcal{Q}_T = E \times (T_0, T)$ be a nonempty bounded
open cylinder, and $g : D_{\mathcal{Q}_T} \setminus \mathcal{Q}_T \to \mathbb{R}$ be continuous,
bounded, and have a limit at spatial infinity. Then $u := \underline{H}_g = \overline{H}_g$ is
the unique viscosity solution of $\partial_t u - (\mathcal{L}_\infty)^\alpha u = 0$ in
$\mathcal{Q}_T$ satisfying $u = g$ on $D_{\mathcal{Q}_T} \setminus \mathcal{Q}_T$ and
$\lim_{\xi \in \mathcal{Q}_T, \xi \to \xi_0} u(\xi) = g(\xi_0)$ for every
$\xi_0 \in \partial \tilde{Q}_T$. -/
theorem existence_uniqueness_viscositySol_parabolicCyl {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {E : Set (EuclideanSpace ℝ (Fin n))}
    (hneE : E.Nonempty) (hopenE : IsOpen E) (hbddE : Bornology.IsBounded E)
    {T₀ T : ℝ} (hT : T₀ < T)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g L : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain (parabolicCyl E T₀ T) \ parabolicCyl E T₀ T))
    (hg_bdd : ∀ p ∈ parabolicDomain (parabolicCyl E T₀ T) \ parabolicCyl E T₀ T, |g p| ≤ M_g)
    (hg_lim : Tendsto g
      (atSpatialInf (timeInf (parabolicCyl E T₀ T)) (timeSup (parabolicCyl E T₀ T))) (𝓝 L)) :
    let Ω := parabolicCyl E T₀ T
    let u := lowerPerronSol α Ω g
    (∀ p ∈ parabolicDomain Ω, lowerPerronSol α Ω g p = upperPerronSol α Ω g p) ∧
      IsViscositySol α Ω 0 u ∧
      (∀ p ∈ parabolicDomain Ω \ Ω, u p = g p) ∧
      (∀ ξ₀ ∈ parabolicCylReducedBoundary E T₀ T, Tendsto u (𝓝[Ω] ξ₀) (𝓝 (g ξ₀))) ∧
      (∀ w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
        IsViscositySol α Ω 0 w →
        (∃ Mw : ℝ, ∀ p ∈ parabolicDomain Ω, |w p| ≤ Mw) →
        (∀ p ∈ parabolicDomain Ω \ Ω, w p = g p) →
        (∀ ξ₀ ∈ parabolicCylReducedBoundary E T₀ T, Tendsto w (𝓝[Ω] ξ₀) (𝓝 (g ξ₀))) →
        ∀ p ∈ parabolicDomain Ω, w p = u p) := by
  intro Ω u
  have hne : Ω.Nonempty := hneE.prod (Set.nonempty_Ioo.2 hT)
  have hopen : IsOpen Ω := hopenE.prod isOpen_Ioo
  have hbdd : Bornology.IsBounded Ω := hbddE.prod (Metric.isBounded_Ioo T₀ T)
  have hT₀_eq : timeInf Ω = T₀ := timeInf_parabolicCyl hneE hT
  have hT_eq : timeSup Ω = T := timeSup_parabolicCyl hneE hT
  have hred_sub : reducedBoundary Ω ⊆ parabolicCylReducedBoundary E T₀ T := by
    rintro ⟨x, t⟩ hxt
    dsimp only [Ω, u, parabolicCylReducedBoundary] at hxt ⊢
    rw [reducedBoundary_def, hT₀_eq, hT_eq, frontier, parabolicCyl_def, closure_prod_eq,
      (hopenE.prod isOpen_Ioo).interior_eq, closure_Ioo hT.ne] at hxt
    rcases hxt with ⟨⟨⟨hx_cl, ht_cc⟩, hnot⟩, _, ht_co⟩
    by_cases ht0 : t = T₀
    · exact Or.inl ⟨hx_cl, ht0⟩
    · right
      have ht0_lt : T₀ < t := lt_of_le_of_ne ht_cc.1 (Ne.symm ht0)
      refine ⟨⟨hx_cl, ?_⟩, ht0_lt, ht_co.2.le⟩
      rw [hopenE.interior_eq]
      exact fun hxE ↦ hnot ⟨hxE, ht0_lt, ht_co.2⟩
  have hbar_all : ∀ ξ₀ ∈ parabolicCylReducedBoundary E T₀ T,
      ∃ ψ, IsBarrier α Ω ξ₀ ψ := fun _ hξ₀ ↦
    exists_barrier_parabolicCyl hα0 hα1.le hneE hopenE hbddE hT hξ₀
  have hmain := existence_uniqueness_viscositySol hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim
    (fun ξ₀ hξ₀ ↦ hbar_all ξ₀ (hred_sub hξ₀))
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, fun ξ₀ hξ₀ ↦ ?_,
    fun w hw_sol hw_bnd hw_compl hw_bdy ↦
      hmain.2.2.2.2 w hw_sol hw_bnd hw_compl (fun ξ₀ hξ₀ ↦ hw_bdy ξ₀ (hred_sub hξ₀))⟩
  obtain ⟨ψ, hψ⟩ := hbar_all ξ₀ hξ₀
  exact ((isRegularBoundaryPoint_iff α Ω g ξ₀).1
    (isRegularBoundaryPoint_of_isBarrier hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hψ)).2.2

/-- Lemma 4.9: For $0 < \alpha \le 1$ and any bounded open domain
$\Omega \subseteq E \times (T_0, T)$ ($E$ bounded open, $T_0 \le \mathrm{timeInf}\,\Omega$,
$\mathrm{timeSup}\,\Omega \le T$), there exist barriers at every boundary point
$\xi_0 = (x_0, t_0) \in \partial \Omega$ belonging either to
(1) $\overline{E} \times \{T_0\}$, or
(2) $\partial E \times (T_0, T]$. -/
theorem exists_barrier_general {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hopenE : IsOpen E) (hbddE : Bornology.IsBounded E)
    {T₀ T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hsubE : Ω ⊆ parabolicCyl E T₀ T)
    (hT₀_le : T₀ ≤ timeInf Ω) (hT_ge : timeSup Ω ≤ T)
    {ξ₀ : EuclideanSpace ℝ (Fin n) × ℝ} (hξ₀ : ξ₀ ∈ frontier Ω)
    (hcase : ξ₀ ∈ closure E ×ˢ {T₀} ∨ ξ₀ ∈ frontier E ×ˢ Set.Ioc T₀ T) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, IsBarrier α Ω ξ₀ ψ := by
  rcases hcase with ⟨hx₀, ht₀⟩ | ⟨hx₀, ht₀⟩
  · rw [Set.mem_singleton_iff] at ht₀
    have hξ₀_eq : ξ₀ = (ξ₀.1, T₀) := Prod.ext rfl ht₀
    rw [hξ₀_eq]
    exact exists_bottom_barrier_on_slab hα0 hα1 hbddE hopen hbdd hsubE
      hT₀_le hT_ge hx₀ (hξ₀_eq ▸ hξ₀)
  · have hn : 0 < n := by
      by_contra hn0
      have h0 : n = 0 := Nat.eq_zero_of_not_pos hn0
      subst h0
      have hneE : E.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, frontier_empty] at hx₀
        exact hx₀
      obtain ⟨y₀, hy₀⟩ := hneE
      have huniv : E = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y y₀ ▸ hy₀
      rw [huniv, frontier_univ] at hx₀
      exact hx₀
    exact exists_lateral_barrier_on_slab hn hα0 hα1 hopenE hbddE hopen hbdd hsubE
      hT₀_le hT_ge hx₀ ht₀ hξ₀

/-- Non-vacuity witness on the genuine cylinder $\mathcal{Q}_1 = B_1(0) \times (0, 1) \subset
\mathbb{R}^1 \times \mathbb{R}$ with $\alpha = 1/2$ and zero boundary data $g = 0$: all hypotheses
of `existence_uniqueness_viscositySol_parabolicCyl` are jointly satisfied, and the unique
viscosity solution vanishes identically on $D_{\mathcal{Q}_1}$. -/
theorem nonvacuity_unit_interval_cyl :
    let E : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let Ω := parabolicCyl E 0 1
    let u := lowerPerronSol (1 / 2) Ω 0
    (∀ p ∈ parabolicDomain Ω, u p = 0) ∧
      IsViscositySol (1 / 2) Ω 0 u ∧
      (∀ ξ₀ ∈ parabolicCylReducedBoundary E 0 1, Tendsto u (𝓝[Ω] ξ₀) (𝓝 0)) := by
  intro E Ω u
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hneE : E.Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hopenE : IsOpen E := Metric.isOpen_ball
  have hbddE : Bornology.IsBounded E := Metric.isBounded_ball
  have hT : (0 : ℝ) < 1 := zero_lt_one
  have hne : Ω.Nonempty := hneE.prod (Set.nonempty_Ioo.2 hT)
  have hopen : IsOpen Ω := hopenE.prod isOpen_Ioo
  have hbdd : Bornology.IsBounded Ω := hbddE.prod (Metric.isBounded_Ioo 0 1)
  have hg_cont : ContinuousOn (0 : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ)
      (parabolicDomain Ω \ Ω) := continuousOn_const
  have hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |(0 : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ) p| ≤ 0 :=
    fun _ _ ↦ by simp
  have hg_lim : Tendsto (0 : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ)
      (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 0) := tendsto_const_nhds
  have hzero_low : (0 : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ) ∈ perronLowerClass (1 / 2) Ω 0 := by
    have h1 := const_neg_mem_perronLowerClass hα0 hopen hbdd hg_bdd
    convert h1 using 1
    ext p; simp
  have hzero_upp : (0 : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ) ∈ perronUpperClass (1 / 2) Ω 0 :=
    const_mem_perronUpperClass hα0 hopen hbdd hg_bdd
  have hu_zero : ∀ p ∈ parabolicDomain Ω, u p = 0 := by
    intro p hp
    have h1 : (0 : ℝ) ≤ u p := by
      dsimp [u]
      rw [lowerPerronSol_def]
      refine le_csSup ⟨0, ?_⟩ ⟨0, hzero_low, rfl⟩
      rintro _ ⟨f, hf, rfl⟩
      exact mem_perronLowerClass_le hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hf hp
    have h2 : u p ≤ 0 :=
      (lowerPerronSol_le_upperPerronSol hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp).trans
        (by
          rw [upperPerronSol_def]
          refine csInf_le ⟨0, ?_⟩ ⟨0, hzero_upp, rfl⟩
          rintro _ ⟨f, hf, rfl⟩
          have := mem_perronUpperClass_ge hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hf hp
          linarith)
    linarith
  have hcor := existence_uniqueness_viscositySol_parabolicCyl hα0 hα1 hneE hopenE hbddE hT
    hg_cont hg_bdd hg_lim
  exact ⟨hu_zero, hcor.2.1, hcor.2.2.2.1⟩

/-- Counterexample to literal Proposition 4.3 (`main.tex:962-964`) under
literal Definition 4.2 (`main.tex:953-960`), which omits
$\lim_{\xi \in \Omega, \xi \to \xi_0} \psi(\xi) = 0$: on $\Omega = B_1(0) \times (0, 1) \subset
\mathbb{R}^1 \times \mathbb{R}$ with $\alpha = 1/2$, continuous bounded boundary data
$g(x, t) = \max(0, 1 - \|x\|) \, t$, and top boundary point $\xi_0 = (0, 1) \in \partial \Omega$,
the function $\psi(p) = 0$ if $p = \xi_0$ and $1$ otherwise satisfies all five literal conditions
of Definition 4.2, whereas $\underline{H}_g = \overline{H}_g = 0$ identically on $\Omega$ and
$g(\xi_0) = 1$, so $\xi_0$ is not a regular boundary point (`README.md#formalization-notes` §3). -/
theorem not_isRegularBoundaryPoint_of_literal_barrier :
    let E : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let Ω := parabolicCyl E 0 1
    let ξ₀ : EuclideanSpace ℝ (Fin 1) × ℝ := (0, 1)
    let g : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ := fun p ↦ max 0 (1 - ‖p.1‖) * p.2
    let ψ : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ :=
      fun p ↦ @ite _ (p = ξ₀) (Classical.propDecidable _) 0 1
    (ξ₀ ∈ frontier Ω ∧
      (∀ p ∈ parabolicDomain Ω, 0 ≤ ψ p) ∧
      ContinuousOn ψ Ω ∧
      IsViscositySupersol (1 / 2) Ω 0 ψ ∧
      (∀ δ > 0, ∃ c > 0, ∀ p ∈ parabolicDomain Ω, δ ≤ dist p ξ₀ → c ≤ ψ p) ∧
      ψ ξ₀ = 0) ∧
    ContinuousOn g (parabolicDomain Ω \ Ω) ∧
    (∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ 1) ∧
    Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 0) ∧
    (∀ p ∈ Ω, lowerPerronSol (1 / 2) Ω g p = 0 ∧ upperPerronSol (1 / 2) Ω g p = 0) ∧
    g ξ₀ = 1 ∧
    ¬ IsRegularBoundaryPoint (1 / 2) Ω g ξ₀ := by
  classical
  intro E Ω ξ₀ g ψ
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hneE : E.Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hopenE : IsOpen E := Metric.isOpen_ball
  have hbddE : Bornology.IsBounded E := Metric.isBounded_ball
  have hopen : IsOpen Ω := hopenE.prod isOpen_Ioo
  have hbdd : Bornology.IsBounded Ω := hbddE.prod (Metric.isBounded_Ioo 0 1)
  have hT₀ : timeInf Ω = 0 := timeInf_parabolicCyl hneE zero_lt_one
  have hT₁ : timeSup Ω = 1 := timeSup_parabolicCyl hneE zero_lt_one
  have hξ₀_fr : ξ₀ ∈ frontier Ω := by
    rw [frontier, show Ω = E ×ˢ Set.Ioo 0 1 from rfl, closure_prod_eq,
      (hopenE.prod isOpen_Ioo).interior_eq, closure_Ioo zero_ne_one]
    exact ⟨⟨subset_closure (Metric.mem_ball_self zero_lt_one), Set.right_mem_Icc.2 zero_le_one⟩,
      fun h ↦ lt_irrefl (1 : ℝ) h.2.2⟩
  have hψ_lit : ξ₀ ∈ frontier Ω ∧
      (∀ p ∈ parabolicDomain Ω, 0 ≤ ψ p) ∧
      ContinuousOn ψ Ω ∧
      IsViscositySupersol (1 / 2) Ω 0 ψ ∧
      (∀ δ > 0, ∃ c > 0, ∀ p ∈ parabolicDomain Ω, δ ≤ dist p ξ₀ → c ≤ ψ p) ∧
      ψ ξ₀ = 0 := by
    refine ⟨hξ₀_fr, fun p _ ↦ by dsimp [ψ]; split_ifs <;> norm_num,
      continuousOn_const.congr (fun p hp ↦ by
        dsimp [ψ]; exact ite_eq_right (fun h ↦ hp.2.2.ne (congrArg Prod.snd h))),
      isViscositySupersol_of_eq_Ioo hα0 hopen hbdd
        (M := 1) (fun p _ ↦ by dsimp [ψ]; split_ifs <;> norm_num)
        (fun x t ht ↦ by
          rw [hT₀, hT₁] at ht; dsimp [ψ]
          exact ite_eq_right (fun h ↦ ht.2.ne (congrArg Prod.snd h)))
        (isViscositySupersol_const hα0 Ω 1),
      fun δ hδ ↦ ⟨1, zero_lt_one, fun p _ hdist ↦ by
        have hne : p ≠ ξ₀ := dist_pos.1 (lt_of_lt_of_le hδ hdist)
        dsimp [ψ]; rw [ite_eq_right hne]⟩,
      by dsimp [ψ]; exact ite_eq_left rfl⟩
  have hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω) :=
    ((continuous_const.max (continuous_const.sub continuous_fst.norm)).mul
      continuous_snd).continuousOn
  have hg_slab : ∀ p ∈ parabolicDomain Ω, |g p| ≤ 1 := by
    intro p hp
    have ht := hp.2; rw [hT₀, hT₁] at ht
    have hm0 : 0 ≤ max 0 (1 - ‖p.1‖) := le_max_left _ _
    have hm1 : max 0 (1 - ‖p.1‖) ≤ 1 := max_le zero_le_one (sub_le_self 1 (norm_nonneg _))
    have hg0 : 0 ≤ g p := mul_nonneg hm0 ht.1
    rw [abs_of_nonneg hg0]
    dsimp [g]; nlinarith [ht.2]
  have hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ 1 := fun p hp ↦ hg_slab p hp.1
  have hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    rw [atSpatialInf_def, Filter.eventually_prod_iff]
    refine ⟨fun x ↦ 1 < ‖x‖,
      Filter.eventually_comap.2 (Filter.Eventually.mono
        (Filter.Ioi_mem_atTop 1) fun _ hx _ h ↦ h ▸ hx),
      fun _ ↦ True, Filter.Eventually.of_forall fun _ ↦ trivial, fun {x} hx {t} _ ↦ ?_⟩
    have hx' : 1 < ‖x‖ := hx
    have h0 : g (x, t) = 0 := by dsimp [g]; rw [max_eq_left (by linarith), zero_mul]
    rw [h0, dist_self]; exact hε
  let w : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ := fun p ↦ if p.2 = 1 then g p else 0
  have hw_bnd : ∀ p ∈ parabolicDomain Ω, |w p| ≤ 1 := fun p hp ↦ by
    dsimp [w]; split_ifs
    · exact hg_slab p hp
    · norm_num
  have hw_Ioo : ∀ x, ∀ t ∈ Set.Ioo (timeInf Ω) (timeSup Ω), w (x, t) = 0 := fun x t ht ↦ by
    rw [hT₀, hT₁] at ht; dsimp [w]; exact ite_eq_right ht.2.ne
  have hw_sol : IsViscositySol (1 / 2) Ω 0 w :=
    ⟨isViscositySubsol_of_eq_Ioo hα0 hopen hbdd hw_bnd hw_Ioo (isViscositySubsol_const hα0 Ω 0),
      isViscositySupersol_of_eq_Ioo hα0 hopen hbdd hw_bnd hw_Ioo
        (isViscositySupersol_const hα0 Ω 0)⟩
  have hw_compl : ∀ p ∈ parabolicDomain Ω \ Ω, w p = g p := by
    intro p hp
    have ht := hp.1.2; rw [hT₀, hT₁] at ht
    dsimp [w]; split_ifs with ht1
    · rfl
    · by_cases ht0 : p.2 = 0
      · dsimp [g]; rw [ht0, mul_zero]
      · have ht_in : p.2 ∈ Set.Ioo 0 1 :=
          ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
        have hx_out : p.1 ∉ E := fun hxE ↦ hp.2 ⟨hxE, ht_in⟩
        rw [show E = Metric.ball 0 1 from rfl, Metric.mem_ball, dist_zero_right, not_lt] at hx_out
        dsimp [g]; rw [max_eq_left (by linarith), zero_mul]
  have hw_bdy : ∀ ζ ∈ parabolicCylReducedBoundary E 0 1, Tendsto w (𝓝[Ω] ζ) (𝓝 (g ζ)) := by
    intro ζ hζ
    have hgζ : g ζ = 0 := by
      rcases hζ with ⟨_, hζt⟩ | ⟨hζx, _⟩
      · rw [Set.mem_singleton_iff] at hζt; dsimp [g]; rw [hζt, mul_zero]
      · dsimp [E] at hζx
        rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 1)) one_ne_zero, Metric.mem_sphere,
          dist_zero_right] at hζx
        dsimp [g]; rw [hζx, sub_self, max_self, zero_mul]
    rw [hgζ]
    exact tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun p hp ↦ (ite_eq_right hp.2.2.ne).symm)
  have hcor := existence_uniqueness_viscositySol_parabolicCyl hα0 hα1 hneE hopenE hbddE zero_lt_one
    hg_cont hg_bdd hg_lim
  have hw_eq := hcor.2.2.2.2 w hw_sol ⟨1, hw_bnd⟩ hw_compl hw_bdy
  have hperron_zero : ∀ p ∈ Ω,
      lowerPerronSol (1 / 2) Ω g p = 0 ∧ upperPerronSol (1 / 2) Ω g p = 0 := by
    intro p hp
    have hp_slab : p ∈ parabolicDomain Ω := subset_parabolicDomain hopen hbdd hp
    have hlow : lowerPerronSol (1 / 2) Ω g p = 0 := by
      rw [← hw_eq p hp_slab]; dsimp [w]; exact ite_eq_right hp.2.2.ne
    exact ⟨hlow, (hcor.1 p hp_slab).symm.trans hlow⟩
  have hg_ξ₀ : g ξ₀ = 1 := by simp [g, ξ₀]
  refine ⟨hψ_lit, hg_cont, hg_bdd, hg_lim, hperron_zero, hg_ξ₀, fun hreg ↦ ?_⟩
  have : (𝓝[Ω] ξ₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hξ₀_fr.1
  have hlim0 : Tendsto (lowerPerronSol (1 / 2) Ω g) (𝓝[Ω] ξ₀) (𝓝 0) :=
    tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun p hp ↦ (hperron_zero p hp).1.symm)
  have h01 : (0 : ℝ) = g ξ₀ := tendsto_nhds_unique hlim0 hreg.2.2
  linarith

end CylinderAndGeneralBarriers

end Papers.arxiv_2609_11311
