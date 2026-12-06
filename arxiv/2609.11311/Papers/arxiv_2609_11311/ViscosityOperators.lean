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

public import Papers.arxiv_2609_11311.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.UniformSpace.Compact

/-!
# Semicontinuity, Radial Cones, and Pointwise Viscosity Evaluation

Core analytical properties of $(\mathcal{L}_\infty)^\alpha$ for $0 < \alpha \le 1$: semicontinuity
on patched $C^1$ test functions $\varphi_N$, bounds on the radial cone constant $h(\alpha)$,
explicit evaluation of $(\mathcal{L}_\infty)^\alpha \min(|x - x_0|^2, R^2)$ on $B_R(x_0)$, and
pointwise evaluation of stationary and evolutionary viscosity subsolutions for $0 < \alpha < 1$.

## Main declarations

* **Semicontinuity of patched test functions (`lem:Linfusc`)**:
  `upperSemicontinuousOn_nonlocalInfLap_patchTestFun`,
  `lowerSemicontinuousOn_nonlocalInfLap_patchTestFun`.
* **Radial quadratic cone formula (`lem:simple`, `lem:mincone`)**:
  `coneAux`, `coneAux_def`, `one_lt_coneAux_le_two`, `nonlocalInfLap_min_sq`.
* **Pointwise viscosity evaluation (`lem:Linfpointwisespace`, `cor:Linfpointwise`)**:
  `nonlocalInfLap_ge_of_isStationaryViscositySubsol`,
  `dt_sub_nonlocalInfLap_le_of_isViscositySubsol`.

## Source correspondence (`main.tex`, `arXiv:2609.11311`)

* Lemma 2.5: `upperSemicontinuousOn_nonlocalInfLap_patchTestFun`,
  `lowerSemicontinuousOn_nonlocalInfLap_patchTestFun`.
* Lemma A.1 (Appendix A): `coneAux`, `coneAux_def`, `one_lt_coneAux_le_two`.
* Lemma 2.6: `nonlocalInfLap_min_sq`.
* Lemma 2.7: `nonlocalInfLap_ge_of_isStationaryViscositySubsol`.
* Corollary 2.8: `dt_sub_nonlocalInfLap_le_of_isViscositySubsol`.
-/

public section

noncomputable section

open Filter Metric Set Topology

namespace Papers.arxiv_2609_11311

section Semicontinuity

variable {n : ℕ}

private def patchQuotIn (φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (α : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (φ (y, p.2) - φ p) / ‖p.1 - y‖ ^ α

private def patchQuotOut (u φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (α : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (u (y, p.2) - φ p) / ‖p.1 - y‖ ^ α

private lemma exists_unit_vec (hn : 0 < n) : ∃ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 := by
  obtain ⟨i₀⟩ := Fin.pos_iff_nonempty.1 hn; exact ⟨EuclideanSpace.single i₀ (1 : ℝ), by simp⟩

private lemma norm_add_smul_sub {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (x : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 ≤ s) : ‖x + s • e - x‖ = s := by
  rw [add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg hs]

private lemma sq_le_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 :=
  sq_le_sq.2 (by rw [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)]; exact hab)

private lemma norm_sub_rev_lt_of_mem_ball {x y : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hy : y ∈ Metric.ball x r) : ‖x - y‖ < r := by
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy; exact hy

private lemma le_norm_sub_of_notMem_ball {x y : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hy : y ∉ Metric.ball x r) : r ≤ ‖x - y‖ := by
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy; exact hy

private lemma norm_sub_norm_le_rev (x y x₀ : EuclideanSpace ℝ (Fin n)) :
    ‖y - x₀‖ - ‖x - x₀‖ ≤ ‖x - y‖ := by
  have h := norm_sub_norm_le (y - x₀) (x - x₀)
  rw [show (y - x₀) - (x - x₀) = y - x by abel] at h
  exact h.trans_eq (norm_sub_rev y x)

private lemma dist_fst_le_prod {p q : EuclideanSpace ℝ (Fin n) × ℝ} : dist p.1 q.1 ≤ dist p q := by
  rw [Prod.dist_eq]; exact le_max_left _ _

private lemma dist_snd_le_prod {p q : EuclideanSpace ℝ (Fin n) × ℝ} : dist p.2 q.2 ≤ dist p q := by
  rw [Prod.dist_eq]; exact le_max_right _ _

private lemma nonlocalInfLap_zero_dim (α : ℝ) (w : EuclideanSpace ℝ (Fin 0) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 0)) (t : ℝ) : nonlocalInfLap α w x t = 0 := by
  have hemp : {y : EuclideanSpace ℝ (Fin 0) | y ≠ x} = ∅ := by ext y; simp [Subsingleton.elim y x]
  simp [nonlocalInfLap_def, nonlocalInfLapPos_def, nonlocalInfLapNeg_def, hemp]

private lemma add_smul_notMem_of_subset_closedBall {N : Set (EuclideanSpace ℝ (Fin n))}
    {R : ℝ} (hN : N ⊆ Metric.closedBall 0 R) (x e : EuclideanSpace ℝ (Fin n))
    (he : ‖e‖ = 1) {s : ℝ} (hs : max R 0 + ‖x‖ + 1 ≤ s) : x + s • e ∉ N := by
  intro hy; have h1 := hN hy; rw [Metric.mem_closedBall, dist_zero_right] at h1
  have htri := norm_sub_le (x + s • e) x
  rw [norm_add_smul_sub he x (by linarith [le_max_right R 0, norm_nonneg x])] at htri
  linarith [le_max_left R 0]

private lemma lip_div_rpow_le {a d L r α : ℝ} (hd0 : 0 < d) (hdr : d ≤ r) (hL : 0 ≤ L)
    (hα1 : α ≤ 1) (ha : |a| ≤ L * d) : |a| / d ^ α ≤ L * r ^ (1 - α) := by
  calc |a| / d ^ α ≤ (L * d) / d ^ α := div_le_div_of_nonneg_right ha (Real.rpow_nonneg hd0.le α)
    _ = L * d ^ (1 - α) := by rw [Real.rpow_sub hd0, Real.rpow_one]; ring
    _ ≤ L * r ^ (1 - α) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd0.le hdr (sub_nonneg.2 hα1)) hL

private lemma continuousAt_rpow_norm_sub {α : ℝ} (y₀ : EuclideanSpace ℝ (Fin n))
    {p₀ : EuclideanSpace ℝ (Fin n) × ℝ} (hne : p₀.1 ≠ y₀) :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ ‖p.1 - y₀‖ ^ α) p₀ :=
  ((continuous_fst.sub continuous_const).norm.continuousAt).rpow
    continuousAt_const (Or.inl (norm_ne_zero_iff.2 (sub_ne_zero.2 hne)))

private lemma tendsto_sub_alpha_tail {α β C₁ C₂ C₃ : ℝ} (hα0 : 0 < α) (hβα : β < α) :
    Tendsto (fun R : ℝ ↦ C₁ * R ^ (-α) + C₂ * R ^ (-α) + C₃ * R ^ (β - α)) atTop (𝓝 0) := by
  simpa using (((tendsto_rpow_neg_atTop hα0).const_mul C₁).add
    ((tendsto_rpow_neg_atTop hα0).const_mul C₂)).add
    ((tendsto_rpow_neg_atTop (neg_pos.2 (sub_neg.2 hβα))).const_mul C₃)

section Helpers

variable {α T₀ T : ℝ} {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
  {N : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
  {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {p p₀ : EuclideanSpace ℝ (Fin n) × ℝ}

private lemma patch_pieces_bounds (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hgrowth : HasSubAlphaGrowth α T₀ T u) (hN : IsOpen N)
    (hsub : N ×ˢ I ⊆ Set.univ ×ˢ Set.Ioo T₀ T) (hbdd : Bornology.IsBounded (N ×ˢ I))
    (hφ : ContDiffOn ℝ 1 φ (N ×ˢ I)) (hφ_cont : ContinuousOn φ (closure (N ×ˢ I)))
    (hn : 0 < n) (hp : p ∈ N ×ˢ I) :
    ({y | y ∈ N ∧ y ≠ p.1}).Nonempty ∧ ({y | y ∉ N}).Nonempty ∧
    BddAbove (patchQuotIn φ α p '' {y | y ∈ N ∧ y ≠ p.1}) ∧
    BddBelow (patchQuotIn φ α p '' {y | y ∈ N ∧ y ≠ p.1}) ∧
    BddAbove (patchQuotOut u φ α p '' {y | y ∉ N}) ∧
    BddBelow (patchQuotOut u φ α p '' {y | y ∉ N}) ∧
    nonlocalInfLapPos α (patchTestFun u N I φ) p.1 p.2 =
      max (sSup (patchQuotIn φ α p '' {y | y ∈ N ∧ y ≠ p.1}))
        (sSup (patchQuotOut u φ α p '' {y | y ∉ N})) ∧
    nonlocalInfLapNeg α (patchTestFun u N I φ) p.1 p.2 =
      min (sInf (patchQuotIn φ α p '' {y | y ∈ N ∧ y ≠ p.1}))
        (sInf (patchQuotOut u φ α p '' {y | y ∉ N})) := by
  obtain ⟨e, he⟩ := exists_unit_vec hn; obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 hN p.1 hp.1
  have hne_in : ({y | y ∈ N ∧ y ≠ p.1}).Nonempty :=
    ⟨p.1 + (r₁ / 2) • e,
      hball₁ (by rw [Metric.mem_ball, dist_eq_norm, norm_add_smul_sub he p.1 (half_pos hr₁).le]
                 linarith),
      fun h ↦ by
        have h0 := congr_arg norm (sub_eq_zero.2 h)
        rw [norm_add_smul_sub he p.1 (half_pos hr₁).le, norm_zero] at h0; linarith⟩
  obtain ⟨R, hR⟩ := (hbdd.fst_of_prod ⟨p.2, hp.2⟩).subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hne_out : ({y | y ∉ N}).Nonempty :=
    ⟨p.1 + (max R 0 + ‖p.1‖ + 1) • e, add_smul_notMem_of_subset_closedBall hR p.1 e he le_rfl⟩
  obtain ⟨K₀, hev_lip⟩ := (((hφ.comp
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun y hy ↦ ⟨hy, hp.2⟩)).differentiableOn
    one_ne_zero p.1 hp.1).differentiableAt (hN.mem_nhds hp.1)).hasFDerivAt.isBigO_sub.bound
  let K := max K₀ 1; have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right K₀ 1)
  obtain ⟨r₂, hr₂, hball_lip⟩ := Metric.eventually_nhds_iff.1 hev_lip
  let ρ := min (min r₁ r₂) 1; have hρ : 0 < ρ := lt_min (lt_min hr₁ hr₂) zero_lt_one
  obtain ⟨Mφ, hMφ⟩ := (isCompact_iff_isClosed_bounded.2
    ⟨isClosed_closure, hbdd.closure⟩).exists_bound_of_continuousOn hφ_cont
  have hMin : ∀ y ∈ N, y ≠ p.1 → |patchQuotIn φ α p y| ≤ max K (2 * Mφ / ρ ^ α) := by
    intro y hyN hy_ne; have hxy_pos : 0 < ‖p.1 - y‖ := norm_sub_pos_iff.2 (Ne.symm hy_ne)
    dsimp only [patchQuotIn]; rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hxy_pos α)]
    by_cases hyρ : ‖p.1 - y‖ < ρ
    · have hyr₂ : dist y p.1 < r₂ := by
        rw [dist_eq_norm, norm_sub_rev]
        exact hyρ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hlip : |φ (y, p.2) - φ p| ≤ K * ‖p.1 - y‖ :=
        (by simpa [Real.norm_eq_abs, norm_sub_rev, abs_sub_comm] using hball_lip hyr₂ :
          |φ (y, p.2) - φ p| ≤ K₀ * ‖p.1 - y‖).trans
          (mul_le_mul_of_nonneg_right (le_max_left K₀ 1) (norm_nonneg _))
      exact ((lip_div_rpow_le hxy_pos (hyρ.trans_le (min_le_right _ _)).le hKpos.le hα1 hlip).trans
        (by rw [Real.one_rpow, mul_one])).trans (le_max_left _ _)
    · push Not at hyρ
      have hby : |φ (y, p.2)| ≤ Mφ := by
        simpa [Real.norm_eq_abs] using hMφ (y, p.2) (subset_closure ⟨hyN, hp.2⟩)
      have hbp : |φ p| ≤ Mφ := by simpa [Real.norm_eq_abs] using hMφ p (subset_closure hp)
      have hMφ0 : 0 ≤ Mφ := (abs_nonneg _).trans hbp
      exact (div_le_div₀ (by positivity)
        ((abs_sub (φ (y, p.2)) (φ p)).trans (add_le_add hby hbp) |>.trans_eq (by ring))
        (Real.rpow_pos_of_pos hρ α) (Real.rpow_le_rpow hρ.le hyρ hα0.le)).trans (le_max_right _ _)
  obtain ⟨Mout₀, hMout₀⟩ :=
    bdd_diffQuot_outside_ball hα0 hgrowth p.1 (Set.Ioo_subset_Icc_self (hsub hp).2) hr₁
  have hMout : ∀ y ∉ N, |patchQuotOut u φ α p y| ≤ Mout₀ + |u p - φ p| / r₁ ^ α := by
    intro y hyN; have hyr₁ := le_norm_sub_of_notMem_ball fun h ↦ hyN (hball₁ h)
    dsimp only [patchQuotOut]
    rw [show (u (y, p.2) - φ p) / ‖p.1 - y‖ ^ α =
      (u (y, p.2) - u p) / ‖p.1 - y‖ ^ α + (u p - φ p) / ‖p.1 - y‖ ^ α by ring]
    have h2 : |(u p - φ p) / ‖p.1 - y‖ ^ α| ≤ |u p - φ p| / r₁ ^ α := by
      rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos (hr₁.trans_le hyr₁) α)]
      exact div_le_div₀ (abs_nonneg _) le_rfl (Real.rpow_pos_of_pos hr₁ α)
        (Real.rpow_le_rpow hr₁.le hyr₁ hα0.le)
    exact (abs_add_le _ _).trans (add_le_add (hMout₀ y hyr₁) h2)
  have hbdd_in_ab : BddAbove (patchQuotIn φ α p '' {y | y ∈ N ∧ y ≠ p.1}) :=
    ⟨_, forall_mem_image.2 fun y hy ↦ (abs_le.1 (hMin y hy.1 hy.2)).2⟩
  have hbdd_in_bl : BddBelow (patchQuotIn φ α p '' {y | y ∈ N ∧ y ≠ p.1}) :=
    ⟨_, forall_mem_image.2 fun y hy ↦ (abs_le.1 (hMin y hy.1 hy.2)).1⟩
  have hbdd_out_ab : BddAbove (patchQuotOut u φ α p '' {y | y ∉ N}) :=
    ⟨_, forall_mem_image.2 fun y hy ↦ (abs_le.1 (hMout y hy)).2⟩
  have hbdd_out_bl : BddBelow (patchQuotOut u φ α p '' {y | y ∉ N}) :=
    ⟨_, forall_mem_image.2 fun y hy ↦ (abs_le.1 (hMout y hy)).1⟩
  have himg_eq :
      ((fun y ↦ (patchTestFun u N I φ (y, p.2) - patchTestFun u N I φ p) / ‖p.1 - y‖ ^ α) ''
        {y | y ≠ p.1}) =
      (patchQuotIn φ α p '' {y | y ∈ N ∧ y ≠ p.1}) ∪ (patchQuotOut u φ α p '' {y | y ∉ N}) := by
    have hpatch_p : patchTestFun u N I φ p = φ p := patchTestFun_of_mem hp
    ext z; simp only [Set.mem_image, Set.mem_union, Set.mem_ofPred_eq, patchQuotIn, patchQuotOut]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy_ne, rfl⟩; by_cases hyN : y ∈ N
      · exact Or.inl ⟨y, ⟨hyN, hy_ne⟩, by rw [patchTestFun_of_mem ⟨hyN, hp.2⟩, hpatch_p]⟩
      · exact Or.inr ⟨y, hyN, by rw [patchTestFun_of_notMem (fun h ↦ hyN h.1), hpatch_p]⟩
    · rintro (⟨y, ⟨hyN, hy_ne⟩, rfl⟩ | ⟨y, hyN, rfl⟩)
      · exact ⟨y, hy_ne, by rw [patchTestFun_of_mem ⟨hyN, hp.2⟩, hpatch_p]⟩
      · exact ⟨y, fun h ↦ hyN (h ▸ hp.1),
          by rw [patchTestFun_of_notMem (fun h ↦ hyN h.1), hpatch_p]⟩
  exact ⟨hne_in, hne_out, hbdd_in_ab, hbdd_in_bl, hbdd_out_ab, hbdd_out_bl,
    by rw [nonlocalInfLapPos_def, himg_eq]
       exact csSup_union hbdd_in_ab (hne_in.image _) hbdd_out_ab (hne_out.image _),
    by rw [nonlocalInfLapNeg_def, himg_eq]
       exact csInf_union hbdd_in_bl (hne_in.image _) hbdd_out_bl (hne_out.image _)⟩

private lemma upperSemicontinuousWithinAt_patchTestFun_in (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hgrowth : HasSubAlphaGrowth α T₀ T u) (hN : IsOpen N) (hI : IsOpen I)
    (hsub : N ×ˢ I ⊆ Set.univ ×ˢ Set.Ioo T₀ T) (hbdd : Bornology.IsBounded (N ×ˢ I))
    (hφ : ContDiffOn ℝ 1 φ (N ×ˢ I)) (hφ_cont : ContinuousOn φ (closure (N ×ˢ I)))
    (hn : 0 < n) (hp₀ : p₀ ∈ N ×ˢ I) :
    UpperSemicontinuousWithinAt
      (fun p ↦ sSup (patchQuotIn φ α p '' {y | y ∈ N ∧ y ≠ p.1})) (N ×ˢ I) p₀ ∧
    UpperSemicontinuousWithinAt
      (fun p ↦ sInf (patchQuotIn φ α p '' {y | y ∈ N ∧ y ≠ p.1})) (N ×ˢ I) p₀ := by
  have hNI_open := hN.prod hI
  have hfd_cont := hφ.continuousOn_fderiv_of_isOpen hNI_open le_rfl
  have h_all_close : ∀ ε > 0, ∀ᶠ p in 𝓝[N ×ˢ I] p₀, ∀ y ∈ N, y ≠ p.1 →
      ∃ y' ∈ N, y' ≠ p₀.1 ∧ |patchQuotIn φ α p y - patchQuotIn φ α p₀ y'| ≤ ε := by
    intro ε hε; obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 hNI_open p₀ hp₀
    have hfd_nhds := (hfd_cont p₀ hp₀).eventually
      (Metric.closedBall_mem_nhds _ (by positivity : 0 < ε / 4))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hfd_nhds
    obtain ⟨r₂, hr₂, hball₂⟩ := hfd_nhds
    let ρ := min (min r₁ r₂) 1 / 2
    have hρ : 0 < ρ := half_pos (lt_min (lt_min hr₁ hr₂) zero_lt_one)
    have h2ρ_le1 : 2 * ρ ≤ 1 := by dsimp [ρ]; linarith [min_le_right (min r₁ r₂) 1]
    have hball_2ρ : Metric.ball p₀ (2 * ρ) ⊆ N ×ˢ I := fun q hq ↦ hball₁ <| by
      rw [Metric.mem_ball] at hq ⊢; dsimp [ρ] at hq
      linarith [(min_le_left (min r₁ r₂) 1).trans (min_le_left r₁ r₂)]
    have hdiff_2ρ : ∀ q ∈ Metric.ball p₀ (2 * ρ), DifferentiableAt ℝ φ q := fun q hq ↦
      (hφ.differentiableOn one_ne_zero q (hball_2ρ hq)).differentiableAt
        (hNI_open.mem_nhds (hball_2ρ hq))
    have hmvt_pair : ∀ q₁ ∈ Metric.ball p₀ (2 * ρ), ∀ q₂ ∈ Metric.ball p₀ (2 * ρ),
        |(φ q₂ - φ q₁) - fderiv ℝ φ p₀ (q₂ - q₁)| ≤ (ε / 4) * ‖q₂ - q₁‖ := by
      intro q₁ hq₁ q₂ hq₂
      have hle := (convex_ball p₀ (2 * ρ)).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ (hdiff_2ρ z hz).sub (fderiv ℝ φ p₀).differentiableAt)
        (fun z hz ↦ by
          have hfd_g : HasFDerivAt (fun w ↦ φ w - fderiv ℝ φ p₀ w)
              (fderiv ℝ φ z - fderiv ℝ φ p₀) z :=
            (hdiff_2ρ z hz).hasFDerivAt.sub (fderiv ℝ φ p₀).hasFDerivAt
          have hq' : dist z p₀ < r₂ := by
            have hz' := Metric.mem_ball.1 hz; dsimp [ρ] at hz'
            linarith [(min_le_left (min r₁ r₂) 1).trans (min_le_right r₁ r₂)]
          have hmem := hball₂ hq' (hball_2ρ hz); rw [dist_eq_norm] at hmem
          rwa [show fderiv ℝ (φ - ⇑(fderiv ℝ φ p₀)) z = fderiv ℝ φ z - fderiv ℝ φ p₀ from
            hfd_g.fderiv]) hq₁ hq₂
      simpa [Real.norm_eq_abs, map_sub, sub_sub_sub_comm] using hle
    let K_prod := (Metric.closedBall p₀ (ρ / 4) ∩ closure (N ×ˢ I)) ×ˢ
      (closure N \ Metric.ball p₀.1 (ρ / 2))
    have hK_comp : IsCompact K_prod :=
      ((isCompact_closedBall p₀ (ρ / 4)).inter_right isClosed_closure).prod
        ((isCompact_iff_isClosed_bounded.2
          ⟨isClosed_closure, (hbdd.fst_of_prod ⟨p₀.2, hp₀.2⟩).closure⟩).diff Metric.isOpen_ball)
    have hcont_far : ContinuousOn (fun pair : (EuclideanSpace ℝ (Fin n) × ℝ) ×
        EuclideanSpace ℝ (Fin n) ↦ patchQuotIn φ α pair.1 pair.2) K_prod := by
      intro ⟨q, y⟩ ⟨⟨hq_cb, hq_cl⟩, hy_far⟩
      have hqy_ne : q.1 ≠ y := fun heq ↦ hy_far.2 (Metric.mem_ball.2 <| by
        rw [← heq]; linarith [dist_fst_le_prod.trans hq_cb])
      have hmap1 : MapsTo (fun pair : (EuclideanSpace ℝ (Fin n) × ℝ) × EuclideanSpace ℝ (Fin n) ↦
          (pair.2, pair.1.2)) K_prod (closure (N ×ˢ I)) := by
        rintro ⟨q', y'⟩ ⟨⟨_, hq'_cl⟩, hy'_far⟩
        have hI_ne : I.Nonempty := ⟨p₀.2, hp₀.2⟩; have hN_ne : N.Nonempty := ⟨p₀.1, hp₀.1⟩
        rw [closure_prod_eq] at hq'_cl ⊢; exact ⟨hy'_far.1, hq'_cl.2⟩
      have hmap2 : MapsTo Prod.fst K_prod (closure (N ×ˢ I)) := fun _ h ↦ h.1.2
      have hnum := (ContinuousOn.comp hφ_cont
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).continuousOn hmap1
        (q, y) ⟨⟨hq_cb, hq_cl⟩, hy_far⟩).sub
        (ContinuousOn.comp hφ_cont continuous_fst.continuousOn hmap2
          (q, y) ⟨⟨hq_cb, hq_cl⟩, hy_far⟩)
      have hden : ContinuousWithinAt (fun pair : (EuclideanSpace ℝ (Fin n) × ℝ) ×
          EuclideanSpace ℝ (Fin n) ↦ ‖pair.1.1 - pair.2‖ ^ α) K_prod (q, y) :=
        ((((continuous_fst.comp continuous_fst).sub continuous_snd).norm.continuousAt).rpow
          continuousAt_const
          (Or.inl (norm_ne_zero_iff.2 (sub_ne_zero.2 hqy_ne)))).continuousWithinAt
      exact hnum.div hden (Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hqy_ne)) α).ne'
    obtain ⟨δ_u, hδ_u, hδ_u_prop⟩ :=
      Metric.uniformContinuousOn_iff.1 (hK_comp.uniformContinuousOn_of_continuous hcont_far) ε hε
    refine eventually_nhdsWithin_iff.2 (Filter.mem_of_superset
      (Metric.ball_mem_nhds p₀ (lt_min (show (0 : ℝ) < ρ / 4 by positivity) hδ_u))
      fun p hp_ball hpNI y hyN hy_ne ↦ ?_)
    have hp_dist_ρ4 : dist p p₀ < ρ / 4 := (Metric.mem_ball.1 hp_ball).trans_le (min_le_left _ _)
    have hp_dist_δu : dist p p₀ < δ_u := (Metric.mem_ball.1 hp_ball).trans_le (min_le_right _ _)
    have hp1_dist := dist_fst_le_prod.trans_lt hp_dist_ρ4
    have hp2_dist := dist_snd_le_prod.trans_lt hp_dist_ρ4
    by_cases hy_ball : y ∈ Metric.ball p₀.1 (ρ / 2)
    · let y' := p₀.1 + (y - p.1)
      have hy_lt_ρ : ‖y - p.1‖ < ρ := by
        have htri := dist_triangle y p₀.1 p.1; rw [dist_eq_norm, dist_comm p₀.1 p.1] at htri
        linarith [Metric.mem_ball.1 hy_ball]
      have hy'_ball : (y', p₀.2) ∈ Metric.ball p₀ (2 * ρ) := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_self]
        exact ⟨by dsimp [y']; rw [add_sub_cancel_left]; linarith, by linarith⟩
      have hy'_ne : y' ≠ p₀.1 := fun h ↦ hy_ne <| by
        have h0 : y' - p₀.1 = y - p.1 := add_sub_cancel_left _ _
        rw [h, sub_self] at h0; exact sub_eq_zero.1 h0.symm
      refine ⟨y', (hball_2ρ hy'_ball).1, hy'_ne, ?_⟩
      have hnorm_eq : ‖p₀.1 - y'‖ = ‖p.1 - y‖ := by
        dsimp [y']; rw [sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg, norm_sub_rev]
      have hxy_pos : 0 < ‖p.1 - y‖ := norm_sub_pos_iff.2 (Ne.symm hy_ne)
      have hm1 := hmvt_pair p (Metric.mem_ball.2 (by linarith)) (y, p.2) <| by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨(dist_triangle y p.1 p₀.1).trans_lt (by rw [dist_eq_norm]; linarith), by linarith⟩
      have hm2 := hmvt_pair p₀ (Metric.mem_ball_self (by linarith)) (y', p₀.2) hy'_ball
      have hvec : (y, p.2) - p = (y', p₀.2) - p₀ := by ext <;> simp [y']
      have hnorm_vec : ‖(y', p₀.2) - p₀‖ = ‖p.1 - y‖ := by
        rw [← hvec, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
          max_eq_left (norm_nonneg _), norm_sub_rev]
      rw [hvec, hnorm_vec] at hm1; rw [hnorm_vec] at hm2
      have hnum_diff : |(φ (y, p.2) - φ p) - (φ (y', p₀.2) - φ p₀)| ≤ (ε / 2) * ‖p.1 - y‖ := by
        have htri := abs_sub ((φ (y, p.2) - φ p) - fderiv ℝ φ p₀ ((y', p₀.2) - p₀))
          ((φ (y', p₀.2) - φ p₀) - fderiv ℝ φ p₀ ((y', p₀.2) - p₀))
        rw [show ((φ (y, p.2) - φ p) - fderiv ℝ φ p₀ ((y', p₀.2) - p₀)) -
          ((φ (y', p₀.2) - φ p₀) - fderiv ℝ φ p₀ ((y', p₀.2) - p₀)) =
          (φ (y, p.2) - φ p) - (φ (y', p₀.2) - φ p₀) by ring] at htri; linarith
      dsimp only [patchQuotIn]
      rw [hnorm_eq, ← sub_div, abs_div, abs_of_pos (Real.rpow_pos_of_pos hxy_pos α)]
      exact (lip_div_rpow_le (r := 1) hxy_pos (by rw [norm_sub_rev]; linarith [hy_lt_ρ, h2ρ_le1])
        (by positivity) hα1 hnum_diff).trans (by rw [Real.one_rpow]; linarith)
    · refine ⟨y, hyN, fun h ↦ hy_ball (h ▸ Metric.mem_ball_self (half_pos hρ)), ?_⟩
      have hres := hδ_u_prop (p, y)
        ⟨⟨hp_dist_ρ4.le, subset_closure hpNI⟩, subset_closure hyN, hy_ball⟩
        (p₀, y) ⟨⟨Metric.mem_closedBall_self (by positivity), subset_closure hp₀⟩,
          subset_closure hyN, hy_ball⟩
        (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hp_dist_δu)
      rw [Real.dist_eq] at hres; exact hres.le
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · let ε := b - sSup (patchQuotIn φ α p₀ '' {y | y ∈ N ∧ y ≠ p₀.1})
    filter_upwards [h_all_close (ε / 2) (half_pos (sub_pos.2 hb)), self_mem_nhdsWithin]
      with p hp hpNI
    obtain ⟨hne_p, _, _⟩ := patch_pieces_bounds hα0 hα1 hgrowth hN hsub hbdd hφ hφ_cont hn hpNI
    obtain ⟨_, _, hab_p₀, _⟩ := patch_pieces_bounds hα0 hα1 hgrowth hN hsub hbdd hφ hφ_cont hn hp₀
    have hsup1 : sSup (patchQuotIn φ α p '' {y | y ∈ N ∧ y ≠ p.1}) ≤
        sSup (patchQuotIn φ α p₀ '' {y | y ∈ N ∧ y ≠ p₀.1}) + ε / 2 := by
      refine csSup_le (hne_p.image _) ?_; rintro _ ⟨y, ⟨hyN, hy_ne⟩, rfl⟩
      obtain ⟨y', hy'N, hy'_ne, hdiff⟩ := hp y hyN hy_ne
      linarith [le_csSup hab_p₀ ⟨y', ⟨hy'N, hy'_ne⟩, rfl⟩, (abs_le.1 hdiff).2]
    dsimp [ε] at hsup1; linarith
  · obtain ⟨hne_p₀, _, _, hbl_p₀, _⟩ :=
      patch_pieces_bounds hα0 hα1 hgrowth hN hsub hbdd hφ hφ_cont hn hp₀
    obtain ⟨_, ⟨y₀, ⟨hy₀N, hy₀_ne⟩, rfl⟩, hy₀_lt⟩ := (csInf_lt_iff hbl_p₀ (hne_p₀.image _)).1 hb
    have hmap0 : MapsTo (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (y₀, p.2))
        (N ×ˢ I) (closure (N ×ˢ I)) := fun p hp ↦ subset_closure ⟨hy₀N, hp.2⟩
    have hcont_q : ContinuousWithinAt (fun p ↦ patchQuotIn φ α p y₀) (N ×ˢ I) p₀ :=
      ((hφ_cont.comp (continuous_const.prodMk continuous_snd).continuousOn hmap0 p₀ hp₀).sub
        ((hφ_cont p₀ (subset_closure hp₀)).mono subset_closure)).div
        (continuousAt_rpow_norm_sub y₀ (Ne.symm hy₀_ne)).continuousWithinAt
        (Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hy₀_ne))) α).ne'
    filter_upwards [hcont_q.eventually (gt_mem_nhds hy₀_lt),
      continuous_fst.continuousWithinAt.eventually (isOpen_ne.mem_nhds (Ne.symm hy₀_ne)),
      self_mem_nhdsWithin] with p hp_lt hp_ne hpNI
    obtain ⟨_, _, _, hbl_p, _⟩ :=
      patch_pieces_bounds hα0 hα1 hgrowth hN hsub hbdd hφ hφ_cont hn hpNI
    exact (csInf_le hbl_p ⟨y₀, ⟨hy₀N, Ne.symm hp_ne⟩, rfl⟩).trans_lt hp_lt

private lemma upperSemicontinuousWithinAt_patchTestFun_negOut (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hgrowth : HasSubAlphaGrowth α T₀ T u)
    (husc : UpperSemicontinuousOn u (Set.univ ×ˢ Set.Ioo T₀ T))
    (hN : IsOpen N) (hsub : N ×ˢ I ⊆ Set.univ ×ˢ Set.Ioo T₀ T)
    (hbdd : Bornology.IsBounded (N ×ˢ I))
    (hφ : ContDiffOn ℝ 1 φ (N ×ˢ I)) (hφ_cont : ContinuousOn φ (closure (N ×ˢ I)))
    (hn : 0 < n) (hp₀ : p₀ ∈ N ×ˢ I) :
    UpperSemicontinuousWithinAt
      (fun p ↦ sInf (patchQuotOut u φ α p '' {y | y ∉ N})) (N ×ˢ I) p₀ := by
  intro b hb
  obtain ⟨_, hne_out, _, _, _, hbl_p₀, _⟩ :=
    patch_pieces_bounds hα0 hα1 hgrowth hN hsub hbdd hφ hφ_cont hn hp₀
  obtain ⟨_, ⟨y₀, hy₀N, rfl⟩, hy₀_lt⟩ := (csInf_lt_iff hbl_p₀ (hne_out.image _)).1 hb
  have hy₀_ne : p₀.1 ≠ y₀ := fun h ↦ hy₀N (h ▸ hp₀.1)
  have husc_u : UpperSemicontinuousWithinAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ u (y₀, p.2))
      (N ×ˢ I) p₀ :=
    (husc (y₀, p₀.2) ⟨trivial, (hsub hp₀).2⟩).comp
      (g := fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (y₀, p.2))
      (continuous_const.prodMk continuous_snd).continuousWithinAt fun p hp ↦ ⟨trivial, (hsub hp).2⟩
  have hcont_φ : ContinuousWithinAt φ (N ×ˢ I) p₀ :=
    (hφ_cont p₀ (subset_closure hp₀)).mono subset_closure
  have husc_num : UpperSemicontinuousWithinAt
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ u (y₀, p.2) - φ p) (N ×ˢ I) p₀ := by
    simpa [sub_eq_add_neg] using husc_u.add hcont_φ.neg.upperSemicontinuousWithinAt
  have husc_q : UpperSemicontinuousWithinAt (fun p ↦ patchQuotOut u φ α p y₀) (N ×ˢ I) p₀ := by
    intro c hc
    obtain ⟨d, hd1, hd2⟩ := exists_between
      ((div_lt_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hy₀_ne)) α)).1 hc)
    filter_upwards [husc_num d hd1,
      ((tendsto_const_nhds.mul
        (continuousAt_rpow_norm_sub y₀ hy₀_ne).continuousWithinAt).eventually (lt_mem_nhds hd2)),
      (continuous_fst.continuousWithinAt.eventually (isOpen_ne.mem_nhds hy₀_ne))] with p h1 h2 h3
    dsimp only [patchQuotOut]
    rw [div_lt_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 h3)) α)]
    exact h1.trans h2
  filter_upwards [husc_q b hy₀_lt, self_mem_nhdsWithin] with p hp_lt hpNI
  obtain ⟨_, _, _, _, _, hbl_p, _⟩ :=
    patch_pieces_bounds hα0 hα1 hgrowth hN hsub hbdd hφ hφ_cont hn hpNI
  exact (csInf_le hbl_p ⟨y₀, hy₀N, rfl⟩).trans_lt hp_lt

private lemma nonneg_sSup_patchQuotOut (hα0 : 0 < α) (hgrowth : HasSubAlphaGrowth α T₀ T u)
    (hsub : N ×ˢ I ⊆ Set.univ ×ˢ Set.Ioo T₀ T) (hbdd : Bornology.IsBounded (N ×ˢ I))
    (φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (hn : 0 < n) (hp₀ : p₀ ∈ N ×ˢ I) :
    0 ≤ sSup (patchQuotOut u φ α p₀ '' {y | y ∉ N}) := by
  obtain ⟨e, he⟩ := exists_unit_vec hn
  obtain ⟨RN, hRN⟩ :=
    (hbdd.fst_of_prod ⟨p₀.2, hp₀.2⟩).subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  set S := patchQuotOut u φ α p₀ '' {y | y ∉ N}
  by_cases hS : BddAbove S
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨C, hC, β, hβ0, hβα, hbound⟩ := hgrowth
    obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.1
      (tendsto_sub_alpha_tail (C₁ := -C) (C₂ := -φ p₀) (C₃ := -C * 2 ^ β) hα0 hβα) ε hε
    let R₀ := max (max R₁ 1) (max RN 0 + ‖p₀.1‖ + 1)
    have hR₀_pos : 0 < R₀ :=
      lt_of_lt_of_le zero_lt_one ((le_max_right R₁ 1).trans (le_max_left _ _))
    let y := p₀.1 + R₀ • e
    have hyN : y ∉ N := add_smul_notMem_of_subset_closedBall hRN p₀.1 e he (le_max_right _ _)
    have hxy : ‖p₀.1 - y‖ = R₀ := by rw [norm_sub_rev]; exact norm_add_smul_sub he p₀.1 hR₀_pos.le
    have hR₀_ge_x : ‖p₀.1‖ ≤ R₀ := by
      linarith [le_max_right (max R₁ 1) (max RN 0 + ‖p₀.1‖ + 1), le_max_right RN 0]
    have hny : ‖y‖ ≤ 2 * R₀ := by
      have h1 : ‖y‖ ≤ ‖p₀.1‖ + R₀ := by
        simpa [y, norm_smul, he, abs_of_pos hR₀_pos] using norm_add_le p₀.1 (R₀ • e)
      linarith
    have hpow : ‖y‖ ^ β ≤ 2 ^ β * R₀ ^ β :=
      (Real.rpow_le_rpow (norm_nonneg y) hny hβ0).trans_eq
        (Real.mul_rpow (by positivity) hR₀_pos.le)
    have hbound_y := (abs_le.1 (hbound y p₀.2 (Set.Ioo_subset_Icc_self (hsub hp₀).2))).1
    have hnum : (-C) * 1 + (-φ p₀) + (-C * 2 ^ β) * R₀ ^ β ≤ u (y, p₀.2) - φ p₀ := by
      nlinarith [show (0 : ℝ) ≤ 2 ^ β by positivity]
    have hR₁_lt := hR₁ R₀ ((le_max_left R₁ 1).trans (le_max_left _ _))
    rw [Real.dist_eq, sub_zero, abs_lt] at hR₁_lt
    have hquot : 0 ≤ patchQuotOut u φ α p₀ y + ε := by
      dsimp only [patchQuotOut]; rw [hxy]
      have h1 := div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hR₀_pos.le α)
      have h2 : ((-C) * 1 + (-φ p₀) + (-C * 2 ^ β) * R₀ ^ β) / R₀ ^ α =
          (-C) * R₀ ^ (-α) + (-φ p₀) * R₀ ^ (-α) + (-C * 2 ^ β) * R₀ ^ (β - α) := by
        rw [Real.rpow_neg hR₀_pos.le, Real.rpow_sub hR₀_pos]; ring
      linarith [hR₁_lt.1]
    exact hquot.trans (add_le_add_left (le_csSup hS ⟨y, hyN, rfl⟩) ε)
  · exact (Real.sSup_of_not_bddAbove hS).ge

private lemma upperSemicontinuousWithinAt_patchTestFun_posOut (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hgrowth : HasSubAlphaGrowth α T₀ T u)
    (husc : UpperSemicontinuousOn u (Set.univ ×ˢ Set.Ioo T₀ T))
    (hN : IsOpen N) (hsub : N ×ˢ I ⊆ Set.univ ×ˢ Set.Ioo T₀ T)
    (hbdd : Bornology.IsBounded (N ×ˢ I))
    (hφ : ContDiffOn ℝ 1 φ (N ×ˢ I)) (hφ_cont : ContinuousOn φ (closure (N ×ˢ I)))
    (hn : 0 < n) (hp₀ : p₀ ∈ N ×ˢ I) :
    UpperSemicontinuousWithinAt
      (fun p ↦ sSup (patchQuotOut u φ α p '' {y | y ∉ N})) (N ×ˢ I) p₀ := by
  intro b hb; by_contra hnot
  have hnonneg := nonneg_sSup_patchQuotOut hα0 hgrowth hsub hbdd φ hn hp₀
  let b' := (sSup (patchQuotOut u φ α p₀ '' {y | y ∉ N}) + b) / 2
  have hb'_pos : 0 < b' := by dsimp [b']; linarith
  have hb'_lt : b' < b := by dsimp [b']; linarith
  have hfreq : ∀ k : ℕ, ∃ p ∈ (N ×ˢ I) ∩ Metric.ball p₀ (1 / ((k : ℝ) + 1)),
      b ≤ sSup (patchQuotOut u φ α p '' {y | y ∉ N}) := by
    intro k
    have hmem : (N ×ˢ I) ∩ Metric.ball p₀ (1 / ((k : ℝ) + 1)) ∈ 𝓝[N ×ˢ I] p₀ :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds p₀ (by positivity)))
    by_contra hall; push Not at hall; exact hnot (Filter.mem_of_superset hmem fun p hp ↦ hall p hp)
  choose seq hseq_mem hseq_ge using hfreq
  obtain ⟨r₁, hr₁, _⟩ := Metric.isOpen_iff.1 hN p₀.1 hp₀.1
  obtain ⟨Mφ, hMφ⟩ := (isCompact_iff_isClosed_bounded.2
    ⟨isClosed_closure, hbdd.closure⟩).exists_bound_of_continuousOn hφ_cont
  have hgrowth' := hgrowth
  obtain ⟨C, hC, β, hβ0, hβα, hbound⟩ := hgrowth'
  have hy_exists : ∀ k : ℕ, ∃ y ∉ N, b' < patchQuotOut u φ α (seq k) y := by
    intro k
    obtain ⟨_, hne_out, _, _, hab_ab, _⟩ :=
      patch_pieces_bounds hα0 hα1 hgrowth hN hsub hbdd hφ hφ_cont hn (hseq_mem k).1
    obtain ⟨_, ⟨y, hyN, rfl⟩, hy_gt⟩ :=
      (lt_csSup_iff hab_ab (hne_out.image _)).1 (hb'_lt.trans_le (hseq_ge k))
    exact ⟨y, hyN, hy_gt⟩
  choose yseq hyseq_out hyseq_gt using hy_exists
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / r₁)
  have hMφ0 : 0 ≤ Mφ :=
    (abs_nonneg _).trans (by simpa [Real.norm_eq_abs] using hMφ p₀ (subset_closure hp₀))
  have htail : Tendsto (fun R : ℝ ↦ (2 : ℝ) ^ α *
      (C * R ^ (-α) + Mφ * R ^ (-α) + C * R ^ (β - α))) atTop (𝓝 0) := by
    simpa using (tendsto_sub_alpha_tail (C₁ := C) (C₂ := Mφ) (C₃ := C) hα0 hβα).const_mul
      ((2 : ℝ) ^ α)
  obtain ⟨R_tail, hR_tail⟩ := Metric.tendsto_atTop.1 htail b' hb'_pos
  let R_bdd := max (max R_tail (2 * (‖p₀.1‖ + r₁ / 2))) 1
  have hy_bdd_from : ∀ k ≥ N₀, ‖yseq k‖ ≤ R_bdd := by
    intro k hk; by_contra hgt; push Not at hgt
    have hk_dist : dist (seq k) p₀ < r₁ / 2 := by
      have h1 : dist (seq k) p₀ < 1 / ((k : ℝ) + 1) := Metric.mem_ball.1 (hseq_mem k).2
      have h2 : 2 / r₁ < (k : ℝ) + 1 := by linarith [show (N₀ : ℝ) ≤ k from Nat.cast_le.2 hk]
      have h3 : 1 / ((k : ℝ) + 1) < r₁ / 2 := by
        rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; rw [div_lt_iff₀ hr₁] at h2; linarith
      exact h1.trans h3
    have hxk_norm : ‖(seq k).1‖ ≤ ‖p₀.1‖ + r₁ / 2 := by
      have hd1 := dist_fst_le_prod (p := seq k) (q := p₀); rw [dist_eq_norm] at hd1
      have htri := norm_add_le p₀.1 ((seq k).1 - p₀.1); rw [add_sub_cancel] at htri
      linarith [hd1.trans hk_dist.le]
    have hyk_gt_Rtail : R_tail < ‖yseq k‖ :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hgt
    have hyk_gt_2x : 2 * (‖p₀.1‖ + r₁ / 2) < ‖yseq k‖ :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hgt
    have hxy_ge : ‖yseq k‖ / 2 ≤ ‖(seq k).1 - yseq k‖ := by
      have htri := norm_sub_norm_le (yseq k) (seq k).1; rw [norm_sub_rev] at htri; linarith
    have hnum_le : u (yseq k, (seq k).2) - φ (seq k) ≤ C * (1 + ‖yseq k‖ ^ β) + Mφ := by
      have hu1 := (abs_le.1 (hbound (yseq k) (seq k).2
        (Set.Ioo_subset_Icc_self (hsub (hseq_mem k).1).2))).2
      have hφ1 : |φ (seq k)| ≤ Mφ := by
        simpa [Real.norm_eq_abs] using hMφ (seq k) (subset_closure (hseq_mem k).1)
      linarith [(abs_le.1 hφ1).1]
    have hRpos : 0 < ‖yseq k‖ := by linarith [norm_nonneg p₀.1]
    have hq_le : patchQuotOut u φ α (seq k) (yseq k) ≤
        (2 : ℝ) ^ α * (C * ‖yseq k‖ ^ (-α) + Mφ * ‖yseq k‖ ^ (-α) + C * ‖yseq k‖ ^ (β - α)) := by
      dsimp only [patchQuotOut]
      calc (u (yseq k, (seq k).2) - φ (seq k)) / ‖(seq k).1 - yseq k‖ ^ α
          ≤ (C * (1 + ‖yseq k‖ ^ β) + Mφ) / (‖yseq k‖ / 2) ^ α :=
            div_le_div₀ (by positivity) hnum_le (Real.rpow_pos_of_pos (by linarith) α)
              (Real.rpow_le_rpow (by linarith) hxy_ge hα0.le)
        _ = (2 : ℝ) ^ α *
              (C * ‖yseq k‖ ^ (-α) + Mφ * ‖yseq k‖ ^ (-α) + C * ‖yseq k‖ ^ (β - α)) := by
            rw [Real.div_rpow hRpos.le (by positivity), Real.rpow_neg hRpos.le, Real.rpow_sub hRpos]
            field_simp [(Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2) α).ne',
              (Real.rpow_pos_of_pos hRpos α).ne']; ring
    have htail_lt := hR_tail ‖yseq k‖ hyk_gt_Rtail.le
    rw [Real.dist_eq, sub_zero, abs_lt] at htail_lt; linarith [hyseq_gt k, htail_lt.2]
  let R_all := max R_bdd ((∑ j ∈ Finset.range N₀, ‖yseq j‖) + 1)
  obtain ⟨y_lim, _, ψ, hψ_mono, hy_tendsto⟩ :=
    tendsto_subseq_of_bounded
      (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := R_all)) fun k ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        by_cases hk : N₀ ≤ k
        · exact (hy_bdd_from k hk).trans (le_max_left _ _)
        · push Not at hk
          exact ((Finset.single_le_sum (fun j _ ↦ norm_nonneg (yseq j))
            (Finset.mem_range.2 hk)).trans (by linarith)).trans (le_max_right _ _)
  have hy_lim_out : y_lim ∉ N :=
    hN.isClosed_compl.mem_of_tendsto hy_tendsto (Eventually.of_forall fun k ↦ hyseq_out (ψ k))
  have hseq_tendsto : Tendsto seq atTop (𝓝 p₀) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨M, hM⟩ := exists_nat_gt ε⁻¹
    refine ⟨M, fun k hk ↦ ?_⟩
    have h1 : dist (seq k) p₀ < 1 / ((k : ℝ) + 1) := Metric.mem_ball.1 (hseq_mem k).2
    have h2 : ε⁻¹ < (k : ℝ) + 1 := by linarith [show (M : ℝ) ≤ k from Nat.cast_le.2 hk]
    exact h1.trans (by simpa only [one_div] using (inv_lt_comm₀ hε (by positivity)).1 h2)
  have hseq_sub := hseq_tendsto.comp hψ_mono.tendsto_atTop
  have hxy_lim_ne : p₀.1 ≠ y_lim := fun h ↦ hy_lim_out (h ▸ hp₀.1)
  have hcontra_lim : patchQuotOut u φ α p₀ y_lim < b' := by
    obtain ⟨_, _, _, _, hab_p₀, _⟩ :=
      patch_pieces_bounds hα0 hα1 hgrowth hN hsub hbdd hφ hφ_cont hn hp₀
    have h1 := le_csSup hab_p₀ ⟨y_lim, hy_lim_out, rfl⟩; dsimp [b'] at hb ⊢; linarith
  obtain ⟨d, hd1, hd2⟩ := exists_between
    ((div_lt_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy_lim_ne)) α)).1
      hcontra_lim)
  have hlim_mem : (y_lim, p₀.2) ∈ Set.univ ×ˢ Set.Ioo T₀ T := ⟨trivial, (hsub hp₀).2⟩
  have husc_nhds := husc (y_lim, p₀.2) hlim_mem (d + φ p₀) (by linarith)
  rw [nhdsWithin_eq_nhds.2 ((isOpen_univ.prod isOpen_Ioo).mem_nhds hlim_mem)] at husc_nhds
  have hev_u := (hy_tendsto.prodMk_nhds
    (continuous_snd.continuousAt.tendsto.comp hseq_sub)).eventually husc_nhds
  have hφ_lim : Tendsto (fun k ↦ φ (seq (ψ k))) atTop (𝓝 (φ p₀)) :=
    (hφ_cont p₀ (subset_closure hp₀)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_sub
        (Eventually.of_forall fun k ↦ subset_closure (hseq_mem (ψ k)).1))
  let δ := (b' * ‖p₀.1 - y_lim‖ ^ α - d) / 2
  have hev_φ := hφ_lim.eventually (lt_mem_nhds (by dsimp [δ]; linarith : φ p₀ - δ < φ p₀))
  have hev_den := (tendsto_const_nhds.mul
    (((continuous_fst.continuousAt.tendsto.comp hseq_sub).sub hy_tendsto).norm.rpow
      tendsto_const_nhds (Or.inl (norm_ne_zero_iff.2 (sub_ne_zero.2 hxy_lim_ne))))).eventually
      (lt_mem_nhds (by dsimp [δ]; linarith : d + δ < b' * ‖p₀.1 - y_lim‖ ^ α))
  have hev_pos : ∀ᶠ k in atTop, 0 < ‖(seq (ψ k)).1 - yseq (ψ k)‖ :=
    (((continuous_fst.continuousAt.tendsto.comp hseq_sub).sub hy_tendsto).norm.eventually
      (lt_mem_nhds (norm_pos_iff.2 (sub_ne_zero.2 hxy_lim_ne))))
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ := (hev_u.and (hev_φ.and (hev_den.and hev_pos))).exists
  dsimp only [Function.comp_apply] at hk1 hk3
  have hq_k := hyseq_gt (ψ k); dsimp only [patchQuotOut] at hq_k
  rw [lt_div_iff₀ (Real.rpow_pos_of_pos hk4 α)] at hq_k; linarith

end Helpers

/-- Lemma `lem:Linfusc` (part 1): if $u$ is upper semicontinuous on $\mathbb{R}^n \times (T_0, T)$
with sub-$\alpha$ growth and $\varphi \in C^1(N \times I) \cap C(\overline{N \times I})$ on a
bounded open rectangle $N \times I \subset \mathbb{R}^n \times (T_0, T)$, then
$(\mathcal{L}_\infty)^\alpha \varphi_N$ is upper semicontinuous on $N \times I$. -/
theorem upperSemicontinuousOn_nonlocalInfLap_patchTestFun {α T₀ T : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hgrowth : HasSubAlphaGrowth α T₀ T u)
    (husc : UpperSemicontinuousOn u (Set.univ ×ˢ Set.Ioo T₀ T))
    {N : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    (hN : IsOpen N) (hI : IsOpen I)
    (hsub : N ×ˢ I ⊆ Set.univ ×ˢ Set.Ioo T₀ T)
    (hbdd : Bornology.IsBounded (N ×ˢ I))
    {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (N ×ˢ I)) (hφ_cont : ContinuousOn φ (closure (N ×ˢ I))) :
    UpperSemicontinuousOn (fun p ↦ nonlocalInfLap α (patchTestFun u N I φ) p.1 p.2) (N ×ˢ I) := by
  by_cases hn : n = 0
  · subst hn
    have hzero : (fun p : EuclideanSpace ℝ (Fin 0) × ℝ ↦
        nonlocalInfLap α (patchTestFun u N I φ) p.1 p.2) = fun _ ↦ 0 :=
      funext fun p ↦ nonlocalInfLap_zero_dim α _ p.1 p.2
    rw [hzero]; exact upperSemicontinuousOn_const
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    intro p₀ hp₀
    have hin := upperSemicontinuousWithinAt_patchTestFun_in hα0 hα1 hgrowth hN hI hsub hbdd hφ
      hφ_cont hnpos hp₀
    have hnegOut := upperSemicontinuousWithinAt_patchTestFun_negOut hα0 hα1 hgrowth husc
      hN hsub hbdd hφ hφ_cont hnpos hp₀
    have hposOut := upperSemicontinuousWithinAt_patchTestFun_posOut hα0 hα1 hgrowth husc
      hN hsub hbdd hφ hφ_cont hnpos hp₀
    have hev_pos : (fun p ↦ max (sSup (patchQuotIn φ α p '' {y | y ∈ N ∧ y ≠ p.1}))
        (sSup (patchQuotOut u φ α p '' {y | y ∉ N}))) =ᶠ[𝓝[N ×ˢ I] p₀]
        (fun p ↦ nonlocalInfLapPos α (patchTestFun u N I φ) p.1 p.2) :=
      eventuallyEq_of_mem self_mem_nhdsWithin fun p hp ↦
        (patch_pieces_bounds hα0 hα1 hgrowth hN hsub hbdd hφ hφ_cont hnpos hp).2.2.2.2.2.2.1.symm
    have hev_neg : (fun p ↦ min (sInf (patchQuotIn φ α p '' {y | y ∈ N ∧ y ≠ p.1}))
        (sInf (patchQuotOut u φ α p '' {y | y ∉ N}))) =ᶠ[𝓝[N ×ˢ I] p₀]
        (fun p ↦ nonlocalInfLapNeg α (patchTestFun u N I φ) p.1 p.2) :=
      eventuallyEq_of_mem self_mem_nhdsWithin fun p hp ↦
        (patch_pieces_bounds hα0 hα1 hgrowth hN hsub hbdd hφ hφ_cont hnpos hp).2.2.2.2.2.2.2.symm
    simpa only [nonlocalInfLap_def] using ((hin.1.sup hposOut).congr_of_eventuallyEq hp₀
      hev_pos).add ((hin.2.inf hnegOut).congr_of_eventuallyEq hp₀ hev_neg)

/-- Lemma `lem:Linfusc` (part 2): if $v$ is lower semicontinuous on $\mathbb{R}^n \times (T_0, T)$
with sub-$\alpha$ growth and $\varphi \in C^1(N \times I) \cap C(\overline{N \times I})$ on a
bounded open rectangle $N \times I \subset \mathbb{R}^n \times (T_0, T)$, then
$(\mathcal{L}_\infty)^\alpha \varphi_N$ is lower semicontinuous on $N \times I$. -/
theorem lowerSemicontinuousOn_nonlocalInfLap_patchTestFun {α T₀ T : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    {v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hgrowth : HasSubAlphaGrowth α T₀ T v)
    (hlsc : LowerSemicontinuousOn v (Set.univ ×ˢ Set.Ioo T₀ T))
    {N : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    (hN : IsOpen N) (hI : IsOpen I)
    (hsub : N ×ˢ I ⊆ Set.univ ×ˢ Set.Ioo T₀ T)
    (hbdd : Bornology.IsBounded (N ×ˢ I))
    {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (N ×ˢ I)) (hφ_cont : ContinuousOn φ (closure (N ×ˢ I))) :
    LowerSemicontinuousOn (fun p ↦ nonlocalInfLap α (patchTestFun v N I φ) p.1 p.2) (N ×ˢ I) := by
  have hgrowth_neg : HasSubAlphaGrowth α T₀ T (-v) := by
    obtain ⟨C, hC, β, hβ0, hβα, hb⟩ := hgrowth
    exact ⟨C, hC, β, hβ0, hβα, fun x t ht ↦ by simpa [abs_neg] using hb x t ht⟩
  have h_usc := upperSemicontinuousOn_nonlocalInfLap_patchTestFun hα0 hα1 hgrowth_neg hlsc.neg
    hN hI hsub hbdd hφ.neg hφ_cont.neg
  have hpatch_neg : patchTestFun (-v) N I (-φ) = -patchTestFun v N I φ := by
    ext ⟨x, t⟩; simp only [Pi.neg_apply]
    by_cases hp : (x, t) ∈ N ×ˢ I <;> simp [patchTestFun_of_mem, patchTestFun_of_notMem, hp]
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      nonlocalInfLap α (patchTestFun v N I φ) p.1 p.2) =
      -(fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        nonlocalInfLap α (patchTestFun (-v) N I (-φ)) p.1 p.2) := by
    ext p; simp only [Pi.neg_apply, hpatch_neg, nonlocalInfLap_neg, neg_neg]
  rw [heq]; exact h_usc.neg

end Semicontinuity

section ConeAuxiliary

/-- Auxiliary radial cone constant
$h(\alpha) = \left(1 + \frac{\alpha}{2 - \alpha}\right)
\left(1 - \frac{\alpha}{2 - \alpha}\right)^{1 - \alpha}$. -/
@[expose, nolint defsWithUnderscore] def coneAux (α : ℝ) : ℝ :=
  (1 + α / (2 - α)) * (1 - α / (2 - α)) ^ (1 - α)

theorem coneAux_def (α : ℝ) :
    coneAux α = (1 + α / (2 - α)) * (1 - α / (2 - α)) ^ (1 - α) := rfl

private lemma coneAux_zero : coneAux 0 = 1 := by simp [coneAux_def]

private lemma coneAux_one : coneAux 1 = 2 := by rw [coneAux_def]; norm_num

private lemma continuousOn_coneAux : ContinuousOn coneAux (Set.Icc 0 1) := by
  have heq : EqOn coneAux (fun α : ℝ ↦ (1 + α / (2 - α)) *
      Real.exp ((1 - α) * Real.log (1 - α) + (1 - α) * Real.log (2 / (2 - α)))) (Set.Icc 0 1) := by
    intro α hα; have h2α : 0 < 2 - α := by linarith [hα.2]
    rw [coneAux_def]
    by_cases hα1 : α = 1
    · subst hα1; norm_num
    · have h1α : 0 < 1 - α := sub_pos.2 (lt_of_le_of_ne hα.2 hα1)
      have h1f : 1 - α / (2 - α) = (1 - α) * (2 / (2 - α)) := by field_simp [h2α.ne']; ring
      have hpos : 0 < 1 - α / (2 - α) := by rw [h1f]; positivity
      dsimp only
      rw [Real.rpow_def_of_pos hpos, h1f, Real.log_mul h1α.ne' (by positivity), add_mul]; ring_nf
  refine ContinuousOn.congr ?_ heq
  have hf_cont : ContinuousOn (fun α : ℝ ↦ 1 + α / (2 - α)) (Set.Icc 0 1) :=
    continuousOn_const.add (continuousOn_id.div (continuousOn_const.sub continuousOn_id)
      fun α hα ↦ by dsimp; linarith [hα.2])
  have hlog1 : Continuous (fun α : ℝ ↦ (1 - α) * Real.log (1 - α)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  have hlog2 : ContinuousOn (fun α : ℝ ↦ (1 - α) * Real.log (2 / (2 - α))) (Set.Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).mul
      ((continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        fun α hα ↦ by dsimp; linarith [hα.2]).log fun α hα ↦
          (div_pos (zero_lt_two' ℝ) (by dsimp; linarith [hα.2])).ne')
  exact hf_cont.mul (Real.continuous_exp.comp_continuousOn (hlog1.continuousOn.add hlog2))

private lemma hasDerivWithinAt_coneAux {α : ℝ} (hα : α ∈ interior (Set.Icc (0 : ℝ) 1)) :
    HasDerivWithinAt coneAux
      (-(1 - α / (2 - α)) ^ (1 - α) * (1 + α / (2 - α)) * Real.log (1 - α / (2 - α)))
      (interior (Set.Icc (0 : ℝ) 1)) α := by
  rw [interior_Icc] at hα; have h2α : 0 < 2 - α := by linarith [hα.2]
  have h1f : 1 - α / (2 - α) = 2 * (1 - α) / (2 - α) := by field_simp [h2α.ne']; ring
  have h1f_pos : 0 < 1 - α / (2 - α) := by rw [h1f]; exact div_pos (by linarith [hα.2]) h2α
  have hf_deriv : HasDerivAt (fun x : ℝ ↦ x / (2 - x)) (2 / (2 - α) ^ 2) α :=
    ((hasDerivAt_id α).div ((hasDerivAt_const α (2 : ℝ)).sub (hasDerivAt_id α))
      h2α.ne').congr_deriv (by dsimp; field_simp [h2α.ne']; ring)
  have h1mf : HasDerivAt (fun x : ℝ ↦ 1 - x / (2 - x)) (-(2 / (2 - α) ^ 2)) α :=
    ((hasDerivAt_const α (1 : ℝ)).sub hf_deriv).congr_deriv (by ring)
  have h1mx : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) α :=
    ((hasDerivAt_const α (1 : ℝ)).sub (hasDerivAt_id α)).congr_deriv (by ring)
  have hval : (2 / (2 - α) ^ 2) * (1 - α / (2 - α)) ^ (1 - α) +
      (1 + α / (2 - α)) * (-(2 / (2 - α) ^ 2) * (1 - α) * (1 - α / (2 - α)) ^ (1 - α - 1) +
        (-1) * (1 - α / (2 - α)) ^ (1 - α) * Real.log (1 - α / (2 - α))) =
      -(1 - α / (2 - α)) ^ (1 - α) * (1 + α / (2 - α)) * Real.log (1 - α / (2 - α)) := by
    have hpow : (1 - α / (2 - α)) ^ (1 - α) =
        (1 - α / (2 - α)) ^ (1 - α - 1) * (1 - α / (2 - α)) := by
      conv_lhs =>
        rw [show (1 - α : ℝ) = (1 - α - 1) + 1 by ring, Real.rpow_add h1f_pos, Real.rpow_one]
    have hcancel : (2 / (2 - α) ^ 2) * (1 - α / (2 - α)) +
        (1 + α / (2 - α)) * (-(2 / (2 - α) ^ 2) * (1 - α)) = 0 := by
      rw [h1f]; field_simp [h2α.ne']; ring
    rw [hpow]; linear_combination (1 - α / (2 - α)) ^ (1 - α - 1) * hcancel
  exact ((hf_deriv.const_add 1).mul (h1mf.rpow h1mx h1f_pos)).congr_deriv hval |>.hasDerivWithinAt

/-- Lemma `lem:simple` (Appendix A): for $0 < \alpha \le 1$, $1 < h(\alpha) \le 2$. -/
theorem one_lt_coneAux_le_two {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    1 < coneAux α ∧ coneAux α ≤ 2 := by
  have hmono : StrictMonoOn coneAux (Set.Icc 0 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1) continuousOn_coneAux
      (fun x hx ↦ hasDerivWithinAt_coneAux hx) fun x hx ↦ ?_
    rw [interior_Icc] at hx; have h2x : 0 < 2 - x := by linarith [hx.2]
    have hx_div : 0 < x / (2 - x) := div_pos hx.1 h2x
    have hpos : 0 < 1 - x / (2 - x) := by rw [sub_pos, div_lt_one h2x]; linarith [hx.1, hx.2]
    have hlog_neg : Real.log (1 - x / (2 - x)) < 0 := Real.log_neg hpos (by linarith)
    have hprod_pos : 0 < (1 - x / (2 - x)) ^ (1 - x) * (1 + x / (2 - x)) :=
      mul_pos (Real.rpow_pos_of_pos hpos _) (by linarith)
    nlinarith [hprod_pos, hlog_neg]
  refine ⟨by rw [← coneAux_zero]; exact hmono ⟨le_rfl, zero_le_one⟩ ⟨hα0.le, hα1⟩ hα0, ?_⟩
  by_cases h1 : α = 1
  · subst h1; exact coneAux_one.le
  · rw [← coneAux_one]
    exact (hmono ⟨hα0.le, hα1⟩ ⟨zero_le_one, le_rfl⟩ (lt_of_le_of_ne hα1 h1)).le

end ConeAuxiliary

section RadialQuadraticCone

variable {n : ℕ}

private lemma sq_sub_sq_div_rpow {a b α : ℝ} (hab : 0 < a - b) :
    (a ^ 2 - b ^ 2) / (a - b) ^ α = (a + b) * (a - b) ^ (1 - α) := by
  rw [Real.rpow_sub hab, Real.rpow_one]
  field_simp [(Real.rpow_pos_of_pos hab α).ne']; ring

private lemma unit_dir_spec (hn : 0 < n) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    ∃ u_dir : EuclideanSpace ℝ (Fin n), ‖u_dir‖ = 1 ∧ x - x₀ = ‖x - x₀‖ • u_dir := by
  obtain ⟨e, he⟩ := exists_unit_vec hn
  by_cases hx₀ : x = x₀
  · exact ⟨e, he, by simp [hx₀]⟩
  · have hd_pos : 0 < ‖x - x₀‖ := norm_sub_pos_iff.2 hx₀
    refine ⟨(1 / ‖x - x₀‖) • (x - x₀), ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hd_pos),
        one_div_mul_cancel hd_pos.ne']
    · rw [smul_smul, mul_one_div_cancel hd_pos.ne', one_smul]

private lemma one_add_mul_one_sub_rpow_le_coneAux {α r : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 + r) * (1 - r) ^ (1 - α) ≤ coneAux α := by
  by_cases hα_eq1 : α = 1
  · subst hα_eq1; rw [coneAux_one]; simp only [sub_self, Real.rpow_zero, mul_one]; linarith
  · have hα_lt1 : α < 1 := lt_of_le_of_ne hα1 hα_eq1
    let g : ℝ → ℝ := fun s ↦ (1 + s) * (1 - s) ^ (1 - α)
    have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
      (continuous_const.add continuous_id).continuousOn.mul
        ((continuous_const.sub continuous_id).rpow continuous_const
          (fun _ ↦ Or.inr (by linarith))).continuousOn
    have hg_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt g ((1 - s) ^ (-α) * (s * (α - 2) + α)) s := by
      intro s hs; have h1s : 0 < 1 - s := by linarith [hs.2]
      have h1ps : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 s :=
        ((hasDerivAt_id s).const_add 1).congr_deriv (by simp)
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
      have hpow : (1 - s) ^ (1 - α) = (1 - s) ^ (-α) * (1 - s) := by
        rw [show (1 - α : ℝ) = -α + 1 by ring, Real.rpow_add h1s, Real.rpow_one]
      have hpow2 : (1 - s) ^ (1 - α - 1) = (1 - s) ^ (-α) := by congr 1; ring
      exact (h1ps.mul (hsub.rpow (hasDerivAt_const s (1 - α)) h1s)).congr_deriv
        (by rw [hpow, hpow2]; ring)
    let r₀ := α / (2 - α); have hr₀_pos : 0 < r₀ := div_pos hα0 (by linarith)
    have hr₀_lt1 : r₀ < 1 := by dsimp [r₀]; rw [div_lt_one (by linarith)]; linarith
    have hmono_left : StrictMonoOn g (Set.Icc 0 r₀) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun s ↦ (1 - s) ^ (-α) * (s * (α - 2) + α))
        (convex_Icc 0 r₀) (hg_cont.mono (Set.Icc_subset_Icc_right hr₀_lt1.le))
        (fun s hs ↦ ?_) fun s hs ↦ ?_
      · rw [interior_Icc] at hs
        exact (hg_deriv s ⟨hs.1, hs.2.trans hr₀_lt1⟩).hasDerivWithinAt
      · rw [interior_Icc] at hs
        have hs' : s < α / (2 - α) := hs.2; rw [lt_div_iff₀ (by linarith)] at hs'
        exact mul_pos (Real.rpow_pos_of_pos (by linarith [hs.2.trans hr₀_lt1]) _) (by linarith)
    have hanti_right : StrictAntiOn g (Set.Icc r₀ 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
        (hg_cont.mono (Set.Icc_subset_Icc_left hr₀_pos.le)) fun s hs ↦ ?_
      rw [interior_Icc] at hs; rw [(hg_deriv s ⟨hr₀_pos.trans hs.1, hs.2⟩).deriv]
      have hs' : α / (2 - α) < s := hs.1; rw [div_lt_iff₀ (by linarith)] at hs'
      exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (by linarith [hs.2]) _) (by linarith)
    by_cases hle_r₀ : r ≤ r₀
    · exact hmono_left.monotoneOn ⟨hr0, hle_r₀⟩ ⟨hr₀_pos.le, le_rfl⟩ hle_r₀
    · push Not at hle_r₀
      exact hanti_right.antitoneOn ⟨le_rfl, hr₀_lt1.le⟩ ⟨hle_r₀.le, hr1.le⟩ hle_r₀.le

private lemma radial_interior_quot {x₀ x u_dir : EuclideanSpace ℝ (Fin n)} {R r : ℝ} (α : ℝ)
    (hu_norm : ‖u_dir‖ = 1) (hx_eq : x - x₀ = ‖x - x₀‖ • u_dir)
    (hd_pos : 0 < ‖x - x₀‖) (hd_lt : ‖x - x₀‖ < R) (hr0 : 0 < r) (hr1 : r < 1) :
    let yr := x₀ + (r * ‖x - x₀‖) • u_dir
    yr ≠ x ∧ (min (‖yr - x₀‖ ^ 2) (R ^ 2) - ‖x - x₀‖ ^ 2) / ‖x - yr‖ ^ α =
      -‖x - x₀‖ ^ (2 - α) * ((1 + r) * (1 - r) ^ (1 - α)) := by
  intro yr
  have hy_norm : ‖yr - x₀‖ = r * ‖x - x₀‖ := norm_add_smul_sub hu_norm x₀ (mul_pos hr0 hd_pos).le
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  have hxy : ‖x - yr‖ = (1 - r) * ‖x - x₀‖ := by
    have hdiff : x - yr = ((1 - r) * ‖x - x₀‖) • u_dir := by
      have h1 : x - yr = (x - x₀) - (r * ‖x - x₀‖) • u_dir := by dsimp [yr]; abel
      rw [h1]; conv_lhs => rw [hx_eq]
      rw [← sub_smul, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_of_pos hd_pos]
      congr 1; ring
    rw [hdiff, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_of_pos (mul_pos h1r hd_pos)]
  refine ⟨fun h ↦ by rw [h, sub_self, norm_zero] at hxy; nlinarith, ?_⟩
  have hmin : min (‖yr - x₀‖ ^ 2) (R ^ 2) = (r * ‖x - x₀‖) ^ 2 := by
    rw [hy_norm]; exact min_eq_left (sq_le_sq_of_nonneg (mul_pos hr0 hd_pos).le (by nlinarith))
  rw [hmin, hxy, Real.mul_rpow h1r.le hd_pos.le, Real.rpow_sub hd_pos 2 α,
    Real.rpow_sub h1r 1 α, Real.rpow_two, Real.rpow_one]
  field_simp [(Real.rpow_pos_of_pos h1r α).ne', (Real.rpow_pos_of_pos hd_pos α).ne']; ring

private lemma nonlocalInfLapPos_min_sq {α R : ℝ} (hn : 0 < n) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hR : 0 < R) (x₀ x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball x₀ R) (t : ℝ) :
    nonlocalInfLapPos α (fun p ↦ min (‖p.1 - x₀‖ ^ 2) (R ^ 2)) x t =
      (R + ‖x - x₀‖) * (R - ‖x - x₀‖) ^ (1 - α) := by
  have hd_lt : ‖x - x₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hφ_x : min (‖x - x₀‖ ^ 2) (R ^ 2) = ‖x - x₀‖ ^ 2 :=
    min_eq_left (sq_le_sq_of_nonneg (norm_nonneg _) hd_lt.le)
  let rhs := (R + ‖x - x₀‖) * (R - ‖x - x₀‖) ^ (1 - α)
  have hrhs_pos : 0 < rhs :=
    mul_pos (by linarith [norm_nonneg (x - x₀)]) (Real.rpow_pos_of_pos (by linarith) _)
  have hub : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ x →
      (min (‖y - x₀‖ ^ 2) (R ^ 2) - ‖x - x₀‖ ^ 2) / ‖x - y‖ ^ α ≤ rhs := by
    intro y hy; have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.2 (Ne.symm hy)
    by_cases hys : ‖y - x₀‖ ≤ ‖x - x₀‖
    · have hnum : min (‖y - x₀‖ ^ 2) (R ^ 2) - ‖x - x₀‖ ^ 2 ≤ 0 := by
        linarith [min_le_left (‖y - x₀‖ ^ 2) (R ^ 2), sq_le_sq_of_nonneg (norm_nonneg _) hys]
      exact (div_nonpos_of_nonpos_of_nonneg hnum (Real.rpow_nonneg hxy_pos.le α)).trans hrhs_pos.le
    · push Not at hys; have hsd_pos : 0 < ‖y - x₀‖ - ‖x - x₀‖ := by linarith
      have hsd_le := norm_sub_norm_le_rev x y x₀
      by_cases hyR : ‖y - x₀‖ ≤ R
      · rw [min_eq_left (sq_le_sq_of_nonneg (norm_nonneg _) hyR)]
        have hnum_pos : 0 < ‖y - x₀‖ ^ 2 - ‖x - x₀‖ ^ 2 := by nlinarith [norm_nonneg (x - x₀)]
        calc (‖y - x₀‖ ^ 2 - ‖x - x₀‖ ^ 2) / ‖x - y‖ ^ α
            ≤ (‖y - x₀‖ ^ 2 - ‖x - x₀‖ ^ 2) / (‖y - x₀‖ - ‖x - x₀‖) ^ α :=
              div_le_div_of_nonneg_left hnum_pos.le (Real.rpow_pos_of_pos hsd_pos α)
                (Real.rpow_le_rpow hsd_pos.le hsd_le hα0.le)
          _ = (‖y - x₀‖ + ‖x - x₀‖) * (‖y - x₀‖ - ‖x - x₀‖) ^ (1 - α) := sq_sub_sq_div_rpow hsd_pos
          _ ≤ rhs := mul_le_mul (by linarith)
              (Real.rpow_le_rpow hsd_pos.le (by linarith) (sub_nonneg.2 hα1))
              (Real.rpow_nonneg hsd_pos.le _) (by linarith [norm_nonneg (x - x₀)])
      · push Not at hyR; rw [min_eq_right (sq_le_sq_of_nonneg hR.le hyR.le)]
        have hnum_pos : 0 < R ^ 2 - ‖x - x₀‖ ^ 2 := by nlinarith [norm_nonneg (x - x₀)]
        have hRd_pos : 0 < R - ‖x - x₀‖ := by linarith
        exact (div_le_div_of_nonneg_left hnum_pos.le (Real.rpow_pos_of_pos hRd_pos α)
          (Real.rpow_le_rpow hRd_pos.le (by linarith) hα0.le)).trans_eq (sq_sub_sq_div_rpow hRd_pos)
  obtain ⟨u_dir, hu_norm, hx_eq_dir⟩ := unit_dir_spec hn x₀ x
  let y_star := x₀ + R • u_dir
  have hy_star_norm : ‖y_star - x₀‖ = R := norm_add_smul_sub hu_norm x₀ hR.le
  have hxy_star : ‖x - y_star‖ = R - ‖x - x₀‖ := by
    have hdiff : x - y_star = (‖x - x₀‖ - R) • u_dir := by
      have h1 : x - y_star = (x - x₀) - R • u_dir := by dsimp [y_star]; abel
      rw [h1]; conv_lhs => rw [hx_eq_dir]
      rw [← sub_smul]
    rw [hdiff, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
  have hy_star_ne : y_star ≠ x := fun h ↦ by rw [h, sub_self, norm_zero] at hxy_star; linarith
  have hstar_val : (min (‖y_star - x₀‖ ^ 2) (R ^ 2) - ‖x - x₀‖ ^ 2) / ‖x - y_star‖ ^ α = rhs := by
    rw [hy_star_norm, min_self, hxy_star]; exact sq_sub_sq_div_rpow (by linarith)
  rw [nonlocalInfLapPos_def]; simp only [hφ_x]
  refine le_antisymm
    (csSup_le ⟨_, ⟨y_star, hy_star_ne, rfl⟩⟩ (forall_mem_image.2 fun y hy ↦ hub y hy)) ?_
  change rhs ≤ _; rw [← hstar_val]
  exact le_csSup ⟨rhs, forall_mem_image.2 fun y hy ↦ hub y hy⟩ ⟨y_star, hy_star_ne, rfl⟩

private lemma nonlocalInfLapNeg_min_sq {α R : ℝ} (hn : 0 < n) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hR : 0 < R) (x₀ x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball x₀ R) (t : ℝ) :
    nonlocalInfLapNeg α (fun p ↦ min (‖p.1 - x₀‖ ^ 2) (R ^ 2)) x t =
      -‖x - x₀‖ ^ (2 - α) * coneAux α := by
  obtain ⟨e, he⟩ := exists_unit_vec hn
  have hd_lt : ‖x - x₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hφ_x : min (‖x - x₀‖ ^ 2) (R ^ 2) = ‖x - x₀‖ ^ 2 :=
    min_eq_left (sq_le_sq_of_nonneg (norm_nonneg _) hd_lt.le)
  rw [nonlocalInfLapNeg_def]; simp only [hφ_x]
  by_cases hx₀ : x = x₀
  · subst hx₀
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, Real.zero_rpow (by linarith : 2 - α ≠ 0), neg_zero, zero_mul]
    have hge0 : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ x →
        0 ≤ min (‖y - x‖ ^ 2) (R ^ 2) / ‖x - y‖ ^ α := fun y _ ↦
      div_nonneg (le_min (sq_nonneg _) (sq_nonneg _)) (Real.rpow_nonneg (norm_nonneg _) α)
    have hne_set : ((fun y ↦ min (‖y - x‖ ^ 2) (R ^ 2) / ‖x - y‖ ^ α) '' {y | y ≠ x}).Nonempty :=
      ⟨_, ⟨x + R • e, fun h ↦ by
        have h0 := congr_arg norm (sub_eq_zero.2 h)
        rw [norm_add_smul_sub he x hR.le, norm_zero] at h0; linarith, rfl⟩⟩
    have hbl : BddBelow ((fun y ↦ min (‖y - x‖ ^ 2) (R ^ 2) / ‖x - y‖ ^ α) '' {y | y ≠ x}) :=
      ⟨0, forall_mem_image.2 fun y hy ↦ hge0 y hy⟩
    refine le_antisymm ?_ (le_csInf hne_set (forall_mem_image.2 fun y hy ↦ hge0 y hy))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have ht_lim : Tendsto (fun m : ℕ ↦ (R / ((m : ℝ) + 1)) ^ (2 - α)) atTop (𝓝 0) := by
      have ht1 : Tendsto (fun m : ℕ ↦ R / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [Real.zero_rpow (by linarith : 2 - α ≠ 0)] using
        (ht1.rpow tendsto_const_nhds (Or.inr (by linarith : 0 < 2 - α)))
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.1 ht_lim ε hε
    let sm := R / ((m : ℝ) + 1); have hsm_pos : 0 < sm := div_pos hR (by positivity)
    have hsm_le : sm ≤ R := by
      dsimp [sm]; rw [div_le_iff₀ (by positivity)]
      nlinarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
    let ym := x + sm • e; have hym_norm : ‖ym - x‖ = sm := norm_add_smul_sub he x hsm_pos.le
    have hym_ne : ym ≠ x := fun h ↦ by rw [h, sub_self, norm_zero] at hym_norm; linarith
    have hval_m : min (‖ym - x‖ ^ 2) (R ^ 2) / ‖x - ym‖ ^ α = sm ^ (2 - α) := by
      rw [norm_sub_rev x ym, hym_norm, min_eq_left (sq_le_sq_of_nonneg hsm_pos.le hsm_le),
        Real.rpow_sub hsm_pos, Real.rpow_two]
    have hm0 := hm m le_rfl; rw [Real.dist_eq, sub_zero, abs_lt] at hm0
    exact (csInf_le hbl ⟨ym, hym_ne, rfl⟩).trans (by dsimp only; rw [hval_m]; linarith [hm0.2])
  · have hd_pos : 0 < ‖x - x₀‖ := norm_sub_pos_iff.2 hx₀
    have hcone_pos : 0 < coneAux α := zero_lt_one.trans (one_lt_coneAux_le_two hα0 hα1).1
    let lhs_target := -‖x - x₀‖ ^ (2 - α) * coneAux α
    have hlb : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ x →
        lhs_target ≤ (min (‖y - x₀‖ ^ 2) (R ^ 2) - ‖x - x₀‖ ^ 2) / ‖x - y‖ ^ α := by
      intro y hy; have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.2 (Ne.symm hy)
      by_cases hys : ‖x - x₀‖ ≤ ‖y - x₀‖
      · have hnum : 0 ≤ min (‖y - x₀‖ ^ 2) (R ^ 2) - ‖x - x₀‖ ^ 2 := by
          linarith [le_min (sq_le_sq_of_nonneg hd_pos.le hys)
            (sq_le_sq_of_nonneg hd_pos.le hd_lt.le)]
        exact (show lhs_target ≤ 0 by
          dsimp [lhs_target]; nlinarith [Real.rpow_pos_of_pos hd_pos (2 - α)]).trans
          (div_nonneg hnum (Real.rpow_nonneg hxy_pos.le α))
      · push Not at hys; have hds_pos : 0 < ‖x - x₀‖ - ‖y - x₀‖ := by linarith
        have hds_le : ‖x - x₀‖ - ‖y - x₀‖ ≤ ‖x - y‖ := by
          simpa [norm_sub_rev] using norm_sub_norm_le_rev y x x₀
        rw [min_eq_left (sq_le_sq_of_nonneg (norm_nonneg _) (by linarith))]
        let r := ‖y - x₀‖ / ‖x - x₀‖
        have h1r_eq : 1 - r = (‖x - x₀‖ - ‖y - x₀‖) / ‖x - x₀‖ := by
          dsimp [r]; field_simp [hd_pos.ne']
        have h1pr_eq : 1 + r = (‖x - x₀‖ + ‖y - x₀‖) / ‖x - x₀‖ := by
          dsimp [r]; field_simp [hd_pos.ne']
        have hscale : (‖x - x₀‖ + ‖y - x₀‖) * (‖x - x₀‖ - ‖y - x₀‖) ^ (1 - α) =
            ‖x - x₀‖ ^ (2 - α) * ((1 + r) * (1 - r) ^ (1 - α)) := by
          rw [h1pr_eq, h1r_eq, Real.div_rpow hds_pos.le hd_pos.le]
          have hpow2 : ‖x - x₀‖ ^ (2 - α) = ‖x - x₀‖ * ‖x - x₀‖ ^ (1 - α) := by
            rw [show (2 - α : ℝ) = 1 + (1 - α) by ring, Real.rpow_add hd_pos, Real.rpow_one]
          rw [hpow2]; field_simp [hd_pos.ne', (Real.rpow_pos_of_pos hd_pos (1 - α)).ne']
        have hbound_r := one_add_mul_one_sub_rpow_le_coneAux hα0 hα1
          (div_nonneg (norm_nonneg _) hd_pos.le) ((div_lt_one hd_pos).2 hys)
        calc lhs_target
            = -(‖x - x₀‖ ^ (2 - α) * coneAux α) := by dsimp [lhs_target]; ring
          _ ≤ -(‖x - x₀‖ ^ (2 - α) * ((1 + r) * (1 - r) ^ (1 - α))) :=
              neg_le_neg (mul_le_mul_of_nonneg_left hbound_r (Real.rpow_nonneg hd_pos.le _))
          _ = -((‖x - x₀‖ + ‖y - x₀‖) * (‖x - x₀‖ - ‖y - x₀‖) ^ (1 - α)) := by rw [hscale]
          _ = (‖y - x₀‖ ^ 2 - ‖x - x₀‖ ^ 2) / (‖x - x₀‖ - ‖y - x₀‖) ^ α := by
              rw [← sq_sub_sq_div_rpow hds_pos]; ring
          _ ≤ (‖y - x₀‖ ^ 2 - ‖x - x₀‖ ^ 2) / ‖x - y‖ ^ α := by
              rw [← neg_le_neg_iff, ← neg_div, ← neg_div]
              exact div_le_div_of_nonneg_left (by nlinarith [norm_nonneg (y - x₀)])
                (Real.rpow_pos_of_pos hds_pos α) (Real.rpow_le_rpow hds_pos.le hds_le hα0.le)
    obtain ⟨u_dir, hu_norm, hx_eq_dir⟩ := unit_dir_spec hn x₀ x
    have hne_set : ((fun y ↦ (min (‖y - x₀‖ ^ 2) (R ^ 2) - ‖x - x₀‖ ^ 2) /
        ‖x - y‖ ^ α) '' {y | y ≠ x}).Nonempty := ⟨_, ⟨x₀, Ne.symm hx₀, rfl⟩⟩
    have hbl : BddBelow ((fun y ↦ (min (‖y - x₀‖ ^ 2) (R ^ 2) - ‖x - x₀‖ ^ 2) /
        ‖x - y‖ ^ α) '' {y | y ≠ x}) := ⟨lhs_target, forall_mem_image.2 fun y hy ↦ hlb y hy⟩
    refine le_antisymm ?_ (le_csInf hne_set (forall_mem_image.2 fun y hy ↦ hlb y hy))
    by_cases hα_eq1 : α = 1
    · subst hα_eq1; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have ht_lim : Tendsto (fun m : ℕ ↦
          -‖x - x₀‖ * (2 - 1 / ((m : ℝ) + 2))) atTop (𝓝 (-‖x - x₀‖ * 2)) := by
        have ht1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (tendsto_const_nhds.sub ht1).const_mul (-‖x - x₀‖)
      obtain ⟨m, hm⟩ := Metric.tendsto_atTop.1 ht_lim ε hε
      let rm : ℝ := 1 - 1 / ((m : ℝ) + 2)
      have hrm_pos : 0 < rm := by
        dsimp [rm]; rw [sub_pos, div_lt_one (by positivity)]
        linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
      have hrm_lt1 : rm < 1 := by
        dsimp [rm]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]
      obtain ⟨hym_ne, hval_m0⟩ :=
        radial_interior_quot 1 hu_norm hx_eq_dir hd_pos hd_lt hrm_pos hrm_lt1
      have hval_m : (min (‖x₀ + (rm * ‖x - x₀‖) • u_dir - x₀‖ ^ 2) (R ^ 2) - ‖x - x₀‖ ^ 2) /
          ‖x - (x₀ + (rm * ‖x - x₀‖) • u_dir)‖ ^ (1 : ℝ) =
          -‖x - x₀‖ * (2 - 1 / ((m : ℝ) + 2)) := by
        rw [hval_m0]; simp only [rm, sub_self, Real.rpow_zero, mul_one]; norm_num; left; ring
      have hm0 := hm m le_rfl; rw [Real.dist_eq, abs_lt] at hm0
      have htarget1 : -‖x - x₀‖ ^ ((2 : ℝ) - 1) * coneAux 1 = -‖x - x₀‖ * 2 := by
        rw [coneAux_one]; norm_num
      exact (csInf_le hbl ⟨_, hym_ne, rfl⟩).trans
        (by dsimp only; rw [hval_m, htarget1]; linarith [hm0.2])
    · have hα_lt1 : α < 1 := lt_of_le_of_ne hα1 hα_eq1
      let r₀ := α / (2 - α); have hr₀_pos : 0 < r₀ := div_pos hα0 (by linarith)
      have hr₀_lt1 : r₀ < 1 := by dsimp [r₀]; rw [div_lt_one (by linarith)]; linarith
      obtain ⟨hy₀_ne, hval_0⟩ :=
        radial_interior_quot α hu_norm hx_eq_dir hd_pos hd_lt hr₀_pos hr₀_lt1
      change _ ≤ -‖x - x₀‖ ^ (2 - α) * coneAux α; rw [coneAux_def, ← hval_0]
      exact csInf_le hbl ⟨_, hy₀_ne, rfl⟩

/-- Lemma `lem:mincone`: for $0 < \alpha \le 1$, $R > 0$, and $x \in B_R(x_0) \subset \mathbb{R}^n$
($n \ge 1$), $(\mathcal{L}_\infty)^\alpha \min(|x - x_0|^2, R^2) =
(R + |x - x_0|)(R - |x - x_0|)^{1-\alpha} - |x - x_0|^{2-\alpha} h(\alpha)$. -/
theorem nonlocalInfLap_min_sq {α R : ℝ} (hn : 0 < n) (hα0 : 0 < α) (hα1 : α ≤ 1) (hR : 0 < R)
    (x₀ x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball x₀ R) (t : ℝ) :
    nonlocalInfLap α (fun p ↦ min (‖p.1 - x₀‖ ^ 2) (R ^ 2)) x t =
      (R + ‖x - x₀‖) * (R - ‖x - x₀‖) ^ (1 - α) - ‖x - x₀‖ ^ (2 - α) * coneAux α := by
  rw [nonlocalInfLap_def, nonlocalInfLapPos_min_sq hn hα0 hα1 hR x₀ x hx t,
    nonlocalInfLapNeg_min_sq hn hα0 hα1 hR x₀ x hx t]
  ring

end RadialQuadraticCone

section PointwiseViscosity

variable {n : ℕ}

private lemma patchTestFun_ball_eq_space {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ y : EuclideanSpace ℝ (Fin n)} {r t₀ : ℝ}
    {I : Set ℝ} (ht₀ : t₀ ∈ I) :
    patchTestFun (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ w p.1) (Metric.ball x₀ r) I
      (fun p ↦ ψ p.1) (y, t₀) = patchTestFunSpace w (Metric.ball x₀ r) ψ y := by
  by_cases hyB : y ∈ Metric.ball x₀ r
  · rw [patchTestFun_of_mem ⟨hyB, ht₀⟩, patchTestFunSpace_of_mem hyB]
  · rw [patchTestFun_of_notMem (fun h ↦ hyB h.1), patchTestFunSpace_of_notMem hyB]

private lemma nonlocalInfLap_ge_of_spatial_touch {α K' t₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hgrowth : ∃ C > 0, ∃ β, 0 ≤ β ∧ β < α ∧
      ∀ y : EuclideanSpace ℝ (Fin n), |w y| ≤ C * (1 + ‖y‖ ^ β))
    {x₀ : EuclideanSpace ℝ (Fin n)} {N : Set (EuclideanSpace ℝ (Fin n))}
    (hN : IsOpen N) (hx₀N : x₀ ∈ N)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiffOn ℝ 1 ψ N)
    (heq : ψ x₀ = w x₀) (hle : ∀ y ∈ N, w y ≤ ψ y)
    (hsub : ∀ r > 0, Metric.closedBall x₀ r ⊆ N →
      BddAbove ((fun y ↦ (patchTestFunSpace w (Metric.ball x₀ r) ψ y -
        patchTestFunSpace w (Metric.ball x₀ r) ψ x₀) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) →
      K' ≤ nonlocalInfLap α (fun p ↦ patchTestFunSpace w (Metric.ball x₀ r) ψ p.1) x₀ t₀) :
    K' ≤ nonlocalInfLap α (fun p ↦ w p.1) x₀ t₀ := by
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.1 hN x₀ hx₀N
  by_cases hn : n = 0
  · subst hn
    have h0 := hsub (r₀ / 2) (half_pos hr₀)
      ((Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball₀) (by
        have hemp : {y : EuclideanSpace ℝ (Fin 0) | y ≠ x₀} = ∅ := by
          ext y; simp [Subsingleton.elim y x₀]
        simp [hemp])
    simpa [nonlocalInfLap_zero_dim] using h0
  · obtain ⟨e, he⟩ := exists_unit_vec (Nat.pos_of_ne_zero hn)
    have hne_set : ({y : EuclideanSpace ℝ (Fin n) | y ≠ x₀}).Nonempty :=
      ⟨x₀ + e, fun h ↦ by
        have h0 := congr_arg norm (sub_eq_zero.2 h)
        rw [add_sub_cancel_left, he, norm_zero] at h0; exact one_ne_zero h0⟩
    have hgrowth_3d : HasSubAlphaGrowth α 0 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ w p.1) := by
      obtain ⟨C, hC, β, hβ0, hβα, hb⟩ := hgrowth; exact ⟨C, hC, β, hβ0, hβα, fun y _ _ ↦ hb y⟩
    obtain ⟨L₀, hev_lip⟩ := ((hψ.differentiableOn one_ne_zero x₀ hx₀N).differentiableAt
      (hN.mem_nhds hx₀N)).hasFDerivAt.isBigO_sub.bound
    let L := max L₀ 1; have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right L₀ 1)
    obtain ⟨r_lip, hr_lip, hball_lip⟩ := Metric.eventually_nhds_iff.1 hev_lip
    let r₁ := min (min r₀ r_lip) 1; have hr₁ : 0 < r₁ := lt_min (lt_min hr₀ hr_lip) zero_lt_one
    have hball₁ : Metric.ball x₀ r₁ ⊆ N :=
      (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hball₀
    have hψ_lip : ∀ y ∈ Metric.ball x₀ r₁, |ψ y - ψ x₀| ≤ L * ‖x₀ - y‖ := fun y hy ↦
      (by simpa [Real.norm_eq_abs, norm_sub_rev, abs_sub_comm] using
        hball_lip ((Metric.mem_ball.1 hy).trans_le ((min_le_left _ _).trans (min_le_right _ _))) :
        |ψ y - ψ x₀| ≤ L₀ * ‖x₀ - y‖).trans
        (mul_le_mul_of_nonneg_right (le_max_left L₀ 1) (norm_nonneg _))
    have hbnd_r : ∀ r : ℝ, 0 < r → r ≤ r₁ / 2 →
        BddAbove ((fun y ↦ (patchTestFunSpace w (Metric.ball x₀ r) ψ y -
          patchTestFunSpace w (Metric.ball x₀ r) ψ x₀) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) ∧
        BddBelow ((fun y ↦ (patchTestFunSpace w (Metric.ball x₀ r) ψ y -
          patchTestFunSpace w (Metric.ball x₀ r) ψ x₀) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) := by
      intro r hr hr_le
      simpa only [Function.comp_def, patchTestFun_ball_eq_space (I := Set.univ) trivial] using
        bdd_diffQuot_patchTestFun_of_closedBall (n := n) (α := α) (T₀ := 0) (T := 1)
          hα0 hα1.le hgrowth_3d (I := Set.univ) (x₀ := x₀) (t₀ := 0) (r := r)
          hr trivial ⟨le_rfl, zero_le_one⟩
          ((hψ.mono ((Metric.closedBall_subset_ball (by linarith)).trans hball₁)).comp
            contDiff_fst.contDiffOn (fun _ h ↦ h.1)) heq
    obtain ⟨Mout, hMout⟩ := bdd_diffQuot_outside_ball hα0 hgrowth_3d x₀ ⟨le_rfl, zero_le_one⟩ hr₁
    have hSw_ab : BddAbove ((fun y ↦ (w y - w x₀) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) := by
      refine ⟨max Mout (L * r₁ ^ (1 - α)), ?_⟩; rintro _ ⟨y, hy, rfl⟩
      have hxy_pos : 0 < ‖x₀ - y‖ := norm_sub_pos_iff.2 (Ne.symm hy)
      by_cases hyB : y ∈ Metric.ball x₀ r₁
      · have hnum : w y - w x₀ ≤ L * ‖x₀ - y‖ := by
          linarith [hle y (hball₁ hyB), (abs_le.1 (hψ_lip y hyB)).2]
        exact ((div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hxy_pos.le α)).trans_eq
          (by rw [Real.rpow_sub hxy_pos, Real.rpow_one]; ring)).trans
          ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hxy_pos.le
            (norm_sub_rev_lt_of_mem_ball hyB).le (sub_nonneg.2 hα1.le)) hLpos.le).trans
            (le_max_right _ _))
      · exact ((abs_le.1 (hMout y (le_norm_sub_of_notMem_ball hyB))).2).trans (le_max_left _ _)
    let P₀ := nonlocalInfLapPos α
      (fun p ↦ patchTestFunSpace w (Metric.ball x₀ (r₁ / 2)) ψ p.1) x₀ t₀
    have hSw_bl : BddBelow ((fun y ↦ (w y - w x₀) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) := by
      refine ⟨K' - P₀, ?_⟩; rintro _ ⟨y, hy, rfl⟩
      have hxy_pos : 0 < ‖x₀ - y‖ := norm_sub_pos_iff.2 (Ne.symm hy)
      let r := min (r₁ / 2) (‖x₀ - y‖ / 2)
      have hr : 0 < r := lt_min (half_pos hr₁) (half_pos hxy_pos)
      have hr_le : r ≤ r₁ / 2 := min_le_left _ _
      have hy_not_r : y ∉ Metric.ball x₀ r := by
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt]
        exact (min_le_right _ _).trans (by linarith)
      have hpos_mono : nonlocalInfLapPos α (fun p ↦ patchTestFunSpace w (Metric.ball x₀ r) ψ p.1)
          x₀ t₀ ≤ P₀ := by
        dsimp only [P₀]; rw [nonlocalInfLapPos_def, nonlocalInfLapPos_def]
        refine csSup_le (hne_set.image _) ?_
        rintro _ ⟨z, hz, rfl⟩; dsimp only
        have hz_le : patchTestFunSpace w (Metric.ball x₀ r) ψ z ≤
            patchTestFunSpace w (Metric.ball x₀ (r₁ / 2)) ψ z := by
          by_cases hz1 : z ∈ Metric.ball x₀ r
          · rw [patchTestFunSpace_of_mem hz1,
              patchTestFunSpace_of_mem (Metric.ball_subset_ball hr_le hz1)]
          · rw [patchTestFunSpace_of_notMem hz1]
            by_cases hz2 : z ∈ Metric.ball x₀ (r₁ / 2)
            · rw [patchTestFunSpace_of_mem hz2]
              exact hle z (hball₁ (Metric.ball_subset_ball (half_le_self hr₁.le) hz2))
            · rw [patchTestFunSpace_of_notMem hz2]
        have hx₀_eq : patchTestFunSpace w (Metric.ball x₀ r) ψ x₀ =
            patchTestFunSpace w (Metric.ball x₀ (r₁ / 2)) ψ x₀ := by
          rw [patchTestFunSpace_of_mem (Metric.mem_ball_self hr),
            patchTestFunSpace_of_mem (Metric.mem_ball_self (half_pos hr₁))]
        have hq := div_le_div_of_nonneg_right (by linarith :
            patchTestFunSpace w (Metric.ball x₀ r) ψ z -
              patchTestFunSpace w (Metric.ball x₀ r) ψ x₀ ≤
            patchTestFunSpace w (Metric.ball x₀ (r₁ / 2)) ψ z -
              patchTestFunSpace w (Metric.ball x₀ (r₁ / 2)) ψ x₀)
          (Real.rpow_nonneg (norm_nonneg (x₀ - z)) α)
        exact hq.trans (le_csSup (hbnd_r (r₁ / 2) (half_pos hr₁) le_rfl).1 ⟨z, hz, rfl⟩)
      have hneg_le_y : nonlocalInfLapNeg α (fun p ↦ patchTestFunSpace w (Metric.ball x₀ r) ψ p.1)
          x₀ t₀ ≤ (w y - w x₀) / ‖x₀ - y‖ ^ α := by
        rw [nonlocalInfLapNeg_def]
        have hq_y : (patchTestFunSpace w (Metric.ball x₀ r) ψ y -
            patchTestFunSpace w (Metric.ball x₀ r) ψ x₀) / ‖x₀ - y‖ ^ α =
            (w y - w x₀) / ‖x₀ - y‖ ^ α := by
          rw [patchTestFunSpace_of_notMem hy_not_r,
            patchTestFunSpace_of_mem (Metric.mem_ball_self hr), heq]
        rw [← hq_y]; exact csInf_le (hbnd_r r hr hr_le).2 ⟨y, hy, rfl⟩
      have hsub_r := hsub r hr
        ((Metric.closedBall_subset_ball (hr_le.trans_lt (half_lt_self hr₁))).trans hball₁)
        (hbnd_r r hr hr_le).1
      rw [nonlocalInfLap_def] at hsub_r; linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hy₀_lt⟩ :=
      (csInf_lt_iff hSw_bl (hne_set.image _)).1 (lt_add_of_pos_right _ (half_pos hε))
    have hy₀_pos : 0 < ‖x₀ - y₀‖ := norm_sub_pos_iff.2 (Ne.symm hy₀)
    have ht_lim : Tendsto (fun r : ℝ ↦ L * r ^ (1 - α)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ r ^ (1 - α)) (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow (sub_ne_zero.2 hα1.ne')] using
          (tendsto_id.rpow tendsto_const_nhds (Or.inr (sub_pos.2 hα1)) :
            Tendsto (fun r : ℝ ↦ r ^ (1 - α)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (1 - α))))
      simpa using (h1.mono_left nhdsWithin_le_nhds).const_mul L
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.tendsto_nhdsWithin_nhds.1 ht_lim (ε / 2) (half_pos hε)
    let r := min (min (r₁ / 2) (δ / 2)) (‖x₀ - y₀‖ / 2)
    have hr : 0 < r := lt_min (lt_min (half_pos hr₁) (half_pos hδ)) (half_pos hy₀_pos)
    have hr_le : r ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hL_r : L * r ^ (1 - α) < ε / 2 := by
      have h := hδ_prop (show r ∈ Set.Ioi 0 from hr) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr]
        exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ))
      rwa [Real.dist_eq, sub_zero, abs_of_pos (mul_pos hLpos (Real.rpow_pos_of_pos hr _))] at h
    have hpos_r_le : nonlocalInfLapPos α (fun p ↦ patchTestFunSpace w (Metric.ball x₀ r) ψ p.1)
        x₀ t₀ ≤ nonlocalInfLapPos α (fun p ↦ w p.1) x₀ t₀ + L * r ^ (1 - α) := by
      rw [nonlocalInfLapPos_def]; refine csSup_le (hne_set.image _) ?_
      rintro _ ⟨y, hy, rfl⟩; dsimp only
      have hxy_pos : 0 < ‖x₀ - y‖ := norm_sub_pos_iff.2 (Ne.symm hy)
      rw [patchTestFunSpace_of_mem (Metric.mem_ball_self hr), heq]
      by_cases hyB : y ∈ Metric.ball x₀ r
      · rw [patchTestFunSpace_of_mem hyB, ← heq]
        have hyB₁ := Metric.ball_subset_ball (hr_le.trans (half_le_self hr₁.le)) hyB
        have hq : (ψ y - ψ x₀) / ‖x₀ - y‖ ^ α ≤ L * r ^ (1 - α) :=
          ((div_le_div_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hxy_pos.le α)).trans
            (lip_div_rpow_le hxy_pos (norm_sub_rev_lt_of_mem_ball hyB).le
              hLpos.le hα1.le (hψ_lip y hyB₁)))
        linarith [nonlocalInfLapPos_nonneg_at_time (u := fun p ↦ w p.1) hα0 x₀ t₀ hgrowth]
      · rw [patchTestFunSpace_of_notMem hyB]
        have hq := le_csSup hSw_ab ⟨y, hy, rfl⟩; dsimp only at hq
        rw [nonlocalInfLapPos_def]; linarith [mul_nonneg hLpos.le (Real.rpow_nonneg hr.le (1 - α))]
    have hy₀_not_r : y₀ ∉ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt]
      exact (min_le_right _ _).trans (by linarith)
    have hneg_r_le : nonlocalInfLapNeg α (fun p ↦ patchTestFunSpace w (Metric.ball x₀ r) ψ p.1)
        x₀ t₀ ≤ nonlocalInfLapNeg α (fun p ↦ w p.1) x₀ t₀ + ε / 2 := by
      rw [nonlocalInfLapNeg_def, nonlocalInfLapNeg_def]
      have hq_y₀ : (patchTestFunSpace w (Metric.ball x₀ r) ψ y₀ -
          patchTestFunSpace w (Metric.ball x₀ r) ψ x₀) / ‖x₀ - y₀‖ ^ α =
          (w y₀ - w x₀) / ‖x₀ - y₀‖ ^ α := by
        rw [patchTestFunSpace_of_notMem hy₀_not_r,
          patchTestFunSpace_of_mem (Metric.mem_ball_self hr), heq]
      have hle' := csInf_le (hbnd_r r hr hr_le).2 ⟨y₀, hy₀, rfl⟩
      dsimp only at hle' hy₀_lt; rw [hq_y₀] at hle'; linarith
    have hsub_r := hsub r hr
      ((Metric.closedBall_subset_ball (hr_le.trans_lt (half_lt_self hr₁))).trans hball₁)
      (hbnd_r r hr hr_le).1
    rw [nonlocalInfLap_def] at hsub_r; rw [nonlocalInfLap_def]; linarith

/-- Lemma `lem:Linfpointwisespace`: for $0 < \alpha < 1$, if $u$ is a stationary viscosity
subsolution of $(\mathcal{L}_\infty)^\alpha u = \tilde{K}$ in $E$ and $\varphi \in C^1(N)$
touches $u$ from above at $x_0 \in N \subset E$, then
$(\mathcal{L}_\infty)^\alpha u(x_0) \ge \tilde{K}$. -/
theorem nonlocalInfLap_ge_of_isStationaryViscositySubsol {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {E : Set (EuclideanSpace ℝ (Fin n))} {K : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsub : IsStationaryViscositySubsol α E K u) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ E)
    {N : Set (EuclideanSpace ℝ (Fin n))} (hN : IsOpen N) (hx₀N : x₀ ∈ N) (hNE : N ⊆ E)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiffOn ℝ 1 φ N)
    (heq : φ x₀ = u x₀) (hle : ∀ x ∈ N, u x ≤ φ x) :
    K ≤ nonlocalInfLap α (fun p ↦ u p.1) x₀ 0 :=
  nonlocalInfLap_ge_of_spatial_touch hα0 hα1 hsub.2.1 hN hx₀N hφ heq hle fun r hr hcb_sub hbdd ↦
    hsub.2.2 x₀ hx₀ (Metric.ball x₀ r) Metric.isOpen_ball (Metric.mem_ball_self hr)
      ((Metric.ball_subset_closedBall.trans hcb_sub).trans hNE) φ
      (hφ.mono (Metric.ball_subset_closedBall.trans hcb_sub)) heq
      (fun y hy ↦ hle y ((Metric.ball_subset_closedBall.trans hcb_sub) hy)) hbdd

/-- Corollary `cor:Linfpointwise`: for $0 < \alpha < 1$, if $u$ is a viscosity subsolution of
$\partial_t u - (\mathcal{L}_\infty)^\alpha u = K$ in a bounded open set $\Omega$ and
$\varphi \in C^1(N \times I)$ touches $u$ from above at $(x_0, t_0) \in N \times I \subset \Omega$,
then $\partial_t \varphi(x_0, t_0) - (\mathcal{L}_\infty)^\alpha u(x_0, t_0) \le K$. -/
theorem dt_sub_nonlocalInfLap_le_of_isViscositySubsol {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {K : ℝ} {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hsub : IsViscositySubsol α Ω K u) {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (hΩ : (x₀, t₀) ∈ Ω) {N : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    (hN : IsOpen N) (hI : IsOpen I) (hxI : (x₀, t₀) ∈ N ×ˢ I) (hsubΩ : N ×ˢ I ⊆ Ω)
    {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (N ×ˢ I))
    (heq : φ (x₀, t₀) = u (x₀, t₀)) (hle : ∀ p ∈ N ×ˢ I, u p ≤ φ p) :
    deriv (fun t ↦ φ (x₀, t)) t₀ - nonlocalInfLap α u x₀ t₀ ≤ K := by
  have ht₀_slab : t₀ ∈ Set.Icc (timeInf Ω) (timeSup Ω) := (subset_parabolicDomain hopen hbdd hΩ).2
  have hgrowth_slice : ∃ C > 0, ∃ β, 0 ≤ β ∧ β < α ∧
      ∀ y : EuclideanSpace ℝ (Fin n), |u (y, t₀)| ≤ C * (1 + ‖y‖ ^ β) := by
    obtain ⟨C, hC, β, hβ0, hβα, hb⟩ := hsub.2.1
    exact ⟨C, hC, β, hβ0, hβα, fun y ↦ hb y t₀ ht₀_slab⟩
  have hφ_slice : ContDiffOn ℝ 1 (fun y ↦ φ (y, t₀)) N :=
    hφ.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun y hy ↦ ⟨hy, hxI.2⟩)
  obtain ⟨rI, hrI, hballI⟩ := Metric.isOpen_iff.1 hI t₀ hxI.2
  by_cases hn : n = 0
  · subst hn
    let ρ := min rI 1; have hρ : 0 < ρ := lt_min hrI zero_lt_one
    have hBJ_sub : Metric.ball x₀ ρ ×ˢ Metric.ball t₀ ρ ⊆ N ×ˢ I := by
      rintro ⟨y, s⟩ ⟨_, hs⟩; rw [Subsingleton.elim y x₀]
      exact ⟨hxI.1, hballI (Metric.ball_subset_ball (min_le_left _ _) hs)⟩
    have hvisc := hsub.2.2 x₀ t₀ hΩ (Metric.ball x₀ ρ) (Metric.ball t₀ ρ)
      Metric.isOpen_ball Metric.isOpen_ball ⟨Metric.mem_ball_self hρ, Metric.mem_ball_self hρ⟩
      (hBJ_sub.trans hsubΩ) φ (hφ.mono hBJ_sub) heq (fun p hp ↦ hle p (hBJ_sub hp)) (by
        have hemp : {y : EuclideanSpace ℝ (Fin 0) | y ≠ x₀} = ∅ := by
          ext y; simp [Subsingleton.elim y x₀]
        simp [hemp])
    simpa [nonlocalInfLap_zero_dim] using hvisc
  · obtain ⟨e, he⟩ := exists_unit_vec (Nat.pos_of_ne_zero hn)
    have hge := nonlocalInfLap_ge_of_spatial_touch (t₀ := t₀)
      (K' := deriv (fun t ↦ φ (x₀, t)) t₀ - K) hα0 hα1 hgrowth_slice (hN.inter Metric.isOpen_ball)
      ⟨hxI.1, Metric.mem_ball_self (half_pos hrI)⟩ (hφ_slice.mono Set.inter_subset_left) heq
      (fun y hy ↦ hle (y, t₀) ⟨hy.1, hxI.2⟩) fun r hr hcb_sub _ ↦ by
      have hr_lt_rI : r < rI := by
        have hpt := (hcb_sub (by
          rw [Metric.mem_closedBall, dist_eq_norm, norm_add_smul_sub he x₀ (half_pos hr).le]
          linarith : x₀ + (r / 2) • e ∈ Metric.closedBall x₀ r)).2
        rw [Metric.mem_ball, dist_eq_norm, norm_add_smul_sub he x₀ (half_pos hr).le] at hpt
        linarith
      have hcb_NI : Metric.closedBall x₀ r ×ˢ Metric.ball t₀ r ⊆ N ×ˢ I := fun ⟨y, s⟩ ⟨hy, hs⟩ ↦
        ⟨(hcb_sub hy).1, hballI (Metric.ball_subset_ball hr_lt_rI.le hs)⟩
      have hBJ_sub : Metric.ball x₀ r ×ˢ Metric.ball t₀ r ⊆ N ×ˢ I :=
        (Set.prod_mono Metric.ball_subset_closedBall subset_rfl).trans hcb_NI
      have hbnd_r := (bdd_diffQuot_patchTestFun_of_closedBall hα0 hα1.le hsub.2.1 hr
        (Metric.mem_ball_self hr) ht₀_slab (hφ.mono hcb_NI) heq).1
      have hvisc := hsub.2.2 x₀ t₀ hΩ (Metric.ball x₀ r) (Metric.ball t₀ r)
        Metric.isOpen_ball Metric.isOpen_ball ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
        (hBJ_sub.trans hsubΩ) φ (hφ.mono hBJ_sub) heq (fun p hp ↦ hle p (hBJ_sub hp)) hbnd_r
      have hpatch_slice : ∀ y, patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ (y, t₀) =
          patchTestFunSpace (fun z ↦ u (z, t₀)) (Metric.ball x₀ r) (fun z ↦ φ (z, t₀)) y :=
        fun y ↦ by
          by_cases hyr : y ∈ Metric.ball x₀ r
          · rw [patchTestFun_of_mem ⟨hyr, Metric.mem_ball_self hr⟩, patchTestFunSpace_of_mem hyr]
          · rw [patchTestFun_of_notMem (fun h ↦ hyr h.1), patchTestFunSpace_of_notMem hyr]
      have hlap_eq :
          nonlocalInfLap α (patchTestFun u (Metric.ball x₀ r) (Metric.ball t₀ r) φ) x₀ t₀ =
          nonlocalInfLap α (fun p ↦ patchTestFunSpace (fun z ↦ u (z, t₀)) (Metric.ball x₀ r)
            (fun z ↦ φ (z, t₀)) p.1) x₀ t₀ := by
        simp only [nonlocalInfLap_def, nonlocalInfLapPos_def, nonlocalInfLapNeg_def, hpatch_slice]
      rw [hlap_eq] at hvisc; linarith
    change deriv (fun t ↦ φ (x₀, t)) t₀ - nonlocalInfLap α (fun p ↦ u (p.1, t₀)) x₀ t₀ ≤ K
    linarith

end PointwiseViscosity

end Papers.arxiv_2609_11311
