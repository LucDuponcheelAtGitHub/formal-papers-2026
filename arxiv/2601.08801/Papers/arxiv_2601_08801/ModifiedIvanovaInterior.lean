module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranav Agarwal, Gheorghe Craciun, Abhishek
   Deshpande, Jiaxin Jin, "Extinction in Reaction Network Models", arXiv:2601.08801,
   https://arxiv.org/abs/2601.08801. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PaperLib.Analysis.ODE.PoincareBendixson.LimitSet
public import Papers.arxiv_2601_08801.MassActionDynamics

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.ODE.DomainStability
import PaperLib.Analysis.ODE.MarkusYamabeFdn.HalfReebExclusion
import PaperLib.Analysis.ODE.MarkusYamabeFdn.PlanarBasinEscape
import PaperLib.Analysis.ODE.MarkusYamabeFdn.TransversalMonotonicity
import PaperLib.Dynamics.Flow.PlanarODE.BendixsonDulac
import Papers.arxiv_2601_08801.ModifiedIvanovaTransversal
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Green.Jordan

/-!
# Interior Exclusion and Planar Orbit Setup for Example 3.9

Constructs the two-sided planar trajectory `γ` of the modified Ivanova network starting at
`(0.4, 0.3)` and proves unconditionally that `ω(γ) ∩ miSimplex = ∅` via source repulsion,
Bendixson–Dulac periodic-orbit exclusion, transversal monotonicity, and Green's theorem area
bounds.
-/

public section

namespace Papers.arxiv_2601_08801

open Filter MeasureTheory Metric Set Topology
open scoped NNReal Topology

section ModifiedIvanovaLimitSetProof

open PaperLib.Analysis.ODE.MarkusYamabeFdn.HalfReebExclusion
open PaperLib.Analysis.ODE.MarkusYamabeFdn.TransversalMonotonicity
open PaperLib.Analysis.ODE.MarkusYamabeFdn

private def miX0 : Fin 3 → ℝ := ![0.4, 0.3, 0.3]

private noncomputable def miDrift (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-z 0 * z 1 + z 0 * z 2 + z 0 ^ 2 * z 1 * z 2,
    z 0 * z 1 - z 1 * z 2,
    z 1 * z 2 - z 0 * z 2 - z 0 ^ 2 * z 1 * z 2]

/-- Planar vector field on `ℝ × ℝ` induced by `modifiedIvanovaNetwork`
on the simplex `x + y + z = 1`. -/
@[expose] def miV (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.1 * p.2 + p.1 * (1 - p.1 - p.2) + p.1 ^ 2 * p.2 * (1 - p.1 - p.2),
    p.1 * p.2 - p.2 * (1 - p.1 - p.2))

theorem miV_apply (p : ℝ × ℝ) :
    miV p =
      (-p.1 * p.2 + p.1 * (1 - p.1 - p.2) + p.1 ^ 2 * p.2 * (1 - p.1 - p.2),
        p.1 * p.2 - p.2 * (1 - p.1 - p.2)) := rfl

/-- Open planar 2-simplex `{(x, y) ∈ ℝ² | 0 < x, 0 < y, x + y < 1}`. -/
@[expose] def miSimplex : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

/-- Closed planar 2-simplex `{(x, y) ∈ ℝ² | 0 ≤ x, 0 ≤ y, x + y ≤ 1}`. -/
@[expose] def miClosure : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

private def miBall : Set (ℝ × ℝ) :=
  Metric.ball (0 : ℝ × ℝ) 2

private lemma isOpen_miSimplex : IsOpen miSimplex :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))

private lemma convex_miSimplex : Convex ℝ miSimplex := by
  intro p hp q hq a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using hq
  · simp only [miSimplex, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
      Prod.snd_add, smul_eq_mul] at hp hq ⊢
    refine ⟨by nlinarith [mul_pos ha_pos hp.1, mul_nonneg hb hq.1.le],
      by nlinarith [mul_pos ha_pos hp.2.1, mul_nonneg hb hq.2.1.le], ?_⟩
    have h1 := mul_lt_mul_of_pos_left hp.2.2 ha_pos
    have h2 := mul_le_mul_of_nonneg_left hq.2.2.le hb
    linarith

theorem isCompact_miClosure : IsCompact miClosure := by
  have hclosed : IsClosed miClosure :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  have hbdd : miClosure ⊆ Metric.closedBall (0 : ℝ × ℝ) 1 := fun p hp ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    refine ⟨abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2.1, hp.2.2]⟩,
      abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.1, hp.2.2]⟩⟩
  exact (isCompact_closedBall (0 : ℝ × ℝ) 1).of_isClosed_subset hclosed hbdd

private lemma miClosure_subset_miBall : miClosure ⊆ miBall := fun p hp ↦ by
  rw [miBall, Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff,
    Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨abs_lt.mpr ⟨by linarith [hp.1], by linarith [hp.2.1, hp.2.2]⟩,
    abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.1, hp.2.2]⟩⟩

theorem contDiff_miV : ContDiff ℝ 1 miV := by
  unfold miV
  have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1) := contDiff_fst
  have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.2) := contDiff_snd
  have hs : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ 1 - p.1 - p.2) := (contDiff_const.sub h1).sub h2
  exact ((h1.neg.mul h2).add (h1.mul hs) |>.add (((h1.pow 2).mul h2).mul hs)).prodMk
    ((h1.mul h2).sub (h2.mul hs))

theorem locallyLipschitzOn_miV (s : Set (ℝ × ℝ)) : LocallyLipschitzOn s miV := fun x _ ↦
  let ⟨L, t, ht, hLt⟩ := (contDiff_miV.contDiffAt (x := x)).exists_lipschitzOnWith
  ⟨L, t, nhdsWithin_le_nhds ht, hLt⟩

private lemma eq_mul_exp_integral_of_hasDerivAt_eq_mul
    {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b))
    (hg_cont : ContinuousOn g (Icc a b))
    (hf_deriv : ∀ t ∈ Ioo a b, HasDerivAt f (f t * g t) t) :
    ∀ t ∈ Icc a b, f t = f a * Real.exp (∫ s in a..t, g s) := by
  let G : ℝ → ℝ := fun t ↦ ∫ s in a..t, g s
  have hG_cont : ContinuousOn G (Icc a b) := by
    have hint : IntervalIntegrable g volume a b :=
      (hg_cont.mono (uIcc_of_le hab ▸ Subset.rfl)).intervalIntegrable
    have hcont := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    rwa [uIcc_of_le hab] at hcont
  have hG_deriv : ∀ t ∈ Ioo a b, HasDerivAt G (g t) t := fun t ht ↦ by
    have hsub : uIcc a t ⊆ Icc a b := by
      rw [uIcc_of_le ht.1.le]
      exact Icc_subset_Icc_right ht.2.le
    have hcont_at : ContinuousAt g t := hg_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hsm : StronglyMeasurableAtFilter g (𝓝 t) volume :=
      (hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    exact intervalIntegral.integral_hasDerivAt_right (hg_cont.mono hsub).intervalIntegrable
      hsm hcont_at
  let h : ℝ → ℝ := fun t ↦ f t * Real.exp (-G t)
  have hh_cont : ContinuousOn h (Icc a b) :=
    hf_cont.mul (Real.continuous_exp.comp_continuousOn hG_cont.neg)
  have hh_deriv : ∀ t ∈ Ioo a b, HasDerivAt h 0 t := fun t ht ↦ by
    have hd1 := hf_deriv t ht
    have hd2 := (hG_deriv t ht).neg.exp
    convert hd1.mul hd2 using 1
    ring
  have hh_mono : MonotoneOn h (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hh_cont
      (fun t ht ↦ (hh_deriv t (by simpa [interior_Icc] using ht)).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl)
  have hh_anti : AntitoneOn h (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hh_cont
      (fun t ht ↦ (hh_deriv t (by simpa [interior_Icc] using ht)).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl)
  intro t ht
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab
  have h_le : h t ≤ h a := hh_anti ha_mem ht ht.1
  have h_ge : h a ≤ h t := hh_mono ha_mem ht ht.1
  have h_eq : h t = h a := le_antisymm h_le h_ge
  have ha_val : h a = f a := by simp [h, G]
  rw [ha_val] at h_eq
  dsimp [h] at h_eq
  calc f t = (f t * Real.exp (-G t)) * Real.exp (G t) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = f a * Real.exp (G t) := by rw [h_eq]

private lemma miV_pos_and_nonneg_of_Icc {c : ℝ} {η : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a ≤ b)
    (hη_cont : ContinuousOn η (Icc a b))
    (hη_deriv : ∀ t ∈ Ioo a b, HasDerivAt η (c • miV (η t)) t) :
    (∀ t ∈ Icc a b,
      (0 ≤ (η a).1 → 0 ≤ (η t).1) ∧ (0 < (η a).1 → 0 < (η t).1) ∧
      (0 ≤ (η a).2 → 0 ≤ (η t).2) ∧ (0 < (η a).2 → 0 < (η t).2) ∧
      (0 ≤ 1 - (η a).1 - (η a).2 → 0 ≤ 1 - (η t).1 - (η t).2) ∧
      (0 < 1 - (η a).1 - (η a).2 → 0 < 1 - (η t).1 - (η t).2)) := by
  let u : ℝ → ℝ := fun t ↦ (η t).1
  let v : ℝ → ℝ := fun t ↦ (η t).2
  let w : ℝ → ℝ := fun t ↦ 1 - (η t).1 - (η t).2
  let g1 : ℝ → ℝ := fun t ↦ c * (-v t + w t + u t * v t * w t)
  let g2 : ℝ → ℝ := fun t ↦ c * (u t - w t)
  let g3 : ℝ → ℝ := fun t ↦ -c * (u t - v t + u t ^ 2 * v t)
  have hu_c : ContinuousOn u (Icc a b) := continuous_fst.comp_continuousOn hη_cont
  have hv_c : ContinuousOn v (Icc a b) := continuous_snd.comp_continuousOn hη_cont
  have hw_c : ContinuousOn w (Icc a b) := (continuousOn_const.sub hu_c).sub hv_c
  have hg1_c : ContinuousOn g1 (Icc a b) :=
    continuousOn_const.mul ((hv_c.neg.add hw_c).add ((hu_c.mul hv_c).mul hw_c))
  have hg2_c : ContinuousOn g2 (Icc a b) := continuousOn_const.mul (hu_c.sub hw_c)
  have hg3_c : ContinuousOn g3 (Icc a b) :=
    continuousOn_const.mul ((hu_c.sub hv_c).add ((hu_c.pow 2).mul hv_c))
  have hu_d : ∀ t ∈ Ioo a b, HasDerivAt u (u t * g1 t) t := fun t ht ↦ by
    have h1 : HasDerivAt u (c • miV (η t)).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hη_deriv t ht)
    refine h1.congr_deriv ?_
    simp only [u, v, w, g1, miV, Prod.smul_fst, smul_eq_mul]; ring
  have hv_d : ∀ t ∈ Ioo a b, HasDerivAt v (v t * g2 t) t := fun t ht ↦ by
    have h2 : HasDerivAt v (c • miV (η t)).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hη_deriv t ht)
    refine h2.congr_deriv ?_
    simp only [u, v, w, g2, miV, Prod.smul_snd, smul_eq_mul]; ring
  have hw_d : ∀ t ∈ Ioo a b, HasDerivAt w (w t * g3 t) t := fun t ht ↦ by
    have h1 : HasDerivAt u (c • miV (η t)).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hη_deriv t ht)
    have h2 : HasDerivAt v (c • miV (η t)).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hη_deriv t ht)
    have hd := ((hasDerivAt_const t (1 : ℝ)).sub h1).sub h2
    refine hd.congr_deriv ?_
    simp only [u, v, w, g3, miV, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have hu_eq := eq_mul_exp_integral_of_hasDerivAt_eq_mul hab hu_c hg1_c hu_d
  have hv_eq := eq_mul_exp_integral_of_hasDerivAt_eq_mul hab hv_c hg2_c hv_d
  have hw_eq := eq_mul_exp_integral_of_hasDerivAt_eq_mul hab hw_c hg3_c hw_d
  intro t ht
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_, fun h0 ↦ ?_, fun h0 ↦ ?_, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · change 0 ≤ u t; rw [hu_eq t ht]; exact mul_nonneg h0 (Real.exp_pos _).le
  · change 0 < u t; rw [hu_eq t ht]; exact mul_pos h0 (Real.exp_pos _)
  · change 0 ≤ v t; rw [hv_eq t ht]; exact mul_nonneg h0 (Real.exp_pos _).le
  · change 0 < v t; rw [hv_eq t ht]; exact mul_pos h0 (Real.exp_pos _)
  · change 0 ≤ w t; rw [hw_eq t ht]; exact mul_nonneg h0 (Real.exp_pos _).le
  · change 0 < w t; rw [hw_eq t ht]; exact mul_pos h0 (Real.exp_pos _)

private lemma isDomainCompactTrapping_miV (c : ℝ) :
    _root_.ODE.IsDomainCompactTrapping (fun p ↦ c • miV p) miBall miClosure := by
  refine ⟨isCompact_miClosure, miClosure_subset_miBall, fun y hy T hT γ hγ t ht ↦ ?_⟩
  have hres := miV_pos_and_nonneg_of_Icc (c := c) hT hγ.continuousOn
    (fun s hs ↦ hγ.hasDerivAt hs) t ht
  have h0 : γ 0 = y := hγ.apply_zero
  refine ⟨hres.1 (by rw [h0]; exact hy.1), hres.2.2.1 (by rw [h0]; exact hy.2.1), ?_⟩
  have hw := hres.2.2.2.2.1 (by rw [h0]; linarith [hy.2.2])
  linarith

private lemma exists_twoSided_miV :
    ∃ γ : ℝ → ℝ × ℝ,
      PaperLib.ODE.IsTwoSidedODESol miV Set.univ (0.4, 0.3) γ ∧
      (∀ t : ℝ, γ t ∈ miSimplex) ∧
      ∀ x : ℝ → Fin 3 → ℝ,
        IsGlobalForwardTrajectory miDrift miX0 x →
        ∀ t ≥ 0, (x t 0, x t 1) = γ t := by
  have hopen : IsOpen miBall := Metric.isOpen_ball
  have hz0 : (0.4, 0.3) ∈ miClosure := by
    simp only [miClosure, Set.mem_ofPred_eq]; norm_num
  have htrap_pos := isDomainCompactTrapping_miV 1
  have htrap_neg := isDomainCompactTrapping_miV (-1)
  have hlip_pos : LocallyLipschitzOn miBall (fun p ↦ (1 : ℝ) • miV p) := by
    simpa using locallyLipschitzOn_miV miBall
  have hlip_neg : LocallyLipschitzOn miBall (fun p ↦ (-1 : ℝ) • miV p) := by
    have hcd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (-1 : ℝ) • miV p) :=
      (contDiff_const (c := (-1 : ℝ))).smul contDiff_miV
    intro x _
    obtain ⟨L, t, ht, hLt⟩ := (hcd.contDiffAt (x := x)).exists_lipschitzOnWith
    exact ⟨L, t, nhdsWithin_le_nhds ht, hLt⟩
  obtain ⟨γp, hγp_sol, hγp_cl, hγp_uniq⟩ :=
    htrap_pos.existsUnique_globalForwardODESol hopen hlip_pos hz0
  obtain ⟨γm, hγm_sol, hγm_cl, _⟩ :=
    htrap_neg.existsUnique_globalForwardODESol hopen hlip_neg hz0
  let γ : ℝ → ℝ × ℝ := fun t ↦ if 0 ≤ t then γp t else γm (-t)
  have hγ_0 : γ 0 = (0.4, 0.3) := by simp [γ, hγp_sol.apply_zero]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (miV (γ t)) t := by
    intro t
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · have hev : γ =ᶠ[𝓝 t] fun s ↦ γm (-s) := by
        filter_upwards [Iio_mem_nhds ht_neg] with s hs
        simp [γ, not_le.mpr hs]
      have hd := (hγm_sol.hasDerivAt (neg_pos.mpr ht_neg)).scomp t (hasDerivAt_neg t)
      have hd' : HasDerivAt (fun s ↦ γm (-s)) (miV (γm (-t))) t :=
        hd.congr_deriv (by simp)
      exact (hd'.congr_of_eventuallyEq hev).congr_deriv (by simp [γ, not_le.mpr ht_neg])
    · have hd_pos : HasDerivWithinAt γ (miV (γ 0)) (Ici 0) 0 := by
        have h1 : HasDerivWithinAt γp ((1 : ℝ) • miV (γp 0)) (Ici 0) 0 :=
          hγp_sol.2.2 0 le_rfl
        rw [one_smul] at h1
        have hγp0 : γ 0 = γp 0 := by simp [γ]
        rw [hγp0]
        refine h1.congr (fun s hs ↦ ?_) hγp0
        dsimp only [γ]
        split_ifs with h
        · rfl
        · exact absurd (Set.mem_Ici.mp hs) h
      have hd_neg : HasDerivWithinAt γ (miV (γ 0)) (Iic 0) 0 := by
        have h1 : HasDerivWithinAt γm ((-1 : ℝ) • miV (γm 0)) (Ici 0) ((-id : ℝ → ℝ) 0) := by
          simpa using hγm_sol.2.2 0 le_rfl
        have hcomp : HasDerivWithinAt (fun s ↦ γm (-s)) ((-1 : ℝ) • ((-1 : ℝ) • miV (γm 0)))
            (Iic 0) 0 :=
          h1.scomp (0 : ℝ) (hasDerivWithinAt_id (0 : ℝ) (Iic 0)).neg
            (fun s hs ↦ Set.mem_Ici.mpr (neg_nonneg.mpr (Set.mem_Iic.mp hs)))
        have hsimp : (-1 : ℝ) • ((-1 : ℝ) • miV (γm 0)) = miV (γ 0) := by
          simp [γ, hγm_sol.apply_zero, hγp_sol.apply_zero]
        rw [hsimp] at hcomp
        refine hcomp.congr (fun s hs ↦ ?_) (by simp [γ, hγm_sol.apply_zero, hγp_sol.apply_zero])
        rcases eq_or_lt_of_le (Set.mem_Iic.mp hs) with rfl | hs_lt
        · simp [γ, hγm_sol.apply_zero, hγp_sol.apply_zero]
        · simp [γ, not_le.mpr hs_lt]
      simpa using hd_neg.union hd_pos
    · have hev : γ =ᶠ[𝓝 t] γp := by
        filter_upwards [Ioi_mem_nhds ht_pos] with s hs
        simp [γ, (mem_Ioi.mp hs).le]
      have h1 := hγp_sol.hasDerivAt ht_pos
      rw [one_smul] at h1
      exact (h1.congr_of_eventuallyEq hev).congr_deriv (by simp [γ, ht_pos.le])
  have hγ_two : PaperLib.ODE.IsTwoSidedODESol miV Set.univ (0.4, 0.3) γ :=
    ⟨hγ_0, fun _ ↦ trivial, hγ_deriv⟩
  have hγ_simplex : ∀ t : ℝ, γ t ∈ miSimplex := by
    intro t
    rcases le_or_gt 0 t with ht | ht
    · have hres := miV_pos_and_nonneg_of_Icc (c := 1) ht
        (hγp_sol.continuousOn.mono Icc_subset_Ici_self)
        (fun s hs ↦ by simpa using hγp_sol.hasDerivAt hs.1) t (right_mem_Icc.mpr ht)
      have h0 := hγp_sol.apply_zero
      have hp1 : 0 < (γp t).1 := hres.2.1 (by rw [h0]; norm_num)
      have hp2 : 0 < (γp t).2 := hres.2.2.2.1 (by rw [h0]; norm_num)
      have hp3 : 0 < 1 - (γp t).1 - (γp t).2 := hres.2.2.2.2.2 (by rw [h0]; norm_num)
      simpa [γ, ht, miSimplex] using ⟨hp1, hp2, by linarith⟩
    · have hpos_neg : 0 ≤ -t := (neg_pos.mpr ht).le
      have hres := miV_pos_and_nonneg_of_Icc (c := -1) hpos_neg
        (hγm_sol.continuousOn.mono Icc_subset_Ici_self)
        (fun s hs ↦ by simpa using hγm_sol.hasDerivAt hs.1) (-t) (right_mem_Icc.mpr hpos_neg)
      have h0 := hγm_sol.apply_zero
      have hp1 : 0 < (γm (-t)).1 := hres.2.1 (by rw [h0]; norm_num)
      have hp2 : 0 < (γm (-t)).2 := hres.2.2.2.1 (by rw [h0]; norm_num)
      have hp3 : 0 < 1 - (γm (-t)).1 - (γm (-t)).2 := hres.2.2.2.2.2 (by rw [h0]; norm_num)
      simpa [γ, not_le.mpr ht, miSimplex] using ⟨hp1, hp2, by linarith⟩
  refine ⟨γ, hγ_two, hγ_simplex, fun x hx t ht ↦ ?_⟩
  let q : ℝ → ℝ × ℝ := fun s ↦ (x s 0, x s 1)
  have hq_sum : ∀ s ≥ 0, x s 0 + x s 1 + x s 2 = 1 := by
    intro s hs
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rw [hx.1]; simp [miX0]; norm_num
    · let sumf : ℝ → ℝ := fun r ↦ x r 0 + x r 1 + x r 2
      have hsum_c : ContinuousOn sumf (Icc 0 s) :=
        ((continuous_apply 0).comp_continuousOn (hx.2.continuousOn.mono Icc_subset_Ici_self)).add
          ((continuous_apply 1).comp_continuousOn
            (hx.2.continuousOn.mono Icc_subset_Ici_self)) |>.add
          ((continuous_apply 2).comp_continuousOn (hx.2.continuousOn.mono Icc_subset_Ici_self))
      have hsum_d : ∀ r ∈ Ioo 0 s, HasDerivAt sumf 0 r := fun r hr ↦ by
        have hd := hx.hasDerivAt hr.1
        have h0 : HasDerivAt (fun u ↦ x u 0) (miDrift (x r) 0) r := by
          simpa [Function.comp_def] using (HasFDerivAt.comp r
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt
            hd).hasDerivAt
        have h1 : HasDerivAt (fun u ↦ x u 1) (miDrift (x r) 1) r := by
          simpa [Function.comp_def] using (HasFDerivAt.comp r
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt
            hd).hasDerivAt
        have h2 : HasDerivAt (fun u ↦ x u 2) (miDrift (x r) 2) r := by
          simpa [Function.comp_def] using (HasFDerivAt.comp r
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt
            hd).hasDerivAt
        convert (h0.add h1).add h2 using 1
        dsimp [miDrift]; ring
      have hmono : MonotoneOn sumf (Icc 0 s) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s) hsum_c
          (fun r hr ↦ (hsum_d r (by simpa [interior_Icc] using hr)).hasDerivWithinAt)
          (fun _ _ ↦ le_rfl)
      have hanti : AntitoneOn sumf (Icc 0 s) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 s) hsum_c
          (fun r hr ↦ (hsum_d r (by simpa [interior_Icc] using hr)).hasDerivWithinAt)
          (fun _ _ ↦ le_rfl)
      have heq := le_antisymm (hanti (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs)
        (hmono (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs)
      have hsum0 : sumf 0 = 1 := by simp [sumf, hx.1, miX0]; norm_num
      exact heq.trans hsum0
  have hq_nonneg : ∀ s ≥ 0, q s ∈ miClosure := by
    intro s hs
    have hq_deriv_Icc : ∀ r ∈ Ioo 0 s, HasDerivAt q ((1 : ℝ) • miV (q r)) r := by
      intro r hr
      have hd := hx.hasDerivAt hr.1
      have h0 : HasDerivAt (fun u ↦ x u 0) (miDrift (x r) 0) r := by
        simpa [Function.comp_def] using (HasFDerivAt.comp r
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt
          hd).hasDerivAt
      have h1 : HasDerivAt (fun u ↦ x u 1) (miDrift (x r) 1) r := by
        simpa [Function.comp_def] using (HasFDerivAt.comp r
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt
          hd).hasDerivAt
      have hs2 : x r 2 = 1 - x r 0 - x r 1 := by linarith [hq_sum r hr.1.le]
      convert h0.prodMk h1 using 1
      simp only [one_smul, miV, miDrift, q, hs2]
      refine Prod.ext (by simp only [Matrix.cons_val_zero])
        (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero])
    have hq_c : ContinuousOn q (Icc 0 s) :=
      ((continuous_apply 0).comp_continuousOn
        (hx.2.continuousOn.mono Icc_subset_Ici_self)).prodMk
        ((continuous_apply 1).comp_continuousOn (hx.2.continuousOn.mono Icc_subset_Ici_self))
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp only [q, hx.1, miX0, miClosure, Set.mem_ofPred_eq]; norm_num
    · have hres := miV_pos_and_nonneg_of_Icc (c := (1 : ℝ)) hs hq_c hq_deriv_Icc s
        (right_mem_Icc.mpr hs)
      have hq0 : q 0 = (0.4, 0.3) := by simp [q, hx.1, miX0]
      refine ⟨hres.1 (by rw [hq0]; norm_num), hres.2.2.1 (by rw [hq0]; norm_num), ?_⟩
      linarith [hres.2.2.2.2.1 (by rw [hq0]; norm_num)]
  have hq_sol : _root_.ODE.IsGlobalForwardODESol (fun p ↦ (1 : ℝ) • miV p) miBall (0.4, 0.3) q := by
    refine ⟨by simp [q, hx.1, miX0], fun s hs ↦ miClosure_subset_miBall (hq_nonneg s hs),
      fun s hs ↦ ?_⟩
    have hd := hx.2 s hs
    have h0 : HasDerivWithinAt (fun u ↦ x u 0) (miDrift (x s) 0) (Ici 0) s := by
      simpa [Function.comp_def] using
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt
          (x := x s)).comp_hasDerivWithinAt s hd
    have h1 : HasDerivWithinAt (fun u ↦ x u 1) (miDrift (x s) 1) (Ici 0) s := by
      simpa [Function.comp_def] using
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt
          (x := x s)).comp_hasDerivWithinAt s hd
    have hs2 : x s 2 = 1 - x s 0 - x s 1 := by linarith [hq_sum s hs]
    convert h0.prodMk h1 using 1
    simp only [one_smul, miV, miDrift, q, hs2]
    refine Prod.ext (by simp only [Matrix.cons_val_zero])
      (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero])
  have heq := hγp_uniq q hq_sol ht
  simpa [γ, ht] using heq

private lemma miZStar_not_mem_omegaLimitSet {γ : ℝ → ℝ × ℝ}
    (hγ : PaperLib.ODE.IsTwoSidedODESol miV Set.univ (0.4, 0.3) γ) :
    ∃ x_star : ℝ, 0.31 < x_star ∧ x_star < 0.33 ∧
      2 * x_star ^ 3 - x_star ^ 2 - 3 * x_star + 1 = 0 ∧
      (x_star, 1 - 2 * x_star) ∉ _root_.ODE.omegaLimitSet γ := by
  let p : ℝ → ℝ := fun t ↦ 2 * t ^ 3 - t ^ 2 - 3 * t + 1
  have hp_cont : Continuous p := by unfold p; continuity
  have hp_lo : 0 < p 0.31 := by dsimp [p]; norm_num
  have hp_hi : p 0.33 < 0 := by dsimp [p]; norm_num
  obtain ⟨x_star, hx_icc, hx_root⟩ :=
    intermediate_value_Icc' (by norm_num) hp_cont.continuousOn ⟨hp_hi.le, hp_lo.le⟩
  have hx_lo : 0.31 < x_star := lt_of_le_of_ne hx_icc.1 (by rintro rfl; linarith)
  have hx_hi : x_star < 0.33 := lt_of_le_of_ne hx_icc.2 (by rintro rfl; linarith)
  let y_star : ℝ := 1 - 2 * x_star
  let z_star : ℝ × ℝ := (x_star, y_star)
  have hy_pos : 0 < y_star := by dsimp [y_star]; linarith
  have hf0 : miV z_star = 0 := by
    ext
    · simp only [miV, z_star, y_star, Prod.fst_zero]
      linear_combination -x_star * hx_root
    · simp only [miV, z_star, y_star, Prod.snd_zero]; ring
  let a : ℝ := 1 - 2 * x_star - 2 * y_star + 2 * x_star * y_star -
    3 * x_star ^ 2 * y_star - 2 * x_star * y_star ^ 2
  let b : ℝ := -2 * x_star + x_star ^ 2 - x_star ^ 3 - 2 * x_star ^ 2 * y_star
  let c : ℝ := 2 * y_star
  let d : ℝ := 2 * x_star + 2 * y_star - 1
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, d]
  have hf' : HasFDerivAt miV (_root_.ODE.prodMatrixCLM M) z_star := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z_star :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z_star :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hs : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 - q.1 - q.2)
        (-(ContinuousLinearMap.fst ℝ ℝ ℝ) - ContinuousLinearMap.snd ℝ ℝ ℝ) z_star := by
      convert ((hasFDerivAt_const (1 : ℝ) z_star).sub h1).sub h2 using 1
      ext <;> simp [sub_eq_add_neg]
    have hd1 := ((h1.neg.mul h2).add (h1.mul hs)).add (((h1.pow 2).mul h2).mul hs)
    have hd2 := (h1.mul h2).sub (h2.mul hs)
    have hpair := hd1.prodMk hd2
    let f1 : (ℝ × ℝ) → ℝ := fun q ↦ q.1
    let f2 : (ℝ × ℝ) → ℝ := fun q ↦ q.2
    let fs : (ℝ × ℝ) → ℝ := fun q ↦ 1 - q.1 - q.2
    have hfn : miV = fun x : ℝ × ℝ ↦
        ((((-f1 * f2) + f1 * fs) + ((fun q : ℝ × ℝ ↦ q.1 ^ 2) * f2) * fs) x,
          (f1 * f2 - f2 * fs) x) := by
      ext ⟨u, v⟩ <;> simp [miV, f1, f2, fs]
    rw [hfn]
    have hM00 : M 0 0 = a := rfl
    have hM01 : M 0 1 = b := rfl
    have hM10 : M 1 0 = c := rfl
    have hM11 : M 1 1 = d := rfl
    refine hpair.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ Prod.ext ?_ ?_
    · simp only [_root_.ODE.prodMatrixCLM_apply, hM00, hM01, ContinuousLinearMap.prod_apply,
        add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, Pi.mul_apply, Pi.neg_apply, z_star, a, b]
      ring
    · simp only [_root_.ODE.prodMatrixCLM_apply, hM10, hM11, ContinuousLinearMap.prod_apply,
        add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, z_star, c, d]
      ring
  have htr_neg : (-M).trace < 0 := by
    have htr : (-M).trace = -(a + d) := by simp [M, Matrix.trace]; ring
    have had : a + d = x_star ^ 2 * (1 - 2 * x_star) := by dsimp [a, d, y_star]; ring
    rw [htr, had]
    have hmul : 0 < x_star ^ 2 * (1 - 2 * x_star) := mul_pos (pow_pos (by linarith) 2) hy_pos
    linarith
  have hdet_pos : 0 < (-M).det := by
    have hdet : (-M).det = a * d - b * c := by simp [M, Matrix.det_fin_two]
    have h1 : a * d - b * c - (1 - 2 * x_star) * (3 - 6 * x_star - x_star ^ 2) =
        -4 * (1 - 2 * x_star) * (2 * x_star ^ 3 - x_star ^ 2 - 3 * x_star + 1) := by
      dsimp [a, b, c, d, y_star]; ring
    have hdet_eq : a * d - b * c = (1 - 2 * x_star) * (3 - 6 * x_star - x_star ^ 2) := by
      linear_combination h1 + (-4 * (1 - 2 * x_star)) * hx_root
    rw [hdet, hdet_eq]
    have hpos2 : 0 < 3 - 6 * x_star - x_star ^ 2 := by nlinarith
    exact mul_pos hy_pos hpos2
  have hγ0_ne : γ 0 ≠ z_star := by
    intro heq
    have h1 := congrArg Prod.fst heq
    rw [hγ.apply_zero] at h1
    dsimp [z_star] at h1
    linarith
  have hγ0 : PaperLib.ODE.IsTwoSidedODESol miV Set.univ (γ 0) γ := by
    rwa [hγ.apply_zero]
  exact ⟨x_star, hx_lo, hx_hi, hx_root,
    PaperLib.ODE.not_mem_omegaLimitSet_of_hasFDerivAt_neg_hurwitz hf0 hf' htr_neg hdet_pos
      hγ0.to_isGlobalForwardODESol hγ0_ne⟩

private lemma miV_no_periodicOrbit :
    ¬ ∃ (η : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic η T ∧
      (¬ ∃ c, ∀ t, η t = c) ∧ (∀ t, η t ∈ miSimplex) ∧ ∀ t, HasDerivAt η (miV (η t)) t := by
  let ρ : ℝ × ℝ → ℝ := fun p ↦ (p.1 * p.2 * (1 - p.1 - p.2))⁻¹
  have hρ_cd : ContDiffOn ℝ 1 ρ miSimplex := by
    have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1) := contDiff_fst
    have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.2) := contDiff_snd
    have hs : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ 1 - p.1 - p.2) := (contDiff_const.sub h1).sub h2
    refine ContDiffOn.inv ((h1.mul h2).mul hs).contDiffOn fun p hp ↦ ?_
    have h3 : 0 < 1 - p.1 - p.2 := by linarith [hp.2.2]
    exact mul_ne_zero (mul_ne_zero hp.1.ne' hp.2.1.ne') h3.ne'
  refine PaperLib.Dynamics.PlanarODE.bendixson_dulac_no_periodicOrbit_prod_of_pos
    isOpen_miSimplex convex_miSimplex contDiff_miV.contDiffOn hρ_cd fun p hp ↦ ?_
  have hp1 : p.1 ≠ 0 := hp.1.ne'
  have hp2 : p.2 ≠ 0 := hp.2.1.ne'
  have hps : 1 - p.1 - p.2 ≠ 0 := by linarith [hp.2.2]
  have hev1 : (fun q : ℝ × ℝ ↦ (ρ q • miV q).1) =ᶠ[𝓝 p]
      fun q : ℝ × ℝ ↦ -(1 - q.1 - q.2)⁻¹ + q.2⁻¹ + q.1 := by
    filter_upwards [isOpen_miSimplex.mem_nhds hp] with q hq
    simp only [ρ, miV, Prod.smul_fst, smul_eq_mul]
    field_simp [hq.1.ne', hq.2.1.ne', show 1 - q.1 - q.2 ≠ 0 by linarith [hq.2.2]]
  have hev2 : (fun q : ℝ × ℝ ↦ (ρ q • miV q).2) =ᶠ[𝓝 p]
      fun q : ℝ × ℝ ↦ (1 - q.1 - q.2)⁻¹ - q.1⁻¹ := by
    filter_upwards [isOpen_miSimplex.mem_nhds hp] with q hq
    simp only [ρ, miV, Prod.smul_snd, smul_eq_mul]
    field_simp [hq.1.ne', hq.2.1.ne', show 1 - q.1 - q.2 ≠ 0 by linarith [hq.2.2]]
  have hd1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hd2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hds : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 - q.1 - q.2)
      (-(ContinuousLinearMap.fst ℝ ℝ ℝ) - ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    convert ((hasFDerivAt_const (1 : ℝ) p).sub hd1).sub hd2 using 1
    ext <;> simp [sub_eq_add_neg]
  have hf1 := (((hasDerivAt_inv hps).comp_hasFDerivAt p hds).neg.add
    ((hasDerivAt_inv hp2).comp_hasFDerivAt p hd2) |>.add hd1).congr_of_eventuallyEq hev1
  have hf2 := (((hasDerivAt_inv hps).comp_hasFDerivAt p hds).sub
    ((hasDerivAt_inv hp1).comp_hasFDerivAt p hd1)).congr_of_eventuallyEq hev2
  rw [hf1.fderiv, hf2.fderiv]
  simp only [add_apply, sub_apply, neg_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring_nf
  exact zero_lt_one

private lemma injective_twoSided_miV {γ : ℝ → ℝ × ℝ}
    (hγ : PaperLib.ODE.IsTwoSidedODESol miV Set.univ (0.4, 0.3) γ)
    (hγ_mem : ∀ t : ℝ, γ t ∈ miSimplex) :
    Function.Injective γ := by
  rcases PaperLib.ODE.injective_or_periodic_of_isTwoSidedODESol
      (locallyLipschitzOn_miV Set.univ) hγ with hinj | ⟨T, hT, hper⟩
  · exact hinj
  · exfalso
    have hnonconst : ¬ ∃ c : ℝ × ℝ, ∀ t, γ t = c := by
      rintro ⟨c, hc⟩
      have hderiv0 : HasDerivAt γ 0 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq
          (Eventually.of_forall hc)
      have hV0 := (hγ.hasDerivAt 0).unique hderiv0
      rw [hγ.apply_zero] at hV0
      have h2 := congrArg Prod.snd hV0
      simp [miV] at h2
      norm_num at h2
    exact miV_no_periodicOrbit ⟨γ, T, hT, hper, hnonconst, hγ_mem, fun t ↦ hγ.hasDerivAt t⟩

/-! ### Section 2: Exclusion of the Open Simplex from the Omega-Limit Set -/

private def miSimplexC : Set ℂ := {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1}

private lemma mem_miSimplexC_iff_prod {p : ℝ × ℝ} :
    _root_.ODE.prodComplexEquiv p ∈ miSimplexC ↔ p ∈ miSimplex := by
  simp [miSimplexC, miSimplex]

private lemma isOpen_miSimplexC : IsOpen miSimplexC :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))

private lemma convex_miSimplexC : Convex ℝ miSimplexC := by
  intro z hz w hw a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using hw
  · simp only [miSimplexC, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, zero_mul, sub_zero,
      add_zero] at hz hw ⊢
    refine ⟨by nlinarith [mul_pos ha_pos hz.1, mul_nonneg hb hw.1.le],
      by nlinarith [mul_pos ha_pos hz.2.1, mul_nonneg hb hw.2.1.le], ?_⟩
    have h1 := mul_lt_mul_of_pos_left hz.2.2 ha_pos
    have h2 := mul_le_mul_of_nonneg_left hw.2.2.le hb
    linarith

private lemma miV_eq_zero_iff_mem_miSimplex {x_star : ℝ}
    (hx_lo : 0.31 < x_star) (hx_hi : x_star < 0.33)
    (hpoly : 2 * x_star ^ 3 - x_star ^ 2 - 3 * x_star + 1 = 0)
    {p : ℝ × ℝ} (hp : p ∈ miSimplex) (hp0 : miV p = 0) :
    p = (x_star, 1 - 2 * x_star) := by
  have hp2_eq : p.1 * p.2 - p.2 * (1 - p.1 - p.2) = 0 := congrArg Prod.snd hp0
  have hy_eq : p.2 = 1 - 2 * p.1 := by
    have : p.2 * (2 * p.1 + p.2 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith [hp.2.1]
    · linarith
  have hp1_lt : p.1 < 1 / 2 := by linarith [hp.2.1]
  have hp1_eq : -p.1 * p.2 + p.1 * (1 - p.1 - p.2) + p.1 ^ 2 * p.2 * (1 - p.1 - p.2) = 0 :=
    congrArg Prod.fst hp0
  have hp1_poly : 2 * p.1 ^ 3 - p.1 ^ 2 - 3 * p.1 + 1 = 0 := by
    rw [hy_eq] at hp1_eq
    have hfac : -p.1 * (2 * p.1 ^ 3 - p.1 ^ 2 - 3 * p.1 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · linarith [hp.1]
    · exact h
  have hdiff :
      (p.1 - x_star) * (2 * (p.1 ^ 2 + p.1 * x_star + x_star ^ 2) - (p.1 + x_star) - 3) = 0 := by
    linear_combination hp1_poly - hpoly
  have hneg : 2 * (p.1 ^ 2 + p.1 * x_star + x_star ^ 2) - (p.1 + x_star) - 3 < 0 := by
    have h1 : p.1 ^ 2 < 1 / 4 := by nlinarith [hp.1, hp1_lt]
    have h2 : p.1 * x_star < 0.165 := by nlinarith [hp.1, hp1_lt, hx_lo, hx_hi]
    have h3 : x_star ^ 2 < 0.1089 := by nlinarith [hx_lo, hx_hi]
    linarith [hp.1]
  rcases mul_eq_zero.mp hdiff with h | h
  · ext
    · linarith
    · rw [hy_eq]; linarith
  · linarith

private noncomputable def miBX (z : ℂ) : ℝ := -(1 - z.re - z.im)⁻¹ + z.im⁻¹ + z.re
private noncomputable def miBY (z : ℂ) : ℝ := (1 - z.re - z.im)⁻¹ - z.re⁻¹

private lemma contDiffOn_miBX : ContDiffOn ℝ 1 miBX miSimplexC := by
  have hre : ContDiff ℝ 1 (fun z : ℂ ↦ z.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ 1 (fun z : ℂ ↦ z.im) := Complex.imCLM.contDiff
  have hs : ContDiff ℝ 1 (fun z : ℂ ↦ 1 - z.re - z.im) := (contDiff_const.sub hre).sub him
  have hs_inv : ContDiffOn ℝ 1 (fun z : ℂ ↦ (1 - z.re - z.im)⁻¹) miSimplexC :=
    hs.contDiffOn.inv fun z hz ↦ by linarith [hz.2.2]
  have him_inv : ContDiffOn ℝ 1 (fun z : ℂ ↦ z.im⁻¹) miSimplexC :=
    him.contDiffOn.inv fun z hz ↦ hz.2.1.ne'
  exact (hs_inv.neg.add him_inv).add hre.contDiffOn

private lemma contDiffOn_miBY : ContDiffOn ℝ 1 miBY miSimplexC := by
  have hre : ContDiff ℝ 1 (fun z : ℂ ↦ z.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ 1 (fun z : ℂ ↦ z.im) := Complex.imCLM.contDiff
  have hs : ContDiff ℝ 1 (fun z : ℂ ↦ 1 - z.re - z.im) := (contDiff_const.sub hre).sub him
  have hs_inv : ContDiffOn ℝ 1 (fun z : ℂ ↦ (1 - z.re - z.im)⁻¹) miSimplexC :=
    hs.contDiffOn.inv fun z hz ↦ by linarith [hz.2.2]
  have hre_inv : ContDiffOn ℝ 1 (fun z : ℂ ↦ z.re⁻¹) miSimplexC :=
    hre.contDiffOn.inv fun z hz ↦ hz.1.ne'
  exact hs_inv.sub hre_inv

private lemma div_miB_eq_one {z : ℂ} (hz : z ∈ miSimplexC) :
    fderiv ℝ miBX z 1 + fderiv ℝ miBY z Complex.I = 1 := by
  have hz1 : z.re ≠ 0 := hz.1.ne'
  have hz2 : z.im ≠ 0 := hz.2.1.ne'
  have hzs : 1 - z.re - z.im ≠ 0 := by linarith [hz.2.2]
  have hd_re : HasFDerivAt (fun w : ℂ ↦ w.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have hd_im : HasFDerivAt (fun w : ℂ ↦ w.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have hd_s : HasFDerivAt (fun w : ℂ ↦ 1 - w.re - w.im) (-Complex.reCLM - Complex.imCLM) z := by
    convert ((hasFDerivAt_const (1 : ℝ) z).sub hd_re).sub hd_im using 1
    ext u; simp [sub_eq_add_neg]
  have hdX : HasFDerivAt miBX
      (-(-((1 - z.re - z.im) ^ 2)⁻¹ • (-Complex.reCLM - Complex.imCLM)) +
        -(z.im ^ 2)⁻¹ • Complex.imCLM + Complex.reCLM) z :=
    ((hasDerivAt_inv hzs).comp_hasFDerivAt z hd_s).neg.add
      ((hasDerivAt_inv hz2).comp_hasFDerivAt z hd_im) |>.add hd_re
  have hdY : HasFDerivAt miBY
      (-((1 - z.re - z.im) ^ 2)⁻¹ • (-Complex.reCLM - Complex.imCLM) -
        -(z.re ^ 2)⁻¹ • Complex.reCLM) z :=
    ((hasDerivAt_inv hzs).comp_hasFDerivAt z hd_s).sub
      ((hasDerivAt_inv hz1).comp_hasFDerivAt z hd_re)
  rw [hdX.fderiv, hdY.fderiv]
  simp only [add_apply, sub_apply, neg_apply, smul_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul]
  ring

private lemma flux_miV_eq_zero {p : ℝ × ℝ} (hp : p ∈ miSimplex) :
    miBX (_root_.ODE.prodComplexEquiv p) * (miV p).2 -
      miBY (_root_.ODE.prodComplexEquiv p) * (miV p).1 = 0 := by
  have hp1 : p.1 ≠ 0 := hp.1.ne'
  have hp2 : p.2 ≠ 0 := hp.2.1.ne'
  have hps : 1 - p.1 - p.2 ≠ 0 := by linarith [hp.2.2]
  simp only [miBX, miBY, miV, _root_.ODE.prodComplexEquiv_apply]
  field_simp [hp1, hp2, hps]
  ring

private lemma mi_jordan_area_bound {γ : ℝ → ℝ × ℝ}
    (hγ_deriv : ∀ t : ℝ, HasDerivAt γ (miV (γ t)) t)
    (hinj : Function.Injective γ) (hγ_mem : ∀ t : ℝ, γ t ∈ miSimplex)
    {w n : ℝ × ℝ} (hn0 : n ≠ 0) {δ M_seg : ℝ}
    (_hM_nn : 0 ≤ M_seg)
    (hM_seg : ∀ z ∈ _root_.ODE.prodComplexEquiv '' Metric.closedBall w (δ * ‖n‖),
      |miBX z| ≤ M_seg ∧ |miBY z| ≤ M_seg)
    {t₁ t₂ s₁ s₂ : ℝ} (ht₁₂ : t₁ < t₂)
    (hs₁ : s₁ ∈ Icc (-δ) δ) (hs₂ : s₂ ∈ Icc (-δ) δ)
    (hγ₁ : γ t₁ = w + s₁ • n) (hγ₂ : γ t₂ = w + s₂ • n)
    (hmiss : ∀ t ∈ Ioo t₁ t₂, ∀ s ∈ Icc (-δ) δ, γ t ≠ w + s • n) :
    let seg : ℝ → ℝ × ℝ := fun u ↦ (1 - u) • γ t₂ + u • γ t₁
    let C : Set (ℝ × ℝ) := (γ '' Icc t₁ t₂) ∪ (seg '' Icc 0 1)
    let J : Set ℂ := _root_.ODE.prodComplexEquiv '' C
    0 < volume.real (TauCeti.filledHull J \ J) ∧
      volume.real (TauCeti.filledHull J \ J) ≤ |s₁ - s₂| * (M_seg * (|n.2| + |n.1|)) := by
  intro seg C J
  have hne : s₁ ≠ s₂ := fun h ↦ ht₁₂.ne (hinj (hγ₁.trans (by rw [h, ← hγ₂])))
  let Γ : ℝ → ℂ := fun t ↦
    if t ≤ 1 then _root_.ODE.prodComplexEquiv (γ (t₁ + t * (t₂ - t₁)))
    else _root_.ODE.prodComplexEquiv (seg (t - 1))
  have hseg_eq : ∀ u : ℝ, seg u = w + ((1 - u) * s₂ + u * s₁) • n := fun u ↦ by
    simp only [seg, hγ₁, hγ₂]; module
  have hseg_ball : ∀ u ∈ Icc (0 : ℝ) 1, seg u ∈ Metric.closedBall w (δ * ‖n‖) := fun u hu ↦ by
    rw [hseg_eq u, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs]
    have habs : |(1 - u) * s₂ + u * s₁| ≤ δ := abs_le.mpr
      ⟨by nlinarith [hs₁.1, hs₂.1, hu.1, hu.2], by nlinarith [hs₁.2, hs₂.2, hu.1, hu.2]⟩
    exact mul_le_mul_of_nonneg_right habs (norm_nonneg n)
  have hJ_eq : Γ '' uIcc 0 2 = J := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    ext z; constructor
    · rintro ⟨t, ht, rfl⟩
      rcases le_or_gt t 1 with ht1 | ht1
      · refine ⟨γ (t₁ + t * (t₂ - t₁)),
          Or.inl ⟨t₁ + t * (t₂ - t₁), ⟨?_, ?_⟩, rfl⟩, by simp [Γ, ht1]⟩
        · nlinarith [ht.1, ht₁₂]
        · nlinarith [ht1, ht₁₂]
      · refine ⟨seg (t - 1), Or.inr ⟨t - 1, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩, ?_⟩
        simp [Γ, not_le.mpr ht1]
    · rintro ⟨p, hp | hp, rfl⟩
      · rcases hp with ⟨r, hr, rfl⟩
        have hdiv : (r - t₁) / (t₂ - t₁) ∈ Icc (0 : ℝ) 1 := by
          refine ⟨div_nonneg (sub_nonneg.mpr hr.1) (sub_pos.mpr ht₁₂).le,
            (div_le_one (sub_pos.mpr ht₁₂)).mpr (by linarith [hr.2])⟩
        refine ⟨(r - t₁) / (t₂ - t₁), ⟨hdiv.1, hdiv.2.trans (by norm_num)⟩, ?_⟩
        simp only [Γ, hdiv.2, ↓reduceIte]
        have heq : t₁ + (r - t₁) / (t₂ - t₁) * (t₂ - t₁) = r := by
          field_simp [(sub_pos.mpr ht₁₂).ne']; ring
        rw [heq]
      · rcases hp with ⟨u, hu, rfl⟩
        rcases eq_or_lt_of_le hu.1 with rfl | hu0
        · refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
          simp [Γ, seg]
        · refine ⟨1 + u, ⟨by linarith, by linarith [hu.2]⟩, ?_⟩
          simp [Γ, not_le.mpr (by linarith : 1 < 1 + u)]
  have hclosed : Γ 0 = Γ 2 := by
    simp only [Γ, zero_le_one, ↓reduceIte, show ¬ (2 : ℝ) ≤ 1 by norm_num, zero_mul, add_zero]
    congr 1
    simp only [seg, show (2 : ℝ) - 1 = 1 by norm_num, sub_self, zero_smul, one_smul, zero_add]
  have hinj_seg : Function.Injective seg := fun u₁ u₂ h ↦ by
    have hsub : ((u₁ - u₂) * (s₁ - s₂)) • n = 0 := by
      have : seg u₁ - seg u₂ = 0 := sub_eq_zero.mpr h
      rw [hseg_eq u₁, hseg_eq u₂] at this
      convert this using 1; module
    rcases smul_eq_zero.mp hsub with h0 | h0
    · rcases mul_eq_zero.mp h0 with h1 | h1
      · linarith
      · exact absurd (sub_eq_zero.mp h1) hne
    · exact absurd h0 hn0
  have hinj_Γ : InjOn Γ (Ico 0 2) := by
    intro a ha b hb hab
    rcases le_or_gt a 1 with ha1 | ha1 <;> rcases le_or_gt b 1 with hb1 | hb1
    · have heq := _root_.ODE.prodComplexEquiv.injective (by simpa [Γ, ha1, hb1] using hab)
      have heq_t := hinj heq
      exact mul_right_cancel₀ (sub_pos.mpr ht₁₂).ne' (add_left_cancel heq_t)
    · have h_eq : γ (t₁ + a * (t₂ - t₁)) = seg (b - 1) :=
        _root_.ODE.prodComplexEquiv.injective (by simpa [Γ, ha1, not_le.mpr hb1] using hab)
      rcases eq_or_lt_of_le ha.1 with rfl | ha0
      · have hseg1 : seg 1 = seg (b - 1) := by simpa [seg] using h_eq
        have := hinj_seg hseg1; linarith [hb.2]
      · rcases eq_or_lt_of_le ha1 with rfl | ha1_lt
        · have hseg0 : seg 0 = seg (b - 1) := by simpa [seg] using h_eq
          have := hinj_seg hseg0; linarith
        · exfalso
          have hmem : t₁ + a * (t₂ - t₁) ∈ Ioo t₁ t₂ :=
            ⟨by nlinarith [ht₁₂], by nlinarith [ht₁₂]⟩
          apply hmiss _ hmem ((1 - (b - 1)) * s₂ + (b - 1) * s₁)
            ⟨by nlinarith [hs₁.1, hs₂.1, hb1, hb.2], by nlinarith [hs₁.2, hs₂.2, hb1, hb.2]⟩
          rw [h_eq, hseg_eq]
    · have h_eq : γ (t₁ + b * (t₂ - t₁)) = seg (a - 1) :=
        _root_.ODE.prodComplexEquiv.injective (by simpa [Γ, hb1, not_le.mpr ha1] using hab.symm)
      rcases eq_or_lt_of_le hb.1 with rfl | hb0
      · have hseg1 : seg 1 = seg (a - 1) := by simpa [seg] using h_eq
        have := hinj_seg hseg1; linarith [ha.2]
      · rcases eq_or_lt_of_le hb1 with rfl | hb1_lt
        · have hseg0 : seg 0 = seg (a - 1) := by simpa [seg] using h_eq
          have := hinj_seg hseg0; linarith
        · exfalso
          have hmem : t₁ + b * (t₂ - t₁) ∈ Ioo t₁ t₂ :=
            ⟨by nlinarith [ht₁₂], by nlinarith [ht₁₂]⟩
          apply hmiss _ hmem ((1 - (a - 1)) * s₂ + (a - 1) * s₁)
            ⟨by nlinarith [hs₁.1, hs₂.1, ha1, ha.2], by nlinarith [hs₁.2, hs₂.2, ha1, ha.2]⟩
          rw [h_eq, hseg_eq]
    · have heq := _root_.ODE.prodComplexEquiv.injective
        (by simpa [Γ, not_le.mpr ha1, not_le.mpr hb1] using hab)
      linarith [hinj_seg heq]
  have hderiv_phi1 : ∀ t : ℝ, HasDerivAt
      (fun s ↦ _root_.ODE.prodComplexEquiv (γ (t₁ + s * (t₂ - t₁))))
      ((t₂ - t₁) • _root_.ODE.prodComplexEquiv (miV (γ (t₁ + t * (t₂ - t₁))))) t := fun t ↦ by
    have ht_d : HasDerivAt (fun s : ℝ ↦ t₁ + s * (t₂ - t₁)) (t₂ - t₁) t := by
      simpa using ((hasDerivAt_id t).mul_const (t₂ - t₁)).const_add t₁
    have hγ_d := (hγ_deriv (t₁ + t * (t₂ - t₁))).scomp t ht_d
    have hmap := _root_.ODE.prodComplexEquiv.hasFDerivAt.comp_hasDerivAt t hγ_d
    exact hmap.congr_deriv (by simp [map_smul])
  have hderiv_phi2 : ∀ t : ℝ, HasDerivAt
      (fun s ↦ _root_.ODE.prodComplexEquiv (seg (s - 1)))
      ((s₁ - s₂) • _root_.ODE.prodComplexEquiv n) t := fun t ↦ by
    have hlin : (fun s ↦ _root_.ODE.prodComplexEquiv (seg (s - 1))) =
        fun s : ℝ ↦ _root_.ODE.prodComplexEquiv (γ t₂) +
          (s - 1) • ((s₁ - s₂) • _root_.ODE.prodComplexEquiv n) := by
      ext s
      have h1 : seg (s - 1) = γ t₂ + (s - 1) • ((s₁ - s₂) • n) := by
        rw [hseg_eq, hγ₂]; module
      rw [h1, map_add, map_smul, map_smul]
    rw [hlin]
    have hd := ((hasDerivAt_id t).sub_const 1).smul_const
      ((s₁ - s₂) • _root_.ODE.prodComplexEquiv n)
    simpa using hd.const_add (_root_.ODE.prodComplexEquiv (γ t₂))
  have hAC : AbsolutelyContinuousOnInterval Γ 0 2 := by
    have hV_cont : Continuous miV := contDiff_miV.continuous
    obtain ⟨M_V, hM_V⟩ := (isCompact_miClosure.image hV_cont).isBounded.subset_closedBall 0
    set C_V := max (‖(0 : ℝ × ℝ)‖ + M_V) 0
    have hC_V : 0 ≤ C_V := le_max_right _ _
    have hV_le : ∀ p ∈ miSimplex, ‖miV p‖ ≤ C_V := fun p hp ↦ by
      have hp_cl : p ∈ miClosure := ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
      have := mem_closedBall_zero_iff.mp (hM_V ⟨p, hp_cl, rfl⟩)
      exact this.trans (by linarith [le_max_left (‖(0 : ℝ × ℝ)‖ + M_V) 0, norm_zero (E := ℝ × ℝ)])
    let E_norm := ‖(_root_.ODE.prodComplexEquiv : (ℝ × ℝ) →L[ℝ] ℂ)‖
    let K₁ : ℝ≥0 := ⟨(t₂ - t₁) * E_norm * C_V, by positivity⟩
    let K₂ : ℝ≥0 := ⟨‖(s₁ - s₂) • _root_.ODE.prodComplexEquiv n‖, norm_nonneg _⟩
    have hlip1 : LipschitzOnWith K₁ Γ (Icc 0 1) := by
      refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc 0 1)
        (f' := fun t ↦ (t₂ - t₁) • _root_.ODE.prodComplexEquiv (miV (γ (t₁ + t * (t₂ - t₁)))))
        (fun t ht ↦ ((hderiv_phi1 t).hasDerivWithinAt).congr (fun s hs ↦ by simp [Γ, hs.2])
          (by simp [Γ, ht.2]))
        fun t _ ↦ ?_
      change ‖(t₂ - t₁) • _root_.ODE.prodComplexEquiv (miV (γ (t₁ + t * (t₂ - t₁))))‖ ≤
        (t₂ - t₁) * E_norm * C_V
      rw [norm_smul, Real.norm_of_nonneg (sub_pos.mpr ht₁₂).le, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sub_pos.mpr ht₁₂).le
      exact ((_root_.ODE.prodComplexEquiv : (ℝ × ℝ) →L[ℝ] ℂ).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hV_le _ (hγ_mem _)) (norm_nonneg _))
    have hlip2 : LipschitzOnWith K₂ Γ (Icc 1 2) := by
      refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc 1 2)
        (f' := fun _ ↦ (s₁ - s₂) • _root_.ODE.prodComplexEquiv n)
        (fun t ht ↦ ((hderiv_phi2 t).hasDerivWithinAt).congr (fun s hs ↦ by
          rcases eq_or_lt_of_le hs.1 with rfl | hs1
          · simp [Γ, seg]
          · simp [Γ, not_le.mpr hs1]) (by
          rcases eq_or_lt_of_le ht.1 with h_eq | ht1
          · simp [Γ, seg, ← h_eq]
          · simp [Γ, not_le.mpr ht1]))
        fun _ _ ↦ le_rfl
    have hlip_all : LipschitzOnWith (K₁ + K₂) Γ (Icc 0 2) := by
      intro x hx y hy
      wlog hxy : x ≤ y generalizing x y
      · rw [edist_comm, edist_comm x y]; exact this hy hx (le_of_not_ge hxy)
      rcases le_or_gt y 1 with hy1 | hy1
      · exact (hlip1 ⟨hx.1, hxy.trans hy1⟩ ⟨hy.1, hy1⟩).trans
          (mul_le_mul_of_nonneg_right (mod_cast (le_self_add : K₁ ≤ K₁ + K₂)) (by simp))
      · rcases le_or_gt 1 x with hx1 | hx1
        · exact (hlip2 ⟨hx1, hx.2⟩ ⟨hx1.trans hxy, hy.2⟩).trans
            (mul_le_mul_of_nonneg_right (mod_cast (le_add_self : K₂ ≤ K₁ + K₂)) (by simp))
        · have h1 : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
          have h1' : (1 : ℝ) ∈ Icc 1 2 := left_mem_Icc.mpr (by norm_num)
          calc edist (Γ x) (Γ y) ≤ edist (Γ x) (Γ 1) + edist (Γ 1) (Γ y) := edist_triangle _ _ _
            _ ≤ K₁ * edist x 1 + K₂ * edist 1 y := add_le_add
                (hlip1 ⟨hx.1, hx1.le⟩ h1) (hlip2 h1' ⟨hy1.le, hy.2⟩)
            _ ≤ K₁ * edist x y + K₂ * edist x y := add_le_add
                (mul_le_mul_of_nonneg_left (by
                  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
                    abs_sub_comm x 1, abs_of_nonneg (sub_nonneg.mpr hx1.le),
                    abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
                  exact ENNReal.ofReal_le_ofReal (by linarith)) (by simp))
                (mul_le_mul_of_nonneg_left (by
                  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
                    abs_sub_comm 1 y, abs_of_nonneg (sub_nonneg.mpr hy1.le),
                    abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
                  exact ENNReal.ofReal_le_ofReal (by linarith)) (by simp))
            _ = ↑(K₁ + K₂) * edist x y := by push_cast; ring
    have hlip_uIcc : LipschitzOnWith (K₁ + K₂) Γ (uIcc 0 2) := by
      rwa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    exact hlip_uIcc.absolutelyContinuousOnInterval
  have hJ_sub : J ⊆ miSimplexC := by
    rintro _ ⟨p, hp | hp, rfl⟩
    · rcases hp with ⟨r, _, rfl⟩; exact mem_miSimplexC_iff_prod.mpr (hγ_mem r)
    · rcases hp with ⟨u, hu, rfl⟩
      rw [mem_miSimplexC_iff_prod]
      exact convex_miSimplex (hγ_mem t₂) (hγ_mem t₁) (sub_nonneg.mpr hu.2) hu.1 (by ring)
  have hregion : TauCeti.filledHull J ⊆ miSimplexC :=
    PaperLib.Dynamics.PlanarODE.filledHull_subset_of_convex isOpen_miSimplexC convex_miSimplexC
      hJ_sub
  have hpos_vol : 0 < volume (TauCeti.filledHull J \ J) := by
    rw [← hJ_eq]
    exact PaperLib.Dynamics.PlanarODE.volume_pos_filledHull_sdiff (by norm_num) hAC hclosed hinj_Γ
  have hfin_vol : volume (TauCeti.filledHull J \ J) < ⊤ :=
    ((TauCeti.isBounded_filledHull.mpr (isCompact_uIcc.image_of_continuousOn
      hAC.continuousOn).isBounded).subset (by rw [← hJ_eq]; exact sdiff_subset)).measure_lt_top
  refine ⟨ENNReal.toReal_pos hpos_vol.ne' hfin_vol.ne, ?_⟩
  obtain ⟨hint_bdry, hint_vol, hgreen⟩ := TauCeti.Green.green_ac_flux_jordan
    (by norm_num : (0 : ℝ) < 2)
    hAC hclosed hinj_Γ isOpen_miSimplexC (by rwa [hJ_eq]) contDiffOn_miBX contDiffOn_miBY
  rw [hJ_eq] at hgreen hint_vol
  let g : ℝ → ℝ := fun t ↦ miBX (Γ t) * (deriv Γ t).im - miBY (Γ t) * (deriv Γ t).re
  have h_one : ∫ z in TauCeti.filledHull J \ J, (fderiv ℝ miBX z 1 + fderiv ℝ miBY z Complex.I) =
      volume.real (TauCeti.filledHull J \ J) := by
    have hcongr : ∫ z in TauCeti.filledHull J \ J,
        (fderiv ℝ miBX z 1 + fderiv ℝ miBY z Complex.I) =
        ∫ _ in TauCeti.filledHull J \ J, (1 : ℝ) := by
      refine MeasureTheory.setIntegral_congr_fun ?_ fun z hz ↦ div_miB_eq_one (hregion hz.1)
      have : J = Γ '' uIcc 0 2 := hJ_eq.symm
      rw [this]
      exact ((isCompact_uIcc.image_of_continuousOn
        hAC.continuousOn).isClosed.isOpen_filledHull_sdiff).measurableSet
    rw [hcongr, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  rw [h_one] at hgreen
  have h01_int : IntervalIntegrable g volume 0 1 :=
    hint_bdry.mono_set (by
      rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc_right (by norm_num))
  have h12_int : IntervalIntegrable g volume 1 2 :=
    hint_bdry.mono_set (by
      rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc_left (by norm_num))
  have hg_split : ∫ t in (0 : ℝ)..2, g t = (∫ t in (0 : ℝ)..1, g t) + (∫ t in (1 : ℝ)..2, g t) :=
    (intervalIntegral.integral_add_adjacent_intervals h01_int h12_int).symm
  have hg01_zero : ∫ t in (0 : ℝ)..1, g t = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have hev : Γ =ᶠ[𝓝 t] fun s ↦ _root_.ODE.prodComplexEquiv (γ (t₁ + s * (t₂ - t₁))) := by
      filter_upwards [Iio_mem_nhds ht.2] with s hs
      simp [Γ, hs.le]
    have hd := ((hderiv_phi1 t).congr_of_eventuallyEq hev).deriv
    have hΓt : Γ t = _root_.ODE.prodComplexEquiv (γ (t₁ + t * (t₂ - t₁))) := by
      simp [Γ, ht.2.le]
    simp only [g, hd, hΓt, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.mul_im, add_zero, _root_.ODE.prodComplexEquiv_apply]
    have hflux := flux_miV_eq_zero (hγ_mem (t₁ + t * (t₂ - t₁)))
    simp only [_root_.ODE.prodComplexEquiv_apply] at hflux
    linear_combination (t₂ - t₁) * hflux
  have hg12_le : |∫ t in (1 : ℝ)..2, g t| ≤ |s₁ - s₂| * (M_seg * (|n.2| + |n.1|)) := by
    have hbd_ae : ∀ t ∈ Ioo (1 : ℝ) 2, |g t| ≤ |s₁ - s₂| * (M_seg * (|n.2| + |n.1|)) := by
      intro t ht
      have hev : Γ =ᶠ[𝓝 t] fun s ↦ _root_.ODE.prodComplexEquiv (seg (s - 1)) := by
        filter_upwards [Ioi_mem_nhds ht.1] with s hs
        simp [Γ, not_le.mpr hs]
      have hd := ((hderiv_phi2 t).congr_of_eventuallyEq hev).deriv
      have hΓt : Γ t = _root_.ODE.prodComplexEquiv (seg (t - 1)) := by
        simp [Γ, not_le.mpr ht.1]
      have hmem : Γ t ∈ _root_.ODE.prodComplexEquiv '' Metric.closedBall w (δ * ‖n‖) :=
        ⟨seg (t - 1), hseg_ball (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩, hΓt.symm⟩
      obtain ⟨hBX_le, hBY_le⟩ := hM_seg (Γ t) hmem
      have hg_eq : g t = (s₁ - s₂) * (miBX (Γ t) * n.2 - miBY (Γ t) * n.1) := by
        simp only [g, hd, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.mul_im, add_zero, _root_.ODE.prodComplexEquiv_apply]
        ring
      rw [hg_eq, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |miBX (Γ t) * n.2 - miBY (Γ t) * n.1|
          ≤ |miBX (Γ t) * n.2| + |miBY (Γ t) * n.1| := abs_sub _ _
        _ = |miBX (Γ t)| * |n.2| + |miBY (Γ t)| * |n.1| := by simp [abs_mul]
        _ ≤ M_seg * |n.2| + M_seg * |n.1| := by gcongr
        _ = M_seg * (|n.2| + |n.1|) := by ring
    rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
      ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hnorm := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := Ioo (1 : ℝ) 2) (f := g) (C := |s₁ - s₂| * (M_seg * (|n.2| + |n.1|)))
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      fun t ht ↦ by simpa only [Real.norm_eq_abs] using hbd_ae t ht
    have hvol : volume.real (Ioo (1 : ℝ) 2) = 1 := by
      rw [MeasureTheory.measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    simpa only [Real.norm_eq_abs, hvol, mul_one] using hnorm
  have hsign : |(TauCeti.Contour.jordanSign Γ 0 2 : ℝ)| = 1 := by
    rcases hAC.jordanSign_eq_one_or_neg_one (by norm_num : (0 : ℝ) < 2)
        hclosed hinj_Γ with h | h <;>
      simp [h]
  calc volume.real (TauCeti.filledHull J \ J)
      = |(TauCeti.Contour.jordanSign Γ 0 2 : ℝ) * volume.real (TauCeti.filledHull J \ J)| := by
        rw [abs_mul, hsign, one_mul, abs_of_nonneg MeasureTheory.measureReal_nonneg]
    _ = |∫ t in (0 : ℝ)..2, g t| := congrArg abs hgreen.symm
    _ = |∫ t in (1 : ℝ)..2, g t| := by rw [hg_split, hg01_zero, zero_add]
    _ ≤ |s₁ - s₂| * (M_seg * (|n.2| + |n.1|)) := hg12_le

private lemma omegaLimitSet_inter_miSimplex_eq_empty {γ : ℝ → ℝ × ℝ}
    (hγ : PaperLib.ODE.IsTwoSidedODESol miV Set.univ (0.4, 0.3) γ)
    (hγ_mem : ∀ t : ℝ, γ t ∈ miSimplex) (hinj : Function.Injective γ) :
    _root_.ODE.omegaLimitSet γ ∩ miSimplex = ∅ := by
  by_contra hne
  obtain ⟨w, hw_ω, hw_sim⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hγ0 : PaperLib.ODE.IsTwoSidedODESol miV Set.univ (γ 0) γ := by
    rwa [hγ.apply_zero]
  obtain ⟨x_star, hx_lo, hx_hi, hx_root, hz_not_mem⟩ := miZStar_not_mem_omegaLimitSet hγ
  have hw0 : miV w ≠ 0 := fun hV0 ↦ hz_not_mem <| by
    rwa [← miV_eq_zero_iff_mem_miSimplex hx_lo hx_hi hx_root hw_sim hV0]
  let n : ℝ × ℝ := (-(miV w).2, (miV w).1)
  have hn0 : n ≠ 0 := by
    intro h; apply hw0; ext
    · simpa [n] using congrArg Prod.snd h
    · have := congrArg Prod.fst h; simp only [n, Prod.fst_zero, neg_eq_zero] at this; exact this
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn0
  obtain ⟨r_s, hr_s, hball_sim⟩ := Metric.isOpen_iff.mp isOpen_miSimplex w hw_sim
  have hdot_cont : Continuous (fun q ↦ planarDot (miV q) (miV w)) :=
    ((continuous_fst.comp contDiff_miV.continuous).mul continuous_const).add
      ((continuous_snd.comp contDiff_miV.continuous).mul continuous_const)
  have hdot_pos : 0 < planarDot (miV w) (miV w) := by
    by_contra hle; simp only [planarDot, not_lt] at hle
    exact hw0 (by
      ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;>
        nlinarith [mul_self_nonneg (miV w).1, mul_self_nonneg (miV w).2])
  obtain ⟨r_d, hr_d, hball_dot⟩ := Metric.continuousAt_iff.mp hdot_cont.continuousAt
    (planarDot (miV w) (miV w) / 2) (half_pos hdot_pos)
  set r_b := min r_s r_d
  have hr_b : 0 < r_b := lt_min hr_s hr_d
  set δ := r_b / (2 * ‖n‖)
  have hδ : 0 < δ := by positivity
  have hδ_norm : δ * ‖n‖ = r_b / 2 := by dsimp only [δ]; field_simp [hn_pos.ne']
  have hcb_sim : Metric.closedBall w (δ * ‖n‖) ⊆ miSimplex := fun q hq ↦
    hball_sim ((Metric.mem_closedBall.mp hq).trans_lt
      (by rw [hδ_norm]; exact (half_lt_self hr_b).trans_le (min_le_left _ _)))
  have hpos : ∀ q ∈ Metric.closedBall w (δ * ‖n‖), 0 < planarDot (miV q) (miV w) := fun q hq ↦ by
    have hq_lt : dist q w < r_d := (Metric.mem_closedBall.mp hq).trans_lt
      (by rw [hδ_norm]; exact (half_lt_self hr_b).trans_le (min_le_right _ _))
    have h1 := hball_dot hq_lt
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  have hK_seg : IsCompact (_root_.ODE.prodComplexEquiv '' Metric.closedBall w (δ * ‖n‖)) :=
    (isCompact_closedBall w (δ * ‖n‖)).image _root_.ODE.prodComplexEquiv.continuous
  have hK_sub : _root_.ODE.prodComplexEquiv '' Metric.closedBall w (δ * ‖n‖) ⊆ miSimplexC := by
    rintro _ ⟨q, hq, rfl⟩
    exact mem_miSimplexC_iff_prod.mpr (hcb_sim hq)
  obtain ⟨M_X, hM_X⟩ := (hK_seg.image_of_continuousOn
    (contDiffOn_miBX.continuousOn.mono hK_sub)).isBounded.subset_closedBall 0
  obtain ⟨M_Y, hM_Y⟩ := (hK_seg.image_of_continuousOn
    (contDiffOn_miBY.continuousOn.mono hK_sub)).isBounded.subset_closedBall 0
  set M_seg : ℝ := max (max M_X M_Y) 0
  have hM_nn : 0 ≤ M_seg := le_max_right _ _
  have hM_seg : ∀ z ∈ _root_.ODE.prodComplexEquiv '' Metric.closedBall w (δ * ‖n‖),
      |miBX z| ≤ M_seg ∧ |miBY z| ≤ M_seg := fun z hz ↦ by
    have h1 : |miBX z| ≤ M_X := by
      simpa [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp (hM_X ⟨z, hz, rfl⟩)
    have h2 : |miBY z| ≤ M_Y := by
      simpa [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp (hM_Y ⟨z, hz, rfl⟩)
    exact ⟨h1.trans ((le_max_left M_X M_Y).trans (le_max_left _ _)),
      h2.trans ((le_max_right M_X M_Y).trans (le_max_left _ _))⟩
  obtain ⟨r_w, c_dot, δ', hr_w, hc_dot, hδ', hmargin⟩ :=
    closedBall_transversal_pos_margin contDiff_miV hδ hpos
  have hpos' : ∀ q ∈ Metric.closedBall w (δ' * ‖n‖), c_dot ≤ planarDot (miV q) (miV w) :=
    fun q hq ↦ hmargin q ⟨q, hq, by simpa using hr_w⟩
  set ε_s := min ((δ' - δ) / 2) (δ / 2)
  have hε_s : 0 < ε_s := lt_min (by linarith) (half_pos hδ)
  have hm₀ : (0 : ℝ) - ε_s ∈ Icc (-δ') δ' ∧ (0 : ℝ) + ε_s ∈ Icc (-δ') δ' :=
    ⟨⟨by linarith [min_le_left ((δ' - δ) / 2) (δ / 2)],
      by linarith [min_le_right ((δ' - δ) / 2) (δ / 2)]⟩,
     ⟨by linarith [min_le_right ((δ' - δ) / 2) (δ / 2)],
      by linarith [min_le_left ((δ' - δ) / 2) (δ / 2)]⟩⟩
  obtain ⟨η_t, ρ_t, hη_t, hρ_t, hcross⟩ := mi_exists_transversal_crossing_near contDiff_miV hw0
    hpos' hc_dot hγ0 (p₀ := w) (s₀ := 0) ⟨by linarith, by linarith⟩ (by simp) hε_s hm₀
  have h_freq : ∀ T : ℝ, ∃ t ≥ T, dist (γ t) w < ρ_t := fun T ↦ by
    rw [_root_.ODE.mem_omegaLimitSet_iff_exists_seq_ge T] at hw_ω
    obtain ⟨tseq, ht_ge, -, ht_lim⟩ := hw_ω
    obtain ⟨N, hN⟩ := (ht_lim.eventually (Metric.ball_mem_nhds w hρ_t)).exists
    exact ⟨tseq N, ht_ge N, Metric.mem_ball.mp hN⟩
  obtain ⟨δ_s, c_s, hδ_s, hc_s, hstrict⟩ :=
    strict_sign_near_transversal contDiff_miV hw0 hδ hpos hγ0
  let Sigma_seg : Set (ℝ × ℝ) := (fun s : ℝ ↦ w + s • n) '' Icc (-δ) δ
  have hSigma_closed : IsClosed Sigma_seg :=
    (isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))).isClosed
  have hdot_seg : ∀ s : ℝ, planarDot ((w + s • n) - w) (miV w) = 0 := fun s ↦ by
    simp only [add_sub_cancel_left, planarDot, n, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hnext : ∀ t₁ s₁, s₁ ∈ Icc (-δ) δ → γ t₁ = w + s₁ • n →
      ∃ t₂ s₂, t₁ < t₂ ∧ s₂ ∈ Icc (-δ) δ ∧ γ t₂ = w + s₂ • n ∧
        ∀ t ∈ Ioo t₁ t₂, ∀ s ∈ Icc (-δ) δ, γ t ≠ w + s • n := by
    intro t₁ s₁ hs₁ hγ₁
    let F : Set ℝ := {t : ℝ | t₁ < t ∧ ∃ s ∈ Icc (-δ) δ, γ t = w + s • n}
    have hF_ne : F.Nonempty := by
      obtain ⟨T, hT_ge, hT_dist⟩ := h_freq (t₁ + η_t + 1)
      obtain ⟨t', ht'_mem, s', -, hγt', hs'_abs⟩ := hcross T hT_dist
      have ht'_gt : t₁ < t' := by linarith [ht'_mem.1, hT_ge, hη_t]
      have hs'_mem : s' ∈ Icc (-δ) δ := by
        have h1 := abs_lt.mp hs'_abs
        have h2 : ε_s ≤ δ / 2 := min_le_right _ _
        exact ⟨by linarith, by linarith⟩
      exact ⟨t', ht'_gt, s', hs'_mem, hγt'⟩
    obtain ⟨ε₁, hε₁, -, -, hpos_after⟩ := hstrict t₁ ⟨s₁, ⟨by linarith [hs₁.1],
      by linarith [hs₁.2]⟩, hγ₁⟩
    have hF_eq : F = Ici (t₁ + ε₁) ∩ (γ ⁻¹' Sigma_seg) := by
      ext t; constructor
      · rintro ⟨ht_gt, s, hs, hγt⟩
        refine ⟨?_, s, hs, hγt.symm⟩
        by_contra hlt; rw [Set.mem_Ici, not_le] at hlt
        have hdot := hpos_after t ⟨ht_gt, hlt.le⟩
        rw [hγt, hdot_seg] at hdot
        exact lt_irrefl 0 hdot
      · rintro ⟨ht_ge, s, hs, hγt⟩
        exact ⟨lt_of_lt_of_le (by linarith) ht_ge, s, hs, hγt.symm⟩
    have hF_closed : IsClosed F := by
      rw [hF_eq]; exact isClosed_Ici.inter (hSigma_closed.preimage hγ.continuous)
    have hF_bdd : BddBelow F := ⟨t₁ + ε₁, fun t ht ↦ by
      rw [hF_eq] at ht; exact ht.1⟩
    have ht₂_mem : sInf F ∈ F := hF_closed.csInf_mem hF_ne hF_bdd
    rcases ht₂_mem with ⟨ht₁₂, s₂, hs₂, hγ₂⟩
    refine ⟨sInf F, s₂, ht₁₂, hs₂, hγ₂, fun t ht s hs hγt ↦ ?_⟩
    have htF : t ∈ F := ⟨ht.1, s, hs, hγt⟩
    exact (csInf_le hF_bdd htF).not_gt ht.2
  have hinit : ∃ p : ℝ × ℝ, p.2 ∈ Icc (-δ) δ ∧ γ p.1 = w + p.2 • n := by
    obtain ⟨T, -, hT⟩ := h_freq 0
    obtain ⟨t₀, -, s₀, -, hγt₀, hs₀_abs⟩ := hcross T hT
    have h1 := abs_lt.mp hs₀_abs
    have h2 : ε_s ≤ δ / 2 := min_le_right _ _
    exact ⟨(t₀, s₀), ⟨by linarith, by linarith⟩, hγt₀⟩
  let P := {p : ℝ × ℝ // p.2 ∈ Icc (-δ) δ ∧ γ p.1 = w + p.2 • n}
  let nextP : P → P := fun p ↦
    let h := hnext p.1.1 p.1.2 p.2.1 p.2.2
    ⟨(h.choose, h.choose_spec.choose),
      h.choose_spec.choose_spec.2.1, h.choose_spec.choose_spec.2.2.1⟩
  let seqP : ℕ → P := Nat.rec ⟨hinit.choose, hinit.choose_spec⟩ (fun _ cur ↦ nextP cur)
  let tSeq : ℕ → ℝ := fun k ↦ (seqP k).1.1
  let sSeq : ℕ → ℝ := fun k ↦ (seqP k).1.2
  have hs_mem : ∀ k, sSeq k ∈ Icc (-δ) δ := fun k ↦ (seqP k).2.1
  have hγ_seq : ∀ k, γ (tSeq k) = w + sSeq k • n := fun k ↦ (seqP k).2.2
  have ht_step : ∀ k, tSeq k < tSeq (k + 1) ∧
      ∀ t ∈ Ioo (tSeq k) (tSeq (k + 1)), ∀ s ∈ Icc (-δ) δ, γ t ≠ w + s • n := fun k ↦ by
    have h := (hnext (seqP k).1.1 (seqP k).1.2 (seqP k).2.1 (seqP k).2.2).choose_spec.choose_spec
    exact ⟨h.1, h.2.2.2⟩
  have ht_strict : StrictMono tSeq := strictMono_nat_of_lt_succ fun k ↦ (ht_step k).1
  have hmono_s : StrictMono sSeq ∨ StrictAnti sSeq := by
    have hne01 : sSeq 0 ≠ sSeq 1 := fun heq ↦
      (ht_strict (Nat.zero_lt_one)).ne (hinj ((hγ_seq 0).trans (by rw [heq, ← hγ_seq 1])))
    rcases lt_or_gt_of_ne hne01 with h01 | h10
    · left
      refine strictMono_nat_of_lt_succ ?_
      intro k; induction k with
      | zero => exact h01
      | succ k ih =>
        rcases transversalSegment_monotone_of_isTwoSidedODESol contDiff_miV hw0 hδ hpos hγ0 hinj
          (ht_strict (Nat.lt_succ_self k)) (ht_strict (Nat.lt_succ_self (k + 1)))
          (hs_mem k) (hs_mem (k + 1)) (hs_mem (k + 2))
          (hγ_seq k) (hγ_seq (k + 1)) (hγ_seq (k + 2)) with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2
        · exfalso; linarith
    · right
      refine strictAnti_nat_of_succ_lt ?_
      intro k; induction k with
      | zero => exact h10
      | succ k ih =>
        rcases transversalSegment_monotone_of_isTwoSidedODESol contDiff_miV hw0 hδ hpos hγ0 hinj
          (ht_strict (Nat.lt_succ_self k)) (ht_strict (Nat.lt_succ_self (k + 1)))
          (hs_mem k) (hs_mem (k + 1)) (hs_mem (k + 2))
          (hγ_seq k) (hγ_seq (k + 1)) (hγ_seq (k + 2)) with ⟨h1, _⟩ | ⟨h2, _⟩
        · exfalso; linarith
        · exact h2
  have hs_conv : ∃ s_lim : ℝ, Tendsto sSeq atTop (𝓝 s_lim) := by
    rcases hmono_s with hm | ha
    · exact ⟨⨆ k, sSeq k, tendsto_atTop_ciSup hm.monotone
        ⟨δ, by rintro _ ⟨k, rfl⟩; exact (hs_mem k).2⟩⟩
    · exact ⟨⨅ k, sSeq k, tendsto_atTop_ciInf ha.antitone
        ⟨-δ, by rintro _ ⟨k, rfl⟩; exact (hs_mem k).1⟩⟩
  let seg_of : ℕ → ℝ → ℝ × ℝ := fun k u ↦ (1 - u) • γ (tSeq (k + 1)) + u • γ (tSeq k)
  let C_of : ℕ → Set (ℝ × ℝ) := fun k ↦
    (γ '' Icc (tSeq k) (tSeq (k + 1))) ∪ (seg_of k '' Icc 0 1)
  let J_of : ℕ → Set ℂ := fun k ↦ _root_.ODE.prodComplexEquiv '' C_of k
  have hJC_of : ∀ k, _root_.ODE.IsPlanarJordanCurve (C_of k) := fun k ↦ by
    have hne : sSeq k ≠ sSeq (k + 1) := by
      rcases hmono_s with hm | ha
      · exact (hm (Nat.lt_succ_self k)).ne
      · exact (ha (Nat.lt_succ_self k)).ne'
    refine isPlanarJordanCurve_orbit_segment (ht_strict (Nat.lt_succ_self k)) hγ.continuous hinj
      hne (hγ_seq k) (hγ_seq (k + 1)) hn0 fun t ht u hu heq ↦ ?_
    have hseg_val : (1 - u) • γ (tSeq (k + 1)) + u • γ (tSeq k) =
        w + ((1 - u) * sSeq (k + 1) + u * sSeq k) • n := by
      rw [hγ_seq k, hγ_seq (k + 1)]; module
    have hs_in : (1 - u) * sSeq (k + 1) + u * sSeq k ∈ Icc (-δ) δ :=
      ⟨by nlinarith [(hs_mem k).1, (hs_mem (k + 1)).1, hu.1, hu.2],
       by nlinarith [(hs_mem k).2, (hs_mem (k + 1)).2, hu.1, hu.2]⟩
    exact (ht_step k).2 t ht _ hs_in (heq.trans hseg_val)
  have hJ_jc : ∀ k, TauCeti.IsJordanCurve (J_of k) := fun k ↦
    _root_.ODE.isPlanarJordanCurve_iff.mp (hJC_of k)
  have hJ_sub : ∀ k, J_of k ⊆ miSimplexC := fun k ↦ by
    rintro _ ⟨p, hp | hp, rfl⟩
    · rcases hp with ⟨r, _, rfl⟩; exact mem_miSimplexC_iff_prod.mpr (hγ_mem r)
    · rcases hp with ⟨u, hu, rfl⟩
      rw [mem_miSimplexC_iff_prod]
      exact convex_miSimplex (hγ_mem (tSeq (k + 1))) (hγ_mem (tSeq k))
        (sub_nonneg.mpr hu.2) hu.1 (by ring)
  have htrap_step : ∀ k,
      (∀ t ≥ tSeq (k + 1), γ t ∈ closure (_root_.ODE.planarJordanInside (C_of k))) ∨
      (∀ t ≤ tSeq k, γ t ∈ closure (_root_.ODE.planarJordanInside (C_of k))) := fun k ↦
    mi_transversal_consecutive_trap contDiff_miV hw0 hδ hpos hγ0 hinj
      (ht_strict (Nat.lt_succ_self k)) (hs_mem k) (hs_mem (k + 1))
      (hγ_seq k) (hγ_seq (k + 1)) (ht_step k).2
  by_cases hfwd : ∃ k, ∀ t ≥ tSeq (k + 1), γ t ∈ closure (_root_.ODE.planarJordanInside (C_of k))
  · obtain ⟨k, hfwd_k⟩ := hfwd
    let K : Set (ℝ × ℝ) := closure (_root_.ODE.planarJordanInside (C_of k))
    have hK_comp : IsCompact K := (hJC_of k).isCompact_closure_planarJordanInside
    have hK_sub : K ⊆ miSimplex := by
      have hK_eq : K = _root_.ODE.planarJordanInside (C_of k) ∪ C_of k :=
        (hJC_of k).closure_planarJordanInside
      rw [hK_eq]
      rintro p (hp | hp)
      · have hp1 : _root_.ODE.prodComplexEquiv p ∈ TauCeti.filledHull (J_of k) :=
          TauCeti.jordanInside_subset_filledHull (J_of k)
            (_root_.ODE.mem_planarJordanInside_iff.mp hp)
        exact mem_miSimplexC_iff_prod.mp (PaperLib.Dynamics.PlanarODE.filledHull_subset_of_convex
          isOpen_miSimplexC convex_miSimplexC (hJ_sub k) hp1)
      · exact mem_miSimplexC_iff_prod.mp (hJ_sub k ⟨p, hp, rfl⟩)
    let γ_sh : ℝ → ℝ × ℝ := fun t ↦ γ (t + tSeq (k + 1))
    have hγ_sh_K : ∀ t ≥ 0, γ_sh t ∈ K := fun t ht ↦ hfwd_k (t + tSeq (k + 1)) (by linarith)
    have hγ_sh_deriv : ∀ t ≥ 0, HasDerivWithinAt γ_sh (miV (γ_sh t)) (Ici 0) t := fun t _ ↦
      ((hγ.shift (tSeq (k + 1))).hasDerivAt t).hasDerivWithinAt
    obtain ⟨⟨p, hp⟩, -, -, -, hω_inv⟩ := PaperLib.ODE.omegaLimitSet_isCompact_isConnected_invariant
      hK_comp contDiff_miV.continuous.continuousOn hγ_sh_K hγ_sh_deriv
    obtain ⟨η, hη_sol, hη_ω⟩ := hω_inv p hp
    have hω_sub : _root_.ODE.omegaLimitSet γ_sh ⊆ _root_.ODE.omegaLimitSet γ := by
      intro q hq
      rw [_root_.ODE.mem_omegaLimitSet_iff_exists_seq] at hq ⊢
      obtain ⟨u, hu_tend, hlim⟩ := hq
      exact ⟨fun j ↦ u j + tSeq (k + 1), tendsto_atTop_add_const_right _ _ hu_tend, hlim⟩
    let S : Set (ℝ × ℝ) := _root_.ODE.omegaLimitSet γ ∩ K
    have hS_closed : IsClosed S := (_root_.ODE.isClosed_omegaLimitSet γ).inter hK_comp.isClosed
    have hV_ne : ∀ q ∈ S, miV q ≠ 0 := fun q hq hV0 ↦ hz_not_mem <| by
      exact (miV_eq_zero_iff_mem_miSimplex hx_lo hx_hi hx_root (hK_sub hq.2) hV0) ▸ hq.1
    have hno_per : ¬ ∃ (η' : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic η' T ∧
        (¬ ∃ c, ∀ t, η' t = c) ∧ (∀ t, η' t ∈ S) ∧ ∀ t, HasDerivAt η' (miV (η' t)) t := by
      rintro ⟨η', T, hT, hper, hnc, hη'S, hη'd⟩
      exact miV_no_periodicOrbit ⟨η', T, hT, hper, hnc, fun t ↦ hK_sub (hη'S t).2, hη'd⟩
    have hη_univ : PaperLib.ODE.IsTwoSidedODESol miV Set.univ (η 0) η :=
      ⟨rfl, fun _ ↦ mem_univ _, hη_sol.hasDerivAt⟩
    exact PlanarBasinEscape.not_bdd_forward_of_invariant_no_periodic
      contDiff_miV hS_closed hV_ne hno_per hη_univ
      (fun t ↦ ⟨hω_sub (hη_ω t), hη_sol.mem_domain t⟩) (t₀ := (0 : ℝ)) hK_comp
      fun t _ ↦ hη_sol.mem_domain t
  · push Not at hfwd
    have hbwd : ∀ k, ∀ t ≤ tSeq k, γ t ∈ closure (_root_.ODE.planarJordanInside (C_of k)) :=
      fun k ↦ (htrap_step k).resolve_left fun h ↦ by
        obtain ⟨t, ht, hnt⟩ := hfwd k; exact hnt (h t ht)
    have harea0 : 0 < volume.real (TauCeti.filledHull (J_of 0) \ J_of 0) ∧
        volume.real (TauCeti.filledHull (J_of 0) \ J_of 0) ≤
          |sSeq 0 - sSeq 1| * (M_seg * (|n.2| + |n.1|)) :=
      mi_jordan_area_bound hγ.hasDerivAt hinj hγ_mem hn0 hM_nn hM_seg
        (ht_strict (Nat.zero_lt_one)) (hs_mem 0) (hs_mem 1)
        (hγ_seq 0) (hγ_seq 1) (ht_step 0).2
    have hcl_eq : ∀ k,
        _root_.ODE.prodComplexEquiv '' closure (_root_.ODE.planarJordanInside (C_of k)) =
        TauCeti.filledHull (J_of k) := fun k ↦ by
      have himg : _root_.ODE.prodComplexEquiv '' _root_.ODE.planarJordanInside (C_of k) =
          TauCeti.jordanInside (J_of k) := by
        rw [_root_.ODE.planarJordanInside_def,
          Set.image_preimage_eq _ _root_.ODE.prodComplexEquiv.surjective]
      have hcl : ⇑_root_.ODE.prodComplexEquiv.toHomeomorph ''
          closure (_root_.ODE.planarJordanInside (C_of k)) =
          closure (⇑_root_.ODE.prodComplexEquiv.toHomeomorph ''
            _root_.ODE.planarJordanInside (C_of k)) :=
        _root_.ODE.prodComplexEquiv.toHomeomorph.image_closure _
      change ⇑_root_.ODE.prodComplexEquiv.toHomeomorph ''
        closure (_root_.ODE.planarJordanInside (C_of k)) = TauCeti.filledHull (J_of k)
      rw [hcl]
      change closure (_root_.ODE.prodComplexEquiv '' _root_.ODE.planarJordanInside (C_of k)) =
        TauCeti.filledHull (J_of k)
      rw [himg]
      exact (hJ_jc k).closure_jordanInside
    have harea_le : ∀ k ≥ 2,
        volume.real (TauCeti.filledHull (J_of 0) \ J_of 0) ≤
          volume.real (TauCeti.filledHull (J_of k) \ J_of k) := fun k hk ↦ by
      have hJ0_sub : J_of 0 ⊆ TauCeti.filledHull (J_of k) := by
        rintro z ⟨p, hp | hp, rfl⟩
        · rcases hp with ⟨t, ht, rfl⟩
          have ht_le : t ≤ tSeq k := ht.2.trans (ht_strict.monotone (by omega : 1 ≤ k))
          rw [← hcl_eq k]
          exact ⟨γ t, hbwd k t ht_le, rfl⟩
        · let S : Set ℂ := _root_.ODE.prodComplexEquiv '' (seg_of 0 '' Icc 0 1)
          have hS_eq : S = (fun u : ℝ ↦ _root_.ODE.prodComplexEquiv (seg_of 0 u)) '' Icc 0 1 := by
            simp only [S, Set.image_image]
          have hS_pre : IsPreconnected S := by
            rw [hS_eq]
            exact isPreconnected_Icc.image _ (_root_.ODE.prodComplexEquiv.continuous.comp
              (((continuous_const.sub continuous_id).smul continuous_const).add
                (continuous_id.smul continuous_const))).continuousOn
          have hS_disj : Disjoint S (J_of k) := by
            rw [Set.disjoint_iff]
            rintro z ⟨⟨q, ⟨u, hu, rfl⟩, rfl⟩, ⟨q', hq', hqq'⟩⟩
            have hq_eq : q' = seg_of 0 u := _root_.ODE.prodComplexEquiv.injective hqq'
            subst hq_eq
            let s : ℝ := (1 - u) * sSeq 1 + u * sSeq 0
            have hseg0_val : seg_of 0 u = w + s • n := by
              simp only [seg_of, hγ_seq 0, hγ_seq 1, s]; module
            have hs_cc : s ∈ Icc (-δ) δ :=
              ⟨by nlinarith [(hs_mem 0).1, (hs_mem 1).1, hu.1, hu.2],
               by nlinarith [(hs_mem 0).2, (hs_mem 1).2, hu.1, hu.2]⟩
            have hs_ne_k : s ≠ sSeq k := by
              rcases hmono_s with hm | ha
              · have : s ≤ sSeq 1 := by nlinarith [(hm Nat.zero_lt_one), hu.1, hu.2]
                exact (this.trans_lt (hm (by omega : 1 < k))).ne
              · have : sSeq 1 ≤ s := by nlinarith [(ha Nat.zero_lt_one), hu.1, hu.2]
                exact (lt_of_lt_of_le (ha (by omega : 1 < k)) this).ne'
            have hs_ne_k1 : s ≠ sSeq (k + 1) := by
              rcases hmono_s with hm | ha
              · have : s ≤ sSeq 1 := by nlinarith [(hm Nat.zero_lt_one), hu.1, hu.2]
                exact (this.trans_lt (hm (by omega : 1 < k + 1))).ne
              · have : sSeq 1 ≤ s := by nlinarith [(ha Nat.zero_lt_one), hu.1, hu.2]
                exact (lt_of_lt_of_le (ha (by omega : 1 < k + 1)) this).ne'
            rcases hq' with ⟨t, ht, ht_eq⟩ | ⟨u', hu', hu'_eq⟩
            · rcases eq_or_lt_of_le ht.1 with rfl | ht_lo
              · have h1 : w + sSeq k • n = w + s • n := by rw [← hγ_seq k, ht_eq, hseg0_val]
                have : (s - sSeq k) • n = 0 := by
                  rw [sub_smul]; exact sub_eq_zero.mpr (add_left_cancel h1).symm
                rcases smul_eq_zero.mp this with h0 | h0
                · exact hs_ne_k (sub_eq_zero.mp h0)
                · exact hn0 h0
              · rcases eq_or_lt_of_le ht.2 with rfl | ht_hi
                · have h1 : w + sSeq (k + 1) • n = w + s • n := by
                    rw [← hγ_seq (k + 1), ht_eq, hseg0_val]
                  have : (s - sSeq (k + 1)) • n = 0 := by
                    rw [sub_smul]; exact sub_eq_zero.mpr (add_left_cancel h1).symm
                  rcases smul_eq_zero.mp this with h0 | h0
                  · exact hs_ne_k1 (sub_eq_zero.mp h0)
                  · exact hn0 h0
                · exact (ht_step k).2 t ⟨ht_lo, ht_hi⟩ s hs_cc (ht_eq.trans hseg0_val)
            · let s' : ℝ := (1 - u') * sSeq (k + 1) + u' * sSeq k
              have hsegk_val : seg_of k u' = w + s' • n := by
                simp only [seg_of, hγ_seq k, hγ_seq (k + 1), s']; module
              have hs_ne_s' : s ≠ s' := by
                rcases hmono_s with hm | ha
                · have h1 : s ≤ sSeq 1 := by nlinarith [(hm Nat.zero_lt_one), hu.1, hu.2]
                  have h2 : sSeq k ≤ s' := by
                    nlinarith [(hm (Nat.lt_succ_self k)), hu'.1, hu'.2]
                  exact (h1.trans_lt ((hm (by omega : 1 < k)).trans_le h2)).ne
                · have h1 : sSeq 1 ≤ s := by nlinarith [(ha Nat.zero_lt_one), hu.1, hu.2]
                  have h2 : s' ≤ sSeq k := by
                    nlinarith [(ha (Nat.lt_succ_self k)), hu'.1, hu'.2]
                  exact (lt_of_lt_of_le (lt_of_le_of_lt h2 (ha (by omega : 1 < k))) h1).ne'
              have h1 : w + s' • n = w + s • n := by rw [← hsegk_val, hu'_eq, hseg0_val]
              have : (s - s') • n = 0 := by
                rw [sub_smul]; exact sub_eq_zero.mpr (add_left_cancel h1).symm
              rcases smul_eq_zero.mp this with h0 | h0
              · exact hs_ne_s' (sub_eq_zero.mp h0)
              · exact hn0 h0
          have hS_ne : (S ∩ TauCeti.filledHull (J_of k)).Nonempty := by
            refine ⟨_root_.ODE.prodComplexEquiv (seg_of 0 0),
              ⟨seg_of 0 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, rfl⟩, ?_⟩
            have h0_eq : seg_of 0 0 = γ (tSeq 1) := by simp [seg_of]
            rw [h0_eq, ← hcl_eq k]
            exact ⟨γ (tSeq 1), hbwd k (tSeq 1) (ht_strict.monotone (by omega : 1 ≤ k)), rfl⟩
          exact hS_pre.subset_filledHull hS_disj hS_ne ⟨p, hp, rfl⟩
      have hFH_sub : TauCeti.filledHull (J_of 0) ⊆ TauCeti.filledHull (J_of k) :=
        TauCeti.subset_filledHull_iff.mp hJ0_sub
      have hint_sub : TauCeti.filledHull (J_of 0) \ J_of 0 ⊆
          TauCeti.filledHull (J_of k) \ J_of k := by
        rw [← (hJ_jc 0).interior_filledHull, ← (hJ_jc k).interior_filledHull]
        exact interior_mono hFH_sub
      have hfin_k : volume (TauCeti.filledHull (J_of k) \ J_of k) ≠ ⊤ :=
        ((TauCeti.isBounded_filledHull.mpr ((hJ_jc k).isCompact.isBounded)).subset
          sdiff_subset).measure_lt_top.ne
      exact MeasureTheory.measureReal_mono hint_sub hfin_k
    have hupper : ∀ k ≥ 2, volume.real (TauCeti.filledHull (J_of 0) \ J_of 0) ≤
        |sSeq k - sSeq (k + 1)| * (M_seg * (|n.2| + |n.1|)) := fun k hk ↦ by
      have hareak := mi_jordan_area_bound hγ.hasDerivAt hinj hγ_mem hn0 hM_nn hM_seg
        (ht_strict (Nat.lt_succ_self k)) (hs_mem k) (hs_mem (k + 1))
        (hγ_seq k) (hγ_seq (k + 1)) (ht_step k).2
      exact (harea_le k hk).trans hareak.2
    obtain ⟨s_lim, hs_lim⟩ := hs_conv
    have h_zero : Tendsto (fun k ↦ |sSeq k - sSeq (k + 1)| * (M_seg * (|n.2| + |n.1|)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ sSeq k - sSeq (k + 1)) atTop (𝓝 (s_lim - s_lim)) :=
        hs_lim.sub (hs_lim.comp (tendsto_add_atTop_nat 1))
      rw [sub_self] at h1
      have h2 := h1.abs.mul_const (M_seg * (|n.2| + |n.1|))
      rwa [abs_zero, zero_mul] at h2
    have hle0 : volume.real (TauCeti.filledHull (J_of 0) \ J_of 0) ≤ 0 :=
      ge_of_tendsto h_zero (eventually_atTop.mpr ⟨2, hupper⟩)
    exact not_le_of_gt harea0.1 hle0


/-- Existence of the two-sided planar trajectory `γ` for `miV` from `(0.4, 0.3)` staying in
`miSimplex`, injective, with `_root_.ODE.omegaLimitSet γ ∩ miSimplex = ∅`, and agreeing with
every global forward trajectory of the 3D modified Ivanova drift from `(0.4, 0.3, 0.3)`. -/
theorem mi_planar_orbit_and_omega_disjoint :
    ∃ γ : ℝ → ℝ × ℝ,
      PaperLib.ODE.IsTwoSidedODESol miV Set.univ (0.4, 0.3) γ ∧
      (∀ t : ℝ, γ t ∈ miSimplex) ∧
      Function.Injective γ ∧
      _root_.ODE.omegaLimitSet γ ∩ miSimplex = ∅ ∧
      ∀ x : ℝ → Fin 3 → ℝ,
        IsGlobalForwardTrajectory
          (fun z : Fin 3 → ℝ ↦
            ![-z 0 * z 1 + z 0 * z 2 + z 0 ^ 2 * z 1 * z 2,
              z 0 * z 1 - z 1 * z 2,
              z 1 * z 2 - z 0 * z 2 - z 0 ^ 2 * z 1 * z 2])
          ![0.4, 0.3, 0.3] x →
        ∀ t ≥ 0, (x t 0, x t 1) = γ t := by
  obtain ⟨γ, hγ_two, hγ_mem, hγ_eq⟩ := exists_twoSided_miV
  have hinj : Function.Injective γ := injective_twoSided_miV hγ_two hγ_mem
  have hemp := omegaLimitSet_inter_miSimplex_eq_empty hγ_two hγ_mem hinj
  exact ⟨γ, hγ_two, hγ_mem, hinj, hemp, fun x hx t ht ↦ hγ_eq x hx t ht⟩

end ModifiedIvanovaLimitSetProof

end Papers.arxiv_2601_08801
