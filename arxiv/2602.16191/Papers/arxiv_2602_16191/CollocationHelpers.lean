module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank K. Shukla, Gobinda Rakshit, Akshay
   S. Rane, "Projection-based approximations for eigenvalue problems of Fredholm integral
   operators with Green's kernels", arXiv:2602.16191, https://arxiv.org/abs/2602.16191. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16191.GreensRegularity
public import Papers.arxiv_2602_16191.PiecewiseInterpolatoryProjections

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

/-!
# Analytical Helpers for Collocation and Modified Collocation Rates

Provides the $C^{2r+2}([0, 1])$ norm `normC2r2`, smooth extension from `[0, 1]` to `ℝ`,
Hermite--Genocchi cell midpoint-cancellation estimates, and the generalized $O(h^{2r+2})$
piecewise-$C^1$ kernel integral bound used in `ModifiedCollocationR0.lean` and
`CollocationRates.lean`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped BigOperators ContDiff BoundedContinuousFunction Interval ENNReal Real Polynomial

namespace Papers.arxiv_2602_16191

/-! ## 1. $C^{2r+2}([0, 1])$ Norm and Smooth Extension -/

/-- Supremum norm `‖x‖_{2r+2, ∞} = max_{0 ≤ q ≤ 2r+2} sup_{t ∈ [0, 1]} |x^{(q)}(t)|`
((12), line 199). -/
@[expose, nolint defsWithUnderscore] def normC2r2 (r : ℕ) (x : C(unitIcc, ℝ)) : ℝ :=
  (Finset.range (2 * r + 3)).sup' ⟨0, by simp⟩ fun q ↦
    sSup ((fun t ↦ |iteratedDerivWithin q
      (fun u ↦ x (Set.projIcc 0 1 zero_le_one u)) unitIcc t|) '' unitIcc)

/-- Unfolding lemma for `normC2r2`. -/
theorem normC2r2_def (r : ℕ) (x : C(unitIcc, ℝ)) :
    normC2r2 r x = (Finset.range (2 * r + 3)).sup' ⟨0, by simp⟩ fun q ↦
      sSup ((fun t ↦ |iteratedDerivWithin q
        (fun u ↦ x (Set.projIcc 0 1 zero_le_one u)) unitIcc t|) '' unitIcc) := rfl

/-- `normC2r2 r x` is always nonnegative. -/
theorem normC2r2_nonneg (r : ℕ) (x : C(unitIcc, ℝ)) : 0 ≤ normC2r2 r x := by
  have h0 : 0 ∈ Finset.range (2 * r + 3) := by simp
  refine le_trans ?_ (Finset.le_sup' _ h0)
  have hbdd : BddAbove ((fun t ↦ |iteratedDerivWithin 0
      (fun u ↦ x (Set.projIcc 0 1 zero_le_one u)) unitIcc t|) '' unitIcc) :=
    (isCompact_unitIcc.image_of_continuousOn
      ((x.continuous.comp continuous_projIcc).continuousOn.norm)).bddAbove
  exact (abs_nonneg _).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)

/-- Every derivative of `x` on `[0, 1]` up to order `2r + 2` is bounded by `normC2r2 r x`. -/
theorem abs_iteratedDerivWithin_le_normC2r2 {r : ℕ} {x : C(unitIcc, ℝ)}
    (hx : ContDiffOn ℝ (2 * r + 2) (fun t ↦ x (Set.projIcc 0 1 zero_le_one t)) unitIcc)
    {q : ℕ} (hq : q ≤ 2 * r + 2) {t : ℝ} (ht : t ∈ unitIcc) :
    |iteratedDerivWithin q (fun u ↦ x (Set.projIcc 0 1 zero_le_one u)) unitIcc t| ≤
      normC2r2 r x := by
  have hbdd : BddAbove ((fun s ↦ |iteratedDerivWithin q
      (fun u ↦ x (Set.projIcc 0 1 zero_le_one u)) unitIcc s|) '' unitIcc) :=
    (isCompact_unitIcc.image_of_continuousOn
      ((hx.continuousOn_iteratedDerivWithin (by exact_mod_cast hq)
        uniqueDiffOn_unitIcc).abs)).bddAbove
  have hq_mem : q ∈ Finset.range (2 * r + 3) := Finset.mem_range.mpr (by omega)
  exact (le_csSup hbdd ⟨t, ht, rfl⟩).trans
    (Finset.le_sup' (fun k ↦ sSup ((fun s ↦ |iteratedDerivWithin k
      (fun u ↦ x (Set.projIcc 0 1 zero_le_one u)) unitIcc s|) '' unitIcc)) hq_mem)

/-- Uniform norm bound `‖x‖ ≤ normC2r2 r x`. -/
theorem norm_le_normC2r2 (r : ℕ) (x : C(unitIcc, ℝ)) : ‖x‖ ≤ normC2r2 r x := by
  refine (ContinuousMap.norm_le _ (normC2r2_nonneg r x)).mpr fun t ↦ ?_
  have h0 : 0 ∈ Finset.range (2 * r + 3) := by simp
  refine le_trans ?_ (Finset.le_sup' _ h0)
  have hbdd : BddAbove ((fun s ↦ |iteratedDerivWithin 0
      (fun u ↦ x (Set.projIcc 0 1 zero_le_one u)) unitIcc s|) '' unitIcc) :=
    (isCompact_unitIcc.image_of_continuousOn
      ((x.continuous.comp continuous_projIcc).continuousOn.norm)).bddAbove
  have hmem := le_csSup hbdd ⟨t.1, t.2, rfl⟩
  simpa [iteratedDerivWithin_zero, Set.projIcc_of_mem zero_le_one t.2, Real.norm_eq_abs] using hmem

private noncomputable def taylorJetUnitIcc (m : ℕ) (f : ℝ → ℝ) (q : ℕ) (t : ℝ) : ℝ :=
  if t < 0 then
    ∑ k ∈ Finset.Icc q m,
      iteratedDerivWithin k f unitIcc 0 / ((k - q).factorial : ℝ) * t ^ (k - q)
  else if t ≤ 1 then
    iteratedDerivWithin q f unitIcc t
  else
    ∑ k ∈ Finset.Icc q m,
      iteratedDerivWithin k f unitIcc 1 / ((k - q).factorial : ℝ) * (t - 1) ^ (k - q)

private lemma taylorJetUnitIcc_of_mem {m : ℕ} {f : ℝ → ℝ} {q : ℕ} {t : ℝ} (ht : t ∈ unitIcc) :
    taylorJetUnitIcc m f q t = iteratedDerivWithin q f unitIcc t := by
  simp only [taylorJetUnitIcc, not_lt.mpr ht.1, ↓reduceIte, ht.2]

private lemma taylorJetUnitIcc_left_at_zero {m : ℕ} {f : ℝ → ℝ} {q : ℕ} (hq : q ≤ m) :
    (∑ k ∈ Finset.Icc q m,
      iteratedDerivWithin k f unitIcc 0 / ((k - q).factorial : ℝ) * (0 : ℝ) ^ (k - q)) =
      iteratedDerivWithin q f unitIcc 0 := by
  rw [Finset.sum_eq_single q (fun k hk hkq ↦ by
      rw [Finset.mem_Icc] at hk
      have hne : k - q ≠ 0 := by omega
      simp [zero_pow hne])
    (fun hq' ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hq⟩) hq')]
  simp

private lemma taylorJetUnitIcc_right_at_one {m : ℕ} {f : ℝ → ℝ} {q : ℕ} (hq : q ≤ m) :
    (∑ k ∈ Finset.Icc q m,
      iteratedDerivWithin k f unitIcc 1 / ((k - q).factorial : ℝ) * ((1 : ℝ) - 1) ^ (k - q)) =
      iteratedDerivWithin q f unitIcc 1 := by
  rw [sub_self, Finset.sum_eq_single q (fun k hk hkq ↦ by
      rw [Finset.mem_Icc] at hk
      have hne : k - q ≠ 0 := by omega
      simp [zero_pow hne])
    (fun hq' ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hq⟩) hq')]
  simp

private lemma hasDerivAt_taylorJet_poly {m q : ℕ} (hq : q < m) (c : ℕ → ℝ) (a t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ ∑ k ∈ Finset.Icc q m, c k / ((k - q).factorial : ℝ) * (s - a) ^ (k - q))
      (∑ k ∈ Finset.Icc (q + 1) m,
        c k / ((k - (q + 1)).factorial : ℝ) * (t - a) ^ (k - (q + 1))) t := by
  have hterm : ∀ k ∈ Finset.Icc q m,
      HasDerivAt (fun s : ℝ ↦ c k / ((k - q).factorial : ℝ) * (s - a) ^ (k - q))
        (if k = q then 0
         else c k / ((k - (q + 1)).factorial : ℝ) * (t - a) ^ (k - (q + 1))) t := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    by_cases hkq : k = q
    · subst hkq
      simpa using hasDerivAt_const t (c k / ((0 : ℕ).factorial : ℝ))
    · simp only [hkq, ↓reduceIte]
      have hsub : k - q = (k - (q + 1)) + 1 := by omega
      have hsub' : k - q - 1 = k - (q + 1) := by omega
      have hbase : HasDerivAt (fun s : ℝ ↦ s - a) 1 t := (hasDerivAt_id t).sub_const a
      have hpow : HasDerivAt (fun s : ℝ ↦ (s - a) ^ (k - q))
          (((k - q : ℕ) : ℝ) * (t - a) ^ (k - (q + 1))) t := by
        have hp := hbase.pow (k - q)
        rw [hsub', mul_one] at hp
        exact hp
      have hd := hpow.const_mul (c k / ((k - q).factorial : ℝ))
      have hfac : ((k - q).factorial : ℝ) = ((k - q : ℕ) : ℝ) * ((k - (q + 1)).factorial : ℝ) := by
        rw [hsub, Nat.factorial_succ, Nat.cast_mul]
      have hk_ne : ((k - q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac_ne : ((k - (q + 1)).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      convert hd using 1
      rw [hfac]
      field_simp [hk_ne, hfac_ne]
  have hsum := HasDerivAt.sum hterm
  convert hsum using 1
  · ext s; simp
  · have hsplit := Finset.Icc_eq_cons_Ioc (by omega : q ≤ m)
    have hioc : Finset.Ioc q m = Finset.Icc (q + 1) m := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_cons, hioc]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    simp [show k ≠ q by omega]

/-- Taylor-jet extension of a $C^m([0, 1])$ function to a globally $C^m(\mathbb{R})$ function
agreeing with all derivatives on `[0, 1]`. -/
theorem exists_contDiff_extend_unitIcc {m : ℕ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ m f unitIcc) :
    ∃ f_ext : ℝ → ℝ, ContDiff ℝ m f_ext ∧
      ∀ q ≤ m, ∀ t ∈ unitIcc, iteratedDeriv q f_ext t = iteratedDerivWithin q f unitIcc t := by
  let J : ℕ → ℝ → ℝ := taylorJetUnitIcc m f
  have hcont : ∀ q ≤ m, Continuous (J q) := fun q hq ↦ by
    let P_L : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.Icc q m,
      iteratedDerivWithin k f unitIcc 0 / ((k - q).factorial : ℝ) * (t - 0) ^ (k - q)
    let P_R : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.Icc q m,
      iteratedDerivWithin k f unitIcc 1 / ((k - q).factorial : ℝ) * (t - 1) ^ (k - q)
    have hPL_cont : Continuous P_L := by dsimp only [P_L]; fun_prop
    have hPR_cont : Continuous P_R := by dsimp only [P_R]; fun_prop
    have hL : ContinuousOn (J q) (Iic 0) :=
      hPL_cont.continuousOn.congr fun t ht ↦ by
        rcases lt_or_eq_of_le ht with hlt | rfl
        · simp [J, taylorJetUnitIcc, P_L, hlt]
        · dsimp only [J]
          rw [taylorJetUnitIcc_of_mem ⟨le_rfl, zero_le_one⟩]
          simpa [P_L] using (taylorJetUnitIcc_left_at_zero (f := f) hq).symm
    have hM : ContinuousOn (J q) unitIcc :=
      (hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hq) uniqueDiffOn_unitIcc).congr
        fun _ ht ↦ taylorJetUnitIcc_of_mem ht
    have hR : ContinuousOn (J q) (Ici 1) :=
      hPR_cont.continuousOn.congr fun t ht ↦ by
        rcases lt_or_eq_of_le ht with hgt | rfl
        · simp [J, taylorJetUnitIcc, P_R, not_lt.mpr (zero_le_one.trans hgt.le), not_le.mpr hgt]
        · dsimp only [J]
          rw [taylorJetUnitIcc_of_mem ⟨zero_le_one, le_rfl⟩]
          simpa [P_R] using (taylorJetUnitIcc_right_at_one (f := f) hq).symm
    have huniv : (univ : Set ℝ) = Iic 0 ∪ (unitIcc ∪ Ici 1) := by
      ext t; simp only [mem_univ, mem_union, mem_Iic, mem_unitIcc, mem_Ici, true_iff]
      rcases lt_or_ge t 0 with h1 | h1
      · exact Or.inl h1.le
      · rcases le_or_gt t 1 with h2 | h2
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr h2.le)
    rw [← continuousOn_univ, huniv]
    exact hL.union_of_isClosed (hM.union_of_isClosed hR isClosed_unitIcc isClosed_Ici)
      isClosed_Iic (isClosed_unitIcc.union isClosed_Ici)
  have hderiv : ∀ q < m, ∀ t : ℝ, HasDerivAt (J q) (J (q + 1) t) t := fun q hq t ↦ by
    have hPL_eq : ∀ u < (0 : ℝ), J q u = ∑ k ∈ Finset.Icc q m,
        iteratedDerivWithin k f unitIcc 0 / ((k - q).factorial : ℝ) * (u - 0) ^ (k - q) :=
      fun u hu ↦ by simp [J, taylorJetUnitIcc, hu]
    have hPR_eq : ∀ u > (1 : ℝ), J q u = ∑ k ∈ Finset.Icc q m,
        iteratedDerivWithin k f unitIcc 1 / ((k - q).factorial : ℝ) * (u - 1) ^ (k - q) :=
      fun u hu ↦ by
        simp [J, taylorJetUnitIcc, not_lt.mpr (zero_le_one.trans hu.le), not_le.mpr hu]
    rcases lt_trichotomy t 0 with ht0 | rfl | ht0
    · have hd := (hasDerivAt_taylorJet_poly hq
          (fun k ↦ iteratedDerivWithin k f unitIcc 0) 0 t).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Iio 0, Iio_mem_nhds ht0, fun u hu ↦ hPL_eq u hu⟩)
      simpa [J, taylorJetUnitIcc, ht0] using hd
    · rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hcont1⟩ := Metric.continuousAt_iff.mp
        ((hcont (q + 1) (by omega)).continuousAt (x := 0)) ε hε
      refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, fun u hu hdist ↦ ?_⟩
      rw [Real.dist_eq, sub_zero] at hdist
      have hu1 : |u| < 1 := lt_of_lt_of_le hdist (min_le_right _ _)
      have hu_ne : u ≠ 0 := by simpa using hu
      have hslope : ∃ ξ, |ξ| < |u| ∧ u⁻¹ • (J q u - J q 0) = J (q + 1) ξ := by
        rcases lt_or_gt_of_ne hu_ne with hneg | hpos
        · obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (J q) (J (q + 1)) hneg
            (hcont q hq.le).continuousOn fun ξ hξ ↦ by
              have hξ0 : ξ < 0 := hξ.2
              have hd := (hasDerivAt_taylorJet_poly hq
                (fun k ↦ iteratedDerivWithin k f unitIcc 0) 0 ξ).congr_of_eventuallyEq
                (Filter.eventuallyEq_iff_exists_mem.mpr
                  ⟨Iio 0, Iio_mem_nhds hξ0, fun v hv ↦ hPL_eq v hv⟩)
              simpa [J, taylorJetUnitIcc, hξ0] using hd
          refine ⟨ξ, ?_, ?_⟩
          · rw [abs_of_neg hneg, abs_of_neg hξ.2]; linarith [hξ.1]
          · rw [smul_eq_mul, inv_mul_eq_div]
            have h0 : J q 0 - J q u = -(J q u - J q 0) := by ring
            have h0' : (0 : ℝ) - u = -u := by ring
            rw [h0, h0', neg_div_neg_eq] at hsl; exact hsl.symm
        · obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (J q) (J (q + 1)) hpos
            (hcont q hq.le).continuousOn fun ξ hξ ↦ by
              have hξ_mem : ξ ∈ unitIcc := ⟨hξ.1.le, hξ.2.le.trans (abs_lt.mp hu1).2.le⟩
              have hd := (hf.hasDerivAt_iteratedDerivWithin (by exact_mod_cast hq)
                (Icc_mem_nhds hξ.1 (hξ.2.trans (abs_lt.mp hu1).2))).congr_of_eventuallyEq
                (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 1,
                  isOpen_Ioo.mem_nhds ⟨hξ.1, hξ.2.trans (abs_lt.mp hu1).2⟩,
                  fun v hv ↦ taylorJetUnitIcc_of_mem (m := m) (Ioo_subset_Icc_self hv)⟩)
              simpa only [J, taylorJetUnitIcc_of_mem (m := m) hξ_mem] using hd
          refine ⟨ξ, ?_, ?_⟩
          · rw [abs_of_pos hpos, abs_of_pos hξ.1]; linarith [hξ.2]
          · rw [smul_eq_mul, inv_mul_eq_div]; rw [sub_zero] at hsl; exact hsl.symm
      obtain ⟨ξ, hξ_lt, hξ_eq⟩ := hslope
      rw [zero_add, hξ_eq]
      exact hcont1 (by
        rw [Real.dist_eq, sub_zero]
        exact hξ_lt.trans (lt_of_lt_of_le hdist (min_le_left _ _)))
    · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
      · have hd := (hf.hasDerivAt_iteratedDerivWithin (by exact_mod_cast hq)
          (Icc_mem_nhds ht0 ht1)).congr_of_eventuallyEq
          (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 1, isOpen_Ioo.mem_nhds ⟨ht0, ht1⟩,
            fun u hu ↦ taylorJetUnitIcc_of_mem (m := m) (Ioo_subset_Icc_self hu)⟩)
        simpa only [J, taylorJetUnitIcc_of_mem (m := m) ⟨ht0.le, ht1.le⟩] using hd
      · rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        obtain ⟨δ₁, hδ₁, hcont1⟩ := Metric.continuousAt_iff.mp
          ((hcont (q + 1) (by omega)).continuousAt (x := 1)) ε hε
        refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, fun u hu hdist ↦ ?_⟩
        rw [Real.dist_eq, sub_zero] at hdist
        have hu1 : |u| < 1 := lt_of_lt_of_le hdist (min_le_right _ _)
        have hu_ne : u ≠ 0 := by simpa using hu
        have hslope : ∃ ξ, |ξ - 1| < |u| ∧ u⁻¹ • (J q (1 + u) - J q 1) = J (q + 1) ξ := by
          rcases lt_or_gt_of_ne hu_ne with hneg | hpos
          · obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (J q) (J (q + 1))
              (by linarith : 1 + u < 1) (hcont q hq.le).continuousOn fun ξ hξ ↦ by
                have hξ_mem : ξ ∈ unitIcc := ⟨by linarith [(abs_lt.mp hu1).1, hξ.1], hξ.2.le⟩
                have hd := (hf.hasDerivAt_iteratedDerivWithin (by exact_mod_cast hq)
                  (Icc_mem_nhds (by linarith [(abs_lt.mp hu1).1, hξ.1]) hξ.2)).congr_of_eventuallyEq
                  (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 1,
                    isOpen_Ioo.mem_nhds ⟨by linarith [(abs_lt.mp hu1).1, hξ.1], hξ.2⟩,
                    fun v hv ↦ taylorJetUnitIcc_of_mem (m := m) (Ioo_subset_Icc_self hv)⟩)
                simpa only [J, taylorJetUnitIcc_of_mem (m := m) hξ_mem] using hd
            refine ⟨ξ, ?_, ?_⟩
            · rw [abs_of_neg (sub_neg.mpr hξ.2), abs_of_neg hneg]; linarith [hξ.1]
            · rw [smul_eq_mul, inv_mul_eq_div]
              have h0 : J q 1 - J q (1 + u) = -(J q (1 + u) - J q 1) := by ring
              have h0' : (1 : ℝ) - (1 + u) = -u := by ring
              rw [h0, h0', neg_div_neg_eq] at hsl; exact hsl.symm
          · obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (J q) (J (q + 1))
              (by linarith : 1 < 1 + u) (hcont q hq.le).continuousOn fun ξ hξ ↦ by
                have hξ1 : 1 < ξ := hξ.1
                have hd := (hasDerivAt_taylorJet_poly hq
                  (fun k ↦ iteratedDerivWithin k f unitIcc 1) 1 ξ).congr_of_eventuallyEq
                  (Filter.eventuallyEq_iff_exists_mem.mpr
                    ⟨Ioi 1, Ioi_mem_nhds hξ1, fun v hv ↦ hPR_eq v hv⟩)
                simpa [J, taylorJetUnitIcc, not_lt.mpr (zero_le_one.trans hξ1.le),
                  not_le.mpr hξ1] using hd
            refine ⟨ξ, ?_, ?_⟩
            · rw [abs_of_pos (sub_pos.mpr hξ.1), abs_of_pos hpos]; linarith [hξ.2]
            · rw [smul_eq_mul, inv_mul_eq_div]
              have h0' : (1 : ℝ) + u - 1 = u := by ring
              rw [h0'] at hsl; exact hsl.symm
        obtain ⟨ξ, hξ_lt, hξ_eq⟩ := hslope
        rw [hξ_eq]
        exact hcont1 (by
          rw [Real.dist_eq]
          exact hξ_lt.trans (lt_of_lt_of_le hdist (min_le_left _ _)))
      · have hd := (hasDerivAt_taylorJet_poly hq
            (fun k ↦ iteratedDerivWithin k f unitIcc 1) 1 t).congr_of_eventuallyEq
          (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi 1, Ioi_mem_nhds ht1, fun u hu ↦ hPR_eq u hu⟩)
        simpa [J, taylorJetUnitIcc, not_lt.mpr (zero_le_one.trans ht1.le), not_le.mpr ht1] using hd
  have hsmooth : ∀ (k q : ℕ), q + k ≤ m → ContDiff ℝ k (J q) := by
    intro k
    induction k with
    | zero => intro q hq; exact contDiff_zero.mpr (hcont q hq)
    | succ k ih =>
      intro q hq
      rw [Nat.cast_add_one, contDiff_succ_iff_deriv]
      refine ⟨fun t ↦ (hderiv q (by omega) t).differentiableAt,
        fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
      have heq : deriv (J q) = J (q + 1) := funext fun t ↦ (hderiv q (by omega) t).deriv
      rw [heq]; exact ih (q + 1) (by omega)
  have hiter : ∀ (q : ℕ), q ≤ m → iteratedDeriv q (J 0) = J q := by
    intro q
    induction q with
    | zero => intro _; simp
    | succ q ih =>
      intro hq
      rw [iteratedDeriv_succ, ih (by omega)]
      exact funext fun t ↦ (hderiv q (by omega) t).deriv
  exact ⟨J 0, hsmooth m 0 (by omega),
    fun q hq t ht ↦ by rw [hiter q hq]; exact taylorJetUnitIcc_of_mem ht⟩

/-! ## 2. Hermite--Genocchi Cell Midpoint-Cancellation and Piecewise Kernel Superconvergence -/

private lemma abs_hermiteGenocchi_colloc_le {n r : ℕ} (hn : 1 ≤ n) (j : Fin n) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (2 * r + 1) f) {M : ℝ}
    (hf_bd : ∀ t ∈ subInterval n j, |iteratedDeriv (2 * r + 1) f t| ≤ M)
    {t : ℝ} (ht : t ∈ subInterval n j) :
    |Lagrange.hermiteGenocchi (2 * r + 1) f (Fin.snoc (collocNode n r j) t)| ≤ M := by
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := Lagrange.exists_mem_Icc_inf_sup_hermiteGenocchi
    isOpen_univ convex_univ hf.contDiffOn (fun _ ↦ Set.mem_univ _)
  have hξ_sub : ξ ∈ subInterval n j := by
    have hinf : gridPt n j.1 ≤
        Finset.univ.inf' Finset.univ_nonempty (Fin.snoc (collocNode n r j) t) := by
      rw [Finset.le_inf'_iff]
      intro k _
      cases k using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact ht.1
      | cast i => simp only [Fin.snoc_castSucc]; exact (collocNode_mem_subInterval hn j i).1
    have hsup :
        Finset.univ.sup' Finset.univ_nonempty (Fin.snoc (collocNode n r j) t) ≤
          gridPt n (j.1 + 1) := by
      rw [Finset.sup'_le_iff]
      intro k _
      cases k using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact ht.2
      | cast i => simp only [Fin.snoc_castSucc]; exact (collocNode_mem_subInterval hn j i).2
    exact ⟨hinf.trans hξ_mem.1, hξ_mem.2.trans hsup⟩
  rw [hξ_eq, abs_div, Nat.abs_cast]
  have hfac : (1 : ℝ) ≤ ((2 * r + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * r + 1)
  exact (div_le_self (abs_nonneg _) hfac).trans (hf_bd ξ hξ_sub)

private lemma hasDerivAt_hermiteGenocchi_colloc {n r : ℕ} (j : Fin n) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (2 * r + 2) f) (t : ℝ) :
    HasDerivAt (fun s ↦ Lagrange.hermiteGenocchi (2 * r + 1) f (Fin.snoc (collocNode n r j) s))
      (Lagrange.hermiteGenocchi (2 * r + 2) f
        (Fin.snoc (Fin.snoc (collocNode n r j) t) t)) t := by
  let x : Fin (2 * r + 2) → ℝ := Fin.snoc (collocNode n r j) t
  have hline := Lagrange.hasLineDerivAt_hermiteGenocchi_of_contDiff hf x (Fin.last (2 * r + 1))
  change HasDerivAt (fun δ : ℝ ↦ Lagrange.hermiteGenocchi (2 * r + 1) f
    (x + δ • Pi.single (Fin.last (2 * r + 1)) 1)) _ 0 at hline
  have hval : Lagrange.hermiteGenocchi (2 * r + 1 + 1) f
      (Fin.snoc x (x (Fin.last (2 * r + 1)))) =
      Lagrange.hermiteGenocchi (2 * r + 2) f
        (Fin.snoc (Fin.snoc (collocNode n r j) t) t) := by
    simp [x]
  rw [hval] at hline
  have hline' : HasDerivAt (fun δ : ℝ ↦ Lagrange.hermiteGenocchi (2 * r + 1) f
      (x + δ • Pi.single (Fin.last (2 * r + 1)) 1))
      (Lagrange.hermiteGenocchi (2 * r + 2) f
        (Fin.snoc (Fin.snoc (collocNode n r j) t) t)) (t - t) := by
    rwa [sub_self]
  have hsub : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
  have hcomp := HasDerivAt.comp (h := fun s : ℝ ↦ s - t) t hline' hsub
  rw [mul_one] at hcomp
  refine hcomp.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
  dsimp only [Function.comp_apply]
  congr 1; funext k
  cases k using Fin.lastCases with
  | last => simp [x]
  | cast i => simp [x]

private lemma abs_deriv_hermiteGenocchi_colloc_le {n r : ℕ} (hn : 1 ≤ n) (j : Fin n) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (2 * r + 2) f) {M : ℝ}
    (hf_bd : ∀ t ∈ subInterval n j, |iteratedDeriv (2 * r + 2) f t| ≤ M)
    {t : ℝ} (ht : t ∈ subInterval n j) :
    |Lagrange.hermiteGenocchi (2 * r + 2) f
      (Fin.snoc (Fin.snoc (collocNode n r j) t) t)| ≤ M := by
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := Lagrange.exists_mem_Icc_inf_sup_hermiteGenocchi
    isOpen_univ convex_univ hf.contDiffOn (fun _ ↦ Set.mem_univ _)
  have hξ_sub : ξ ∈ subInterval n j := by
    have hinf : gridPt n j.1 ≤
        Finset.univ.inf' Finset.univ_nonempty
          (Fin.snoc (Fin.snoc (collocNode n r j) t) t) := by
      rw [Finset.le_inf'_iff]
      intro k _
      cases k using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact ht.1
      | cast k' =>
        simp only [Fin.snoc_castSucc]
        cases k' using Fin.lastCases with
        | last => simp only [Fin.snoc_last]; exact ht.1
        | cast i => simp only [Fin.snoc_castSucc]; exact (collocNode_mem_subInterval hn j i).1
    have hsup :
        Finset.univ.sup' Finset.univ_nonempty
          (Fin.snoc (Fin.snoc (collocNode n r j) t) t) ≤ gridPt n (j.1 + 1) := by
      rw [Finset.sup'_le_iff]
      intro k _
      cases k using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact ht.2
      | cast k' =>
        simp only [Fin.snoc_castSucc]
        cases k' using Fin.lastCases with
        | last => simp only [Fin.snoc_last]; exact ht.2
        | cast i => simp only [Fin.snoc_castSucc]; exact (collocNode_mem_subInterval hn j i).2
    exact ⟨hinf.trans hξ_mem.1, hξ_mem.2.trans hsup⟩
  rw [hξ_eq, abs_div, Nat.abs_cast]
  have hfac : (1 : ℝ) ≤ ((2 * r + 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * r + 2)
  exact (div_le_self (abs_nonneg _) hfac).trans (hf_bd ξ hξ_sub)

/-- Cell midpoint-cancellation estimate: if `g` is continuous on `Δ_j` and differentiable on its
interior with `|g'(t)| ≤ L`, then `|∫_{t_j}^{t_{j+1}} Ψ_j(t) g(t) dt| ≤ (L / 2) h^{2r+3}`. -/
theorem abs_integral_nodalPoly_mul_le {n r : ℕ} (hn : 1 ≤ n) (j : Fin n) {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (subInterval n j))
    (hg_deriv : ∀ t ∈ Set.Ioo (gridPt n j.1) (gridPt n (j.1 + 1)), HasDerivAt g (g' t) t)
    {L : ℝ} (hL : 0 ≤ L)
    (hg'_bd : ∀ t ∈ Set.Ioo (gridPt n j.1) (gridPt n (j.1 + 1)), |g' t| ≤ L) :
    |∫ t in gridPt n j.1..gridPt n (j.1 + 1), (nodalPoly n r j).eval t * g t| ≤
      (L / 2) * (meshStep n) ^ (2 * r + 3) := by
  let a := gridPt n j.1; let b := gridPt n (j.1 + 1); let m := (a + b) / 2
  have hab : a < b := gridPt_lt_succ hn j.1
  have hba : b - a = meshStep n := by simp [a, b, gridPt_succ]
  have h_orth : ∫ t in a..b, (nodalPoly n r j).eval t * g m = 0 := by
    rw [intervalIntegral.integral_mul_const, integral_nodalPoly_eq_zero n r hn j, zero_mul]
  have hint1 : IntervalIntegrable (fun t ↦ (nodalPoly n r j).eval t * g t) volume a b :=
    ((nodalPoly n r j).continuous.continuousOn.mul hg_cont).intervalIntegrable_of_Icc hab.le
  have hint2 : IntervalIntegrable (fun t ↦ (nodalPoly n r j).eval t * g m) volume a b :=
    ((nodalPoly n r j).continuous.continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc
      hab.le
  rw [← sub_zero (∫ t in a..b, _), ← h_orth, ← intervalIntegral.integral_sub hint1 hint2]
  have hdiff_le : ∀ t ∈ subInterval n j, |g t - g m| ≤ L * (meshStep n / 2) := fun t ht ↦ by
    rcases lt_trichotomy t m with htm | rfl | hmt
    · obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope g g' htm
        (hg_cont.mono (Set.Icc_subset_Icc ht.1 (by dsimp only [m]; linarith)))
        (fun ξ hξ ↦ hg_deriv ξ ⟨ht.1.trans_lt hξ.1, hξ.2.trans (by dsimp only [b, m]; linarith)⟩)
      have hmt_pos : 0 < m - t := sub_pos.mpr htm
      have hgt : g m - g t = g' ξ * (m - t) := by
        rw [hsl]; field_simp [hmt_pos.ne']
      rw [abs_sub_comm, hgt, abs_mul, abs_of_pos hmt_pos]
      exact mul_le_mul
        (hg'_bd ξ ⟨ht.1.trans_lt hξ.1, hξ.2.trans (by dsimp only [b, m]; linarith)⟩)
        (by dsimp only [m]; linarith [ht.1, hba]) hmt_pos.le hL
    · rw [sub_self, abs_zero]
      exact mul_nonneg hL (div_nonneg (meshStep_nonneg n) zero_le_two)
    · obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope g g' hmt
        (hg_cont.mono (Set.Icc_subset_Icc (by dsimp only [m]; linarith) ht.2))
        (fun ξ hξ ↦ hg_deriv ξ
          ⟨(by dsimp only [a, m]; linarith : a < m).trans hξ.1, hξ.2.trans_le ht.2⟩)
      have htm_pos : 0 < t - m := sub_pos.mpr hmt
      have hgt : g t - g m = g' ξ * (t - m) := by
        rw [hsl]; field_simp [htm_pos.ne']
      rw [hgt, abs_mul, abs_of_pos htm_pos]
      exact mul_le_mul
        (hg'_bd ξ ⟨(by dsimp only [a, m]; linarith : a < m).trans hξ.1, hξ.2.trans_le ht.2⟩)
        (by dsimp only [m]; linarith [ht.2, hba]) htm_pos.le hL
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (L / 2) * (meshStep n) ^ (2 * r + 2)) fun t ht ↦ ?_).trans ?_
  · rw [Set.uIoc_of_le hab.le] at ht
    have ht_icc : t ∈ subInterval n j := Set.Ioc_subset_Icc_self ht
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    exact (mul_le_mul (abs_eval_nodalPoly_le hn j ht_icc) (hdiff_le t ht_icc)
      (abs_nonneg _) (pow_nonneg (meshStep_nonneg n) _)).trans_eq (by ring)
  · rw [hba, abs_of_pos (meshStep_pos hn)]
    exact le_of_eq (by rw [show 2 * r + 3 = (2 * r + 2) + 1 by omega, pow_succ]; ring)

/-- Partition `[0, 1]` interval integral into a sum over the `n` mesh subintervals. -/
theorem integral_unitIcc_eq_sum_subInterval {n : ℕ} (hn : 1 ≤ n) {F : ℝ → ℝ}
    (hF : IntervalIntegrable F volume 0 1) :
    ∫ t in (0 : ℝ)..1, F t = ∑ j : Fin n, ∫ t in gridPt n j.1..gridPt n (j.1 + 1), F t := by
  have hpart : ∀ k ≤ n, ∫ t in (0 : ℝ)..gridPt n k, F t =
      ∑ j ∈ Finset.range k, ∫ t in gridPt n j..gridPt n (j + 1), F t := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have h0k : (0 : ℝ) ≤ gridPt n k := (gridPt_mem_Icc (by omega : k ≤ n)).1
      have hkk1 : gridPt n k ≤ gridPt n (k + 1) := (gridPt_lt_succ hn k).le
      have hk11 : gridPt n (k + 1) ≤ 1 := (gridPt_mem_Icc hk).2
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hF.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
          (Set.mem_uIcc.mpr (Or.inl ⟨h0k, hkk1.trans hk11⟩))))
        (hF.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨h0k, hkk1.trans hk11⟩))
          (Set.mem_uIcc.mpr (Or.inl ⟨h0k.trans hkk1, hk11⟩))))).symm
  rw [← gridPt_self hn, hpart n le_rfl, Finset.sum_range]

private lemma exists_smooth_piecewise_slice_off_cell {κ₁' κ₂' : ℝ × ℝ → ℝ}
    (hκ₁' : ContDiffOn ℝ 1 κ₁' omegaLower) (hκ₂' : ContDiffOn ℝ 1 κ₂' omegaUpper)
    {B : ℝ}
    (hbd0_lo : ∀ p ∈ omegaLower, |κ₁' p| ≤ B) (hbd0_hi : ∀ p ∈ omegaUpper, |κ₂' p| ≤ B)
    (hbd1_lo : ∀ p ∈ omegaLower, |partialDerivWithin2D 0 1 κ₁' omegaLower p| ≤ B)
    (hbd1_hi : ∀ p ∈ omegaUpper, |partialDerivWithin2D 0 1 κ₂' omegaUpper p| ≤ B)
    {n : ℕ} (_hn : 1 ≤ n) {s : ℝ} (hs : s ∈ unitIcc)
    {j : Fin n} (hs_not : s ∉ Set.Ioo (gridPt n j.1) (gridPt n (j.1 + 1))) :
    ∃ κ_s κ_s' : ℝ → ℝ,
      (∀ t ∈ Set.Ioo (gridPt n j.1) (gridPt n (j.1 + 1)),
        greensPiecewiseKernel κ₁' κ₂' s t = κ_s t) ∧
      ContinuousOn κ_s (subInterval n j) ∧
      (∀ t ∈ subInterval n j, |κ_s t| ≤ B) ∧
      (∀ t ∈ Set.Ioo (gridPt n j.1) (gridPt n (j.1 + 1)),
        HasDerivAt κ_s (κ_s' t) t ∧ |κ_s' t| ≤ B) := by
  simp only [Set.mem_Ioo, not_and_or, not_lt] at hs_not
  rcases hs_not with hs_le | hs_ge
  · refine ⟨fun t ↦ κ₂' (s, t), fun t ↦ partialDerivWithin2D 0 1 κ₂' omegaUpper (s, t),
      fun t ht ↦ greensPiecewiseKernel_of_gt κ₁' κ₂' (hs_le.trans_lt ht.1),
      hκ₂'.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht ↦ ⟨hs.1, hs_le.trans ht.1, (subInterval_subset j ht).2⟩),
      fun t ht ↦ hbd0_hi (s, t) ⟨hs.1, hs_le.trans ht.1, (subInterval_subset j ht).2⟩,
      fun t ht ↦ ⟨?_, hbd1_hi (s, t)
        ⟨hs.1, hs_le.trans ht.1.le, (subInterval_subset j (Set.Ioo_subset_Icc_self ht)).2⟩⟩⟩
    have hmem_open : ∀ u ∈ Set.Ioo (gridPt n j.1) (gridPt n (j.1 + 1)), (s, u) ∈ omegaUpper :=
      fun u hu ↦ ⟨hs.1, hs_le.trans hu.1.le, (subInterval_subset j (Set.Ioo_subset_Icc_self hu)).2⟩
    have hcurve : HasFDerivAt (fun u : ℝ ↦ (s, u))
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) t :=
      (hasFDerivAt_const s t).prodMk (hasFDerivAt_id t)
    have hfderiv := hκ₂'.differentiableOn one_ne_zero (s, t) (hmem_open t ht)
    have hcomp := (hfderiv.hasFDerivWithinAt.comp t hcurve.hasFDerivWithinAt hmem_open).hasFDerivAt
      (isOpen_Ioo.mem_nhds ht)
    convert hcomp.hasDerivAt using 1
    · rfl
    · dsimp only; rw [partialDerivWithin2D_def, iteratedFDerivWithin_one_apply]
      · have h0 : (0 : Fin (0 + 1)) = Fin.natAdd 0 0 := rfl
        rw [h0, Fin.append_right]; simp
      · exact uniqueDiffOn_omegaUpper.uniqueDiffWithinAt (hmem_open t ht)
  · refine ⟨fun t ↦ κ₁' (s, t), fun t ↦ partialDerivWithin2D 0 1 κ₁' omegaLower (s, t),
      fun t ht ↦ greensPiecewiseKernel_of_le κ₁' κ₂' ((Set.Ioo_subset_Icc_self ht).2.trans hs_ge),
      hκ₁'.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht ↦ ⟨(subInterval_subset j ht).1, ht.2.trans hs_ge, hs.2⟩),
      fun t ht ↦ hbd0_lo (s, t) ⟨(subInterval_subset j ht).1, ht.2.trans hs_ge, hs.2⟩,
      fun t ht ↦ ⟨?_, hbd1_lo (s, t)
        ⟨(subInterval_subset j (Set.Ioo_subset_Icc_self ht)).1, ht.2.le.trans hs_ge, hs.2⟩⟩⟩
    have hmem_open : ∀ u ∈ Set.Ioo (gridPt n j.1) (gridPt n (j.1 + 1)), (s, u) ∈ omegaLower :=
      fun u hu ↦ ⟨(subInterval_subset j (Set.Ioo_subset_Icc_self hu)).1, hu.2.le.trans hs_ge, hs.2⟩
    have hcurve : HasFDerivAt (fun u : ℝ ↦ (s, u))
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) t :=
      (hasFDerivAt_const s t).prodMk (hasFDerivAt_id t)
    have hfderiv := hκ₁'.differentiableOn one_ne_zero (s, t) (hmem_open t ht)
    have hcomp := (hfderiv.hasFDerivWithinAt.comp t hcurve.hasFDerivWithinAt hmem_open).hasFDerivAt
      (isOpen_Ioo.mem_nhds ht)
    convert hcomp.hasDerivAt using 1
    · rfl
    · dsimp only; rw [partialDerivWithin2D_def, iteratedFDerivWithin_one_apply]
      · have h0 : (0 : Fin (0 + 1)) = Fin.natAdd 0 0 := rfl
        rw [h0, Fin.append_right]; simp
      · exact uniqueDiffOn_omegaLower.uniqueDiffWithinAt (hmem_open t ht)

/-- Generalized `O(h^{2r+2})` integral remainder bound for any piecewise-`C^1` kernel
`greensPiecewiseKernel κ₁' κ₂'` paired against `x - Q_n x` when `x ∈ C^{2r+2}([0, 1])`. -/
theorem abs_integral_greensPiecewiseKernel_sub_interpProj_le {r : ℕ}
    {κ₁' κ₂' : ℝ × ℝ → ℝ}
    (hκ₁' : ContDiffOn ℝ 1 κ₁' omegaLower) (hκ₂' : ContDiffOn ℝ 1 κ₂' omegaUpper)
    {B : ℝ} (hB : 0 ≤ B)
    (hbd0_lo : ∀ p ∈ omegaLower, |κ₁' p| ≤ B) (hbd0_hi : ∀ p ∈ omegaUpper, |κ₂' p| ≤ B)
    (hbd1_lo : ∀ p ∈ omegaLower, |partialDerivWithin2D 0 1 κ₁' omegaLower p| ≤ B)
    (hbd1_hi : ∀ p ∈ omegaUpper, |partialDerivWithin2D 0 1 κ₂' omegaUpper p| ≤ B)
    {n : ℕ} (hn : 1 ≤ n) (x : C(unitIcc, ℝ))
    (hx : ContDiffOn ℝ (2 * r + 2) (fun t ↦ x (Set.projIcc 0 1 zero_le_one t)) unitIcc)
    {s : ℝ} (hs : s ∈ unitIcc) :
    |∫ t in (0 : ℝ)..1,
        greensPiecewiseKernel κ₁' κ₂' s t *
          (x (Set.projIcc 0 1 zero_le_one t) -
            interpProjFun n r hn (fun u ↦ x (Set.projIcc 0 1 zero_le_one u)) t)| ≤
      2 * B * normC2r2 r x * (meshStep n) ^ (2 * r + 2) := by
  let f : ℝ → ℝ := fun t ↦ x (Set.projIcc 0 1 zero_le_one t)
  obtain ⟨f_ext, hf_ext_cd, hf_ext_iter⟩ := exists_contDiff_extend_unitIcc hx
  have hf_ext_eq : ∀ t ∈ unitIcc, f_ext t = f t := fun t ht ↦ by
    have h0 := hf_ext_iter 0 (Nat.zero_le _) t ht
    rwa [iteratedDeriv_zero, iteratedDerivWithin_zero] at h0
  have hf_ext_2r1 : ContDiff ℝ (2 * r + 1) f_ext :=
    hf_ext_cd.of_le (by exact_mod_cast (by omega : 2 * r + 1 ≤ 2 * r + 2))
  have hmemLp : MeasureTheory.MemLp f ⊤ (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    memLp_top_of_bound (x.continuous.comp continuous_projIcc).aestronglyMeasurable ‖x‖
      (.of_forall fun _ ↦ ContinuousMap.norm_coe_le_norm x _)
  have hq_ae : (interpProjLInf n r hn (hmemLp.toLp f) : ℝ → ℝ) =ᵐ[unitMeasure]
      interpProjFun n r hn f := by
    rw [unitMeasure_def]
    exact interpProjLInf_eq_of_continuousOn n r hn
      (x.continuous.comp continuous_projIcc).continuousOn hmemLp
  have hK_bd : ∀ t ∈ unitIcc, |greensPiecewiseKernel κ₁' κ₂' s t| ≤ B := by
    intro t ht
    rcases le_total t s with hts | hst
    · rw [greensPiecewiseKernel_of_le κ₁' κ₂' hts]
      exact hbd0_lo (s, t) ⟨ht.1, hts, hs.2⟩
    · rcases eq_or_lt_of_le hst with rfl | hlt
      · rw [greensPiecewiseKernel_diag]
        exact hbd0_lo (s, s) ⟨hs.1, le_rfl, hs.2⟩
      · rw [greensPiecewiseKernel_of_gt κ₁' κ₂' hlt]
        exact hbd0_hi (s, t) ⟨hs.1, hlt.le, ht.2⟩
  have hK_int : IntervalIntegrable (fun t ↦ greensPiecewiseKernel κ₁' κ₂' s t) volume 0 1 := by
    have h1 : IntervalIntegrable (fun t ↦ κ₁' (s, t)) volume 0 s :=
      (hκ₁'.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ by
          rw [Set.uIcc_of_le hs.1] at ht
          exact ⟨ht.1, ht.2, hs.2⟩).intervalIntegrable
    have h2 : IntervalIntegrable (fun t ↦ κ₂' (s, t)) volume s 1 :=
      (hκ₂'.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ by
          rw [Set.uIcc_of_le hs.2] at ht
          exact ⟨hs.1, ht.1, ht.2⟩).intervalIntegrable
    have hae1 : (fun t ↦ κ₁' (s, t)) =ᵐ[volume.restrict (Ι 0 s)]
        (fun t ↦ greensPiecewiseKernel κ₁' κ₂' s t) :=
      (ae_restrict_iff' measurableSet_uIoc).mpr (.of_forall fun t ht ↦ by
        rw [Set.uIoc_of_le hs.1] at ht
        exact (greensPiecewiseKernel_of_le κ₁' κ₂' ht.2).symm)
    have hae2 : (fun t ↦ κ₂' (s, t)) =ᵐ[volume.restrict (Ι s 1)]
        (fun t ↦ greensPiecewiseKernel κ₁' κ₂' s t) :=
      (ae_restrict_iff' measurableSet_uIoc).mpr (.of_forall fun t ht ↦ by
        rw [Set.uIoc_of_le hs.2] at ht
        exact (greensPiecewiseKernel_of_gt κ₁' κ₂' ht.1).symm)
    exact (h1.congr_ae hae1).trans (h2.congr_ae hae2)
  have hdiff_bdd : ∃ M_d : ℝ, ∀ t ∈ unitIcc, |f t - interpProjFun n r hn f t| ≤ M_d := by
    let cellBd : Fin n → ℝ := fun j ↦
      sSup ((fun t ↦ |(subInterpPoly n r j f).eval t|) '' subInterval n j)
    refine ⟨‖x‖ + (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ cellBd,
      fun t ht ↦ ?_⟩
    obtain ⟨j, hj, -⟩ := exists_unique_mem_subIntervalPart hn ht
    rw [interpProjFun_eq_eval_subInterpPoly f hj]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · simpa [f, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm x _
    · have hbdd : BddAbove ((fun u ↦ |(subInterpPoly n r j f).eval u|) '' subInterval n j) :=
        (isCompact_Icc.image_of_continuousOn
          (subInterpPoly n r j f).continuous.continuousOn.abs).bddAbove
      exact (le_csSup hbdd ⟨t, subIntervalPart_subset_subInterval hn j hj, rfl⟩).trans
        (Finset.le_sup' cellBd (Finset.mem_univ j))
  have hint_tot : IntervalIntegrable
      (fun t ↦ greensPiecewiseKernel κ₁' κ₂' s t * (f t - interpProjFun n r hn f t))
      volume 0 1 := by
    obtain ⟨M_d, hM_d⟩ := hdiff_bdd
    have hf_int : IntervalIntegrable f volume 0 1 :=
      (x.continuous.comp continuous_projIcc).intervalIntegrable 0 1
    have hq_int : IntervalIntegrable (interpProjFun n r hn f) volume 0 1 := by
      have h_int_icc : IntegrableOn (interpProjLInf n r hn (hmemLp.toLp f)) (Set.Icc 0 1) volume :=
        (Lp.memLp (interpProjLInf n r hn (hmemLp.toLp f))).integrable le_top
      have hu_int : IntervalIntegrable (interpProjLInf n r hn (hmemLp.toLp f)) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
          (h_int_icc.mono_set Set.Ioc_subset_Icc_self)
      have hq_ae' :
          (interpProjLInf n r hn (hmemLp.toLp f) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc 0 1)]
            interpProjFun n r hn f := by
        rwa [unitMeasure_def] at hq_ae
      have hae_ioc : (interpProjLInf n r hn (hmemLp.toLp f) : ℝ → ℝ) =ᵐ[volume.restrict (Ι 0 1)]
          interpProjFun n r hn f := by
        rw [Set.uIoc_of_le zero_le_one]
        exact ae_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) hq_ae'
      exact hu_int.congr_ae hae_ioc
    refine ⟨(hf_int.sub hq_int).1.bdd_mul (c := B) hK_int.1.aestronglyMeasurable ?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs]
      exact hK_bd t (Set.Ioc_subset_Icc_self ht)
    · rw [Set.Ioc_eq_empty (not_lt.mpr zero_le_one)]
      exact integrableOn_empty
  have hq_piece : ∀ j : Fin n, ∀ t ∈ subIntervalPart n hn j,
      f t - interpProjFun n r hn f t =
        (nodalPoly n r j).eval t *
          Lagrange.hermiteGenocchi (2 * r + 1) f_ext (Fin.snoc (collocNode n r j) t) := by
    intro j t ht
    have hpoly_eq : subInterpPoly n r j f = subInterpPoly n r j f_ext := by
      rw [subInterpPoly_def, subInterpPoly_def]
      congr 1; funext i
      exact (hf_ext_eq _ (collocNode_mem_Icc hn j i)).symm
    have hfeq : f t - interpProjFun n r hn f t = f_ext t - interpProjFun n r hn f_ext t := by
      rw [hf_ext_eq t (subIntervalPart_subset_Icc hn j ht),
        interpProjFun_eq_eval_subInterpPoly f ht,
        interpProjFun_eq_eval_subInterpPoly f_ext ht, hpoly_eq]
    rw [hfeq]
    exact sub_interpProjFun_eq_nodalPoly_mul_hermiteGenocchi n r hn j hf_ext_2r1 ht
  rw [integral_unitIcc_eq_sum_subInterval hn hint_tot]
  obtain ⟨i, hi_part, _⟩ := exists_unique_mem_subIntervalPart hn hs
  have hNx : 0 ≤ normC2r2 r x := normC2r2_nonneg r x
  have hf_ext_bd : ∀ q ≤ 2 * r + 2, ∀ t ∈ unitIcc, |iteratedDeriv q f_ext t| ≤ normC2r2 r x :=
    fun q hq t ht ↦ by
      rw [hf_ext_iter q hq t ht]
      exact abs_iteratedDerivWithin_le_normC2r2 hx hq ht
  let H : Fin n → ℝ → ℝ := fun j t ↦
    Lagrange.hermiteGenocchi (2 * r + 1) f_ext (Fin.snoc (collocNode n r j) t)
  have hH_bd : ∀ j : Fin n, ∀ t ∈ subInterval n j, |H j t| ≤ normC2r2 r x := fun j t ht ↦
    abs_hermiteGenocchi_colloc_le hn j hf_ext_2r1
      (fun u hu ↦ hf_ext_bd (2 * r + 1) (by omega) u (subInterval_subset j hu)) ht
  have h_diag_cell : |∫ t in gridPt n i.1..gridPt n (i.1 + 1),
      greensPiecewiseKernel κ₁' κ₂' s t * (f t - interpProjFun n r hn f t)| ≤
      B * normC2r2 r x * (meshStep n) ^ (2 * r + 2) := by
    have hab := (gridPt_lt_succ hn i.1).le
    have hcongr : ∫ t in gridPt n i.1..gridPt n (i.1 + 1),
        greensPiecewiseKernel κ₁' κ₂' s t * (f t - interpProjFun n r hn f t) =
        ∫ t in gridPt n i.1..gridPt n (i.1 + 1),
          greensPiecewiseKernel κ₁' κ₂' s t * ((nodalPoly n r i).eval t * H i t) := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [hq_piece i t (Ioc_subset_subIntervalPart hn i ht)]
    rw [hcongr, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := B * normC2r2 r x * (meshStep n) ^ (2 * r + 1)) fun t ht ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le hab] at ht
      have ht_icc : t ∈ subInterval n i := Set.Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 := mul_le_mul (hK_bd t (subInterval_subset i ht_icc))
        (mul_le_mul (abs_eval_nodalPoly_le (r := r) hn i ht_icc) (hH_bd i t ht_icc)
          (abs_nonneg _) (pow_nonneg (meshStep_nonneg n) _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hB
      exact h1.trans_eq (by ring)
    · rw [gridPt_succ, add_sub_cancel_left, abs_of_pos (meshStep_pos hn)]
      exact le_of_eq (by rw [show 2 * r + 2 = (2 * r + 1) + 1 by omega, pow_succ]; ring)
  have h_off_cell : ∀ j : Fin n, j ≠ i →
      |∫ t in gridPt n j.1..gridPt n (j.1 + 1),
        greensPiecewiseKernel κ₁' κ₂' s t * (f t - interpProjFun n r hn f t)| ≤
        B * normC2r2 r x * (meshStep n) ^ (2 * r + 3) := by
    intro j hji
    have hs_not_part : s ∉ subIntervalPart n hn j := Set.disjoint_left.mp
      (pairwiseDisjoint_subIntervalPart hn (Set.mem_univ i) (Set.mem_univ j) hji.symm) hi_part
    have hs_not_oo : s ∉ Set.Ioo (gridPt n j.1) (gridPt n (j.1 + 1)) :=
      fun h ↦ hs_not_part (Ioo_subset_subIntervalPart hn j h)
    obtain ⟨κ_s, κ_s', hκ_eq, hκ_cont, hκ_bd, hκ_deriv⟩ :=
      exists_smooth_piecewise_slice_off_cell hκ₁' hκ₂' hbd0_lo hbd0_hi hbd1_lo hbd1_hi hn hs
        hs_not_oo
    have hab := (gridPt_lt_succ hn j.1).le
    have hcongr : ∫ t in gridPt n j.1..gridPt n (j.1 + 1),
        greensPiecewiseKernel κ₁' κ₂' s t * (f t - interpProjFun n r hn f t) =
        ∫ t in gridPt n j.1..gridPt n (j.1 + 1),
          (nodalPoly n r j).eval t * (κ_s t * H j t) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne_b : ∀ᵐ t ∂volume, t ≠ gridPt n (j.1 + 1) := ae_iff.mpr (by simp)
      filter_upwards [hne_b] with t htb ht
      rw [Set.uIoc_of_le hab] at ht
      have ht_oo : t ∈ Set.Ioo (gridPt n j.1) (gridPt n (j.1 + 1)) :=
        ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
      rw [hq_piece j t (Ioo_subset_subIntervalPart hn j ht_oo), hκ_eq t ht_oo]
      ring
    rw [hcongr]
    let H' : ℝ → ℝ := fun t ↦ Lagrange.hermiteGenocchi (2 * r + 2) f_ext
      (Fin.snoc (Fin.snoc (collocNode n r j) t) t)
    have hH_cont : ContinuousOn (H j) (subInterval n j) := fun t _ ↦
      (hasDerivAt_hermiteGenocchi_colloc j hf_ext_cd t).continuousAt.continuousWithinAt
    have hmid := abs_integral_nodalPoly_mul_le (r := r) hn j
      (g := fun t ↦ κ_s t * H j t) (g' := fun t ↦ κ_s' t * H j t + κ_s t * H' t)
      (hκ_cont.mul hH_cont)
      (fun t ht ↦ (hκ_deriv t ht).1.mul (hasDerivAt_hermiteGenocchi_colloc j hf_ext_cd t))
      (L := 2 * B * normC2r2 r x) (by positivity)
      (fun t ht ↦ by
        have ht_icc := Set.Ioo_subset_Icc_self ht
        have h1 : |κ_s' t * H j t| ≤ B * normC2r2 r x := by
          rw [abs_mul]; exact mul_le_mul (hκ_deriv t ht).2 (hH_bd j t ht_icc) (abs_nonneg _) hB
        have h2 : |κ_s t * H' t| ≤ B * normC2r2 r x := by
          rw [abs_mul]
          exact mul_le_mul (hκ_bd t ht_icc)
            (abs_deriv_hermiteGenocchi_colloc_le hn j hf_ext_cd
              (fun u hu ↦ hf_ext_bd (2 * r + 2) le_rfl u (subInterval_subset j hu)) ht_icc)
            (abs_nonneg _) hB
        exact (abs_add_le _ _).trans (by linarith))
    refine hmid.trans_eq (by ring)
  have hsum_split : (∑ j : Fin n, |∫ t in gridPt n j.1..gridPt n (j.1 + 1),
      greensPiecewiseKernel κ₁' κ₂' s t * (f t - interpProjFun n r hn f t)|) =
      |∫ t in gridPt n i.1..gridPt n (i.1 + 1),
        greensPiecewiseKernel κ₁' κ₂' s t * (f t - interpProjFun n r hn f t)| +
      ∑ j ∈ Finset.univ.erase i, |∫ t in gridPt n j.1..gridPt n (j.1 + 1),
        greensPiecewiseKernel κ₁' κ₂' s t * (f t - interpProjFun n r hn f t)| :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
  have herase_le : (∑ j ∈ Finset.univ.erase i, |∫ t in gridPt n j.1..gridPt n (j.1 + 1),
      greensPiecewiseKernel κ₁' κ₂' s t * (f t - interpProjFun n r hn f t)|) ≤
      B * normC2r2 r x * (meshStep n) ^ (2 * r + 2) := by
    refine (Finset.sum_le_sum fun j hj ↦ h_off_cell j (Finset.ne_of_mem_erase hj)).trans ?_
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hcard : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hn_mul : (n : ℝ) * meshStep n = 1 := by
      rw [meshStep_def]; exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega))
    calc ((n - 1 : ℕ) : ℝ) * (B * normC2r2 r x * (meshStep n) ^ (2 * r + 3))
        ≤ (n : ℝ) * (B * normC2r2 r x * (meshStep n) ^ (2 * r + 3)) :=
          mul_le_mul_of_nonneg_right hcard
            (mul_nonneg (mul_nonneg hB hNx) (pow_nonneg (meshStep_nonneg n) _))
      _ = ((n : ℝ) * meshStep n) * (B * normC2r2 r x * (meshStep n) ^ (2 * r + 2)) := by
          rw [show 2 * r + 3 = (2 * r + 2) + 1 by omega, pow_succ]; ring
      _ = B * normC2r2 r x * (meshStep n) ^ (2 * r + 2) := by
          rw [hn_mul, one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [hsum_split]
  linarith [h_diag_cell, herase_le]

end Papers.arxiv_2602_16191

end
