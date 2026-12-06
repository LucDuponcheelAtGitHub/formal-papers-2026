module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehvish Sultan, Amjad Husssain, Babar
   Sultan, Tariq Mahmood, "Atomic decomposition of anisotropic Herz-Amalgam spaces and
   boundedness of sublinear operators", arXiv:2607.01260, https://arxiv.org/abs/2607.01260.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01260.Defs

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Additional Counterexamples for Definition 2.1 and Lemma 2.4

This module constructs two explicit counterexamples on `(ℝ, volume)` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. `Papers.arxiv_2607_01260.exists_counterexample_centralBlock_decomp_not_memWeightedAmalgam`:
   for `α > 0`, an `\ell^r` series of central `(\alpha, (L^p_w, L^q_v)_t)`-blocks satisfying
   Theorem 3.2 need not lie in the global Wiener amalgam space `(L^p_w, L^q_v)_t`, showing
   that Definition 2.1's global clause `f ∈ (L^p_w, L^q_v)_t` (`article__23_.tex:300`) is
   incompatible with Theorem 3.2 (`article__23_.tex:404--486`) unless omitted from
   `MemAnisoHerzAmalgam`.
2. `Papers.arxiv_2607_01260.exists_counterexample_anisoBall_dual_norm_product_without_duality`:
   Lemma 2.4 (`article__23_.tex:366--386`) fails under the averaging-operator hypothesis alone
   when associate-space duality / dual-weight local integrability fails, even when `w = 1`
   (with `C_w = 1`), `v` is bounded, measurable, everywhere positive and finite, and the
   averaging-operator bound holds with constant `1` on every anisotropic ball `B_k`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Topology

public section

namespace Papers.arxiv_2607_01260

section SharedDyadicDilation

private noncomputable def dyadicDilationReal' : ExpansiveDilation ℝ where
  toLinearEquiv := LinearEquiv.smulOfNeZero ℝ ℝ (2 : ℝ) (by norm_num)
  ellipsoid := Metric.ball (0 : ℝ) 1
  expansiveFactor := 2
  doublingStep := 1
  isOpen_ellipsoid := Metric.isOpen_ball
  isBounded_ellipsoid := Metric.isBounded_ball
  zero_mem_ellipsoid := Metric.mem_ball_self zero_lt_one
  ellipsoid_symmetric := by intro x hx; simpa [Metric.mem_ball] using hx
  ellipsoid_convex := convex_ball (0 : ℝ) 1
  one_lt_expansiveFactor := one_lt_two
  ellipsoid_subset_smul := by
    intro x hx
    refine ⟨(1 / 2 : ℝ) * x, ?_, by ring⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx ⊢
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  smul_ellipsoid_subset_image := by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  one_le_doublingStep := le_rfl
  add_ellipsoid_subset_iterate := by
    intro x y hx hy
    refine ⟨(1 / 2 : ℝ) * (x + y), ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx hy ⊢
      have habs : |(1 / 2 : ℝ) * (x + y)| ≤ (1 / 2 : ℝ) * (|x| + |y|) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact mul_le_mul_of_nonneg_left (abs_add_le x y) (by norm_num)
      linarith
    · simp only [pow_one, LinearEquiv.smulOfNeZero_apply]; ring
  one_lt_abs_det := by
    have hlin :
        ((LinearEquiv.smulOfNeZero ℝ ℝ (2 : ℝ) (by norm_num) : ℝ ≃ₗ[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) =
          (2 : ℝ) • LinearMap.id := by ext; simp
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one,
      abs_of_pos two_pos]
    exact one_lt_two

private lemma dyadicDilationReal'_base : dyadicDilationReal'.base = 2 := by
  have hlin :
      ((LinearEquiv.smulOfNeZero ℝ ℝ (2 : ℝ) (by norm_num) : ℝ ≃ₗ[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) =
        (2 : ℝ) • LinearMap.id := by ext; simp
  rw [ExpansiveDilation.base_def]
  change |LinearMap.det ((LinearEquiv.smulOfNeZero ℝ ℝ (2 : ℝ) _ : ℝ ≃ₗ[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ)| = 2
  rw [hlin, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one,
    abs_of_pos two_pos]

private lemma dyadicDilationReal'_pow_nat (n : ℕ) (x : ℝ) :
    (dyadicDilationReal'.toLinearEquiv ^ n) x = (2 : ℝ) ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    change (2 : ℝ) * ((2 : ℝ) ^ n * x) = (2 : ℝ) ^ (n + 1) * x
    rw [pow_succ']; ring

private lemma dyadicDilationReal'_zpow (k : ℤ) (x : ℝ) :
    (dyadicDilationReal'.toLinearEquiv ^ k) x = (2 : ℝ) ^ k * x := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, dyadicDilationReal'_pow_nat, zpow_natCast]
  | negSucc n =>
    rw [zpow_negSucc]
    change (dyadicDilationReal'.toLinearEquiv ^ (n + 1)).symm x = _
    rw [LinearEquiv.symm_apply_eq, dyadicDilationReal'_pow_nat, Int.negSucc_eq, zpow_neg,
      ← mul_assoc]
    have hpow : (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ ((n + 1 : ℕ) : ℤ))⁻¹ = 1 := by
      rw [zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)]
    push_cast at hpow ⊢; rw [hpow, one_mul]

private lemma dyadicDilationReal'_mem_ball_iff (k : ℤ) (x : ℝ) :
    x ∈ dyadicDilationReal'.ball k ↔ |x| < (2 : ℝ) ^ k := by
  have hell : dyadicDilationReal'.ellipsoid = Metric.ball (0 : ℝ) 1 := rfl
  rw [ExpansiveDilation.mem_ball_iff, dyadicDilationReal'_zpow, hell, Metric.mem_ball,
    Real.dist_eq, sub_zero, abs_mul, zpow_neg,
    abs_of_pos (inv_pos.mpr (zpow_pos two_pos k)), ← div_eq_inv_mul,
    div_lt_one (zpow_pos two_pos k)]

private lemma Ioo_pow_subset_dyadicDilationReal'_shell (k : ℤ) :
    Set.Ioo ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k) ⊆ dyadicDilationReal'.shell k := fun x hx ↦ by
  have hx_pos : 0 < x := (zpow_pos two_pos (k - 1)).trans hx.1
  rw [ExpansiveDilation.mem_shell_iff, dyadicDilationReal'_mem_ball_iff,
    dyadicDilationReal'_mem_ball_iff, abs_of_pos hx_pos, not_lt]
  exact ⟨hx.2, hx.1.le⟩

end SharedDyadicDilation

/-! ### 1. Definition 2.1 Global Amalgam Clause Tension When `α > 0` -/

section Def21TensionCounterexample

private noncomputable def cexShellSet (k : ℤ) : Set ℝ :=
  Set.Ioo ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k)

private noncomputable def cexPosAlphaBlock (k : ℤ) (x : ℝ) : ℝ :=
  if k ≤ 0 then (2 : ℝ) ^ (-(k : ℝ)) * (cexShellSet k).indicator (fun _ ↦ (1 : ℝ)) x else 0

private noncomputable def cexPosAlphaCoeff (k : ℤ) : ℝ :=
  if k ≤ 0 then (2 : ℝ) ^ ((k : ℝ) / 4) else 0

private noncomputable def cexPosAlphaFunc (x : ℝ) : ℝ :=
  ∑' k : ℤ, cexPosAlphaCoeff k • cexPosAlphaBlock k x

private lemma pairwiseDisjoint_cexShellSet :
    Pairwise (fun i j : ℤ ↦ Disjoint (cexShellSet i) (cexShellSet j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hpow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (j - 1) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith [hxi.2, hxj.1]
  · have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (i - 1) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith [hxj.2, hxi.1]

private lemma measurable_cexPosAlphaBlock (k : ℤ) : Measurable (cexPosAlphaBlock k) := by
  unfold cexPosAlphaBlock
  split_ifs
  · exact measurable_const.mul (measurable_const.indicator measurableSet_Ioo)
  · exact measurable_zero

private lemma eWeightedAmalgamNorm_cexShellSet_indicator_le {k : ℤ} (hk : k ≤ 0) :
    eWeightedAmalgamNorm volume 1 1 2 2 1
      ((cexShellSet k).indicator (fun _ ↦ (1 : ℝ))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) := by
  have hsub1 : cexShellSet k ⊆ Metric.ball (0 : ℝ) 1 := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_pos ((zpow_pos two_pos (k - 1)).trans hy.1)]
    exact hy.2.trans_le (zpow_le_one_of_nonpos₀ (by norm_num) hk)
  have hmeas_ind : AEStronglyMeasurable ((cexShellSet k).indicator (fun _ ↦ (1 : ℝ))) volume :=
    (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable
  have hvol_shell : volume (cexShellSet k) = ENNReal.ofReal ((2 : ℝ) ^ (k - 1)) := by
    rw [cexShellSet, Real.volume_Ioo]
    congr 1
    rw [zpow_sub₀ two_ne_zero, zpow_one]
    ring
  have havg_le : ∀ z : ℝ,
      weightedLocalLpAvg volume 1 2 1 ((cexShellSet k).indicator (fun _ ↦ (1 : ℝ))) z ≤
        (Metric.ball (0 : ℝ) 2).indicator
          (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2 - 1))) z := by
    intro z
    by_cases hz : z ∈ Metric.ball (0 : ℝ) 2
    · rw [Set.indicator_of_mem hz, weightedLocalLpAvg_apply, withDensity_one, Real.volume_ball,
        ENNReal.toReal_ofNat]
      have hlp_le :
          eLpNorm ((cexShellSet k).indicator (fun _ ↦ (1 : ℝ))) 2
            (volume.restrict (Metric.ball z 1)) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (((k - 1 : ℤ) : ℝ) / 2)) := by
        calc eLpNorm ((cexShellSet k).indicator (fun _ ↦ (1 : ℝ))) 2
              (volume.restrict (Metric.ball z 1))
            ≤ eLpNorm ((cexShellSet k).indicator (fun _ ↦ (1 : ℝ))) 2 volume :=
              eLpNorm_mono_measure _ Measure.restrict_le_self
          _ = (volume (cexShellSet k)) ^ (1 / (2 : ℝ)) := by
              change eLpNorm _ ((2 : ℝ≥0) : ℝ≥0∞) _ = _
              rw [cexShellSet, eLpNorm_indicator_const measurableSet_Ioo.nullMeasurableSet
                (by norm_num) ENNReal.coe_ne_top]
              simp
          _ = ENNReal.ofReal ((2 : ℝ) ^ (((k - 1 : ℤ) : ℝ) / 2)) := by
              rw [hvol_shell, ENNReal.ofReal_rpow_of_nonneg (zpow_nonneg two_pos.le _)
                (by norm_num), ← Real.rpow_intCast, ← Real.rpow_mul two_pos.le, mul_one_div]
      have htwo_ball : (ENNReal.ofReal (2 * 1)) ^ (-1 / (2 : ℝ)) =
          ENNReal.ofReal ((2 : ℝ) ^ (-1 / (2 : ℝ))) := by
        rw [mul_one, ENNReal.ofReal_ofNat, ← ENNReal.ofReal_rpow_of_pos two_pos,
          ENNReal.ofReal_ofNat]
      rw [htwo_ball]
      calc ENNReal.ofReal ((2 : ℝ) ^ (-1 / (2 : ℝ))) *
            eLpNorm ((cexShellSet k).indicator (fun _ ↦ (1 : ℝ))) 2
              (volume.restrict (Metric.ball z 1))
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (-1 / (2 : ℝ))) *
              ENNReal.ofReal ((2 : ℝ) ^ (((k - 1 : ℤ) : ℝ) / 2)) :=
            mul_le_mul_right hlp_le _
        _ = ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2 - 1)) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _), ← Real.rpow_add two_pos]
            congr 2; push_cast; ring
    · rw [Set.indicator_of_notMem hz, weightedLocalLpAvg_apply, withDensity_one]
      have hdisj : Disjoint (Metric.ball z 1) (cexShellSet k) := by
        rw [Set.disjoint_left]; intro y hyz hyk; apply hz
        have hy1 := hsub1 hyk; rw [Metric.mem_ball] at hyz hy1 ⊢
        calc dist z 0 ≤ dist z y + dist y 0 := dist_triangle z y 0
          _ < 1 + 1 := add_lt_add (dist_comm y z ▸ hyz) hy1
          _ = 2 := by norm_num
      have hae :
          (cexShellSet k).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[volume.restrict (Metric.ball z 1)]
            (0 : ℝ → ℝ) := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball]
        exact Filter.Eventually.of_forall fun y hy ↦ by simp [Set.disjoint_left.mp hdisj hy]
      rw [eLpNorm_congr_ae hae, eLpNorm_zero, mul_zero]
  calc eWeightedAmalgamNorm volume 1 1 2 2 1
        ((cexShellSet k).indicator (fun _ ↦ (1 : ℝ)))
      ≤ eLpNorm ((Metric.ball (0 : ℝ) 2).indicator
          (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2 - 1)))) 2 (volume.withDensity 1) := by
        rw [eWeightedAmalgamNorm_def]
        exact eLpNorm_mono_eNorm
          (aestronglyMeasurable_weightedLocalLpAvg measurable_const 1 2 1 hmeas_ind) havg_le
    _ = ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2 - 1)) *
          (volume (Metric.ball (0 : ℝ) 2)) ^ (1 / (2 : ℝ)) := by
        rw [withDensity_one]
        change eLpNorm _ ((2 : ℝ≥0) : ℝ≥0∞) _ = _
        rw [eLpNorm_indicator_const measurableSet_ball.nullMeasurableSet
          (by norm_num) ENNReal.coe_ne_top]
        simp
    _ = ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) := by
        rw [Real.volume_ball]
        have h4 : ENNReal.ofReal (2 * (2 : ℝ)) ^ (1 / (2 : ℝ)) =
            ENNReal.ofReal ((2 : ℝ) ^ (1 : ℝ)) := by
          rw [show (2 * (2 : ℝ)) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
            ENNReal.ofReal_rpow_of_pos (p := (1 / (2 : ℝ))) (by norm_num),
            ← Real.rpow_mul two_pos.le, show (2 : ℝ) * (1 / (2 : ℝ)) = 1 by norm_num]
        rw [h4, ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _),
          ← Real.rpow_add two_pos]
        congr 2; ring

private lemma isCentralBlock_cexPosAlphaBlock (k : ℤ) :
    IsCentralBlock dyadicDilationReal' volume 1 1 (1 / 2) 2 2 1 k (cexPosAlphaBlock k) := by
  by_cases hk : k ≤ 0
  · refine ⟨(measurable_cexPosAlphaBlock k).aestronglyMeasurable.mono_ac
        (withDensity_absolutelyContinuous _ _), ?_, ?_⟩
    · intro x hx
      unfold cexPosAlphaBlock at hx
      simp only [hk, ↓reduceIte, Function.mem_support, ne_eq, mul_eq_zero, not_or] at hx
      have hx_mem : x ∈ cexShellSet k := by
        by_contra hnot
        exact hx.2 (Set.indicator_of_notMem hnot _)
      exact dyadicDilationReal'.shell_subset_ball k
        (Ioo_pow_subset_dyadicDilationReal'_shell k hx_mem)
    · have hsmul : cexPosAlphaBlock k =
          (2 : ℝ) ^ (-(k : ℝ)) • (cexShellSet k).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x; simp [cexPosAlphaBlock, hk, smul_eq_mul]
      rw [hsmul, eWeightedAmalgamNorm_const_smul, Real.eNorm_eq_ofReal_abs,
        abs_of_pos (Real.rpow_pos_of_pos two_pos _)]
      refine (mul_le_mul_right (eWeightedAmalgamNorm_cexShellSet_indicator_le hk) _).trans_eq ?_
      rw [dyadicDilationReal'_base, ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _),
        ← Real.rpow_add two_pos]
      congr 2; ring
  · have hzero : cexPosAlphaBlock k = 0 := by ext x; simp [cexPosAlphaBlock, hk]
    rw [hzero]
    exact IsCentralBlock.zero dyadicDilationReal' volume 1 1 (1 / 2) 2 2 1 k

private lemma tsum_cexPosAlphaCoeff_lt_top :
    (∑' k : ℤ, ENNReal.ofReal (|cexPosAlphaCoeff k| ^ (1 : ℝ))) < ∞ := by
  have hterm : ∀ k : ℤ, ENNReal.ofReal (|cexPosAlphaCoeff k| ^ (1 : ℝ)) =
      if k ≤ 0 then ENNReal.ofReal (((2 : ℝ) ^ (-1 / 4 : ℝ)) ^ (-k).toNat) else 0 := by
    intro k
    by_cases hk : k ≤ 0
    · simp only [cexPosAlphaCoeff, hk, ↓reduceIte, Real.rpow_one,
        abs_of_pos (Real.rpow_pos_of_pos two_pos _)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
        show ((-k).toNat : ℝ) = -(k : ℝ) by
          have : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this]
      ring_nf
    · simp [cexPosAlphaCoeff, hk]
  simp_rw [hterm]
  rw [← (CompleteLattice.summable.tsum_add_tsum_compl CompleteLattice.summable
    (s := {k : ℤ | k ≤ 0}))]
  have hcompl :
      (∑' k : ↑({k : ℤ | k ≤ 0}ᶜ),
        (if k.1 ≤ 0 then ENNReal.ofReal (((2 : ℝ) ^ (-1 / 4 : ℝ)) ^ (-k.1).toNat) else 0)) = 0 := by
    refine tsum_eq_zero_iff.mpr fun k ↦ ?_
    have hk : ¬ k.1 ≤ 0 := k.2
    simp [hk]
  have hneg :
      (∑' k : ↑{k : ℤ | k ≤ 0},
        (if k.1 ≤ 0 then ENNReal.ofReal (((2 : ℝ) ^ (-1 / 4 : ℝ)) ^ (-k.1).toNat) else 0)) < ∞ := by
    let e : ℕ ≃ ↑{k : ℤ | k ≤ 0} :=
      { toFun := fun n ↦ ⟨-(n : ℤ), by simp⟩
        invFun := fun k ↦ (-k.1).toNat
        left_inv := fun n ↦ by simp
        right_inv := fun k ↦ by
          ext; dsimp
          have hk : k.1 ≤ 0 := k.2
          rw [Int.toNat_of_nonneg (by omega : 0 ≤ -k.1), neg_neg] }
    rw [← e.tsum_eq]
    have hgeom : (∑' n : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-1 / 4 : ℝ)) ^ n)) < ∞ := by
      have hlt : (2 : ℝ) ^ (-1 / 4 : ℝ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
      have hnonneg : 0 ≤ (2 : ℝ) ^ (-1 / 4 : ℝ) := Real.rpow_nonneg two_pos.le _
      simp_rw [ENNReal.ofReal_pow hnonneg, ENNReal.tsum_geometric]
      exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hlt))
    convert hgeom using 1
    refine tsum_congr fun n ↦ ?_
    have hn : -(n : ℤ) ≤ 0 := by omega
    simp [e, hn]
  rw [add_comm, hcompl, zero_add]
  exact hneg

private lemma cexPosAlphaFunc_eq_of_mem {k : ℤ} {x : ℝ} (hx : x ∈ cexShellSet k) :
    cexPosAlphaFunc x = cexPosAlphaCoeff k * cexPosAlphaBlock k x := by
  unfold cexPosAlphaFunc
  rw [tsum_eq_single k]
  · simp [smul_eq_mul]
  · intro j hjk
    by_cases hj : j ≤ 0
    · have hnot : x ∉ cexShellSet j :=
        Set.disjoint_left.mp (pairwiseDisjoint_cexShellSet hjk.symm) hx
      simp [cexPosAlphaBlock, hj, hnot]
    · simp [cexPosAlphaBlock, hj]

private lemma cexPosAlphaFunc_eq_zero_of_notMem {x : ℝ} (hx : ∀ k : ℤ, k ≤ 0 → x ∉ cexShellSet k) :
    cexPosAlphaFunc x = 0 := by
  unfold cexPosAlphaFunc
  have hzero : ∀ k : ℤ, cexPosAlphaCoeff k • cexPosAlphaBlock k x = 0 := fun k ↦ by
    by_cases hk : k ≤ 0
    · simp [cexPosAlphaBlock, hk, hx k hk]
    · simp [cexPosAlphaBlock, hk]
  simp_rw [hzero, tsum_zero]

private lemma measurable_cexPosAlphaFunc : Measurable cexPosAlphaFunc := by
  let S : ℕ → ℝ → ℝ := fun N x ↦
    ∑ k ∈ Finset.Icc (-(N : ℤ)) 0, cexPosAlphaCoeff k • cexPosAlphaBlock k x
  have hS_meas : ∀ N : ℕ, Measurable (S N) := fun N ↦
    Finset.measurable_sum _ fun k _ ↦
      (measurable_cexPosAlphaBlock k).const_smul (cexPosAlphaCoeff k)
  have htend : ∀ x : ℝ,
      Filter.Tendsto (fun N ↦ S N x) Filter.atTop (𝓝 (cexPosAlphaFunc x)) := by
    intro x
    by_cases hex : ∃ k : ℤ, k ≤ 0 ∧ x ∈ cexShellSet k
    · obtain ⟨k, _, hxk⟩ := hex
      rw [cexPosAlphaFunc_eq_of_mem hxk]
      refine tendsto_atTop_of_eventually_const (i₀ := (-k).toNat) fun N hN ↦ ?_
      have hk_mem : k ∈ Finset.Icc (-(N : ℤ)) 0 := by
        rw [Finset.mem_Icc]; constructor <;> omega
      dsimp only [S]
      rw [Finset.sum_eq_single k]
      · simp [smul_eq_mul]
      · intro j _ hjk
        by_cases hj : j ≤ 0
        · have hnot : x ∉ cexShellSet j :=
            Set.disjoint_left.mp (pairwiseDisjoint_cexShellSet hjk.symm) hxk
          simp [cexPosAlphaBlock, hj, hnot]
        · simp [cexPosAlphaBlock, hj]
      · intro hnot; exact (hnot hk_mem).elim
    · push Not at hex
      rw [cexPosAlphaFunc_eq_zero_of_notMem hex]
      refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun N ↦ ?_)
      symm
      dsimp only [S]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k ≤ 0
      · simp [cexPosAlphaBlock, hk, hex k hk]
      · simp [cexPosAlphaBlock, hk]
  exact measurable_of_tendsto_metrizable' Filter.atTop hS_meas (tendsto_pi_nhds.mpr htend)

private lemma shell_indicator_cexPosAlphaFunc (k : ℤ) :
    (dyadicDilationReal'.shell k).indicator cexPosAlphaFunc =
      if k ≤ 0 then cexPosAlphaCoeff k • cexPosAlphaBlock k else 0 := by
  ext x
  split_ifs with hk
  · by_cases hxk : x ∈ dyadicDilationReal'.shell k
    · rw [Set.indicator_of_mem hxk]
      by_cases hmem : x ∈ cexShellSet k
      · rw [cexPosAlphaFunc_eq_of_mem hmem, Pi.smul_apply, smul_eq_mul]
      · have hnot_any : ∀ j : ℤ, j ≤ 0 → x ∉ cexShellSet j := by
          intro j _ hxj
          have hsh : x ∈ dyadicDilationReal'.shell j :=
            Ioo_pow_subset_dyadicDilationReal'_shell j hxj
          by_cases hjk : j = k
          · exact hmem (hjk ▸ hxj)
          · exact Set.disjoint_left.mp (dyadicDilationReal'.pairwiseDisjoint_shell hjk) hsh hxk
        simp only [cexPosAlphaFunc_eq_zero_of_notMem hnot_any, Pi.smul_apply, smul_eq_mul,
          cexPosAlphaBlock, hk, ↓reduceIte, Set.indicator_of_notMem hmem, mul_zero]
    · rw [Set.indicator_of_notMem hxk, Pi.smul_apply, smul_eq_mul]
      have hnot : x ∉ cexShellSet k := fun hm ↦ hxk (Ioo_pow_subset_dyadicDilationReal'_shell k hm)
      simp [cexPosAlphaBlock, hk, hnot]
  · rw [Pi.zero_apply]
    by_cases hxk : x ∈ dyadicDilationReal'.shell k
    · rw [Set.indicator_of_mem hxk]
      refine cexPosAlphaFunc_eq_zero_of_notMem fun j hj hxj ↦ ?_
      have hsh : x ∈ dyadicDilationReal'.shell j := Ioo_pow_subset_dyadicDilationReal'_shell j hxj
      have hne : j ≠ k := by omega
      exact Set.disjoint_left.mp (dyadicDilationReal'.pairwiseDisjoint_shell hne) hsh hxk
    · rw [Set.indicator_of_notMem hxk]

/-- Counterexample demonstrating the tension in Definition 2.1 (`article__23_.tex:300`) vs.
Theorem 3.2 (`article__23_.tex:404--486`): on `(ℝ, volume)` with dyadic dilation `A(x) = 2x`,
unit weights `w = v = 1`, `p = q = 2`, `r = 1`, `t = 1`, and `α = 1 / 2 > 0`, there exist an
`\ell^1` central-block decomposition `(lam, b)` and its sum `g = ∑' k, lam k • b k` such that
`g ∈ \dot{K}(L^2_1, L^2_1)_1` (`MemAnisoHerzAmalgam`) yet `g ∉ (L^2_1, L^2_1)_1`
(`¬ MemWeightedAmalgam`). -/
theorem exists_counterexample_centralBlock_decomp_not_memWeightedAmalgam :
    ∃ (A : ExpansiveDilation ℝ) (lam : ℤ → ℝ) (b : ℤ → ℝ → ℝ) (g : ℝ → ℝ),
      A.base = 2 ∧
      (∀ k : ℤ, IsCentralBlock A volume (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) 2 2 1 k (b k)) ∧
      (g =ᵐ[volume.withDensity (fun _ ↦ 1)] fun y ↦ ∑' k : ℤ, lam k • b k y) ∧
      (∑' k : ℤ, ENNReal.ofReal (|lam k| ^ (1 : ℝ))) < ∞ ∧
      MemAnisoHerzAmalgam A volume (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) 2 2 1 1 g ∧
      ¬ MemWeightedAmalgam volume (fun _ ↦ 1) (fun _ ↦ 1) 2 2 1 g := by
  refine ⟨dyadicDilationReal', cexPosAlphaCoeff, cexPosAlphaBlock, cexPosAlphaFunc,
    dyadicDilationReal'_base, isCentralBlock_cexPosAlphaBlock,
    Filter.EventuallyEq.rfl, tsum_cexPosAlphaCoeff_lt_top, ?_, ?_⟩
  · refine ⟨measurable_cexPosAlphaFunc.aestronglyMeasurable.mono_ac
        (withDensity_absolutelyContinuous _ _), ?_⟩
    rw [eAnisoHerzAmalgamNorm_eq_tsum (r := 1) (by norm_num) ENNReal.coe_ne_top]
    simp only [ENNReal.toReal_one, ENNReal.rpow_one, div_one]
    have hterm : ∀ k : ℤ,
        ENNReal.ofReal (dyadicDilationReal'.base ^ ((k : ℝ) * (1 / 2))) *
          eWeightedAmalgamNorm volume 1 1 2 2 1
            ((dyadicDilationReal'.shell k).indicator cexPosAlphaFunc) ≤
          ENNReal.ofReal (|cexPosAlphaCoeff k| ^ (1 : ℝ)) := by
      intro k
      rw [shell_indicator_cexPosAlphaFunc]
      split_ifs with hk
      · rw [eWeightedAmalgamNorm_const_smul, Real.eNorm_eq_ofReal_abs]
        have hb := (isCentralBlock_cexPosAlphaBlock k).2.2
        calc ENNReal.ofReal (dyadicDilationReal'.base ^ ((k : ℝ) * (1 / 2))) *
              (ENNReal.ofReal |cexPosAlphaCoeff k| *
                eWeightedAmalgamNorm volume 1 1 2 2 1 (cexPosAlphaBlock k))
            ≤ ENNReal.ofReal (dyadicDilationReal'.base ^ ((k : ℝ) * (1 / 2))) *
                (ENNReal.ofReal |cexPosAlphaCoeff k| *
                  ENNReal.ofReal (dyadicDilationReal'.base ^ (-(k : ℝ) * (1 / 2)))) :=
              mul_le_mul_right (mul_le_mul_right hb _) _
          _ = ENNReal.ofReal |cexPosAlphaCoeff k| *
                (ENNReal.ofReal (dyadicDilationReal'.base ^ ((k : ℝ) * (1 / 2))) *
                  ENNReal.ofReal (dyadicDilationReal'.base ^ (-(k : ℝ) * (1 / 2)))) := by ring
          _ = ENNReal.ofReal (|cexPosAlphaCoeff k| ^ (1 : ℝ)) := by
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg dyadicDilationReal'.base_pos.le _),
                ← Real.rpow_add dyadicDilationReal'.base_pos,
                show (k : ℝ) * (1 / 2) + -(k : ℝ) * (1 / 2) = 0 by ring, Real.rpow_zero,
                ENNReal.ofReal_one, mul_one, Real.rpow_one]
      · simp
    exact (tsum_le_tsum hterm).trans_lt tsum_cexPosAlphaCoeff_lt_top
  · intro hmem
    have havg_top : ∀ z ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4),
        weightedLocalLpAvg volume 1 2 1 cexPosAlphaFunc z = ∞ := by
      intro z hz
      rw [weightedLocalLpAvg_apply, withDensity_one, Real.volume_ball]
      have hsub : ∀ n : ℕ, cexShellSet (-(n + 1 : ℤ)) ⊆ Metric.ball z 1 := by
        intro n y hy
        have hy_gt0 : 0 < y := (zpow_pos two_pos _).trans hy.1
        have hy_lt_half : y < 1 / 2 := by
          have hk_le : -(n + 1 : ℤ) ≤ -1 := by omega
          have hpow : (2 : ℝ) ^ (-(n + 1 : ℤ)) ≤ 1 / 2 := by
            simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk_le
          exact hy.2.trans_le hpow
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hz.1, hz.2]
      have hdisj : Pairwise (fun i j : ℕ ↦
          Disjoint (cexShellSet (-(i + 1 : ℤ))) (cexShellSet (-(j + 1 : ℤ)))) :=
        fun i j hij ↦ pairwiseDisjoint_cexShellSet (by omega)
      have hmeas_shell : ∀ n : ℕ, MeasurableSet (cexShellSet (-(n + 1 : ℤ))) :=
        fun _ ↦ measurableSet_Ioo
      have hlint_top :
          ∫⁻ y in Metric.ball z 1, ‖cexPosAlphaFunc y‖ₑ ^ (2 : ℝ) ∂volume = ∞ := by
        have hsum_ge :
            (∑' n : ℕ, ∫⁻ y in cexShellSet (-(n + 1 : ℤ)),
              ‖cexPosAlphaFunc y‖ₑ ^ (2 : ℝ) ∂volume) ≤
              ∫⁻ y in Metric.ball z 1, ‖cexPosAlphaFunc y‖ₑ ^ (2 : ℝ) ∂volume := by
          rw [← lintegral_iUnion hmeas_shell hdisj]
          exact lintegral_mono_set (Set.iUnion_subset hsub)
        have hterm_ge : ∀ n : ℕ,
            (1 / 2 : ℝ≥0∞) ≤
              ∫⁻ y in cexShellSet (-(n + 1 : ℤ)), ‖cexPosAlphaFunc y‖ₑ ^ (2 : ℝ) ∂volume := by
          intro n
          let k : ℤ := -(n + 1 : ℤ)
          have hk : k ≤ 0 := by omega
          have hconst_on : ∀ y ∈ cexShellSet k,
              ‖cexPosAlphaFunc y‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((2 : ℝ) ^ (-(3 : ℝ) * k / 2)) := by
            intro y hy
            simp only [cexPosAlphaFunc_eq_of_mem hy, cexPosAlphaCoeff, cexPosAlphaBlock,
              hk, ↓reduceIte, Set.indicator_of_mem hy, mul_one, Real.eNorm_eq_ofReal_abs,
              abs_of_pos (mul_pos (Real.rpow_pos_of_pos two_pos _)
                (Real.rpow_pos_of_pos two_pos _))]
            rw [ENNReal.ofReal_rpow_of_nonneg
                (mul_nonneg (Real.rpow_nonneg two_pos.le _) (Real.rpow_nonneg two_pos.le _))
                (by norm_num),
              ← Real.rpow_add two_pos, ← Real.rpow_mul two_pos.le]
            congr 2; ring
          have hvol_k : volume (cexShellSet k) = ENNReal.ofReal ((2 : ℝ) ^ (k - 1)) := by
            rw [cexShellSet, Real.volume_Ioo]
            congr 1; rw [zpow_sub₀ two_ne_zero, zpow_one]; ring
          have heq :
              ∫⁻ y in cexShellSet k, ‖cexPosAlphaFunc y‖ₑ ^ (2 : ℝ) ∂volume =
                ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) / 2 - 1)) := by
            rw [setLIntegral_congr_fun (by rw [cexShellSet]; exact measurableSet_Ioo) hconst_on,
              setLIntegral_const, hvol_k,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _), ← Real.rpow_intCast,
              ← Real.rpow_add two_pos]
            congr 2; push_cast; ring
          rw [heq]
          have hexp : (-1 : ℝ) ≤ -(k : ℝ) / 2 - 1 := by
            have hk_nonpos : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk
            linarith
          calc (1 / 2 : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ (-1 : ℝ)) := by
                rw [Real.rpow_neg_one]; simp
            _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) / 2 - 1)) :=
                ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two hexp)
        have hinf : (∑' _ : ℕ, (1 / 2 : ℝ≥0∞)) = ∞ := by
          refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
          obtain ⟨N, hN⟩ := exists_nat_gt (2 * (r : ℝ))
          calc (r : ℝ≥0∞) ≤ (N : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) := by
                rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast,
                  show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by simp,
                  ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
                exact ENNReal.ofReal_le_ofReal (by linarith)
            _ = ∑ _ ∈ Finset.range N, (1 / 2 : ℝ≥0∞) := by simp
            _ ≤ ∑' _ : ℕ, (1 / 2 : ℝ≥0∞) := sum_le_tsum _
        exact top_unique (hinf ▸ (tsum_le_tsum hterm_ge).trans hsum_ge)
      have hfm : AEStronglyMeasurable cexPosAlphaFunc (volume.restrict (Metric.ball z 1)) :=
        measurable_cexPosAlphaFunc.aestronglyMeasurable.restrict
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hfm,
        ENNReal.toReal_ofNat, hlint_top, ENNReal.top_rpow_of_pos (by norm_num),
        ENNReal.mul_top (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne']
    have havg_meas : AEStronglyMeasurable
        (weightedLocalLpAvg volume 1 2 1 cexPosAlphaFunc) volume :=
      (aemeasurable_weightedLocalLpAvg measurable_const 2 1
        measurable_cexPosAlphaFunc.aestronglyMeasurable).aestronglyMeasurable
    have hint_outer :
        ∫⁻ z, ‖weightedLocalLpAvg volume 1 2 1 cexPosAlphaFunc z‖ₑ ^ (2 : ℝ) ∂volume = ∞ := by
      refine top_unique ?_
      calc (∞ : ℝ≥0∞) = ∫⁻ _ in Set.Ioo (-1 / 4 : ℝ) (1 / 4), (∞ : ℝ≥0∞) ∂volume := by
            rw [setLIntegral_const, Real.volume_Ioo, ENNReal.top_mul]; norm_num
        _ ≤ ∫⁻ z in Set.Ioo (-1 / 4 : ℝ) (1 / 4),
              ‖weightedLocalLpAvg volume 1 2 1 cexPosAlphaFunc z‖ₑ ^ (2 : ℝ) ∂volume :=
            setLIntegral_mono' measurableSet_Ioo fun z hz ↦ by
              rw [eNorm_eq_self, havg_top z hz, ENNReal.top_rpow_of_pos (by norm_num)]
        _ ≤ ∫⁻ z, ‖weightedLocalLpAvg volume 1 2 1 cexPosAlphaFunc z‖ₑ ^ (2 : ℝ) ∂volume :=
            setLIntegral_le_lintegral _ _
    have hnorm_top : eWeightedAmalgamNorm volume 1 1 2 2 1 cexPosAlphaFunc = ∞ := by
      rw [eWeightedAmalgamNorm_def, withDensity_one,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) havg_meas,
        ENNReal.toReal_ofNat, hint_outer, ENNReal.top_rpow_of_pos (by norm_num)]
    exact lt_irrefl ∞ (hnorm_top ▸ hmem.2)

end Def21TensionCounterexample

/-! ### 2. Failure of Literal Lemma 2.4 Without Associate-Space Duality -/

section Lemma24WithoutDualityCounterexample

private noncomputable def cexPerReal (x : ℝ) : ℝ :=
  if Int.fract (x / 2) = 0 then 1 else 2 * Int.fract (x / 2)

private noncomputable def cexPerWeight (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (cexPerReal x)

private lemma measurable_cexPerReal : Measurable cexPerReal := by
  unfold cexPerReal
  have hfr : Measurable (fun x : ℝ ↦ Int.fract (x / 2)) := by
    simp_rw [← Int.self_sub_floor]
    exact (measurable_id.div_const 2).sub
      ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
        (Int.floor_mono.measurable.comp (measurable_id.div_const 2)))
  exact Measurable.ite (measurableSet_eq_fun hfr measurable_const) measurable_const
    (measurable_const.mul hfr)

private lemma measurable_cexPerWeight : Measurable cexPerWeight :=
  ENNReal.measurable_ofReal.comp measurable_cexPerReal

private lemma cexPerReal_pos (x : ℝ) : 0 < cexPerReal x := by
  unfold cexPerReal
  split_ifs with h
  · exact zero_lt_one
  · exact mul_pos two_pos (lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm h))

private lemma cexPerReal_le_two (x : ℝ) : cexPerReal x ≤ 2 := by
  unfold cexPerReal
  split_ifs
  · exact one_le_two
  · linarith [Int.fract_lt_one (x / 2)]

private lemma cexPerWeight_pos (x : ℝ) : 0 < cexPerWeight x :=
  ENNReal.ofReal_pos.mpr (cexPerReal_pos x)

private lemma cexPerWeight_ne_top (x : ℝ) : cexPerWeight x ≠ ∞ :=
  ENNReal.ofReal_ne_top

private lemma cexPerReal_periodic : Function.Periodic cexPerReal 2 := by
  intro x
  unfold cexPerReal
  have hfr : Int.fract ((x + 2) / 2) = Int.fract (x / 2) := by
    rw [add_div, div_self two_ne_zero, Int.fract_add_one]
  rw [hfr]

private lemma cexPerReal_eq_on_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 2) :
    cexPerReal x = x := by
  have hx0 : 0 < x / 2 := by linarith [hx.1]
  have hx1 : x / 2 < 1 := by linarith [hx.2]
  have hfr : Int.fract (x / 2) = x / 2 := Int.fract_eq_self.mpr ⟨hx0.le, hx1⟩
  unfold cexPerReal
  simp only [hfr, ne_of_gt hx0, ↓reduceIte]
  ring

private lemma intervalIntegral_cexPerReal (y : ℝ) :
    ∫ z in (y - 1)..(y + 1), cexPerReal z = 2 := by
  have hint_on : ∀ a b : ℝ, IntervalIntegrable cexPerReal volume a b := fun a b ↦
    IntegrableOn.intervalIntegrable
      (IntegrableOn.of_bound isCompact_uIcc.measure_lt_top
        measurable_cexPerReal.aestronglyMeasurable 2
        (Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (cexPerReal_pos z).le]
          exact cexPerReal_le_two z))
  have hper :
      ∫ z in (y - 1)..(y + 1), cexPerReal z = ∫ z in (0 : ℝ)..2, cexPerReal z := by
    have heq : y + 1 = (y - 1) + 2 := by ring
    rw [heq, cexPerReal_periodic.intervalIntegral_add_eq (y - 1) 0, zero_add]
  rw [hper]
  have hcongr : ∫ z in (0 : ℝ)..2, cexPerReal z = ∫ z in (0 : ℝ)..2, z := by
    refine intervalIntegral.integral_congr_ae ?_
    have hnull : volume ({2} : Set ℝ) = 0 := measure_singleton 2
    filter_upwards [ae_iff.mpr (by simp [hnull] : volume {z : ℝ | ¬ z ≠ 2} = 0)] with z hz
    intro hmem
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2), Set.mem_Ioc] at hmem
    exact cexPerReal_eq_on_Ioo ⟨hmem.1, lt_of_le_of_ne hmem.2 hz⟩
  rw [hcongr, integral_id]
  norm_num

private lemma lintegral_ball_cexPerWeight (y : ℝ) :
    ∫⁻ z in Metric.ball y 1, cexPerWeight z ∂volume = 2 := by
  have hball_eq : Metric.ball y 1 = Set.Ioo (y - 1) (y + 1) := by
    ext z; rw [Metric.mem_ball, Real.dist_eq, abs_lt, Set.mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith
  have hIoo_ae :
      (Set.Ioo (y - 1) (y + 1) : Set ℝ) =ᵐ[volume] Set.Ioc (y - 1) (y + 1) :=
    Ioo_ae_eq_Ioc
  have hint_pos : IntegrableOn cexPerReal (Set.Ioc (y - 1) (y + 1)) volume :=
    IntegrableOn.of_bound measure_Ioc_lt_top measurable_cexPerReal.aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (cexPerReal_pos z).le]
        exact cexPerReal_le_two z)
  calc ∫⁻ z in Metric.ball y 1, cexPerWeight z ∂volume
      = ∫⁻ z in Set.Ioo (y - 1) (y + 1), ENNReal.ofReal (cexPerReal z) ∂volume := by
        rw [hball_eq]; rfl
    _ = ∫⁻ z in Set.Ioc (y - 1) (y + 1), ENNReal.ofReal (cexPerReal z) ∂volume :=
        setLIntegral_congr hIoo_ae
    _ = ENNReal.ofReal (∫ z in Set.Ioc (y - 1) (y + 1), cexPerReal z ∂volume) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_pos
          (Filter.Eventually.of_forall fun z ↦ (cexPerReal_pos z).le)]
    _ = ENNReal.ofReal (∫ z in (y - 1)..(y + 1), cexPerReal z) := by
        rw [intervalIntegral.integral_of_le (by linarith)]
    _ = 2 := by rw [intervalIntegral_cexPerReal y, ENNReal.ofReal_ofNat]

private lemma eWeightedAmalgamNorm_cexPerWeight_eq_eLpNorm {h : ℝ → ℝ≥0∞}
    (hm : AEStronglyMeasurable h volume) :
    eWeightedAmalgamNorm volume 1 cexPerWeight 2 2 1 h = eLpNorm h 2 volume := by
  have havg_aem : AEMeasurable (weightedLocalLpAvg volume 1 2 1 h) volume :=
    aemeasurable_weightedLocalLpAvg (w := (1 : ℝ → ℝ≥0∞)) measurable_const 2 1 hm
  have havg_meas : AEStronglyMeasurable (weightedLocalLpAvg volume 1 2 1 h)
      (volume.withDensity cexPerWeight) :=
    aestronglyMeasurable_weightedLocalLpAvg (w := (1 : ℝ → ℝ≥0∞)) measurable_const
      cexPerWeight 2 1 hm
  have hball1 : ∀ z : ℝ, (volume.withDensity (1 : ℝ → ℝ≥0∞)) (Metric.ball z 1) = 2 := fun z ↦ by
    rw [withDensity_one, Real.volume_ball]; norm_num
  have hsq_avg : ∀ z : ℝ,
      (weightedLocalLpAvg volume 1 2 1 h z) ^ (2 : ℝ) =
        (2 : ℝ≥0∞)⁻¹ * ∫⁻ y in Metric.ball z 1, h y ^ (2 : ℝ) ∂volume := by
    intro z
    rw [weightedLocalLpAvg_apply, hball1 z, ENNReal.toReal_ofNat, withDensity_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul, show (-1 / (2 : ℝ)) * 2 = -1 by ring, ENNReal.rpow_neg_one,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm.restrict,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
      show (1 / (2 : ℝ)) * 2 = 1 by ring, ENNReal.rpow_one]
    simp only [eNorm_eq_self]
  let h' : ℝ → ℝ≥0∞ := hm.aemeasurable.mk h
  have hh'_meas : Measurable h' := hm.aemeasurable.measurable_mk
  have hh'_ae : h =ᵐ[volume] h' := hm.aemeasurable.ae_eq_mk
  have hkern_meas :
      Measurable (fun p : ℝ × ℝ ↦
        if dist p.2 p.1 < 1 then cexPerWeight p.1 * h' p.2 ^ (2 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt (continuous_dist.comp continuous_swap).measurable
      measurable_const) ((measurable_cexPerWeight.comp measurable_fst).mul
      ((hh'_meas.comp measurable_snd).pow_const 2)) measurable_const
  have hswap :
      (∫⁻ z, cexPerWeight z * (∫⁻ y in Metric.ball z 1, h y ^ (2 : ℝ) ∂volume) ∂volume) =
        ∫⁻ y, h y ^ (2 : ℝ) * (∫⁻ z in Metric.ball y 1, cexPerWeight z ∂volume) ∂volume := by
    calc ∫⁻ z, cexPerWeight z * (∫⁻ y in Metric.ball z 1, h y ^ (2 : ℝ) ∂volume) ∂volume
        = ∫⁻ z, ∫⁻ y,
            (if dist y z < 1 then cexPerWeight z * h' y ^ (2 : ℝ) else 0) ∂volume ∂volume := by
          refine lintegral_congr fun z ↦ ?_
          rw [← lintegral_const_mul' _ _ (cexPerWeight_ne_top z)]
          have hcongr_y :
              (fun y ↦ cexPerWeight z * h y ^ (2 : ℝ)) =ᵐ[volume.restrict (Metric.ball z 1)]
                fun y ↦ cexPerWeight z * h' y ^ (2 : ℝ) := by
            filter_upwards [ae_restrict_of_ae hh'_ae] with y hy; rw [hy]
          rw [setLIntegral_congr_fun measurableSet_ball (fun y _ ↦ rfl),
            lintegral_congr_ae hcongr_y, ← lintegral_indicator measurableSet_ball]
          refine lintegral_congr fun y ↦ ?_
          by_cases hy : y ∈ Metric.ball z 1
          · simp [Metric.mem_ball.mp hy]
          · simp [Metric.mem_ball.not.mp hy]
      _ = ∫⁻ y, ∫⁻ z,
            (if dist y z < 1 then cexPerWeight z * h' y ^ (2 : ℝ) else 0) ∂volume ∂volume :=
          lintegral_lintegral_swap hkern_meas.aemeasurable
      _ = ∫⁻ y, h y ^ (2 : ℝ) * (∫⁻ z in Metric.ball y 1, cexPerWeight z ∂volume) ∂volume := by
          refine lintegral_congr_ae ?_
          filter_upwards [hh'_ae] with y hy
          rw [hy, ← lintegral_indicator measurableSet_ball,
            ← lintegral_const_mul _ (measurable_cexPerWeight.indicator measurableSet_ball)]
          refine lintegral_congr fun z ↦ ?_
          by_cases hz : z ∈ Metric.ball y 1
          · have hyz : dist y z < 1 := dist_comm z y ▸ Metric.mem_ball.mp hz
            simp only [hz, indicator_of_mem, hyz, ↓reduceIte]; ring
          · have hyz : ¬ dist y z < 1 := fun hlt ↦ hz (Metric.mem_ball.mpr (dist_comm y z ▸ hlt))
            simp [hz, hyz]
  have hnorm_sq :
      ∫⁻ z, cexPerWeight z * (weightedLocalLpAvg volume 1 2 1 h z) ^ (2 : ℝ) ∂volume =
        ∫⁻ y, h y ^ (2 : ℝ) ∂volume := by
    calc ∫⁻ z, cexPerWeight z * (weightedLocalLpAvg volume 1 2 1 h z) ^ (2 : ℝ) ∂volume
        = ∫⁻ z, (2 : ℝ≥0∞)⁻¹ *
            (cexPerWeight z * ∫⁻ y in Metric.ball z 1, h y ^ (2 : ℝ) ∂volume) ∂volume := by
          refine lintegral_congr fun z ↦ ?_
          rw [hsq_avg z]; ring
      _ = (2 : ℝ≥0∞)⁻¹ *
            ∫⁻ z, cexPerWeight z * ∫⁻ y in Metric.ball z 1, h y ^ (2 : ℝ) ∂volume ∂volume :=
          lintegral_const_mul' _ _ (by norm_num)
      _ = (2 : ℝ≥0∞)⁻¹ *
            ∫⁻ y, h y ^ (2 : ℝ) * (∫⁻ z in Metric.ball y 1, cexPerWeight z ∂volume) ∂volume := by
          rw [hswap]
      _ = (2 : ℝ≥0∞)⁻¹ * ∫⁻ y, h y ^ (2 : ℝ) * 2 ∂volume := by
          congr 1; refine lintegral_congr fun y ↦ by rw [lintegral_ball_cexPerWeight y]
      _ = ∫⁻ y, h y ^ (2 : ℝ) ∂volume := by
          rw [← lintegral_const_mul' _ _ (by norm_num)]
          refine lintegral_congr fun y ↦ ?_
          rw [← mul_assoc, mul_comm (2 : ℝ≥0∞)⁻¹ _, mul_assoc,
            ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  rw [eWeightedAmalgamNorm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) havg_meas,
    ENNReal.toReal_ofNat,
    lintegral_withDensity_eq_lintegral_mul₀ measurable_cexPerWeight.aemeasurable
      (havg_aem.eNorm.pow_const 2)]
  simp only [eNorm_eq_self, Pi.mul_apply] at hnorm_sq ⊢
  rw [hnorm_sq, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm,
    ENNReal.toReal_ofNat]
  simp only [eNorm_eq_self]

/-- Counterexample showing that the literal statement of Lemma 2.4 (`article__23_.tex:366--386`)
fails under the averaging-operator hypothesis alone when associate-space duality / dual-weight
local integrability fails: on `(ℝ, volume)` with dyadic dilation `A(x) = 2x`, `p = q = 2`,
`t = 1`, `w = 1` (with `C_w = 1`), and the bounded `2`-periodic positive weight `v`, the
averaging-operator bound holds with constant `1` on every ball `A.ball k`, yet the dual ball
indicator norm `‖χ_{B_0}‖_{(L^2_{w'}, L^2_{v'})_1} = ∞`. -/
theorem exists_counterexample_anisoBall_dual_norm_product_without_duality :
    ∃ (A : ExpansiveDilation ℝ) (w v : ℝ → ℝ≥0∞),
      A.base = 2 ∧
      Measurable w ∧ Measurable v ∧
      (∀ x, 0 < w x) ∧ (∀ x, w x ≠ ∞) ∧
      (∀ x, 0 < v x) ∧ (∀ x, v x ≠ ∞) ∧
      (∀ x : ℝ, volume.withDensity w (Metric.ball x 1) ≠ ∞) ∧
      (∀ x : ℝ, volume.withDensity v (Metric.ball x 1) ≠ ∞) ∧
      (∀ x : ℝ,
        (volume.withDensity w (Metric.ball x 1)) ^ (1 / (2 : ℝ≥0∞).toReal) *
          (volume.withDensity (fun y ↦ w y ^ (1 - (2 : ℝ≥0∞).toReal)) (Metric.ball x 1)) ^
            (1 / (2 : ℝ≥0∞).toReal) ≤ 1 * volume (Metric.ball (0 : ℝ) 1)) ∧
      (∀ (k : ℤ) (f : ℝ → ℝ≥0∞), AEStronglyMeasurable f volume →
        eWeightedAmalgamNorm volume w v 2 2 1
          ((A.ball k).indicator (fun _ ↦ (volume (A.ball k))⁻¹ * ∫⁻ y in A.ball k, f y ∂volume)) ≤
          eWeightedAmalgamNorm volume w v 2 2 1 ((A.ball k).indicator f)) ∧
      (ENNReal.ofReal (A.base ^ (0 : ℤ)) * volume A.ellipsoid)⁻¹ *
        eWeightedAmalgamNorm volume w v 2 2 1 ((A.ball 0).indicator (fun _ ↦ (1 : ℝ≥0∞))) *
        eWeightedAmalgamNorm volume
          (fun y ↦ w y ^ (1 - (2 : ℝ≥0∞).toReal))
          (fun y ↦ v y ^ (1 - (2 : ℝ≥0∞).toReal)) 2 2 1
          ((A.ball 0).indicator (fun _ ↦ (1 : ℝ≥0∞))) = ∞ := by
  have hw' : (fun y : ℝ ↦ (1 : ℝ → ℝ≥0∞) y ^ (1 - (2 : ℝ≥0∞).toReal)) = 1 := by ext y; simp
  refine ⟨dyadicDilationReal', 1, cexPerWeight, dyadicDilationReal'_base,
    measurable_const, measurable_cexPerWeight,
    fun _ ↦ zero_lt_one, fun _ ↦ ENNReal.one_ne_top,
    cexPerWeight_pos, cexPerWeight_ne_top,
    fun x ↦ by rw [withDensity_one, Real.volume_ball]; exact ENNReal.ofReal_ne_top,
    fun x ↦ by
      rw [withDensity_apply _ measurableSet_ball, lintegral_ball_cexPerWeight x]
      norm_num,
    fun x ↦ ?_, fun k f hf ↦ ?_, ?_⟩
  · rw [hw', withDensity_one, ENNReal.toReal_ofNat]
    have hb_pos : volume (Metric.ball x 1) ≠ 0 :=
      (Metric.measure_ball_pos volume x zero_lt_one).ne'
    have hb_top : volume (Metric.ball x 1) ≠ ∞ := measure_ball_lt_top.ne
    rw [← ENNReal.rpow_add _ _ hb_pos hb_top, show (1 / (2 : ℝ) + 1 / (2 : ℝ)) = 1 by ring,
      ENNReal.rpow_one, one_mul, Real.volume_ball, Real.volume_ball]
  · have hBk_meas : MeasurableSet (dyadicDilationReal'.ball k) :=
      dyadicDilationReal'.measurableSet_ball k
    have hBk_pos : 0 < volume (dyadicDilationReal'.ball k) := by
      rw [dyadicDilationReal'.volume_ball volume k]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (zpow_pos dyadicDilationReal'.base_pos k)).ne'
        (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
    have hBk_top : volume (dyadicDilationReal'.ball k) ≠ ∞ := by
      rw [dyadicDilationReal'.volume_ball volume k]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
    rw [eWeightedAmalgamNorm_cexPerWeight_eq_eLpNorm
        (measurable_const.indicator hBk_meas).aestronglyMeasurable,
      eWeightedAmalgamNorm_cexPerWeight_eq_eLpNorm (hf.indicator hBk_meas)]
    change eLpNorm ((dyadicDilationReal'.ball k).indicator _) ((2 : ℝ≥0) : ℝ≥0∞) volume ≤ _
    rw [eLpNorm_indicator_const hBk_meas.nullMeasurableSet (by norm_num) ENNReal.coe_ne_top]
    simp only [eNorm_eq_self, ENNReal.coe_toReal, NNReal.coe_ofNat]
    have hcs :
        ∫⁻ y in dyadicDilationReal'.ball k, f y ∂volume ≤
          eLpNorm ((dyadicDilationReal'.ball k).indicator f) 2 volume *
            (volume (dyadicDilationReal'.ball k)) ^ (1 / (2 : ℝ)) := by
      rw [← lintegral_indicator hBk_meas]
      have hprod :
          (∫⁻ y, (dyadicDilationReal'.ball k).indicator f y ∂volume) =
            ∫⁻ y, (dyadicDilationReal'.ball k).indicator f y *
              (dyadicDilationReal'.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂volume := by
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ dyadicDilationReal'.ball k <;> simp [hy]
      rw [hprod]
      have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume
        (g := (dyadicDilationReal'.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞)))
        (p := (2 : ℝ)) (q := (2 : ℝ)) (by constructor <;> norm_num)
        (hf.indicator hBk_meas).aemeasurable
        (measurable_const.indicator hBk_meas).aemeasurable
      refine hholder.trans_eq ?_
      congr 1
      · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num)
            (hf.indicator hBk_meas)]
        simp only [ENNReal.toReal_ofNat, eNorm_eq_self]
      · have heq :
            (∫⁻ y, ((dyadicDilationReal'.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞)) y) ^ (2 : ℝ)
                ∂volume) =
              volume (dyadicDilationReal'.ball k) := by
          have hpow :
              (fun y ↦ ((dyadicDilationReal'.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞)) y) ^ (2 : ℝ)) =
                (dyadicDilationReal'.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
            ext y; by_cases hy : y ∈ dyadicDilationReal'.ball k <;> simp [hy]
          rw [hpow, lintegral_indicator hBk_meas, setLIntegral_const, one_mul]
        rw [heq]
    have hmul :
        ((volume (dyadicDilationReal'.ball k))⁻¹ *
            ∫⁻ y in dyadicDilationReal'.ball k, f y ∂volume) *
            (volume (dyadicDilationReal'.ball k)) ^ (1 / (2 : ℝ)) ≤
          eLpNorm ((dyadicDilationReal'.ball k).indicator f) 2 volume := by
      calc ((volume (dyadicDilationReal'.ball k))⁻¹ *
              ∫⁻ y in dyadicDilationReal'.ball k, f y ∂volume) *
              (volume (dyadicDilationReal'.ball k)) ^ (1 / (2 : ℝ))
          ≤ ((volume (dyadicDilationReal'.ball k))⁻¹ *
              (eLpNorm ((dyadicDilationReal'.ball k).indicator f) 2 volume *
                (volume (dyadicDilationReal'.ball k)) ^ (1 / (2 : ℝ)))) *
              (volume (dyadicDilationReal'.ball k)) ^ (1 / (2 : ℝ)) :=
            mul_le_mul_left (mul_le_mul_right hcs _) _
        _ = eLpNorm ((dyadicDilationReal'.ball k).indicator f) 2 volume *
              ((volume (dyadicDilationReal'.ball k))⁻¹ *
                ((volume (dyadicDilationReal'.ball k)) ^ (1 / (2 : ℝ)) *
                  (volume (dyadicDilationReal'.ball k)) ^ (1 / (2 : ℝ)))) := by ring
        _ = eLpNorm ((dyadicDilationReal'.ball k).indicator f) 2 volume := by
            rw [← ENNReal.rpow_add _ _ hBk_pos.ne' hBk_top,
              show (1 / (2 : ℝ) + 1 / (2 : ℝ)) = 1 by ring, ENNReal.rpow_one,
              ENNReal.inv_mul_cancel hBk_pos.ne' hBk_top, mul_one]
    exact hmul
  · have hB0 : dyadicDilationReal'.ball 0 = Metric.ball (0 : ℝ) 1 := by
      rw [ExpansiveDilation.ball_zero]; rfl
    have hnorm0 :
        eWeightedAmalgamNorm volume 1 cexPerWeight 2 2 1
          ((dyadicDilationReal'.ball 0).indicator (fun _ ↦ (1 : ℝ≥0∞))) =
          (2 : ℝ≥0∞) ^ (1 / (2 : ℝ)) := by
      rw [eWeightedAmalgamNorm_cexPerWeight_eq_eLpNorm
        (measurable_const.indicator
          (dyadicDilationReal'.measurableSet_ball 0)).aestronglyMeasurable]
      change eLpNorm _ ((2 : ℝ≥0) : ℝ≥0∞) _ = _
      rw [eLpNorm_indicator_const (dyadicDilationReal'.measurableSet_ball 0).nullMeasurableSet
        (by norm_num) ENNReal.coe_ne_top, hB0, Real.volume_ball]
      norm_num
    have hnorm0_pos :
        eWeightedAmalgamNorm volume 1 cexPerWeight 2 2 1
          ((dyadicDilationReal'.ball 0).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≠ 0 := by
      rw [hnorm0]
      exact (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
    have hdual_top :
        eWeightedAmalgamNorm volume
          (fun y ↦ (1 : ℝ → ℝ≥0∞) y ^ (1 - (2 : ℝ≥0∞).toReal))
          (fun y ↦ cexPerWeight y ^ (1 - (2 : ℝ≥0∞).toReal)) 2 2 1
          ((dyadicDilationReal'.ball 0).indicator (fun _ ↦ (1 : ℝ≥0∞))) = ∞ := by
      rw [hw']
      let v' : ℝ → ℝ≥0∞ := fun y ↦ cexPerWeight y ^ (1 - (2 : ℝ≥0∞).toReal)
      have hv'_meas : Measurable v' := measurable_cexPerWeight.pow_const _
      have hv'_int_top : ∫⁻ z in Set.Ioo (0 : ℝ) (1 / 2), v' z ∂volume = ∞ := by
        have hv'_on : ∀ z ∈ Set.Ioo (0 : ℝ) (1 / 2), v' z = ENNReal.ofReal z⁻¹ := by
          intro z hz
          have hz2 : z ∈ Set.Ioo (0 : ℝ) 2 := ⟨hz.1, by linarith [hz.2]⟩
          have hcex : cexPerWeight z = ENNReal.ofReal z := by
            simp [cexPerWeight, cexPerReal_eq_on_Ioo hz2]
          have hexp : 1 - (2 : ℝ≥0∞).toReal = -1 := by norm_num
          dsimp only [v']
          rw [hcex, hexp, ENNReal.rpow_neg_one, ENNReal.ofReal_inv_of_pos hz.1]
        have hdisj : Pairwise (fun i j : ℕ ↦
            Disjoint (Set.Ioo ((1 : ℝ) / (2 : ℝ) ^ (i + 2)) ((1 : ℝ) / (2 : ℝ) ^ (i + 1)))
              (Set.Ioo ((1 : ℝ) / (2 : ℝ) ^ (j + 2)) ((1 : ℝ) / (2 : ℝ) ^ (j + 1)))) := by
          intro i j hij
          rw [Set.disjoint_left]
          intro x hxi hxj
          rcases lt_or_gt_of_ne hij with hlt | hlt
          · have hle : (1 : ℝ) / (2 : ℝ) ^ (j + 1) ≤ (1 : ℝ) / (2 : ℝ) ^ (i + 2) :=
              one_div_le_one_div_of_le (pow_pos two_pos _)
                (pow_le_pow_right₀ one_le_two (by omega))
            linarith [hxi.1, hxj.2]
          · have hle : (1 : ℝ) / (2 : ℝ) ^ (i + 1) ≤ (1 : ℝ) / (2 : ℝ) ^ (j + 2) :=
              one_div_le_one_div_of_le (pow_pos two_pos _)
                (pow_le_pow_right₀ one_le_two (by omega))
            linarith [hxj.1, hxi.2]
        have hsub : ∀ n : ℕ,
            Set.Ioo ((1 : ℝ) / (2 : ℝ) ^ (n + 2)) ((1 : ℝ) / (2 : ℝ) ^ (n + 1)) ⊆
              Set.Ioo (0 : ℝ) (1 / 2) := by
          intro n x hx
          have hpos : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ (n + 2) :=
            div_pos zero_lt_one (pow_pos two_pos _)
          have hle : (1 : ℝ) / (2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
            rw [one_div, one_div]
            exact inv_anti₀ two_pos (by
              calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
                _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ one_le_two (Nat.le_add_left 1 n))
          exact ⟨hpos.trans hx.1, hx.2.trans_le hle⟩
        have hsum_ge :
            (∑' n : ℕ, ∫⁻ z in Set.Ioo ((1 : ℝ) / (2 : ℝ) ^ (n + 2)) ((1 : ℝ) / (2 : ℝ) ^ (n + 1)),
              v' z ∂volume) ≤ ∫⁻ z in Set.Ioo (0 : ℝ) (1 / 2), v' z ∂volume := by
          rw [← lintegral_iUnion (fun _ ↦ measurableSet_Ioo) hdisj]
          exact lintegral_mono_set (Set.iUnion_subset hsub)
        have hterm_ge : ∀ n : ℕ,
            (1 / 2 : ℝ≥0∞) ≤
              ∫⁻ z in Set.Ioo ((1 : ℝ) / (2 : ℝ) ^ (n + 2)) ((1 : ℝ) / (2 : ℝ) ^ (n + 1)),
                v' z ∂volume := by
          intro n
          have hbound : ∀ z ∈ Set.Ioo ((1 : ℝ) / (2 : ℝ) ^ (n + 2)) ((1 : ℝ) / (2 : ℝ) ^ (n + 1)),
              ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) ≤ v' z := by
            intro z hz
            have hz0 : z ∈ Set.Ioo (0 : ℝ) (1 / 2) := hsub n hz
            rw [hv'_on z hz0]
            refine ENNReal.ofReal_le_ofReal ?_
            exact (le_inv_comm₀ (pow_pos two_pos _) hz0.1).mpr (by simpa [one_div] using hz.2.le)
          have hvol_n :
              volume (Set.Ioo ((1 : ℝ) / (2 : ℝ) ^ (n + 2)) ((1 : ℝ) / (2 : ℝ) ^ (n + 1))) =
                ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ (n + 2)) := by
            rw [Real.volume_Ioo]
            congr 1; rw [pow_succ]; ring
          calc (1 / 2 : ℝ≥0∞)
              = ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) *
                  ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ (n + 2)) := by
                rw [← ENNReal.ofReal_mul (pow_nonneg two_pos.le _),
                  show (2 : ℝ) ^ (n + 1) * (1 / (2 : ℝ) ^ (n + 2)) = 1 / 2 by
                    rw [pow_succ]; field_simp; ring]
                simp
            _ = ∫⁻ _ in Set.Ioo ((1 : ℝ) / (2 : ℝ) ^ (n + 2)) ((1 : ℝ) / (2 : ℝ) ^ (n + 1)),
                  ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) ∂volume := by
                rw [setLIntegral_const, hvol_n]
            _ ≤ ∫⁻ z in Set.Ioo ((1 : ℝ) / (2 : ℝ) ^ (n + 2)) ((1 : ℝ) / (2 : ℝ) ^ (n + 1)),
                  v' z ∂volume := setLIntegral_mono' measurableSet_Ioo hbound
        have hinf : (∑' _ : ℕ, (1 / 2 : ℝ≥0∞)) = ∞ := by
          refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
          obtain ⟨N, hN⟩ := exists_nat_gt (2 * (r : ℝ))
          calc (r : ℝ≥0∞) ≤ (N : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) := by
                rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast,
                  show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by simp,
                  ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
                exact ENNReal.ofReal_le_ofReal (by linarith)
            _ = ∑ _ ∈ Finset.range N, (1 / 2 : ℝ≥0∞) := by simp
            _ ≤ ∑' _ : ℕ, (1 / 2 : ℝ≥0∞) := sum_le_tsum _
        exact top_unique (hinf ▸ (tsum_le_tsum hterm_ge).trans hsum_ge)
      have havg_ge : ∀ z ∈ Set.Ioo (0 : ℝ) (1 / 2),
          (1 / 2 : ℝ≥0∞) ≤
            weightedLocalLpAvg volume 1 2 1
              ((dyadicDilationReal'.ball 0).indicator (fun _ ↦ (1 : ℝ≥0∞))) z := by
        intro z hz
        rw [weightedLocalLpAvg_apply, withDensity_one, Real.volume_ball, ENNReal.toReal_ofNat]
        have hsub_z : Set.Ioo (0 : ℝ) (1 / 2) ⊆ Metric.ball z 1 ∩ dyadicDilationReal'.ball 0 := by
          intro y hy
          refine ⟨?_, ?_⟩
          · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith [hz.1, hz.2, hy.1, hy.2]
          · rw [hB0, Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
            constructor <;> linarith [hy.1, hy.2]
        have hlp_ge :
            (1 / 2 : ℝ≥0∞) ^ (1 / (2 : ℝ)) ≤
              eLpNorm ((dyadicDilationReal'.ball 0).indicator (fun _ ↦ (1 : ℝ≥0∞))) 2
                (volume.restrict (Metric.ball z 1)) := by
          have hind_ge : ∀ y ∈ Set.Ioo (0 : ℝ) (1 / 2),
              (1 : ℝ≥0∞) ≤
                ((dyadicDilationReal'.ball 0).indicator (fun _ ↦ (1 : ℝ≥0∞)) y) ^ (2 : ℝ) := by
            intro y hy
            rw [Set.indicator_of_mem (hsub_z hy).2]; norm_num
          have hint_ge : (1 / 2 : ℝ≥0∞) ≤
              ∫⁻ y in Metric.ball z 1,
                ((dyadicDilationReal'.ball 0).indicator (fun _ ↦ (1 : ℝ≥0∞)) y) ^ (2 : ℝ)
                ∂volume := by
            calc (1 / 2 : ℝ≥0∞) = ∫⁻ _ in Set.Ioo (0 : ℝ) (1 / 2), (1 : ℝ≥0∞) ∂volume := by
                  rw [setLIntegral_const, Real.volume_Ioo, one_mul]; simp
              _ ≤ ∫⁻ y in Set.Ioo (0 : ℝ) (1 / 2),
                    ((dyadicDilationReal'.ball 0).indicator (fun _ ↦ (1 : ℝ≥0∞)) y) ^ (2 : ℝ)
                    ∂volume := setLIntegral_mono' measurableSet_Ioo hind_ge
              _ ≤ ∫⁻ y in Metric.ball z 1,
                    ((dyadicDilationReal'.ball 0).indicator (fun _ ↦ (1 : ℝ≥0∞)) y) ^ (2 : ℝ)
                    ∂volume := lintegral_mono_set (fun y hy ↦ (hsub_z hy).1)
          have hfm_z : AEStronglyMeasurable
              ((dyadicDilationReal'.ball 0).indicator (fun _ ↦ (1 : ℝ≥0∞)))
              (volume.restrict (Metric.ball z 1)) :=
            (measurable_const.indicator
              (dyadicDilationReal'.measurableSet_ball 0)).aestronglyMeasurable.restrict
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hfm_z,
            ENNReal.toReal_ofNat]
          simp only [eNorm_eq_self]
          exact ENNReal.rpow_le_rpow hint_ge (by norm_num)
        calc (1 / 2 : ℝ≥0∞)
            = (1 / 2 : ℝ≥0∞) ^ (1 / (2 : ℝ) + 1 / (2 : ℝ)) := by norm_num
          _ = (1 / 2 : ℝ≥0∞) ^ (1 / (2 : ℝ)) * (1 / 2 : ℝ≥0∞) ^ (1 / (2 : ℝ)) :=
              ENNReal.rpow_add _ _ (by norm_num) (by norm_num)
          _ = ENNReal.ofReal (2 * 1) ^ (-1 / (2 : ℝ)) * (1 / 2 : ℝ≥0∞) ^ (1 / (2 : ℝ)) := by
              congr 1
              rw [show ENNReal.ofReal (2 * 1) = (2 : ℝ≥0∞) by norm_num, neg_div, ENNReal.rpow_neg,
                ← ENNReal.inv_rpow, one_div]
          _ ≤ ENNReal.ofReal (2 * 1) ^ (-1 / (2 : ℝ)) *
                eLpNorm ((dyadicDilationReal'.ball 0).indicator (fun _ ↦ (1 : ℝ≥0∞))) 2
                  (volume.restrict (Metric.ball z 1)) := mul_le_mul_right hlp_ge _
      have havg_meas : AEStronglyMeasurable
          (weightedLocalLpAvg volume 1 2 1
            ((dyadicDilationReal'.ball 0).indicator (fun _ ↦ (1 : ℝ≥0∞))))
          (volume.withDensity v') :=
        ((aemeasurable_weightedLocalLpAvg measurable_const 2 1
          (measurable_const.indicator
            (dyadicDilationReal'.measurableSet_ball 0)).aestronglyMeasurable).mono_ac
          (withDensity_absolutelyContinuous volume v')).aestronglyMeasurable
      have hint_top :
          ∫⁻ z, ‖weightedLocalLpAvg volume 1 2 1
              ((dyadicDilationReal'.ball 0).indicator (fun _ ↦ (1 : ℝ≥0∞))) z‖ₑ ^ (2 : ℝ)
            ∂(volume.withDensity v') = ∞ := by
        refine top_unique ?_
        have hhalf_sq : (1 / 2 : ℝ≥0∞) ^ (2 : ℝ) ≠ 0 := by norm_num
        calc (∞ : ℝ≥0∞)
            = (volume.withDensity v') (Set.Ioo (0 : ℝ) (1 / 2)) * (1 / 2 : ℝ≥0∞) ^ (2 : ℝ) := by
              rw [withDensity_apply _ measurableSet_Ioo, hv'_int_top, ENNReal.top_mul hhalf_sq]
          _ = ∫⁻ _ in Set.Ioo (0 : ℝ) (1 / 2), (1 / 2 : ℝ≥0∞) ^ (2 : ℝ)
                ∂(volume.withDensity v') := by
              rw [setLIntegral_const, mul_comm]
          _ ≤ ∫⁻ z in Set.Ioo (0 : ℝ) (1 / 2),
                ‖weightedLocalLpAvg volume 1 2 1
                  ((dyadicDilationReal'.ball 0).indicator (fun _ ↦ (1 : ℝ≥0∞))) z‖ₑ ^ (2 : ℝ)
                ∂(volume.withDensity v') :=
              setLIntegral_mono' measurableSet_Ioo fun z hz ↦
                ENNReal.rpow_le_rpow (by simpa using havg_ge z hz) (by norm_num)
          _ ≤ ∫⁻ z,
                ‖weightedLocalLpAvg volume 1 2 1
                  ((dyadicDilationReal'.ball 0).indicator (fun _ ↦ (1 : ℝ≥0∞))) z‖ₑ ^ (2 : ℝ)
                ∂(volume.withDensity v') := setLIntegral_le_lintegral _ _
      rw [eWeightedAmalgamNorm_def,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) havg_meas,
        ENNReal.toReal_ofNat, hint_top, ENNReal.top_rpow_of_pos (by norm_num)]
    have hfront :
        (ENNReal.ofReal (dyadicDilationReal'.base ^ (0 : ℤ)) *
          volume dyadicDilationReal'.ellipsoid)⁻¹ ≠ 0 := by
      have hell_top : volume dyadicDilationReal'.ellipsoid ≠ ∞ := by
        change volume (Metric.ball (0 : ℝ) 1) ≠ ∞; exact measure_ball_lt_top.ne
      exact ENNReal.inv_ne_zero.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hell_top)
    rw [hdual_top, ENNReal.mul_top (mul_ne_zero hfront hnorm0_pos)]

end Lemma24WithoutDualityCounterexample

end Papers.arxiv_2607_01260
