module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irom Shashikanta Singh, Yumnam Mahendra
   Singh, "$F$-Contraction with an Auxiliary Function and Its Application to Terrain-Following
   Airplane Navigation", arXiv:2603.10556v1, https://arxiv.org/abs/2603.10556v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10556.Defs
public import Papers.arxiv_2603_10556.SFContraction

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Bianchini $S^F$-Contractions and Fixed-Point Theorems

Formalizes the Section 3 theory of `arXiv:2603.10556v1`: the contraction hierarchy (Figure 1),
asymptotic regularity of Bianchini $S^F$-contractions in uniform super-metric spaces (Lemma 13),
the Picard-operator theorem for Bianchini $S^F$-contractions (Theorem 14), and its corollaries
for Kannan $S^F$-contractions (Corollary 15), Bessem Samet's $S^K$-contractions (Theorem 5 /
Corollary 16), continuous Bianchini $S^F$-contractions (Corollary 17), Bianchini contractions
(Corollary 18), and Kannan $F$-contractions (Corollary 19).

## Main declarations

- `IsKannanContraction.isKannanFContraction_log`, `IsKannanContraction.isSKContraction`,
  `IsKannanFContraction.isKannanSFContraction`, `isKannanSFContractionWith_log_iff`,
  `isKannanSFContraction_log_of_isSKContraction`,
  `IsKannanSFContractionWith.isBianchiniSFContractionWith`,
  `IsKannanSFContraction.isBianchiniSFContraction`: Figure 1 hierarchy.
- `isAsymptoticallyRegular_of_isBianchiniSFContraction`: Lemma 13.
- `eq_of_isFixedPt_isBianchiniSFContraction`,
  `isPicardOperator_of_isBianchiniSFContraction_of_converges`,
  `isPicardOperator_of_isBianchiniSFContraction_of_triangle`: Theorem 14.
- `isPicardOperator_of_isKannanSFContraction_of_triangle`,
  `isPicardOperator_of_isKannanSFContraction_metric`, `isPicardOperator_of_isSKContraction_metric`,
  `isPicardOperator_of_continuous_isBianchiniSFContraction_of_converges`,
  `isPicardOperator_of_continuous_isBianchiniSFContraction_of_triangle`,
  `isPicardOperator_of_continuous_isBianchiniSFContraction`,
  `existsUnique_fixedPt_of_isBianchiniContraction_via_bsf`,
  `existsUnique_fixedPt_of_isKannanFContraction_via_bsf`: Corollaries 15–19.

## Source correspondence

- `sn-article.tex`: Section 1 (`L279–302`) and Section 3 (`L1158–1427`).

## Implementation notes

- As in Section 2, Lemma 13 (`L1158–1187`) uses `SuperMetric.IsUniformSuperMetric` to bound
  moving consecutive orbit endpoints, and Theorem 14 (`L1236–1274`) and Corollary 17
  (`L1405–1414`) are stated in both orbit-convergence and triangle-inequality formulations.
-/

public section

open Filter Function Set PaperLib
open scoped Topology

namespace Papers.arxiv_2603_10556

/-! ### Contraction Hierarchy (Figure 1) -/

section ContractionHierarchy

variable {W : Type*}

/-- Every Kannan contraction on a metric space is a Kannan $F$-contraction for $F = \ln$. -/
theorem IsKannanContraction.isKannanFContraction_log [MetricSpace W] {a : ℝ} {T : W → W}
    (hT : IsKannanContraction a T) : IsKannanFContraction Real.log T := by
  rw [isKannanContraction_iff] at hT
  obtain ⟨ha0, ha1, hle⟩ := hT
  rw [isKannanFContraction_iff]
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · have hfalse : ∀ x y : W, T x ≠ T y → False := fun x y hxy ↦
      hxy (dist_le_zero.mp (by simpa only [zero_mul] using hle x y))
    exact ⟨1, isKannanFContractionWith_iff.mpr ⟨isWardowskiFunction_real_log, zero_lt_one,
      fun x y hxy ↦ False.elim (hfalse x y hxy), fun x y hxy ↦ False.elim (hfalse x y hxy)⟩⟩
  · have h2a_pos : 0 < 2 * a := by positivity
    refine ⟨-Real.log (2 * a), isKannanFContractionWith_iff.mpr
      ⟨isWardowskiFunction_real_log, neg_pos.mpr (Real.log_neg h2a_pos (by linarith)),
        fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩⟩
    · by_contra hboth
      push Not at hboth
      have hbound := hle x y
      rw [hboth.1, hboth.2, dist_self, dist_self, add_zero, mul_zero] at hbound
      rw [hboth.1, hboth.2] at hxy
      exact hxy (dist_le_zero.mp hbound)
    · have hpos : 0 < dist (T x) (T y) := dist_pos.mpr hxy
      have hbound : dist (T x) (T y) ≤ (2 * a) * ((dist x (T x) + dist y (T y)) / 2) := by
        linarith [hle x y]
      have havg_pos : 0 < (dist x (T x) + dist y (T y)) / 2 := by
        by_contra hle0
        have h0 : (dist x (T x) + dist y (T y)) / 2 = 0 :=
          le_antisymm (not_lt.mp hle0) (by positivity)
        rw [h0, mul_zero] at hbound
        linarith
      have hlog := Real.log_le_log hpos hbound
      rw [Real.log_mul h2a_pos.ne' havg_pos.ne'] at hlog
      linarith

/-- Every Kannan contraction with constant $a \in [0, 1/2)$ is an $S^K$-contraction with
$S(\xi, \zeta) = \xi$. -/
theorem IsKannanContraction.isSKContraction [PseudoMetricSpace W] {a : ℝ} {T : W → W}
    (hT : IsKannanContraction a T) :
    IsSKContraction (dist : W → W → ℝ) (fun x _ ↦ x) T := by
  rw [isKannanContraction_iff] at hT
  obtain ⟨ha0, ha1, hle⟩ := hT
  rw [isSKContraction_iff]
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · refine ⟨1 / 2, isSKContractionWith_iff.mpr ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩⟩
    simp only [auxSum_left (dist : W → W → ℝ) _ _ (dist_self _)]
    have h0 : dist (T y) (T x) ≤ 0 := by simpa [dist_comm] using hle x y
    have hrhs : 0 ≤ (1 / 2 / 2 : ℝ) * (dist (T x) x + dist (T y) y) := by positivity
    linarith
  · refine ⟨2 * a, isSKContractionWith_iff.mpr ⟨by positivity, by linarith, fun x y ↦ ?_⟩⟩
    simp only [auxSum_left (dist : W → W → ℝ) _ _ (dist_self _)]
    rw [dist_comm (T y) (T x), dist_comm (T x) x, dist_comm (T y) y]
    linarith [hle x y]

/-- Every Kannan $F$-contraction on a metric space is a Kannan $S^F$-contraction with
$S(\xi, \zeta) = \xi$. -/
theorem IsKannanFContraction.isKannanSFContraction [MetricSpace W] {F : ℝ → ℝ} {T : W → W}
    (hT : IsKannanFContraction F T) :
    IsKannanSFContraction (dist : W → W → ℝ) (fun x _ ↦ x) F T := by
  rw [isKannanFContraction_iff] at hT
  obtain ⟨ω, hF, hω, hcond1, hcond2⟩ := hT
  rw [isKannanSFContraction_iff]
  refine ⟨ω, isKannanSFContractionWith_iff.mpr ⟨hF, hω, fun x y hne ↦ ?_, fun x y hne ↦ ?_⟩⟩
  · simp only [auxSum_left (dist : W → W → ℝ) _ _ (dist_self _), ne_eq, dist_eq_zero] at hne ⊢
    exact hcond1 x y (Ne.symm hne)
  · simp only [auxSum_left (dist : W → W → ℝ) _ _ (dist_self _)] at hne ⊢
    rw [ne_eq, dist_eq_zero] at hne
    rw [dist_comm (T y) (T x), dist_comm (T x) x, dist_comm (T y) y]
    exact hcond2 x y (Ne.symm hne)

/-- Characterization of Kannan $(S^F, \omega)$-contractions for $F(t) = \ln t$ on a super-metric
space. -/
theorem isKannanSFContractionWith_log_iff {s : ℝ} {d : W → W → ℝ}
    (hd : SuperMetric.IsSuperMetric s d) {S : W → W → W} {ω : ℝ} {T : W → W} :
    IsKannanSFContractionWith d S wardowskiF1 ω T ↔
      0 < ω ∧
        ∀ x y : W, auxSum d S (T x) (T y) ≤
          (Real.exp (-ω) / 2) * (auxSum d S x (T x) + auxSum d S y (T y)) := by
  rw [isKannanSFContractionWith_iff]
  refine ⟨fun ⟨_, hω, hcond1, hcond2⟩ ↦ ⟨hω, fun x y ↦ ?_⟩, fun ⟨hω, hle⟩ ↦ ?_⟩
  · by_cases h0 : auxSum d S (T x) (T y) = 0
    · rw [h0]
      exact mul_nonneg (div_nonneg (Real.exp_pos _).le zero_le_two)
        (add_nonneg (auxSum_nonneg hd S _ _) (auxSum_nonneg hd S _ _))
    · have hpos1 : 0 < auxSum d S (T x) (T y) :=
        lt_of_le_of_ne (auxSum_nonneg hd S _ _) (Ne.symm h0)
      have hpos_avg : 0 < (auxSum d S x (T x) + auxSum d S y (T y)) / 2 := by
        rcases hcond1 x y h0 with hx | hy
        · linarith [lt_of_le_of_ne (auxSum_nonneg hd S x (T x)) (Ne.symm hx),
            auxSum_nonneg hd S y (T y)]
        · linarith [lt_of_le_of_ne (auxSum_nonneg hd S y (T y)) (Ne.symm hy),
            auxSum_nonneg hd S x (T x)]
      have hineq := hcond2 x y h0
      simp only [wardowskiF1_apply] at hineq
      have hlog : Real.log (auxSum d S (T x) (T y)) ≤
          Real.log (Real.exp (-ω) * ((auxSum d S x (T x) + auxSum d S y (T y)) / 2)) := by
        rw [Real.log_mul (Real.exp_pos _).ne' hpos_avg.ne', Real.log_exp]; linarith
      linarith [(Real.log_le_log_iff hpos1 (mul_pos (Real.exp_pos _) hpos_avg)).mp hlog]
  · have hpos_sum : ∀ x y : W, auxSum d S (T x) (T y) ≠ 0 →
        0 < auxSum d S x (T x) + auxSum d S y (T y) := fun x y h0 ↦ by
      have hpos1 : 0 < auxSum d S (T x) (T y) :=
        lt_of_le_of_ne (auxSum_nonneg hd S _ _) (Ne.symm h0)
      by_contra hle0
      have hsum0 : auxSum d S x (T x) + auxSum d S y (T y) = 0 :=
        le_antisymm (not_lt.mp hle0)
          (add_nonneg (auxSum_nonneg hd S _ _) (auxSum_nonneg hd S _ _))
      have hineq := hle x y
      rw [hsum0, mul_zero] at hineq; linarith
    refine ⟨isWardowskiFunction_wardowskiF1, hω, fun x y h0 ↦ ?_, fun x y h0 ↦ ?_⟩
    · have hs := hpos_sum x y h0
      by_contra hboth; push Not at hboth; linarith [hboth.1, hboth.2]
    · have hpos1 : 0 < auxSum d S (T x) (T y) :=
        lt_of_le_of_ne (auxSum_nonneg hd S _ _) (Ne.symm h0)
      have hpos_avg : 0 < (auxSum d S x (T x) + auxSum d S y (T y)) / 2 := by
        linarith [hpos_sum x y h0]
      simp only [wardowskiF1_apply]
      have hlog := Real.log_le_log hpos1 (by linarith [hle x y] :
        auxSum d S (T x) (T y) ≤ Real.exp (-ω) * ((auxSum d S x (T x) + auxSum d S y (T y)) / 2))
      rw [Real.log_mul (Real.exp_pos _).ne' hpos_avg.ne', Real.log_exp] at hlog; linarith

/-- Every $S^K$-contraction on a super-metric space is a Kannan $S^F$-contraction with
$F(t) = \ln t$. -/
theorem isKannanSFContraction_log_of_isSKContraction {s : ℝ} {d : W → W → ℝ}
    (hd : SuperMetric.IsSuperMetric s d) {S : W → W → W} {T : W → W}
    (hSK : IsSKContraction d S T) : IsKannanSFContraction d S wardowskiF1 T := by
  obtain ⟨β, hβ0, hβ1, hle⟩ := isSKContraction_iff.mp hSK
  refine ⟨-Real.log β, (isKannanSFContractionWith_log_iff hd).mpr
    ⟨neg_pos.mpr (Real.log_neg hβ0 hβ1), fun x y ↦ ?_⟩⟩
  rw [neg_neg, Real.exp_log hβ0]; exact hle x y

/-- Every Kannan $(S^F, \omega)$-contraction on a super-metric space is a Bianchini
$(S^F, \omega)$-contraction. -/
theorem IsKannanSFContractionWith.isBianchiniSFContractionWith {s : ℝ} {d : W → W → ℝ}
    (hd : SuperMetric.IsSuperMetric s d) {S : W → W → W} {F : ℝ → ℝ} {ω : ℝ} {T : W → W}
    (hT : IsKannanSFContractionWith d S F ω T) :
    IsBianchiniSFContractionWith d S F ω T := by
  obtain ⟨hF, hω, hcond1, hcond2⟩ := isKannanSFContractionWith_iff.mp hT
  refine isBianchiniSFContractionWith_iff.mpr ⟨hF, hω, hcond1, fun x y h0 ↦ ?_⟩
  have havg_pos : 0 < (auxSum d S x (T x) + auxSum d S y (T y)) / 2 := by
    rcases hcond1 x y h0 with hx | hy
    · linarith [lt_of_le_of_ne (auxSum_nonneg hd S x (T x)) (Ne.symm hx),
        auxSum_nonneg hd S y (T y)]
    · linarith [lt_of_le_of_ne (auxSum_nonneg hd S y (T y)) (Ne.symm hy),
        auxSum_nonneg hd S x (T x)]
  have havg_le : (auxSum d S x (T x) + auxSum d S y (T y)) / 2 ≤
      max (auxSum d S x (T x)) (auxSum d S y (T y)) := by
    linarith [le_max_left (auxSum d S x (T x)) (auxSum d S y (T y)),
      le_max_right (auxSum d S x (T x)) (auxSum d S y (T y))]
  exact (hcond2 x y h0).trans
    ((hF.le_iff_le havg_pos (lt_of_lt_of_le havg_pos havg_le)).mpr havg_le)

/-- Existential form: every Kannan $S^F$-contraction on a super-metric space is a Bianchini
$S^F$-contraction. -/
theorem IsKannanSFContraction.isBianchiniSFContraction {s : ℝ} {d : W → W → ℝ}
    (hd : SuperMetric.IsSuperMetric s d) {S : W → W → W} {F : ℝ → ℝ} {T : W → W}
    (hT : IsKannanSFContraction d S F T) :
    IsBianchiniSFContraction d S F T :=
  let ⟨ω, hω⟩ := hT; ⟨ω, hω.isBianchiniSFContractionWith hd⟩

end ContractionHierarchy

/-! ### Internal Wardowski and Orbit Helpers -/

section InternalHelpers

variable {W : Type*}

private lemma add_le_iterate_bound_bsf {F : ℝ → ℝ} {ω : ℝ} {u : ℕ → ℝ}
    (hstep : ∀ n, ω + F (u (n + 1)) ≤ F (u n)) (n : ℕ) :
    F (u n) ≤ F (u 0) - (n : ℝ) * ω := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk := hstep k
    push_cast
    linarith

private lemma tendsto_zero_of_wardowski_step_bsf {F : ℝ → ℝ} (hF : IsWardowskiFunction F)
    {ω : ℝ} (hω : 0 < ω) {u : ℕ → ℝ} (hu : ∀ n, 0 < u n)
    (hstep : ∀ n, ω + F (u (n + 1)) ≤ F (u n)) :
    Tendsto u atTop (nhds 0) := by
  have htend_rhs : Tendsto (fun n : ℕ ↦ F (u 0) - (n : ℝ) * ω) atTop atBot := by
    have hmul : Tendsto (fun n : ℕ ↦ -((n : ℝ) * ω)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hω)
    simpa only [sub_eq_add_neg] using (tendsto_const_nhds (x := F (u 0))).add_atBot hmul
  exact (hF.tendsto_zero_iff_tendsto_atBot hu).mpr
    (tendsto_atBot_mono (add_le_iterate_bound_bsf hstep) htend_rhs)

private lemma summable_of_wardowski_step_bsf {F : ℝ → ℝ} (hF : IsWardowskiFunction F)
    {ω : ℝ} (hω : 0 < ω) {u : ℕ → ℝ} (hu : ∀ n, 0 < u n)
    (hstep : ∀ n, ω + F (u (n + 1)) ≤ F (u n)) : Summable u := by
  obtain ⟨k, hk, hrpow⟩ := hF.exists_rpow_mul_tendsto
  have hu_tend := tendsto_zero_of_wardowski_step_bsf hF hω hu hstep
  have hprod : Tendsto (fun n : ℕ ↦ u n ^ k * F (u n)) atTop (nhds 0) :=
    hrpow.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
      (Eventually.of_forall hu))
  have huk : Tendsto (fun n : ℕ ↦ u n ^ k) atTop (nhds 0) :=
    Tendsto.rpow_const_nhds_zero hu_tend hk.1
  have hrhs : Tendsto (fun n : ℕ ↦ u n ^ k * F (u 0) - u n ^ k * F (u n)) atTop (nhds 0) := by
    simpa only [zero_mul, sub_zero] using (huk.mul_const (F (u 0))).sub hprod
  have hmul_w : Tendsto (fun n : ℕ ↦ (n : ℝ) * u n ^ k * ω) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun n ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg (hu n).le k)) hω.le)
      (fun n ↦ by
        have hpow_pos : 0 < u n ^ k := Real.rpow_pos_of_pos (hu n) k
        nlinarith [add_le_iterate_bound_bsf hstep n])
  have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * u n ^ k) atTop (nhds 0) := by
    simpa only [mul_div_cancel_right₀ _ hω.ne', zero_div] using hmul_w.div_const ω
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hmul.eventually (gt_mem_nhds zero_lt_one))
  let M : ℕ := max N 1
  rw [← summable_nat_add_iff M]
  refine Summable.of_nonneg_of_le (fun n ↦ (hu (n + M)).le) (fun n ↦ ?_)
    ((summable_nat_add_iff M).mpr (Real.summable_one_div_nat_rpow.mpr (one_lt_one_div hk.1 hk.2)))
  have hposM : (0 : ℝ) < ((n + M : ℕ) : ℝ) := by
    have : 1 ≤ n + M := le_trans (le_max_right N 1) (Nat.le_add_left M n); exact_mod_cast this
  have hpow_le : u (n + M) ^ k ≤ 1 / ((n + M : ℕ) : ℝ) :=
    (le_div_iff₀' hposM).mpr (hN (n + M) (le_trans (le_max_left N 1) (Nat.le_add_left M n))).le
  have hinv_le := Real.rpow_le_rpow (Real.rpow_nonneg (hu (n + M)).le k) hpow_le
    (div_nonneg zero_le_one hk.1.le)
  rw [← Real.rpow_mul (hu (n + M)).le, mul_one_div_cancel hk.1.ne', Real.rpow_one,
    Real.div_rpow zero_le_one hposM.le, Real.one_rpow] at hinv_le
  exact hinv_le

private lemma convergesTo_of_isFixedPt_iterate {s : ℝ} {d : W → W → ℝ}
    (hd : SuperMetric.IsSuperMetric s d) {T : W → W} {x₀ : W} {n₀ : ℕ}
    (hfix : IsFixedPt T (T^[n₀] x₀)) :
    SuperMetric.ConvergesTo d (fun n ↦ T^[n] x₀) (T^[n₀] x₀) := by
  have hconst : ∀ k : ℕ, T^[n₀ + k] x₀ = T^[n₀] x₀ := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih => rw [← Nat.add_assoc, iterate_succ_apply', ih, hfix.eq]
  rw [SuperMetric.convergesTo_iff]
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩)
  have hn' := hconst (n - n₀)
  rw [Nat.add_sub_of_le hn] at hn'
  dsimp only; rw [hn', hd.self]

private lemma bianchini_auxSum_step_le {S : W → W → W} {d : W → W → ℝ} {F : ℝ → ℝ} {ω : ℝ}
    {T : W → W} (hω : 0 < ω)
    (hcontr : ∀ x y : W, auxSum d S (T x) (T y) ≠ 0 →
      ω + F (auxSum d S (T x) (T y)) ≤ F (max (auxSum d S x (T x)) (auxSum d S y (T y))))
    (x₀ : W) (hne : ∀ n : ℕ, auxSum d S (T^[n] x₀) (T^[n + 1] x₀) ≠ 0) (n : ℕ) :
    ω + F (auxSum d S (T^[n + 1] x₀) (T^[n + 2] x₀)) ≤
      F (auxSum d S (T^[n] x₀) (T^[n + 1] x₀)) := by
  have hpos : auxSum d S (T (T^[n] x₀)) (T (T^[n + 1] x₀)) ≠ 0 := by
    rw [← iterate_succ_apply' T n x₀, ← iterate_succ_apply' T (n + 1) x₀]; exact hne (n + 1)
  have hineq := hcontr (T^[n] x₀) (T^[n + 1] x₀) hpos
  rw [← iterate_succ_apply' T n x₀, ← iterate_succ_apply' T (n + 1) x₀] at hineq
  have hlt : auxSum d S (T^[n + 1] x₀) (T^[n + 2] x₀) <
      auxSum d S (T^[n] x₀) (T^[n + 1] x₀) := by
    by_contra hge; rw [max_eq_right (not_lt.mp hge)] at hineq; linarith
  rwa [max_eq_left hlt.le] at hineq

end InternalHelpers

/-! ### Asymptotic Regularity (Lemma 13) -/

section AsymptoticRegularity

variable {W : Type*}

/-- Lemma 13 (under `SuperMetric.IsUniformSuperMetric`): every Bianchini
$S^F$-contraction on a uniform super-metric space is asymptotically regular. -/
theorem isAsymptoticallyRegular_of_isBianchiniSFContraction {s : ℝ} {d : W → W → ℝ}
    (hd : SuperMetric.IsUniformSuperMetric s d) {S : W → W → W} {F : ℝ → ℝ} {T : W → W}
    (hT : IsBianchiniSFContraction d S F T) : IsAsymptoticallyRegular d T := by
  rw [isBianchiniSFContraction_iff] at hT
  obtain ⟨ω, hβ⟩ := hT
  rw [isBianchiniSFContractionWith_iff] at hβ
  obtain ⟨hF, hω, _, hcontr⟩ := hβ
  rw [isAsymptoticallyRegular_iff]
  intro x₀
  let v : ℕ → ℝ := fun n ↦ auxSum d S (T^[n] x₀) (T^[n + 1] x₀)
  by_cases hzero : ∃ n₀ : ℕ, v n₀ = 0
  · obtain ⟨n₀, hn₀⟩ := hzero
    obtain ⟨h1, h2⟩ := (auxSum_eq_zero_iff hd.1).mp hn₀
    have hfix : IsFixedPt T (T^[n₀] x₀) := by
      have : T^[n₀ + 1] x₀ = T^[n₀] x₀ := h2.trans h1.symm
      rwa [iterate_succ_apply'] at this
    have hc : Tendsto (fun n ↦ d (T^[n₀] x₀) (T^[n] x₀)) atTop (nhds 0) := by
      simpa only [hd.1.symm] using
        SuperMetric.convergesTo_iff.mp (convergesTo_of_isFixedPt_iterate hd.1 hfix)
    rw [isAsymptoticallyRegularAt_iff]
    exact hd.tendsto_zero_of_tendsto_zero hc (hc.comp (tendsto_add_atTop_nat 1))
  · push Not at hzero
    have hv_pos : ∀ n : ℕ, 0 < v n := fun n ↦
      lt_of_le_of_ne (auxSum_nonneg hd.1 S _ _) (Ne.symm (hzero n))
    have hv_tend := tendsto_zero_of_wardowski_step_bsf hF hω hv_pos
      (bianchini_auxSum_step_le hω hcontr x₀ hzero)
    have hsub : ∀ f : ℕ → W, (∀ n, d (S (T^[n] x₀) (T^[n + 1] x₀)) (f n) ≤ v n) →
        Tendsto (fun n ↦ d (S (T^[n] x₀) (T^[n + 1] x₀)) (f n)) atTop (nhds 0) := fun f hf ↦
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv_tend
        (fun _ ↦ hd.1.nonneg _ _) hf
    rw [isAsymptoticallyRegularAt_iff]
    refine hd.tendsto_zero_of_tendsto_zero
      (hsub (fun n ↦ T^[n] x₀) fun n ↦ ?_) (hsub (fun n ↦ T^[n + 1] x₀) fun n ↦ ?_)
    · dsimp only [v]; rw [hd.1.symm, auxSum_apply]
      linarith [hd.1.nonneg (T^[n + 1] x₀) (S (T^[n] x₀) (T^[n + 1] x₀))]
    · dsimp only [v]; rw [hd.1.symm, auxSum_apply]
      linarith [hd.1.nonneg (T^[n] x₀) (S (T^[n] x₀) (T^[n + 1] x₀))]

end AsymptoticRegularity

/-! ### Fixed-Point Theorem for Bianchini $S^F$-Contractions (Theorem 14) -/

section FixedPointTheorem

variable {W : Type*}

/-- Fixed-point uniqueness for Bianchini $S^F$-contractions when $S(\xi, \xi) = \xi$. -/
theorem eq_of_isFixedPt_isBianchiniSFContraction {s : ℝ} {d : W → W → ℝ}
    (hd : SuperMetric.IsSuperMetric s d) {S : W → W → W} (hS : ∀ x, S x x = x)
    {F : ℝ → ℝ} {T : W → W} (hT : IsBianchiniSFContraction d S F T)
    {u v : W} (hu : IsFixedPt T u) (hv : IsFixedPt T v) : u = v := by
  by_contra huv
  rw [isBianchiniSFContraction_iff] at hT
  obtain ⟨ω, hβ⟩ := hT
  rw [isBianchiniSFContractionWith_iff] at hβ
  obtain ⟨_, _, hcond1, _⟩ := hβ
  have haux : auxSum d S (T u) (T v) ≠ 0 := by
    rw [hu.eq, hv.eq]
    exact (auxSum_pos_of_ne hd S huv).ne'
  rcases hcond1 u v haux with h1 | h2
  · rw [hu.eq] at h1
    exact h1 (auxSum_self_of_idemp hd hS u)
  · rw [hv.eq] at h2
    exact h2 (auxSum_self_of_idemp hd hS v)

/-- Theorem 14 (orbit-convergence formulation): every Bianchini
$S^F$-contraction with $S(\xi, \xi) = \xi$ and orbital sequential continuity on a super-metric
space in which all Picard orbits converge is a Picard operator. -/
theorem isPicardOperator_of_isBianchiniSFContraction_of_converges {s : ℝ} {d : W → W → ℝ}
    (hd : SuperMetric.IsSuperMetric s d) {S : W → W → W} (hS : ∀ x, S x x = x)
    {F : ℝ → ℝ} {T : W → W} (hT : IsBianchiniSFContraction d S F T)
    (hcont : HasOrbitalSequentialContinuity d T)
    (horbit : ∀ x₀ : W, ∃ l : W, SuperMetric.ConvergesTo d (fun n ↦ T^[n] x₀) l)
    [Nonempty W] : SuperMetric.IsPicardOperator d T := by
  obtain ⟨x₀⟩ := ‹Nonempty W›
  obtain ⟨u, hu_conv⟩ := horbit x₀
  have hu_fix : IsFixedPt T u := isFixedPt_of_hasOrbitalSequentialContinuity hd hcont hu_conv
  refine ⟨u, ⟨hu_fix, fun y₀ ↦ ?_⟩, fun v ⟨hv_fix, _⟩ ↦
    eq_of_isFixedPt_isBianchiniSFContraction hd hS hT hv_fix hu_fix⟩
  obtain ⟨l, hl_conv⟩ := horbit y₀
  have hl_fix : IsFixedPt T l := isFixedPt_of_hasOrbitalSequentialContinuity hd hcont hl_conv
  rwa [eq_of_isFixedPt_isBianchiniSFContraction hd hS hT hl_fix hu_fix] at hl_conv

/-- Theorem 14 under a triangle inequality `d a b ≤ d a c + d c b`: Wardowski
summability implies summability of consecutive orbit steps and Picard convergence. -/
theorem isPicardOperator_of_isBianchiniSFContraction_of_triangle {s : ℝ} {d : W → W → ℝ}
    (hd : SuperMetric.IsSuperMetric s d) (hcomp : SuperMetric.IsComplete d)
    (htri : ∀ a b c : W, d a b ≤ d a c + d c b) {S : W → W → W} (hS : ∀ x, S x x = x)
    {F : ℝ → ℝ} {T : W → W} (hT : IsBianchiniSFContraction d S F T)
    (hcont : HasOrbitalSequentialContinuity d T) [Nonempty W] :
    SuperMetric.IsPicardOperator d T := by
  refine isPicardOperator_of_isBianchiniSFContraction_of_converges hd hS hT hcont (fun x₀ ↦ ?_)
  obtain ⟨ω, hF, hω, _, hcontr⟩ := isBianchiniSFContraction_iff.mp hT
  let v : ℕ → ℝ := fun n ↦ auxSum d S (T^[n] x₀) (T^[n + 1] x₀)
  by_cases hzero : ∃ n₀ : ℕ, v n₀ = 0
  · obtain ⟨n₀, hn₀⟩ := hzero
    obtain ⟨h1, h2⟩ := (auxSum_eq_zero_iff hd).mp hn₀
    have hfix : IsFixedPt T (T^[n₀] x₀) := by
      have : T^[n₀ + 1] x₀ = T^[n₀] x₀ := h2.trans h1.symm
      rwa [iterate_succ_apply'] at this
    exact ⟨T^[n₀] x₀, convergesTo_of_isFixedPt_iterate hd hfix⟩
  · push Not at hzero
    have hsum_v : Summable v := summable_of_wardowski_step_bsf hF hω
      (fun n ↦ lt_of_le_of_ne (auxSum_nonneg hd S _ _) (Ne.symm (hzero n)))
      (bianchini_auxSum_step_le hω hcontr x₀ hzero)
    refine convergesTo_of_summable_step hd hcomp htri
      (Summable.of_nonneg_of_le (fun _ ↦ hd.nonneg _ _) (fun n ↦ ?_) hsum_v)
    have htr := htri (T^[n] x₀) (T^[n + 1] x₀) (S (T^[n] x₀) (T^[n + 1] x₀))
    rw [hd.symm (S _ _) (T^[n + 1] x₀)] at htr
    dsimp only [v]
    rwa [auxSum_apply]

end FixedPointTheorem

/-! ### Corollaries (Corollaries 15, 16, 17, etc.) -/

section Corollaries

variable {W : Type*}

/-- Corollary 15 (triangle-inequality formulation): every Kannan
$S^F$-contraction with $S(\xi, \xi) = \xi$ and orbital sequential continuity is a Picard
operator. -/
theorem isPicardOperator_of_isKannanSFContraction_of_triangle {s : ℝ} {d : W → W → ℝ}
    (hd : SuperMetric.IsSuperMetric s d) (hcomp : SuperMetric.IsComplete d)
    (htri : ∀ a b c : W, d a b ≤ d a c + d c b) {S : W → W → W} (hS : ∀ x, S x x = x)
    {F : ℝ → ℝ} {T : W → W} (hT : IsKannanSFContraction d S F T)
    (hcont : HasOrbitalSequentialContinuity d T) [Nonempty W] :
    SuperMetric.IsPicardOperator d T :=
  isPicardOperator_of_isBianchiniSFContraction_of_triangle hd hcomp htri hS
    (hT.isBianchiniSFContraction hd) hcont

/-- Corollary 15 (for metric spaces): every Kannan $S^F$-contraction with
$S(\xi, \xi) = \xi$ and orbital sequential continuity on a nonempty complete metric space is a
Picard operator. -/
theorem isPicardOperator_of_isKannanSFContraction_metric [MetricSpace W] [CompleteSpace W]
    [Nonempty W] {S : W → W → W} (hS : ∀ x, S x x = x) {F : ℝ → ℝ} {T : W → W}
    (hT : IsKannanSFContraction (dist : W → W → ℝ) S F T)
    (hcont : HasOrbitalSequentialContinuity (dist : W → W → ℝ) T) :
    SuperMetric.IsPicardOperator (dist : W → W → ℝ) T :=
  isPicardOperator_of_isKannanSFContraction_of_triangle SuperMetric.isSuperMetric_dist
    (SuperMetric.isComplete_dist_iff.mpr inferInstance) (fun a b c ↦ dist_triangle a c b)
    hS hT hcont

/-- Corollary 16 (`\cite{bessem}`): Bessem Samet's $S^K$-contraction fixed-point
theorem on a nonempty complete metric space, deduced from Corollary 15 with
$F(t) = \ln t$. -/
theorem isPicardOperator_of_isSKContraction_metric [MetricSpace W] [CompleteSpace W]
    [Nonempty W] {S : W → W → W} (hS : ∀ x, S x x = x) {T : W → W}
    (hSK : IsSKContraction (dist : W → W → ℝ) S T)
    (hcont : HasOrbitalSequentialContinuity (dist : W → W → ℝ) T) :
    SuperMetric.IsPicardOperator (dist : W → W → ℝ) T :=
  isPicardOperator_of_isKannanSFContraction_metric hS
    (isKannanSFContraction_log_of_isSKContraction SuperMetric.isSuperMetric_dist hSK) hcont

/-- Corollary 17 (orbit-convergence formulation): every $d$-sequentially continuous Bianchini
$S^F$-contraction with $S(\xi, \xi) = \xi$ on a nonempty super-metric space in which all Picard
orbits converge is a Picard operator. -/
theorem isPicardOperator_of_continuous_isBianchiniSFContraction_of_converges {s : ℝ}
    {d : W → W → ℝ} (hd : SuperMetric.IsSuperMetric s d) {S : W → W → W} (hS : ∀ x, S x x = x)
    {F : ℝ → ℝ} {T : W → W} (hT : IsBianchiniSFContraction d S F T)
    (hcont : ∀ (x : ℕ → W) (v : W),
      Tendsto (fun n ↦ d (x n) v) atTop (nhds 0) →
        Tendsto (fun n ↦ d (T (x n)) (T v)) atTop (nhds 0))
    (horbit : ∀ x₀ : W, ∃ l : W, SuperMetric.ConvergesTo d (fun n ↦ T^[n] x₀) l)
    [Nonempty W] : SuperMetric.IsPicardOperator d T :=
  isPicardOperator_of_isBianchiniSFContraction_of_converges hd hS hT
    (hasOrbitalSequentialContinuity_iff.mpr fun u v huv ↦ hcont (fun n ↦ T^[n] u) v huv)
    horbit

/-- Corollary 17 (triangle-inequality formulation): every $d$-sequentially continuous Bianchini
$S^F$-contraction with $S(\xi, \xi) = \xi$ on a nonempty complete super-metric space satisfying
`d a b ≤ d a c + d c b` is a Picard operator. -/
theorem isPicardOperator_of_continuous_isBianchiniSFContraction_of_triangle {s : ℝ}
    {d : W → W → ℝ} (hd : SuperMetric.IsSuperMetric s d) (hcomp : SuperMetric.IsComplete d)
    (htri : ∀ a b c : W, d a b ≤ d a c + d c b) {S : W → W → W} (hS : ∀ x, S x x = x)
    {F : ℝ → ℝ} {T : W → W} (hT : IsBianchiniSFContraction d S F T)
    (hcont : ∀ (x : ℕ → W) (v : W),
      Tendsto (fun n ↦ d (x n) v) atTop (nhds 0) →
        Tendsto (fun n ↦ d (T (x n)) (T v)) atTop (nhds 0))
    [Nonempty W] : SuperMetric.IsPicardOperator d T :=
  isPicardOperator_of_isBianchiniSFContraction_of_triangle hd hcomp htri hS hT
    (hasOrbitalSequentialContinuity_iff.mpr fun u v huv ↦ hcont (fun n ↦ T^[n] u) v huv)

/-- Corollary 17 (for metric spaces): every continuous Bianchini $S^F$-contraction
with $S(\xi, \xi) = \xi$ on a nonempty complete metric space is a Picard operator. -/
theorem isPicardOperator_of_continuous_isBianchiniSFContraction [MetricSpace W] [CompleteSpace W]
    [Nonempty W] {S : W → W → W} (hS : ∀ x, S x x = x) {F : ℝ → ℝ} {T : W → W}
    (hT : IsBianchiniSFContraction (dist : W → W → ℝ) S F T) (hcont : Continuous T) :
    SuperMetric.IsPicardOperator (dist : W → W → ℝ) T :=
  isPicardOperator_of_isBianchiniSFContraction_of_triangle SuperMetric.isSuperMetric_dist
    (SuperMetric.isComplete_dist_iff.mpr inferInstance) (fun a b c ↦ dist_triangle a c b)
    hS hT (hasOrbitalSequentialContinuity_of_continuous hcont)

private lemma tendsto_step_of_tendsto_orbit [PseudoMetricSpace W] {T : W → W} {u v : W}
    (huv : Tendsto (fun n ↦ dist (T^[n] u) v) atTop (nhds 0)) :
    Tendsto (fun n ↦ dist (T^[n] u) (T^[n + 1] u)) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using huv.add (huv.comp (tendsto_add_atTop_nat 1)))
    (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
  change dist (T^[n] u) (T^[n + 1] u) ≤ dist (T^[n] u) v + dist (T^[n + 1] u) v
  rw [dist_comm (T^[n + 1] u) v]
  exact dist_triangle (T^[n] u) v (T^[n + 1] u)

private lemma hasOrbitalSequentialContinuity_of_isBianchiniContraction [MetricSpace W]
    {T : W → W} (hT : IsBianchiniContraction T) :
    HasOrbitalSequentialContinuity (dist : W → W → ℝ) T := by
  rw [isBianchiniContraction_iff] at hT
  obtain ⟨β, hβ⟩ := hT
  rw [isBianchiniContractionWith_iff] at hβ
  obtain ⟨hβ0, hβ1, hle⟩ := hβ
  rw [hasOrbitalSequentialContinuity_iff]
  intro u v huv
  have huv1 : Tendsto (fun n ↦ dist (T^[n + 1] u) v) atTop (nhds 0) :=
    huv.comp (tendsto_add_atTop_nat 1)
  have hstep0 := tendsto_step_of_tendsto_orbit huv
  have hTv0 : dist v (T v) = 0 := by
    refine le_antisymm ?_ dist_nonneg
    have htri : ∀ n : ℕ, dist v (T v) ≤
        dist v (T^[n + 1] u) + β * max (dist (T^[n] u) (T^[n + 1] u)) (dist v (T v)) := by
      intro n
      have hb := hle (T^[n] u) v
      rw [← iterate_succ_apply' T n u] at hb
      exact (dist_triangle v (T^[n + 1] u) (T v)).trans (add_le_add_right hb _)
    have hrhs : Tendsto (fun n : ℕ ↦
        dist v (T^[n + 1] u) + β * max (dist (T^[n] u) (T^[n + 1] u)) (dist v (T v)))
        atTop (nhds (0 + β * max 0 (dist v (T v)))) := by
      have hv1 : Tendsto (fun n ↦ dist v (T^[n + 1] u)) atTop (nhds 0) := by
        simpa only [Function.comp_def, dist_comm] using huv1
      exact hv1.add (tendsto_const_nhds.mul (hstep0.max tendsto_const_nhds))
    have hlim := ge_of_tendsto hrhs (Eventually.of_forall htri)
    rw [zero_add, max_eq_right (dist_nonneg (x := v) (y := T v))] at hlim
    nlinarith [dist_nonneg (x := v) (y := T v)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using tendsto_const_nhds.mul hstep0 :
      Tendsto (fun n ↦ β * dist (T^[n] u) (T^[n + 1] u)) atTop (nhds 0))
    (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
  have hb := hle (T^[n] u) v
  rw [hTv0, max_eq_left dist_nonneg] at hb
  simpa only [iterate_succ_apply'] using hb

/-- Section 3 Corollary (`\cite{bianchini}`): Bianchini's fixed-point theorem deduced from
Theorem 14 by setting $S(\xi, \zeta) = \xi$ and $F(t) = \ln t$. -/
theorem existsUnique_fixedPt_of_isBianchiniContraction_via_bsf [MetricSpace W] [CompleteSpace W]
    [Nonempty W] {T : W → W} (hT : IsBianchiniContraction T) :
    ∃! u : W, IsFixedPt T u := by
  obtain ⟨β, hβ0, hβ1, hle⟩ := isBianchiniContraction_iff.mp hT
  have hBSF : IsBianchiniSFContraction (dist : W → W → ℝ) (fun x _ ↦ x) wardowskiF1 T := by
    rw [isBianchiniSFContraction_iff]
    refine ⟨-Real.log β, isBianchiniSFContractionWith_iff.mpr
      ⟨isWardowskiFunction_wardowskiF1, neg_pos.mpr (Real.log_neg hβ0 hβ1),
        fun x y hne ↦ ?_, fun x y hne ↦ ?_⟩⟩
    · simp only [auxSum_left (dist : W → W → ℝ) _ _ (dist_self _), ne_eq, dist_eq_zero] at hne ⊢
      by_contra hboth; push Not at hboth
      have hb := hle x y
      rw [hboth.1, hboth.2, dist_self, dist_self, max_self, mul_zero] at hb
      rw [hboth.1, hboth.2] at hne
      exact hne (dist_le_zero.mp hb).symm
    · simp only [auxSum_left (dist : W → W → ℝ) _ _ (dist_self _), wardowskiF1_apply] at hne ⊢
      have hpos : 0 < dist (T x) (T y) := by
        rw [dist_comm]; exact lt_of_le_of_ne dist_nonneg (Ne.symm hne)
      rw [dist_comm (T y) (T x), dist_comm (T x) x, dist_comm (T y) y]
      have hmax_pos : 0 < max (dist x (T x)) (dist y (T y)) := by
        by_contra hle0
        have hb := hle x y
        rw [le_antisymm (not_lt.mp hle0) (le_max_of_le_left dist_nonneg), mul_zero] at hb
        linarith
      have hlog := Real.log_le_log hpos (hle x y)
      rw [Real.log_mul hβ0.ne' hmax_pos.ne'] at hlog; linarith
  have hpic := isPicardOperator_of_isBianchiniSFContraction_of_triangle
    SuperMetric.isSuperMetric_dist (SuperMetric.isComplete_dist_iff.mpr inferInstance)
    (fun a b c ↦ dist_triangle a c b) (fun _ ↦ rfl) hBSF
    (hasOrbitalSequentialContinuity_of_isBianchiniContraction hT)
  obtain ⟨u, ⟨hu, _⟩, _⟩ := hpic
  exact ⟨u, hu, fun v hv ↦
    eq_of_isFixedPt_isBianchiniSFContraction SuperMetric.isSuperMetric_dist
      (fun _ ↦ rfl) hBSF hv hu⟩

private lemma hasOrbitalSequentialContinuity_of_isKannanFContraction [MetricSpace W]
    {F : ℝ → ℝ} {T : W → W} (hT : IsKannanFContraction F T) :
    HasOrbitalSequentialContinuity (dist : W → W → ℝ) T := by
  rw [isKannanFContraction_iff] at hT
  obtain ⟨ω, hβ⟩ := hT
  rw [isKannanFContractionWith_iff] at hβ
  obtain ⟨hF, hω, _, hcond2⟩ := hβ
  rw [hasOrbitalSequentialContinuity_iff]
  intro u v huv
  have huv1 : Tendsto (fun n ↦ dist (T^[n + 1] u) v) atTop (nhds 0) :=
    huv.comp (tendsto_add_atTop_nat 1)
  have hfix : T v = v := by
    by_contra hne
    have hpos : 0 < dist v (T v) := dist_pos.mpr (Ne.symm hne)
    have hstep0 := tendsto_step_of_tendsto_orbit huv
    have hq : 0 < dist v (T v) / 4 := by positivity
    obtain ⟨n, hn1, hn2⟩ :=
      ((hstep0.eventually (gt_mem_nhds hq)).and (huv1.eventually (gt_mem_nhds hq))).exists
    have hTne : T (T^[n] u) ≠ T v := by
      intro heq
      rw [← iterate_succ_apply' T n u] at heq
      rw [heq, dist_comm] at hn2
      linarith
    have hcond := hcond2 (T^[n] u) v hTne
    simp only [iterate_succ_apply'] at hn1 hn2
    have havg_pos : 0 < (dist (T^[n] u) (T (T^[n] u)) + dist v (T v)) / 2 := by
      linarith [dist_nonneg (x := T^[n] u) (y := T (T^[n] u)), hpos]
    have hlt_avg := hF.lt_of_add_le hω hcond (dist_pos.mpr hTne) havg_pos
    have htri := dist_triangle v (T (T^[n] u)) (T v)
    rw [dist_comm v (T (T^[n] u))] at htri
    linarith
  rw [hfix]
  simpa only [← iterate_succ_apply' T] using huv1

/-- Section 3 Corollary (`\cite{batra}`): Batra–Gupta–Sahni's Kannan $F$-contraction fixed-point
theorem deduced from Corollary 15 by setting $S(\xi, \zeta) = \xi$. -/
theorem existsUnique_fixedPt_of_isKannanFContraction_via_bsf [MetricSpace W] [CompleteSpace W]
    [Nonempty W] {F : ℝ → ℝ} {T : W → W} (hT : IsKannanFContraction F T) :
    ∃! u : W, IsFixedPt T u := by
  have hKSF := hT.isKannanSFContraction
  have hpic := isPicardOperator_of_isKannanSFContraction_metric (fun _ ↦ rfl) hKSF
    (hasOrbitalSequentialContinuity_of_isKannanFContraction hT)
  obtain ⟨u, ⟨hu, _⟩, _⟩ := hpic
  exact ⟨u, hu, fun v hv ↦
    eq_of_isFixedPt_isBianchiniSFContraction SuperMetric.isSuperMetric_dist
      (fun _ ↦ rfl) (hKSF.isBianchiniSFContraction SuperMetric.isSuperMetric_dist) hv hu⟩

end Corollaries

end Papers.arxiv_2603_10556
