module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Extremal Spanning Trees of Random Marked Graphs with Independent Edge
Weights", arXiv:2609.26162 (v1), https://arxiv.org/abs/2609.26162. Original paper copyright (c)
2026 Ghurumuruhan Ganesan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2609_26162.GraphConnectivity
public import Papers.arxiv_2609_26162.RandomMarkedGraph

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2609_26162.MstLightSubgraph
import Papers.arxiv_2609_26162.MstWeak

/-!
# MST Repeater Corollary (`arXiv:2609.26162`, Corollary 3 / Example 2)

Formalization of Example 2, Corollary 3 (lines 409–425), and the Section 11 proof
(`cor_mst_repeat`) of Ghurumuruhan Ganesan, *"Extremal Spanning Trees of Random Marked Graphs with
Independent Edge Weights"* (`arXiv:2609.26162v1`), together with the literal `(2.12)`
counterexample (`cor_mst_repeat_literal_gn_counterexample`).

## Main declarations

- `cor_mst_repeat`: high-probability connectivity, $\Theta(1/p) \le \tau_n \le O(\log n / p)$,
  expectation bounds, and $L^2$ convergence for the terminals-with-repeaters model (repaired).
- `cor_mst_repeat_literal_gn_counterexample`: counterexample showing that under literal `(2.12)`
  (`P(X_i = 0) = g_n = o(1)`), both `(2.26)` and `(2.27)` fail for every `δ₂ > 0`.

## Source correspondence

- `mst_cmb_pap16.tex` (`arXiv:2609.26162v1`):
  - Section 2, Example 2 & Corollary 3 (lines 409–426, eqs. `(2.26)`–`(2.27)`).
  - Section 11 (lines 2019–2038): proof of Corollary 3.

## Formalization notes

In `arXiv:2609.26162v1`, Example 2 (lines 409–425) cites `(2.12)`
(`P(X_i = 0) = g_n = 1 - P(X_i = 1)`) with `g_n = o(1)` to *"install as many repeaters as
possible"* (line 415) while bounding `E[r^2(x, X_1)] ≤ 1 + h_n^2 g_n` (line 2025). Under literal
`(2.12)` with `g_n = o(1)`, `P(X_i = 1) → 1` and `(2.26)`–`(2.27)` fail
(`cor_mst_repeat_literal_gn_counterexample`); `cor_mst_repeat` uses `q_n = P(X_i = 1) = o(1)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_26162

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal

/-! ### 1. Shared Asymptotic, `L^2`, Two-Point, and Power-Law Helpers -/

section SharedHelpers

private lemma one_le_log_of_four_le {n : ℕ} (hn4 : 4 ≤ n) : 1 ≤ Real.log n := by
  have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  exact (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))

private lemma rpow_prob_mem_Ioo {β : ℝ} (hβ0 : 0 < β) {n : ℕ} (hn2 : 2 ≤ n) :
    1 / (n : ℝ) ^ β ∈ Set.Ioo (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact ⟨by positivity, (div_lt_one (Real.rpow_pos_of_pos hn_pos β)).mpr
    (Real.one_lt_rpow (Nat.one_lt_cast.mpr (by omega)) hβ0)⟩

private lemma rpow_prob_mul_eq {β : ℝ} {n : ℕ} (hn1 : 1 ≤ n) :
    (n : ℝ) * (1 / (n : ℝ) ^ β) = (n : ℝ) ^ (1 - β) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [mul_one_div, Real.rpow_sub hn_pos, Real.rpow_one]

private lemma tendsto_nat_rpow_neg {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-c)) atTop (nhds 0) :=
  (tendsto_inv_atTop_zero.comp
    ((tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop)).congr
    fun n ↦ (Real.rpow_neg (Nat.cast_nonneg n) c).symm

private lemma tendsto_inv_nat_rpow {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ c) atTop (nhds 0) :=
  (tendsto_nat_rpow_neg hc).congr fun n ↦ by rw [Real.rpow_neg (Nat.cast_nonneg n), one_div]

private lemma tendsto_rpow_prob_mul_atTop {β : ℝ} (hβ1 : β < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 / (n : ℝ) ^ β)) atTop atTop :=
  ((tendsto_rpow_atTop (sub_pos.mpr hβ1)).comp tendsto_natCast_atTop_atTop).congr'
    (eventually_atTop.mpr ⟨1, fun _ hn1 ↦ (rpow_prob_mul_eq hn1).symm⟩)

private lemma tendsto_rpow_log_mul_rpow_neg {a c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (Real.log n) ^ a * (n : ℝ) ^ (-c)) atTop (nhds 0) := by
  by_cases ha : 0 < a
  · have hdiv : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (c / a)) atTop (nhds 0) :=
      ((isLittleO_log_rpow_atTop (div_pos hc ha)).tendsto_div_nhds_zero).comp
        tendsto_natCast_atTop_atTop
    have hpow : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) / (n : ℝ) ^ (c / a)) ^ a)
        atTop (nhds 0) := by
      simpa only [Function.comp_def, Real.zero_rpow ha.ne'] using
        (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.comp hdiv
    refine hpow.congr' (eventually_atTop.mpr ⟨1, fun n hn1 ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [Real.div_rpow (Real.log_nonneg (by exact_mod_cast hn1)) (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le, div_mul_cancel₀ c ha.ne', div_eq_mul_inv,
      ← Real.rpow_neg hn_pos.le]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_nat_rpow_neg hc)
      (eventually_ge_atTop 1 |>.mono fun n hn1 ↦ mul_nonneg
        (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) a)
        (Real.rpow_nonneg (Nat.cast_nonneg n) (-c)))
      (eventually_ge_atTop 4 |>.mono fun n hn4 ↦ mul_le_of_le_one_left
        (Real.rpow_nonneg (Nat.cast_nonneg n) (-c))
        (Real.rpow_le_one_of_one_le_of_nonpos (one_le_log_of_four_le hn4) (not_lt.mp ha)))

private lemma eventually_mul_rpow_log_le_rpow {a c M : ℝ} (hc : 0 < c) (hM : 0 < M) :
    ∀ᶠ n : ℕ in atTop, M * (Real.log n) ^ a ≤ (n : ℝ) ^ c := by
  filter_upwards [(tendsto_rpow_log_mul_rpow_neg (a := a) hc).eventually
    (gt_mem_nhds (inv_pos.mpr hM)), eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1 := (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hn hM)
    (Real.rpow_pos_of_pos hn_pos c)).trans_eq (by rw [mul_inv_cancel₀ hM.ne', one_mul])
  refine h1.le.trans' (le_of_eq ?_)
  calc M * (Real.log n) ^ a
      = M * ((Real.log n) ^ a * ((n : ℝ) ^ (-c) * (n : ℝ) ^ c)) := by
        rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    _ = _ := by ring

private lemma eventually_rpow_prob_lb {β M : ℝ} (hβ1 : β < 1) (hM : 0 < M) :
    ∀ᶠ n : ℕ in atTop, M * Real.log n / n ≤ 1 / (n : ℝ) ^ β := by
  filter_upwards [eventually_mul_rpow_log_le_rpow (a := 1) (sub_pos.mpr hβ1) hM,
    eventually_ge_atTop 1] with n hlog hn1
  rw [div_le_iff₀ (by exact_mod_cast hn1 : (0 : ℝ) < n), mul_comm (1 / (n : ℝ) ^ β),
    rpow_prob_mul_eq hn1]
  simpa only [Real.rpow_one] using hlog

private lemma tendsto_eLpNorm_of_var_bd {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ} {C₁ C₂ a c d : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (P n))
    (hlp : ∀ᶠ n in atTop, MemLp (X n) 2 (P n))
    (hmean_pos : ∀ᶠ n in atTop, 0 < ∫ ω, X n ω ∂(P n))
    (hvar_bd : ∀ᶠ n in atTop, variance (X n) (P n) / (∫ ω, X n ω ∂(P n)) ^ 2 ≤
      C₁ * ((Real.log n) ^ a * (n : ℝ) ^ (-c)) + C₂ * (n : ℝ) ^ (-d)) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ X n ω / (∫ ω', X n ω' ∂(P n)) - 1) 2 (P n))
      atTop (nhds 0) := by
  have hsum_lim : Tendsto (fun n : ℕ ↦
      C₁ * ((Real.log n) ^ a * (n : ℝ) ^ (-c)) + C₂ * (n : ℝ) ^ (-d)) atTop (nhds 0) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_rpow_log_mul_rpow_neg hc).const_mul C₁).add ((tendsto_nat_rpow_neg hd).const_mul C₂)
  have hvar : Tendsto (fun n ↦ variance (X n) (P n) / (∫ ω, X n ω ∂(P n)) ^ 2)
      atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
      (Eventually.of_forall fun _ ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hvar_bd
  have hcont : ContinuousAt (fun x : ℝ ↦ ENNReal.ofReal (x ^ (2 : ℝ)⁻¹)) 0 :=
    ENNReal.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const 0 (2 : ℝ)⁻¹ (Or.inr (by norm_num)))
  have hlim0 := hcont.tendsto.comp hvar
  rw [Real.zero_rpow (by norm_num), ENNReal.ofReal_zero] at hlim0
  refine hlim0.congr' ?_
  filter_upwards [hprob, hlp, hmean_pos] with n _ hXn hm_pos
  let m : ℝ := ∫ ω, X n ω ∂(P n)
  have hfn : (fun ω ↦ X n ω / m - 1) = fun ω ↦ m⁻¹ * (X n ω - m) := by
    ext ω; rw [mul_sub, mul_comm m⁻¹ m, mul_inv_cancel₀ hm_pos.ne', inv_mul_eq_div]
  change ENNReal.ofReal ((variance (X n) (P n) / m ^ 2) ^ (2 : ℝ)⁻¹) =
    eLpNorm (fun ω ↦ X n ω / m - 1) 2 (P n)
  have hY_lp : MemLp (fun ω ↦ m⁻¹ * (X n ω - m)) 2 (P n) := by
    simpa only [Pi.sub_apply] using (hXn.sub (memLp_const m)).const_mul m⁻¹
  rw [hfn, MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top hY_lp]
  simp only [ENNReal.toReal_ofNat]; congr 2
  have hint_eq : (fun ω ↦ ‖m⁻¹ * (X n ω - m)‖ ^ (2 : ℝ)) =
      fun ω ↦ m⁻¹ ^ 2 * (X n ω - m) ^ 2 := by
    ext ω; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [hint_eq, integral_const_mul, ← variance_eq_integral hXn.aestronglyMeasurable.aemeasurable,
    div_eq_inv_mul, inv_pow]

private lemma tendsto_prob_ge_one_sub_to_one {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {A : ∀ n, Set (Ω n)} {ε : ℕ → ℝ}
    (hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (P n))
    (hlo : ∀ᶠ n in atTop, 1 - ε n ≤ (P n).real (A n)) (hε : Tendsto ε atTop (nhds 0)) :
    Tendsto (fun n ↦ (P n).real (A n)) atTop (nhds 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using tendsto_const_nhds.sub hε) tendsto_const_nhds hlo
    (hprob.mono fun _ _ ↦ measureReal_le_one)

private def twoPointDirac (p₀ p₁ : ℝ) : Measure ℝ :=
  ENNReal.ofReal p₀ • Measure.dirac (0 : ℝ) + ENNReal.ofReal p₁ • Measure.dirac (1 : ℝ)

private lemma isProbabilityMeasure_twoPointDirac {p₀ p₁ : ℝ} (h0 : 0 ≤ p₀) (h1 : 0 ≤ p₁)
    (hsum : p₀ + p₁ = 1) : IsProbabilityMeasure (twoPointDirac p₀ p₁) := by
  refine ⟨?_⟩
  simp only [twoPointDirac, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add h0 h1, hsum, ENNReal.ofReal_one]

private lemma integral_twoPointDirac {p₀ p₁ : ℝ} (h0 : 0 ≤ p₀) (h1 : 0 ≤ p₁) (f : ℝ → ℝ) :
    ∫ x, f x ∂(twoPointDirac p₀ p₁) = p₀ * f 0 + p₁ * f 1 := by
  have hi0 : Integrable f (ENNReal.ofReal p₀ • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (a := (0 : ℝ)) (by simp [eNorm_lt_top])).smul_measure ENNReal.ofReal_ne_top
  have hi1 : Integrable f (ENNReal.ofReal p₁ • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (a := (1 : ℝ)) (by simp [eNorm_lt_top])).smul_measure ENNReal.ofReal_ne_top
  rw [twoPointDirac, integral_add_measure hi0 hi1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal h1,
    smul_eq_mul, smul_eq_mul]

private lemma twoPointDirac_real_compl_singleton_one {p₀ p₁ : ℝ} (h0 : 0 ≤ p₀) :
    (twoPointDirac p₀ p₁).real ({(1 : ℝ)}ᶜ) = p₀ := by
  have hm : MeasurableSet ({(1 : ℝ)}ᶜ) := (measurableSet_singleton (1 : ℝ)).compl
  rw [measureReal_def, twoPointDirac, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' (0 : ℝ) hm, Measure.dirac_apply' (1 : ℝ) hm]
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, zero_ne_one, not_false_eq_true,
    Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one, not_true_eq_false,
    Set.indicator_of_notMem, mul_zero, add_zero, ENNReal.toReal_ofReal h0]

private lemma measure_Iic_zero_uniformUnit :
    (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Iic 0) = 0 := by
  rw [Measure.restrict_apply measurableSet_Iic,
    show Set.Iic (0 : ℝ) ∩ Set.Icc (0 : ℝ) 1 = {0} by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_singleton_iff]
      exact ⟨fun ⟨hx0, h0x, _⟩ ↦ le_antisymm hx0 h0x,
        by rintro rfl; exact ⟨le_rfl, le_rfl, zero_le_one⟩⟩, Real.volume_singleton]

private lemma measure_Ioi_one_uniformUnit :
    (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Ioi 1) = 0 := by
  rw [Measure.restrict_apply measurableSet_Ioi,
    show Set.Ioi (1 : ℝ) ∩ Set.Icc (0 : ℝ) 1 = ∅ by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]; intro hx1 _ hx2; linarith, measure_empty]

private lemma integrable_sq_of_support_Ioc {μW : Measure ℝ} [IsProbabilityMeasure μW]
    (hW0 : μW (Set.Iic 0) = 0) (hW1 : μW (Set.Ioi 1) = 0) :
    Integrable (fun w : ℝ ↦ |w| ^ (2 : ℝ)) μW ∧
      ∫ w : ℝ, |w| ^ (2 : ℝ) ∂μW ≤ 1 ∧ Integrable (fun w : ℝ ↦ w ^ 2) μW := by
  have hae_Ioc : ∀ᵐ w ∂μW, w ∈ Set.Ioc (0 : ℝ) 1 := ae_iff.mpr <| by
    change μW (Set.Ioc (0 : ℝ) 1)ᶜ = 0
    rw [show (Set.Ioc (0 : ℝ) 1)ᶜ = Set.Iic (0 : ℝ) ∪ Set.Ioi 1 by
      ext y; rcases le_or_gt y 0 with h | h <;> simp [h, not_lt]]
    exact measure_union_null hW0 hW1
  have hint_abs : Integrable (fun w : ℝ ↦ |w| ^ (2 : ℝ)) μW :=
    (integrable_const (1 : ℝ)).mono'
      ((continuous_abs.measurable.pow_const 2).aestronglyMeasurable)
      (hae_Ioc.mono fun w hw ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg w) 2), abs_of_pos hw.1]
        exact Real.rpow_le_one hw.1.le hw.2 zero_le_two)
  have hint_le : ∫ w : ℝ, |w| ^ (2 : ℝ) ∂μW ≤ 1 :=
    (integral_mono_ae hint_abs (integrable_const (1 : ℝ)) (hae_Ioc.mono fun w hw ↦ by
      dsimp only; rw [Real.rpow_two, sq_abs]; nlinarith [hw.1, hw.2])).trans_eq (by simp)
  exact ⟨hint_abs, hint_le,
    hint_abs.congr (ae_of_all _ fun w ↦ by dsimp only; rw [Real.rpow_two, sq_abs])⟩

private lemma memLp_two_mstCost_of_bounded_factor {n : ℕ} {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    (hW0 : μW (Set.Iic 0) = 0) (hW1 : μW (Set.Ioi 1) = 0)
    {pEdge : Edge n → ℝ} (hp : ∀ e, pEdge e ∈ Set.Icc (0 : ℝ) 1)
    {r : S → S → ℝ} (hr_meas : Measurable (Function.uncurry r))
    (hr_nn : ∀ x y, 0 ≤ r x y) (hr_symm : ∀ x y, r x y = r y x)
    {M_r : ℝ} (hM_r : 0 ≤ M_r) (hr_le : ∀ x y, r x y ≤ M_r) :
    MemLp (mstCost r) 2 (graphMeasure μX μW pEdge) := by
  let P := graphMeasure μX μW pEdge
  have := isProbabilityMeasure_graphMeasure μX μW hp
  have hae_le1 : ∀ᵐ ω ∂P, ∀ e : Edge n, edgeWeight ω e ≤ 1 := by
    rw [ae_all_iff]; intro e; rw [ae_iff]
    rw [show {ω : GraphConfig n S | ¬ edgeWeight ω e ≤ 1} = (fun ω ↦ edgeWeight ω e) ⁻¹' Set.Ioi 1
        by ext; simp, ← Measure.map_apply (measurable_edgeWeight e) measurableSet_Ioi,
      (hasLaw_edgeWeight μX μW hp e).map_eq]
    exact hW1
  refine memLp_of_bounded (a := 0) (b := (Fintype.card (Edge n) : ℝ) * M_r) ?_
    (measurable_mstCost hr_meas).aestronglyMeasurable 2
  filter_upwards [ae_edgeWeight_nonneg μX μW hW0 hp, hae_le1] with ω hW0_ω hW1_ω
  refine ⟨mstCost_nonneg hr_nn hW0_ω, (mstCost_le_sum_edgeCostFn hr_nn hW0_ω).trans ?_⟩
  refine (Finset.sum_le_sum fun ⟨z, hz⟩ _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  induction z using Sym2.ind with | _ u v =>
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hz
    rw [edgeCostFn_mk hr_symm ω huv]
    exact (mul_le_mul (hr_le _ _) (hW1_ω (mkEdge u v huv)) (hW0_ω (mkEdge u v huv)) hM_r).trans_eq
      (mul_one M_r)

end SharedHelpers

/-! ### 2. Corollary 3: Terminals with Repeaters and Literal `(2.12)` Counterexample -/

section RepeaterCorollaries

private lemma cdf_edgeCost_ge_one {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    (hW0 : μW (Set.Iic 0) = 0) {r : S → S → ℝ} (hr_meas : Measurable (Function.uncurry r))
    (hr_ge1 : ∀ x y, 1 ≤ r x y) :
    ∀ x > 0, ProbabilityTheory.cdf (edgeCostMeasure μX μW r) x ≤ ProbabilityTheory.cdf μW x := by
  intro x _
  let μP := (μX.prod μX).prod μW
  have := isProbabilityMeasure_edgeCostMeasure μX μW hr_meas
  have hf : Measurable (fun q : (S × S) × ℝ ↦ r q.1.1 q.1.2 * q.2) :=
    (hr_meas.comp measurable_fst).mul measurable_snd
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real, edgeCostMeasure_def,
    measureReal_def, measureReal_def, Measure.map_apply hf measurableSet_Iic]
  have hnull : μP {q | q.2 ≤ 0} = 0 := by
    rw [show {q : (S × S) × ℝ | q.2 ≤ 0} = Set.univ ×ˢ Set.Iic 0 by ext; simp,
      Measure.prod_prod, hW0, mul_zero]
  have hae_pos : ∀ᵐ q ∂μP, 0 < q.2 :=
    ae_iff.mpr ((congrArg μP (by ext q; exact not_lt)).trans hnull)
  refine ENNReal.toReal_mono (measure_ne_top μW _)
    ((measure_mono_ae (s := _) (t := Set.univ ×ˢ Set.Iic x) ?_).trans_eq
      (by rw [Measure.prod_prod, measure_univ, one_mul]))
  filter_upwards [hae_pos] with q hq2 hq_le
  exact ⟨trivial, (le_mul_of_one_le_left hq2.le (hr_ge1 q.1.1 q.1.2)).trans hq_le⟩

/-- Spatial-free MST repeater network asymptotic bounds: in the terminals-with-repeaters model with
non-repeater probability `q n = P(X_i = 1) → 0`, penalty factor `h n → ∞` satisfying
`(h n) ^ 2 * q n ≤ M` eventually, uniform edge weights on `[0, 1]`, and homogeneous edge
probability `p n = 1 / n ^ β` (`0 < β < 1`), there exist constants `δ₁, δ₂ > 0` such that
`randomGraph` is connected and `δ₁ / p n ≤ mstCost ≤ δ₂ * log n / p n` with probability tending to
`1`, `δ₁ / p n ≤ E[mstCost] ≤ δ₂ * log n / p n` eventually, and `mstCost / E[mstCost] → 1` in
`L^2` as `n → ∞`. -/
theorem cor_mst_repeat {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {q h : ℕ → ℝ} (hq_bds : ∀ n, 0 ≤ q n ∧ q n ≤ 1)
    (hq_o1 : Filter.Tendsto q Filter.atTop (nhds 0))
    (hh_pos : ∀ n, 0 < h n) (hh_inf : Filter.Tendsto h Filter.atTop Filter.atTop)
    (hhq_bdd : ∃ M > 0, ∀ᶠ n in Filter.atTop, (h n) ^ 2 * q n ≤ M) :
    let μX : ℕ → Measure ℝ := fun n ↦
      ENNReal.ofReal (1 - q n) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (q n) • Measure.dirac (1 : ℝ)
    let r : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ if x * y = 0 then 1 else h n
    let μW : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let p : ℕ → ℝ := fun n ↦ 1 / (n : ℝ) ^ β
    let P : ∀ n, Measure (GraphConfig n ℝ) := fun n ↦
      graphMeasure (μX n) μW (fun _ : Edge n ↦ p n)
    ∃ δ₁ > 0, ∃ δ₂ > 0,
      Filter.Tendsto (fun n : ℕ ↦ (P n).real (eventConn ∅ ∩
        {ω | δ₁ / p n ≤ mstCost (r n) ω ∧
          mstCost (r n) ω ≤ δ₂ * Real.log n / p n})) Filter.atTop (nhds 1) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        δ₁ / p n ≤ ∫ ω, mstCost (r n) ω ∂(P n) ∧
          ∫ ω, mstCost (r n) ω ∂(P n) ≤ δ₂ * Real.log n / p n) ∧
      (∀ᶠ n : ℕ in Filter.atTop, MemLp (mstCost (r n)) 2 (P n)) ∧
      Filter.Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦
        mstCost (r n) ω / (∫ ω', mstCost (r n) ω' ∂(P n)) - 1) 2 (P n))
        Filter.atTop (nhds 0) := by
  intro μX r μW p P
  obtain ⟨M, hM_pos, hhq_ev⟩ := hhq_bdd
  have := isProbabilityMeasure_uniformUnit
  have hW0 : μW (Set.Iic 0) = 0 := measure_Iic_zero_uniformUnit
  have hW1 : μW (Set.Ioi 1) = 0 := measure_Ioi_one_uniformUnit
  obtain ⟨hW_abs2, hW_mom, _⟩ := integrable_sq_of_support_Ioc hW0 hW1
  obtain ⟨lam, hlam_pos, p₀, hp₀_pos, N_wk, hwk⟩ := thm_min_cst_weak
    (a₀ := 1 / 6) (b₀ := 1) (γ₀ := 1 / 3) (B := 1 + M) (s := 2) (c₁ := 1) (c₂ := 1) (γ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) le_rfl one_pos one_pos
    (by norm_num)
  let δ₁ : ℝ := 1 / lam ^ 2
  let δ₂ : ℝ := lam ^ 2 + 1
  have hδ₁_pos : 0 < δ₁ := by positivity
  refine ⟨δ₁, hδ₁_pos, δ₂, by positivity, ?_⟩
  have hp_lim : Tendsto p atTop (nhds 0) := tendsto_inv_nat_rpow hβ0
  have hnp_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop atTop :=
    tendsto_rpow_prob_mul_atTop hβ1
  have hcore : ∀ᶠ n : ℕ in atTop,
      (P n).real (eventConn ∅ ∩
        {ω | δ₁ / p n ≤ mstCost (r n) ω ∧ mstCost (r n) ω ≤ δ₂ * Real.log n / p n}) ≥
        1 - lam * p n ∧
      (δ₁ / p n ≤ ∫ ω, mstCost (r n) ω ∂(P n) ∧
        ∫ ω, mstCost (r n) ω ∂(P n) ≤ δ₂ * Real.log n / p n) ∧
      MemLp (mstCost (r n)) 2 (P n) ∧
      variance (mstCost (r n)) (P n) ≤ lam ^ 3 * (Real.log n) ^ 2 / p n + 1 / (n : ℝ) ^ 4 := by
    filter_upwards [eventually_ge_atTop (max N_wk 4), hh_inf.eventually_ge_atTop 1, hhq_ev,
      hq_o1.eventually (gt_mem_nhds zero_lt_one),
      (hp_lim.eventually (gt_mem_nhds hp₀_pos)).mono fun _ h ↦ h.le,
      hnp_lim.eventually_ge_atTop (max 2 (2 / lam)),
      eventually_rpow_prob_lb hβ1 (by positivity : 0 < 2 * lam)] with
      n hn hhn1 hhq_n hq_lt1 hp_ub hnp_ge hp_lb
    have hn4 : 4 ≤ n := (le_max_right _ _).trans hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hlog_ge1 : 1 ≤ Real.log n := one_le_log_of_four_le hn4
    have hp_Ioo : p n ∈ Set.Ioo (0 : ℝ) 1 := rpow_prob_mem_Ioo hβ0 (by omega)
    have hp_Icc : ∀ _ : Edge n, p n ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ Set.Ioo_subset_Icc_self hp_Ioo
    have hp_pos : 0 < p n := hp_Ioo.1
    have hq0 : 0 ≤ 1 - q n := sub_nonneg.mpr hq_lt1.le
    have hq1 : 0 ≤ q n := (hq_bds n).1
    have : IsProbabilityMeasure (μX n) :=
      isProbabilityMeasure_twoPointDirac hq0 hq1 (sub_add_cancel 1 (q n))
    have : IsProbabilityMeasure (P n) := isProbabilityMeasure_graphMeasure (μX n) μW hp_Icc
    have hr_meas : Measurable (Function.uncurry (r n)) := Measurable.ite
      (measurableSet_eq_fun (measurable_fst.mul measurable_snd) measurable_const)
      measurable_const measurable_const
    have hr_ge1 : ∀ x y, 1 ≤ r n x y := fun x y ↦ by
      dsimp [r]; split_ifs <;> [exact le_rfl; exact hhn1]
    have hr_pos : ∀ x y, 0 < r n x y := fun x y ↦ zero_lt_one.trans_le (hr_ge1 x y)
    have hr_symm : ∀ x y, r n x y = r n y x := fun x y ↦ by dsimp [r]; rw [mul_comm]
    have hr_int2 : ∀ x : ℝ,
        Integrable (fun y ↦ (r n x y) ^ 2) (μX n) ∧ ∫ y, (r n x y) ^ 2 ∂(μX n) ≤ 1 + M := by
      intro x
      refine ⟨(integrable_const (max 1 ((h n) ^ 2))).mono'
        ((hr_meas.comp ((measurable_const (a := x)).prodMk measurable_id)).pow_const
          2).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp [r]; split_ifs
          · simp only [one_pow, le_sup_iff, le_refl, true_or]
          · exact le_max_right _ _), ?_⟩
      change ∫ y, (r n x y) ^ 2 ∂twoPointDirac (1 - q n) (q n) ≤ 1 + M
      rw [integral_twoPointDirac hq0 hq1]
      have hr0 : (r n x 0) ^ 2 = 1 := by simp [r]
      have hr1 : (r n x 1) ^ 2 ≤ 1 + (h n) ^ 2 := by
        dsimp [r]; split_ifs <;> [linarith [sq_nonneg (h n)]; linarith]
      have hbd1 : (1 - q n) * (r n x 0) ^ 2 + q n * (r n x 1) ^ 2 ≤
          (1 - q n) * 1 + q n * (1 + (h n) ^ 2) :=
        add_le_add (by rw [hr0]) (mul_le_mul_of_nonneg_left hr1 hq1)
      linarith [hhq_n]
    have hdom : ∀ x > 0, 1 * ProbabilityTheory.cdf (edgeCostMeasure (μX n) μW (r n)) (1 * x) ≤
        ProbabilityTheory.cdf μW x := fun x hx ↦ by
      rw [one_mul, one_mul]; exact cdf_edgeCost_ge_one (μX n) μW hW0 hr_meas hr_ge1 x hx
    obtain ⟨hdev, hexp_lo, hexp_up, hvar⟩ := hwk ((le_max_left _ _).trans hn)
      (uniformEdgeProb_const hn4 hp_Ioo) hp_lb hp_ub (μX n) μW hW0 hW_abs2
      (hW_mom.trans (by linarith)) hr_meas hr_pos hr_symm hr_int2 hdom
    have hz_zeta : 1 / (lam * (n : ℝ) * p n) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one (by positivity)).mpr <| by
        linarith [(div_le_iff₀' hlam_pos).mp ((le_max_right _ _).trans hnp_ge)]⟩
    have hz_phi : lam * Real.log n / ((n : ℝ) * p n) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one (by positivity)).mpr <| by
        have := (div_le_iff₀ hn_pos).mp hp_lb; nlinarith [hlog_ge1, hlam_pos]⟩
    have hinv_z : invCdf μW (1 / (lam * (n : ℝ) * p n)) = 1 / (lam * (n : ℝ) * p n) :=
      invCdf_uniformUnit hz_zeta.1 hz_zeta.2
    have hinv_p : invCdf μW (lam * Real.log n / ((n : ℝ) * p n)) =
        lam * Real.log n / ((n : ℝ) * p n) := invCdf_uniformUnit hz_phi.1 hz_phi.2
    rw [hinv_z] at hdev hexp_lo
    rw [hinv_p] at hdev hexp_up hvar
    have hlo_eq : lam⁻¹ * (n : ℝ) * (1 / (lam * (n : ℝ) * p n)) = δ₁ / p n := by
      dsimp [δ₁]; field_simp [hlam_pos.ne', hn_pos.ne', hp_pos.ne']
    have hhi_eq : lam * (n : ℝ) * (lam * Real.log n / ((n : ℝ) * p n)) =
        lam ^ 2 * Real.log n / p n := by
      field_simp [hn_pos.ne', hp_pos.ne']
    have h1n4_le : 1 / (n : ℝ) ^ (1 + (3 : ℝ)) ≤ Real.log n / p n := by
      rw [show (1 + (3 : ℝ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact ((div_le_one (by positivity)).mpr (by norm_cast; exact Nat.one_le_pow 4 n hn1)).trans
        ((le_div_iff₀ hp_pos).mpr ((one_mul (p n)).symm ▸ hp_Ioo.2.le.trans hlog_ge1))
    have hhi_le : lam ^ 2 * Real.log n / p n ≤ δ₂ * Real.log n / p n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by dsimp [δ₂]; linarith) (by positivity)) hp_pos.le
    refine ⟨hdev.trans (measureReal_mono fun ω ⟨hc, h1, h2⟩ ↦ ⟨hc, hlo_eq ▸ h1,
      (hhi_eq ▸ h2).trans hhi_le⟩), ⟨hlo_eq ▸ hexp_lo, ?_⟩, ?_, ?_⟩
    · rw [hhi_eq] at hexp_up; dsimp [δ₂]; rw [add_mul, one_mul, add_div]
      exact hexp_up.trans (add_le_add le_rfl h1n4_le)
    · exact memLp_two_mstCost_of_bounded_factor (M_r := h n) (μX n) μW hW0 hW1 hp_Icc hr_meas
        (fun x y ↦ (hr_pos x y).le) hr_symm (hh_pos n).le
        fun x y ↦ by dsimp [r]; split_ifs <;> [exact hhn1; exact le_rfl]
    · refine hvar.trans_eq ?_
      rw [show (1 + (3 : ℝ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      congr 1; field_simp [hn_pos.ne', hp_pos.ne']
  have hprob_ev : ∀ᶠ n : ℕ in atTop, IsProbabilityMeasure (P n) := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have : IsProbabilityMeasure (μX n) :=
      isProbabilityMeasure_twoPointDirac (sub_nonneg.mpr (hq_bds n).2) (hq_bds n).1
        (sub_add_cancel 1 (q n))
    exact isProbabilityMeasure_graphMeasure (μX n) μW
      fun _ ↦ Set.Ioo_subset_Icc_self (rpow_prob_mem_Ioo hβ0 hn2)
  have hmean_pos : ∀ᶠ n : ℕ in atTop, 0 < ∫ ω, mstCost (r n) ω ∂(P n) := by
    filter_upwards [eventually_ge_atTop 2, hcore] with n hn2 hn
    exact (div_pos hδ₁_pos (rpow_prob_mem_Ioo hβ0 hn2).1).trans_le hn.2.1.1
  have hvar_bd : ∀ᶠ n : ℕ in atTop, variance (mstCost (r n)) (P n) /
      (∫ ω, mstCost (r n) ω ∂(P n)) ^ 2 ≤
      (lam ^ 3 / δ₁ ^ 2) * ((Real.log n) ^ (2 : ℝ) * (n : ℝ) ^ (-β)) +
        (1 / δ₁ ^ 2) * (n : ℝ) ^ (-(4 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2, hcore] with n hn2 hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hp_Ioo : p n ∈ Set.Ioo (0 : ℝ) 1 := rpow_prob_mem_Ioo hβ0 hn2
    have hm_sq : (δ₁ / p n) ^ 2 ≤ (∫ ω, mstCost (r n) ω ∂(P n)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hn.2.1.1 2
    refine (div_le_div₀ (by positivity) hn.2.2.2 (by positivity) hm_sq).trans ?_
    have halg : (lam ^ 3 * (Real.log n) ^ 2 / p n + 1 / (n : ℝ) ^ 4) / (δ₁ / p n) ^ 2 =
        (lam ^ 3 / δ₁ ^ 2) * ((Real.log n) ^ (2 : ℝ) * (n : ℝ) ^ (-β)) +
          (p n) ^ 2 * ((1 / δ₁ ^ 2) * (n : ℝ) ^ (-(4 : ℝ))) := by
      have h1 : (Real.log n) ^ (2 : ℝ) = (Real.log n) ^ 2 := Real.rpow_two _
      have h2 : (n : ℝ) ^ (-(4 : ℝ)) = 1 / (n : ℝ) ^ 4 := by
        rw [Real.rpow_neg hn_pos.le, one_div, show (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ 4 by norm_cast]
      have h3 : (n : ℝ) ^ (-β) = p n := by dsimp [p]; rw [Real.rpow_neg hn_pos.le, one_div]
      rw [h1, h2, h3]; field_simp [hδ₁_pos.ne', hp_Ioo.1.ne', hn_pos.ne']
    rw [halg]
    exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hp_Ioo.1.le
      hp_Ioo.2.le))
  have hwhp_err : Tendsto (fun n : ℕ ↦ lam * p n) atTop (nhds 0) := by
    simpa only [mul_zero] using hp_lim.const_mul lam
  exact ⟨tendsto_prob_ge_one_sub_to_one hprob_ev (hcore.mono fun _ hn ↦ hn.1) hwhp_err,
    hcore.mono fun _ hn ↦ hn.2.1, hcore.mono fun _ hn ↦ hn.2.2.1,
    tendsto_eLpNorm_of_var_bd hβ0 (by norm_num : (0 : ℝ) < 4) hprob_ev
      (hcore.mono fun _ hn ↦ hn.2.2.1) hmean_pos hvar_bd⟩

private lemma mstCost_scale_ge_of_all_one {n : ℕ} (hn1 : 1 ≤ n) (h : ℝ) (hh : 0 < h)
    {ω : GraphConfig n ℝ} (h_all1 : ∀ v : Fin n, vertexMark ω v = 1) :
    h * mstCost (fun _ _ : ℝ ↦ 1) ω ≤
      mstCost (fun x y : ℝ ↦ if x * y = 0 then 1 else h) ω := by
  classical
  let r : ℝ → ℝ → ℝ := fun x y ↦ if x * y = 0 then 1 else h
  let r₁ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  have hr_symm : ∀ x y, r x y = r y x := fun x y ↦ by dsimp [r]; rw [mul_comm]
  have hr₁_symm : ∀ x y, r₁ x y = r₁ y x := fun _ _ ↦ rfl
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  rw [mstCost_def, mstCost_def]
  obtain ⟨C, T, hcard, hle, hT, hsum⟩ := mem_largestCompTreeCosts_iff.mp
    (minSpanningTreeCost_mem_largestCompTreeCosts (randomGraph ω) (edgeCostFn r ω))
  have : Fintype C.supp := Fintype.ofFinite C.supp
  let _ : DecidableRel T.Adj := Classical.decRel T.Adj
  have hle_sum : minSpanningTreeCost (randomGraph ω) (edgeCostFn r₁ ω) ≤
      ∑ e ∈ T.edgeFinset, edgeCostFn r₁ ω (Sym2.map Subtype.val e) := by
    rw [minSpanningTreeCost_def]
    exact csInf_le (largestCompTreeCosts_finite _ _).bddBelow
      (mem_largestCompTreeCosts_iff.mpr ⟨C, T, hcard, hle, hT, fun {_ _} ↦
        congrArg (fun s ↦ ∑ e ∈ s, edgeCostFn r₁ ω (Sym2.map Subtype.val e))
          (Finset.coe_injective (by simp))⟩)
  have hcost_eq : ∀ e : Sym2 (Fin n), edgeCostFn r ω e = h * edgeCostFn r₁ ω e := fun e ↦ by
    induction e using Sym2.ind with | _ u v =>
      by_cases huv : u = v
      · subst huv; simp only [edgeCostFn_diag, mul_zero]
      · rw [edgeCostFn_mk hr_symm ω huv, edgeCostFn_mk hr₁_symm ω huv]
        dsimp [r, r₁]; rw [h_all1 u, h_all1 v, mul_one, ite_eq_right one_ne_zero, one_mul]
  rw [hsum]; simp_rw [hcost_eq, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hle_sum hh.le

/-- **Literal-mark counterexample for the repeater MST model**: under the vertex-mark distribution
`P(X_i = 0) = g_n = 1 - P(X_i = 1)` (where `0` indicates a repeater) with `g_n = 1 / (n + 2)^2 → 0`,
`h_n = n + 2 → ∞` (`h_n^2 g_n = 1 ≤ 1`), `β = 1 / 2`, and uniform edge weights on `[0, 1]`, for
every `δ₂ > 0`, both the high-probability upper bound `mstCost ≤ δ₂ * log n / p n` and the
expectation upper bound `E[mstCost] ≤ δ₂ * log n / p n` fail for all sufficiently large `n`. -/
theorem cor_mst_repeat_literal_gn_counterexample :
    let g : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2) ^ 2
    let h : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
    let β : ℝ := 1 / 2
    let p : ℕ → ℝ := fun n ↦ 1 / (n : ℝ) ^ β
    let μW : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let μX : ℕ → Measure ℝ := fun n ↦
      ENNReal.ofReal (g n) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 - g n) • Measure.dirac (1 : ℝ)
    let r : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ if x * y = 0 then 1 else h n
    let P : ∀ n, Measure (GraphConfig n ℝ) := fun n ↦
      graphMeasure (μX n) μW (fun _ : Edge n ↦ p n)
    (0 < β ∧ β < 1) ∧
    (∀ n, g n ∈ Set.Ioo (0 : ℝ) 1) ∧
    Filter.Tendsto g Filter.atTop (nhds 0) ∧
    (∀ n, 0 < h n) ∧
    Filter.Tendsto h Filter.atTop Filter.atTop ∧
    (∀ n, (h n) ^ 2 * g n ≤ 1) ∧
    ∀ δ₂ > 0,
      (∀ᶠ n : ℕ in Filter.atTop,
        (P n).real (eventConn ∅ ∩
          {ω | mstCost (r n) ω ≤ δ₂ * Real.log n / p n}) ≤ 1 / 2) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        δ₂ * Real.log n / p n < ∫ ω, mstCost (r n) ω ∂(P n)) := by
  intro g h β p μW μX r P
  have hg_Ioo : ∀ n : ℕ, g n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
    dsimp [g]; have hgt1 : (1 : ℝ) < ((n : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨by positivity, (div_lt_one (zero_lt_one.trans hgt1)).mpr hgt1⟩
  have hh_lim : Tendsto h atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hg_lim : Tendsto g atTop (nhds 0) := by
    have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hh_lim
    simpa only [Function.comp_def, g, one_div] using tendsto_inv_atTop_zero.comp h2
  have hh_pos : ∀ n : ℕ, 0 < h n := fun n ↦ by dsimp [h]; positivity
  have hhg_le : ∀ n : ℕ, (h n) ^ 2 * g n ≤ 1 := fun n ↦ by
    dsimp [h, g]; rw [mul_one_div, div_self (pow_ne_zero 2 (by positivity))]
  refine ⟨⟨by norm_num, by norm_num⟩, hg_Ioo, hg_lim, hh_pos, hh_lim, hhg_le, ?_⟩
  have := isProbabilityMeasure_uniformUnit
  have hW0 : μW (Set.Iic 0) = 0 := measure_Iic_zero_uniformUnit
  have hW1 : μW (Set.Ioi 1) = 0 := measure_Ioi_one_uniformUnit
  obtain ⟨θ₁, hθ₁_pos, θ₂, hθ₂_pos, hlow⟩ := lemma_mst_low (a₀ := 1 / 6) (b₀ := 1) (γ₀ := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp_lim : Tendsto p atTop (nhds 0) := tendsto_inv_nat_rpow (by norm_num)
  have hng_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * g n) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hh_lim)
      (Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg n) (hg_Ioo n).1.le)
      (Eventually.of_forall fun n ↦ ?_)
    dsimp [g]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hnp_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop atTop :=
    tendsto_rpow_prob_mul_atTop (by norm_num : (1 / 2 : ℝ) < 1)
  have hecm_eq : ∀ n, edgeCostMeasure (μX n) μW (fun _ _ : ℝ ↦ (1 : ℝ)) = μW := fun n ↦ by
    have : IsProbabilityMeasure (μX n) :=
      isProbabilityMeasure_twoPointDirac (hg_Ioo n).1.le (sub_nonneg.mpr (hg_Ioo n).2.le)
        (add_sub_cancel (g n) 1)
    rw [edgeCostMeasure_def]; ext s hs
    have hm_c : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ (1 : ℝ) * q.2) :=
      measurable_const.mul measurable_snd
    rw [Measure.map_apply hm_c hs,
      show (fun q : (ℝ × ℝ) × ℝ ↦ (1 : ℝ) * q.2) ⁻¹' s = Set.univ ×ˢ s by
        ext q; simp only [Set.mem_preimage, one_mul, Set.mem_prod, Set.mem_univ, true_and],
      Measure.prod_prod, measure_univ, one_mul]
  have hbig_ev : ∀ᶠ n : ℕ in atTop,
      (P n).real {ω | θ₂ ^ 2 * h n / p n ≤ mstCost (r n) ω} ≥ 3 / 4 := by
    filter_upwards [eventually_ge_atTop 4,
      eventually_rpow_prob_lb (by norm_num : (1 / 2 : ℝ) < 1) hθ₁_pos,
      hnp_lim.eventually_gt_atTop θ₂,
      (by simpa only [mul_zero] using hp_lim.const_mul θ₁ :
        Tendsto (fun n ↦ θ₁ * p n) atTop (nhds 0)).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
      hng_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with
      n hn4 hp_lb hnp_gt hθp_lt hng_lt
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hp_Ioo : p n ∈ Set.Ioo (0 : ℝ) 1 := rpow_prob_mem_Ioo (by norm_num) (by omega)
    have hp_Icc : ∀ _ : Edge n, p n ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ Set.Ioo_subset_Icc_self hp_Ioo
    have : IsProbabilityMeasure (μX n) :=
      isProbabilityMeasure_twoPointDirac (hg_Ioo n).1.le (sub_nonneg.mpr (hg_Ioo n).2.le)
        (add_sub_cancel (g n) 1)
    have : IsProbabilityMeasure (P n) := isProbabilityMeasure_graphMeasure (μX n) μW hp_Icc
    have hlow_r1 := hlow hn1 (uniformEdgeProb_const hn4 hp_Ioo) hp_lb (μX n) μW hW0
      (show Measurable (Function.uncurry (fun _ _ : ℝ ↦ (1 : ℝ))) from measurable_const)
      (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ rfl)
    have hz_Ioo : θ₂ / ((n : ℝ) * p n) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos hθ₂_pos (hθ₂_pos.trans hnp_gt), (div_lt_one (hθ₂_pos.trans hnp_gt)).mpr hnp_gt⟩
    rw [hecm_eq n, invCdf_uniformUnit hz_Ioo.1 hz_Ioo.2,
      show θ₂ * (n : ℝ) * (θ₂ / ((n : ℝ) * p n)) = θ₂ ^ 2 / p n by
        field_simp [hn_pos.ne', hp_Ioo.1.ne']] at hlow_r1
    let E₁ : Set (GraphConfig n ℝ) := {ω | θ₂ ^ 2 / p n ≤ mstCost (fun _ _ : ℝ ↦ 1) ω}
    let E₂ : Set (GraphConfig n ℝ) := {ω | ∀ v : Fin n, vertexMark ω v = 1}
    have hE₁_prob : (P n).real E₁ ≥ 1 - θ₁ * p n :=
      hlow_r1.trans (measureReal_mono Set.inter_subset_right)
    have hE₂_compl : (P n).real E₂ᶜ ≤ (n : ℝ) * g n := by
      rw [show E₂ᶜ = ⋃ v ∈ (Finset.univ : Finset (Fin n)),
          {ω : GraphConfig n ℝ | vertexMark ω v ≠ 1} by ext ω; simp [E₂]]
      refine (measureReal_biUnion_finset_le Finset.univ _).trans ?_
      have hv_eq : ∀ v : Fin n, (P n).real {ω | vertexMark ω v ≠ 1} = g n := fun v ↦ by
        rw [show {ω : GraphConfig n ℝ | vertexMark ω v ≠ 1} =
            (fun ω ↦ vertexMark ω v) ⁻¹' ({1}ᶜ : Set ℝ) from rfl,
          measureReal_def, ← Measure.map_apply (measurable_vertexMark v)
            (measurableSet_singleton 1).compl, (hasLaw_vertexMark (μX n) μW hp_Icc v).map_eq]
        exact twoPointDirac_real_compl_singleton_one (hg_Ioo n).1.le
      simp_rw [hv_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_rfl
    have hE₁_m : MeasurableSet E₁ := measurableSet_le measurable_const
      (measurable_mstCost measurable_const)
    have hE₂_m : MeasurableSet E₂ := by
      rw [show E₂ = ⋂ v : Fin n, (fun ω ↦ vertexMark ω v) ⁻¹' {1} by ext ω; simp [E₂]]
      exact MeasurableSet.iInter fun v ↦
        (measurableSet_singleton 1).preimage (measurable_vertexMark v)
    have hsub : E₁ ∩ E₂ ⊆ {ω | θ₂ ^ 2 * h n / p n ≤ mstCost (r n) ω} := fun ω ⟨h1, h2⟩ ↦
      calc θ₂ ^ 2 * h n / p n = h n * (θ₂ ^ 2 / p n) := by ring
        _ ≤ h n * mstCost (fun _ _ : ℝ ↦ 1) ω := mul_le_mul_of_nonneg_left h1 (hh_pos n).le
        _ ≤ mstCost (r n) ω := mstCost_scale_ge_of_all_one hn1 (h n) (hh_pos n) h2
    have hcompl_12 : (P n).real (E₁ ∩ E₂)ᶜ ≤ 1 / 4 := by
      have hc1 := measureReal_add_measureReal_compl hE₁_m (μ := P n)
      have hc2 := measureReal_add_measureReal_compl hE₂_m (μ := P n)
      rw [probReal_univ] at hc1 hc2
      have hun := (measureReal_mono (Set.compl_inter E₁ E₂).le (measure_ne_top (P n) _)).trans
        (measureReal_union_le E₁ᶜ E₂ᶜ)
      linarith only [hE₁_prob, hE₂_compl, hc1, hc2, hun, hθp_lt, hng_lt]
    have ht_m : MeasurableSet {ω : GraphConfig n ℝ | θ₂ ^ 2 * h n / p n ≤ mstCost (r n) ω} :=
      measurableSet_le measurable_const (measurable_mstCost (Measurable.ite
        (measurableSet_eq_fun (measurable_fst.mul measurable_snd) measurable_const)
        measurable_const measurable_const))
    have hc_t := measureReal_add_measureReal_compl ht_m (μ := P n)
    rw [probReal_univ] at hc_t
    have hm_c := measureReal_mono (Set.compl_subset_compl.mpr hsub) (measure_ne_top (P n) _)
    linarith only [hc_t, hm_c, hcompl_12]
  intro δ₂ hδ₂
  have hev_big_log : ∀ᶠ n : ℕ in atTop, (4 * δ₂ / θ₂ ^ 2) * Real.log n < (n : ℝ) + 2 := by
    have hev := eventually_mul_rpow_log_le_rpow (a := 1) (c := 1) (M := 8 * δ₂ / θ₂ ^ 2)
      zero_lt_one (by positivity)
    filter_upwards [hev, eventually_ge_atTop 2] with n hn hn2
    have hlog_pos : 0 < Real.log n := Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < n))
    rw [Real.rpow_one, Real.rpow_one] at hn
    have hpos4 : 0 < (4 * δ₂ / θ₂ ^ 2) * Real.log n := by positivity
    have heq8 : 8 * δ₂ / θ₂ ^ 2 * Real.log n = 2 * ((4 * δ₂ / θ₂ ^ 2) * Real.log n) := by ring
    linarith
  have hcomb : ∀ᶠ n : ℕ in atTop,
      (P n).real (eventConn ∅ ∩ {ω | mstCost (r n) ω ≤ δ₂ * Real.log n / p n}) ≤ 1 / 2 ∧
      δ₂ * Real.log n / p n < ∫ ω, mstCost (r n) ω ∂(P n) := by
    filter_upwards [eventually_ge_atTop 2, hbig_ev, hev_big_log] with n hn2 hbig hlog_lt
    have hp_Ioo : p n ∈ Set.Ioo (0 : ℝ) 1 := rpow_prob_mem_Ioo (by norm_num) hn2
    have hp_Icc : ∀ _ : Edge n, p n ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ Set.Ioo_subset_Icc_self hp_Ioo
    have : IsProbabilityMeasure (μX n) :=
      isProbabilityMeasure_twoPointDirac (hg_Ioo n).1.le (sub_nonneg.mpr (hg_Ioo n).2.le)
        (add_sub_cancel (g n) 1)
    have : IsProbabilityMeasure (P n) := isProbabilityMeasure_graphMeasure (μX n) μW hp_Icc
    have hgap : δ₂ * Real.log n / p n < (3 / 4 : ℝ) * (θ₂ ^ 2 * h n / p n) := by
      have h1 : 4 * δ₂ * Real.log n < θ₂ ^ 2 * h n := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (sq_pos_of_pos hθ₂_pos)] at hlog_lt
        dsimp [h]; linarith
      have h2 : δ₂ * Real.log n < (3 / 4 : ℝ) * (θ₂ ^ 2 * h n) := by
        linarith [mul_pos hδ₂ (Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < n)))]
      exact (div_lt_div_of_pos_right h2 hp_Ioo.1).trans_eq (by ring)
    have hgap1 : δ₂ * Real.log n / p n < θ₂ ^ 2 * h n / p n := by
      refine hgap.trans ?_
      have := hh_pos n
      have := hp_Ioo.1
      linarith [show 0 < θ₂ ^ 2 * h n / p n by positivity]
    have hhr_meas : Measurable (Function.uncurry (r n)) := Measurable.ite
      (measurableSet_eq_fun (measurable_fst.mul measurable_snd) measurable_const)
      measurable_const measurable_const
    let B_set : Set (GraphConfig n ℝ) := {ω | θ₂ ^ 2 * h n / p n ≤ mstCost (r n) ω}
    have hB_m : MeasurableSet B_set :=
      measurableSet_le measurable_const (measurable_mstCost hhr_meas)
    refine ⟨?_, ?_⟩
    · have hcB := measureReal_add_measureReal_compl hB_m (μ := P n)
      rw [probReal_univ] at hcB
      have hsubB : eventConn ∅ ∩ {ω | mstCost (r n) ω ≤ δ₂ * Real.log n / p n} ⊆ B_setᶜ := by
        intro _ ⟨_, hle⟩ hB
        exact not_lt_of_ge (hB.trans hle) hgap1
      exact (measureReal_mono hsubB (measure_ne_top (P n) _)).trans (by linarith only [hcB, hbig])
    · have hmst_lp : MemLp (mstCost (r n)) 2 (P n) :=
        memLp_two_mstCost_of_bounded_factor (M_r := h n) (μX n) μW hW0 hW1 hp_Icc hhr_meas
          (fun x y ↦ by dsimp [r]; split_ifs <;> positivity)
          (fun x y ↦ by dsimp [r]; rw [mul_comm]) (hh_pos n).le
          fun x y ↦ by
            dsimp [r]; split_ifs
            · dsimp [h]; linarith [Nat.cast_nonneg (α := ℝ) n]
            · exact le_rfl
      have hmst_int : Integrable (mstCost (r n)) (P n) := hmst_lp.integrable one_le_two
      have hae_nn : 0 ≤ᵐ[P n] mstCost (r n) :=
        (ae_edgeWeight_nonneg (μX n) μW hW0 hp_Icc).mono fun _ hW ↦
          mstCost_nonneg (fun x y ↦ by dsimp [r]; split_ifs <;> positivity) hW
      have hint_set : (3 / 4 : ℝ) * (θ₂ ^ 2 * h n / p n) ≤
          ∫ ω in B_set, mstCost (r n) ω ∂(P n) := by
        have h1 : (3 / 4 : ℝ) * (θ₂ ^ 2 * h n / p n) ≤ (P n).real B_set * (θ₂ ^ 2 * h n / p n) :=
          mul_le_mul_of_nonneg_right hbig (by have := hh_pos n; have := hp_Ioo.1; positivity)
        have h2 : (P n).real B_set * (θ₂ ^ 2 * h n / p n) =
            ∫ _ω in B_set, (θ₂ ^ 2 * h n / p n) ∂(P n) := by rw [setIntegral_const, smul_eq_mul]
        have h3 := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top (P n) _))
          hmst_int.integrableOn hB_m fun _ hω ↦ hω
        linarith only [h1, h2, h3]
      exact hgap.trans_le (hint_set.trans (setIntegral_le_integral hmst_int hae_nn))
  exact ⟨hcomb.mono fun _ h ↦ h.1, hcomb.mono fun _ h ↦ h.2⟩

end RepeaterCorollaries

end Papers.arxiv_2609_26162
