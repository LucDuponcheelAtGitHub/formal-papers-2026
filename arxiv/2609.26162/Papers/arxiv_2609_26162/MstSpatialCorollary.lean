module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Extremal Spanning Trees of Random Marked Graphs with Independent Edge
Weights", arXiv:2609.26162 (v1), https://arxiv.org/abs/2609.26162. Original paper copyright (c)
2026 Ghurumuruhan Ganesan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Probability.CDF
public import Papers.arxiv_2609_26162.GraphConnectivity
public import Papers.arxiv_2609_26162.RandomMarkedGraph
public import Papers.arxiv_2609_26162.SpatialGeometry

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2609_26162.MstLightSubgraph
import Papers.arxiv_2609_26162.MstStrong
import Papers.arxiv_2609_26162.MstWeak
import Papers.arxiv_2609_26162.SpatialMst

/-!
# Spatial MST Phase Transition (`cor_example_two_mst`)

Formalization of Corollary 4 (eqs. `(2.36)`–`(2.37)`, lines 493–503) and its Section 11
proof (lines 2039–2112) of Ghurumuruhan Ganesan, *"Extremal Spanning Trees of Random
Marked Graphs with Independent Edge Weights"* (`arXiv:2609.26162v1`).

## Main declarations

- `cor_example_two_mst_a`: spatial MST edge-weight-dominated phase transition
  (`α < 2 * δ / (1 + δ)`), giving high-probability connectivity and $\Theta(n / (np)^\delta)$
  deviation and expectation bounds together with $L^2$ law of large numbers.
- `cor_example_two_mst_b`: spatial MST geometry-dominated phase transition
  (`2 * δ / (1 - δ) < α`), giving high-probability connectivity and
  $\Omega(n / (np)^{\alpha / 2})$ / $O(n (\log n / (np))^{\alpha / 2})$ deviation and expectation
  bounds, with conditional $L^2$ convergence when `(α - 2 * δ) / (1 + α - 2 * δ) < β`.

## Source correspondence

- `mst_cmb_pap16.tex` (`arXiv:2609.26162v1`):
  - Section 2, Corollary 4 (lines 493–503, eqs. `(2.36)`–`(2.37)`).
  - Section 11 (lines 2039–2112): proofs of Corollary 4(a) and 4(b).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_26162

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal

/-! ### 1. Shared Asymptotic, `L^2`, and Power-Law Helpers -/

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

private lemma rpow_sq {x a : ℝ} (hx : 0 ≤ x) : (x ^ a) ^ 2 = x ^ (2 * a) := by
  rw [← Real.rpow_natCast (x ^ a) 2, ← Real.rpow_mul hx,
    show a * ((2 : ℕ) : ℝ) = 2 * a by push_cast; ring]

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

private lemma tendsto_nat_rpow_mul_exp_neg_rpow {k θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * Real.exp (-θ * (n : ℝ) ^ c)) atTop (nhds 0) := by
  have hy : Tendsto (fun n : ℕ ↦ θ * (n : ℝ) ^ c) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hθ ((tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop)
  have hbase : Tendsto (fun y : ℝ ↦ y ^ (k / c) * Real.exp (-y)) atTop (nhds 0) := by
    simpa [neg_one_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k / c) 1 zero_lt_one
  have hcomp : Tendsto (fun n : ℕ ↦ θ ^ (-(k / c)) *
      ((θ * (n : ℝ) ^ c) ^ (k / c) * Real.exp (-(θ * (n : ℝ) ^ c)))) atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using (hbase.comp hy).const_mul (θ ^ (-(k / c)))
  refine hcomp.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [Real.mul_rpow hθ.le (Real.rpow_nonneg hn_nn c), ← mul_assoc, ← mul_assoc,
    ← Real.rpow_add hθ, neg_add_cancel, Real.rpow_zero, one_mul,
    ← Real.rpow_mul hn_nn, mul_div_cancel₀ k hc.ne', ← neg_mul]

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
  have hint_eq : (fun ω ↦ ‖m⁻¹ * (X n ω - m)‖ ^ (2 : ℝ)) = fun ω ↦ m⁻¹ ^ 2 * (X n ω - m) ^ 2 := by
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

private lemma measure_Ioi_one_eq_zero_of_power_law (μW : Measure ℝ) [IsProbabilityMeasure μW]
    {δ : ℝ} (hcdf : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ProbabilityTheory.cdf μW x = x ^ (1 / δ)) :
    μW (Set.Ioi 1) = 0 := by
  let xSeq : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hx_mem : ∀ k : ℕ, xSeq k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by
    have hinv : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hinv_pos : 0 < 1 / ((k : ℝ) + 2) := by positivity
    exact ⟨by dsimp [xSeq]; linarith, by dsimp [xSeq]; linarith⟩
  have hx_lim : Tendsto xSeq atTop (nhds 1) := by
    simpa only [xSeq, sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop))
  have hpow_lim : Tendsto (fun k : ℕ ↦ (xSeq k) ^ (1 / δ)) atTop (nhds 1) := by
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 (1 / δ) (Or.inl one_ne_zero)).tendsto.comp hx_lim
  have hcdf1_eq : ProbabilityTheory.cdf μW 1 = 1 :=
    le_antisymm (cdf_le_one μW 1) (le_of_tendsto hpow_lim (Eventually.of_forall fun k ↦ by
      rw [← hcdf (xSeq k) (hx_mem k)]; exact monotone_cdf μW (hx_mem k).2.le))
  have hsum := measureReal_add_measureReal_compl (s := Set.Iic (1 : ℝ)) measurableSet_Iic (μ := μW)
  rw [probReal_univ, Set.compl_Iic, ← ProbabilityTheory.cdf_eq_real, hcdf1_eq] at hsum
  exact (measureReal_eq_zero_iff (measure_ne_top μW (Set.Ioi 1))).mp (by linarith)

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

/-! ### 2. Corollary 4: Spatial MST Phase Transition -/

section SpatialMstCorollaries

private lemma spatialMstFactor_symm (α : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    spatialMstFactor α x y = spatialMstFactor α y x := by
  rw [spatialMstFactor_def, spatialMstFactor_def, dist_comm]

private lemma measurable_spatialMstFactor (α : ℝ) :
    Measurable (Function.uncurry (spatialMstFactor α)) := by
  have heq : Function.uncurry (spatialMstFactor α) = fun p ↦
      (dist p.1 p.2 / Real.sqrt 2) ^ α := by
    ext ⟨x, y⟩; exact spatialMstFactor_def α x y
  rw [heq]; exact (continuous_dist.measurable.div_const (Real.sqrt 2)).pow_const α

private def posSpatialMstFactor (α : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if spatialMstFactor α x y ≤ 0 ∨ 1 < spatialMstFactor α x y then 1 else spatialMstFactor α x y

private lemma posSpatialMstFactor_pos (α : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    0 < posSpatialMstFactor α x y := by
  dsimp [posSpatialMstFactor]; split_ifs with h
  · exact zero_lt_one
  · exact lt_of_not_ge fun hle ↦ h (Or.inl hle)

private lemma posSpatialMstFactor_le_one (α : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    posSpatialMstFactor α x y ≤ 1 := by
  dsimp [posSpatialMstFactor]; split_ifs with h
  · exact le_rfl
  · exact le_of_not_gt fun hgt ↦ h (Or.inr hgt)

private lemma posSpatialMstFactor_symm (α : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    posSpatialMstFactor α x y = posSpatialMstFactor α y x := by
  simp only [posSpatialMstFactor, spatialMstFactor_symm α x y]

private lemma measurable_uncurry_posSpatialMstFactor (α : ℝ) :
    Measurable (Function.uncurry (posSpatialMstFactor α)) := by
  have hm := measurable_spatialMstFactor α
  have heq : Function.uncurry (posSpatialMstFactor α) = fun p ↦
      if Function.uncurry (spatialMstFactor α) p ≤ 0 ∨
        1 < Function.uncurry (spatialMstFactor α) p
      then 1 else Function.uncurry (spatialMstFactor α) p := rfl
  rw [heq]
  exact Measurable.ite
    ((measurableSet_le hm measurable_const).union (measurableSet_lt measurable_const hm))
    measurable_const hm

private lemma posSpatialMstFactor_eq_of_mem {α : ℝ} (hα : 0 ≤ α)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquare) (hy : y ∈ unitSquare) (hne : x ≠ y) :
    posSpatialMstFactor α x y = spatialMstFactor α x y := by
  have hpos : 0 < spatialMstFactor α x y := by
    rw [spatialMstFactor_def]
    exact Real.rpow_pos_of_pos (div_pos (dist_pos.mpr hne) (Real.sqrt_pos.mpr two_pos)) α
  have hle : spatialMstFactor α x y ≤ 1 := by
    rw [spatialMstFactor_def]
    exact Real.rpow_le_one (div_nonneg dist_nonneg (Real.sqrt_nonneg 2))
      ((div_le_one (Real.sqrt_pos.mpr two_pos)).mpr (dist_le_sqrt_two_of_mem_unitSquare hx hy)) hα
  dsimp [posSpatialMstFactor]
  exact ite_eq_right_iff.mpr fun h ↦ h.elim (fun hle0 ↦ absurd hpos hle0.not_gt)
    fun hgt1 ↦ absurd hle hgt1.not_ge

private lemma posSpatialMstFactor_int2 (μX : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsProbabilityMeasure μX] (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun y ↦ (posSpatialMstFactor α x y) ^ 2) μX ∧
      ∫ y, (posSpatialMstFactor α x y) ^ 2 ∂μX ≤ 1 := by
  have hint : Integrable (fun y ↦ (posSpatialMstFactor α x y) ^ 2) μX :=
    (integrable_const (1 : ℝ)).mono'
      (((measurable_uncurry_posSpatialMstFactor α).comp
        ((measurable_const (a := x)).prodMk measurable_id)).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [posSpatialMstFactor_pos α x y, posSpatialMstFactor_le_one α x y])
  refine ⟨hint, (integral_mono hint (integrable_const (1 : ℝ)) fun y ↦ ?_).trans_eq (by simp)⟩
  dsimp; nlinarith [posSpatialMstFactor_pos α x y, posSpatialMstFactor_le_one α x y]

private lemma edgeCostMeasure_posSpatialMstFactor_eq
    {μX : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μX]
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ}
    (hμX : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    (μW : Measure ℝ) {α : ℝ} (hα : 0 ≤ α) :
    edgeCostMeasure μX μW (posSpatialMstFactor α) =
      edgeCostMeasure μX μW (spatialMstFactor α) := by
  let μP := (μX.prod μX).prod μW
  have hnull_sq : (μX.prod μX) {p | ¬ (p.1 ∈ unitSquare ∧ p.2 ∈ unitSquare)} = 0 := by
    have h1 : (μX.prod μX) (unitSquareᶜ ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, measure_compl_unitSquare_eq_zero hμX, zero_mul]
    have h2 : (μX.prod μX) (Set.univ ×ˢ unitSquareᶜ) = 0 := by
      rw [Measure.prod_prod, measure_compl_unitSquare_eq_zero hμX, mul_zero]
    refine measure_mono_null (fun p hp ↦ ?_) (measure_union_null h1 h2)
    rcases not_and_or.mp hp with h | h <;> [exact Or.inl ⟨h, trivial⟩; exact Or.inr ⟨trivial, h⟩]
  have hae_pair : ∀ᵐ p ∂(μX.prod μX),
      p.1 ∈ unitSquare ∧ p.2 ∈ unitSquare ∧ p.1 ≠ p.2 := by
    filter_upwards [ae_iff.mpr hnull_sq, ae_dist_pos hμX] with p hp1 hp2
    exact ⟨hp1.1, hp1.2, dist_pos.mp hp2⟩
  have hae_q : ∀ᵐ q ∂μP,
      posSpatialMstFactor α q.1.1 q.1.2 * q.2 = spatialMstFactor α q.1.1 q.1.2 * q.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_pair] with q hq
    rw [posSpatialMstFactor_eq_of_mem hα hq.1 hq.2.1 hq.2.2]
  rw [edgeCostMeasure_def, edgeCostMeasure_def]
  exact Measure.map_congr hae_q

private lemma mstCost_posSpatialMstFactor_ae_eq {n : ℕ}
    {μX : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μX]
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ}
    (hμX : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    (μW : Measure ℝ) [IsProbabilityMeasure μW] {α : ℝ} (hα : 0 ≤ α)
    {pEdge : Edge n → ℝ} (hp : ∀ e, pEdge e ∈ Set.Icc (0 : ℝ) 1) :
    mstCost (posSpatialMstFactor α) =ᵐ[graphMeasure μX μW pEdge]
      mstCost (spatialMstFactor α) := by
  let P := graphMeasure μX μW pEdge
  have := isProbabilityMeasure_graphMeasure μX μW hp
  have hae_sq : ∀ᵐ ω ∂P, ∀ v : Fin n, vertexMark ω v ∈ unitSquare := by
    rw [ae_all_iff]; intro v; rw [ae_iff]
    rw [show {ω : GraphConfig n (EuclideanSpace ℝ (Fin 2)) | ¬ vertexMark ω v ∈ unitSquare} =
        (fun ω ↦ vertexMark ω v) ⁻¹' unitSquareᶜ from rfl,
      ← Measure.map_apply (measurable_vertexMark v) unitSquare_measurableSet.compl,
      (hasLaw_vertexMark μX μW hp v).map_eq]
    exact measure_compl_unitSquare_eq_zero hμX
  have hae_ne : ∀ᵐ ω ∂P, ∀ u v : Fin n, u ≠ v → vertexMark ω u ≠ vertexMark ω v := by
    rw [ae_all_iff]; intro u; rw [ae_all_iff]; intro v
    by_cases huv : u = v
    · exact ae_of_all _ fun _ h ↦ absurd huv h
    · have hmap : P.map (fun ω ↦ (vertexMark ω u, vertexMark ω v)) = μX.prod μX := by
        rw [((iIndepFun_vertexMark μX μW hp).indepFun huv).map_prod_eq_prod_map_map
          (measurable_vertexMark u).aemeasurable (measurable_vertexMark v).aemeasurable,
          (hasLaw_vertexMark μX μW hp u).map_eq, (hasLaw_vertexMark μX μW hp v).map_eq]
      have hpre : {ω : GraphConfig n (EuclideanSpace ℝ (Fin 2)) |
          ¬ 0 < dist (vertexMark ω u) (vertexMark ω v)} =
          (fun ω ↦ (vertexMark ω u, vertexMark ω v)) ⁻¹'
            ({p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | 0 < dist p.1 p.2}ᶜ) :=
        rfl
      have hnull : P {ω | ¬ 0 < dist (vertexMark ω u) (vertexMark ω v)} = 0 := by
        rw [hpre, ← Measure.map_apply
          ((measurable_vertexMark u).prodMk (measurable_vertexMark v))
          (measurableSet_lt measurable_const continuous_dist.measurable).compl, hmap]
        exact ae_iff.mp (ae_dist_pos hμX)
      exact (ae_iff.mpr hnull).mono fun _ hdist _ ↦ dist_pos.mp hdist
  filter_upwards [hae_sq, hae_ne] with ω hsq hne
  have hcf : edgeCostFn (posSpatialMstFactor α) ω = edgeCostFn (spatialMstFactor α) ω := by
    ext e; induction e using Sym2.ind with | _ u v =>
      by_cases huv : u = v
      · subst huv; simp only [edgeCostFn_diag]
      · rw [edgeCostFn_mk (posSpatialMstFactor_symm α) ω huv,
          edgeCostFn_mk (spatialMstFactor_symm α) ω huv,
          posSpatialMstFactor_eq_of_mem hα (hsq u) (hsq v) (hne u v huv)]
  rw [mstCost_def, mstCost_def, hcf]

private lemma sum_Ico_rpow_neg_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.Ico 1 n, (j : ℝ) ^ (-r) ≤ (n : ℝ) ^ (1 - r) / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  let f : ℝ → ℝ := fun x ↦ x ^ (1 - r) / (1 - r)
  have hmvt : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-r) ≤ f (m + 1 : ℕ) - f m := fun m ↦ by
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hcont : ContinuousOn f (Set.Icc (m : ℝ) (m + 1 : ℝ)) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr h1r.le).continuousOn.div_const (1 - r)
    have hderiv : ∀ c ∈ Set.Ioo (m : ℝ) (m + 1 : ℝ), HasDerivAt f (c ^ (-r)) c := fun c hc ↦ by
      refine ((Real.hasDerivAt_rpow_const (Or.inl (hm_nn.trans_lt hc.1).ne')
        (p := 1 - r)).div_const (1 - r)).congr_deriv ?_
      rw [show (1 - r) * c ^ (1 - r - 1) / (1 - r) = c ^ (-r) by
        rw [show 1 - r - 1 = -r by ring]; field_simp [h1r.ne']]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ (by linarith : (m : ℝ) < m + 1)
      hcont hderiv
    have hstep : ((m + 1 : ℕ) : ℝ) ^ (-r) ≤ c ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos (hm_nn.trans_lt hc.1) (by exact_mod_cast hc.2.le) (by linarith)
    rw [show ((m : ℝ) + 1 - m) = 1 by ring, div_one] at hslope
    push_cast at hstep ⊢; linarith [hslope, hstep]
  have hind : ∀ m : ℕ, ∑ j ∈ Finset.Ico 1 (m + 1), (j : ℝ) ^ (-r) ≤ f m := fun m ↦ by
    induction m with
    | zero => simp [f, Real.zero_rpow h1r.ne']
    | succ m ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
      exact (add_le_add ih (hmvt m)).trans_eq (by push_cast; ring)
  cases n with
  | zero => simp [Real.zero_rpow h1r.ne']
  | succ m =>
    exact (hind m).trans (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast Nat.le_succ m) h1r.le) h1r.le)

private lemma nuWt_and_muWt_bounds (μW : Measure ℝ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hcdf : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ProbabilityTheory.cdf μW x = x ^ (1 / δ))
    {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn4 : 4 ≤ n) {p : ℝ} (hp0 : 0 < p)
    (hJ_le_half : Nat.floor (κ * Real.log n / p) + 1 ≤ n / 2) :
    nuWt μW κ n p ≤ (κ ^ δ / (1 - δ)) * ((n : ℝ) / ((n : ℝ) * p) ^ δ) ∧
    (κ ^ δ / 2) * ((n : ℝ) / ((n : ℝ) * p) ^ δ) ≤ nuWt μW κ n p ∧
    let q : ℝ := min (2 * δ) ((1 + δ) / 2)
    muWt μW κ n p ≤ (κ * Real.log n / p) ^ (2 * δ) * ((n : ℝ) ^ (1 - q) / (1 - q)) := by
  let J₀ : ℕ := Nat.floor (κ * Real.log n / p) + 1
  have hJ₀1 : 1 ≤ J₀ := by dsimp [J₀]; omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge1 : 1 ≤ Real.log n := one_le_log_of_four_le hn4
  have hj_Ioo : ∀ j ∈ Finset.Ico J₀ n,
      κ / ((j : ℝ) * p) ∈ Set.Ioo (0 : ℝ) 1 ∧
      κ * Real.log n / ((j : ℝ) * p) ∈ Set.Ioo (0 : ℝ) 1 := fun j hj ↦ by
    have hj_gt : κ * Real.log n / p < (j : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (Finset.mem_Ico.mp hj).1)
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast (hJ₀1.trans (Finset.mem_Ico.mp hj).1)
    have hjp : κ * Real.log n < (j : ℝ) * p := (div_lt_iff₀ hp0).mp hj_gt
    exact ⟨⟨by positivity, (div_lt_one (mul_pos hj_pos hp0)).mpr (by nlinarith)⟩,
      ⟨by positivity, (div_lt_one (mul_pos hj_pos hp0)).mpr hjp⟩⟩
  have hnu_eq : nuWt μW κ n p = (κ / p) ^ δ * ∑ j ∈ Finset.Ico J₀ n, (j : ℝ) ^ (-δ) := by
    rw [nuWt_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast (hJ₀1.trans (Finset.mem_Ico.mp hj).1)
    rw [invCdf_power_law μW hδ0 hcdf (hj_Ioo j hj).1.1 (hj_Ioo j hj).1.2,
      show κ / ((j : ℝ) * p) = (κ / p) * (j : ℝ)⁻¹ by ring,
      Real.mul_rpow (div_nonneg hκ.le hp0.le) (inv_nonneg.mpr hj_pos.le),
      Real.inv_rpow hj_pos.le, ← Real.rpow_neg hj_pos.le]
  have hmu_eq : muWt μW κ n p =
      (κ * Real.log n / p) ^ (2 * δ) * ∑ j ∈ Finset.Ico J₀ n, (j : ℝ) ^ (-(2 * δ)) := by
    rw [muWt_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast (hJ₀1.trans (Finset.mem_Ico.mp hj).1)
    rw [invCdf_power_law μW hδ0 hcdf (hj_Ioo j hj).2.1 (hj_Ioo j hj).2.2,
      rpow_sq (by positivity),
      show κ * Real.log n / ((j : ℝ) * p) = (κ * Real.log n / p) * (j : ℝ)⁻¹ by ring,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hj_pos.le),
      Real.inv_rpow hj_pos.le, ← Real.rpow_neg hj_pos.le]
  have hfactor : (κ / p) ^ δ * (n : ℝ) ^ (1 - δ) = κ ^ δ * ((n : ℝ) / ((n : ℝ) * p) ^ δ) := by
    rw [Real.div_rpow hκ.le hp0.le, Real.rpow_sub hn_pos, Real.rpow_one,
      Real.mul_rpow hn_pos.le hp0.le]
    field_simp [(Real.rpow_pos_of_pos hn_pos δ).ne', (Real.rpow_pos_of_pos hp0 δ).ne']
  have hsub1 : Finset.Ico J₀ n ⊆ Finset.Ico 1 n := Finset.Ico_subset_Ico_left hJ₀1
  have hnu_up : nuWt μW κ n p ≤ (κ ^ δ / (1 - δ)) * ((n : ℝ) / ((n : ℝ) * p) ^ δ) := by
    have hsum1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun j _ _ ↦
      Real.rpow_nonneg (Nat.cast_nonneg j) (-δ)).trans (sum_Ico_rpow_neg_le hδ0.le hδ1 n)
    rw [hnu_eq]
    refine (mul_le_mul_of_nonneg_left hsum1 (Real.rpow_nonneg (by positivity) δ)).trans_eq ?_
    rw [mul_div_assoc', hfactor, div_mul_eq_mul_div, mul_div_assoc']
  have hnu_lo : (κ ^ δ / 2) * ((n : ℝ) / ((n : ℝ) * p) ^ δ) ≤ nuWt μW κ n p := by
    have hcard : (n : ℝ) / 2 ≤ ((Finset.Ico (n / 2) n).card : ℝ) := by
      rw [Nat.card_Ico, Nat.cast_sub (Nat.div_le_self n 2)]
      have : (2 : ℝ) * (n / 2 : ℕ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
      linarith
    have hsum_lo : ((n : ℝ) / 2) * (n : ℝ) ^ (-δ) ≤ ∑ j ∈ Finset.Ico J₀ n, (j : ℝ) ^ (-δ) :=
      ((mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hn_pos.le _)).trans_eq
        (by rw [← nsmul_eq_mul, ← Finset.sum_const])).trans
        ((Finset.sum_le_sum fun j hj ↦ Real.rpow_le_rpow_of_nonpos
          (by exact_mod_cast (show 0 < j by have := (Finset.mem_Ico.mp hj).1; omega))
          (by exact_mod_cast (Finset.mem_Ico.mp hj).2.le) (by linarith)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hJ_le_half)
            fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _))
    rw [hnu_eq]
    refine (mul_le_mul_of_nonneg_left hsum_lo (Real.rpow_nonneg (by positivity) δ)).trans_eq' ?_
    rw [show (n : ℝ) / 2 * (n : ℝ) ^ (-δ) = (1 / 2) * (n : ℝ) ^ (1 - δ) by
      rw [Real.rpow_sub hn_pos, Real.rpow_one, Real.rpow_neg hn_pos.le]; ring,
      mul_left_comm, hfactor]; ring
  let q : ℝ := min (2 * δ) ((1 + δ) / 2)
  have hmu_up : muWt μW κ n p ≤
      (κ * Real.log n / p) ^ (2 * δ) * ((n : ℝ) ^ (1 - q) / (1 - q)) := by
    have hterm : ∑ j ∈ Finset.Ico J₀ n, (j : ℝ) ^ (-(2 * δ)) ≤
        ∑ j ∈ Finset.Ico 1 n, (j : ℝ) ^ (-q) :=
      (Finset.sum_le_sum fun j hj ↦ Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (hJ₀1.trans (Finset.mem_Ico.mp hj).1))
        (by have : q ≤ 2 * δ := min_le_left _ _; linarith)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ ↦
          Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rw [hmu_eq]
    exact mul_le_mul_of_nonneg_left
      (hterm.trans (sum_Ico_rpow_neg_le (le_min (by positivity) (by positivity))
        (lt_of_le_of_lt (min_le_right _ _) (by linarith)) n))
      (Real.rpow_nonneg (by positivity) _)
  exact ⟨hnu_up, hnu_lo, hmu_up⟩

private lemma exp_neg_nu_sq_div_mu_le (μW : Measure ℝ) [IsProbabilityMeasure μW]
    (hW_pos : μW (Set.Iic 0) = 0) {δ κ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hκ_pos : 0 < κ)
    (hcdf : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ProbabilityTheory.cdf μW x = x ^ (1 / δ))
    {n : ℕ} (hn8 : 8 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp_lb : 4 * κ * Real.log n / n ≤ p)
    (hlog_mu : (Real.log n) ^ (2 * δ) ≤ (n : ℝ) ^ ((1 - 2 * δ + min (2 * δ) ((1 + δ) / 2)) / 2))
    (hexp_k : (max κ 1 * (n : ℝ) ^ 4) *
      Real.exp (-(((1 - min (2 * δ) ((1 + δ) / 2)) / (4 * κ)) *
        (n : ℝ) ^ ((1 - 2 * δ + min (2 * δ) ((1 + δ) / 2)) / 2))) ≤ 1) :
    nuWt μW κ n p ≤ (κ ^ δ / (1 - δ)) * ((n : ℝ) / ((n : ℝ) * p) ^ δ) ∧
    Real.exp (-(nuWt μW κ n p ^ 2) / (κ * muWt μW κ n p)) ≤ 1 / (n : ℝ) ^ 4 ∧
    κ * (n : ℝ) ^ 2 * Real.exp (-(nuWt μW κ n p ^ 2) / (κ * muWt μW κ n p)) ≤ 1 := by
  have hn1 : 1 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog_ge1 : 1 ≤ Real.log n := one_le_log_of_four_le hn4
  have hJ_le_half : Nat.floor (κ * Real.log n / p) + 1 ≤ n / 2 := by
    have hdiv4 : κ * Real.log n / p ≤ (n : ℝ) / 4 := by
      rw [div_le_iff₀ hp0]; have h1 := (div_le_iff₀ hn_pos).mp hp_lb; linarith
    have hfl : (Nat.floor (κ * Real.log n / p) : ℝ) + 1 ≤ (n : ℝ) / 4 + 1 :=
      add_le_add ((Nat.floor_le (by positivity)).trans hdiv4) le_rfl
    have hndiv : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
    have h8_r : (8 : ℝ) ≤ n := by exact_mod_cast hn8
    exact_mod_cast (by push_cast; linarith :
      ((Nat.floor (κ * Real.log n / p) + 1 : ℕ) : ℝ) ≤ (n / 2 : ℕ))
  obtain ⟨hnu_up, hnu_lo, hmu_up⟩ :=
    nuWt_and_muWt_bounds μW hδ0 hδ1 hcdf hκ_pos hn4 hp0 hJ_le_half
  let q : ℝ := min (2 * δ) ((1 + δ) / 2)
  let e_exp : ℝ := 1 - 2 * δ + q
  let c_T : ℝ := (1 - q) / (4 * κ)
  have hq1 : q < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hcT_pos : 0 < c_T := by positivity
  have hT_lb : c_T * (n : ℝ) ^ (e_exp / 2) ≤ nuWt μW κ n p ^ 2 / (κ * muWt μW κ n p) := by
    have hn_mu_pos : 0 < muWt μW κ n p := by
      by_contra! hle
      have hmu0 : muWt μW κ n p = 0 := le_antisymm hle (muWt_nonneg _ _ _ _)
      rw [muWt_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hmu0
      have hterm0 := hmu0 _ (Finset.mem_Ico.mpr ⟨hJ_le_half, by omega⟩)
      have hgt := (Nat.lt_floor_add_one (κ * Real.log n / p)).trans_le
        (by exact_mod_cast hJ_le_half :
          (Nat.floor (κ * Real.log n / p) : ℝ) + 1 ≤ ((n / 2 : ℕ) : ℝ))
      have hn2_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n / 2)
      have hpos := invCdf_pos μW hW_pos (by positivity)
        ((div_lt_one (mul_pos hn2_pos hp0)).mpr ((div_lt_iff₀ hp0).mp hgt))
      rw [sq_eq_zero_iff] at hterm0; linarith
    have hnum : (κ ^ (2 * δ) / 4) * ((n : ℝ) ^ (2 - 2 * δ) / p ^ (2 * δ)) ≤
        nuWt μW κ n p ^ 2 := by
      refine (le_of_eq ?_).trans (pow_le_pow_left₀ (by positivity) hnu_lo 2)
      rw [mul_pow, div_pow, div_pow, rpow_sq hκ_pos.le, Real.mul_rpow hn_pos.le hp0.le, mul_pow,
        rpow_sq hn_pos.le, rpow_sq hp0.le, Real.rpow_sub hn_pos, Real.rpow_two]
      field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hn_pos (2 * δ)).ne',
        (Real.rpow_pos_of_pos hp0 (2 * δ)).ne']; ring
    have hden : κ * muWt μW κ n p ≤ (κ ^ (1 + 2 * δ) / (1 - q)) *
        ((Real.log n) ^ (2 * δ) * (n : ℝ) ^ (1 - q) / p ^ (2 * δ)) := by
      refine (mul_le_mul_of_nonneg_left hmu_up hκ_pos.le).trans_eq ?_
      rw [Real.div_rpow (by positivity) hp0.le,
        Real.mul_rpow hκ_pos.le (Real.log_nonneg (by exact_mod_cast hn1)),
        Real.rpow_one_add' hκ_pos.le (by positivity)]; ring
    have hq_alg : ((κ ^ (2 * δ) / 4) * ((n : ℝ) ^ (2 - 2 * δ) / p ^ (2 * δ))) /
        ((κ ^ (1 + 2 * δ) / (1 - q)) *
          ((Real.log n) ^ (2 * δ) * (n : ℝ) ^ (1 - q) / p ^ (2 * δ))) =
        c_T * ((n : ℝ) ^ e_exp / (Real.log n) ^ (2 * δ)) := by
      have hn_sub : (n : ℝ) ^ (2 - 2 * δ) / (n : ℝ) ^ (1 - q) = (n : ℝ) ^ e_exp := by
        rw [← Real.rpow_sub hn_pos]; congr 1; dsimp [e_exp]; ring
      dsimp [c_T]; rw [Real.rpow_one_add' hκ_pos.le (by positivity), ← hn_sub]
      field_simp [hκ_pos.ne', (Real.rpow_pos_of_pos hκ_pos (2 * δ)).ne',
        (Real.rpow_pos_of_pos hp0 (2 * δ)).ne', h1q.ne',
        (Real.rpow_pos_of_pos hn_pos (1 - q)).ne',
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog_ge1) (2 * δ)).ne']
    refine le_trans ?_ (div_le_div₀ (by positivity) hnum (mul_pos hκ_pos hn_mu_pos) hden)
    rw [hq_alg]; refine mul_le_mul_of_nonneg_left ?_ hcT_pos.le
    rw [le_div_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog_ge1) _),
      show (n : ℝ) ^ e_exp = (n : ℝ) ^ (e_exp / 2) * (n : ℝ) ^ (e_exp / 2) by
        rw [← Real.rpow_add hn_pos]; congr 1; ring]
    exact mul_le_mul_of_nonneg_left (by simpa only [q, e_exp] using hlog_mu)
      (Real.rpow_nonneg hn_pos.le (e_exp / 2))
  have hexp_decay : Real.exp (-(nuWt μW κ n p ^ 2) / (κ * muWt μW κ n p)) ≤
      Real.exp (-c_T * (n : ℝ) ^ (e_exp / 2)) :=
    Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
  have hexp_k' : (max κ 1 * (n : ℝ) ^ 4) * Real.exp (-c_T * (n : ℝ) ^ (e_exp / 2)) ≤ 1 := by
    simpa only [q, e_exp, c_T, ← neg_mul] using hexp_k
  refine ⟨hnu_up, hexp_decay.trans ((le_div_iff₀ (pow_pos hn_pos 4)).mpr ?_),
    (mul_le_mul_of_nonneg_left hexp_decay (by positivity)).trans ?_⟩
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (pow_nonneg hn_pos.le 4) (le_max_right κ 1))
      (Real.exp_pos _).le).trans hexp_k'
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left κ 1)
      (pow_le_pow_right₀ (by exact_mod_cast hn1) (by decide : 2 ≤ 4))
      (by positivity) (by positivity)) (Real.exp_pos _).le).trans hexp_k'

/-- Spatial MST edge-weight-dominated phase transition (`α < 2 * δ / (1 + δ)`): on `[0, 1]^2` with
bounded positive vertex density, power-law edge weight CDF `F(x) = x ^ (1 / δ)` on `(0, 1)`
(`0 < δ < 1`), and edge probability `p n = 1 / n ^ β` (`0 < β < 1`), there exist constants
`D₁, D₂ > 0` such that `randomGraph` is connected and
`D₁ * n / (n * p n) ^ δ ≤ mstCost ≤ D₂ * n / (n * p n) ^ δ` with probability tending to `1`,
`D₁ * n / (n * p n) ^ δ ≤ E[mstCost] ≤ D₂ * n / (n * p n) ^ δ` eventually, and
`mstCost / E[mstCost] → 1` in `L^2` as `n → ∞`. -/
theorem cor_example_two_mst_a
    {μX : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μX]
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ}
    (hμX : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    {μW : Measure ℝ} [IsProbabilityMeasure μW] (hW_pos : μW (Set.Iic 0) = 0)
    {α δ β : ℝ} (hα0 : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hα_lt : α < 2 * δ / (1 + δ))
    (hcdf : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ProbabilityTheory.cdf μW x = x ^ (1 / δ)) :
    let p : ℕ → ℝ := fun n ↦ 1 / (n : ℝ) ^ β
    let P : ∀ n, Measure (GraphConfig n (EuclideanSpace ℝ (Fin 2))) :=
      fun n ↦ graphMeasure μX μW (fun _ : Edge n ↦ p n)
    let r := spatialMstFactor α
    ∃ D₁ > 0, ∃ D₂ > 0,
      Filter.Tendsto (fun n : ℕ ↦ (P n).real (eventConn ∅ ∩
        {ω | D₁ * (n : ℝ) / ((n : ℝ) * p n) ^ δ ≤ mstCost r ω ∧
          mstCost r ω ≤ D₂ * (n : ℝ) / ((n : ℝ) * p n) ^ δ}))
        Filter.atTop (nhds 1) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        D₁ * (n : ℝ) / ((n : ℝ) * p n) ^ δ ≤ ∫ ω, mstCost r ω ∂(P n) ∧
          ∫ ω, mstCost r ω ∂(P n) ≤ D₂ * (n : ℝ) / ((n : ℝ) * p n) ^ δ) ∧
      (∀ᶠ n : ℕ in Filter.atTop, MemLp (mstCost r) 2 (P n)) ∧
      Filter.Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦
        mstCost r ω / (∫ ω', mstCost r ω' ∂(P n)) - 1) 2 (P n))
        Filter.atTop (nhds 0) := by
  intro p P r
  have hW1 : μW (Set.Ioi 1) = 0 := measure_Ioi_one_eq_zero_of_power_law μW hcdf
  obtain ⟨hW_abs2, hW_mom, hW_sq⟩ := integrable_sq_of_support_Ioc hW_pos hW1
  have hF_real : ∀ x ∈ Set.Ioo (0 : ℝ) 1, μW.real (Set.Iic x) = x ^ (1 / δ) := fun x hx ↦ by
    rw [← ProbabilityTheory.cdf_eq_real]; exact hcdf x hx
  obtain ⟨c₁, c₂, hc₁, hc₂, hdom_s⟩ :=
    spatialMst_dom_cond_of_power_law hμX hW_pos hW1 hδ0 hδ1 hα0 hα_lt hF_real
  obtain ⟨lam, hlam_pos, p₀, hp₀_pos, N_wk, hwk⟩ := thm_min_cst_weak
    (a₀ := 1 / 6) (b₀ := 1) (γ₀ := 1 / 3) (B := 1) (s := 2) (c₁ := c₁) (c₂ := c₂) (γ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos le_rfl hc₁ hc₂ (by norm_num)
  obtain ⟨κ, hκ_pos, N_st, hst⟩ := thm_min_cst_strong one_pos (by norm_num : (0 : ℝ) < 3) μW hW_pos
    hW_sq (cdfLogScaling_power_law μW hδ0 hδ1 hcdf)
  let r_pos := posSpatialMstFactor α
  have hr_meas : Measurable (Function.uncurry r_pos) := measurable_uncurry_posSpatialMstFactor α
  have hdom_pos : ∀ x > 0, c₁ * ProbabilityTheory.cdf (edgeCostMeasure μX μW r_pos) (c₂ * x) ≤
      ProbabilityTheory.cdf μW x := fun x hx ↦ by
    rw [edgeCostMeasure_posSpatialMstFactor_eq hμX μW hα0.le]
    have h1 := hdom_s x hx; rw [← ProbabilityTheory.cdf_eq_real] at h1
    have hm_s := measurable_spatialMstFactor α
    have := isProbabilityMeasure_edgeCostMeasure μX μW hm_s
    have hm_edge : Measurable (fun q : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) × ℝ ↦
        spatialMstFactor α q.1.1 q.1.2 * q.2) := (hm_s.comp measurable_fst).mul measurable_snd
    refine (mul_le_mul_of_nonneg_left ?_ hc₁.le).trans h1
    rw [ProbabilityTheory.cdf_eq_real, edgeCostMeasure_def, measureReal_def,
      Measure.map_apply hm_edge measurableSet_Iic]
    rfl
  let D₁ : ℝ := lam ^ (-(1 + δ))
  let D₂ : ℝ := κ ^ (1 + δ) / (1 - δ) + 3
  have hD₁_pos : 0 < D₁ := Real.rpow_pos_of_pos hlam_pos _
  refine ⟨D₁, hD₁_pos, D₂, by have := sub_pos.mpr hδ1; positivity, ?_⟩
  let q : ℝ := min (2 * δ) ((1 + δ) / 2)
  have hq1 : q < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let e_exp : ℝ := 1 - 2 * δ + q
  have he_pos : 0 < e_exp := by
    dsimp [e_exp, q]; rcases min_cases (2 * δ) ((1 + δ) / 2) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
      [rw [hm]; rw [hm]] <;> linarith
  let c_T : ℝ := (1 - q) / (4 * κ)
  have hcT_pos : 0 < c_T := by have := sub_pos.mpr hq1; positivity
  have hp_lim : Tendsto p atTop (nhds 0) := tendsto_inv_nat_rpow hβ0
  have hnp_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop atTop :=
    tendsto_rpow_prob_mul_atTop hβ1
  have hev_exp_kill : ∀ᶠ n : ℕ in atTop,
      (max κ 1 * (n : ℝ) ^ 4) * Real.exp (-c_T * (n : ℝ) ^ (e_exp / 2)) ≤ 1 := by
    have hlim : Tendsto (fun n : ℕ ↦ max κ 1 * ((n : ℝ) ^ (4 : ℝ) *
        Real.exp (-c_T * (n : ℝ) ^ (e_exp / 2)))) atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_nat_rpow_mul_exp_neg_rpow (k := 4) hcT_pos
        (by positivity : 0 < e_exp / 2)).const_mul (max κ 1)
    exact (hlim.eventually (gt_mem_nhds one_pos)).mono fun n hn ↦ by
      rw [show (n : ℝ) ^ 4 = (n : ℝ) ^ (4 : ℝ) by norm_cast, mul_assoc]; exact hn.le
  have hcore : ∀ᶠ n : ℕ in atTop,
      (P n).real (eventConn ∅ ∩
        {ω | D₁ * (n : ℝ) / ((n : ℝ) * p n) ^ δ ≤ mstCost r ω ∧
          mstCost r ω ≤ D₂ * (n : ℝ) / ((n : ℝ) * p n) ^ δ}) ≥
        1 - (lam * p n + 2 / (n : ℝ) ^ 4) ∧
      (D₁ * (n : ℝ) / ((n : ℝ) * p n) ^ δ ≤ ∫ ω, mstCost r ω ∂(P n) ∧
        ∫ ω, mstCost r ω ∂(P n) ≤ D₂ * (n : ℝ) / ((n : ℝ) * p n) ^ δ) ∧
      MemLp (mstCost r) 2 (P n) ∧
      variance (mstCost r) (P n) ≤
        lam ^ (1 + 2 * δ) * (n : ℝ) ^ 2 * p n * (Real.log n) ^ (2 * δ) /
          ((n : ℝ) * p n) ^ (2 * δ) + 1 / (n : ℝ) ^ 4 := by
    filter_upwards [eventually_ge_atTop (max (max N_wk N_st) 8),
      (hp_lim.eventually (gt_mem_nhds hp₀_pos)).mono fun _ h ↦ h.le,
      hnp_lim.eventually_ge_atTop (max 2 (2 / lam)),
      eventually_rpow_prob_lb hβ1 (by positivity : 0 < 2 * lam),
      eventually_rpow_prob_lb hβ1 (by positivity : 0 < 4 * κ),
      eventually_mul_rpow_log_le_rpow (a := 1 + δ) (sub_pos.mpr hβ1)
        (by positivity : 0 < κ ^ (1 + δ)),
      eventually_mul_rpow_log_le_rpow (a := 2 * δ) (c := e_exp / 2) (M := 1)
        (by positivity) one_pos, hev_exp_kill] with
      n hn hp_ub hnp_ge hp_lb_wk hp_lb_st hphi_st hlog_mu hexp_k
    have hn_wk : N_wk ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
    have hn_st : N_st ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
    have hn8 : 8 ≤ n := (le_max_right _ _).trans hn
    have hn4 : 4 ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hlog_ge1 : 1 ≤ Real.log n := one_le_log_of_four_le hn4
    have hnp_eq : (n : ℝ) * p n = (n : ℝ) ^ (1 - β) := rpow_prob_mul_eq hn1
    have hp_Ioo : p n ∈ Set.Ioo (0 : ℝ) 1 := rpow_prob_mem_Ioo hβ0 (by omega)
    have hp_Icc : ∀ _ : Edge n, p n ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ Set.Ioo_subset_Icc_self hp_Ioo
    have hp_pos : 0 < p n := hp_Ioo.1
    have hnp_pos : 0 < (n : ℝ) * p n := mul_pos hn_pos hp_pos
    have : IsProbabilityMeasure (P n) := isProbabilityMeasure_graphMeasure μX μW hp_Icc
    obtain ⟨hwk_dev, hwk_exp_lo, _, hwk_var⟩ := hwk hn_wk (uniformEdgeProb_const hn4 hp_Ioo)
      hp_lb_wk hp_ub μX μW hW_pos hW_abs2 hW_mom hr_meas (posSpatialMstFactor_pos α)
      (posSpatialMstFactor_symm α) (posSpatialMstFactor_int2 μX α) hdom_pos
    obtain ⟨hst_dev, hst_exp_up⟩ := hst hn_st hp_Ioo hp_lb_st μX hr_meas
      (posSpatialMstFactor_pos α) (posSpatialMstFactor_symm α) (posSpatialMstFactor_le_one α)
    have hz_zeta : 1 / (lam * (n : ℝ) * p n) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one (by positivity)).mpr <| by
        linarith [(div_le_iff₀' hlam_pos).mp ((le_max_right _ _).trans hnp_ge)]⟩
    have hz_phi_wk : lam * Real.log n / ((n : ℝ) * p n) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one hnp_pos).mpr <| by
        have := (div_le_iff₀ hn_pos).mp hp_lb_wk; nlinarith [hlog_ge1, hlam_pos]⟩
    have hz_phi_st : κ * Real.log n / ((n : ℝ) * p n) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one hnp_pos).mpr <| by
        have := (div_le_iff₀ hn_pos).mp hp_lb_st; nlinarith [hlog_ge1, hκ_pos]⟩
    rw [invCdf_power_law μW hδ0 hcdf hz_zeta.1 hz_zeta.2] at hwk_dev hwk_exp_lo
    rw [invCdf_power_law μW hδ0 hcdf hz_phi_wk.1 hz_phi_wk.2] at hwk_dev hwk_var
    rw [invCdf_power_law μW hδ0 hcdf hz_phi_st.1 hz_phi_st.2] at hst_dev hst_exp_up
    have hlow_val : lam⁻¹ * (n : ℝ) * (1 / (lam * (n : ℝ) * p n)) ^ δ =
        D₁ * (n : ℝ) / ((n : ℝ) * p n) ^ δ := by
      rw [one_div, Real.inv_rpow (by positivity),
        show lam * (n : ℝ) * p n = lam * ((n : ℝ) * p n) by ring,
        Real.mul_rpow hlam_pos.le hnp_pos.le, mul_inv, ← Real.rpow_neg_one lam,
        ← Real.rpow_neg hlam_pos.le]
      calc lam ^ (-1 : ℝ) * (n : ℝ) * (lam ^ (-δ) * (((n : ℝ) * p n) ^ δ)⁻¹)
          = (lam ^ (-1 : ℝ) * lam ^ (-δ)) * (n : ℝ) / ((n : ℝ) * p n) ^ δ := by
            rw [div_eq_mul_inv]; ring
        _ = D₁ * (n : ℝ) / ((n : ℝ) * p n) ^ δ := by
            rw [← Real.rpow_add hlam_pos, show (-1 : ℝ) + -δ = -(1 + δ) by ring]
    obtain ⟨hnu_up, hexp_1n4, hexp_k2⟩ := exp_neg_nu_sq_div_mu_le μW hW_pos hδ0 hδ1 hκ_pos hcdf
      hn8 hp_pos hp_lb_st (by simpa only [one_mul] using hlog_mu)
      (by simpa only [c_T, e_exp, q, ← neg_mul] using hexp_k)
    have hphi_term_le : κ * (κ * Real.log n / ((n : ℝ) * p n)) ^ δ * Real.log n / p n ≤
        (n : ℝ) / ((n : ℝ) * p n) ^ δ := by
      have h1 : κ * (κ * Real.log n / ((n : ℝ) * p n)) ^ δ * Real.log n / p n =
          (κ ^ (1 + δ) * (Real.log n) ^ (1 + δ) / ((n : ℝ) * p n)) *
            ((n : ℝ) / ((n : ℝ) * p n) ^ δ) := by
        rw [Real.div_rpow (by positivity) hnp_pos.le,
          Real.mul_rpow hκ_pos.le (Real.log_nonneg (by exact_mod_cast hn1)),
          Real.rpow_one_add' hκ_pos.le (by positivity),
          Real.rpow_one_add' (Real.log_nonneg (by exact_mod_cast hn1)) (by positivity)]
        field_simp [hn_pos.ne', hp_pos.ne', (Real.rpow_pos_of_pos hnp_pos δ).ne']
      rw [h1]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one hnp_pos).mpr (hnp_eq ▸ hphi_st))
    have hbase_ge1 : 1 ≤ (n : ℝ) / ((n : ℝ) * p n) ^ δ := by
      rw [one_le_div (Real.rpow_pos_of_pos hnp_pos δ)]
      exact ((Real.rpow_le_rpow hnp_pos.le (mul_le_of_le_one_right hn_pos.le hp_Ioo.2.le)
        hδ0.le).trans (Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast hn1 : (1 : ℝ) ≤ n) hδ1.le)).trans_eq (Real.rpow_one _)
    have hst_up_bd : κ * nuWt μW κ n (p n) +
        κ * (κ * Real.log n / ((n : ℝ) * p n)) ^ δ * Real.log n / p n ≤
        (κ ^ (1 + δ) / (1 - δ) + 1) * ((n : ℝ) / ((n : ℝ) * p n) ^ δ) := by
      have hku : κ * nuWt μW κ n (p n) ≤
          (κ ^ (1 + δ) / (1 - δ)) * ((n : ℝ) / ((n : ℝ) * p n) ^ δ) :=
        (mul_le_mul_of_nonneg_left hnu_up hκ_pos.le).trans_eq
          (by rw [Real.rpow_one_add' hκ_pos.le (by positivity)]; ring)
      linarith only [hku, hphi_term_le]
    have hD₂_bd1 : (κ ^ (1 + δ) / (1 - δ) + 1) * ((n : ℝ) / ((n : ℝ) * p n) ^ δ) ≤
        D₂ * (n : ℝ) / ((n : ℝ) * p n) ^ δ := by
      rw [mul_div_assoc']
      exact mul_le_mul_of_nonneg_right (by dsimp [D₂]; linarith only) (by positivity)
    have hD₂_bd2 : κ * nuWt μW κ n (p n) +
        κ * (κ * Real.log n / ((n : ℝ) * p n)) ^ δ * Real.log n / p n +
        κ * (n : ℝ) ^ 2 * Real.exp (-(nuWt μW κ n (p n) ^ 2) / (κ * muWt μW κ n (p n))) +
        1 / (n : ℝ) ^ (1 + (3 : ℝ)) ≤ D₂ * (n : ℝ) / ((n : ℝ) * p n) ^ δ := by
      have h1n4_le1 : 1 / (n : ℝ) ^ (1 + (3 : ℝ)) ≤ 1 := by
        rw [show (1 + (3 : ℝ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact (div_le_one (by positivity)).mpr (by norm_cast; exact Nat.one_le_pow 4 n hn1)
      have h2_le : (κ ^ (1 + δ) / (1 - δ) + 1) * ((n : ℝ) / ((n : ℝ) * p n) ^ δ) + 2 ≤
          D₂ * (n : ℝ) / ((n : ℝ) * p n) ^ δ := by
        have h2_mul : 2 ≤ 2 * ((n : ℝ) / ((n : ℝ) * p n) ^ δ) := by linarith only [hbase_ge1]
        calc (κ ^ (1 + δ) / (1 - δ) + 1) * ((n : ℝ) / ((n : ℝ) * p n) ^ δ) + 2
            ≤ (κ ^ (1 + δ) / (1 - δ) + 1) * ((n : ℝ) / ((n : ℝ) * p n) ^ δ) +
                2 * ((n : ℝ) / ((n : ℝ) * p n) ^ δ) := add_le_add le_rfl h2_mul
          _ = D₂ * (n : ℝ) / ((n : ℝ) * p n) ^ δ := by dsimp only [D₂]; ring
      linarith only [hst_up_bd, hexp_k2, h1n4_le1, h2_le]
    have hae_mst := mstCost_posSpatialMstFactor_ae_eq hμX μW hα0.le hp_Icc
    have hae_set : (eventConn ∅ ∩ {ω | D₁ * (n : ℝ) / ((n : ℝ) * p n) ^ δ ≤ mstCost r_pos ω ∧
        mstCost r_pos ω ≤ D₂ * (n : ℝ) / ((n : ℝ) * p n) ^ δ}) =ᵐ[P n]
        (eventConn ∅ ∩ {ω | D₁ * (n : ℝ) / ((n : ℝ) * p n) ^ δ ≤ mstCost r ω ∧
        mstCost r ω ≤ D₂ * (n : ℝ) / ((n : ℝ) * p n) ^ δ}) := by
      filter_upwards [hae_mst] with ω hω
      change mstCost r_pos ω = mstCost r ω at hω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hω]
    have hm_mst := measurable_mstCost (n := n) hr_meas
    have hElow_m : MeasurableSet (eventConn (S := EuclideanSpace ℝ (Fin 2)) ∅ ∩
        {ω | lam⁻¹ * (n : ℝ) * (1 / (lam * (n : ℝ) * p n)) ^ δ ≤ mstCost r_pos ω ∧
        mstCost r_pos ω ≤ lam * (n : ℝ) * (lam * Real.log n / ((n : ℝ) * p n)) ^ δ}) :=
      (measurableSet_eventConn ∅).inter
        ((measurableSet_Ici.preimage hm_mst).inter (measurableSet_Iic.preimage hm_mst))
    have hEup_m : MeasurableSet (eventConn (S := EuclideanSpace ℝ (Fin 2)) ∅ ∩
        {ω | mstCost r_pos ω ≤ κ * nuWt μW κ n (p n) +
        κ * (κ * Real.log n / ((n : ℝ) * p n)) ^ δ * Real.log n / p n}) :=
      (measurableSet_eventConn ∅).inter (measurableSet_Iic.preimage hm_mst)
    have ht_m : MeasurableSet (eventConn (S := EuclideanSpace ℝ (Fin 2)) ∅ ∩
        {ω | D₁ * (n : ℝ) / ((n : ℝ) * p n) ^ δ ≤ mstCost r_pos ω ∧
          mstCost r_pos ω ≤ D₂ * (n : ℝ) / ((n : ℝ) * p n) ^ δ}) :=
      (measurableSet_eventConn ∅).inter
        ((measurableSet_Ici.preimage hm_mst).inter (measurableSet_Iic.preimage hm_mst))
    have hc1 := measureReal_add_measureReal_compl hElow_m (μ := P n)
    have hc2 := measureReal_add_measureReal_compl hEup_m (μ := P n)
    have hct := measureReal_add_measureReal_compl ht_m (μ := P n)
    rw [probReal_univ] at hc1 hc2 hct
    have hsub_pos :
        (eventConn (n := n) (S := EuclideanSpace ℝ (Fin 2)) ∅ ∩
          {ω | lam⁻¹ * (n : ℝ) * (1 / (lam * (n : ℝ) * p n)) ^ δ ≤ mstCost r_pos ω ∧
            mstCost r_pos ω ≤ lam * (n : ℝ) * (lam * Real.log n / ((n : ℝ) * p n)) ^ δ}) ∩
        (eventConn (n := n) (S := EuclideanSpace ℝ (Fin 2)) ∅ ∩
          {ω | mstCost r_pos ω ≤ κ * nuWt μW κ n (p n) +
            κ * (κ * Real.log n / ((n : ℝ) * p n)) ^ δ * Real.log n / p n}) ⊆
        (eventConn (n := n) (S := EuclideanSpace ℝ (Fin 2)) ∅ ∩
          {ω | D₁ * (n : ℝ) / ((n : ℝ) * p n) ^ δ ≤ mstCost r_pos ω ∧
            mstCost r_pos ω ≤ D₂ * (n : ℝ) / ((n : ℝ) * p n) ^ δ}) := by
      rintro ω ⟨⟨hc, hlo, _⟩, _, hup⟩
      exact ⟨hc, hlow_val ▸ hlo, hup.trans (hst_up_bd.trans hD₂_bd1)⟩
    have hcu := (measureReal_mono ((Set.compl_subset_compl.mpr hsub_pos).trans
      (by rw [Set.compl_inter])) (measure_ne_top (P n) _)).trans (measureReal_union_le _ _)
    rw [show 1 / (n : ℝ) ^ (1 + (3 : ℝ)) = 1 / (n : ℝ) ^ 4 by
      rw [show (1 + (3 : ℝ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]] at hst_dev
    have hprob_r : (P n).real (eventConn ∅ ∩
        {ω | D₁ * (n : ℝ) / ((n : ℝ) * p n) ^ δ ≤ mstCost r ω ∧
          mstCost r ω ≤ D₂ * (n : ℝ) / ((n : ℝ) * p n) ^ δ}) ≥
        1 - (lam * p n + 2 / (n : ℝ) ^ 4) := by
      dsimp only [P] at hc1 hc2 hct hcu
      have hprob_r_pos : (P n).real (eventConn ∅ ∩
          {ω | D₁ * (n : ℝ) / ((n : ℝ) * p n) ^ δ ≤ mstCost r_pos ω ∧
            mstCost r_pos ω ≤ D₂ * (n : ℝ) / ((n : ℝ) * p n) ^ δ}) ≥
          1 - (lam * p n + 2 / (n : ℝ) ^ 4) := by
        have h2n4 : 1 / (n : ℝ) ^ 4 + 1 / (n : ℝ) ^ 4 = 2 / (n : ℝ) ^ 4 := by ring
        dsimp only [P]
        linarith only [hwk_dev, hst_dev, hc1, hc2, hct, hcu, hexp_1n4, h2n4]
      exact hprob_r_pos.trans_eq (measureReal_congr hae_set)
    have hmem_lp : MemLp (mstCost r) 2 (P n) :=
      (memLp_two_mstCost_of_bounded_factor μX μW hW_pos hW1 hp_Icc hr_meas
        (fun x y ↦ (posSpatialMstFactor_pos α x y).le) (posSpatialMstFactor_symm α) zero_le_one
        (posSpatialMstFactor_le_one α)).ae_eq hae_mst
    have hvar_bd : variance (mstCost r) (P n) ≤
        lam ^ (1 + 2 * δ) * (n : ℝ) ^ 2 * p n * (Real.log n) ^ (2 * δ) /
          ((n : ℝ) * p n) ^ (2 * δ) + 1 / (n : ℝ) ^ 4 := by
      rw [← variance_congr hae_mst]; refine hwk_var.trans ?_
      rw [show (1 + (3 : ℝ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      refine add_le_add ?_ le_rfl
      rw [Real.div_rpow (by positivity) hnp_pos.le,
        Real.mul_rpow hlam_pos.le (Real.log_nonneg (by exact_mod_cast hn1)), div_pow, mul_pow,
        rpow_sq hlam_pos.le, rpow_sq (Real.log_nonneg (by exact_mod_cast hn1)), rpow_sq hnp_pos.le,
        Real.rpow_one_add' hlam_pos.le (by positivity)]
      exact le_of_eq (by ring)
    rw [← integral_congr_ae hae_mst]
    exact ⟨hprob_r, ⟨hlow_val ▸ hwk_exp_lo, hst_exp_up.trans hD₂_bd2⟩, hmem_lp, hvar_bd⟩
  have hprob_ev : ∀ᶠ n : ℕ in atTop, IsProbabilityMeasure (P n) := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    exact isProbabilityMeasure_graphMeasure μX μW fun _ ↦
      Set.Ioo_subset_Icc_self (rpow_prob_mem_Ioo hβ0 hn2)
  have hmean_pos : ∀ᶠ n : ℕ in atTop, 0 < ∫ ω, mstCost r ω ∂(P n) := by
    filter_upwards [eventually_ge_atTop 2, hcore] with n hn2 hn
    have hp_pos := (rpow_prob_mem_Ioo hβ0 hn2).1
    exact (by positivity : 0 < D₁ * (n : ℝ) / ((n : ℝ) * p n) ^ δ).trans_le hn.2.1.1
  have hvar_bd : ∀ᶠ n : ℕ in atTop, variance (mstCost r) (P n) /
      (∫ ω, mstCost r ω ∂(P n)) ^ 2 ≤
      (lam ^ (1 + 2 * δ) / D₁ ^ 2) * ((Real.log n) ^ (2 * δ) * (n : ℝ) ^ (-β)) +
        (1 / D₁ ^ 2) * (n : ℝ) ^ (-(4 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2, hcore] with n hn2 hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hp_Ioo := rpow_prob_mem_Ioo hβ0 hn2
    have hnp_pos : 0 < (n : ℝ) * p n := mul_pos hn_pos hp_Ioo.1
    have hnp_rpow_le : ((n : ℝ) * p n) ^ (2 * δ) ≤ (n : ℝ) ^ 2 :=
      (Real.rpow_le_rpow hnp_pos.le (mul_le_of_le_one_right hn_pos.le hp_Ioo.2.le)
        (by positivity)).trans ((Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)).trans_eq (Real.rpow_two n))
    have hm_sq : (D₁ * (n : ℝ) / ((n : ℝ) * p n) ^ δ) ^ 2 ≤ (∫ ω, mstCost r ω ∂(P n)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hn.2.1.1 2
    refine (div_le_div₀ (by positivity) hn.2.2.2 (by positivity) hm_sq).trans ?_
    have halg : (lam ^ (1 + 2 * δ) * (n : ℝ) ^ 2 * p n * (Real.log n) ^ (2 * δ) /
          ((n : ℝ) * p n) ^ (2 * δ) + 1 / (n : ℝ) ^ 4) /
          (D₁ * (n : ℝ) / ((n : ℝ) * p n) ^ δ) ^ 2 =
        (lam ^ (1 + 2 * δ) / D₁ ^ 2) * ((Real.log n) ^ (2 * δ) * (n : ℝ) ^ (-β)) +
          (((n : ℝ) * p n) ^ (2 * δ) / (n : ℝ) ^ 2) * ((1 / D₁ ^ 2) * (n : ℝ) ^ (-(4 : ℝ))) := by
      have hnb : (n : ℝ) ^ (-β) = p n := by dsimp [p]; rw [Real.rpow_neg hn_pos.le, one_div]
      have hn4 : (n : ℝ) ^ (-(4 : ℝ)) = 1 / (n : ℝ) ^ 4 := by
        rw [Real.rpow_neg hn_pos.le, one_div, show (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ 4 by norm_cast]
      rw [div_pow, mul_pow, rpow_sq hnp_pos.le, hnb, hn4]
      field_simp [hD₁_pos.ne', hn_pos.ne', hp_Ioo.1.ne',
        (Real.rpow_pos_of_pos hnp_pos (2 * δ)).ne']
    rw [halg]
    exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity)
      ((div_le_one (sq_pos_of_pos hn_pos)).mpr hnp_rpow_le))
  have hbad_lim : Tendsto (fun n : ℕ ↦ lam * p n + 2 / (n : ℝ) ^ 4) atTop (nhds 0) := by
    have h : Tendsto (fun n : ℕ ↦ lam * p n + 2 * (1 / (n : ℝ) ^ (4 : ℝ))) atTop (nhds 0) := by
      simpa only [mul_zero, add_zero] using
        (hp_lim.const_mul lam).add ((tendsto_inv_nat_rpow (by norm_num : (0 : ℝ) < 4)).const_mul 2)
    exact h.congr fun n ↦ by
      simp_rw [mul_one_div, show (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ 4 by norm_cast]
  exact ⟨tendsto_prob_ge_one_sub_to_one hprob_ev (hcore.mono fun _ hn ↦ hn.1) hbad_lim,
    hcore.mono fun _ hn ↦ hn.2.1, hcore.mono fun _ hn ↦ hn.2.2.1,
    tendsto_eLpNorm_of_var_bd hβ0 (by norm_num : (0 : ℝ) < 4) hprob_ev
      (hcore.mono fun _ hn ↦ hn.2.2.1) hmean_pos hvar_bd⟩

/-- Spatial MST geometry-dominated phase transition (`2 * δ / (1 - δ) < α`): on `[0, 1]^2` with
bounded positive vertex density, power-law edge weight CDF `F(x) = x ^ (1 / δ)` on `(0, 1)`
(`0 < δ < 1`), and edge probability `p n = 1 / n ^ β` (`0 < β < 1`), there exist constants
`θ₁, θ₂ > 0` such that `randomGraph` is connected and
`θ₁ * n / (n * p n) ^ (α / 2) ≤ mstCost ≤ θ₂ * n * (log n / (n * p n)) ^ (α / 2)` with
probability tending to `1`, and the corresponding two-sided expectation bounds hold eventually.
Moreover, if `(α - 2 * δ) / (1 + α - 2 * δ) < β`, then `mstCost / E[mstCost] → 1` in `L^2` as
`n → ∞`. -/
theorem cor_example_two_mst_b
    {μX : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μX]
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ}
    (hμX : HasBoundedUnitSquareDensity μX f ε₁ ε₂)
    {μW : Measure ℝ} [IsProbabilityMeasure μW] (hW_pos : μW (Set.Iic 0) = 0)
    {α δ β : ℝ} (hα0 : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hα_gt : 2 * δ / (1 - δ) < α)
    (hcdf : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ProbabilityTheory.cdf μW x = x ^ (1 / δ)) :
    let p : ℕ → ℝ := fun n ↦ 1 / (n : ℝ) ^ β
    let P : ∀ n, Measure (GraphConfig n (EuclideanSpace ℝ (Fin 2))) :=
      fun n ↦ graphMeasure μX μW (fun _ : Edge n ↦ p n)
    let r := spatialMstFactor α
    ∃ θ₁ > 0, ∃ θ₂ > 0,
      Filter.Tendsto (fun n : ℕ ↦ (P n).real (eventConn ∅ ∩
        {ω | θ₁ * (n : ℝ) / ((n : ℝ) * p n) ^ (α / 2) ≤ mstCost r ω ∧
          mstCost r ω ≤ θ₂ * (n : ℝ) * (Real.log n / ((n : ℝ) * p n)) ^ (α / 2)}))
        Filter.atTop (nhds 1) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        θ₁ * (n : ℝ) / ((n : ℝ) * p n) ^ (α / 2) ≤ ∫ ω, mstCost r ω ∂(P n) ∧
          ∫ ω, mstCost r ω ∂(P n) ≤
            θ₂ * (n : ℝ) * (Real.log n / ((n : ℝ) * p n)) ^ (α / 2)) ∧
      ((α - 2 * δ) / (1 + α - 2 * δ) < β →
        (∀ᶠ n : ℕ in Filter.atTop, MemLp (mstCost r) 2 (P n)) ∧
        Filter.Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦
          mstCost r ω / (∫ ω', mstCost r ω' ∂(P n)) - 1) 2 (P n))
          Filter.atTop (nhds 0)) := by
  intro p P r
  have hW1 : μW (Set.Ioi 1) = 0 := measure_Ioi_one_eq_zero_of_power_law μW hcdf
  obtain ⟨hW_abs2, hW_mom, _⟩ := integrable_sq_of_support_Ioc hW_pos hW1
  have hsum : Summable fun k : ℕ ↦
      ((k + 1 : ℕ) : ℝ) ^ (2 / α) * ProbabilityTheory.cdf μW (1 / (k + 1 : ℝ)) := by
    have h_exp : 2 / α - 1 / δ < -1 := by
      have h1 : 2 * δ < α * (1 - δ) := (div_lt_iff₀ (sub_pos.mpr hδ1)).mp hα_gt
      have h2 : 2 / α < (1 - δ) / δ := by rw [div_lt_div_iff₀ hα0 hδ0]; linarith
      have h3 : (1 - δ) / δ = 1 / δ - 1 := by field_simp [hδ0.ne']
      linarith
    rw [← summable_nat_add_iff 1]
    refine ((summable_nat_add_iff 2).mpr (Real.summable_nat_rpow.mpr h_exp)).congr fun k ↦ ?_
    have hk_pos : (0 : ℝ) < (k + 2 : ℕ) := by positivity
    have hmem : (1 / ((k + 2 : ℕ) : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one hk_pos).mpr (by exact_mod_cast (by omega : 1 < k + 2))⟩
    have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast, show (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) = 1 / ((k + 2 : ℕ) : ℝ) by rw [hcast],
      hcdf _ hmem, one_div ((k + 2 : ℕ) : ℝ), Real.inv_rpow hk_pos.le,
      ← Real.rpow_neg hk_pos.le, ← hcast, ← Real.rpow_add hk_pos, sub_eq_add_neg]
  obtain ⟨M, hM_pos, θ₁, hθ₁_pos, θ₂, hθ₂_pos, N_sp, hsp⟩ :=
    thm_spat_mst hμX hW_pos hW1 hα0 hsum
  refine ⟨θ₁, hθ₁_pos, θ₂, hθ₂_pos, ?_⟩
  have hp_lim : Tendsto p atTop (nhds 0) := tendsto_inv_nat_rpow hβ0
  have hsp_ev : ∀ᶠ n : ℕ in atTop,
      (P n).real (eventConn ∅ ∩
        {ω | θ₁ * (n : ℝ) / ((n : ℝ) * p n) ^ (α / 2) ≤ mstCost r ω ∧
          mstCost r ω ≤ θ₂ * (n : ℝ) * (Real.log n / ((n : ℝ) * p n)) ^ (α / 2)}) ≥
        1 - θ₁ * p n ∧
      (θ₁ * (n : ℝ) / ((n : ℝ) * p n) ^ (α / 2) ≤ ∫ ω, mstCost r ω ∂(P n) ∧
        ∫ ω, mstCost r ω ∂(P n) ≤
          θ₂ * (n : ℝ) * (Real.log n / ((n : ℝ) * p n)) ^ (α / 2)) := by
    filter_upwards [eventually_ge_atTop (max N_sp 2), eventually_rpow_prob_lb hβ1 hM_pos] with
      n hn hp_lb
    exact hsp ((le_max_left _ _).trans hn) (rpow_prob_mem_Ioo hβ0 ((le_max_right _ _).trans hn))
      hp_lb
  have hprob_ev : ∀ᶠ n : ℕ in atTop, IsProbabilityMeasure (P n) := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    exact isProbabilityMeasure_graphMeasure μX μW fun _ ↦
      Set.Ioo_subset_Icc_self (rpow_prob_mem_Ioo hβ0 hn2)
  have hwhp_err : Tendsto (fun n : ℕ ↦ θ₁ * p n) atTop (nhds 0) := by
    simpa only [mul_zero] using hp_lim.const_mul θ₁
  refine ⟨tendsto_prob_ge_one_sub_to_one hprob_ev (hsp_ev.mono fun _ hn ↦ hn.1) hwhp_err,
    hsp_ev.mono fun _ hn ↦ hn.2, fun hβ_gt ↦ ?_⟩
  let r_pos := posSpatialMstFactor α
  have hr_meas : Measurable (Function.uncurry r_pos) := measurable_uncurry_posSpatialMstFactor α
  let γ_var : ℝ := (1 - β) * α + 2
  have hγ_var : 0 < γ_var := by have : 0 < 1 - β := sub_pos.mpr hβ1; positivity
  obtain ⟨lam, hlam_pos, M_v, hMv_gt, N_v, hvar_up⟩ := mst_upper_and_var_of_cond_I
    (a₀ := 1 / 6) (b₀ := 1) (γ₀ := 1 / 3) (B := 1) (s := 2) (γ := γ_var)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos le_rfl hγ_var
  have hlp_ev : ∀ᶠ n : ℕ in atTop, MemLp (mstCost r) 2 (P n) := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hp_Icc : ∀ _ : Edge n, p n ∈ Set.Icc (0 : ℝ) 1 :=
      fun _ ↦ Set.Ioo_subset_Icc_self (rpow_prob_mem_Ioo hβ0 hn2)
    exact (memLp_two_mstCost_of_bounded_factor μX μW hW_pos hW1 hp_Icc hr_meas
      (fun x y ↦ (posSpatialMstFactor_pos α x y).le) (posSpatialMstFactor_symm α) zero_le_one
      (posSpatialMstFactor_le_one α)).ae_eq (mstCost_posSpatialMstFactor_ae_eq hμX μW hα0.le hp_Icc)
  have hmean_pos : ∀ᶠ n : ℕ in atTop, 0 < ∫ ω, mstCost r ω ∂(P n) := by
    filter_upwards [eventually_ge_atTop 2, hsp_ev] with n hn2 hn
    have hp_pos := (rpow_prob_mem_Ioo hβ0 hn2).1
    exact (by positivity : 0 < θ₁ * (n : ℝ) / ((n : ℝ) * p n) ^ (α / 2)).trans_le hn.2.1
  let c_exp : ℝ := β * (1 + α - 2 * δ) - (α - 2 * δ)
  have hc_neg : 0 < c_exp := by
    have hα_2δ : 2 * δ < α := by have := (div_lt_iff₀ (sub_pos.mpr hδ1)).mp hα_gt; nlinarith
    have := (div_lt_iff₀ (by linarith : 0 < 1 + α - 2 * δ)).mp hβ_gt; dsimp [c_exp]; linarith
  have hvar_bd : ∀ᶠ n : ℕ in atTop, variance (mstCost r) (P n) /
      (∫ ω, mstCost r ω ∂(P n)) ^ 2 ≤
      (lam ^ (1 + 2 * δ) / θ₁ ^ 2) * ((Real.log n) ^ (2 * δ) * (n : ℝ) ^ (-c_exp)) +
        (1 / θ₁ ^ 2) * (n : ℝ) ^ (-(5 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max N_v 4), hsp_ev,
      eventually_rpow_prob_lb hβ1 ((mul_pos two_pos hlam_pos).trans hMv_gt)] with
      n hn hsp_n hp_lb_v
    have hn4 : 4 ≤ n := (le_max_right _ _).trans hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hlog_ge1 : 1 ≤ Real.log n := one_le_log_of_four_le hn4
    have hp_Ioo := rpow_prob_mem_Ioo hβ0 (by omega : 2 ≤ n)
    have hp_Icc : ∀ _ : Edge n, p n ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ Set.Ioo_subset_Icc_self hp_Ioo
    have hnp_pos : 0 < (n : ℝ) * p n := mul_pos hn_pos hp_Ioo.1
    have hnp_eq : (n : ℝ) * p n = (n : ℝ) ^ (1 - β) := rpow_prob_mul_eq hn1
    obtain ⟨_, _, hvar_n⟩ := hvar_up ((le_max_left _ _).trans hn)
      (uniformEdgeProb_const hn4 hp_Ioo) hp_lb_v μX μW hW_pos hW_abs2 hW_mom hr_meas
      (posSpatialMstFactor_pos α) (posSpatialMstFactor_symm α) (posSpatialMstFactor_int2 μX α)
    have hz_phi_Ioo : lam * Real.log n / ((n : ℝ) * p n) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one hnp_pos).mpr <| by
        have := (div_le_iff₀ hn_pos).mp hp_lb_v; nlinarith [hlog_ge1, hlam_pos]⟩
    rw [invCdf_power_law μW hδ0 hcdf hz_phi_Ioo.1 hz_phi_Ioo.2,
      variance_congr (mstCost_posSpatialMstFactor_ae_eq hμX μW hα0.le hp_Icc)] at hvar_n
    have hm_sq : (θ₁ * (n : ℝ) / ((n : ℝ) * p n) ^ (α / 2)) ^ 2 ≤
        (∫ ω, mstCost r ω ∂(P n)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsp_n.2.1 2
    refine (div_le_div₀ (by positivity) hvar_n (by positivity) hm_sq).trans (le_of_eq ?_)
    have hsq_np_α : (((n : ℝ) * p n) ^ (α / 2)) ^ 2 = ((n : ℝ) * p n) ^ α := by
      rw [rpow_sq hnp_pos.le, show 2 * (α / 2) = α by ring]
    have hphi_sq : ((lam * Real.log n / ((n : ℝ) * p n)) ^ δ) ^ 2 =
        lam ^ (2 * δ) * (Real.log n) ^ (2 * δ) / ((n : ℝ) * p n) ^ (2 * δ) := by
      rw [Real.div_rpow (by positivity) hnp_pos.le,
        Real.mul_rpow hlam_pos.le (Real.log_nonneg (by exact_mod_cast hn1)), div_pow, mul_pow,
        rpow_sq hlam_pos.le, rpow_sq (Real.log_nonneg (by exact_mod_cast hn1)), rpow_sq hnp_pos.le]
    have hcomb_n1 : p n * ((n : ℝ) * p n) ^ α / ((n : ℝ) * p n) ^ (2 * δ) = (n : ℝ) ^ (-c_exp) := by
      rw [hnp_eq, ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hn_pos.le,
        show p n = (n : ℝ) ^ (-β) by dsimp [p]; rw [Real.rpow_neg hn_pos.le, one_div],
        ← Real.rpow_add hn_pos, ← Real.rpow_sub hn_pos]; congr 1; dsimp [c_exp]; ring
    have hcomb_n2 : ((n : ℝ) * p n) ^ α / ((n : ℝ) ^ 2 * (n : ℝ) ^ (1 + γ_var)) =
        (n : ℝ) ^ (-(5 : ℝ)) := by
      rw [hnp_eq, ← Real.rpow_mul hn_pos.le, show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_add hn_pos, ← Real.rpow_sub hn_pos]; congr 1; dsimp [γ_var]; ring
    have hlam_p : lam * lam ^ (2 * δ) = lam ^ (1 + 2 * δ) :=
      (Real.rpow_one_add' hlam_pos.le (by positivity)).symm
    rw [div_pow, mul_pow, hsq_np_α, hphi_sq, ← hcomb_n1, ← hcomb_n2, ← hlam_p]
    dsimp [p] at *
    field_simp [hθ₁_pos.ne', hn_pos.ne', (Real.rpow_pos_of_pos hn_pos β).ne',
      (Real.rpow_pos_of_pos hnp_pos (2 * δ)).ne',
      (Real.rpow_pos_of_pos hn_pos (1 + γ_var)).ne']
  exact ⟨hlp_ev, tendsto_eLpNorm_of_var_bd hc_neg (by norm_num : (0 : ℝ) < 5) hprob_ev hlp_ev
    hmean_pos hvar_bd⟩

end SpatialMstCorollaries

end Papers.arxiv_2609_26162

end
