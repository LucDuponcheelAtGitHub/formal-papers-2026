module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Extremal Spanning Trees of Random Marked Graphs with Independent Edge
Weights", arXiv:2609.26162 (v1), https://arxiv.org/abs/2609.26162. Original paper copyright (c)
2026 Ghurumuruhan Ganesan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2609_26162.GraphConnectivity
public import Papers.arxiv_2609_26162.RandomMarkedGraph

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2609_26162.MastLower
import Papers.arxiv_2609_26162.MastUpper
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# MAST Repeater Corollary (`cor_repeat_mast`)

Formalization of Example 1, Corollary 1 (lines 284–312), and the Section 7 proof of
Corollary 1 (lines 1322–1345) of Ghurumuruhan Ganesan,
*"Extremal Spanning Trees of Random Marked Graphs with Independent Edge Weights"*
(`arXiv:2609.26162v1`).

## Main declarations

- `repeaterMarkMeasure`, `repeaterCostFactor`: canonical vertex-mark law `(2.12)` and edge-cost
  factor `(2.13)` for the terminals-with-repeaters network model.
- `cor_repeat_mast`: high-probability connectivity and $\Theta(n \log n)$ bounds, expectation
  bounds, and $L^2$ law of large numbers for Rayleigh-fading repeater networks (eq. `(2.14)`).

## Source correspondence

- `mst_cmb_pap16.tex` (`arXiv:2609.26162v1`):
  - Section 2, Example 1 & Corollary 1 (lines 284–312, eqs. `(2.12)`–`(2.14)`).
  - Section 7 (lines 1322–1345): proof of Corollary 1, extended to the full range
    $n^{-\beta} \le p_n < 1$ via a dense-regime expander/star construction.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_26162

open MeasureTheory ProbabilityTheory Set Filter Function SimpleGraph
open scoped ENNReal NNReal

/-! ### 1. Terminals-with-Repeaters Model (`repeaterMarkMeasure`, `repeaterCostFactor`) -/

/-- Vertex-mark law for the terminals-with-repeaters model: `P(X = 0) = g` and
`P(X = 1) = 1 - g` on `ℝ` (`0` = repeater installed, `1` = no repeater). -/
def repeaterMarkMeasure (g : ℝ) : Measure ℝ :=
  ENNReal.ofReal g • Measure.dirac (0 : ℝ) + ENNReal.ofReal (1 - g) • Measure.dirac (1 : ℝ)

/-- Definitional unfolding of `repeaterMarkMeasure`. -/
theorem repeaterMarkMeasure_def (g : ℝ) :
    repeaterMarkMeasure g =
      ENNReal.ofReal g • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 - g) • Measure.dirac (1 : ℝ) := by rfl

/-- For `g ∈ [0, 1]`, `repeaterMarkMeasure g` is a probability measure. -/
theorem isProbabilityMeasure_repeaterMarkMeasure {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (repeaterMarkMeasure g) := by
  refine ⟨?_⟩
  simp only [repeaterMarkMeasure_def, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hg.1 (sub_nonneg.mpr hg.2), add_sub_cancel, ENNReal.ofReal_one]

/-- Mass at `0` of `repeaterMarkMeasure g` for `g ∈ [0, 1]`. -/
theorem repeaterMarkMeasure_real_zero {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) :
    (repeaterMarkMeasure g).real {0} = g := by
  simp [measureReal_def, repeaterMarkMeasure_def, hg.1]

/-- Mass at `1` of `repeaterMarkMeasure g` for `g ∈ [0, 1]`. -/
theorem repeaterMarkMeasure_real_one {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) :
    (repeaterMarkMeasure g).real {1} = 1 - g := by
  simp [measureReal_def, repeaterMarkMeasure_def, sub_nonneg.mpr hg.2]

/-- Integral with respect to `repeaterMarkMeasure g` for `g ∈ [0, 1]`. -/
theorem integral_repeaterMarkMeasure {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) (f : ℝ → ℝ) :
    ∫ x, f x ∂(repeaterMarkMeasure g) = g * f 0 + (1 - g) * f 1 := by
  have hi0 : Integrable f (ENNReal.ofReal g • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (a := (0 : ℝ)) (by simp [eNorm_lt_top])).smul_measure ENNReal.ofReal_ne_top
  have hi1 : Integrable f (ENNReal.ofReal (1 - g) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (a := (1 : ℝ)) (by simp [eNorm_lt_top])).smul_measure ENNReal.ofReal_ne_top
  rw [repeaterMarkMeasure_def, integral_add_measure hi0 hi1, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal hg.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hg.2), smul_eq_mul, smul_eq_mul]

/-- Edge cost factor for the terminals-with-repeaters model: `1` if `x * y = 0` (at least one
endpoint has a repeater), and `h` otherwise. -/
def repeaterCostFactor (h : ℝ) (x y : ℝ) : ℝ :=
  if x * y = 0 then 1 else h

/-- Definitional unfolding of `repeaterCostFactor`. -/
theorem repeaterCostFactor_def (h x y : ℝ) :
    repeaterCostFactor h x y = if x * y = 0 then 1 else h := by rfl

/-- Uncurried measurability of `repeaterCostFactor h`. -/
theorem measurable_uncurry_repeaterCostFactor (h : ℝ) :
    Measurable (Function.uncurry (repeaterCostFactor h)) := by
  have heq : Function.uncurry (repeaterCostFactor h) =
      fun p : ℝ × ℝ ↦ if p.1 * p.2 = 0 then 1 else h := by ext ⟨x, y⟩; rfl
  rw [heq]
  exact Measurable.ite
    (measurableSet_eq_fun (measurable_fst.mul measurable_snd) measurable_const)
    measurable_const measurable_const

/-- Symmetry of `repeaterCostFactor h`. -/
theorem repeaterCostFactor_symm (h x y : ℝ) :
    repeaterCostFactor h x y = repeaterCostFactor h y x := by
  rw [repeaterCostFactor_def, repeaterCostFactor_def, mul_comm]

/-- Positivity of `repeaterCostFactor h` when `0 < h`. -/
theorem repeaterCostFactor_pos {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    0 < repeaterCostFactor h x y := by
  rw [repeaterCostFactor_def]; split_ifs <;> positivity

/-! ### 2. Shared `L^2` Convergence, Moment, and Combinatorial Helpers -/

private lemma ae_edgeWeight_nonneg {n : ℕ} {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] {μW : Measure ℝ} [IsProbabilityMeasure μW]
    (hW_pos : μW (Iic 0) = 0) {pEdge : Edge n → ℝ} (hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂(graphMeasure μX μW pEdge), ∀ e : Edge n, 0 ≤ edgeWeight ω e := by
  rw [eventually_all]; intro e
  have h0 : (graphMeasure μX μW pEdge) ((fun ω ↦ edgeWeight ω e) ⁻¹' Iic 0) = 0 := by
    rwa [← (hasLaw_edgeWeight μX μW hp e).map_eq,
      Measure.map_apply (measurable_edgeWeight e) measurableSet_Iic] at hW_pos
  exact ae_iff.mpr (measure_mono_null (fun _ hω ↦ (not_le.mp hω).le) h0)

private lemma measurableSet_randomGraph_pred {n : ℕ} {S : Type} [MeasurableSpace S]
    (Q : SimpleGraph (Fin n) → Prop) : MeasurableSet {ω : GraphConfig n S | Q (randomGraph ω)} := by
  have : MeasurableSingletonClass (SimpleGraph (Fin n)) := ⟨measurableSet_singleton_simpleGraph⟩
  exact measurable_randomGraph (Set.Countable.measurableSet (Set.to_countable {G | Q G}))

private lemma tendsto_eLpNorm_div_mean_sub_one_of_var_div_sq {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ}
    (hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (P n))
    (hlp : ∀ᶠ n in atTop, MemLp (X n) 2 (P n))
    (hmean_pos : ∀ᶠ n in atTop, 0 < ∫ ω, X n ω ∂(P n))
    (hvar : Tendsto (fun n ↦ variance (X n) (P n) / (∫ ω, X n ω ∂(P n)) ^ 2) atTop (nhds 0)) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ X n ω / (∫ ω', X n ω' ∂(P n)) - 1) 2 (P n))
      atTop (nhds 0) := by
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
  have hY_lp : MemLp (fun ω ↦ m⁻¹ * (X n ω - m)) 2 (P n) :=
    (hXn.sub (memLp_const m)).const_mul m⁻¹
  change ENNReal.ofReal ((variance (X n) (P n) / m ^ 2) ^ (2 : ℝ)⁻¹) =
    eLpNorm (fun ω ↦ X n ω / m - 1) 2 (P n)
  rw [hfn, MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top hY_lp]
  simp only [ENNReal.toReal_ofNat]; congr 2
  have hint_eq : (fun ω ↦ ‖m⁻¹ * (X n ω - m)‖ ^ (2 : ℝ)) =
      fun ω ↦ m⁻¹ ^ 2 * (X n ω - m) ^ 2 := by
    ext ω; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [hint_eq, integral_const_mul, ← variance_eq_integral hXn.aestronglyMeasurable.aemeasurable,
    div_eq_inv_mul, inv_pow]

private lemma expectation_ge_half_of_prob_ge_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_meas : Measurable X)
    (hX_int : Integrable X P) (hX_nn : 0 ≤ᵐ[P] X) {B : ℝ} (hB : 0 ≤ B)
    (hprob : 1 / 2 ≤ P.real {ω | B ≤ X ω}) :
    (B / 2) ≤ ∫ ω, X ω ∂P := by
  let A : Set Ω := {ω | B ≤ X ω}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const hX_meas
  have h1 : B / 2 ≤ P.real A * B := by nlinarith
  have h2 : P.real A * B = ∫ _ in A, B ∂P := by rw [setIntegral_const, smul_eq_mul]
  have h3 := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P A))
    hX_int.integrableOn hA_meas fun _ hω ↦ hω
  linarith [setIntegral_le_integral hX_int hX_nn (s := A)]

private lemma memLp_two_mastCost_of_sq {n : ℕ} {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    (hW_pos : μW (Iic 0) = 0) {pEdge : Edge n → ℝ} (hp : ∀ e, pEdge e ∈ Icc (0 : ℝ) 1)
    {r : S → S → ℝ} (hr_meas : Measurable (uncurry r))
    (hr_nn : ∀ x y, 0 ≤ r x y) (hr_symm : ∀ x y, r x y = r y x)
    (hc_int2 : Integrable (fun x : ℝ ↦ x ^ 2) (edgeCostMeasure μX μW r)) :
    MemLp (mastCost r) 2 (graphMeasure μX μW pEdge) := by
  have := isProbabilityMeasure_graphMeasure μX μW hp
  have := isProbabilityMeasure_edgeCostMeasure μX μW hr_meas
  have hc_lp : MemLp id 2 (edgeCostMeasure μX μW r) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hc_int2
  have hStop : MemLp (fun ω ↦ ∑ e : Edge n, edgeCostFn r ω e.1) 2 (graphMeasure μX μW pEdge) :=
    memLp_finsetSum Finset.univ fun e _ ↦ hc_lp.comp_measurePreserving
      ⟨measurable_edgeCostFn hr_meas e.1, (hasLaw_edgeCostFn μX μW hp hr_meas hr_symm e).map_eq⟩
  refine hStop.mono' (measurable_mastCost hr_meas).aestronglyMeasurable ?_
  filter_upwards [ae_edgeWeight_nonneg μX hW_pos hp] with ω hW
  rw [Real.norm_of_nonneg (mastCost_nonneg hr_nn hW)]
  exact mastCost_le_sum_edgeCostFn hr_nn hW

private lemma eventually_log_div_rpow_le {c M : ℝ} (hc : 0 < c) (hM : 0 < M) :
    ∀ᶠ n : ℕ in atTop, M * Real.log n ≤ (n : ℝ) ^ c := by
  have hlim : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ c) atTop (nhds 0) :=
    ((isLittleO_log_rpow_atTop hc).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (gt_mem_nhds (inv_pos.mpr hM)),
      eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1 := mul_lt_mul_of_pos_left ((div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos c)).mp hn) hM
  rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul] at h1; exact h1.le

private lemma tendsto_nat_mul_exp_neg_rpow {θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-θ * (n : ℝ) ^ c)) atTop (nhds 0) := by
  have hy : Tendsto (fun n : ℕ ↦ θ * (n : ℝ) ^ c) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hθ ((tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop)
  have hbase : Tendsto (fun y : ℝ ↦ y ^ (1 / c) * Real.exp (-y)) atTop (nhds 0) := by
    simpa [neg_one_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / c) 1 zero_lt_one
  have hcomp : Tendsto (fun n : ℕ ↦ θ ^ (-(1 / c)) *
      ((θ * (n : ℝ) ^ c) ^ (1 / c) * Real.exp (-(θ * (n : ℝ) ^ c)))) atTop (nhds 0) := by
    simpa using (hbase.comp hy).const_mul (θ ^ (-(1 / c)))
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hn_nn : (0 : ℝ) ≤ n := by positivity
  rw [Real.mul_rpow hθ.le (Real.rpow_nonneg hn_nn c), ← mul_assoc, ← mul_assoc,
    ← Real.rpow_add hθ, neg_add_cancel, Real.rpow_zero, one_mul,
    ← Real.rpow_mul hn_nn, mul_one_div_cancel hc.ne', Real.rpow_one, neg_mul]

private lemma tree_edgeCost_le_sum_vertexMax {W : Type*} [Fintype W] (T : SimpleGraph W)
    [DecidableRel T.Adj] (hT : T.IsTree) {c : Sym2 W → ℝ} (hc : ∀ e, 0 ≤ c e) :
    edgeCost T c ≤
      ∑ v : W, Finset.univ.sup' ⟨v, Finset.mem_univ v⟩ (fun u ↦ c s(v, u)) := by
  classical
  by_cases hne : Nonempty W
  · obtain ⟨r₀⟩ := hne
    let pw : ∀ x : W, T.Walk x r₀ := fun x ↦ (hT.existsUnique_path x r₀).choose
    have hp_path : ∀ x : W, (pw x).IsPath := fun x ↦ (hT.existsUnique_path x r₀).choose_spec.1
    have hp_uniq : ∀ (x : W) (q : T.Walk x r₀), q.IsPath → q = pw x :=
      fun x q hq ↦ (hT.existsUnique_path x r₀).choose_spec.2 q hq
    let par : W → W := fun x ↦ (pw x).getVert 1
    have hpar_of_notMem : ∀ {a b : W}, T.Adj a b → b ∉ (pw a).support → par b = a := by
      intro a b hab hb
      have heq := hp_uniq b (Walk.cons hab.symm (pw a)) (Walk.IsPath.cons (hp_path a) hb)
      dsimp only [par]; rw [← heq]; exact (pw a).getVert_zero
    have hlen_lt : ∀ {u v : W}, u ≠ v → v ∈ (pw u).support → (pw v).length < (pw u).length := by
      intro u v huv hv
      have hdrop : (pw u).dropUntil v hv = pw v := hp_uniq v _ ((hp_path u).dropUntil hv)
      have hspec := congrArg Walk.length ((pw u).take_spec hv)
      rw [Walk.length_append, hdrop] at hspec
      have hpos : 0 < ((pw u).takeUntil v hv).length := by
        cases (pw u).takeUntil v hv with
        | nil => exact absurd rfl huv
        | cons _ _ => exact Nat.succ_pos _
      omega
    have hsub : T.edgeFinset ⊆ Finset.univ.image (fun v : W ↦ s(v, par v)) := by
      intro e he; refine Sym2.ind (fun a b he ↦ ?_) e he
      have hab : T.Adj a b := mem_edgeFinset.mp he
      rw [Finset.mem_image]
      by_cases hb : b ∈ (pw a).support
      · have ha : a ∉ (pw b).support := fun ha ↦
          Nat.lt_asymm (hlen_lt (T.ne_of_adj hab) hb) (hlen_lt (T.ne_of_adj hab).symm ha)
        exact ⟨a, Finset.mem_univ a, by rw [hpar_of_notMem hab.symm ha]⟩
      · exact ⟨b, Finset.mem_univ b, by rw [hpar_of_notMem hab hb, Sym2.eq_swap]⟩
    rw [edgeCost_def]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hc _).trans
      ((Finset.sum_image_le_of_nonneg fun v _ ↦ hc _).trans
        (Finset.sum_le_sum fun v _ ↦ Finset.le_sup' (fun u ↦ c s(v, u)) (Finset.mem_univ (par v))))
  · have : IsEmpty W := not_nonempty_iff.mp hne
    have hem : T.edgeFinset = ∅ :=
      Finset.eq_empty_of_forall_notMem fun e _ ↦ Sym2.ind (fun a _ ↦ IsEmpty.false a) e
    rw [edgeCost_def, hem, Finset.sum_empty, Fintype.sum_empty]

/-! ### 3. Corollary 1: Terminals with Repeaters (`cor_repeat_mast`) -/

private lemma expMeasure_Iic_zero_eq_zero {r : ℝ} (hr : 0 < r) :
    (ProbabilityTheory.expMeasure r) (Iic 0) = 0 := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  have hcdf := ProbabilityTheory.cdf_expMeasure_eq hr 0
  rw [cdf_eq_real, mul_zero, neg_zero, Real.exp_zero, sub_self, ite_self] at hcdf
  exact (measureReal_eq_zero_iff (h := measure_ne_top _ _)).mp hcdf

private lemma repeaterCostFactor_le_one {h : ℝ} (hh1 : h ≤ 1) (x y : ℝ) :
    repeaterCostFactor h x y ≤ 1 := by
  rw [repeaterCostFactor_def]; split_ifs <;> linarith

private lemma repeaterCostFactor_moments_and_dom {ε₀ h : ℝ} (hε0 : 0 < ε₀) (hε1 : ε₀ < 1)
    (hh0 : 0 < h) (hh1 : h ≤ 1) (μW : Measure ℝ) [IsProbabilityMeasure μW] :
    let μX := repeaterMarkMeasure ε₀
    let r := repeaterCostFactor h
    Integrable (fun q : ℝ × ℝ ↦ (r q.1 q.2) ^ 2) (μX.prod μX) ∧
      (2 * ε₀ - ε₀ ^ 2) ^ 2 ≤ (∫ q, r q.1 q.2 ∂(μX.prod μX)) ^ 2 ∧
      ∫ q, (r q.1 q.2) ^ 2 ∂(μX.prod μX) ≤ 1 ∧
      ∀ x > 0, ccdf (edgeCostMeasure μX μW r) x ≤ ccdf μW x := by
  intro μX r
  have hε_Icc : ε₀ ∈ Icc (0 : ℝ) 1 := ⟨hε0.le, hε1.le⟩
  have := isProbabilityMeasure_repeaterMarkMeasure hε_Icc
  have hr_meas : Measurable (uncurry r) := measurable_uncurry_repeaterCostFactor h
  have hr_pos : ∀ x y, 0 < r x y := repeaterCostFactor_pos hh0
  have hr_le1 : ∀ x y, r x y ≤ 1 := repeaterCostFactor_le_one hh1
  have hr_int2 : Integrable (fun q : ℝ × ℝ ↦ (r q.1 q.2) ^ 2) (μX.prod μX) :=
    (integrable_const (1 : ℝ)).mono' (hr_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [hr_pos q.1 q.2, hr_le1 q.1 q.2])
  have hr_int1 : Integrable (uncurry r) (μX.prod μX) :=
    (integrable_const (1 : ℝ)).mono' hr_meas.aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        dsimp only [uncurry]; rw [Real.norm_eq_abs, abs_of_nonneg (hr_pos q.1 q.2).le]
        exact hr_le1 q.1 q.2)
  have hmean_ge : 2 * ε₀ - ε₀ ^ 2 ≤ ∫ q, r q.1 q.2 ∂(μX.prod μX) := by
    change 2 * ε₀ - ε₀ ^ 2 ≤ ∫ q, uncurry r q ∂(μX.prod μX)
    rw [integral_prod _ hr_int1]
    have hinner : ∀ x : ℝ, ∫ y, uncurry r (x, y) ∂μX = ε₀ * r x 0 + (1 - ε₀) * r x 1 :=
      fun x ↦ integral_repeaterMarkMeasure hε_Icc (r x)
    simp_rw [hinner]; rw [integral_repeaterMarkMeasure hε_Icc]
    have hr00 : r 0 0 = 1 := by simp [r, repeaterCostFactor_def]
    have hr01 : r 0 1 = 1 := by simp [r, repeaterCostFactor_def]
    have hr10 : r 1 0 = 1 := by simp [r, repeaterCostFactor_def]
    have hr11 : r 1 1 = h := by simp [r, repeaterCostFactor_def]
    rw [hr00, hr01, hr10, hr11]; nlinarith [sq_nonneg (1 - ε₀)]
  have hsq_le : ∫ q, (r q.1 q.2) ^ 2 ∂(μX.prod μX) ≤ 1 :=
    (integral_mono hr_int2 (integrable_const 1) fun q ↦ by
      dsimp; nlinarith [hr_pos q.1 q.2, hr_le1 q.1 q.2]).trans_eq (by simp)
  refine ⟨hr_int2, pow_le_pow_left₀ (by nlinarith) hmean_ge 2, hsq_le, fun x hx ↦ ?_⟩
  have hf : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ r q.1.1 q.1.2 * q.2) :=
    (hr_meas.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_fst))).mul measurable_snd
  rw [ccdf_def, ccdf_def, edgeCostMeasure_def, measureReal_def, measureReal_def,
    Measure.map_apply hf measurableSet_Ioi]
  have hsub : (fun q : (ℝ × ℝ) × ℝ ↦ r q.1.1 q.1.2 * q.2) ⁻¹' Ioi x ⊆ univ ×ˢ Ioi x :=
    fun ⟨⟨u, v⟩, w⟩ hq ↦ ⟨trivial, hq.out.trans_le
      ((mul_le_mul_of_nonneg_right (hr_le1 u v)
        (pos_of_mul_pos_right (hx.trans hq) (hr_pos u v).le).le).trans_eq (one_mul w))⟩
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    ((measure_mono hsub).trans_eq (by rw [Measure.prod_prod, measure_univ, one_mul]))

private lemma repeater_upper_whp_le_three_n_log {n : ℕ} (hn2 : 2 ≤ n) {ε₀ h p : ℝ}
    (hε_Icc : ε₀ ∈ Icc (0 : ℝ) 1) (_hh0 : 0 < h) (hh1 : h ≤ 1) (hp : p ∈ Icc (0 : ℝ) 1) :
    (graphMeasure (repeaterMarkMeasure ε₀) (ProbabilityTheory.expMeasure 1)
      (fun _ : Edge n ↦ p)).real
      {ω | mastCost (repeaterCostFactor h) ω ≤ 3 * (n : ℝ) * Real.log n} ≥
      1 - 1 / (n : ℝ) := by
  classical
  have := isProbabilityMeasure_repeaterMarkMeasure hε_Icc
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have hpE : ∀ _ : Edge n, p ∈ Icc (0 : ℝ) 1 := fun _ ↦ hp
  let P := graphMeasure (repeaterMarkMeasure ε₀) (ProbabilityTheory.expMeasure 1)
    (fun _ : Edge n ↦ p)
  have := isProbabilityMeasure_graphMeasure (repeaterMarkMeasure ε₀)
    (ProbabilityTheory.expMeasure 1) hpE
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  let E_w0 : Set (GraphConfig n ℝ) := {ω | ∀ e : Edge n, 0 ≤ edgeWeight ω e}
  have hEw0_compl : P.real E_w0ᶜ = 0 := by
    have h0 : P E_w0ᶜ = 0 :=
      ae_iff.mp (ae_edgeWeight_nonneg _ (expMeasure_Iic_zero_eq_zero zero_lt_one) hpE)
    simp [measureReal_def, h0]
  let A : Set (GraphConfig n ℝ) :=
    {ω | mastCost (repeaterCostFactor h) ω ≤ 3 * (n : ℝ) * Real.log n}
  have hA_meas : MeasurableSet A :=
    measurableSet_le (measurable_mastCost (measurable_uncurry_repeaterCostFactor h))
      measurable_const
  have hsub : Aᶜ ⊆ E_w0ᶜ ∪ ⋃ e ∈ (Finset.univ : Finset (Edge n)),
      {ω | 3 * Real.log n < edgeWeight ω e} := by
    intro ω hω; by_cases hw0 : ω ∈ E_w0
    · right; rw [mem_iUnion₂]; by_contra! hle
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      let r := repeaterCostFactor h
      have hc_le : ∀ e : Sym2 (Fin n), edgeCostFn r ω e ≤ 3 * Real.log n := fun e ↦
        Sym2.ind (fun u v ↦ by
          by_cases huv : u = v
          · subst huv; rw [edgeCostFn_diag]; exact mul_nonneg (by norm_num) hlog_nn
          · rw [edgeCostFn_mk (repeaterCostFactor_symm h) ω huv]
            exact (mul_le_mul (repeaterCostFactor_le_one hh1 _ _)
              (not_lt.mp (hle (mkEdge u v huv) (Finset.mem_univ _)))
              (hw0 _) zero_le_one).trans_eq (one_mul _)) e
      obtain ⟨C, T, _, _, hT, hsum⟩ := mem_largestCompTreeCosts_iff.mp
        (maxSpanningTreeCost_mem_largestCompTreeCosts (randomGraph ω) (edgeCostFn r ω))
      have : Fintype C.supp := Fintype.ofFinite C.supp
      have hcard : (T.edgeFinset.card : ℝ) ≤ (n : ℝ) := by
        have hcs : Fintype.card C.supp ≤ n :=
          (Fintype.card_subtype_le (· ∈ (C.supp : Set (Fin n)))).trans_eq (Fintype.card_fin n)
        have := hT.card_edgeFinset; exact_mod_cast (by omega : T.edgeFinset.card ≤ n)
      exact hω (calc
        mastCost r ω = ∑ e ∈ T.edgeFinset, edgeCostFn r ω (Sym2.map Subtype.val e) := by
          rw [mastCost_def, hsum]
        _ ≤ ∑ _e ∈ T.edgeFinset, (3 * Real.log n) := Finset.sum_le_sum fun _ _ ↦ hc_le _
        _ = (T.edgeFinset.card : ℝ) * (3 * Real.log n) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (3 * Real.log n) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 3 * (n : ℝ) * Real.log n := by ring)
    · exact Or.inl hw0
  have hterm : ∀ e ∈ (Finset.univ : Finset (Edge n)),
      P.real {ω | 3 * Real.log n < edgeWeight ω e} ≤ 1 / (n : ℝ) ^ 3 := fun e _ ↦ by
    have hlaw := hasLaw_edgeWeight (repeaterMarkMeasure ε₀) (ProbabilityTheory.expMeasure 1) hpE e
    have heq : P.real ((fun ω ↦ edgeWeight ω e) ⁻¹' Ioi (3 * Real.log n)) =
        ccdf (ProbabilityTheory.expMeasure 1) (3 * Real.log n) := by
      rw [ccdf_def, measureReal_def, measureReal_def,
        ← Measure.map_apply (measurable_edgeWeight e) measurableSet_Ioi, hlaw.map_eq]
    refine le_of_eq (heq.trans ?_)
    rw [ccdf_expMeasure_one (by positivity), show -(3 * Real.log n) = Real.log n * (-3 : ℝ) by
      ring, ← Real.rpow_def_of_pos hn_pos, Real.rpow_neg hn_pos.le, one_div]; norm_cast
  have hcompl_le : P.real Aᶜ ≤ 1 / (n : ℝ) := by
    have h1 := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
    have h2 := (measureReal_biUnion_finset_le Finset.univ
      (fun e ↦ {ω | 3 * Real.log n < edgeWeight ω e}) (μ := P)).trans (Finset.sum_le_sum hterm)
    rw [Finset.sum_const, Finset.card_univ, card_edge, nsmul_eq_mul] at h2
    have hch : ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow n 2
    have h3 := (mul_le_mul_of_nonneg_right hch (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 3)).trans_eq
      (by field_simp [hn_pos.ne'] : (n : ℝ) ^ 2 * (1 / (n : ℝ) ^ 3) = 1 / (n : ℝ))
    linarith
  have hsum_A := measureReal_add_measureReal_compl hA_meas (μ := P)
  rw [probReal_univ] at hsum_A; dsimp [P, A] at hsum_A hcompl_le ⊢; linarith

private lemma integral_expMeasure_one_excess_sq :
    ∃ B > 0, (∀ b : ℝ, 0 ≤ b →
        Integrable (fun w : ℝ ↦ (max (w - b) 0) ^ 2) (ProbabilityTheory.expMeasure 1)) ∧
      (∀ b : ℝ, 0 ≤ b →
        ∫ w, (max (w - b) 0) ^ 2 ∂(ProbabilityTheory.expMeasure 1) ≤ B * Real.exp (-b)) := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have hIic := expMeasure_Iic_zero_eq_zero zero_lt_one
  have hIio : (ProbabilityTheory.expMeasure 1) (Iio 0) = 0 :=
    measure_mono_null Iio_subset_Iic_self hIic
  obtain ⟨C₀, hC₀, hscale⟩ := ccdf_expMeasure_one_scaling (s := 4) (by norm_num)
  obtain ⟨hint2, _⟩ := lemma_hz_c (ProbabilityTheory.expMeasure 1) hIio hC₀ zero_lt_one
    (by norm_num : (2 : ℝ) < 4) hscale
  let B : ℝ := 1 + ∫ w, w ^ 2 ∂(ProbabilityTheory.expMeasure 1)
  have hB_pos : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg fun _ ↦ sq_nonneg _)
  have hint_ex : ∀ b : ℝ, 0 ≤ b →
      Integrable (fun w : ℝ ↦ (max (w - b) 0) ^ 2) (ProbabilityTheory.expMeasure 1) := fun b _ ↦ by
    refine hint2.mono' (((measurable_id.sub_const b).max measurable_const).pow_const
      2).aestronglyMeasurable ?_
    filter_upwards [ae_iff.mpr (measure_mono_null (fun _ hw ↦ (not_le.mp hw).le) hIic)] with w hw0
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hwb : w ≤ b
    · rw [max_eq_right (sub_nonpos.mpr hwb)]; simp [sq_nonneg]
    · rw [max_eq_left (sub_nonneg.mpr (not_le.mp hwb).le)]; nlinarith
  refine ⟨B, hB_pos, hint_ex, fun b hb ↦ ?_⟩
  let fb : ℝ → ℝ := fun w ↦ max (w - b) 0
  have hfb_meas : Measurable fb := (measurable_id.sub_const b).max measurable_const
  let νb : Measure ℝ := Measure.map fb (ProbabilityTheory.expMeasure 1)
  have hνb_Iio : νb (Iio 0) = 0 := by
    rw [Measure.map_apply hfb_meas measurableSet_Iio]
    have hempty : fb ⁻¹' Iio 0 = ∅ := by
      ext w; simp only [fb, mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      exact le_max_right _ _
    simp [hempty]
  have htail_eq : ∀ t ∈ Ioi (0 : ℝ),
      νb (Ioi t) = ENNReal.ofReal (Real.exp (-b)) * (ProbabilityTheory.expMeasure 1) (Ioi t) := by
    intro t ht; rw [Measure.map_apply hfb_meas measurableSet_Ioi]
    have hpre : fb ⁻¹' Ioi t = Ioi (b + t) := by
      ext w; simp only [fb, mem_preimage, mem_Ioi, lt_max_iff]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) (fun h2 ↦ absurd h2 (not_lt_of_ge ht.out.le)),
        fun h ↦ Or.inl (by linarith)⟩
    rw [hpre]
    have h1 := ccdf_expMeasure_one (add_nonneg hb ht.out.le)
    have h2 := ccdf_expMeasure_one ht.out.le
    rw [ccdf_def, measureReal_def] at h1 h2
    rw [← ENNReal.ofReal_toReal (measure_ne_top (ProbabilityTheory.expMeasure 1) (Ioi (b + t))),
      ← ENNReal.ofReal_toReal (measure_ne_top (ProbabilityTheory.expMeasure 1) (Ioi t)),
      h1, h2, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have hlc_b := lintegral_rpow_eq_lintegral_ccdf νb hνb_Iio zero_lt_two
  have hlc_0 := lintegral_rpow_eq_lintegral_ccdf (ProbabilityTheory.expMeasure 1) hIio zero_lt_two
  have hm_tail : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) *
      (ProbabilityTheory.expMeasure 1) (Ioi t)) :=
    ((measurable_id.pow_const _).ennreal_ofReal).mul
      (Antitone.measurable fun _ _ h ↦ measure_mono (Ioi_subset_Ioi h))
  have hset_eq : (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) * νb (Ioi t)) =
      ENNReal.ofReal (Real.exp (-b)) *
        ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) *
          (ProbabilityTheory.expMeasure 1) (Ioi t) := by
    rw [← lintegral_const_mul _ hm_tail]
    exact setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [htail_eq t ht]; ring
  have hl_eq : (∫⁻ x, ENNReal.ofReal (x ^ (2 : ℝ)) ∂νb) =
      ENNReal.ofReal (Real.exp (-b)) *
        ∫⁻ w, ENNReal.ofReal (w ^ (2 : ℝ)) ∂(ProbabilityTheory.expMeasure 1) := by
    rw [hlc_b, hset_eq, ← mul_assoc, mul_comm (ENNReal.ofReal 2), mul_assoc, ← hlc_0]
  have hmap_lhs : (∫⁻ x, ENNReal.ofReal (x ^ (2 : ℝ)) ∂νb) =
      ENNReal.ofReal (∫ w, (fb w) ^ 2 ∂(ProbabilityTheory.expMeasure 1)) := by
    simp_rw [Real.rpow_two]; dsimp only [νb]
    rw [lintegral_map ((continuous_pow 2).measurable.ennreal_ofReal) hfb_meas]
    exact (ofReal_integral_eq_lintegral_ofReal (hint_ex b hb)
      (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  have hmap_rhs : (∫⁻ w, ENNReal.ofReal (w ^ (2 : ℝ)) ∂(ProbabilityTheory.expMeasure 1)) =
      ENNReal.ofReal (∫ w, w ^ 2 ∂(ProbabilityTheory.expMeasure 1)) := by
    simp_rw [Real.rpow_two]
    exact (ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  rw [hmap_lhs, hmap_rhs, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hl_eq
  have heq_real : ∫ w, (fb w) ^ 2 ∂(ProbabilityTheory.expMeasure 1) =
      Real.exp (-b) * ∫ w, w ^ 2 ∂(ProbabilityTheory.expMeasure 1) := by
    have h1 := congrArg ENNReal.toReal hl_eq
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
      ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le
        (integral_nonneg fun _ ↦ sq_nonneg _))] at h1
  dsimp [fb, B] at heq_real ⊢; nlinarith [Real.exp_pos (-b)]

private lemma repeater_upper_excess_sq_le {n : ℕ} (hn1 : 1 ≤ n) {ε₀ h p δ B : ℝ}
    (hε_Icc : ε₀ ∈ Icc (0 : ℝ) 1) (hh0 : 0 < h) (hh1 : h ≤ 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hδ : 0 < δ)
    (hB_int : ∀ b : ℝ, 0 ≤ b →
      Integrable (fun w : ℝ ↦ (max (w - b) 0) ^ 2) (ProbabilityTheory.expMeasure 1))
    (hB_bd : ∀ b : ℝ, 0 ≤ b →
      ∫ w, (max (w - b) 0) ^ 2 ∂(ProbabilityTheory.expMeasure 1) ≤ B * Real.exp (-b))
    (hB_pos : 0 < B) :
    let P := graphMeasure (repeaterMarkMeasure ε₀) (ProbabilityTheory.expMeasure 1)
      (fun _ : Edge n ↦ p)
    Integrable (fun ω ↦
      (max (mastCost (repeaterCostFactor h) ω - (1 + δ) * (n : ℝ) * Real.log n) 0) ^ 2) P ∧
    ∫ ω, (max (mastCost (repeaterCostFactor h) ω - (1 + δ) * (n : ℝ) * Real.log n) 0) ^ 2 ∂P ≤
      B * (n : ℝ) ^ (2 - δ) := by
  classical
  intro P
  have := isProbabilityMeasure_repeaterMarkMeasure hε_Icc
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have hpE : ∀ _ : Edge n, p ∈ Icc (0 : ℝ) 1 := fun _ ↦ hp
  have := isProbabilityMeasure_graphMeasure (repeaterMarkMeasure ε₀)
    (ProbabilityTheory.expMeasure 1) hpE
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  let a : ℝ := (1 + δ) * Real.log n
  have ha_nn : 0 ≤ a := by dsimp [a]; positivity
  let g_a : ℝ → ℝ := fun w ↦ (max (w - a) 0) ^ 2
  have hg_meas : Measurable g_a := (((measurable_id.sub_const a).max measurable_const).pow_const 2)
  let term : Fin n → Fin n → GraphConfig n ℝ → ℝ := fun v u ω ↦
    if hvu : v = u then 0 else g_a (edgeWeight ω (mkEdge v u hvu))
  have hterm_int : ∀ v u : Fin n, Integrable (term v u) P := fun v u ↦ by
    dsimp only [term]; split_ifs with hvu
    · exact integrable_const 0
    · have hlaw := hasLaw_edgeWeight (repeaterMarkMeasure ε₀) (ProbabilityTheory.expMeasure 1)
        hpE (mkEdge v u hvu)
      exact (integrable_map_measure hg_meas.aestronglyMeasurable
        (measurable_edgeWeight _).aemeasurable).mp (hlaw.map_eq.symm ▸ hB_int a ha_nn)
  have hterm_bd : ∀ v u : Fin n, ∫ ω, term v u ω ∂P ≤ B * Real.exp (-a) := fun v u ↦ by
    dsimp only [term]; split_ifs with hvu
    · rw [integral_const]; simp [mul_nonneg hB_pos.le (Real.exp_pos _).le]
    · exact le_of_eq_of_le
        ((hasLaw_edgeWeight (repeaterMarkMeasure ε₀) (ProbabilityTheory.expMeasure 1)
          hpE (mkEdge v u hvu)).integral_comp hg_meas.aestronglyMeasurable) (hB_bd a ha_nn)
  let dom : GraphConfig n ℝ → ℝ := fun ω ↦ (n : ℝ) * ∑ v : Fin n, ∑ u : Fin n, term v u ω
  have hdom_int : Integrable dom P :=
    (integrable_finsetSum Finset.univ fun v _ ↦
      integrable_finsetSum Finset.univ fun u _ ↦ hterm_int v u).const_mul (n : ℝ)
  have hae_le : ∀ᵐ ω ∂P,
      (max (mastCost (repeaterCostFactor h) ω - (1 + δ) * (n : ℝ) * Real.log n) 0) ^ 2 ≤
        dom ω := by
    filter_upwards [ae_edgeWeight_nonneg _ (expMeasure_Iic_zero_eq_zero zero_lt_one) hpE] with ω hW0
    have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
    let r := repeaterCostFactor h
    let pairW : Fin n → Fin n → ℝ := fun v u ↦
      if hvu : v = u then 0 else edgeWeight ω (mkEdge v u hvu)
    let Mv : Fin n → ℝ := fun v ↦ Finset.univ.sup' ⟨v, Finset.mem_univ v⟩ (pairW v)
    have hmast_le : mastCost r ω ≤ ∑ v : Fin n, Mv v := by
      rw [mastCost_def]
      obtain ⟨C, T, _, _, hT, hsum⟩ := mem_largestCompTreeCosts_iff.mp
        (maxSpanningTreeCost_mem_largestCompTreeCosts (randomGraph ω) (edgeCostFn r ω))
      have : Fintype C.supp := Fintype.ofFinite C.supp
      rw [hsum, ← edgeCost_def]
      refine (tree_edgeCost_le_sum_vertexMax T hT
        (fun e ↦ edgeCostFn_nonneg (fun x y ↦ (repeaterCostFactor_pos hh0 x y).le) hW0 _)).trans ?_
      have hbij : ∑ v ∈ Finset.univ.filter (· ∈ (C.supp : Set (Fin n))), Mv v =
          ∑ v : C.supp, Mv v.1 :=
        (Finset.sum_bij (fun (v : C.supp) _ ↦ v.1)
          (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)).symm
      refine (le_of_le_of_eq (Finset.sum_le_sum fun v _ ↦ Finset.sup'_le _ _ fun u _ ↦ ?_)
        hbij.symm).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun v _ _ ↦ (by simp [pairW] : 0 ≤ pairW v v).trans
            (Finset.le_sup' (pairW v) (Finset.mem_univ v)))
      have hcost_le : edgeCostFn r ω s(v.1, u.1) ≤ pairW v.1 u.1 := by
        by_cases hvu : v.1 = u.1
        · simp [pairW, hvu]
        · rw [edgeCostFn_mk (repeaterCostFactor_symm h) ω hvu]
          simp only [pairW, hvu, ↓reduceDIte]
          exact (mul_le_mul_of_nonneg_right (repeaterCostFactor_le_one hh1 _ _)
            (hW0 _)).trans_eq (one_mul _)
      exact hcost_le.trans (Finset.le_sup' (pairW v.1) (Finset.mem_univ u.1))
    have hex_le : max (mastCost r ω - (1 + δ) * (n : ℝ) * Real.log n) 0 ≤
        ∑ v : Fin n, max (Mv v - a) 0 := by
      have h1 : mastCost r ω - (1 + δ) * (n : ℝ) * Real.log n ≤ ∑ v : Fin n, (Mv v - a) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; dsimp [a]; linarith
      exact max_le (h1.trans (Finset.sum_le_sum fun v _ ↦ le_max_left _ _))
        (Finset.sum_nonneg fun v _ ↦ le_max_right _ _)
    have hcs : (∑ v : Fin n, max (Mv v - a) 0) ^ 2 ≤
        (n : ℝ) * ∑ v : Fin n, (max (Mv v - a) 0) ^ 2 := by
      have h0 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (max (Mv i - a) 0 - max (Mv j - a) 0) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hmid : (∑ i : Fin n, ∑ j : Fin n, 2 * max (Mv i - a) 0 * max (Mv j - a) 0) =
          2 * (∑ i : Fin n, max (Mv i - a) 0) ^ 2 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hmid, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at h0; linarith
    have hMv_sq : ∀ v : Fin n, (max (Mv v - a) 0) ^ 2 ≤ ∑ u : Fin n, term v u ω := fun v ↦ by
      obtain ⟨u₀, _, hu₀_eq⟩ := Finset.exists_mem_eq_sup' ⟨v, Finset.mem_univ v⟩ (pairW v)
      have heq_u₀ : (max (Mv v - a) 0) ^ 2 = term v u₀ ω := by
        dsimp [Mv]; rw [hu₀_eq]; dsimp [pairW, term, g_a]
        split_ifs with hvu
        · rw [zero_sub, max_eq_right (neg_nonpos.mpr ha_nn), sq]; ring
        · rfl
      rw [heq_u₀]
      exact Finset.single_le_sum (f := fun u ↦ term v u ω)
        (fun u _ ↦ by dsimp only [term, g_a]; split_ifs <;> positivity) (Finset.mem_univ u₀)
    exact (pow_le_pow_left₀ (le_max_right _ _) hex_le 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ hMv_sq v) hn_pos.le))
  have hf_meas : Measurable (fun ω : GraphConfig n ℝ ↦
      (max (mastCost (repeaterCostFactor h) ω - (1 + δ) * (n : ℝ) * Real.log n) 0) ^ 2) :=
    (((measurable_mastCost (n := n) (measurable_uncurry_repeaterCostFactor h)).sub_const _).max
      measurable_const).pow_const 2
  have hf_int := hdom_int.mono' hf_meas.aestronglyMeasurable
    (hae_le.mono fun _ hle ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle)
  refine ⟨hf_int, (integral_mono_ae hf_int hdom_int hae_le).trans ?_⟩
  dsimp [dom]; rw [integral_const_mul, integral_finsetSum Finset.univ fun v _ ↦
    integrable_finsetSum Finset.univ fun u _ ↦ hterm_int v u]
  have hsum_le : (∑ v : Fin n, ∫ ω, ∑ u : Fin n, term v u ω ∂P) ≤
      (n : ℝ) * ((n : ℝ) * (B * Real.exp (-a))) := by
    refine (Finset.sum_le_sum fun v _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    rw [integral_finsetSum Finset.univ fun u _ ↦ hterm_int v u]
    exact (Finset.sum_le_sum fun u _ ↦ hterm_bd v u).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  refine (mul_le_mul_of_nonneg_left hsum_le hn_pos.le).trans_eq ?_
  have hexp_a : Real.exp (-a) = (n : ℝ) ^ (-(1 + δ)) := by
    dsimp [a]; rw [show -((1 + δ) * Real.log n) = Real.log n * (-(1 + δ)) by ring,
      ← Real.rpow_def_of_pos hn_pos]
  rw [hexp_a]
  have hn3 : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) * (n : ℝ) * (n : ℝ) := by norm_cast; ring
  have hrpow : (n : ℝ) * ((n : ℝ) * ((n : ℝ) * (B * (n : ℝ) ^ (-(1 + δ))))) =
      B * ((n : ℝ) ^ (3 : ℝ) * (n : ℝ) ^ (-(1 + δ))) := by rw [hn3]; ring
  rw [hrpow, ← Real.rpow_add hn_pos]; congr 2; ring

private lemma star_extension_maxSpanningTreeCost_ge {n : ℕ} {G : SimpleGraph (Fin n)}
    {V₀ : Finset (Fin n)} {τ : ℝ} (hV₀ : 1 ≤ V₀.card)
    (hG₀ : (G.induce (V₀ : Set (Fin n))).Connected) {c : Sym2 (Fin n) → ℝ}
    (hc : ∀ e, 0 ≤ c e) (hattach : ∀ u, u ∉ V₀ → ∃ w ∈ V₀, G.Adj u w ∧ τ ≤ c s(u, w)) :
    G.Connected ∧ ((n - V₀.card : ℕ) : ℝ) * τ ≤ maxSpanningTreeCost G c := by
  classical
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hV₀
  have : Nonempty (Fin n) := ⟨v₀⟩
  let wFn : ∀ u : Fin n, u ∉ V₀ → Fin n := fun u hu ↦ (hattach u hu).choose
  have hw_mem : ∀ u (hu : u ∉ V₀), wFn u hu ∈ V₀ := fun u hu ↦ (hattach u hu).choose_spec.1
  have hw_adj : ∀ u (hu : u ∉ V₀), G.Adj u (wFn u hu) := fun u hu ↦ (hattach u hu).choose_spec.2.1
  have hw_cost : ∀ u (hu : u ∉ V₀), τ ≤ c s(u, wFn u hu) :=
    fun u hu ↦ (hattach u hu).choose_spec.2.2
  have hG_conn : G.Connected := ⟨fun x y ↦ by
    have hr : ∀ z : Fin n, G.Reachable v₀ z := fun z ↦
      if hz : z ∈ V₀ then
        (hG₀.preconnected ⟨v₀, hv₀⟩ ⟨z, hz⟩).map ⟨Subtype.val, fun hab ↦ hab⟩
      else
        ((hG₀.preconnected ⟨v₀, hv₀⟩ ⟨wFn z hz, hw_mem z hz⟩).map
          ⟨Subtype.val, fun hab ↦ hab⟩).trans (hw_adj z hz).symm.reachable
    exact (hr x).symm.trans (hr y)⟩
  let emb₁ : {u : Fin n // u ∈ Finset.univ \ V₀} ↪ Sym2 (Fin n) :=
    ⟨fun u ↦ s(u.1, wFn u.1 (Finset.mem_sdiff.mp u.2).2), fun u₁ u₂ heq ↦ by
      have hu₁ : u₁.1 ∉ V₀ := (Finset.mem_sdiff.mp u₁.2).2
      have hu₂ : u₂.1 ∉ V₀ := (Finset.mem_sdiff.mp u₂.2).2
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Subtype.ext h1
      · exact absurd (h1 ▸ hw_mem u₂.1 hu₂) hu₁⟩
  let E₁ : Finset (Sym2 (Fin n)) := (Finset.univ \ V₀).attach.map emb₁
  let F : SimpleGraph (Fin n) := fromEdgeSet (E₁ : Set (Sym2 (Fin n)))
  have hFG : F ≤ G := by
    rw [fromEdgeSet_le]; intro e ⟨he₁, _⟩
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₁)
    exact (G.mem_edgeSet).mpr (hw_adj u.1 (Finset.mem_sdiff.mp u.2).2)
  have hsub_nb : ∀ u : Fin n, u ∉ V₀ → (F.neighborSet u).Subsingleton := by
    intro u hu w₁ hw₁ w₂ hw₂
    rw [mem_neighborSet, fromEdgeSet_adj, Finset.mem_coe] at hw₁ hw₂
    obtain ⟨x₁, _, hx₁⟩ := Finset.mem_map.mp hw₁.1
    obtain ⟨x₂, _, hx₂⟩ := Finset.mem_map.mp hw₂.1
    have h₁ : w₁ = wFn u hu := by
      rcases Sym2.eq_iff.mp hx₁ with ⟨h1, h2⟩ | ⟨_, h2⟩
      · subst h1; exact h2.symm
      · exact absurd (h2 ▸ hw_mem x₁.1 (Finset.mem_sdiff.mp x₁.2).2) hu
    have h₂ : w₂ = wFn u hu := by
      rcases Sym2.eq_iff.mp hx₂ with ⟨h1, h2⟩ | ⟨_, h2⟩
      · subst h1; exact h2.symm
      · exact absurd (h2 ▸ hw_mem x₂.1 (Finset.mem_sdiff.mp x₂.2).2) hu
    exact h₁.trans h₂.symm
  have hF_acyc : F.IsAcyclic := by
    intro x p hp
    have hadj₁ : F.Adj x p.snd := p.adj_snd hp.not_nil
    have hmem₁ : s(x, p.snd) ∈ E₁ :=
      Finset.mem_coe.mp ((SimpleGraph.fromEdgeSet_adj (s := (E₁ : Set (Sym2 (Fin n))))).mp hadj₁).1
    obtain ⟨u, _, hu_eq⟩ := Finset.mem_map.mp hmem₁
    have hu_not : u.1 ∉ V₀ := (Finset.mem_sdiff.mp u.2).2
    rcases Sym2.eq_iff.mp hu_eq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hp.snd_ne_penultimate
        (hsub_nb x (h1 ▸ hu_not) hadj₁ (p.adj_penultimate hp.not_nil).symm)
    · have hy_not : p.snd ∉ V₀ := h1 ▸ hu_not
      cases p with
      | nil => exact hp.not_nil Walk.Nil.nil
      | @cons _ y _ hxy q₁ =>
        cases q₁ with
        | nil => exact (F.ne_of_adj hxy) rfl
        | @cons _ z _ hyz q₂ =>
          have hxz : x = z := hsub_nb y hy_not hxy.symm hyz
          subst hxz; exact (List.nodup_cons.mp hp.edges_nodup).1 (by simp [Sym2.eq_swap])
  obtain ⟨T, hFT, hTG, hT⟩ := hG_conn.exists_isTree_le_of_le_of_isAcyclic hFG hF_acyc
  have hE₁_T : E₁ ⊆ T.edgeFinset := by
    intro e he₁; obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp he₁
    have hnot_diag : ¬ (emb₁ u).IsDiag := by
      change ¬ s(u.1, wFn u.1 (Finset.mem_sdiff.mp u.2).2).IsDiag
      rw [Sym2.mk_isDiag_iff]
      exact fun h ↦ (Finset.mem_sdiff.mp u.2).2 (h ▸ hw_mem u.1 (Finset.mem_sdiff.mp u.2).2)
    have heF : emb₁ u ∈ F.edgeSet := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]; exact ⟨Finset.mem_coe.mpr he₁, hnot_diag⟩
    exact mem_edgeFinset.mpr (hFT heF)
  have hsdiff_card : (Finset.univ \ V₀).card = n - V₀.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ V₀), Finset.card_univ, Fintype.card_fin]
  refine ⟨hG_conn, ?_⟩
  calc ((n - V₀.card : ℕ) : ℝ) * τ
      ≤ ∑ e ∈ E₁, c e := by
        rw [Finset.sum_map]
        refine (Finset.sum_le_sum fun u _ ↦ hw_cost u.1 (Finset.mem_sdiff.mp u.2).2).trans' ?_
        simp [hsdiff_card, nsmul_eq_mul]
    _ ≤ edgeCost T c := by
        rw [edgeCost_def]; exact Finset.sum_le_sum_of_subset_of_nonneg hE₁_T fun _ _ _ ↦ hc _
    _ ≤ maxSpanningTreeCost G c := edgeCost_le_maxSpanningTreeCost_of_isTree hG_conn hTG hT c

private lemma prob_no_repeater_link_le {n : ℕ} {ε₀ p τ k : ℝ}
    (hε_Icc : ε₀ ∈ Icc (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1) (hτ : 0 ≤ τ)
    (V₀ : Finset (Fin n)) {u : Fin n} (hu : u ∉ V₀) :
    let P := graphMeasure (repeaterMarkMeasure ε₀) (ProbabilityTheory.expMeasure 1)
      (fun _ : Edge n ↦ p)
    P.real {ω | k ≤ ((V₀.filter fun v ↦ vertexMark ω v = 0).card : ℝ) ∧
      ∀ w : V₀, vertexMark ω w.1 = 0 →
        ¬ (edgeState ω (mkEdge u w.1 (fun h ↦ hu (h ▸ w.2))) = true ∧
          τ < edgeWeight ω (mkEdge u w.1 (fun h ↦ hu (h ▸ w.2))))} ≤
      Real.exp (-(k * (p * Real.exp (-τ)))) := by
  classical
  intro P
  let μX := repeaterMarkMeasure ε₀
  let μW := ProbabilityTheory.expMeasure 1
  have := isProbabilityMeasure_repeaterMarkMeasure hε_Icc
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have hpE : ∀ _ : Edge n, p ∈ Icc (0 : ℝ) 1 := fun _ ↦ Ioo_subset_Icc_self hp
  have := isProbabilityMeasure_bernoulliBoolMeasure (Ioo_subset_Icc_self hp)
  have := isProbabilityMeasure_graphMeasure μX μW hpE
  let νE : Measure (Bool × ℝ) := (bernoulliBoolMeasure p).prod μW
  let πX : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μX
  let πB : Measure (Edge n → Bool) := Measure.pi fun _ : Edge n ↦ bernoulliBoolMeasure p
  let πW : Measure (Edge n → ℝ) := Measure.pi fun _ : Edge n ↦ μW
  let πE : Measure (Edge n → Bool × ℝ) := Measure.pi fun _ : Edge n ↦ νE
  let η := MeasurableEquiv.arrowProdEquivProdArrow Bool ℝ (Edge n)
  let g : (Edge n → Bool) × ((Fin n → ℝ) × (Edge n → ℝ)) → (Fin n → ℝ) × (Edge n → Bool × ℝ) :=
    (Prod.map id η.symm) ∘ MeasurableEquiv.prodAssoc ∘
      (Prod.map Prod.swap id) ∘ MeasurableEquiv.prodAssoc.symm
  have hmp_g : MeasurePreserving g (πB.prod (πX.prod πW)) (πX.prod πE) :=
    ((MeasurePreserving.id πX).prod (measurePreserving_arrowProdEquivProdArrow Bool ℝ (Edge n)
      (fun _ ↦ bernoulliBoolMeasure p) (fun _ ↦ μW)).symm).comp <|
      (measurePreserving_prodAssoc πX πB πW).comp <|
        (Measure.measurePreserving_swap.prod (MeasurePreserving.id πW)).comp
          (measurePreserving_prodAssoc πB πX πW).symm
  let f : GraphConfig n ℝ → (Fin n → ℝ) × (Edge n → Bool × ℝ) :=
    fun ω ↦ (vertexMark ω, fun e ↦ (edgeState ω e, edgeWeight ω e))
  have hf_eq : f = g ∘ splitConfig n ℝ := rfl
  have hmp_f : MeasurePreserving f P (πX.prod πE) :=
    hf_eq ▸ hmp_g.comp (measurePreserving_splitConfig μX μW hpE)
  let goodPair : Set (Bool × ℝ) := {true} ×ˢ Ioi τ
  let B₀ : Set ((Fin n → ℝ) × (Edge n → Bool × ℝ)) :=
    {xbw | k ≤ ((V₀.filter fun v ↦ xbw.1 v = 0).card : ℝ) ∧
      ∀ w : V₀, xbw.1 w.1 = 0 →
        xbw.2 (mkEdge u w.1 (fun h ↦ hu (h ▸ w.2))) ∉ goodPair}
  have hB₀_meas : MeasurableSet B₀ := by
    have hm_c : Measurable (fun xbw : (Fin n → ℝ) × (Edge n → Bool × ℝ) ↦
        ((V₀.filter fun v ↦ xbw.1 v = 0).card : ℝ)) := by
      have heq : (fun xbw : (Fin n → ℝ) × (Edge n → Bool × ℝ) ↦
          ((V₀.filter fun v ↦ xbw.1 v = 0).card : ℝ)) =
          fun xbw ↦ ∑ v ∈ V₀, if xbw.1 v = 0 then (1 : ℝ) else 0 := by
        ext xbw; rw [Finset.sum_boole]
      rw [heq]; exact Finset.measurable_sum V₀ fun v _ ↦
        Measurable.ite ((measurableSet_singleton 0).preimage ((measurable_pi_apply v).comp
          measurable_fst)) measurable_const measurable_const
    have heq2 : {xbw : (Fin n → ℝ) × (Edge n → Bool × ℝ) |
        ∀ w : V₀, xbw.1 w.1 = 0 →
          xbw.2 (mkEdge u w.1 (fun h ↦ hu (h ▸ w.2))) ∉ goodPair} =
        ⋂ w : V₀, ({xbw | xbw.1 w.1 = 0}ᶜ ∪
          {xbw | xbw.2 (mkEdge u w.1 (fun h ↦ hu (h ▸ w.2))) ∈ goodPair}ᶜ) := by
      ext xbw; simp [imp_iff_not_or]
    change MeasurableSet
      ({xbw : (Fin n → ℝ) × (Edge n → Bool × ℝ) |
          k ≤ ((V₀.filter fun v ↦ xbw.1 v = 0).card : ℝ)} ∩
        {xbw : (Fin n → ℝ) × (Edge n → Bool × ℝ) |
          ∀ w : V₀, xbw.1 w.1 = 0 →
            xbw.2 (mkEdge u w.1 (fun h ↦ hu (h ▸ w.2))) ∉ goodPair})
    refine (measurableSet_le measurable_const hm_c).inter ?_
    rw [heq2]; exact MeasurableSet.iInter fun w ↦
      (((measurableSet_singleton 0).preimage ((measurable_pi_apply w.1).comp
        measurable_fst)).compl).union
        ((((measurableSet_singleton true).prod measurableSet_Ioi).preimage
          ((measurable_pi_apply _).comp measurable_snd)).compl)
  have h1_ge : 0 ≤ 1 - p * Real.exp (-τ) := by
    have : p * Real.exp (-τ) ≤ 1 * 1 := mul_le_mul hp.2.le
      (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_pos _).le zero_le_one
    linarith
  have hν_compl : νE goodPairᶜ = ENNReal.ofReal (1 - p * Real.exp (-τ)) := by
    have hc_τ := ccdf_expMeasure_one hτ; rw [ccdf_def, measureReal_def] at hc_τ
    have hν_good : νE goodPair = ENNReal.ofReal (p * Real.exp (-τ)) := by
      dsimp [νE, goodPair]; rw [Measure.prod_prod, bernoulliBoolMeasure_singleton_true,
        ← ENNReal.ofReal_toReal (measure_ne_top μW (Ioi τ)), hc_τ, ← ENNReal.ofReal_mul hp.1.le]
    rw [prob_compl_eq_one_sub ((measurableSet_singleton true).prod measurableSet_Ioi), hν_good,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (mul_nonneg hp.1.le (Real.exp_pos _).le)]
  have hslice : ∀ x : Fin n → ℝ,
      πE (Prod.mk x ⁻¹' B₀) ≤ ENNReal.ofReal (Real.exp (-(k * (p * Real.exp (-τ))))) := fun x ↦ by
    let Rx : Finset (Fin n) := V₀.filter (fun v ↦ x v = 0)
    by_cases hRx : k ≤ (Rx.card : ℝ)
    · let emb_e : {w : Fin n // w ∈ Rx} ↪ Edge n :=
        ⟨fun w ↦ mkEdge u w.1 (fun h ↦ hu (h ▸ (Finset.mem_filter.mp w.2).1)),
          fun w₁ w₂ heq ↦ by
            have huw₂ : u ≠ w₂.1 := fun h ↦ hu (h ▸ (Finset.mem_filter.mp w₂.2).1)
            rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Subtype.ext h2
            · exact absurd h1 huw₂⟩
      let F : Finset (Edge n) := Rx.attach.map emb_e
      have hsub : Prod.mk x ⁻¹' B₀ ⊆
          Set.univ.pi (fun e : Edge n ↦ if e ∈ F then goodPairᶜ else Set.univ) := by
        intro bw hbw e _; dsimp only; split_ifs with heF
        · obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp heF
          exact hbw.2 ⟨w.1, (Finset.mem_filter.mp w.2).1⟩ (Finset.mem_filter.mp w.2).2
        · trivial
      have hprod_eq : πE (Set.univ.pi fun e : Edge n ↦ if e ∈ F then goodPairᶜ else Set.univ) =
          ENNReal.ofReal ((1 - p * Real.exp (-τ)) ^ F.card) := by
        rw [Measure.pi_pi]
        have hterm : ∀ e : Edge n, νE (if e ∈ F then goodPairᶜ else Set.univ) =
            if e ∈ F then ENNReal.ofReal (1 - p * Real.exp (-τ)) else 1 := fun e ↦ by
          split_ifs <;> simp [hν_compl]
        simp_rw [hterm, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
        exact (ENNReal.ofReal_pow h1_ge F.card).symm
      refine (measure_mono hsub).trans (hprod_eq.trans_le (ENNReal.ofReal_le_ofReal ?_))
      have h1 : 1 - p * Real.exp (-τ) ≤ Real.exp (-(p * Real.exp (-τ))) := by
        linarith [Real.add_one_le_exp (-(p * Real.exp (-τ)))]
      have hF_ge : k ≤ (F.card : ℝ) := by simpa [F] using hRx
      have hpow : (1 - p * Real.exp (-τ)) ^ F.card ≤
          Real.exp (-(F.card : ℝ) * (p * Real.exp (-τ))) :=
        (pow_le_pow_left₀ h1_ge h1 F.card).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
      exact hpow.trans (Real.exp_le_exp.mpr (by
        linarith [mul_le_mul_of_nonneg_right hF_ge (mul_nonneg hp.1.le (Real.exp_pos (-τ)).le)]))
    · have hempty : Prod.mk x ⁻¹' B₀ = ∅ := by
        ext bw; simp only [mem_preimage, B₀, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun hbw ↦ hRx hbw.1
      simp [hempty]
  have hP_le : P (f ⁻¹' B₀) ≤ ENNReal.ofReal (Real.exp (-(k * (p * Real.exp (-τ))))) := by
    rw [hmp_f.measure_preimage hB₀_meas.nullMeasurableSet, Measure.prod_apply hB₀_meas]
    exact (lintegral_mono hslice).trans_eq (by simp)
  change P.real (f ⁻¹' B₀) ≤ _
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_le).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)

private lemma repeater_dense_lower_tail_le {ε₀ δ : ℝ} (hε0 : 0 < ε₀) (hε1 : ε₀ < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    ∀ᶠ n : ℕ in atTop, ∀ {h p : ℝ}, 0 < h → δ ^ 2 < p → p < 1 →
      (graphMeasure (repeaterMarkMeasure ε₀) (ProbabilityTheory.expMeasure 1)
        (fun _ : Edge n ↦ p)).real
        {ω | mastCost (repeaterCostFactor h) ω < (1 - δ) * (n : ℝ) * Real.log n} ≤ δ ^ 2 := by
  classical
  have hε_Icc : ε₀ ∈ Icc (0 : ℝ) 1 := ⟨hε0.le, hε1.le⟩
  have := isProbabilityMeasure_repeaterMarkMeasure hε_Icc
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  obtain ⟨M_c, hMc_pos, N_c, hind_conn⟩ := prob_induce_connected_const
  have hlim_b1 : Tendsto (fun n : ℕ ↦ Real.exp (-(δ ^ 3 / 32) * (n : ℝ))) atTop (nhds 0) :=
    (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      (Filter.Tendsto.const_mul_atTop (show (0 : ℝ) < δ ^ 3 / 32 by positivity)
        tendsto_natCast_atTop_atTop))).congr fun n ↦ by dsimp; ring_nf
  have hlim_b2 : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(ε₀ * δ / 64) * (n : ℝ)))
      atTop (nhds 0) := by
    have h0 := (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      (Filter.Tendsto.const_mul_atTop (show (0 : ℝ) < ε₀ * δ / 64 by positivity)
        tendsto_natCast_atTop_atTop))).const_mul 2
    rw [mul_zero] at h0; exact h0.congr fun n ↦ by dsimp; ring_nf
  have hlim_b3 : Tendsto (fun n : ℕ ↦
      (n : ℝ) * Real.exp (-(ε₀ * δ ^ 3 / 8) * (n : ℝ) ^ (δ / 2))) atTop (nhds 0) :=
    tendsto_nat_mul_exp_neg_rpow (by positivity) (by positivity)
  have hev_log : ∀ᶠ n : ℕ in atTop, (4 * M_c / δ ^ 3) * Real.log n ≤ (n : ℝ) := by
    simpa using eventually_log_div_rpow_le zero_lt_one
      (div_pos (mul_pos (by norm_num) hMc_pos) (pow_pos hδ0 3))
  have hδ_pos3 : 0 < δ ^ 2 / 3 := by positivity
  let c_max : ℝ := max (4 * (N_c : ℝ) / δ) (8 / δ)
  let N_min : ℕ := Nat.ceil c_max
  filter_upwards [eventually_ge_atTop (N_min + 4), hev_log,
      hlim_b1.eventually (gt_mem_nhds hδ_pos3), hlim_b2.eventually (gt_mem_nhds hδ_pos3),
      hlim_b3.eventually (gt_mem_nhds hδ_pos3)] with n hn_big hlog_le hb1_lt hb2_lt hb3_lt
      h p hh0 hp_gt hp1
  have hp_Ioo : p ∈ Ioo (0 : ℝ) 1 := ⟨(sq_pos_of_pos hδ0).trans hp_gt, hp1⟩
  have hpE : ∀ _ : Edge n, p ∈ Icc (0 : ℝ) 1 := fun _ ↦ Ioo_subset_Icc_self hp_Ioo
  let μX := repeaterMarkMeasure ε₀
  let μW := ProbabilityTheory.expMeasure 1
  have := isProbabilityMeasure_graphMeasure μX μW hpE
  let P := graphMeasure μX μW (fun _ : Edge n ↦ p)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_ge_max : c_max ≤ (n : ℝ) :=
    (Nat.le_ceil c_max).trans (by exact_mod_cast (by omega : N_min ≤ n))
  have hn_8δ : 8 / δ ≤ (n : ℝ) := (le_max_right _ _).trans hn_ge_max
  have hn_Nc : 4 * (N_c : ℝ) / δ ≤ (n : ℝ) := (le_max_left _ _).trans hn_ge_max
  let m : ℕ := Nat.floor ((δ / 2) * (n : ℝ))
  have hm_ub : (m : ℝ) ≤ (δ / 2) * (n : ℝ) := Nat.floor_le (by positivity)
  have hm_lb : (δ / 4) * (n : ℝ) ≤ (m : ℝ) := by
    have := (div_le_iff₀ hδ0).mp hn_8δ; linarith [Nat.lt_floor_add_one ((δ / 2) * (n : ℝ))]
  have hm_ge_Nc : N_c ≤ m := by
    have : (N_c : ℝ) ≤ (m : ℝ) := by have := (div_le_iff₀ hδ0).mp hn_Nc; linarith [hm_lb]
    exact_mod_cast this
  have hm_lt_n : m < n := by exact_mod_cast (hm_ub.trans_lt (by nlinarith) : (m : ℝ) < n)
  have hm_ge2 : 2 ≤ m := by
    have : (2 : ℝ) ≤ (m : ℝ) := by have := (div_le_iff₀ hδ0).mp hn_8δ; linarith [hm_lb]
    exact_mod_cast this
  let V₀ : Finset (Fin n) := Finset.univ.filter (fun v : Fin n ↦ v.val < m)
  have hV₀_card : V₀.card = m := by
    rw [← Fintype.card_fin m, ← Finset.card_univ]
    exact Finset.card_bij (fun (v : Fin n) hv ↦ (⟨v.val, (Finset.mem_filter.mp hv).2⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (congrArg (fun z : Fin m ↦ z.val) h))
      (fun (j : Fin m) _ ↦ ⟨⟨j.val, j.isLt.trans hm_lt_n⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
  let Bad₁ : Set (GraphConfig n ℝ) := {ω | ¬ ((randomGraph ω).induce (V₀ : Set (Fin n))).Connected}
  have hBad₁_le : P.real Bad₁ ≤ δ ^ 2 / 3 := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hp_mc : M_c * Real.log V₀.card / V₀.card ≤ p := by
      rw [hV₀_card]
      have hlog_mn := Real.log_le_log hm_pos (by exact_mod_cast hm_lt_n.le : (m : ℝ) ≤ n)
      have h2 := (div_le_iff₀ (pow_pos hδ0 3)).mp
        (by linarith [hlog_le, show (4 * M_c / δ ^ 3) * Real.log n =
          (4 * M_c * Real.log n) / δ ^ 3 by ring] : (4 * M_c * Real.log n) / δ ^ 3 ≤ (n : ℝ))
      have h3 := mul_le_mul_of_nonneg_left hlog_mn hMc_pos.le
      have h4 := mul_le_mul_of_nonneg_right hm_lb (sq_nonneg δ)
      exact ((div_le_iff₀ hm_pos).mpr (by nlinarith)).trans hp_gt.le
    have hc := hind_conn V₀ (by omega) hp_Ioo hp_mc μX μW
    have hmeas := measurableSet_randomGraph_pred (S := ℝ)
      (fun G : SimpleGraph (Fin n) ↦ (G.induce (V₀ : Set (Fin n))).Connected)
    have hsum := measureReal_add_measureReal_compl hmeas (μ := P)
    rw [probReal_univ] at hsum
    change P.real {ω | ((randomGraph ω).induce (V₀ : Set (Fin n))).Connected} + P.real Bad₁ = 1
      at hsum
    have hexp_le : Real.exp (-(V₀.card : ℝ) * p / 8) ≤ Real.exp (-(δ ^ 3 / 32) * (n : ℝ)) := by
      rw [hV₀_card]; refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul hm_lb hp_gt.le (sq_nonneg δ) (by positivity); nlinarith
    dsimp [P] at hc hsum ⊢; linarith
  let R₀ : GraphConfig n ℝ → Finset (Fin n) := fun ω ↦ V₀.filter (fun v ↦ vertexMark ω v = 0)
  let Bad₂ : Set (GraphConfig n ℝ) := {ω | ((R₀ ω).card : ℝ) < (ε₀ / 2) * (m : ℝ)}
  have hBad₂_le : P.real Bad₂ ≤ δ ^ 2 / 3 := by
    let ind : V₀ → GraphConfig n ℝ → ℝ := fun v ω ↦ if vertexMark ω v.1 = 0 then 1 else 0
    have hind_indep : iIndepFun ind P :=
      ((iIndepFun_vertexMark μX μW hpE).precomp Subtype.val_injective).comp
        (fun _ x ↦ if x = 0 then (1 : ℝ) else 0)
        (fun _ ↦ Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const)
    have hind_meas : ∀ v : V₀, AEMeasurable (ind v) P := fun v ↦
      (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const |>.comp
        (measurable_vertexMark v.1)).aemeasurable
    have hind_01 : ∀ v : V₀, ∀ᵐ ω ∂P, ind v ω ∈ Icc (0 : ℝ) 1 :=
      fun _ ↦ ae_of_all _ fun _ ↦ by dsimp [ind]; split_ifs <;> norm_num
    have hmean_v : ∀ v : V₀, ∫ ω, ind v ω ∂P = ε₀ := fun v ↦ by
      have hm_f : Measurable (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) :=
        Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
      change ∫ ω, ((fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) ∘
        (fun ω : GraphConfig n ℝ ↦ vertexMark ω v.1)) ω ∂P = ε₀
      rw [(hasLaw_vertexMark μX μW hpE v.1).integral_comp hm_f.aestronglyMeasurable,
        integral_repeaterMarkMeasure hε_Icc]; simp
    have hmean_sum : ∫ ω, ∑ v : V₀, ind v ω ∂P = ε₀ * (m : ℝ) := by
      rw [integral_finsetSum Finset.univ fun v _ ↦
        Integrable.of_mem_Icc 0 1 (hind_meas v) (hind_01 v)]
      simp [hmean_v, hV₀_card, mul_comm]
    have hsum_card : ∀ ω, (∑ v : V₀, ind v ω) = ((R₀ ω).card : ℝ) := fun ω ↦ by
      change (∑ v ∈ V₀.attach, if vertexMark ω v.1 = 0 then (1 : ℝ) else 0) = _
      rw [Finset.sum_attach V₀ fun v ↦ if vertexMark ω v = 0 then (1 : ℝ) else 0,
        Finset.sum_boole]
    have hsub2 : Bad₂ ⊆ {ω | (1 / 2 : ℝ) * (∫ ω', ∑ v : V₀, ind v ω' ∂P) ≤
        |(∑ v : V₀, ind v ω) - ∫ ω', ∑ v : V₀, ind v ω' ∂P|} := fun ω hω ↦ by
      change ((R₀ ω).card : ℝ) < (ε₀ / 2) * (m : ℝ) at hω
      rw [mem_ofPred_eq, hmean_sum, hsum_card]
      exact (by linarith : (1 / 2 : ℝ) * (ε₀ * (m : ℝ)) ≤ -(↑(R₀ ω).card - ε₀ * (m : ℝ))).trans
        (neg_le_abs _)
    have hch := (measureReal_mono hsub2).trans
      (lemmax_a hind_indep hind_meas hind_01 (by norm_num : (0 : ℝ) < 1 / 2) le_rfl)
    rw [hmean_sum] at hch
    have hexp2 : 2 * Real.exp (-((1 / 2 : ℝ) ^ 2 / 4) * (ε₀ * (m : ℝ))) ≤
        2 * Real.exp (-(ε₀ * δ / 64) * (n : ℝ)) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
      have := mul_le_mul_of_nonneg_left hm_lb hε0.le; nlinarith
    linarith
  let τ : ℝ := (1 - δ / 2) * Real.log n
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hτ_nn : 0 ≤ τ := by dsimp [τ]; nlinarith
  let Bad₃_u : ∀ u : Fin n, u ∉ V₀ → Set (GraphConfig n ℝ) := fun u hu ↦
    {ω | (ε₀ / 2) * (m : ℝ) ≤ ((R₀ ω).card : ℝ) ∧
      ∀ w : V₀, vertexMark ω w.1 = 0 →
        ¬ (edgeState ω (mkEdge u w.1 (fun h ↦ hu (h ▸ w.2))) = true ∧
          τ < edgeWeight ω (mkEdge u w.1 (fun h ↦ hu (h ▸ w.2))))}
  have hBad₃_le : ∀ u : {u : Fin n // u ∈ Finset.univ \ V₀},
      P.real (Bad₃_u u.1 (Finset.mem_sdiff.mp u.2).2) ≤
        Real.exp (-(ε₀ * δ ^ 3 / 8) * (n : ℝ) ^ (δ / 2)) := fun u ↦ by
    refine (prob_no_repeater_link_le hε_Icc hp_Ioo hτ_nn V₀ (Finset.mem_sdiff.mp u.2).2).trans
      (Real.exp_le_exp.mpr ?_)
    have hk_ge : (ε₀ * δ / 8) * (n : ℝ) ≤ (ε₀ / 2) * (m : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hm_lb (by positivity : (0 : ℝ) ≤ ε₀ / 2)]
    have hexp_τ : Real.exp (-τ) = (n : ℝ) ^ (-(1 - δ / 2)) := by
      dsimp [τ]; rw [show -((1 - δ / 2) * Real.log n) = Real.log n * (-(1 - δ / 2)) by ring,
        ← Real.rpow_def_of_pos hn_pos]
    have hpe_ge : δ ^ 2 * (n : ℝ) ^ (-(1 - δ / 2)) ≤ p * Real.exp (-τ) := by
      rw [hexp_τ]; exact mul_le_mul_of_nonneg_right hp_gt.le (Real.rpow_nonneg hn_pos.le _)
    have hmul := mul_le_mul hk_ge hpe_ge (by positivity) (by positivity)
    have halg : (ε₀ * δ / 8 * (n : ℝ)) * (δ ^ 2 * (n : ℝ) ^ (-(1 - δ / 2))) =
        (ε₀ * δ ^ 3 / 8) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 - δ / 2))) := by
      rw [Real.rpow_one]; ring
    rw [halg, ← Real.rpow_add hn_pos, show (1 : ℝ) + -(1 - δ / 2) = δ / 2 by ring] at hmul
    linarith
  let E_w0 : Set (GraphConfig n ℝ) := {ω | ∀ e : Edge n, 0 ≤ edgeWeight ω e}
  have hEw0_compl : P.real E_w0ᶜ = 0 := by
    have h0 : P E_w0ᶜ = 0 :=
      ae_iff.mp (ae_edgeWeight_nonneg _ (expMeasure_Iic_zero_eq_zero zero_lt_one) hpE)
    simp [measureReal_def, h0]
  let U_bad₃ : Set (GraphConfig n ℝ) :=
    ⋃ u ∈ (Finset.univ \ V₀).attach, Bad₃_u u.1 (Finset.mem_sdiff.mp u.2).2
  have hsub_bad : {ω | mastCost (repeaterCostFactor h) ω < (1 - δ) * (n : ℝ) * Real.log n} ⊆
      E_w0ᶜ ∪ Bad₁ ∪ Bad₂ ∪ U_bad₃ := by
    intro ω hω_lt; by_cases hw0 : ω ∈ E_w0
    · by_cases hb1 : ω ∈ Bad₁
      · exact Or.inl (Or.inl (Or.inr hb1))
      · by_cases hb2 : ω ∈ Bad₂
        · exact Or.inl (Or.inr hb2)
        · right; rw [mem_iUnion₂]; by_contra! hall
          have hG₀ : ((randomGraph ω).induce (V₀ : Set (Fin n))).Connected := not_not.mp hb1
          have hR_ge : (ε₀ / 2) * (m : ℝ) ≤ ((R₀ ω).card : ℝ) := not_lt.mp hb2
          have hatt : ∀ u, u ∉ V₀ → ∃ w ∈ V₀, (randomGraph ω).Adj u w ∧
              τ ≤ edgeCostFn (repeaterCostFactor h) ω s(u, w) := fun u hu ↦ by
            have hnb := hall ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩
              (Finset.mem_attach _ _)
            have hex : ∃ w : V₀, vertexMark ω w.1 = 0 ∧
                edgeState ω (mkEdge u w.1 (fun h0 ↦ hu (h0 ▸ w.2))) = true ∧
                τ < edgeWeight ω (mkEdge u w.1 (fun h0 ↦ hu (h0 ▸ w.2))) := by
              by_contra! hnone
              exact hnb ⟨hR_ge, fun w hw0' ⟨hst, hwt⟩ ↦ hwt.not_ge (hnone w hw0' hst)⟩
            obtain ⟨w, hw_mk0, hst, hwt⟩ := hex
            have huw : u ≠ w.1 := fun h0 ↦ hu (h0 ▸ w.2)
            refine ⟨w.1, w.2, (randomGraph_adj_of_ne ω huw).mpr hst, ?_⟩
            rw [edgeCostFn_mk (repeaterCostFactor_symm h) ω huw]
            simp only [repeaterCostFactor_def, hw_mk0, mul_zero, ↓reduceIte, one_mul]
            exact hwt.le
          have hex := star_extension_maxSpanningTreeCost_ge (by rw [hV₀_card]; omega) hG₀
            (edgeCostFn_nonneg (fun x y ↦ (repeaterCostFactor_pos hh0 x y).le) hw0) hatt
          have hnm_ge : (1 - δ) * (n : ℝ) * Real.log n ≤ ((n - V₀.card : ℕ) : ℝ) * τ := by
            rw [hV₀_card, Nat.cast_sub hm_lt_n.le]
            have h1 := mul_le_mul_of_nonneg_right
              (by linarith : (1 - δ / 2) * (n : ℝ) ≤ (n : ℝ) - (m : ℝ)) hτ_nn
            dsimp [τ] at h1 ⊢
            linarith [mul_le_mul_of_nonneg_right
              (by nlinarith : (1 - δ) ≤ (1 - δ / 2) * (1 - δ / 2)) (mul_nonneg hn_pos.le hlog_nn)]
          rw [← mastCost_def] at hex
          exact (not_lt_of_ge (hnm_ge.trans hex.2)) hω_lt
    · exact Or.inl (Or.inl (Or.inl hw0))
  have hu_le : P.real U_bad₃ ≤ δ ^ 2 / 3 := by
    have h1 := (measureReal_biUnion_finset_le (Finset.univ \ V₀).attach
      (fun u ↦ Bad₃_u u.1 (Finset.mem_sdiff.mp u.2).2) (μ := P)).trans
      (Finset.sum_le_sum fun u _ ↦ hBad₃_le u)
    rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul] at h1
    have hc_le : (((Finset.univ \ V₀).card : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    linarith [mul_le_mul_of_nonneg_right hc_le
      (Real.exp_pos (-(ε₀ * δ ^ 3 / 8) * (n : ℝ) ^ (δ / 2))).le]
  have hm_mono := measureReal_mono hsub_bad (μ := P)
  have hun1 := measureReal_union_le (μ := P) (E_w0ᶜ ∪ Bad₁ ∪ Bad₂) U_bad₃
  have hun2 := measureReal_union_le (μ := P) (E_w0ᶜ ∪ Bad₁) Bad₂
  have hun3 := measureReal_union_le (μ := P) E_w0ᶜ Bad₁
  linarith

private lemma cor_repeat_mast_var_div_sq_tendsto {β ε₀ θ₁ θ_up : ℝ}
    (hε0 : 0 < ε₀) (hε1 : ε₀ < 1) (hθ₁_pos : 0 < θ₁) (hθ_up_pos : 0 < θ_up)
    {h p : ℕ → ℝ} (hh_pos : ∀ n : ℕ, 0 < h n) (hh_le1 : ∀ᶠ n : ℕ in atTop, h n ≤ 1)
    (hp_bds : ∀ n : ℕ, 2 ≤ n → 1 / (n : ℝ) ^ β ≤ p n ∧ p n < 1)
    (hlp_ev : ∀ᶠ n : ℕ in atTop, MemLp (mastCost (repeaterCostFactor (h n))) 2
      (graphMeasure (repeaterMarkMeasure ε₀) (ProbabilityTheory.expMeasure 1)
        (fun _ : Edge n ↦ p n)))
    (hmean_lo : ∀ᶠ n : ℕ in atTop, θ₁ * (n : ℝ) * Real.log n ≤
      ∫ ω, mastCost (repeaterCostFactor (h n)) ω ∂
        (graphMeasure (repeaterMarkMeasure ε₀) (ProbabilityTheory.expMeasure 1)
          (fun _ : Edge n ↦ p n)))
    (hvar_sp : ∀ᶠ n : ℕ in atTop, variance (mastCost (repeaterCostFactor (h n)))
        (graphMeasure (repeaterMarkMeasure ε₀) (ProbabilityTheory.expMeasure 1)
          (fun _ : Edge n ↦ p n)) ≤
      θ_up * (n : ℝ) ^ 2 * p n * (Real.log n) ^ 2) :
    let P : ∀ n, Measure (GraphConfig n ℝ) := fun n ↦
      graphMeasure (repeaterMarkMeasure ε₀) (ProbabilityTheory.expMeasure 1)
        (fun _ : Edge n ↦ p n)
    Tendsto (fun n : ℕ ↦ variance (mastCost (repeaterCostFactor (h n))) (P n) /
      (∫ ω, mastCost (repeaterCostFactor (h n)) ω ∂(P n)) ^ 2) atTop (nhds 0) := by
  intro P
  have hε_Icc : ε₀ ∈ Icc (0 : ℝ) 1 := ⟨hε0.le, hε1.le⟩
  have := isProbabilityMeasure_repeaterMarkMeasure hε_Icc
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  obtain ⟨B_ex, hB_ex_pos, hB_ex_int, hB_ex_bd⟩ := integral_expMeasure_one_excess_sq
  let K_v : ℝ := (θ_up + 5) / θ₁ ^ 2
  have hKv_pos : 0 < K_v := by dsimp [K_v]; positivity
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := min (1 / 8) (Real.sqrt (ε / (2 * K_v)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hδ1 : δ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hKδ_lt : K_v * δ ^ 2 < ε := by
    have hδ_le : δ ^ 2 ≤ ε / (2 * K_v) :=
      (pow_le_pow_left₀ hδ0.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
    have := mul_le_mul_of_nonneg_left hδ_le hKv_pos.le
    have heq : K_v * (ε / (2 * K_v)) = ε / 2 := by field_simp [hKv_pos.ne']
    linarith
  have hev_ex : ∀ᶠ n : ℕ in atTop,
      B_ex * (n : ℝ) ^ (2 - δ) ≤ δ ^ 2 * ((n : ℝ) * Real.log n) ^ 2 := by
    have hlim_nd : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ δ) atTop atTop :=
      (tendsto_rpow_atTop hδ0).comp tendsto_natCast_atTop_atTop
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    filter_upwards [eventually_ge_atTop 2,
        hlim_nd.eventually (Filter.mem_atTop (B_ex / (δ ^ 2 * (Real.log 2) ^ 2)))] with n hn2 hnd
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_ge2 := Real.log_le_log zero_lt_two (by exact_mod_cast hn2 : (2 : ℝ) ≤ n)
    have h1 : B_ex ≤ δ ^ 2 * (Real.log n) ^ 2 * (n : ℝ) ^ δ := by
      have h2 := (div_le_iff₀ (mul_pos (sq_pos_of_pos hδ0) (sq_pos_of_pos hlog2))).mp hnd
      have h3 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlog2.le hlog_ge2 2)
          (Real.rpow_nonneg hn_pos.le δ)) (sq_nonneg δ)
      linarith
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le (2 - δ))
    have hrp : (n : ℝ) ^ δ * (n : ℝ) ^ (2 - δ) = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_add hn_pos, show δ + (2 - δ) = (2 : ℝ) by ring, Real.rpow_two]
    calc B_ex * (n : ℝ) ^ (2 - δ)
        ≤ δ ^ 2 * (Real.log n) ^ 2 * ((n : ℝ) ^ δ * (n : ℝ) ^ (2 - δ)) := by linarith
      _ = δ ^ 2 * ((n : ℝ) * Real.log n) ^ 2 := by rw [hrp]; ring
  have hev_all := eventually_ge_atTop 2 |>.and hh_le1 |>.and hlp_ev |>.and hmean_lo |>.and
    hvar_sp |>.and hev_ex |>.and (repeater_dense_lower_tail_le hε0 hε1 hδ0 hδ1)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_all
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rcases hN₀ n hn with ⟨⟨⟨⟨⟨⟨hn2, hhn1⟩, hlp_n⟩, hmn_lo⟩, hv_sp⟩, hex_n⟩, hdense_n⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  let L : ℝ := (n : ℝ) * Real.log n
  have hL_pos : 0 < L := mul_pos hn_pos hlog_pos
  obtain ⟨hp_lo, hp_hi⟩ := hp_bds n hn2
  have hp_Icc : p n ∈ Icc (0 : ℝ) 1 :=
    ⟨(div_pos zero_lt_one (Real.rpow_pos_of_pos hn_pos β)).le.trans hp_lo, hp_hi.le⟩
  have := isProbabilityMeasure_graphMeasure (repeaterMarkMeasure ε₀)
    (ProbabilityTheory.expMeasure 1) (n := n) (fun _ ↦ hp_Icc)
  have hvar_bd : variance (mastCost (repeaterCostFactor (h n))) (P n) ≤
      (θ_up + 5) * δ ^ 2 * L ^ 2 := by
    by_cases hp_sm : p n ≤ δ ^ 2
    · have h1 : θ_up * (n : ℝ) ^ 2 * p n * (Real.log n) ^ 2 ≤ θ_up * δ ^ 2 * L ^ 2 := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp_sm (mul_nonneg hθ_up_pos.le (sq_nonneg (n : ℝ))))
          (sq_nonneg (Real.log n))
        dsimp [L]; linarith [show θ_up * (n : ℝ) ^ 2 * δ ^ 2 * (Real.log n) ^ 2 =
          θ_up * δ ^ 2 * ((n : ℝ) * Real.log n) ^ 2 by ring]
      exact (hv_sp.trans h1).trans (by nlinarith)
    · have hp_gt : δ ^ 2 < p n := not_le.mp hp_sm
      have hX_meas := measurable_mastCost (measurable_uncurry_repeaterCostFactor (h n)) (n := n)
      have hvar_sub : variance (mastCost (repeaterCostFactor (h n))) (P n) ≤
          ∫ ω, (mastCost (repeaterCostFactor (h n)) ω - L) ^ 2 ∂(P n) := by
        rw [← variance_sub_const hX_meas.aestronglyMeasurable L]
        exact variance_le_expectation_sq (hX_meas.sub_const L).aestronglyMeasurable
      obtain ⟨hex_int, hex_le⟩ := repeater_upper_excess_sq_le (n := n) (by omega) hε_Icc
        (hh_pos n) hhn1 hp_Icc hδ0 hB_ex_int hB_ex_bd hB_ex_pos
      let E_lt : Set (GraphConfig n ℝ) :=
        {ω | mastCost (repeaterCostFactor (h n)) ω < (1 - δ) * L}
      have hElt_meas : MeasurableSet E_lt := measurableSet_lt hX_meas measurable_const
      let ind_lt : GraphConfig n ℝ → ℝ := E_lt.indicator (fun _ ↦ L ^ 2)
      have hind_int : Integrable ind_lt (P n) := (integrable_const (L ^ 2)).indicator hElt_meas
      have hae_pt : ∀ᵐ ω ∂(P n),
          (mastCost (repeaterCostFactor (h n)) ω - L) ^ 2 ≤
            2 * δ ^ 2 * L ^ 2 +
              2 * (max (mastCost (repeaterCostFactor (h n)) ω - (1 + δ) * L) 0) ^ 2 +
              ind_lt ω := by
        filter_upwards [ae_edgeWeight_nonneg _ (expMeasure_Iic_zero_eq_zero zero_lt_one)
          (fun _ ↦ hp_Icc)] with ω hW
        have hx0 : 0 ≤ mastCost (repeaterCostFactor (h n)) ω :=
          mastCost_nonneg (fun x y ↦ (repeaterCostFactor_pos (hh_pos n) x y).le) hW
        let x := mastCost (repeaterCostFactor (h n)) ω
        by_cases hlt : x < (1 - δ) * L
        · have hmem : ω ∈ E_lt := hlt
          simp only [ind_lt, Set.indicator_of_mem hmem]
          have hxl : x ≤ L := hlt.le.trans (by nlinarith)
          have hsq1 : (x - L) ^ 2 ≤ L ^ 2 := by nlinarith
          have hnn1 : 0 ≤ 2 * δ ^ 2 * L ^ 2 := by positivity
          have hnn2 : 0 ≤ 2 * (max (x - (1 + δ) * L) 0) ^ 2 := by positivity
          change (x - L) ^ 2 ≤ 2 * δ ^ 2 * L ^ 2 + 2 * (max (x - (1 + δ) * L) 0) ^ 2 + L ^ 2
          linarith
        · have hge : (1 - δ) * L ≤ x := not_lt.mp hlt
          have hnot : ω ∉ E_lt := hlt
          simp only [ind_lt, Set.indicator_of_notMem hnot, add_zero]
          by_cases hup : x ≤ (1 + δ) * L
          · have hsq1 : (x - L) ^ 2 ≤ δ ^ 2 * L ^ 2 := by nlinarith
            have hnn2 : 0 ≤ 2 * (max (x - (1 + δ) * L) 0) ^ 2 := by positivity
            change (x - L) ^ 2 ≤ 2 * δ ^ 2 * L ^ 2 + 2 * (max (x - (1 + δ) * L) 0) ^ 2
            nlinarith
          · have hgt : (1 + δ) * L < x := not_le.mp hup
            have hmax : max (x - (1 + δ) * L) 0 = x - (1 + δ) * L := max_eq_left (by linarith)
            change (x - L) ^ 2 ≤ 2 * δ ^ 2 * L ^ 2 + 2 * (max (x - (1 + δ) * L) 0) ^ 2
            rw [hmax]; nlinarith [sq_nonneg ((x - (1 + δ) * L) - δ * L)]
      have heq_1d : (1 + δ) * L = (1 + δ) * (n : ℝ) * Real.log n := by dsimp [L]; ring
      have hex_int' : Integrable
          (fun ω ↦ (max (mastCost (repeaterCostFactor (h n)) ω - (1 + δ) * L) 0) ^ 2) (P n) := by
        rwa [heq_1d]
      have hint_lhs : Integrable (fun ω ↦ (mastCost (repeaterCostFactor (h n)) ω - L) ^ 2)
          (P n) := (hlp_n.sub (memLp_const L)).integrable_sq
      have hint_c_add : Integrable
          (fun ω ↦ 2 * δ ^ 2 * L ^ 2 +
            2 * (max (mastCost (repeaterCostFactor (h n)) ω - (1 + δ) * L) 0) ^ 2) (P n) :=
        (integrable_const (2 * δ ^ 2 * L ^ 2)).add (hex_int'.const_mul 2)
      have hint_le := integral_mono_ae hint_lhs (hint_c_add.add hind_int) hae_pt
      have hrhs_eq : ∫ ω, (2 * δ ^ 2 * L ^ 2 +
          2 * (max (mastCost (repeaterCostFactor (h n)) ω - (1 + δ) * L) 0) ^ 2 + ind_lt ω) ∂(P n) =
          2 * δ ^ 2 * L ^ 2 +
          2 * ∫ ω, (max (mastCost (repeaterCostFactor (h n)) ω - (1 + δ) * L) 0) ^ 2 ∂(P n) +
          (P n).real E_lt * L ^ 2 := by
        change ∫ ω, ((fun x ↦ 2 * δ ^ 2 * L ^ 2 +
            2 * (max (mastCost (repeaterCostFactor (h n)) x - (1 + δ) * L) 0) ^ 2) ω +
            ind_lt ω) ∂(P n) = _
        rw [integral_add hint_c_add hind_int]
        have h1 : ∫ ω, (2 * δ ^ 2 * L ^ 2 +
            2 * (max (mastCost (repeaterCostFactor (h n)) ω - (1 + δ) * L) 0) ^ 2) ∂(P n) =
            2 * δ ^ 2 * L ^ 2 +
            2 * ∫ ω, (max (mastCost (repeaterCostFactor (h n)) ω - (1 + δ) * L) 0) ^ 2 ∂(P n) := by
          rw [integral_add (integrable_const _) (hex_int'.const_mul 2), integral_const, smul_eq_mul,
            probReal_univ, one_mul, integral_const_mul]
        have h2 : ∫ ω, ind_lt ω ∂(P n) = (P n).real E_lt * L ^ 2 := by
          dsimp only [ind_lt]; rw [integral_indicator_const _ hElt_meas, smul_eq_mul]
        rw [h1, h2]
      have hle_sum := hint_le.trans_eq hrhs_eq
      have hex_le' : ∫ ω, (max (mastCost (repeaterCostFactor (h n)) ω - (1 + δ) * L) 0) ^ 2
          ∂(P n) ≤ δ ^ 2 * L ^ 2 := by rw [heq_1d]; exact hex_le.trans hex_n
      have hlt_le : (P n).real E_lt * L ^ 2 ≤ δ ^ 2 * L ^ 2 :=
        mul_le_mul_of_nonneg_right (by
          have heq_1m : (1 - δ) * L = (1 - δ) * (n : ℝ) * Real.log n := by dsimp [L]; ring
          dsimp [E_lt]; rw [heq_1m]; exact hdense_n (hh_pos n) hp_gt hp_hi) (sq_nonneg L)
      have h5 : 2 * δ ^ 2 * L ^ 2 +
          2 * ∫ ω, (max (mastCost (repeaterCostFactor (h n)) ω - (1 + δ) * L) 0) ^ 2 ∂(P n) +
          (P n).real E_lt * L ^ 2 ≤ 5 * δ ^ 2 * L ^ 2 := by linarith only [hex_le', hlt_le]
      exact hvar_sub.trans (hle_sum.trans (h5.trans (by
        have h0 : 0 ≤ θ_up * δ ^ 2 * L ^ 2 := by positivity
        linarith only [h0])))
  have hmean_sq_ge : (θ₁ * L) ^ 2 ≤
      (∫ ω, mastCost (repeaterCostFactor (h n)) ω ∂(P n)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by simpa [L, mul_assoc] using hmn_lo) 2
  have hdiv_le : variance (mastCost (repeaterCostFactor (h n))) (P n) /
      (∫ ω, mastCost (repeaterCostFactor (h n)) ω ∂(P n)) ^ 2 ≤ K_v * δ ^ 2 :=
    (div_le_div₀ (by positivity) hvar_bd (sq_pos_of_pos (mul_pos hθ₁_pos hL_pos))
      hmean_sq_ge).trans_eq (by dsimp [K_v]; field_simp [hθ₁_pos.ne', hL_pos.ne'])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (variance_nonneg _ _) (sq_nonneg _))]
  exact hdiv_le.trans_lt hKδ_lt

/-- Asymptotic MAST bounds for the terminals-with-repeaters network model: with constant repeater
fraction `ε₀ ∈ (0, 1)`, severe unrepeated-link attenuation `h n > 0` satisfying `h n → 0`,
homogeneous link probability `n ^ (-β) ≤ p n < 1` (`0 < β < 1`, `n ≥ 2`), and unit-rate
exponential Rayleigh fading weights, there exist constants `θ₁, θ₂ > 0` such that `randomGraph`
is connected and `θ₁ * n * log n ≤ mastCost ≤ θ₂ * n * log n` with probability tending to `1`,
the expected maximum throughput satisfies `θ₁ * n * log n ≤ E[mastCost] ≤ θ₂ * n * log n`
eventually, and `mastCost / E[mastCost] → 1` in `L^2` as `n → ∞`. -/
theorem cor_repeat_mast {β ε₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hε0 : 0 < ε₀) (hε1 : ε₀ < 1)
    {h p : ℕ → ℝ} (hh_pos : ∀ n : ℕ, 0 < h n) (hh_o1 : Filter.Tendsto h Filter.atTop (nhds 0))
    (hp_bds : ∀ n : ℕ, 2 ≤ n → 1 / (n : ℝ) ^ β ≤ p n ∧ p n < 1) :
    let μX := repeaterMarkMeasure ε₀
    let μW := ProbabilityTheory.expMeasure 1
    let P : ∀ n, Measure (GraphConfig n ℝ) := fun n ↦ graphMeasure μX μW (fun _ : Edge n ↦ p n)
    ∃ θ₁ > 0, ∃ θ₂ > 0,
      Filter.Tendsto (fun n : ℕ ↦ (P n).real (eventConn ∅ ∩
        {ω | θ₁ * (n : ℝ) * Real.log n ≤ mastCost (repeaterCostFactor (h n)) ω ∧
          mastCost (repeaterCostFactor (h n)) ω ≤ θ₂ * (n : ℝ) * Real.log n}))
        Filter.atTop (nhds 1) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        θ₁ * (n : ℝ) * Real.log n ≤ ∫ ω, mastCost (repeaterCostFactor (h n)) ω ∂(P n) ∧
          ∫ ω, mastCost (repeaterCostFactor (h n)) ω ∂(P n) ≤ θ₂ * (n : ℝ) * Real.log n) ∧
      (∀ᶠ n : ℕ in Filter.atTop, MemLp (mastCost (repeaterCostFactor (h n))) 2 (P n)) ∧
      Filter.Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦
        mastCost (repeaterCostFactor (h n)) ω /
          (∫ ω', mastCost (repeaterCostFactor (h n)) ω' ∂(P n)) - 1) 2 (P n))
        Filter.atTop (nhds 0) := by
  intro μX μW P
  have hε_Icc : ε₀ ∈ Icc (0 : ℝ) 1 := ⟨hε0.le, hε1.le⟩
  have := isProbabilityMeasure_repeaterMarkMeasure hε_Icc
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have hW_pos : μW (Iic 0) = 0 := expMeasure_Iic_zero_eq_zero zero_lt_one
  have hW_cont : ∃ x₁ > 0, ContinuousOn (ccdf μW) (Ici x₁) := ⟨1, zero_lt_one,
    (Real.continuous_exp.comp continuous_neg).continuousOn.congr fun x hx ↦
      ccdf_expMeasure_one (zero_le_one.trans hx)⟩
  have h2ε_pos : 0 < (2 * ε₀ - ε₀ ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith)
  obtain ⟨lam, hlam_pos, hlow_thm⟩ := thm_max_cst_low (a₀ := 1 / 6) (b₀ := 1) (γ₀ := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2ε_pos zero_lt_one μW hW_pos hW_cont
  obtain ⟨C₀, hC₀_pos, hscale_exp⟩ := ccdf_expMeasure_one_scaling (s := 4) (by norm_num)
  obtain ⟨θ_up, hθ_up_pos, hup_thm⟩ := thm_max_cst_up (a₀ := 1 / 6) (b₀ := 1) (γ₀ := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one hC₀_pos zero_lt_one
    (by norm_num : (3 : ℝ) < 4) zero_lt_one zero_lt_one μW hW_pos hscale_exp
  obtain ⟨hW_int2, _⟩ := lemma_hz_c μW (measure_mono_null Iio_subset_Iic_self hW_pos)
    hC₀_pos zero_lt_one (by norm_num : (2 : ℝ) < 4) hscale_exp
  let θ₁ : ℝ := lam⁻¹ * (1 - β) / 2
  have hθ₁_pos : 0 < θ₁ := by dsimp [θ₁]; have : 0 < 1 - β := sub_pos.mpr hβ1; positivity
  let θ₂ : ℝ := max θ_up 3
  refine ⟨θ₁, hθ₁_pos, θ₂, lt_max_of_lt_left hθ_up_pos, ?_⟩
  have hh_le1 : ∀ᶠ n : ℕ in atTop, h n ≤ 1 :=
    (hh_o1.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hn ↦ hn.le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hev_np_lam : ∀ᶠ n : ℕ in atTop,
      (lam + θ_up + 4 / Real.log 2) * Real.log n ≤ (n : ℝ) ^ (1 - β) :=
    eventually_log_div_rpow_le (sub_pos.mpr hβ1) (by positivity)
  have hlp_ev : ∀ᶠ n : ℕ in atTop, MemLp (mastCost (repeaterCostFactor (h n))) 2 (P n) := by
    filter_upwards [eventually_ge_atTop 2, hh_le1] with n hn2 hhn1
    have hp_Icc : ∀ _ : Edge n, p n ∈ Icc (0 : ℝ) 1 := fun _ ↦ by
      obtain ⟨hlo, hhi⟩ := hp_bds n hn2
      exact ⟨(div_pos zero_lt_one (Real.rpow_pos_of_pos (by positivity) β)).le.trans hlo, hhi.le⟩
    obtain ⟨hr_int2, _, _, _⟩ := repeaterCostFactor_moments_and_dom hε0 hε1 (hh_pos n) hhn1 μW
    have hc_int2 : Integrable (fun x : ℝ ↦ x ^ 2)
        (edgeCostMeasure μX μW (repeaterCostFactor (h n))) := by
      rw [edgeCostMeasure_def]
      have hf : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ repeaterCostFactor (h n) q.1.1 q.1.2 * q.2) :=
        ((measurable_uncurry_repeaterCostFactor (h n)).comp
          ((measurable_fst.comp measurable_fst).prodMk
            (measurable_snd.comp measurable_fst))).mul measurable_snd
      rw [integrable_map_measure (continuous_pow 2).measurable.aestronglyMeasurable
        hf.aemeasurable]
      have hfn : (fun x : ℝ ↦ x ^ 2) ∘
          (fun q : (ℝ × ℝ) × ℝ ↦ repeaterCostFactor (h n) q.1.1 q.1.2 * q.2) =
          fun q : (ℝ × ℝ) × ℝ ↦ (repeaterCostFactor (h n) q.1.1 q.1.2) ^ 2 * q.2 ^ 2 := by
        ext q; simp [mul_pow]
      rw [hfn]; exact hr_int2.mul_prod hW_int2
    exact memLp_two_mastCost_of_sq μX μW hW_pos hp_Icc
      (measurable_uncurry_repeaterCostFactor (h n))
      (fun x y ↦ (repeaterCostFactor_pos (hh_pos n) x y).le)
      (repeaterCostFactor_symm (h n)) hc_int2
  have hcore : ∀ᶠ n : ℕ in atTop,
      (P n).real (eventConn ∅ ∩
        {ω | θ₁ * (n : ℝ) * Real.log n ≤ mastCost (repeaterCostFactor (h n)) ω ∧
          mastCost (repeaterCostFactor (h n)) ω ≤ θ₂ * (n : ℝ) * Real.log n}) ≥
        1 - (lam + 1) / (n : ℝ) ∧
      θ₁ * (n : ℝ) * Real.log n ≤ ∫ ω, mastCost (repeaterCostFactor (h n)) ω ∂(P n) ∧
      ∫ ω, mastCost (repeaterCostFactor (h n)) ω ∂(P n) ≤ θ₂ * (n : ℝ) * Real.log n ∧
      variance (mastCost (repeaterCostFactor (h n))) (P n) ≤
        θ_up * (n : ℝ) ^ 2 * p n * (Real.log n) ^ 2 := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (2 * lam) + 4), hh_le1, hev_np_lam,
        hlp_ev] with n hn_ge hhn1 hnp_lb hlp_n
    have hn1 : 1 ≤ n := by omega
    have hn2 : 2 ≤ n := by omega
    have hn4 : 4 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_ge2 : Real.log 2 ≤ Real.log n :=
      Real.log_le_log zero_lt_two (by exact_mod_cast (by omega : 2 ≤ n))
    have hlog_pos : 0 < Real.log n := hlog2.trans_le hlog_ge2
    obtain ⟨hp_lo, hp_hi⟩ := hp_bds n hn2
    have hp_Ioo : p n ∈ Ioo (0 : ℝ) 1 :=
      ⟨(div_pos zero_lt_one (Real.rpow_pos_of_pos hn_pos β)).trans_le hp_lo, hp_hi⟩
    have hp_Icc : ∀ _ : Edge n, p n ∈ Icc (0 : ℝ) 1 := fun _ ↦ Ioo_subset_Icc_self hp_Ioo
    have := isProbabilityMeasure_graphMeasure μX μW hp_Icc
    have hunif := uniformEdgeProb_const hn4 hp_Ioo
    have hnp_rpow : (n : ℝ) ^ (1 - β) ≤ (n : ℝ) * p n := by
      have h1 := mul_le_mul_of_nonneg_left hp_lo hn_pos.le
      have h2 : (n : ℝ) * (1 / (n : ℝ) ^ β) = (n : ℝ) ^ (1 - β) := by
        rw [mul_one_div, Real.rpow_sub hn_pos, Real.rpow_one]
      linarith
    have h4log2_pos : 0 < 4 / Real.log 2 := by positivity
    have hsum_le : lam * Real.log n ≤ (lam + θ_up + 4 / Real.log 2) * Real.log n :=
      mul_le_mul_of_nonneg_right (by linarith) hlog_pos.le
    have hp_lam : lam * Real.log n / n ≤ p n := (div_le_iff₀ hn_pos).mpr (by linarith)
    have hsum_le2 : θ_up * Real.log n ≤ (lam + θ_up + 4 / Real.log 2) * Real.log n :=
      mul_le_mul_of_nonneg_right (by linarith) hlog_pos.le
    have hp_θup : θ_up * Real.log n / n ≤ p n := (div_le_iff₀ hn_pos).mpr (by linarith)
    have hnp_gt1 : 1 < (n : ℝ) * p n := by
      have h1 : (4 / Real.log 2) * Real.log 2 ≤ (lam + θ_up + 4 / Real.log 2) * Real.log n :=
        mul_le_mul (by linarith) hlog_ge2 hlog2.le (by positivity)
      rw [div_mul_cancel₀ 4 hlog2.ne'] at h1; linarith
    have hinv_eq : invCcdf μW ((n : ℝ) * p n) = Real.log ((n : ℝ) * p n) :=
      invCcdf_expMeasure_one hnp_gt1
    have hlog_np_lb : (1 - β) * Real.log n ≤ Real.log ((n : ℝ) * p n) := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hnp_rpow
      rwa [Real.log_rpow hn_pos] at this
    have hlog_np_ub : Real.log ((n : ℝ) * p n) ≤ Real.log n :=
      Real.log_le_log (zero_lt_one.trans hnp_gt1)
        ((mul_le_mul_of_nonneg_left hp_hi.le hn_pos.le).trans_eq (mul_one _))
    obtain ⟨hr_int2, hr_low, hr_up, hr_dom⟩ :=
      repeaterCostFactor_moments_and_dom hε0 hε1 (hh_pos n) hhn1 μW
    have hlow_raw := hlow_thm hn1 hunif hp_lam μX
      (measurable_uncurry_repeaterCostFactor (h n)) (repeaterCostFactor_pos (hh_pos n))
      (repeaterCostFactor_symm (h n)) hr_int2 hr_low hr_up
    have hup_raw := hup_thm hn1 hunif hp_θup μX
      (measurable_uncurry_repeaterCostFactor (h n)) (repeaterCostFactor_pos (hh_pos n))
      (repeaterCostFactor_symm (h n)) hr_int2 hr_up (fun x hx ↦ by simpa using hr_dom x hx)
    rw [hinv_eq] at hlow_raw hup_raw
    have hlow_2θ₁ : (P n).real (eventConn ∅ ∩
        {ω | (2 * θ₁) * (n : ℝ) * Real.log n ≤ mastCost (repeaterCostFactor (h n)) ω}) ≥
        1 - lam / (n : ℝ) := by
      refine hlow_raw.trans (measureReal_mono fun ω ⟨hc, hm⟩ ↦ ⟨hc, ?_⟩)
      change lam⁻¹ * (n : ℝ) * Real.log ((n : ℝ) * p n) ≤
        mastCost (repeaterCostFactor (h n)) ω at hm
      change (2 * θ₁) * (n : ℝ) * Real.log n ≤ mastCost (repeaterCostFactor (h n)) ω
      have h1 := mul_le_mul_of_nonneg_left hlog_np_lb
        (mul_nonneg (inv_nonneg.mpr hlam_pos.le) hn_pos.le)
      dsimp [θ₁]; linarith
    have hwhp_up := repeater_upper_whp_le_three_n_log (by omega : 2 ≤ n) hε_Icc (hh_pos n) hhn1
      (Ioo_subset_Icc_self hp_Ioo)
    have hwhp_both : (P n).real (eventConn ∅ ∩
        {ω | θ₁ * (n : ℝ) * Real.log n ≤ mastCost (repeaterCostFactor (h n)) ω ∧
          mastCost (repeaterCostFactor (h n)) ω ≤ θ₂ * (n : ℝ) * Real.log n}) ≥
        1 - (lam + 1) / (n : ℝ) := by
      let E₁ := eventConn ∅ ∩
        {ω : GraphConfig n ℝ | (2 * θ₁) * (n : ℝ) * Real.log n ≤
          mastCost (repeaterCostFactor (h n)) ω}
      let E₂ := {ω : GraphConfig n ℝ |
        mastCost (repeaterCostFactor (h n)) ω ≤ 3 * (n : ℝ) * Real.log n}
      have hE₁_m : MeasurableSet E₁ := (measurableSet_eventConn ∅).inter
        (measurableSet_le measurable_const
          (measurable_mastCost (measurable_uncurry_repeaterCostFactor (h n))))
      have hE₂_m : MeasurableSet E₂ := measurableSet_le
        (measurable_mastCost (measurable_uncurry_repeaterCostFactor (h n))) measurable_const
      have hsub : E₁ ∩ E₂ ⊆ eventConn ∅ ∩
          {ω | θ₁ * (n : ℝ) * Real.log n ≤ mastCost (repeaterCostFactor (h n)) ω ∧
            mastCost (repeaterCostFactor (h n)) ω ≤ θ₂ * (n : ℝ) * Real.log n} := by
        intro ω ⟨⟨hc, hm1⟩, hm2⟩
        change (2 * θ₁) * (n : ℝ) * Real.log n ≤ mastCost (repeaterCostFactor (h n)) ω at hm1
        change mastCost (repeaterCostFactor (h n)) ω ≤ 3 * (n : ℝ) * Real.log n at hm2
        refine ⟨hc, ?_, hm2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hn_pos.le) hlog_pos.le)⟩
        have : 0 ≤ θ₁ * (n : ℝ) * Real.log n := by positivity
        linarith
      have hc1 := measureReal_add_measureReal_compl hE₁_m (μ := P n)
      have hc2 := measureReal_add_measureReal_compl hE₂_m (μ := P n)
      have hc12 := measureReal_add_measureReal_compl (hE₁_m.inter hE₂_m) (μ := P n)
      rw [probReal_univ] at hc1 hc2 hc12
      have hcu : (P n).real (E₁ ∩ E₂)ᶜ ≤ (P n).real E₁ᶜ + (P n).real E₂ᶜ := by
        rw [compl_inter]; exact measureReal_union_le _ _
      have hmono := measureReal_mono hsub (μ := P n)
      have halg : lam / (n : ℝ) + 1 / (n : ℝ) = (lam + 1) / (n : ℝ) := by ring
      dsimp [P, E₁, E₂] at hlow_2θ₁ hwhp_up hc1 hc2 hc12 hcu hmono ⊢; linarith
    have hexp_lo : θ₁ * (n : ℝ) * Real.log n ≤
        ∫ ω, mastCost (repeaterCostFactor (h n)) ω ∂(P n) := by
      have hlam_half : lam / (n : ℝ) ≤ 1 / 2 := by
        have : 2 * lam ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 * lam) ≤ n))
        exact (div_le_iff₀ hn_pos).mpr (by linarith)
      have hprob_half : 1 / 2 ≤ (P n).real
          {ω | (2 * θ₁) * (n : ℝ) * Real.log n ≤ mastCost (repeaterCostFactor (h n)) ω} := by
        have hmono := measureReal_mono
          (Set.inter_subset_right : eventConn ∅ ∩
            {ω | (2 * θ₁) * (n : ℝ) * Real.log n ≤ mastCost (repeaterCostFactor (h n)) ω} ⊆ _)
          (μ := P n)
        linarith [hlow_2θ₁]
      have hae_nn : 0 ≤ᵐ[P n] mastCost (repeaterCostFactor (h n)) :=
        (ae_edgeWeight_nonneg μX hW_pos hp_Icc).mono fun _ hW ↦
          mastCost_nonneg (fun x y ↦ (repeaterCostFactor_pos (hh_pos n) x y).le) hW
      linarith [expectation_ge_half_of_prob_ge_half
        (measurable_mastCost (measurable_uncurry_repeaterCostFactor (h n)))
        (hlp_n.integrable one_le_two) hae_nn (by positivity) hprob_half]
    have hexp_hi : ∫ ω, mastCost (repeaterCostFactor (h n)) ω ∂(P n) ≤
        θ₂ * (n : ℝ) * Real.log n :=
      hup_raw.2.1.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hn_pos.le)
        hlog_np_ub (Real.log_nonneg hnp_gt1.le) (by positivity))
    have hvar_hi : variance (mastCost (repeaterCostFactor (h n))) (P n) ≤
        θ_up * (n : ℝ) ^ 2 * p n * (Real.log n) ^ 2 :=
      hup_raw.2.2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg hnp_gt1.le) hlog_np_ub 2)
        (mul_nonneg (mul_nonneg hθ_up_pos.le (sq_nonneg _)) hp_Ioo.1.le))
    exact ⟨hwhp_both, hexp_lo, hexp_hi, hvar_hi⟩
  have hprob_ev : ∀ᶠ n : ℕ in atTop, IsProbabilityMeasure (P n) := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hp_Icc : ∀ _ : Edge n, p n ∈ Icc (0 : ℝ) 1 := fun _ ↦ by
      obtain ⟨hlo, hhi⟩ := hp_bds n hn2
      exact ⟨(div_pos zero_lt_one (Real.rpow_pos_of_pos (by positivity) β)).le.trans hlo, hhi.le⟩
    exact isProbabilityMeasure_graphMeasure μX μW hp_Icc
  have hwhp_lim : Tendsto (fun n : ℕ ↦ (P n).real (eventConn ∅ ∩
      {ω | θ₁ * (n : ℝ) * Real.log n ≤ mastCost (repeaterCostFactor (h n)) ω ∧
        mastCost (repeaterCostFactor (h n)) ω ≤ θ₂ * (n : ℝ) * Real.log n}))
      atTop (nhds 1) := by
    have hlo_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (lam + 1) / (n : ℝ)) atTop (nhds 1) := by
      have h0 := tendsto_const_nhds (x := (1 : ℝ)).sub
        ((tendsto_const_nhds (x := lam + 1)).div_atTop tendsto_natCast_atTop_atTop)
      rwa [sub_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds
      (hcore.mono fun _ hn ↦ hn.1)
      (hprob_ev.mono fun n hn ↦ by have := hn; exact measureReal_le_one)
  have hmean_pos_ev : ∀ᶠ n : ℕ in atTop,
      0 < ∫ ω, mastCost (repeaterCostFactor (h n)) ω ∂(P n) := by
    filter_upwards [eventually_ge_atTop 2, hcore] with n hn2 hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
    exact (by positivity : 0 < θ₁ * (n : ℝ) * Real.log n).trans_le hn.2.1
  exact ⟨hwhp_lim, hcore.mono fun _ hn ↦ ⟨hn.2.1, hn.2.2.1⟩, hlp_ev,
    tendsto_eLpNorm_div_mean_sub_one_of_var_div_sq hprob_ev hlp_ev hmean_pos_ev
      (cor_repeat_mast_var_div_sq_tendsto hε0 hε1 hθ₁_pos hθ_up_pos hh_pos hh_le1 hp_bds hlp_ev
        (hcore.mono fun _ hn ↦ hn.2.1) (hcore.mono fun _ hn ↦ hn.2.2.2))⟩

end Papers.arxiv_2609_26162
end
