module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miryam Mi-Ying Huang, Chung-Wei Lee, Max
   Raffel, Er-Cheng Tang, "Attribute-based Undetectable Watermarking for Generative AI Models",
   arXiv:2608.03174v1, https://arxiv.org/abs/2608.03174. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import Papers.arxiv_2608_03174.Witnesses
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Papers.arxiv_2608_03174.CPRFHybrid

/-!
# Counterexample Base for Literal Full Adaptive Robustness (Formalization Note 2)

Builds the model `robCxModel`, output classifier `robCxClassifier`, and trapdoored secret-key PRC
`robCxPRC` used to show that Construction 1 does not satisfy literal Definition 9
`ABWatermarkingScheme.IsFullAdaptiveRobust` (`main.tex:548–566`) from the stated hypotheses of
Lemma 16 / Theorem 12 alone (see `CounterexampleRobustnessPRC` and `CounterexampleRobustness`).

## Main definitions

* `Papers.arxiv_2608_03174.robCxModel`: model over `Sym := Bool` with `outLen κ = 33 * (κ + 1)`
  outputting its randomness prefix verbatim.
* `Papers.arxiv_2608_03174.robCxClassifier`: 1-bit classifier outputting `[false]` on
  `m = r ‖ v ‖ c₀` iff `v = G₁(r)` and `[true]` otherwise.
* `Papers.arxiv_2608_03174.robCxPRC`: secret-key PRC augmenting `P₀` with a keyed PRG mask
  `(r, G₁(F_prf(k_mask, r)), c₀)`.

## Main results

* `Papers.arxiv_2608_03174.robCxModel_admitsRandRecovery`: `robCxModel` admits `1/16`-robust
  randomness recovery via `witnessRandRecover`.
* `Papers.arxiv_2608_03174.robCxClassifier_isConsistent`: `robCxClassifier` is
  `(1 - 2 · 2^{-16(κ+1)})`-consistent on `robCxModel`.
* `Papers.arxiv_2608_03174.robCxClassifier_isAdaptiveAdversariallyRobust`: `robCxClassifier` is
  `(1/16, 8^{-(κ+1)})`-adaptively adversarially robust on `robCxModel` (information-theoretically).
* `Papers.arxiv_2608_03174.robCxPRC_isSound`: soundness of `robCxPRC` from `P₀.IsSound`.
* `Papers.arxiv_2608_03174.robCxPRC_isAdaptiveRobust`: `1/8`-adaptive robustness of `robCxPRC`
  from `1/3`-adaptive robustness of `P₀`.
-/

public section

namespace Papers.arxiv_2608_03174

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal BigOperators

/-! ### Helper lemmas on `countDiff` -/

lemma countDiff_take_le {α : Type*} [DecidableEq α] (k : ℕ) (u v : List α) :
    countDiff (u.take k) (v.take k) ≤ countDiff u v := by
  induction k generalizing u v with
  | zero => simp [countDiff_nil_left]
  | succ k ih =>
    cases u with
    | nil => simp [countDiff_nil_left]
    | cons a us =>
      cases v with
      | nil => simp [countDiff_nil_right]
      | cons b vs =>
        rw [List.take_succ_cons, List.take_succ_cons, countDiff_cons_cons, countDiff_cons_cons]
        exact Nat.add_le_add_left (ih us vs) _

lemma countDiff_drop_le {α : Type*} [DecidableEq α] (k : ℕ) (u v : List α) :
    countDiff (u.drop k) (v.drop k) ≤ countDiff u v := by
  induction k generalizing u v with
  | zero => simp
  | succ k ih =>
    cases u with
    | nil => simp [countDiff_nil_left]
    | cons a us =>
      cases v with
      | nil => simp [countDiff_nil_right]
      | cons b vs =>
        rw [List.drop_succ_cons, List.drop_succ_cons, countDiff_cons_cons]
        exact (ih us vs).trans (Nat.le_add_left _ _)

lemma countDiff_append_of_length_eq {α : Type*} [DecidableEq α] {u₁ v₁ u₂ v₂ : List α}
    (h : u₁.length = v₁.length) :
    countDiff (u₁ ++ u₂) (v₁ ++ v₂) = countDiff u₁ v₁ + countDiff u₂ v₂ := by
  induction u₁ generalizing v₁ with
  | nil =>
    cases v₁ with
    | nil => simp [countDiff_nil_left]
    | cons _ _ => cases h
  | cons a us ih =>
    cases v₁ with
    | nil => cases h
    | cons b vs =>
      have hlen : us.length = vs.length := by simpa using h
      rw [List.cons_append, List.cons_append, countDiff_cons_cons, countDiff_cons_cons,
        ih hlen, Nat.add_assoc]

lemma countDiff_le_length_left {α : Type*} [DecidableEq α] (u v : List α) :
    countDiff u v ≤ u.length := by
  induction u generalizing v with
  | nil => simp [countDiff_nil_left]
  | cons a us ih =>
    cases v with
    | nil => simp [countDiff_nil_right]
    | cons b vs =>
      rw [countDiff_cons_cons, List.length_cons]
      have h := ih vs
      split_ifs <;> omega

lemma countDiff_self {α : Type*} [DecidableEq α] (u : List α) : countDiff u u = 0 := by
  induction u with
  | nil => exact countDiff_nil_left []
  | cons a us ih => simp [countDiff_cons_cons, ih]

/-! ### Negligibility helper for geometric decay -/

private lemma negligible_inv_pow_ge_two {b : ℕ} (hb : 2 ≤ b) :
    Negligible fun κ => ((b : ℝ≥0)⁻¹) ^ (κ + 1) := by
  have hlt : (b : ℝ≥0)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    exact_mod_cast (show 1 < b by omega)
  have hg := negligible_geometric (ratio := (b : ℝ≥0)⁻¹) hlt
  refine negligible_of_le hg fun κ => ?_
  rw [pow_succ]
  exact mul_le_of_le_one_right zero_le (le_of_lt hlt)

/-! ### Generative model `robCxModel` (`outLen κ = 33 * (κ + 1)`) -/

/-- Generative model over `Sym := Bool` with `outLen κ = 33 * (κ + 1)` returning its randomness
prefix directly. -/
@[expose] noncomputable def robCxModel : GenerativeModel encBool where
  outLen κ := 33 * (κ + 1)
  outLen_polyTime := by polytime
  outLen_pos κ := by omega
  run κ _ r := pure (padOrTake (33 * (κ + 1)) r)
  run_ppt := by
    let encIn := encPair encUnary (encPair encBits encBits)
    have hlen : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => 33 * (p.1 + 1))
        encIn encUnary := by dsimp only [encIn]; polytime
    have hr : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2) encIn encBits :=
      (ComputableInPolyTime.snd encBits encBits).comp
        (ComputableInPolyTime.snd encUnary (encPair encBits encBits))
    have hpt : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => padOrTake (33 * (p.1 + 1)) p.2.2)
        encIn (encList encBool) :=
      (bits_encList_polyTime encBool).1.comp (computableInPolyTime_padOrTake.comp (hlen.prod hr))
    exact hpt.isPPTOn
  run_length κ _ r out hout := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    subst hout
    exact padOrTake_length (33 * (κ + 1)) r

theorem robCxModel_outLen (κ : ℕ) : robCxModel.outLen κ = 33 * (κ + 1) := rfl

theorem robCxModel_run (κ : ℕ) (prompt r : List Bool) :
    robCxModel.run κ prompt r = pure (padOrTake (33 * (κ + 1)) r) := rfl

lemma eval_robCxModel_sample (κ : ℕ) (prompt : List Bool) :
    ProbComp.eval (robCxModel.sample κ prompt) = BitString.uniformList (33 * (κ + 1)) := by
  simp only [GenerativeModel.eval_sample, robCxModel_outLen, robCxModel_run, ProbComp.eval_pure]
  conv_rhs => rw [← PMF.bind_pure (BitString.uniformList (33 * (κ + 1)))]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
  rw [padOrTake_of_length_eq (BitString.length_of_mem_support_uniformList hr)]

/-- `robCxModel` admits `1/16`-robust randomness recovery via `witnessRandRecover` with zero
failure probability. -/
theorem robCxModel_admitsRandRecovery :
    robCxModel.AdmitsRandRecovery witnessRandRecover (1 / 16) := by
  refine ⟨fun _ => 0, negligible_zero, fun κ prompt E => ?_⟩
  rw [← ENNReal.coe_le_coe, coe_randRecoveryFailProb_ennreal, ENNReal.coe_zero, nonpos_iff_eq_zero]
  simp only [robCxModel_outLen, robCxModel_run, witnessRandRecover_recover, pmf_norm,
    PMF.bind_apply, PMF.map_apply]
  refine tsum_eq_zero_iff.mpr fun r => ?_
  by_cases hr : r ∈ (BitString.uniformList (33 * (κ + 1))).support
  · rw [padOrTake_of_length_eq (BitString.length_of_mem_support_uniformList hr)]
    simp only [mul_eq_zero]
    right
    refine tsum_eq_zero_iff.mpr fun out' => ?_
    have hle : ENNReal.ofReal ((1 / 16 : ℚ) : ℝ) ≤
        ENNReal.ofReal ((2 * (1 / 16 : ℚ) : ℚ) : ℝ) :=
      ENNReal.ofReal_le_ofReal (by norm_num)
    by_cases hlt : relHammingDist out' r < ENNReal.ofReal ((1 / 16 : ℚ) : ℝ)
    · have hlt2 := lt_of_lt_of_le hlt hle
      simp only [hlt, hlt2, not_true_eq_false, and_false, decide_false, Bool.true_eq_false,
        ite_false]
    · simp only [hlt, false_and, decide_false, Bool.true_eq_false, ite_false]
  · rw [PMF.mem_support_iff, not_not] at hr; simp [hr]

/-! ### Output classifier `robCxClassifier` -/

/-- Output classifier on `33 * (κ + 1)`-bit strings `m = r ‖ v ‖ c₀`: outputs `[false]` iff
`v = G₁(r)` and `[true]` otherwise. -/
@[expose] def robCxClassifier (G₁ : List Bool → List Bool)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m)) :
    OutputClassifier encBool where
  attrLen _ := 1
  attrLen_polyTime := by polytime
  classify κ m :=
    if (G₁ (padOrTake (κ + 1) m) == padOrTake (16 * (κ + 1)) (m.drop (κ + 1))) then
      [false]
    else [true]
  classify_polyTime := by
    let encIn := encPair encUnary (encList encBool)
    have hκ : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) encIn encUnary := by
      dsimp only [encIn]; polytime
    have hm : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) encIn encBits :=
      (bits_encList_polyTime encBool).2.comp (ComputableInPolyTime.snd encUnary (encList encBool))
    have hκ1 : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 + 1) encIn encUnary :=
      ComputableInPolyTime.unary_add.comp (hκ.prod (ComputableInPolyTime.const 1))
    have h16 : ComputableInPolyTime (fun p : ℕ × List Bool => 16 * (p.1 + 1)) encIn encUnary :=
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 16).prod hκ1)
    have hr : ComputableInPolyTime (fun p : ℕ × List Bool => padOrTake (p.1 + 1) p.2)
        encIn encBits := computableInPolyTime_padOrTake.comp (hκ1.prod hm)
    have hG : ComputableInPolyTime (fun p : ℕ × List Bool => G₁ (padOrTake (p.1 + 1) p.2))
        encIn encBits := hG₁.polyTime.comp hr
    have hdrop : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.drop (p.1 + 1))
        encIn encBits := ComputableInPolyTime.bitsDropWithInput hm hκ1
    have hv : ComputableInPolyTime
        (fun p : ℕ × List Bool => padOrTake (16 * (p.1 + 1)) (p.2.drop (p.1 + 1)))
        encIn encBits := computableInPolyTime_padOrTake.comp (h16.prod hdrop)
    have hdec : ComputableInPolyTime
        (fun p : ℕ × List Bool =>
          G₁ (padOrTake (p.1 + 1) p.2) == padOrTake (16 * (p.1 + 1)) (p.2.drop (p.1 + 1)))
        encIn encBool := by
      have h := ComputableInPolyTime.decide_eq' hG hv
      convert h using 1
      funext p
      exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, decide_eq_true_eq])
    exact ComputableInPolyTime.ite hdec
      (ComputableInPolyTime.const [false]) (ComputableInPolyTime.const [true])
  classify_length _ m := by split_ifs <;> rfl

lemma robCxClassifier_classify_eq_false_iff (G₁ : List Bool → List Bool)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m))
    (κ : ℕ) (m : List Bool) :
    (robCxClassifier G₁ hG₁).classify κ m = [false] ↔
      G₁ (padOrTake (κ + 1) m) = padOrTake (16 * (κ + 1)) (m.drop (κ + 1)) := by
  unfold robCxClassifier
  dsimp only
  split_ifs with h
  · simpa [beq_iff_eq] using h
  · simp [beq_iff_eq] at h; simp [h]

lemma robCxClassifier_classify_eq_true_iff (G₁ : List Bool → List Bool)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m))
    (κ : ℕ) (m : List Bool) :
    (robCxClassifier G₁ hG₁).classify κ m = [true] ↔
      G₁ (padOrTake (κ + 1) m) ≠ padOrTake (16 * (κ + 1)) (m.drop (κ + 1)) := by
  unfold robCxClassifier
  dsimp only
  split_ifs with h
  · simp [beq_iff_eq] at h; simp [h]
  · simp [beq_iff_eq] at h; simp [h]

/-- On a uniform `33 * (κ + 1)`-bit sample from `robCxModel`, `robCxClassifier` outputs `[false]`
with probability exactly `2^{-(16 * (κ + 1))}`. -/
theorem robCxClassifier_prob_false (G₁ : List Bool → List Bool)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m))
    (κ : ℕ) (prompt : List Bool) :
    Game.succProbability ((ProbComp.eval (robCxModel.sample κ prompt)).map fun m =>
      decide ((robCxClassifier G₁ hG₁).classify κ m = [false])) =
      ((2 : ℝ≥0)⁻¹) ^ (16 * (κ + 1)) := by
  rw [eval_robCxModel_sample, ← ENNReal.coe_inj, Game.coe_succProbability_ennreal]
  have hsplit : BitString.uniformList (33 * (κ + 1)) =
      (BitString.uniformList (κ + 1)).bind fun r =>
        (BitString.uniformList (16 * (κ + 1))).bind fun v =>
          (BitString.uniformList (16 * (κ + 1))).map fun c₀ => r ++ (v ++ c₀) := by
    have h33 : 33 * (κ + 1) = (κ + 1) + (16 * (κ + 1) + 16 * (κ + 1)) := by omega
    rw [h33, BitString.uniformList_add]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
    rw [BitString.uniformList_add, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]
  rw [hsplit, PMF.map_bind]
  simp only [PMF.bind_apply]
  have hinner : ∀ r ∈ (BitString.uniformList (κ + 1)).support,
      (((BitString.uniformList (16 * (κ + 1))).bind fun v =>
        (BitString.uniformList (16 * (κ + 1))).map fun c₀ => r ++ (v ++ c₀)).map fun m =>
          decide ((robCxClassifier G₁ hG₁).classify κ m = [false])) true =
      (((2 : ℝ≥0)⁻¹) ^ (16 * (κ + 1)) : ℝ≥0∞) := by
    intro r hr
    have hrlen : r.length = κ + 1 := BitString.length_of_mem_support_uniformList hr
    have hG1len : (G₁ r).length = 16 * (κ + 1) := by rw [hG₁.length_eq, hrlen]; simp
    have hred : (((BitString.uniformList (16 * (κ + 1))).bind fun v =>
        (BitString.uniformList (16 * (κ + 1))).map fun c₀ => r ++ (v ++ c₀)).map fun m =>
          decide ((robCxClassifier G₁ hG₁).classify κ m = [false])) =
        (BitString.uniformList (16 * (κ + 1))).map fun v => decide (G₁ r = v) := by
      rw [PMF.map_bind, PMF.map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun v hv => ?_
      have hvlen : v.length = 16 * (κ + 1) := BitString.length_of_mem_support_uniformList hv
      rw [PMF.map_comp, PMF.map]
      have hconst : ∀ c₀, decide ((robCxClassifier G₁ hG₁).classify κ (r ++ (v ++ c₀)) = [false]) =
          decide (G₁ r = v) := fun c₀ => by
        have hdrop : (r ++ (v ++ c₀)).drop (κ + 1) = v ++ c₀ := by
          rw [List.drop_append_of_le_length (le_of_eq hrlen.symm),
            List.drop_eq_nil_of_le (le_of_eq hrlen), List.nil_append]
        rw [decide_eq_decide, robCxClassifier_classify_eq_false_iff,
          padOrTake_append_left hrlen, hdrop, padOrTake_append_left hvlen]
      simp only [Function.comp_def, hconst, PMF.bind_const]
    rw [hred, PMF.map_apply, tsum_eq_single (G₁ r)]
    · simp only [decide_true, ite_true, BitString.uniformList, PMF.map_apply]
      rw [tsum_eq_single (BitString.ofList (16 * (κ + 1)) (G₁ r))]
      · simp only [BitString.ofFn_ofList hG1len, ite_true, PMF.uniformOfFintype_apply,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        push_cast
        rw [ENNReal.inv_pow]
      · intro b hb
        have hne : G₁ r ≠ List.ofFn b := fun h => hb (by rw [h, BitString.ofList_ofFn])
        split_ifs with h
        · exact absurd h hne
        · rfl
    · intro v hv
      have : decide (G₁ r = v) = false := decide_eq_false (Ne.symm hv)
      simp [this]
  calc
    (∑' r, BitString.uniformList (κ + 1) r * _)
        = ∑' r, BitString.uniformList (κ + 1) r * (((2 : ℝ≥0)⁻¹) ^ (16 * (κ + 1)) : ℝ≥0∞) := by
          refine tsum_congr fun r => ?_
          by_cases hr : r ∈ (BitString.uniformList (κ + 1)).support
          · rw [hinner r hr]
          · rw [PMF.mem_support_iff, not_not] at hr; simp [hr]
    _ = (∑' r, BitString.uniformList (κ + 1) r) * (((2 : ℝ≥0)⁻¹) ^ (16 * (κ + 1)) : ℝ≥0∞) :=
          ENNReal.tsum_mul_right
    _ = (((2 : ℝ≥0)⁻¹) ^ (16 * (κ + 1)) : ℝ≥0∞) := by rw [PMF.tsum_coe, one_mul]
    _ = ↑(((2 : ℝ≥0)⁻¹) ^ (16 * (κ + 1))) := by push_cast; rfl

/-- `robCxClassifier` is `η`-consistent on `robCxModel` with `1 - η κ = 2 · 2^{-16(κ+1)}`
negligible. -/
theorem robCxClassifier_isConsistent (G₁ : List Bool → List Bool)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m)) :
    (robCxClassifier G₁ hG₁).IsConsistent robCxModel
      (fun κ => 1 - 2 * ((2 : ℝ≥0)⁻¹) ^ (16 * (κ + 1))) ∧
    Negligible (fun κ => 1 - (1 - 2 * ((2 : ℝ≥0)⁻¹) ^ (16 * (κ + 1)))) := by
  have hle1 : ∀ κ, 2 * ((2 : ℝ≥0)⁻¹) ^ (16 * (κ + 1)) ≤ 1 := fun κ => by
    have hpow : ((2 : ℝ≥0)⁻¹) ^ (16 * (κ + 1)) ≤ (2 : ℝ≥0)⁻¹ := by
      have h1 : 1 ≤ 16 * (κ + 1) := by omega
      calc
        ((2 : ℝ≥0)⁻¹) ^ (16 * (κ + 1)) ≤ ((2 : ℝ≥0)⁻¹) ^ 1 :=
          pow_le_pow_of_le_one zero_le (by norm_num) h1
        _ = (2 : ℝ≥0)⁻¹ := pow_one _
    calc
      2 * ((2 : ℝ≥0)⁻¹) ^ (16 * (κ + 1)) ≤ 2 * (2 : ℝ≥0)⁻¹ :=
        mul_le_mul_of_nonneg_left hpow zero_le
      _ = 1 := by norm_num
  constructor
  · intro κ prompt
    have hnot : Game.succProbability ((ProbComp.eval (robCxModel.sample κ prompt)).bind fun m =>
        (ProbComp.eval (robCxModel.sample κ prompt)).map fun m' =>
          decide ((robCxClassifier G₁ hG₁).classify κ m' ≠
            (robCxClassifier G₁ hG₁).classify κ m)) ≤
        2 * ((2 : ℝ≥0)⁻¹) ^ (16 * (κ + 1)) := by
      let μ := ProbComp.eval (robCxModel.sample κ prompt)
      let pFalse : ℝ≥0∞ :=
        (μ.map fun m => decide ((robCxClassifier G₁ hG₁).classify κ m = [false])) true
      have hpFalse : pFalse = (((2 : ℝ≥0)⁻¹) ^ (16 * (κ + 1)) : ℝ≥0∞) := by
        have h := congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (robCxClassifier_prob_false G₁ hG₁ κ prompt)
        simpa [pFalse, μ, Game.coe_succProbability_ennreal, ENNReal.inv_pow] using h
      rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
      have hpt : ∀ m m',
          (if true = decide ((robCxClassifier G₁ hG₁).classify κ m' ≠
              (robCxClassifier G₁ hG₁).classify κ m) then (1 : ℝ≥0∞) else 0) ≤
          (if true = decide ((robCxClassifier G₁ hG₁).classify κ m = [false]) then 1 else 0) +
          (if true = decide ((robCxClassifier G₁ hG₁).classify κ m' = [false]) then 1 else 0) := by
        intro m m'
        by_cases h1 : (robCxClassifier G₁ hG₁).classify κ m = [false]
        · by_cases h2 : (robCxClassifier G₁ hG₁).classify κ m' = [false] <;> simp [h1, h2]
        · by_cases h2 : (robCxClassifier G₁ hG₁).classify κ m' = [false]
          · simp [h1, h2, Ne.symm h1]
          · have h1t : (robCxClassifier G₁ hG₁).classify κ m = [true] := by
              rw [robCxClassifier_classify_eq_true_iff]
              exact fun heq => h1 ((robCxClassifier_classify_eq_false_iff G₁ hG₁ κ m).mpr heq)
            have h2t : (robCxClassifier G₁ hG₁).classify κ m' = [true] := by
              rw [robCxClassifier_classify_eq_true_iff]
              exact fun heq => h2 ((robCxClassifier_classify_eq_false_iff G₁ hG₁ κ m').mpr heq)
            simp [h1t, h2t]
      calc
        ((μ.bind fun m => μ.map fun m' =>
            decide ((robCxClassifier G₁ hG₁).classify κ m' ≠
              (robCxClassifier G₁ hG₁).classify κ m)) true)
            = ∑' m, μ m * ∑' m', μ m' *
                (if true = decide ((robCxClassifier G₁ hG₁).classify κ m' ≠
                    (robCxClassifier G₁ hG₁).classify κ m) then 1 else 0) := by
              simp only [PMF.bind_apply, PMF.map_apply, mul_ite, mul_one, mul_zero]
              refine tsum_congr fun m => congrArg (μ m * ·) (tsum_congr fun m' => ?_)
              split_ifs <;> rfl
        _ ≤ ∑' m, μ m * ∑' m', μ m' *
              ((if true = decide ((robCxClassifier G₁ hG₁).classify κ m = [false])
                  then 1 else 0) +
               (if true = decide ((robCxClassifier G₁ hG₁).classify κ m' = [false])
                  then 1 else 0)) :=
              tsum_le_tsum fun m => mul_le_mul_of_nonneg_left
                (tsum_le_tsum fun m' => mul_le_mul_of_nonneg_left (hpt m m') zero_le)
                zero_le
        _ = pFalse + pFalse := by
              have hpFalse_eq : (∑' m', μ m' *
                  (if true = decide ((robCxClassifier G₁ hG₁).classify κ m' = [false])
                    then (1 : ℝ≥0∞) else 0)) = pFalse := by
                simp only [pFalse, PMF.map_apply, mul_ite, mul_one, mul_zero]
                refine tsum_congr fun m' => ?_
                split_ifs <;> rfl
              have hinner (m : List Bool) :
                  (∑' m', μ m' *
                    ((if true = decide ((robCxClassifier G₁ hG₁).classify κ m = [false])
                        then (1 : ℝ≥0∞) else 0) +
                     (if true = decide ((robCxClassifier G₁ hG₁).classify κ m' = [false])
                        then 1 else 0))) =
                  (if true = decide ((robCxClassifier G₁ hG₁).classify κ m = [false])
                      then 1 else 0) + pFalse := by
                simp_rw [mul_add]
                rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, hpFalse_eq]
              simp_rw [hinner, mul_add]
              rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, hpFalse_eq]
        _ = ↑(2 * ((2 : ℝ≥0)⁻¹) ^ (16 * (κ + 1))) := by
              rw [hpFalse, ← two_mul]
              push_cast
              rfl
    have hcomp : (robCxClassifier G₁ hG₁).consistencyProb robCxModel κ prompt =
        1 - Game.succProbability ((ProbComp.eval (robCxModel.sample κ prompt)).bind fun m =>
          (ProbComp.eval (robCxModel.sample κ prompt)).map fun m' =>
            decide ((robCxClassifier G₁ hG₁).classify κ m' ≠
              (robCxClassifier G₁ hG₁).classify κ m)) := by
      have hmap :
          ((ProbComp.eval (robCxModel.sample κ prompt)).bind fun m =>
            (ProbComp.eval (robCxModel.sample κ prompt)).map fun m' =>
              decide ((robCxClassifier G₁ hG₁).classify κ m' ≠
                (robCxClassifier G₁ hG₁).classify κ m)) =
          ((ProbComp.eval (robCxModel.sample κ prompt)).bind fun m =>
            (ProbComp.eval (robCxModel.sample κ prompt)).map fun m' =>
              decide ((robCxClassifier G₁ hG₁).classify κ m' =
                (robCxClassifier G₁ hG₁).classify κ m)).map Bool.not := by
        simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, decide_not]
      rw [hmap, Game.succProbability_not, Game.failProbability_eq]
      exact (tsub_tsub_cancel_of_le (Game.succProbability_le_one _)).symm
    rw [hcomp]
    exact tsub_le_tsub_left hnot 1
  · have hbound : ∀ κ, 1 - (1 - 2 * ((2 : ℝ≥0)⁻¹) ^ (16 * (κ + 1))) ≤
        2 * ((2 : ℝ≥0)⁻¹) ^ (κ + 1) := fun κ => by
      rw [tsub_tsub_cancel_of_le (hle1 κ)]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      exact pow_le_pow_of_le_one zero_le (by norm_num) (by omega)
    exact negligible_of_le ((negligible_inv_pow_ge_two (b := 2) le_rfl).const_mul 2) hbound

/-! ### Information-theoretic `(1/16, 8^{-(κ+1)})`-adaptive adversarial robustness -/

/-- Cardinality of a Hamming ball of radius `3 * (κ + 1)` in `{0, 1}^{16 * (κ + 1)}`:
purely combinatorial `Fintype.prod_sum` bound using `6 ^ 16 ≤ 2 ^ 12 * 5 ^ 13`. -/
private lemma hammingBall_card_le (κ : ℕ) (u : BitString (16 * (κ + 1))) :
    (Finset.univ.filter fun v : BitString (16 * (κ + 1)) =>
      hammingDist u v ≤ 3 * (κ + 1)).card ≤ 2 ^ (12 * (κ + 1)) := by
  let L := 16 * (κ + 1)
  let K := 3 * (κ + 1)
  have hLK : L - K = 13 * (κ + 1) := by dsimp only [L, K]; omega
  have hweight : ∀ v : BitString L,
      5 ^ (L - hammingDist u v) = ∏ i : Fin L, (if v i = u i then (5 : ℕ) else 1) := by
    intro v
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    have hdisj : (Finset.univ.filter fun i : Fin L => v i = u i).card +
        (Finset.univ.filter fun i : Fin L => ¬ v i = u i).card = L := by
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      have h1 : ∀ i : Fin L, (if v i = u i then (1 : ℕ) else 0) +
          (if ¬ v i = u i then 1 else 0) = 1 := fun i => by by_cases h : v i = u i <;> simp [h]
      simp_rw [h1]
      simp
    have hhd : hammingDist u v = (Finset.univ.filter fun i : Fin L => ¬ v i = u i).card := by
      rw [hammingDist]
      congr 1
      ext i
      simp [ne_comm]
    omega
  have hsum : ∑ v : BitString L, 5 ^ (L - hammingDist u v) = 6 ^ L := by
    simp_rw [hweight]
    have hps := Fintype.prod_sum (fun (i : Fin L) (b : Bool) => if b = u i then (5 : ℕ) else 1)
    rw [← hps]
    have hfactor : ∀ i : Fin L, (∑ b : Bool, if b = u i then (5 : ℕ) else 1) = 6 := fun i => by
      cases u i <;> decide
    simp_rw [hfactor]
    simp
  have hball_mul :
      (Finset.univ.filter fun v : BitString L => hammingDist u v ≤ K).card * 5 ^ (L - K) ≤
      6 ^ L := by
    rw [← hsum, ← smul_eq_mul, ← Finset.sum_const]
    calc
      ∑ _v ∈ Finset.univ.filter (fun v : BitString L => hammingDist u v ≤ K), 5 ^ (L - K)
          ≤ ∑ v ∈ Finset.univ.filter (fun v : BitString L => hammingDist u v ≤ K),
              5 ^ (L - hammingDist u v) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hle : hammingDist u v ≤ K := (Finset.mem_filter.mp hv).2
            exact Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ ∑ v : BitString L, 5 ^ (L - hammingDist u v) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have h6 : 6 ^ L ≤ 2 ^ (12 * (κ + 1)) * 5 ^ (L - K) := by
    rw [hLK]
    calc
      6 ^ (16 * (κ + 1)) = (6 ^ 16) ^ (κ + 1) := by rw [pow_mul]
      _ ≤ (2 ^ 12 * 5 ^ 13) ^ (κ + 1) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (12 * (κ + 1)) * 5 ^ (13 * (κ + 1)) := by rw [mul_pow, ← pow_mul, ← pow_mul]
  exact Nat.le_of_mul_le_mul_right (hball_mul.trans h6) (Nat.pow_pos (by omega))

private lemma robCx_pow_cancel (κ : ℕ) :
    ((2 ^ (κ + 1) : ℕ) : ℝ≥0∞) *
      (((2 ^ (12 * (κ + 1)) : ℕ) : ℝ≥0∞) / ((2 ^ (16 * (κ + 1)) : ℕ) : ℝ≥0∞)) =
    (((8 : ℝ≥0)⁻¹) ^ (κ + 1) : ℝ≥0∞) := by
  have hpow16_nat : 2 ^ (16 * (κ + 1)) = 2 ^ (κ + 1) * 2 ^ (12 * (κ + 1)) * 8 ^ (κ + 1) := by
    calc
      2 ^ (16 * (κ + 1)) = 2 ^ (κ + 1) * 2 ^ (12 * (κ + 1)) * 2 ^ (3 * (κ + 1)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      _ = 2 ^ (κ + 1) * 2 ^ (12 * (κ + 1)) * 8 ^ (κ + 1) := by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
  have hpow16 : ((2 ^ (16 * (κ + 1)) : ℕ) : ℝ≥0∞) =
      ((2 ^ (κ + 1) : ℕ) : ℝ≥0∞) * ((2 ^ (12 * (κ + 1)) : ℕ) : ℝ≥0∞) *
      ((8 ^ (κ + 1) : ℕ) : ℝ≥0∞) := by
    rw [hpow16_nat]; push_cast; rfl
  have hne1 : ((2 ^ (κ + 1) : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hne2 : ((2 ^ (12 * (κ + 1)) : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hne12 : ((2 ^ (κ + 1) : ℕ) : ℝ≥0∞) * ((2 ^ (12 * (κ + 1)) : ℕ) : ℝ≥0∞) ≠ 0 :=
    mul_ne_zero hne1 hne2
  rw [hpow16, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl hne12) (Or.inl (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.natCast_ne_top _))),
    ENNReal.mul_inv (Or.inl hne1) (Or.inl (ENNReal.natCast_ne_top _))]
  have hc1 : ((2 ^ (κ + 1) : ℕ) : ℝ≥0∞) * ((2 ^ (κ + 1) : ℕ) : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel hne1 (ENNReal.natCast_ne_top _)
  have hc2 : ((2 ^ (12 * (κ + 1)) : ℕ) : ℝ≥0∞) * ((2 ^ (12 * (κ + 1)) : ℕ) : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel hne2 (ENNReal.natCast_ne_top _)
  calc
    ((2 ^ (κ + 1) : ℕ) : ℝ≥0∞) *
        (((2 ^ (12 * (κ + 1)) : ℕ) : ℝ≥0∞) *
          (((2 ^ (κ + 1) : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ (12 * (κ + 1)) : ℕ) : ℝ≥0∞)⁻¹ *
            ((8 ^ (κ + 1) : ℕ) : ℝ≥0∞)⁻¹))
        = (((2 ^ (κ + 1) : ℕ) : ℝ≥0∞) * ((2 ^ (κ + 1) : ℕ) : ℝ≥0∞)⁻¹) *
            (((2 ^ (12 * (κ + 1)) : ℕ) : ℝ≥0∞) * ((2 ^ (12 * (κ + 1)) : ℕ) : ℝ≥0∞)⁻¹) *
            ((8 ^ (κ + 1) : ℕ) : ℝ≥0∞)⁻¹ := by ring
    _ = ((8 ^ (κ + 1) : ℕ) : ℝ≥0∞)⁻¹ := by rw [hc1, hc2, one_mul, one_mul]
    _ = (((8 : ℝ≥0)⁻¹) ^ (κ + 1) : ℝ≥0∞) := by
      push_cast; rw [ENNReal.inv_pow, ENNReal.coe_inv (by norm_num)]; norm_num

/-- Probability that a uniform `33 * (κ + 1)`-bit output `m` has its `v`-block within Hamming
distance `3 * (κ + 1)` of `G₁(w)` for some `w ∈ {0, 1}^{κ + 1}` is at most `8^{-(κ + 1)}`. -/
private lemma robCx_prob_near_G1_le (G₁ : List Bool → List Bool)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m)) (κ : ℕ) :
    let bad (m : List Bool) : Bool :=
      decide (∃ w : BitString (κ + 1),
        countDiff (G₁ (List.ofFn w)) (padOrTake (16 * (κ + 1)) (m.drop (κ + 1))) ≤ 3 * (κ + 1))
    ((BitString.uniformList (33 * (κ + 1))).map bad) true ≤
      (((8 : ℝ≥0)⁻¹) ^ (κ + 1) : ℝ≥0∞) := by
  intro bad
  have hsplit : BitString.uniformList (33 * (κ + 1)) =
      (BitString.uniformList (κ + 1)).bind fun r =>
        (BitString.uniformList (16 * (κ + 1))).bind fun v =>
          (BitString.uniformList (16 * (κ + 1))).map fun c₀ => r ++ (v ++ c₀) := by
    have h33 : 33 * (κ + 1) = (κ + 1) + (16 * (κ + 1) + 16 * (κ + 1)) := by omega
    rw [h33, BitString.uniformList_add]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
    rw [BitString.uniformList_add, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]
  let badV (v : List Bool) : Bool :=
    decide (∃ w : BitString (κ + 1), countDiff (G₁ (List.ofFn w)) v ≤ 3 * (κ + 1))
  have hmarg : (BitString.uniformList (33 * (κ + 1))).map bad =
      (BitString.uniformList (16 * (κ + 1))).map badV := by
    rw [hsplit, PMF.map_bind]
    have hinner : ∀ r ∈ (BitString.uniformList (κ + 1)).support,
        (((BitString.uniformList (16 * (κ + 1))).bind fun v =>
          (BitString.uniformList (16 * (κ + 1))).map fun c₀ => r ++ (v ++ c₀)).map bad) =
        (BitString.uniformList (16 * (κ + 1))).map badV := by
      intro r hr
      have hrlen : r.length = κ + 1 := BitString.length_of_mem_support_uniformList hr
      rw [PMF.map_bind, PMF.map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun v hv => ?_
      have hvlen : v.length = 16 * (κ + 1) := BitString.length_of_mem_support_uniformList hv
      rw [PMF.map_comp, PMF.map]
      have hEq : ∀ c₀, bad (r ++ (v ++ c₀)) = badV v := fun c₀ => by
        have hdrop : (r ++ (v ++ c₀)).drop (κ + 1) = v ++ c₀ := by
          rw [List.drop_append_of_le_length (le_of_eq hrlen.symm),
            List.drop_eq_nil_of_le (le_of_eq hrlen), List.nil_append]
        simp only [bad, badV, hdrop, padOrTake_append_left hvlen]
      simp only [Function.comp_def, hEq, PMF.bind_const]
    calc
      (BitString.uniformList (κ + 1)).bind _
          = (BitString.uniformList (κ + 1)).bind (fun _ =>
              (BitString.uniformList (16 * (κ + 1))).map badV) :=
            Probability.PMF.bind_congr_on_support _ _ _ hinner
      _ = (BitString.uniformList (16 * (κ + 1))).map badV := PMF.bind_const _ _
  rw [hmarg, BitString.uniformList, PMF.map_comp, PMF.map_apply]
  have hpt : ∀ v : BitString (16 * (κ + 1)),
      (if true = badV (List.ofFn v) then (1 : ℝ≥0∞) else 0) ≤
      ∑ w : BitString (κ + 1),
        if countDiff (G₁ (List.ofFn w)) (List.ofFn v) ≤ 3 * (κ + 1) then (1 : ℝ≥0∞) else 0 := by
    intro v
    by_cases hex : ∃ w : BitString (κ + 1),
        countDiff (G₁ (List.ofFn w)) (List.ofFn v) ≤ 3 * (κ + 1)
    · obtain ⟨w₀, hw₀⟩ := hex
      have h1 : (1 : ℝ≥0∞) =
          (if countDiff (G₁ (List.ofFn w₀)) (List.ofFn v) ≤ 3 * (κ + 1) then 1 else 0) :=
        (ite_eq_left_iff.mpr fun h => absurd hw₀ h).symm
      rw [show badV (List.ofFn v) = true from decide_eq_true ⟨w₀, hw₀⟩,
        ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      conv_lhs => rw [h1]
      exact Finset.single_le_sum (f := fun w : BitString (κ + 1) =>
        if countDiff (G₁ (List.ofFn w)) (List.ofFn v) ≤ 3 * (κ + 1) then (1 : ℝ≥0∞) else 0)
        (fun _ _ => zero_le) (Finset.mem_univ w₀)
    · rw [show badV (List.ofFn v) = false from decide_eq_false hex]
      simp
  have hsingle (w : BitString (κ + 1)) :
      (∑ v : BitString (16 * (κ + 1)),
        (PMF.uniformOfFintype (BitString (16 * (κ + 1)))) v *
          (if countDiff (G₁ (List.ofFn w)) (List.ofFn v) ≤ 3 * (κ + 1) then (1 : ℝ≥0∞) else 0)) ≤
      ((2 ^ (12 * (κ + 1)) : ℕ) : ℝ≥0∞) / ((2 ^ (16 * (κ + 1)) : ℕ) : ℝ≥0∞) := by
    let u : BitString (16 * (κ + 1)) := BitString.ofList (16 * (κ + 1)) (G₁ (List.ofFn w))
    have hulen : (G₁ (List.ofFn w)).length = 16 * (κ + 1) := by
      rw [hG₁.length_eq, List.length_ofFn]; simp
    have hu_eq : List.ofFn u = G₁ (List.ofFn w) := BitString.ofFn_ofList hulen
    have hcd_eq : ∀ v : BitString (16 * (κ + 1)),
        countDiff (G₁ (List.ofFn w)) (List.ofFn v) = hammingDist u v := fun v => by
      rw [← hu_eq, countDiff_eq_hammingDist (by simp)]
      rw [hammingDist, hammingDist]
      refine Finset.card_bij (fun i _ => i.cast List.length_ofFn) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simp only [Fin.getElem_fin, List.getElem_ofFn, Fin.val_cast] at hi
        exact hi
      · intro i₁ _ i₂ _ heq
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro j hj
        refine ⟨j.cast List.length_ofFn.symm, ?_, by ext; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        simp only [Fin.getElem_fin, List.getElem_ofFn, Fin.val_cast]
        exact hj
    simp_rw [hcd_eq, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    rw [← Finset.mul_sum, Finset.sum_boole, div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    exact_mod_cast hammingBall_card_le κ u
  rw [tsum_fintype]
  refine (Finset.sum_le_sum (g := fun v : BitString (16 * (κ + 1)) =>
      (PMF.uniformOfFintype (BitString (16 * (κ + 1)))) v *
        if true = badV (List.ofFn v) then 1 else 0) fun v _ => ?_).trans ?_
  · dsimp only [Function.comp_def]
    split_ifs
    · exact le_of_eq (mul_one _).symm
    · exact le_of_eq (mul_zero _).symm
  · calc
      (∑ v : BitString (16 * (κ + 1)),
          (PMF.uniformOfFintype (BitString (16 * (κ + 1)))) v *
            if true = badV (List.ofFn v) then 1 else 0)
          ≤ ∑ v : BitString (16 * (κ + 1)),
            (PMF.uniformOfFintype (BitString (16 * (κ + 1)))) v *
              ∑ w : BitString (κ + 1),
                if countDiff (G₁ (List.ofFn w)) (List.ofFn v) ≤ 3 * (κ + 1) then 1 else 0 :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hpt v) zero_le
      _ = ∑ w : BitString (κ + 1), ∑ v : BitString (16 * (κ + 1)),
            (PMF.uniformOfFintype (BitString (16 * (κ + 1)))) v *
              if countDiff (G₁ (List.ofFn w)) (List.ofFn v) ≤ 3 * (κ + 1) then 1 else 0 := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
      _ ≤ ∑ _w : BitString (κ + 1),
            ((2 ^ (12 * (κ + 1)) : ℕ) : ℝ≥0∞) / ((2 ^ (16 * (κ + 1)) : ℕ) : ℝ≥0∞) :=
            Finset.sum_le_sum fun w _ => hsingle w
      _ = (((8 : ℝ≥0)⁻¹) ^ (κ + 1) : ℝ≥0∞) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul]
            exact robCx_pow_cancel κ

/-- `robCxClassifier` is `(1/16, 8^{-(κ+1)})`-adaptively adversarially robust on `robCxModel`
(information-theoretically against every oracle adversary), and `8^{-(κ+1)}` is negligible. -/
theorem robCxClassifier_isAdaptiveAdversariallyRobust (G₁ : List Bool → List Bool)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m)) :
    (robCxClassifier G₁ hG₁).IsAdaptiveAdversariallyRobust robCxModel (1 / 16)
      (fun κ => ((8 : ℝ≥0)⁻¹) ^ (κ + 1)) ∧
    Negligible (fun κ => ((8 : ℝ≥0)⁻¹) ^ (κ + 1)) := by
  refine ⟨?_, negligible_inv_pow_ge_two (b := 8) (by omega)⟩
  intro adv _ κ
  let bad (m : List Bool) : Bool :=
    decide (∃ w : BitString (κ + 1),
      countDiff (G₁ (List.ofFn w)) (padOrTake (16 * (κ + 1)) (m.drop (κ + 1))) ≤ 3 * (κ + 1))
  let win (m' : List Bool) (s : Option (List Bool)) : Bool :=
    match s with
    | none => false
    | some m =>
      decide ((robCxClassifier G₁ hG₁).classify κ m' ≠ (robCxClassifier G₁ hG₁).classify κ m ∧
        relHammingDist m' m < ENNReal.ofReal ((1 / 16 : ℚ) : ℝ))
  have hwin_imp_bad : ∀ m' m, m.length = 33 * (κ + 1) → win m' (some m) = true → bad m = true := by
    intro m' m hmlen hwin
    simp only [win, decide_eq_true_eq] at hwin
    rcases hwin with ⟨hneq, hdist⟩
    have hltBool : relHammingDistLtBool m' m (1 / 16) = true :=
      (relHammingDistLtBool_eq_true_iff m' m (by norm_num)).mpr hdist
    rw [relHammingDistLtBool_eq_true_iff_countDiff] at hltBool
    have hm'len : m'.length = 33 * (κ + 1) := hltBool.1.trans hmlen
    have hcd_le : countDiff m' m ≤ 3 * (κ + 1) := by
      rcases hltBool.2 with h0 | hcd
      · omega
      · have hden : ((1 / 16 : ℚ).den) = 16 := by norm_num
        have hnum : ((1 / 16 : ℚ).num.toNat) = 1 := by norm_num
        rw [hden, hnum, hm'len] at hcd
        omega
    -- Either `classify m = [false]` or `classify m' = [false]`.
    by_cases hmF : (robCxClassifier G₁ hG₁).classify κ m = [false]
    · rw [robCxClassifier_classify_eq_false_iff] at hmF
      refine decide_eq_true ⟨BitString.ofList (κ + 1) (padOrTake (κ + 1) m), ?_⟩
      rw [BitString.ofFn_ofList (padOrTake_length (κ + 1) m), hmF, countDiff_self]
      exact Nat.zero_le _
    · have hm'F : (robCxClassifier G₁ hG₁).classify κ m' = [false] := by
        by_contra hne
        have h1 : (robCxClassifier G₁ hG₁).classify κ m = [true] :=
          (robCxClassifier_classify_eq_true_iff G₁ hG₁ κ m).mpr fun heq =>
            hmF ((robCxClassifier_classify_eq_false_iff G₁ hG₁ κ m).mpr heq)
        have h2 : (robCxClassifier G₁ hG₁).classify κ m' = [true] :=
          (robCxClassifier_classify_eq_true_iff G₁ hG₁ κ m').mpr fun heq =>
            hne ((robCxClassifier_classify_eq_false_iff G₁ hG₁ κ m').mpr heq)
        exact hneq (h2.trans h1.symm)
      rw [robCxClassifier_classify_eq_false_iff] at hm'F
      refine decide_eq_true ⟨BitString.ofList (κ + 1) (padOrTake (κ + 1) m'), ?_⟩
      rw [BitString.ofFn_ofList (padOrTake_length (κ + 1) m'), hm'F]
      have hdrop_m' : 16 * (κ + 1) ≤ (m'.drop (κ + 1)).length := by simp [hm'len]; omega
      have hdrop_m : 16 * (κ + 1) ≤ (m.drop (κ + 1)).length := by simp [hmlen]; omega
      rw [padOrTake_of_le_length hdrop_m', padOrTake_of_le_length hdrop_m]
      exact ((countDiff_take_le _ _ _).trans (countDiff_drop_le _ _ _)).trans hcd_le
  -- Eager-sampling simulation: draw `m ← uniformList (33 * (κ + 1))` up front.
  let oracle (q : Unit × List Bool) (s : Option (List Bool)) :
      PMF (List Bool × Option (List Bool)) :=
    ProbComp.eval ((OutputClassifier.oneTimeModelHandler robCxModel κ q).run s)
  let oracle' (_q : Unit × List Bool) (st : Bool × List Bool) :
      PMF (List Bool × (Bool × List Bool)) :=
    if st.1 then PMF.pure ([], (true, st.2)) else PMF.pure (encList encBool st.2, (true, st.2))
  let relate : Option (List Bool) → PMF (Bool × List Bool)
    | none => (BitString.uniformList (33 * (κ + 1))).map fun m => (false, m)
    | some m => PMF.pure (true, m)
  have hsim := ProbOracleComp.runWith_simulation
    (oracle := oracle) (oracle' := oracle') (relate := relate)
    (step := by
      intro q s
      cases s with
      | none =>
        simp only [oracle, StateT.run, OutputClassifier.oneTimeModelHandler_none, pmf_norm,
          eval_robCxModel_sample, relate, Function.comp_def, oracle',
          Bool.false_eq_true, ite_false, PMF.map]
      | some m =>
        simp [oracle, StateT.run, OutputClassifier.oneTimeModelHandler_some, pmf_norm, relate,
          oracle'])
    (program := adv κ []) (s := none)
  have hinv_m : ∀ (m : List Bool) (b : Bool) (out' : List Bool) (st' : Bool × List Bool),
      (out', st') ∈ (ProbOracleComp.runWith oracle' (adv κ []) (b, m)).support → st'.2 = m := by
    intro m b out' st' hmem
    exact ProbOracleComp.runWith_invariant (oracle := oracle')
      (invariant := fun st : Bool × List Bool => st.2 = m)
      (step := by
        intro q st hst a st' hmem'
        dsimp only [oracle'] at hmem'
        split_ifs at hmem' <;> simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem' <;>
          rcases hmem' with ⟨_, rfl⟩ <;> exact hst)
      (program := adv κ []) (s := (b, m)) rfl out' st' hmem
  have hinv_len : ∀ out' s',
      (out', s') ∈ (ProbOracleComp.runWith oracle (adv κ []) none).support →
      ∀ m, s' = some m → m.length = 33 * (κ + 1) := by
    intro out' s' hmem
    exact ProbOracleComp.runWith_invariant (oracle := oracle)
      (invariant := fun s : Option (List Bool) => ∀ m, s = some m → m.length = 33 * (κ + 1))
      (step := by
        intro q s hs a s' hmem'
        cases s with
        | none =>
          simp only [oracle, StateT.run, OutputClassifier.oneTimeModelHandler_none, pmf_norm,
            eval_robCxModel_sample, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem'
          rcases hmem' with ⟨m₀, hm₀, hEq⟩
          rcases Prod.mk.inj hEq with ⟨_, rfl⟩
          intro m hm; cases hm
          exact BitString.length_of_mem_support_uniformList hm₀
        | some m₀ =>
          simp only [oracle, StateT.run, OutputClassifier.oneTimeModelHandler_some, pmf_norm,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem'
          rcases hmem' with ⟨_, rfl⟩
          exact hs)
      (program := adv κ []) (s := none) (fun _ h => by cases h) out' s' hmem
  -- Relate `adaptiveAdvRobustGame` to `ProbOracleComp.runWith oracle` and bound by `bad m`.
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
  have hgame : ProbComp.eval ((robCxClassifier G₁ hG₁).adaptiveAdvRobustGame robCxModel (1 / 16)
      adv κ) =
      (ProbOracleComp.runWith oracle (adv κ []) none).map (fun p => win p.1 p.2) := by
    simp only [OutputClassifier.eval_adaptiveAdvRobustGame, eval_run_interpret_probComp, PMF.map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨m', s⟩ _ => ?_
    cases s <;> simp [win]
  rw [hgame]
  have hle_rhs :
      ((ProbOracleComp.runWith oracle (adv κ []) none).map (fun p => win p.1 p.2)) true ≤
      (((ProbOracleComp.runWith oracle (adv κ []) none).bind fun p =>
        (relate p.2).map fun st' => (p.1, st')).map fun q => bad q.2.2) true := by
    rw [PMF.map_apply, PMF.map_bind, PMF.bind_apply]
    refine tsum_le_tsum fun p => ?_
    by_cases hp : p ∈ (ProbOracleComp.runWith oracle (adv κ []) none).support
    · cases hs : p.2 with
      | none => simp [win]
      | some m =>
        have hmlen : m.length = 33 * (κ + 1) := hinv_len p.1 p.2 hp m hs
        simp only [relate, PMF.pure_map, PMF.pure_apply]
        by_cases hw : win p.1 (some m) = true
        · have hb := hwin_imp_bad p.1 m hmlen hw
          simp [hw, hb]
        · simp [hw]
    · rw [PMF.mem_support_iff, not_not] at hp; simp [hp]
  have hrhs_eq :
      (((ProbOracleComp.runWith oracle (adv κ []) none).bind fun p =>
        (relate p.2).map fun st' => (p.1, st')).map fun q => bad q.2.2) =
      (BitString.uniformList (33 * (κ + 1))).map bad := by
    have hsim' :
        ((ProbOracleComp.runWith oracle (adv κ []) none).bind fun p =>
          (relate p.2).map fun st' => (p.1, st')) =
        (BitString.uniformList (33 * (κ + 1))).bind fun m =>
          ProbOracleComp.runWith oracle' (adv κ []) (false, m) := by
      simpa [relate, PMF.bind_map, Function.comp_def] using hsim
    rw [hsim', PMF.map_bind, PMF.map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun m _ => ?_
    rw [PMF.map]
    calc
      (ProbOracleComp.runWith oracle' (adv κ []) (false, m)).bind (PMF.pure ∘ fun q => bad q.2.2)
          = (ProbOracleComp.runWith oracle' (adv κ []) (false, m)).bind
              (fun _ => PMF.pure (bad m)) := by
            refine Probability.PMF.bind_congr_on_support _ _ _ fun q hq => ?_
            simp only [Function.comp_def, hinv_m m false q.1 q.2 hq]
      _ = PMF.pure (bad m) := PMF.bind_const _ _
  calc
    ((ProbOracleComp.runWith oracle (adv κ []) none).map (fun p => win p.1 p.2)) true
        ≤ ((BitString.uniformList (33 * (κ + 1))).map bad) true := by
          rw [← hrhs_eq]; exact hle_rhs
    _ ≤ (((8 : ℝ≥0)⁻¹) ^ (κ + 1) : ℝ≥0∞) := robCx_prob_near_G1_le G₁ hG₁ κ

/-! ### Trapdoored Secret-Key PRC `robCxPRC` -/

/-- Trapdoored secret-key PRC built from an underlying PRC `P₀` (with `P₀.codeLen κ = 16*(κ+1)`),
a PRF `F_prf`, and a PRG `G₁` with stretch `m ↦ if m = 0 then 1 else 16 * m`:
* `gen κ seed = k_mask ‖ P₀.gen κ seed₀` where `k_mask` has length `κ + 1` and `seed₀` has length
  `P₀.randLen κ`;
* `encode κ sk` samples `r ← {0,1}^{κ+1}` and `c₀ ← P₀.encode κ sk₀` and outputs
  `r ‖ G₁(F_prf(k_mask, r)) ‖ c₀`;
* `decode κ sk word = P₀.decode κ (sk.drop (κ + 1)) (word.drop (17 * (κ + 1)))`. -/
@[expose] noncomputable def robCxPRC (P₀ : SecretKeyPRC)
    (F_prf : List Bool → List Bool → List Bool)
    (G₁ : List Bool → List Bool)
    (hPRF : PseudorandomFunction F_prf)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m))
    (hP₀Code : ∀ κ, P₀.codeLen κ = 16 * (κ + 1)) : SecretKeyPRC where
  randLen κ := P₀.randLen κ + (κ + 1)
  randLen_polyTime := by
    have h0 := P₀.randLen_polyTime
    polytime
  keyLen κ := (κ + 1) + P₀.keyLen κ
  keyLen_polyTime := by
    have h0 := P₀.keyLen_polyTime
    polytime
  codeLen κ := 33 * (κ + 1)
  codeLen_polyTime := by polytime
  codeLen_pos κ := by omega
  gen κ seed :=
    padOrTake (κ + 1) (seed.drop (P₀.randLen κ)) ++ P₀.gen κ (seed.take (P₀.randLen κ))
  gen_polyTime := by
    let encIn := encPair encUnary encBits
    have hκ : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) encIn encUnary := by
      dsimp only [encIn]; polytime
    have hseed : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) encIn encBits := by
      dsimp only [encIn]; polytime
    have hκ1 : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 + 1) encIn encUnary :=
      ComputableInPolyTime.unary_add.comp (hκ.prod (ComputableInPolyTime.const 1))
    have hrlen : ComputableInPolyTime (fun p : ℕ × List Bool => P₀.randLen p.1) encIn encUnary :=
      P₀.randLen_polyTime.comp hκ
    have hdrop : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.drop (P₀.randLen p.1))
        encIn encBits := ComputableInPolyTime.bitsDropWithInput hseed hrlen
    have hkmask : ComputableInPolyTime
        (fun p : ℕ × List Bool => padOrTake (p.1 + 1) (p.2.drop (P₀.randLen p.1)))
        encIn encBits := computableInPolyTime_padOrTake.comp (hκ1.prod hdrop)
    have htake : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.take (P₀.randLen p.1))
        encIn encBits := ComputableInPolyTime.bitsTakeWithInput hseed hrlen
    have hsk0 : ComputableInPolyTime
        (fun p : ℕ × List Bool => P₀.gen p.1 (p.2.take (P₀.randLen p.1)))
        encIn encBits := P₀.gen_polyTime.comp (hκ.prod htake)
    exact ComputableInPolyTime.bitsAppend hkmask hsk0
  gen_length κ seed hlen := by
    have htake : (seed.take (P₀.randLen κ)).length = P₀.randLen κ := by simp [hlen]
    simp [padOrTake_length, P₀.gen_length κ _ htake]
  encode κ sk := do
    let r ← BitString.sampleList (κ + 1)
    let c₀ ← P₀.encode κ (sk.drop (κ + 1))
    return r ++ G₁ (F_prf (padOrTake (κ + 1) sk) r) ++ c₀
  encode_ppt := by
    let encIn := encPair encUnary encBits
    have hκ : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) encIn encUnary := by
      dsimp only [encIn]; polytime
    have hsk : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) encIn encBits := by
      dsimp only [encIn]; polytime
    have hκ1 : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 + 1) encIn encUnary :=
      ComputableInPolyTime.unary_add.comp (hκ.prod (ComputableInPolyTime.const 1))
    have hsr : IsPPTOn encIn encBits (fun p : ℕ × List Bool => BitString.sampleList (p.1 + 1)) :=
      isPPTOn_sampleList.preprocess hκ1
    have hsc0 : IsPPTOn (encPair encIn encBits) encBits
        (fun q : (ℕ × List Bool) × List Bool => P₀.encode q.1.1 (q.1.2.drop (q.1.1 + 1))) := by
      have harg : ComputableInPolyTime
          (fun q : (ℕ × List Bool) × List Bool => (q.1.1, q.1.2.drop (q.1.1 + 1)))
          (encPair encIn encBits) (encPair encUnary encBits) := by
        have hqκ : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => q.1.1)
            (encPair encIn encBits) encUnary :=
          hκ.comp (ComputableInPolyTime.fst encIn encBits)
        have hqsk : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => q.1.2)
            (encPair encIn encBits) encBits :=
          hsk.comp (ComputableInPolyTime.fst encIn encBits)
        have hqκ1 : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => q.1.1 + 1)
            (encPair encIn encBits) encUnary :=
          hκ1.comp (ComputableInPolyTime.fst encIn encBits)
        exact hqκ.prod (ComputableInPolyTime.bitsDropWithInput hqsk hqκ1)
      exact P₀.encode_ppt.preprocess harg
    have hfin : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × List Bool =>
          q.1.2 ++ G₁ (F_prf (padOrTake (q.1.1.1 + 1) q.1.1.2) q.1.2) ++ q.2)
        (encPair (encPair encIn encBits) encBits) encBits := by
      let enc3 := encPair (encPair encIn encBits) encBits
      have hq1 : ComputableInPolyTime
          (fun q : ((ℕ × List Bool) × List Bool) × List Bool => q.1.1) enc3 encIn :=
        (ComputableInPolyTime.fst encIn encBits).comp
          (ComputableInPolyTime.fst (encPair encIn encBits) encBits)
      have hqr : ComputableInPolyTime
          (fun q : ((ℕ × List Bool) × List Bool) × List Bool => q.1.2) enc3 encBits :=
        (ComputableInPolyTime.snd encIn encBits).comp
          (ComputableInPolyTime.fst (encPair encIn encBits) encBits)
      have hqc0 : ComputableInPolyTime
          (fun q : ((ℕ × List Bool) × List Bool) × List Bool => q.2) enc3 encBits :=
        ComputableInPolyTime.snd (encPair encIn encBits) encBits
      have hkm : ComputableInPolyTime
          (fun q : ((ℕ × List Bool) × List Bool) × List Bool =>
            padOrTake (q.1.1.1 + 1) q.1.1.2) enc3 encBits :=
        computableInPolyTime_padOrTake.comp ((hκ1.comp hq1).prod (hsk.comp hq1))
      have hw : ComputableInPolyTime
          (fun q : ((ℕ × List Bool) × List Bool) × List Bool =>
            F_prf (padOrTake (q.1.1.1 + 1) q.1.1.2) q.1.2) enc3 encBits :=
        hPRF.polyTime.comp (hkm.prod hqr)
      have hv : ComputableInPolyTime
          (fun q : ((ℕ × List Bool) × List Bool) × List Bool =>
            G₁ (F_prf (padOrTake (q.1.1.1 + 1) q.1.1.2) q.1.2)) enc3 encBits :=
        hG₁.polyTime.comp hw
      exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend hqr hv) hqc0
    exact hsr.bind_with (hsc0.bind_with hfin.isPPTOn)
  encode_length κ sk c hc := by
    simp only [pmf_norm, BitString.eval_sampleList, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hc
    rcases hc with ⟨r, hr, c₀, hc₀, rfl⟩
    have hrlen : r.length = κ + 1 := BitString.length_of_mem_support_uniformList hr
    have hkm : (padOrTake (κ + 1) sk).length = κ + 1 := padOrTake_length (κ + 1) sk
    have hw : (F_prf (padOrTake (κ + 1) sk) r).length = κ + 1 := by
      have h := hPRF.length_eq (padOrTake (κ + 1) sk) r (by simp [hkm, hrlen])
      simpa [hkm] using h
    have hv : (G₁ (F_prf (padOrTake (κ + 1) sk) r)).length = 16 * (κ + 1) := by
      rw [hG₁.length_eq, hw]; simp
    have hc₀len : c₀.length = 16 * (κ + 1) := (P₀.encode_length κ _ c₀ hc₀).trans (hP₀Code κ)
    simp only [List.length_append, hrlen, hv, hc₀len]
    omega
  decode κ sk word := P₀.decode κ (sk.drop (κ + 1)) (word.drop (17 * (κ + 1)))
  decode_polyTime := by
    let encIn := encPair encUnary (encPair encBits encBits)
    have hκ : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.1) encIn encUnary := by
      dsimp only [encIn]; polytime
    have hsk : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.1) encIn encBits :=
      (ComputableInPolyTime.fst encBits encBits).comp
        (ComputableInPolyTime.snd encUnary (encPair encBits encBits))
    have hw : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2) encIn encBits :=
      (ComputableInPolyTime.snd encBits encBits).comp
        (ComputableInPolyTime.snd encUnary (encPair encBits encBits))
    have hκ1 : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.1 + 1)
        encIn encUnary :=
      ComputableInPolyTime.unary_add.comp (hκ.prod (ComputableInPolyTime.const 1))
    have h17 : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => 17 * (p.1 + 1))
        encIn encUnary :=
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 17).prod hκ1)
    have hsk0 := ComputableInPolyTime.bitsDropWithInput hsk hκ1
    have hw0 := ComputableInPolyTime.bitsDropWithInput hw h17
    exact P₀.decode_polyTime.comp (hκ.prod (hsk0.prod hw0))

theorem robCxPRC_codeLen (P₀ : SecretKeyPRC) (F_prf : List Bool → List Bool → List Bool)
    (G₁ : List Bool → List Bool) (hPRF : PseudorandomFunction F_prf)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m))
    (hP₀Code : ∀ κ, P₀.codeLen κ = 16 * (κ + 1)) (κ : ℕ) :
    (robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).codeLen κ = 33 * (κ + 1) := rfl

theorem robCxPRC_gen (P₀ : SecretKeyPRC) (F_prf : List Bool → List Bool → List Bool)
    (G₁ : List Bool → List Bool) (hPRF : PseudorandomFunction F_prf)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m))
    (hP₀Code : ∀ κ, P₀.codeLen κ = 16 * (κ + 1)) (κ : ℕ) (seed : List Bool) :
    (robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).gen κ seed =
      padOrTake (κ + 1) (seed.drop (P₀.randLen κ)) ++
        P₀.gen κ (seed.take (P₀.randLen κ)) := rfl

theorem robCxPRC_decode (P₀ : SecretKeyPRC) (F_prf : List Bool → List Bool → List Bool)
    (G₁ : List Bool → List Bool) (hPRF : PseudorandomFunction F_prf)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m))
    (hP₀Code : ∀ κ, P₀.codeLen κ = 16 * (κ + 1)) (κ : ℕ) (sk word : List Bool) :
    (robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).decode κ sk word =
      P₀.decode κ (sk.drop (κ + 1)) (word.drop (17 * (κ + 1))) := rfl

theorem eval_robCxPRC_encode (P₀ : SecretKeyPRC) (F_prf : List Bool → List Bool → List Bool)
    (G₁ : List Bool → List Bool) (hPRF : PseudorandomFunction F_prf)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m))
    (hP₀Code : ∀ κ, P₀.codeLen κ = 16 * (κ + 1)) (κ : ℕ) (sk : List Bool) :
    ProbComp.eval ((robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).encode κ sk) =
      (BitString.uniformList (κ + 1)).bind fun r =>
        (ProbComp.eval (P₀.encode κ (sk.drop (κ + 1)))).map fun c₀ =>
          r ++ G₁ (F_prf (padOrTake (κ + 1) sk) r) ++ c₀ := by
  simp [robCxPRC, pmf_norm, BitString.eval_sampleList, PMF.map, Function.comp_def]

/-- Distribution of `robCxPRC.genKey κ`: independent uniform `k_mask ∈ {0,1}^{κ+1}` and
`sk₀ ← P₀.genKey κ`, concatenated as `k_mask ++ sk₀`. -/
lemma eval_robCxPRC_genKey (P₀ : SecretKeyPRC)
    (F_prf : List Bool → List Bool → List Bool)
    (G₁ : List Bool → List Bool)
    (hPRF : PseudorandomFunction F_prf)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m))
    (hP₀Code : ∀ κ, P₀.codeLen κ = 16 * (κ + 1)) (κ : ℕ) :
    ProbComp.eval ((robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).genKey κ) =
      (BitString.uniformList (κ + 1)).bind fun k_mask =>
        (ProbComp.eval (P₀.genKey κ)).map fun sk₀ => k_mask ++ sk₀ := by
  simp only [SecretKeyPRC.eval_genKey, robCxPRC, pmf_norm, PMF.map, Function.comp_def]
  rw [BitString.uniformList_bind_split (P₀.randLen κ) (κ + 1) (fun s₀ km =>
    PMF.pure (padOrTake (κ + 1) km ++ P₀.gen κ s₀))]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun km hkm => ?_
  rw [padOrTake_of_length_eq (BitString.length_of_mem_support_uniformList hkm)]

/-- Soundness of `robCxPRC` follows directly from `P₀.IsSound`. -/
theorem robCxPRC_isSound (P₀ : SecretKeyPRC)
    (F_prf : List Bool → List Bool → List Bool)
    (G₁ : List Bool → List Bool)
    (hPRF : PseudorandomFunction F_prf)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m))
    (hP₀Code : ∀ κ, P₀.codeLen κ = 16 * (κ + 1))
    (hP₀Sound : P₀.IsSound) :
    (robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).IsSound := by
  rcases hP₀Sound with ⟨ε, hε, hbound⟩
  refine ⟨ε, hε, fun κ c => ?_⟩
  have heq : (robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).soundFailProb κ c =
      P₀.soundFailProb κ (c.drop (17 * (κ + 1))) := by
    apply ENNReal.coe_inj.mp
    rw [SecretKeyPRC.coe_soundFailProb_ennreal, SecretKeyPRC.coe_soundFailProb_ennreal]
    congr 1
    rw [eval_robCxPRC_genKey, PMF.map_bind]
    have hinner : ∀ km ∈ (BitString.uniformList (κ + 1)).support,
        (((ProbComp.eval (P₀.genKey κ)).map fun sk₀ => km ++ sk₀).map fun sk =>
          (robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).decode κ sk c) =
        (ProbComp.eval (P₀.genKey κ)).map fun sk₀ => P₀.decode κ sk₀ (c.drop (17 * (κ + 1))) := by
      intro km hkm
      have hkmlen : km.length = κ + 1 := BitString.length_of_mem_support_uniformList hkm
      rw [PMF.map_comp]
      refine Probability.PMF.map_congr_on_support _ _ _ fun sk₀ _ => ?_
      have hdrop : (km ++ sk₀).drop (κ + 1) = sk₀ := by
        rw [List.drop_append_of_le_length (le_of_eq hkmlen.symm),
          List.drop_eq_nil_of_le (le_of_eq hkmlen), List.nil_append]
      simp [robCxPRC, hdrop]
    calc
      (BitString.uniformList (κ + 1)).bind _
          = (BitString.uniformList (κ + 1)).bind (fun _ =>
              (ProbComp.eval (P₀.genKey κ)).map fun sk₀ =>
                P₀.decode κ sk₀ (c.drop (17 * (κ + 1)))) :=
            Probability.PMF.bind_congr_on_support _ _ _ hinner
      _ = _ := PMF.bind_const _ _
  rw [heq]
  exact hbound κ (c.drop (17 * (κ + 1)))

/-! ### `1/8`-Adaptive robustness of `robCxPRC` from `1/3`-adaptive robustness of `P₀` -/

/-- Stateless stateful step handler wrapping a `P₀` encoding oracle into a `robCxPRC` encoding
oracle given `(κ, k_mask)`. -/
private noncomputable def robCxPRCStepHandler
    (F_prf : List Bool → List Bool → List Bool)
    (G₁ : List Bool → List Bool)
    (κ : ℕ) (k_mask : List Bool) (_req : Unit × List Bool) :
    StateT Unit (WordOracleComp Unit) (List Bool) := fun () => do
  let r ← ProbOracleComp.sample (BitString.sampleList (κ + 1))
  let c₀ ← List.take (16 * (κ + 1)) <$> ProbOracleComp.query ((), [])
  return (r ++ G₁ (F_prf (padOrTake (κ + 1) k_mask) r) ++ c₀, ())

/-- Oracle-PPT reduction turning a `1/8`-adaptive robustness attacker against `robCxPRC` into a
`1/3`-adaptive robustness attacker against `P₀`. -/
private noncomputable def robCxPRCRobRed
    (F_prf : List Bool → List Bool → List Bool)
    (G₁ : List Bool → List Bool)
    (adv : ℕ → List Bool → WordOracleComp Unit (List Bool)) :
    ℕ → List Bool → WordOracleComp Unit (List Bool) := fun κ _ => do
  let k_mask ← ProbOracleComp.sample (BitString.sampleList (κ + 1))
  let (cStar, ()) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
      (robCxPRCStepHandler F_prf G₁ κ k_mask))
    (adv κ [])).run ()
  return cStar.drop (17 * (κ + 1))

private theorem isOraclePPT_robCxPRCStepHandler
    (F_prf : List Bool → List Bool → List Bool)
    (G₁ : List Bool → List Bool)
    (hPRF : PseudorandomFunction F_prf)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m)) :
    IsOraclePPTOn (Operation := Unit)
      (encPair (encPair (encPair encUnary encBits) encBits)
        (encPair (encPair encUnit encBits) encUnit))
      (encPair encBits encUnit)
      (fun x : ((ℕ × List Bool) × List Bool) × ((Unit × List Bool) × Unit) =>
        robCxPRCStepHandler F_prf G₁ x.1.1.1 x.1.2 x.2.1 x.2.2) := by
  let encC := encPair (encPair encUnary encBits) encBits
  let encH := encPair encC (encPair (encPair encUnit encBits) encUnit)
  have hxκ : ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × List Bool) × ((Unit × List Bool) × Unit) => x.1.1.1)
      encH encUnary := by dsimp only [encH, encC]; polytime
  have hxκ1 : ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × List Bool) × ((Unit × List Bool) × Unit) => x.1.1.1 + 1)
      encH encUnary :=
    ComputableInPolyTime.unary_add.comp (hxκ.prod (ComputableInPolyTime.const 1))
  have hsr : IsOraclePPTOn (Operation := Unit) encH encBits
      (fun x => ProbOracleComp.sample (BitString.sampleList (x.1.1.1 + 1))) :=
    (isPPTOn_sampleList.preprocess hxκ1).isOraclePPTOn
  have hq : IsOraclePPTOn (Operation := Unit) (encPair encH encBits) encBits
      (fun y => List.take (16 * (y.1.1.1.1 + 1)) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [])) := by
    have h16 : ComputableInPolyTime
        (fun y : (((ℕ × List Bool) × List Bool) × ((Unit × List Bool) × Unit)) × List Bool =>
          16 * (y.1.1.1.1 + 1)) (encPair encH encBits) encUnary :=
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 16).prod
        (hxκ1.comp (ComputableInPolyTime.fst encH encBits)))
    exact IsOraclePPTOn.query_take () (ComputableInPolyTime.const []) h16
  have hret : ComputableInPolyTime
      (fun z : ((((ℕ × List Bool) × List Bool) × ((Unit × List Bool) × Unit)) × List Bool) ×
          List Bool =>
        (z.1.2 ++ G₁ (F_prf (padOrTake (z.1.1.1.1.1 + 1) z.1.1.1.2) z.1.2) ++ z.2, ()))
      (encPair (encPair encH encBits) encBits) (encPair encBits encUnit) := by
    let encZ := encPair (encPair encH encBits) encBits
    have hzκ1 : ComputableInPolyTime
        (fun z : ((((ℕ × List Bool) × List Bool) × ((Unit × List Bool) × Unit)) × List Bool) ×
            List Bool => z.1.1.1.1.1 + 1) encZ encUnary :=
      hxκ1.comp ((ComputableInPolyTime.fst encH encBits).comp
        (ComputableInPolyTime.fst (encPair encH encBits) encBits))
    have hzkm : ComputableInPolyTime
        (fun z : ((((ℕ × List Bool) × List Bool) × ((Unit × List Bool) × Unit)) × List Bool) ×
            List Bool => z.1.1.1.2) encZ encBits := by dsimp only [encZ, encH, encC]; polytime
    have hzr : ComputableInPolyTime
        (fun z : ((((ℕ × List Bool) × List Bool) × ((Unit × List Bool) × Unit)) × List Bool) ×
            List Bool => z.1.2) encZ encBits :=
      (ComputableInPolyTime.snd encH encBits).comp
        (ComputableInPolyTime.fst (encPair encH encBits) encBits)
    have hzc0 : ComputableInPolyTime
        (fun z : ((((ℕ × List Bool) × List Bool) × ((Unit × List Bool) × Unit)) × List Bool) ×
            List Bool => z.2) encZ encBits :=
      ComputableInPolyTime.snd (encPair encH encBits) encBits
    have hpad := computableInPolyTime_padOrTake.comp (hzκ1.prod hzkm)
    have hw := hPRF.polyTime.comp (hpad.prod hzr)
    have hv := hG₁.polyTime.comp hw
    exact (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend hzr hv) hzc0).prod
      (ComputableInPolyTime.const ())
  exact hsr.bind_with (hq.bind_with hret.isOraclePPTOn)

private theorem isOraclePPT_robCxPRCRobRed
    (F_prf : List Bool → List Bool → List Bool)
    (G₁ : List Bool → List Bool)
    (hPRF : PseudorandomFunction F_prf)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m))
    {adv : ℕ → List Bool → WordOracleComp Unit (List Bool)}
    (hadv : IsOraclePPT encBits adv) :
    IsOraclePPT encBits (robCxPRCRobRed F_prf G₁ adv) := by
  let encIn := encPair encUnary encBits
  let encC := encPair encIn encBits
  have hsk : IsOraclePPTOn (Operation := Unit) encIn encBits
      (fun p : ℕ × List Bool => ProbOracleComp.sample (BitString.sampleList (p.1 + 1))) := by
    have hκ1 : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 + 1) encIn encUnary := by
      dsimp only [encIn]; polytime
    exact (isPPTOn_sampleList.preprocess hκ1).isOraclePPTOn
  let resFn (caller : (ℕ × List Bool) × List Bool) (_arg : List Bool) : ℕ :=
    33 * (caller.1.1 + 1)
  have hres_pt : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
      resFn p.1 p.2) (encPair encC encBits) encUnary := by
    dsimp only [resFn, encC, encIn]; polytime
  have hrun : IsOraclePPTOn (Operation := Unit) encC (encPair encBits encUnit)
      (fun caller : (ℕ × List Bool) × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
            (robCxPRCStepHandler F_prf G₁ caller.1.1 caller.2))
          (adv caller.1.1 [])).run ()) := by
    refine hadv.run_interpret_preprocess_open (operationEncoding := encUnit)
      (stateEncoding := encUnit)
      (prepare := fun caller : (ℕ × List Bool) × List Bool => (caller.1.1, []))
      (initial := fun _ => ())
      (resources := resFn) (invariant := fun _ _ => True)
      (by dsimp only [encC, encIn]; polytime)
      (isOraclePPT_robCxPRCStepHandler F_prf G₁ hPRF hG₁)
      (ComputableInPolyTime.const ())
      (fun _ => trivial) hres_pt ?_
    rintro ⟨⟨κ, _⟩, km⟩ ⟨⟨⟩, arg⟩ ⟨⟩ _ ⟨reply, ⟨⟩⟩ hmem
    unfold robCxPRCStepHandler at hmem
    simp only [OracleComp.supportWith_bind, Set.mem_iUnion, OracleComp.supportWith_map,
      Set.mem_image, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hmem
    rcases hmem with ⟨r, hr, _, ⟨c₀, -, rfl⟩, hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, _⟩
    have hrlen : r.length = κ + 1 :=
      BitString.length_of_mem_support_uniformList
        (by simpa [ProbComp.support_eval, BitString.eval_sampleList] using hr)
    have hpadlen : (padOrTake (κ + 1) km).length = κ + 1 := padOrTake_length (κ + 1) km
    have hwlen : (F_prf (padOrTake (κ + 1) km) r).length = κ + 1 := by
      have h := hPRF.length_eq (padOrTake (κ + 1) km) r (by simp [hpadlen, hrlen])
      simpa [hpadlen] using h
    have hvlen : (G₁ (F_prf (padOrTake (κ + 1) km) r)).length = 16 * (κ + 1) := by
      rw [hG₁.length_eq, hwlen]; simp
    have hc₀len : (List.take (16 * (κ + 1)) c₀).length ≤ 16 * (κ + 1) := List.length_take_le _ _
    refine ⟨trivial, ?_, by simp [encUnit_apply]⟩
    simp only [List.length_append, hrlen, hvlen, resFn]
    omega
  have hpost : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool) × (List Bool × Unit) =>
        q.2.1.drop (17 * (q.1.1.1 + 1)))
      (encPair encC (encPair encBits encUnit)) encBits := by
    let encQ := encPair encC (encPair encBits encUnit)
    have hqκ1 : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × (List Bool × Unit) => q.1.1.1 + 1)
        encQ encUnary := by dsimp only [encQ, encC, encIn]; polytime
    have h17 : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × (List Bool × Unit) => 17 * (q.1.1.1 + 1))
        encQ encUnary :=
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 17).prod hqκ1)
    have hcs : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × (List Bool × Unit) => q.2.1)
        encQ encBits := by dsimp only [encQ]; polytime
    exact ComputableInPolyTime.bitsDropWithInput hcs h17
  exact (hsk.bind_with (hrun.bind_with hpost.isOraclePPTOn)).isOraclePPT

/-- `1/8`-adaptive robustness of `robCxPRC` follows from `1/3`-adaptive robustness of `P₀`. -/
theorem robCxPRC_isAdaptiveRobust (P₀ : SecretKeyPRC)
    (F_prf : List Bool → List Bool → List Bool)
    (G₁ : List Bool → List Bool)
    (hPRF : PseudorandomFunction F_prf)
    (hG₁ : PseudorandomGenerator G₁ (fun m => if m = 0 then 1 else 16 * m))
    (hP₀Code : ∀ κ, P₀.codeLen κ = 16 * (κ + 1))
    (hP₀Rob : P₀.IsAdaptiveRobust (1 / 3)) :
    (robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code).IsAdaptiveRobust (1 / 8) := by
  intro adv hadv
  have hred_ppt : IsOraclePPT encBits (robCxPRCRobRed F_prf G₁ adv) :=
    isOraclePPT_robCxPRCRobRed F_prf G₁ hPRF hG₁ hadv
  refine negligible_of_le (hP₀Rob (robCxPRCRobRed F_prf G₁ adv) hred_ppt) fun κ => ?_
  let P := robCxPRC P₀ F_prf G₁ hPRF hG₁ hP₀Code
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal]
  -- Unfold both games into `ProbComp.eval` over `(k_mask, sk₀)`.
  have hLHS : ProbComp.eval (P.robustGame (1 / 8) adv κ) =
      (BitString.uniformList (κ + 1)).bind fun km =>
        (ProbComp.eval (P₀.genKey κ)).bind fun sk₀ =>
          (ProbOracleComp.runWith
            (fun q s => ProbComp.eval ((P.robustHandler κ (km ++ sk₀) q).run s))
            (adv κ []) []).map fun p =>
              decide (relHammingDistSet p.1 p.2 < ENNReal.ofReal ((1 / 8 : ℚ) : ℝ) ∧
                P.decode κ (km ++ sk₀) p.1 = false) := by
    simp only [SecretKeyPRC.eval_robustGame, P, eval_robCxPRC_genKey, eval_run_interpret_probComp,
      PMF.bind_bind, PMF.bind_map, Function.comp_def]
  have hRHS : ProbComp.eval (P₀.robustGame (1 / 3) (robCxPRCRobRed F_prf G₁ adv) κ) =
      (BitString.uniformList (κ + 1)).bind fun km =>
        (ProbComp.eval (P₀.genKey κ)).bind fun sk₀ =>
          (ProbOracleComp.runWith
            (fun q s =>
              (ProbOracleComp.runWith
                (fun q' s' => ProbComp.eval ((P₀.robustHandler κ sk₀ q').run s'))
                (robCxPRCStepHandler F_prf G₁ κ km q ()) s).map
                fun x => (x.1.1, x.2))
            (adv κ []) []).map fun p =>
              decide (relHammingDistSet (p.1.drop (17 * (κ + 1))) p.2 <
                  ENNReal.ofReal ((1 / 3 : ℚ) : ℝ) ∧
                P₀.decode κ sk₀ (p.1.drop (17 * (κ + 1))) = false) := by
    simp only [SecretKeyPRC.eval_robustGame, robCxPRCRobRed, eval_run_interpret_probComp]
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun sk₀ _ => ?_
    -- Pull the initial `sampleList (κ + 1)` outside `runWith`.
    have hinit :
        ProbOracleComp.runWith (fun q' s' => ProbComp.eval ((P₀.robustHandler κ sk₀ q').run s'))
          (do
            let k_mask ← ProbOracleComp.sample (BitString.sampleList (κ + 1))
            let (cStar, ()) ← (OracleComp.interpret
              (OracleComp.sumHandler
                (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
                (robCxPRCStepHandler F_prf G₁ κ k_mask))
              (adv κ [])).run ()
            return cStar.drop (17 * (κ + 1))) [] =
        (BitString.uniformList (κ + 1)).bind fun km =>
          (ProbOracleComp.runWith
            (fun q s =>
              (ProbOracleComp.runWith
                (fun q' s' => ProbComp.eval ((P₀.robustHandler κ sk₀ q').run s'))
                (robCxPRCStepHandler F_prf G₁ κ km q ()) s).map
                fun x => (x.1.1, x.2))
            (adv κ []) []).map fun p => (p.1.drop (17 * (κ + 1)), p.2) := by
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, BitString.eval_sampleList,
        PMF.bind_map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun km _ => ?_
      dsimp only [Function.comp_def]
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_run_interpret]
      simp only [ProbOracleComp.runWith_pure, PMF.bind_bind, PMF.pure_bind, PMF.map,
        Function.comp_def]
      -- Collapse the trivial `Unit` state via `runWith_map_state` `((), s) ↦ s`.
      have hunit := ProbOracleComp.runWith_map_state
        (oracle := fun q (p : Unit × List (List Bool)) =>
          (ProbOracleComp.runWith
            (fun q' s' => ProbComp.eval ((P₀.robustHandler κ sk₀ q').run s'))
            (robCxPRCStepHandler F_prf G₁ κ km q p.1) p.2).map
            fun x => (x.1.1, (x.1.2, x.2)))
        (oracle' := fun q s =>
          (ProbOracleComp.runWith
            (fun q' s' => ProbComp.eval ((P₀.robustHandler κ sk₀ q').run s'))
            (robCxPRCStepHandler F_prf G₁ κ km q ()) s).map
            fun x => (x.1.1, x.2))
        (represent := Prod.snd)
        (step := fun q ⟨(), s⟩ => by simp [PMF.map_comp, Function.comp_def])
        (program := adv κ []) (s := ((), []))
      have hproj := congrArg (PMF.map fun x => (x.1.drop (17 * (κ + 1)), x.2)) hunit
      simpa only [StateT.run, PMF.map_comp, Function.comp_def, PMF.map, PMF.bind_bind,
        PMF.pure_bind] using hproj
    rw [hinit, PMF.map_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun km _ => ?_
    simp [PMF.map_comp, Function.comp_def]
  rw [hLHS, hRHS]
  simp only [PMF.bind_apply]
  refine tsum_le_tsum fun km => ?_
  by_cases hkm : km ∈ (BitString.uniformList (κ + 1)).support
  · have hkmlen : km.length = κ + 1 := BitString.length_of_mem_support_uniformList hkm
    refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun sk₀ => ?_) zero_le
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    -- Map `τ ↦ τ.map (·.drop (17 * (κ + 1)))` from `P.robustHandler` to the reduced oracle.
    let drop17 (c : List Bool) : List Bool := c.drop (17 * (κ + 1))
    have hdrop_km : (km ++ sk₀).drop (κ + 1) = sk₀ := by
      rw [List.drop_append_of_le_length (le_of_eq hkmlen.symm),
        List.drop_eq_nil_of_le (le_of_eq hkmlen), List.nil_append]
    have hsim := ProbOracleComp.runWith_map_state
      (oracle := fun q s => ProbComp.eval ((P.robustHandler κ (km ++ sk₀) q).run s))
      (oracle' := fun q s =>
        (ProbOracleComp.runWith
          (fun q' s' => ProbComp.eval ((P₀.robustHandler κ sk₀ q').run s'))
          (robCxPRCStepHandler F_prf G₁ κ km q ()) s).map fun x => (x.1.1, x.2))
      (represent := List.map drop17)
      (step := by
        intro q s
        simp only [SecretKeyPRC.eval_robustHandler, P, eval_robCxPRC_encode,
          robCxPRCStepHandler, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          BitString.eval_sampleList, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map, PMF.pure_map, PMF.map_comp,
          Prod.map, id_eq, Function.comp_def, hdrop_km, padOrTake_append_left hkmlen,
          padOrTake_of_length_eq hkmlen]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
        have hrlen : r.length = κ + 1 := BitString.length_of_mem_support_uniformList hr
        have hwlen : (F_prf km r).length = κ + 1 := by
          have h := hPRF.length_eq km r (by simp [hkmlen, hrlen])
          simpa [hkmlen] using h
        have hvlen : (G₁ (F_prf km r)).length = 16 * (κ + 1) := by rw [hG₁.length_eq, hwlen]; simp
        refine Probability.PMF.bind_congr_on_support _ _ _ fun c₀ hc₀ => ?_
        have hc₀len : c₀.length = 16 * (κ + 1) := (P₀.encode_length κ sk₀ c₀ hc₀).trans (hP₀Code κ)
        have hdrop_c : drop17 (r ++ G₁ (F_prf km r) ++ c₀) = c₀ := by
          dsimp only [drop17]
          have hpref : (r ++ G₁ (F_prf km r)).length = 17 * (κ + 1) := by
            simp only [List.length_append, hrlen, hvlen]; omega
          rw [List.drop_append_of_le_length (le_of_eq hpref.symm),
            List.drop_eq_nil_of_le (le_of_eq hpref), List.nil_append]
        dsimp only [Function.comp_def]
        rw [List.take_of_length_le (le_of_eq hc₀len), List.map_cons, hdrop_c])
      (program := adv κ []) (s := [])
    -- Invariant: every codeword recorded in `P.robustHandler` has length `33 * (κ + 1)`.
    have hinv : ∀ cStar τ,
        (cStar, τ) ∈ (ProbOracleComp.runWith
          (fun q s => ProbComp.eval ((P.robustHandler κ (km ++ sk₀) q).run s))
          (adv κ []) []).support →
        ∀ c ∈ τ, c.length = 33 * (κ + 1) := by
      intro cStar τ hmem
      exact ProbOracleComp.runWith_invariant
        (oracle := fun q s => ProbComp.eval ((P.robustHandler κ (km ++ sk₀) q).run s))
        (invariant := fun τ : List (List Bool) => ∀ c ∈ τ, c.length = 33 * (κ + 1))
        (step := by
          intro q τ hτ a τ' hmem'
          simp only [SecretKeyPRC.eval_robustHandler, PMF.mem_support_map_iff,
            Prod.mk.injEq] at hmem'
          rcases hmem' with ⟨c, hc, _, rfl⟩
          intro c' hc'
          rcases List.mem_cons.mp hc' with rfl | hc'
          · exact P.encode_length κ (km ++ sk₀) c' hc
          · exact hτ c' hc')
        (program := adv κ []) (s := []) (fun _ h => by cases h) cStar τ hmem
    have hstep_le :
        ((ProbOracleComp.runWith
          (fun q s => ProbComp.eval ((P.robustHandler κ (km ++ sk₀) q).run s))
          (adv κ []) []).map fun p =>
            decide (relHammingDistSet p.1 p.2 < ENNReal.ofReal ((1 / 8 : ℚ) : ℝ) ∧
              P.decode κ (km ++ sk₀) p.1 = false)) true ≤
        ((ProbOracleComp.runWith
          (fun q s => ProbComp.eval ((P.robustHandler κ (km ++ sk₀) q).run s))
          (adv κ []) []).map fun p =>
            decide (relHammingDistSet (drop17 p.1) (p.2.map drop17) <
                ENNReal.ofReal ((1 / 3 : ℚ) : ℝ) ∧
              P₀.decode κ sk₀ (drop17 p.1) = false)) true := by
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_le_tsum fun p => ?_
      by_cases hp : p ∈ (ProbOracleComp.runWith
          (fun q s => ProbComp.eval ((P.robustHandler κ (km ++ sk₀) q).run s))
          (adv κ []) []).support
      · by_cases hwin :
            relHammingDistSet p.1 p.2 < ENNReal.ofReal ((1 / 8 : ℚ) : ℝ) ∧
            P.decode κ (km ++ sk₀) p.1 = false
        · have hwin2 :
              relHammingDistSet (drop17 p.1) (p.2.map drop17) <
                ENNReal.ofReal ((1 / 3 : ℚ) : ℝ) ∧
              P₀.decode κ sk₀ (drop17 p.1) = false := by
            refine ⟨?_, ?_⟩
            · rw [relHammingDistSet_lt_iff] at hwin ⊢
              rcases hwin.1 with ⟨c, hcτ, hdist⟩
              refine ⟨drop17 c, List.mem_map_of_mem hcτ, ?_⟩
              have hclen : c.length = 33 * (κ + 1) := hinv p.1 p.2 hp c hcτ
              have hlt8 := (relHammingDistLtBool_eq_true_iff p.1 c (by norm_num)).mpr hdist
              rw [relHammingDistLtBool_eq_true_iff_countDiff] at hlt8
              have hp1len : p.1.length = 33 * (κ + 1) := hlt8.1.trans hclen
              have hcd8 : 8 * countDiff p.1 c < 33 * (κ + 1) := by
                rcases hlt8.2 with h0 | hcd
                · omega
                · have hd : ((1 / 8 : ℚ).den) = 8 := by norm_num
                  have hn : ((1 / 8 : ℚ).num.toNat) = 1 := by norm_num
                  rw [hd, hn, hp1len] at hcd; omega
              rw [← relHammingDistLtBool_eq_true_iff _ _ (by norm_num),
                relHammingDistLtBool_eq_true_iff_countDiff]
              dsimp only [drop17]
              have hdlen1 : (p.1.drop (17 * (κ + 1))).length = 16 * (κ + 1) := by
                simp [hp1len]; omega
              have hdlen2 : (c.drop (17 * (κ + 1))).length = 16 * (κ + 1) := by
                simp [hclen]; omega
              refine ⟨hdlen1.trans hdlen2.symm, Or.inr ?_⟩
              have hd3 : ((1 / 3 : ℚ).den) = 3 := by norm_num
              have hn3 : ((1 / 3 : ℚ).num.toNat) = 1 := by norm_num
              rw [hd3, hn3, hdlen1]
              have hle := countDiff_drop_le (17 * (κ + 1)) p.1 c
              omega
            · simpa [P, robCxPRC_decode, drop17, hdrop_km] using hwin.2
          simp only [decide_eq_true hwin, decide_eq_true hwin2, ite_true, le_refl]
        · simp only [decide_eq_false hwin, Bool.true_eq_false, ite_false, zero_le]
      · rw [PMF.mem_support_iff, not_not] at hp; simp [hp]
    have hmap_eq :
        ((ProbOracleComp.runWith
          (fun q s => ProbComp.eval ((P.robustHandler κ (km ++ sk₀) q).run s))
          (adv κ []) []).map fun p =>
            decide (relHammingDistSet (drop17 p.1) (p.2.map drop17) <
                ENNReal.ofReal ((1 / 3 : ℚ) : ℝ) ∧
              P₀.decode κ sk₀ (drop17 p.1) = false)) =
        ((ProbOracleComp.runWith
          (fun q s =>
            (ProbOracleComp.runWith
              (fun q' s' => ProbComp.eval ((P₀.robustHandler κ sk₀ q').run s'))
              (robCxPRCStepHandler F_prf G₁ κ km q ()) s).map fun x => (x.1.1, x.2))
          (adv κ []) []).map fun p =>
            decide (relHammingDistSet (drop17 p.1) p.2 < ENNReal.ofReal ((1 / 3 : ℚ) : ℝ) ∧
              P₀.decode κ sk₀ (drop17 p.1) = false)) := by
      have hproj := congrArg (PMF.map fun p : List Bool × List (List Bool) =>
        decide (relHammingDistSet (drop17 p.1) p.2 < ENNReal.ofReal ((1 / 3 : ℚ) : ℝ) ∧
          P₀.decode κ sk₀ (drop17 p.1) = false)) hsim
      simpa [PMF.map_comp, Function.comp_def] using hproj
    rw [← hmap_eq]
    exact hstep_le
  · rw [PMF.mem_support_iff, not_not] at hkm; simp [hkm]

end Papers.arxiv_2608_03174
