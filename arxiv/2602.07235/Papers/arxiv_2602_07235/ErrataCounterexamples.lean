module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Gilani, Sajani Vithana, Carol Xuan
   Long, Oliver Kosut, Lalitha Sankar, Flavio P. Calmon, "ArcMark: Distortion-Free Multi-Byte
   LLM Watermark via Optimal Transport", arXiv:2602.07235 (v2),
   https://arxiv.org/abs/2602.07235. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Conditional
public import Papers.arxiv_2602_07235.ArcMarkScheme
public import Papers.arxiv_2602_07235.UniformPairs

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import PaperLib.InformationTheory.ChannelCapacity.Converse
import Papers.arxiv_2602_07235.ArcMarkCapacity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Counterexamples to Source Discrepancies in `arXiv:2602.07235v2`

Formalizes the three source-discrepancy counterexamples in `README.md#formalization-notes` under
standard Lean axioms:
1. Claim D.1 (`mydraft.tex:815-820`): `claimCl1LiteralRHS N = -pairTargetEntropy N < 0`
   (`3 ≤ N`), while valid single-letter rules satisfy `pairTargetEntropy 3 ≤ H(X | W) / log 2`.
2. Appendix C Fano step (`mydraft.tex:701-703`): distortion-free `erratumFanoScheme` has
   `schemeErrProb = 1 / 2` and `condEntropyRVReal ... / Real.log 2 = 1 > 1 / 2`.
3. Theorem 4.3 (`mydraft.tex:402-408`) & Appendix E (`mydraft.tex:883-951`) for odd `N ≥ 3`:
   no deterministic rule hits marginal `1 / 2` for `Odd N`, and at `N = 3, p = r = 3, φ = π / 6`,
   optimal couplings have averaged conditional entropy `≥ 1` bit (`MI ≤ log₂ 3 - 1 < 2 / 3`),
   so no linear code family achieves capacity `2 / 3`.
-/

public section

namespace Papers.arxiv_2602_07235

open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped BigOperators ENNReal NNReal

section ClaimCl1Erratum

/-- Literal right-hand side written in Claim D.1 (`mydraft.tex:818`), omitting `-`. -/
@[nolint defsWithUnderscore]
noncomputable def claimCl1LiteralRHS (N : ℕ) : ℝ :=
  ∑ t ∈ Finset.Ico 1 N, ((t : ℝ) / (N.choose 2 : ℝ)) * Real.logb 2 ((t : ℝ) / (N.choose 2 : ℝ))

lemma claimCl1LiteralRHS_def (N : ℕ) : claimCl1LiteralRHS N = ∑ t ∈ Finset.Ico 1 N,
    ((t : ℝ) / (N.choose 2 : ℝ)) * Real.logb 2 ((t : ℝ) / (N.choose 2 : ℝ)) := by rfl

/-- `claimCl1LiteralRHS N` is the negation of `pairTargetEntropy N`. -/
theorem claimCl1LiteralRHS_eq_neg_pairTargetEntropy (N : ℕ) :
    claimCl1LiteralRHS N = -pairTargetEntropy N := by
  rw [claimCl1LiteralRHS_def, pairTargetEntropy_def, neg_neg]

/-- For every `N ≥ 3`, the literal RHS of Claim D.1 is strictly negative. -/
theorem claimCl1LiteralRHS_neg_of_three_le {N : ℕ} (hN : 3 ≤ N) : claimCl1LiteralRHS N < 0 := by
  rw [claimCl1LiteralRHS_def]
  have hch_ge : 3 ≤ N.choose 2 := by
    rw [Nat.choose_two_right]; have := Nat.mul_le_mul hN (by omega : 2 ≤ N - 1); omega
  have hch_pos : (0 : ℝ) < N.choose 2 := by exact_mod_cast (by omega : 0 < N.choose 2)
  have hterm : ∀ t ∈ Finset.Ico 1 N,
      ((t : ℝ) / N.choose 2) * Real.logb 2 ((t : ℝ) / N.choose 2) ≤ 0 := fun t ht ↦ by
    rcases Finset.mem_Ico.mp ht with ⟨ht1, htN⟩
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    have ht_le : t ≤ N.choose 2 := by
      rw [Nat.choose_two_right]; have := Nat.mul_le_mul_right (N - 1) (by omega : 2 ≤ N); omega
    exact mul_nonpos_of_nonneg_of_nonpos (div_pos ht_pos hch_pos).le
      (Real.logb_nonpos (by norm_num) (div_pos ht_pos hch_pos).le
        ((div_le_one hch_pos).mpr (by exact_mod_cast ht_le)))
  have h1 : (1 : ℝ) / N.choose 2 * Real.logb 2 ((1 : ℝ) / N.choose 2) < 0 :=
    mul_neg_of_pos_of_neg (div_pos one_pos hch_pos) (Real.logb_neg (by norm_num)
      (div_pos one_pos hch_pos)
      ((div_lt_one hch_pos).mpr (by exact_mod_cast (by omega : 1 < N.choose 2))))
  simpa using Finset.sum_lt_sum hterm ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, by simpa using h1⟩

/-- For every `N ≥ 3`, `pairTargetEntropy N` is strictly positive. -/
theorem pairTargetEntropy_pos_of_three_le {N : ℕ} (hN : 3 ≤ N) : 0 < pairTargetEntropy N := by
  have h := claimCl1LiteralRHS_neg_of_three_le hN
  rw [claimCl1LiteralRHS_eq_neg_pairTargetEntropy] at h; linarith

private lemma logb_two_three_sub_one_lt_two_thirds : Real.logb 2 3 - 1 < (2 : ℝ) / 3 := by
  rw [sub_lt_iff_lt_add, Real.logb, div_lt_iff₀ (Real.log_pos (by norm_num))]
  have hlt : Real.log (3 ^ 3 : ℝ) < Real.log (2 ^ 5 : ℝ) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hlt; push_cast at hlt; linarith

private lemma condEntropyIntegral_pairThree_eq {W : Type*} [MeasurableSpace W]
    (P_W : Measure W) (x_rule : W → PMF (Fin 3) → Fin 3)
    (hvalid : IsValidChannelRule P_W (pairTokenPMF (N := 3)) x_rule) :
    (∫ w, ∑ a : Fin 3,
        Real.negMulLog ((uniformPairMeasure 3).real {p | x_rule w (pairTokenPMF p) = a}) ∂P_W) /
      Real.log 2 =
      Real.logb 2 3 - singleLetterMI P_W (uniformPairMeasure 3) pairTokenPMF x_rule := by
  obtain ⟨hPW, hjoint, hmarg⟩ := (isValidChannelRule_def _ _ _).mp hvalid
  have : IsProbabilityMeasure P_W := hPW
  have hmap_unif : (P_W.prod (uniformPairMeasure 3)).map
      (fun p : W × OrderedPair 3 ↦ x_rule p.1 (pairTokenPMF p.2)) =
      (PMF.uniformFintype (Fin 3)).toMeasure := by
    refine Measure.ext_of_singleton fun x ↦ ?_
    rw [Measure.map_apply hjoint (measurableSet_singleton x),
      Measure.prod_apply_symm ((measurableSet_singleton x).preimage hjoint), lintegral_fintype,
      ← bind_uniformFintype_pairTokenPMF (N := 3) (by norm_num),
      PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x), PMF.bind_apply, tsum_fintype]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [show (fun w : W ↦ (w, p)) ⁻¹'
          ((fun q : W × OrderedPair 3 ↦ x_rule q.1 (pairTokenPMF q.2)) ⁻¹' {x}) =
          {w | x_rule w (pairTokenPMF p) = x} from rfl,
        (hmarg (pairTokenPMF p) x).2, uniformPairMeasure_eq_toMeasure (by norm_num),
        PMF.toMeasure_apply_singleton _ p (measurableSet_singleton p),
        PMF.uniformFintype_apply, mul_comm]
  have hX_ent : shannonEntropyReal ((P_W.prod (uniformPairMeasure 3)).map
      (fun p : W × OrderedPair 3 ↦ x_rule p.1 (pairTokenPMF p.2))) = Real.log 3 := by
    rw [hmap_unif, shannonEntropyReal_toMeasure,
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Fin 3))).mpr rfl,
      Fintype.card_fin, Nat.cast_ofNat]
  have hmi := singleLetterMI_eq_shannonEntropy_sub_integral (P_Q := uniformPairMeasure 3) hvalid
  rw [hX_ent] at hmi
  rw [hmi, Real.logb, sub_div]
  ring

/-- Explicit `N = 3` counterexample to the literal statement of Claim D.1 (`mydraft.tex:815-820`),
showing the negativity of the literal RHS together with the non-vacuous positivity, lower bound,
and exact attainment of the repaired conditional entropy `H(X | W)` over arbitrary measurable
spaces `W`. -/
theorem erratum_claim_cl1_counterexample_three :
    claimCl1LiteralRHS 3 = 2 / 3 - Real.logb 2 3 ∧ claimCl1LiteralRHS 3 < 0 ∧
      pairTargetEntropy 3 = Real.logb 2 3 - 2 / 3 ∧ 0 < pairTargetEntropy 3 ∧
      (∀ {W : Type*} [MeasurableSpace W]
        (P_W : Measure W) (x_rule : W → PMF (Fin 3) → Fin 3),
        IsValidChannelRule P_W (pairTokenPMF (N := 3)) x_rule →
        let H_cond := (∫ w, ∑ a : Fin 3,
          Real.negMulLog ((uniformPairMeasure 3).real {p | x_rule w (pairTokenPMF p) = a}) ∂P_W) /
          Real.log 2
        0 ≤ H_cond ∧ pairTargetEntropy 3 ≤ H_cond ∧
          H_cond = Real.logb 2 3 -
            singleLetterMI P_W (uniformPairMeasure 3) pairTokenPMF x_rule) ∧
      (∃ (W : Type) (mW : MeasurableSpace W) (P_W : @Measure W mW)
        (x_rule : W → PMF (Fin 3) → Fin 3),
        @IsValidChannelRule (Fin 3) W (OrderedPair 3) _ mW _ P_W pairTokenPMF x_rule ∧
        let _ := mW
        (∫ w, ∑ a : Fin 3,
          Real.negMulLog ((uniformPairMeasure 3).real {p | x_rule w (pairTokenPMF p) = a}) ∂P_W) /
          Real.log 2 = pairTargetEntropy 3) := by
  refine ⟨by rw [claimCl1LiteralRHS_eq_neg_pairTargetEntropy, pairTargetEntropy_three]; ring,
    claimCl1LiteralRHS_neg_of_three_le (by norm_num), pairTargetEntropy_three,
    pairTargetEntropy_pos_of_three_le (by norm_num), ?_, ?_⟩
  · intro W _ P_W x_rule hvalid H_cond
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hnn : 0 ≤ H_cond := div_nonneg (integral_nonneg fun w ↦ Finset.sum_nonneg fun a _ ↦
      Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one) hlog2.le
    have heq := condEntropyIntegral_pairThree_eq P_W x_rule hvalid
    have hle := singleLetterMI_le_pairCapacityFormula (N := 3) (by norm_num) hvalid
    rw [pairCapacityFormula_def] at hle
    norm_num at hle
    exact ⟨hnn, by linarith, heq⟩
  · obtain ⟨W, mW, P_W, x_rule, hvalid, hmi⟩ :=
      exists_validChannelRule_pairCapacityFormula.{0} (N := 3) (by norm_num)
    let _ := mW
    refine ⟨W, mW, P_W, x_rule, hvalid, ?_⟩
    rw [condEntropyIntegral_pairThree_eq P_W x_rule hvalid, hmi, pairCapacityFormula_def]
    norm_num

/-- Non-vacuous finite-`W` Table 2 (`mydraft.tex:763-811`) companion to Claim D.1 at `N = 3`:
when the marginal constraint is restricted to `q ∈ P_2(X)`, every finite `[Fintype W]` rule
satisfies `pairTargetEntropy 3 ≤ H(X | W) / log 2`, and `W = Fin 2` attains equality. -/
theorem erratum_claim_cl1_finite_table_three :
    (∀ {W : Type*} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
      (P_W : Measure W) [IsProbabilityMeasure P_W] (x_rule : W → OrderedPair 3 → Fin 3),
      (∀ (p : OrderedPair 3) (a : Fin 3),
        P_W {w : W | x_rule w p = a} = pairTokenPMF p a) →
      let P := P_W.prod (uniformPairMeasure 3)
      let X_rv := fun q : W × OrderedPair 3 ↦ x_rule q.1 q.2
      0 ≤ condEntropyRVReal X_rv Prod.fst P / Real.log 2 ∧
        pairTargetEntropy 3 ≤ condEntropyRVReal X_rv Prod.fst P / Real.log 2) ∧
    (∃ (x_rule : Fin 2 → OrderedPair 3 → Fin 3),
      (∀ (p : OrderedPair 3) (a : Fin 3),
        (PMF.uniformFintype (Fin 2)).toMeasure {w : Fin 2 | x_rule w p = a} = pairTokenPMF p a) ∧
      let P := (PMF.uniformFintype (Fin 2)).toMeasure.prod (uniformPairMeasure 3)
      let X_rv := fun q : Fin 2 × OrderedPair 3 ↦ x_rule q.1 q.2
      condEntropyRVReal X_rv Prod.fst P / Real.log 2 = pairTargetEntropy 3) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_⟩
  · intro W _ _ _ P_W _ x_rule hmarg P X_rv
    refine ⟨div_nonneg (condEntropyRVReal_nonneg X_rv Prod.fst P) hlog2.le, ?_⟩
    have hm_X : Measurable X_rv := Measurable.of_discrete
    have hm_pair : Measurable (fun q : W × OrderedPair 3 ↦ (X_rv q, q.1)) :=
      hm_X.prodMk measurable_fst
    have hsnd : (P.map (fun q ↦ (X_rv q, q.1))).snd = P_W := by
      rw [Measure.snd, Measure.map_map measurable_snd hm_pair]
      change P.map Prod.fst = P_W; simp [P]
    have hjoint_sing : ∀ (a : Fin 3) (w : W),
        (P.map (fun q ↦ (X_rv q, q.1))).real {(a, w)} =
          P_W.real {w} * (uniformPairMeasure 3).real {p : OrderedPair 3 | x_rule w p = a} := by
      intro a w
      rw [Measure.real, Measure.map_apply hm_pair (measurableSet_singleton (a, w)),
        Measure.prod_apply ((measurableSet_singleton (a, w)).preimage hm_pair),
        lintegral_fintype]
      rw [Finset.sum_eq_single w (fun w' _ hw' ↦ by
          have hpre : Prod.mk w' ⁻¹'
              ((fun q : W × OrderedPair 3 ↦ (X_rv q, q.1)) ⁻¹' {(a, w)}) = ∅ := by
            ext p; simp [hw']
          simp [hpre])
        (fun h ↦ absurd (Finset.mem_univ w) h)]
      rw [show Prod.mk w ⁻¹' ((fun q : W × OrderedPair 3 ↦ (X_rv q, q.1)) ⁻¹' {(a, w)}) =
          {p : OrderedPair 3 | x_rule w p = a} by ext p; simp [X_rv],
        ENNReal.toReal_mul, mul_comm]; rfl
    have hcond_eq : condEntropyRVReal X_rv Prod.fst P =
        ∑ w : W, P_W.real {w} * ∑ a : Fin 3,
          Real.negMulLog ((uniformPairMeasure 3).real {p : OrderedPair 3 | x_rule w p = a}) := by
      rw [condEntropyRVReal_def, condEntropyReal_def]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hjoint_sing a w, show (P.map (fun q ↦ (X_rv q, q.1))).snd.real {w} = P_W.real {w} by
        rw [hsnd]]
      by_cases hw : P_W.real {w} = 0
      · simp [hw]
      · set q := (uniformPairMeasure 3).real {p : OrderedPair 3 | x_rule w p = a}
        by_cases hq : q = 0
        · simp [hq, Real.negMulLog_zero]
        · rw [div_mul_eq_div_div, div_self hw, one_div, Real.log_inv, Real.negMulLog]; ring
    have hsum_w : ∑ w : W, P_W.real {w} = 1 := by
      simp_rw [Measure.real, ← ENNReal.toReal_sum fun w _ ↦ measure_ne_top P_W {w}]
      have hpart : ∑ w : W, P_W {w} = P_W Set.univ := by
        have hb := measure_biUnion_finset (μ := P_W) (s := Finset.univ)
          (fun w₁ _ w₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
          (fun w _ ↦ measurableSet_singleton w)
        rw [show (⋃ x ∈ (Finset.univ : Finset W), ({x} : Set W)) = Set.univ by ext x; simp] at hb
        exact hb.symm
      rw [hpart, measure_univ, ENNReal.toReal_one]
    have hrow_ge : ∀ w : W, P_W.real {w} ≠ 0 →
        pairTargetEntropy 3 * Real.log 2 ≤
          ∑ a : Fin 3,
            Real.negMulLog ((uniformPairMeasure 3).real {p : OrderedPair 3 | x_rule w p = a}) := by
      intro w hw
      have hw_ne : P_W {w} ≠ 0 := fun h0 ↦ hw (by simp [Measure.real, h0])
      have hmem : ∀ p : OrderedPair 3, x_rule w p = p.1.1 ∨ x_rule w p = p.1.2 := fun p ↦ by
        by_contra hnot
        push Not at hnot
        have hle : P_W {w} ≤ P_W {w' : W | x_rule w' p = x_rule w p} :=
          measure_mono (Set.singleton_subset_iff.mpr rfl)
        rw [hmarg p (x_rule w p), pairTokenPMF_of_ne p hnot.1 hnot.2] at hle
        exact hw_ne (le_antisymm hle bot_le)
      have hrow := rowEntropy_ge_pairTargetEntropy (N := 3) (by norm_num) (x_rule w) hmem
      simp_rw [show ∀ a : Fin 3,
          (uniformPairMeasure 3).real {p : OrderedPair 3 | x_rule w p = a} =
            ((Finset.univ.filter fun p : OrderedPair 3 ↦ x_rule w p = a).card : ℝ) /
              (Nat.choose 3 2 : ℝ) from fun a ↦ by
        rw [← uniformPairMeasure_real_finset (N := 3) (by norm_num)]; congr 1; ext p; simp]
      exact (le_div_iff₀ hlog2).mp hrow
    rw [hcond_eq]
    refine (le_div_iff₀ hlog2).mpr ?_
    calc pairTargetEntropy 3 * Real.log 2
        = ∑ w : W, P_W.real {w} * (pairTargetEntropy 3 * Real.log 2) := by
            rw [← Finset.sum_mul, hsum_w, one_mul]
      _ ≤ ∑ w : W, P_W.real {w} * ∑ a : Fin 3,
            Real.negMulLog ((uniformPairMeasure 3).real {p : OrderedPair 3 | x_rule w p = a}) := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          by_cases hw : P_W.real {w} = 0
          · simp [hw]
          · exact mul_le_mul_of_nonneg_left (hrow_ge w hw) measureReal_nonneg
  · let x_rule : Fin 2 → OrderedPair 3 → Fin 3 := fun w p ↦ if w = 0 then p.1.1 else p.1.2
    refine ⟨x_rule, ?_, ?_⟩
    · intro p a
      have hne : p.1.1 ≠ p.1.2 := p.2.ne
      by_cases ha1 : a = p.1.1
      · subst ha1
        rw [show {w : Fin 2 | x_rule w p = p.1.1} = {0} by
            ext w; fin_cases w <;> simp [x_rule, hne.symm],
          PMF.toMeasure_apply_singleton _ 0 (measurableSet_singleton 0),
          PMF.uniformFintype_apply, Fintype.card_fin, pairTokenPMF_fst]; norm_num
      · by_cases ha2 : a = p.1.2
        · subst ha2
          rw [show {w : Fin 2 | x_rule w p = p.1.2} = {1} by
              ext w; fin_cases w <;> simp [x_rule, hne],
            PMF.toMeasure_apply_singleton _ 1 (measurableSet_singleton 1),
            PMF.uniformFintype_apply, Fintype.card_fin, pairTokenPMF_snd]; norm_num
        · rw [show {w : Fin 2 | x_rule w p = a} = ∅ by
              ext w; fin_cases w <;> simp [x_rule, Ne.symm ha1, Ne.symm ha2],
            measure_empty, pairTokenPMF_of_ne p ha1 ha2]
    · intro P X_rv
      have hm_pair : Measurable (fun q : Fin 2 × OrderedPair 3 ↦ (X_rv q, q.1)) :=
        Measurable.of_discrete
      have hsnd : (P.map (fun q ↦ (X_rv q, q.1))).snd = (PMF.uniformFintype (Fin 2)).toMeasure := by
        rw [Measure.snd, Measure.map_map measurable_snd hm_pair]
        change P.map Prod.fst = _; simp [P]
      have hjoint_sing : ∀ (a : Fin 3) (w : Fin 2),
          (P.map (fun q ↦ (X_rv q, q.1))).real {(a, w)} =
            (2 : ℝ)⁻¹ * (uniformPairMeasure 3).real {p : OrderedPair 3 | x_rule w p = a} := by
        intro a w
        rw [Measure.real, Measure.map_apply hm_pair (measurableSet_singleton (a, w)),
          Measure.prod_apply ((measurableSet_singleton (a, w)).preimage hm_pair),
          lintegral_fintype]
        rw [Finset.sum_eq_single w (fun w' _ hw' ↦ by
            have hpre : Prod.mk w' ⁻¹'
                ((fun q : Fin 2 × OrderedPair 3 ↦ (X_rv q, q.1)) ⁻¹' {(a, w)}) = ∅ := by
              ext p; simp [hw']
            simp [hpre])
          (fun h ↦ absurd (Finset.mem_univ w) h)]
        rw [show Prod.mk w ⁻¹' ((fun q : Fin 2 × OrderedPair 3 ↦ (X_rv q, q.1)) ⁻¹' {(a, w)}) =
            {p : OrderedPair 3 | x_rule w p = a} by ext p; simp [X_rv],
          ENNReal.toReal_mul, PMF.toMeasure_apply_singleton _ w (measurableSet_singleton w),
          PMF.uniformFintype_apply, Fintype.card_fin]
        norm_num [Measure.real_def]; ring
      have hrow_w : ∀ w : Fin 2, (∑ a : Fin 3,
          Real.negMulLog ((uniformPairMeasure 3).real {p : OrderedPair 3 | x_rule w p = a})) =
          pairTargetEntropy 3 * Real.log 2 := fun w ↦ by
        simp_rw [show ∀ a : Fin 3,
            (uniformPairMeasure 3).real {p : OrderedPair 3 | x_rule w p = a} =
              ((Finset.univ.filter fun p : OrderedPair 3 ↦ x_rule w p = a).card : ℝ) / 3 from
          fun a ↦ by
            rw [show ({p : OrderedPair 3 | x_rule w p = a} : Set (OrderedPair 3)) =
                ((Finset.univ.filter fun p : OrderedPair 3 ↦ x_rule w p = a) :
                  Finset (OrderedPair 3)) by ext p; simp,
              uniformPairMeasure_real_finset (N := 3) (by norm_num),
              show (Nat.choose 3 2 : ℝ) = 3 by norm_num]]
        let p01 : OrderedPair 3 := ⟨(0, 1), by decide⟩
        let p02 : OrderedPair 3 := ⟨(0, 2), by decide⟩
        let p12 : OrderedPair 3 := ⟨(1, 2), by decide⟩
        have hcases : ∀ p : OrderedPair 3, p = p01 ∨ p = p02 ∨ p = p12 := fun p ↦ by
          rcases p with ⟨⟨i, j⟩, hij⟩; fin_cases i <;> fin_cases j <;>
            first | exact absurd hij (by decide) | exact Or.inl (Subtype.ext rfl)
                  | exact Or.inr (Or.inl (Subtype.ext rfl))
                  | exact Or.inr (Or.inr (Subtype.ext rfl))
        have hne01 : p01 ≠ p02 := fun h ↦ by
          have := congrArg (fun p : OrderedPair 3 ↦ p.1.2.1) h; simp [p01, p02] at this
        have hne02 : p02 ≠ p12 := fun h ↦ by
          have := congrArg (fun p : OrderedPair 3 ↦ p.1.1.1) h; simp [p02, p12] at this
        have hne12 : p01 ≠ p12 := fun h ↦ by
          have := congrArg (fun p : OrderedPair 3 ↦ p.1.1.1) h; simp [p01, p12] at this
        have huniv : (Finset.univ : Finset (OrderedPair 3)) = {p01, p02, p12} := by
          ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          exact hcases p
        have hcard : ∀ (a : Fin 3) (w : Fin 2),
            (Finset.univ.filter fun p : OrderedPair 3 ↦ x_rule w p = a).card =
              (if x_rule w p01 = a then 1 else 0) + (if x_rule w p02 = a then 1 else 0) +
                (if x_rule w p12 = a then 1 else 0) := fun a w ↦ by
          rw [huniv, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
          split_ifs <;> simp_all [Finset.card_insert_of_notMem]
        simp_rw [hcard]
        rw [pairTargetEntropy_three, Fin.sum_univ_three]
        fin_cases w <;>
          · simp only [x_rule, p01, p02, p12, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.isValue]
            norm_num [Real.negMulLog]
            rw [Real.log_div (by norm_num) (by norm_num),
              Real.log_div (by norm_num) (by norm_num), Real.log_one, Real.logb]
            field_simp [hlog2.ne']; ring
      have hsnd_val : ∀ w : Fin 2, (P.map (fun q ↦ (X_rv q, q.1))).snd.real {w} = (2 : ℝ)⁻¹ :=
        fun w ↦ by
          rw [hsnd, Measure.real, PMF.toMeasure_apply_singleton _ w (measurableSet_singleton w),
            PMF.uniformFintype_apply, Fintype.card_fin]; norm_num
      rw [condEntropyRVReal_def, condEntropyReal_def]
      have hsum : ∑ w : Fin 2, ∑ a : Fin 3,
          (P.map (fun q ↦ (X_rv q, q.1))).real {(a, w)} *
            Real.log ((P.map (fun q ↦ (X_rv q, q.1))).snd.real {w} /
              (P.map (fun q ↦ (X_rv q, q.1))).real {(a, w)}) =
          ∑ w : Fin 2, (2 : ℝ)⁻¹ * ∑ a : Fin 3,
            Real.negMulLog ((uniformPairMeasure 3).real {p : OrderedPair 3 | x_rule w p = a}) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hjoint_sing a w, hsnd_val w]
        set q := (uniformPairMeasure 3).real {p : OrderedPair 3 | x_rule w p = a}
        by_cases hq : q = 0
        · simp [hq, Real.negMulLog_zero]
        · rw [div_mul_eq_div_div, div_self (by norm_num), one_div, Real.log_inv,
            Real.negMulLog]; ring
      rw [hsum]; simp_rw [hrow_w]; rw [Fin.sum_univ_two]; ring_nf; field_simp [hlog2.ne']

end ClaimCl1Erratum

section AppendixAFanoErratum

/-- Explicit 1-bit watermarking scheme over `Fin 2` ignoring message and secret, witnessing the
missing additive `log 2` / binary entropy term in Appendix C (`mydraft.tex:701-703`). -/
@[nolint defsWithUnderscore]
def erratumFanoScheme : WatermarkScheme (Fin 2) Unit 1 (2 ^ 1) where
  stepDist := fun _ _ _ _ _ q ↦ q
  decoder := fun _ _ ↦ 0

lemma erratumFanoScheme_def :
    erratumFanoScheme = { stepDist := fun _ _ _ _ _ q ↦ q, decoder := fun _ _ ↦ 0 } := by rfl

@[simp] theorem erratumFanoScheme_stepDist (t : Fin 1) (m : Fin (2 ^ 1))
    (s_prev : Fin t.1 → Unit) (s : Unit) (x_prev : Fin t.1 → Fin 2) (q : PMF (Fin 2)) :
    erratumFanoScheme.stepDist t m s_prev s x_prev q = q := by rfl

@[simp] theorem erratumFanoScheme_decoder (x_vec : Fin 1 → Fin 2) (s : Fin 1 → Unit) :
    erratumFanoScheme.decoder x_vec s = 0 := by rfl

/-- Explicit counterexample showing Appendix C (`mydraft.tex:701-703`) omits the additive binary
entropy / `1` bit (`Real.log 2` nat) term in Fano's inequality. -/
theorem erratum_fano_appendixA_counterexample :
    let P_S : Measure Unit := (PMF.pure ()).toMeasure
    let P_Q : Measure Unit := (PMF.pure ()).toMeasure
    let Q : Unit → PMF (Fin 2) := fun _ ↦ PMF.uniformFintype (Fin 2)
    let μ := baseProbMeasure 1 (2 ^ 1) P_S P_Q
    let errP := schemeErrProb erratumFanoScheme P_S P_Q Q
    let Hcond := condEntropyRVReal Prod.fst
      (fun ω ↦ (seqTokenSampler erratumFanoScheme ω.1 ω.2.1 (Q ∘ ω.2.2.1) ω.2.2.2, ω.2.1)) μ
    IsDistortionFree erratumFanoScheme P_S ∧ IsMeasurableScheme erratumFanoScheme Q ∧
      errP = 1 / 2 ∧ Hcond / Real.log 2 = 1 ∧ errP * (1 * ((1 : ℝ) / 1)) = 1 / 2 ∧
      errP * (1 * ((1 : ℝ) / 1)) < Hcond / Real.log 2 ∧
      errP * (1 * ((1 : ℝ) / 1)) * Real.log 2 < Hcond := by
  intro P_S P_Q Q μ errP Hcond
  have hDF : IsDistortionFree erratumFanoScheme P_S := by
    rw [isDistortionFree_def]; intro _ _ _ _ _
    simp only [erratumFanoScheme_stepDist]; exact ⟨measurable_const, fun _ ↦ by simp⟩
  have hMeas : IsMeasurableScheme erratumFanoScheme Q := by
    rw [isMeasurableScheme_def]
    simp only [erratumFanoScheme_stepDist, erratumFanoScheme_decoder, Q]
    exact ⟨fun _ _ _ _ ↦ measurable_const, fun _ ↦ measurable_const⟩
  let ν₂ : Measure ((Fin 1 → Unit) × (Fin 1 → Unit) × (Fin 1 → unitInterval)) :=
    (Measure.pi fun _ ↦ P_S).prod ((Measure.pi fun _ ↦ P_Q).prod (Measure.pi fun _ ↦ volume))
  have hν₂ : IsProbabilityMeasure ν₂ := inferInstance
  have herr : errP = 1 / 2 := by
    rw [show errP = schemeErrProb erratumFanoScheme P_S P_Q Q from rfl,
      schemeErrProb_def, baseProbMeasure_def, show {p : Fin (2 ^ 1) × (Fin 1 → Unit) ×
        (Fin 1 → Unit) × (Fin 1 → unitInterval) | erratumFanoScheme.decoder
          (seqTokenSampler erratumFanoScheme p.1 p.2.1 (Q ∘ p.2.2.1) p.2.2.2) p.2.1 ≠ p.1} =
        ({(1 : Fin (2 ^ 1))} : Set (Fin (2 ^ 1))) ×ˢ Set.univ by
      ext ⟨m, _⟩; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ,
        and_true, erratumFanoScheme_decoder]; fin_cases m <;> decide]
    change ((PMF.uniformFintype (Fin (2 ^ 1))).toMeasure.prod ν₂).real
      (({(1 : Fin (2 ^ 1))} : Set (Fin (2 ^ 1))) ×ˢ Set.univ) = 1 / 2
    rw [Measure.real, Measure.prod_prod, measure_univ, mul_one,
      PMF.toMeasure_apply_singleton _ 1 (measurableSet_singleton _),
      PMF.uniformFintype_apply, Fintype.card_fin]; norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcond : Hcond = Real.log 2 := by
    let g : (Fin 1 → Unit) × (Fin 1 → Unit) × (Fin 1 → unitInterval) →
        (Fin 1 → Fin 2) × (Fin 1 → Unit) :=
      fun r ↦ (seqTokenSampler erratumFanoScheme 0 r.1 (Q ∘ r.2.1) r.2.2, r.1)
    have hg : Measurable g := ((measurable_seqTokenSampler erratumFanoScheme Q hMeas).comp
      (measurable_const.prodMk measurable_id)).prodMk measurable_fst
    have hfun : (fun ω : Fin (2 ^ 1) × (Fin 1 → Unit) × (Fin 1 → Unit) × (Fin 1 → unitInterval) ↦
        (ω.1, (seqTokenSampler erratumFanoScheme ω.1 ω.2.1 (Q ∘ ω.2.2.1) ω.2.2.2, ω.2.1))) =
        Prod.map id g := funext fun ω ↦ Prod.ext rfl (Prod.ext (funext fun t ↦ by
      dsimp only [Prod.map, g, id]; rw [seqTokenSampler_apply, seqTokenSampler_apply]; simp) rfl)
    have hmap : μ.map (Prod.map id g) =
        (PMF.uniformFintype (Fin (2 ^ 1))).toMeasure.prod (ν₂.map g) := by
      dsimp only [μ]; rw [baseProbMeasure_def]
      exact (Measure.map_prod_map _ _ measurable_id hg).symm.trans (by rw [Measure.map_id])
    have _ := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr hν₂
    rw [show Hcond = condEntropyRVReal Prod.fst _ μ from rfl, condEntropyRVReal_def, hfun, hmap,
      condEntropyReal_prod, shannonEntropyReal_toMeasure,
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Fin (2 ^ 1)))).mpr rfl,
      Fintype.card_fin]; norm_num
  have hbits : Hcond / Real.log 2 = 1 := by rw [hcond, div_self hlog2.ne']
  exact ⟨hDF, hMeas, herr, hbits, by rw [herr]; norm_num, by rw [herr, hbits]; norm_num,
    by rw [herr, hcond]; nlinarith⟩

end AppendixAFanoErratum

section ArcMarkOddDeterministicErratum

/-- No deterministic rule `f : ZMod N → Fin N` averaged uniformly over `ZMod N` can produce
marginal probability `1 / 2` on `p.1.1` when `N` is odd. -/
theorem not_exists_deterministic_coupling_odd {N : ℕ} [NeZero N] (hOdd : Odd N) (hN : 2 ≤ N)
    (p : OrderedPair N) (f : ZMod N → Fin N) :
    (N : ℝ)⁻¹ * ∑ v : ZMod N, (if f v = p.1.1 then (1 : ℝ) else 0) ≠ 1 / 2 := by
  classical
  intro heq
  set k : ℕ := (Finset.univ.filter fun v : ZMod N ↦ f v = p.1.1).card
  rw [show ∑ v : ZMod N, (if f v = p.1.1 then (1 : ℝ) else 0) = (k : ℝ) by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]] at heq
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h2k : (2 * k : ℕ) = N := by exact_mod_cast (show (2 * k : ℝ) = N by
    have := congrArg (· * (2 * (N : ℝ))) heq; field_simp [hNpos.ne'] at this; linarith)
  rcases hOdd with ⟨m, hm⟩; omega

/-- Deterministic nearest-angle choice rule from Appendix E (`mydraft.tex:884-890`). -/
@[nolint defsWithUnderscore]
noncomputable def arcMarkDetRule (N p r : ℕ) (φ : ℝ) (π : Equiv.Perm (Fin N))
    (c : ZMod p) (q : OrderedPair N) (v : ZMod r) : Fin N :=
  if dist (tokenAngle N π q.1.1) (targetAngle p r φ c v) <
      dist (tokenAngle N π q.1.2) (targetAngle p r φ c v) then q.1.1 else q.1.2

lemma arcMarkDetRule_def (N p r : ℕ) (φ : ℝ) (π : Equiv.Perm (Fin N)) (c : ZMod p)
    (q : OrderedPair N) : arcMarkDetRule N p r φ π c q = fun v ↦
      if dist (tokenAngle N π q.1.1) (targetAngle p r φ c v) <
          dist (tokenAngle N π q.1.2) (targetAngle p r φ c v) then q.1.1 else q.1.2 := by rfl

theorem arcMarkDetRule_apply (N p r : ℕ) (φ : ℝ) (π : Equiv.Perm (Fin N)) (c : ZMod p)
    (q : OrderedPair N) (v : ZMod r) : arcMarkDetRule N p r φ π c q v =
      if dist (tokenAngle N π q.1.1) (targetAngle p r φ c v) <
          dist (tokenAngle N π q.1.2) (targetAngle p r φ c v) then q.1.1 else q.1.2 := by rfl

/-- For every odd `N ≥ 3`, the Appendix E deterministic rule (`p = r = N, φ = π / (2 * N)`) fails
to preserve marginal `1 / 2` on `q.1.1`. -/
theorem arcMarkDetRule_not_distortionFree_odd {N : ℕ} [NeZero N] (hOdd : Odd N) (hN : 2 ≤ N)
    (π : Equiv.Perm (Fin N)) (c : ZMod N) (q : OrderedPair N) :
    ((N : ℝ)⁻¹ * ∑ v : ZMod N,
        (if arcMarkDetRule N N N (Real.pi / (2 * N)) π c q v = q.1.1 then (1 : ℝ) else 0) ≠
      (pairTokenPMF q q.1.1).toReal) ∧
    (PMF.uniformFintype (ZMod N)).map (arcMarkDetRule N N N (Real.pi / (2 * N)) π c q) ≠
      pairTokenPMF q := by
  have hreal : (N : ℝ)⁻¹ * ∑ v : ZMod N,
      (if arcMarkDetRule N N N (Real.pi / (2 * N)) π c q v = q.1.1 then (1 : ℝ) else 0) ≠
      (pairTokenPMF q q.1.1).toReal := by
    rw [pairTokenPMF_fst, ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_eq_one_div]
    simpa [one_div] using not_exists_deterministic_coupling_odd hOdd hN q _
  refine ⟨hreal, fun hpmf ↦ hreal ?_⟩
  have hval := congrArg (fun μ : PMF (Fin N) ↦ (μ q.1.1).toReal) hpmf
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun v _ ↦ by split_ifs <;> simp [NeZero.ne N]] at hval
  convert hval using 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : arcMarkDetRule N N N (Real.pi / (2 * N)) π c q v = q.1.1
  · simp [hv, PMF.uniformFintype_apply, ZMod.card, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · simp [hv, Ne.symm hv]

end ArcMarkOddDeterministicErratum

section ArcMarkOddThreeGap

/-- Averaged conditional token weight `(N.choose 2)⁻¹ * ∑ p, r * optPlan p {(x, v)}`. -/
@[nolint defsWithUnderscore]
noncomputable def avgCondToken {N r : ℕ}
    (optPlan : OrderedPair N → Measure (Fin N × ZMod r)) (v : ZMod r) (x : Fin N) : ℝ :=
  (N.choose 2 : ℝ)⁻¹ * ∑ p : OrderedPair N, (r : ℝ) * (optPlan p {(x, v)}).toReal

lemma avgCondToken_def {N r : ℕ}
    (optPlan : OrderedPair N → Measure (Fin N × ZMod r)) (v : ZMod r) : avgCondToken optPlan v =
      fun x ↦ (N.choose 2 : ℝ)⁻¹ * ∑ p : OrderedPair N, (r : ℝ) * (optPlan p {(x, v)}).toReal := by
  rfl

@[simp] theorem avgCondToken_apply {N r : ℕ}
    (optPlan : OrderedPair N → Measure (Fin N × ZMod r)) (v : ZMod r) (x : Fin N) :
    avgCondToken optPlan v x =
      (N.choose 2 : ℝ)⁻¹ * ∑ p : OrderedPair N, (r : ℝ) * (optPlan p {(x, v)}).toReal := by rfl

/-- Conditional token `PMF` at shift `v : ZMod r` averaged uniformly over `p : OrderedPair N`. -/
@[nolint defsWithUnderscore]
noncomputable def avgCondTokenPMF {N r : ℕ} [NeZero r]
    (optPlan : OrderedPair N → Measure (Fin N × ZMod r))
    (hOpt : ∀ p : OrderedPair N, TauCeti.IsCoupling (optPlan p) (pairTokenPMF p).toMeasure
      (PMF.uniformFintype (ZMod r)).toMeasure) (hN : 2 ≤ N) (v : ZMod r) : PMF (Fin N) :=
  (@PMF.uniformFintype (OrderedPair N) _ (nonempty_orderedPair hN)).bind fun p ↦
    couplingCondPMF (optPlan p) (hOpt p) v

lemma avgCondTokenPMF_def {N r : ℕ} [NeZero r]
    (optPlan : OrderedPair N → Measure (Fin N × ZMod r))
    (hOpt : ∀ p : OrderedPair N, TauCeti.IsCoupling (optPlan p) (pairTokenPMF p).toMeasure
      (PMF.uniformFintype (ZMod r)).toMeasure) (hN : 2 ≤ N) (v : ZMod r) :
    avgCondTokenPMF optPlan hOpt hN v = (@PMF.uniformFintype (OrderedPair N) _
      (nonempty_orderedPair hN)).bind fun p ↦ couplingCondPMF (optPlan p) (hOpt p) v := by rfl

theorem toReal_avgCondTokenPMF_apply {N r : ℕ} [NeZero r]
    (optPlan : OrderedPair N → Measure (Fin N × ZMod r))
    (hOpt : ∀ p : OrderedPair N, TauCeti.IsCoupling (optPlan p) (pairTokenPMF p).toMeasure
      (PMF.uniformFintype (ZMod r)).toMeasure) (hN : 2 ≤ N) (v : ZMod r) (x : Fin N) :
    (avgCondTokenPMF optPlan hOpt hN v x).toReal = avgCondToken optPlan v x := by
  rw [avgCondTokenPMF_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun p _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    avgCondToken_apply]
  simp_rw [ENNReal.toReal_mul, PMF.uniformFintype_apply, card_orderedPair, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, toReal_couplingCondPMF_apply, ← Finset.mul_sum]

private lemma fin3_two_val : (2 : Fin 3).1 = 2 := rfl
private lemma zmod3_two_val : (2 : ZMod 3).val = 2 := by decide
private def pair01 : OrderedPair 3 := ⟨(0, 1), by decide⟩
private def pair02 : OrderedPair 3 := ⟨(0, 2), by decide⟩
private def pair12 : OrderedPair 3 := ⟨(1, 2), by decide⟩
private lemma zmod_three_cases (v : ZMod 3) : v = 0 ∨ v = 1 ∨ v = 2 := by revert v; decide
private lemma fin_three_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide

private lemma orderedPair_three_cases (p : OrderedPair 3) :
    p = pair01 ∨ p = pair02 ∨ p = pair12 := by
  rcases p with ⟨⟨i, j⟩, hij⟩; fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | exact Or.inl (Subtype.ext rfl)
          | exact Or.inr (Or.inl (Subtype.ext rfl)) | exact Or.inr (Or.inr (Subtype.ext rfl))

private lemma sum_zmod_three (f : ZMod 3 → ℝ) : ∑ v : ZMod 3, f v = f 0 + f 1 + f 2 := by
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

private lemma sum_orderedPair_three (f : OrderedPair 3 → ℝ) :
    ∑ p : OrderedPair 3, f p = f pair01 + f pair02 + f pair12 := by
  rw [show (Finset.univ : Finset (OrderedPair 3)) = {pair01, pair02, pair12} by
      ext p; simp [orderedPair_three_cases p],
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

private lemma dist_tokenAngle_targetAngle_three (x : Fin 3) (v : ZMod 3) :
    dist (tokenAngle 3 1 x) (targetAngle 3 3 (Real.pi / 6) 0 v) =
      match x.1, v.val with
      | 0, 0 => Real.pi / 6 | 0, 1 => 5 * Real.pi / 6 | 0, 2 => Real.pi / 2
      | 1, 0 => Real.pi / 2 | 1, 1 => Real.pi / 6 | 1, 2 => 5 * Real.pi / 6
      | _, 0 => 5 * Real.pi / 6 | _, 1 => Real.pi / 2 | _, _ => Real.pi / 6 := by
  have hpi := Real.pi_pos
  rcases fin_three_cases x with rfl | rfl | rfl <;>
    rcases zmod_three_cases v with rfl | rfl | rfl <;>
    · rw [tokenAngle_apply, targetAngle_eq_coe, Equiv.Perm.coe_one, id_eq]
      simp only [Fin.val_zero, Fin.val_one, fin3_two_val,
        ZMod.val_zero, ZMod.val_one, zmod3_two_val]
      rw [dist_addCircle_eq_min_abs (by
        first | (rw [abs_of_nonneg (by linarith)]; linarith)
              | (rw [abs_of_neg (by linarith)]; linarith))]
      first | (rw [abs_of_nonneg (by linarith), min_eq_left (by linarith)]; ring)
            | (rw [abs_of_neg (by linarith), min_eq_left (by linarith)]; ring)
            | (rw [abs_of_neg (by linarith), min_eq_right (by linarith)]; ring)
            | (rw [abs_of_nonneg (by linarith), min_eq_right (by linarith)]; ring)

private def permOrderedPair {N : ℕ} (π : Equiv.Perm (Fin N)) (p : OrderedPair N) :
    OrderedPair N :=
  if h : π p.1.1 < π p.1.2 then ⟨(π p.1.1, π p.1.2), h⟩
  else ⟨(π p.1.2, π p.1.1),
    lt_of_le_of_ne (not_lt.mp h) (fun he ↦ p.2.ne (π.injective he.symm))⟩

private lemma permOrderedPair_val {N : ℕ} (π : Equiv.Perm (Fin N)) (p : OrderedPair N) :
    (permOrderedPair π p).1 =
      if π p.1.1 < π p.1.2 then (π p.1.1, π p.1.2) else (π p.1.2, π p.1.1) := by
  by_cases h : π p.1.1 < π p.1.2 <;> simp [permOrderedPair, h]

private lemma permOrderedPair_involutive {N : ℕ} (π : Equiv.Perm (Fin N)) (p : OrderedPair N) :
    permOrderedPair π⁻¹ (permOrderedPair π p) = p := by
  apply Subtype.ext; rw [permOrderedPair_val, permOrderedPair_val]
  by_cases h : π p.1.1 < π p.1.2 <;> simp [h, π.symm_apply_apply, p.2, not_lt.mpr p.2.le]

private def permOrderedPairEquiv {N : ℕ} (π : Equiv.Perm (Fin N)) : OrderedPair N ≃ OrderedPair N :=
  ⟨permOrderedPair π, permOrderedPair π⁻¹, permOrderedPair_involutive π,
    permOrderedPair_involutive π⁻¹⟩

private lemma map_pairTokenPMF_perm {N : ℕ} (π : Equiv.Perm (Fin N)) (p : OrderedPair N) :
    (pairTokenPMF p).map π = pairTokenPMF (permOrderedPair π p) := by
  ext y; rw [PMF.map_apply, tsum_eq_single (π.symm y) fun x hx ↦ by
    split_ifs with h <;> [exact absurd (by rw [h, π.symm_apply_apply]) hx; rfl]]
  split_ifs with h
  · rw [pairTokenPMF_apply, pairTokenPMF_apply, permOrderedPair_val]
    by_cases hlt : π p.1.1 < π p.1.2 <;> simp [hlt, π.symm_apply_eq, or_comm]
  · exact absurd (π.apply_symm_apply y).symm h

private lemma isOptimalCoupling_pushforward {p q : OrderedPair 3} {c1 c2 : Fin 3 × ZMod 3 → ℝ≥0∞}
    (σ : Equiv.Perm (Fin 3)) (d : ZMod 3) (hp : permOrderedPair σ p = q)
    (hcost : ∀ x v, c2 (σ x, v + d) = c1 (x, v)) {μ : Measure (Fin 3 × ZMod 3)}
    (hμ : TauCeti.IsOptimalCoupling c1 μ (pairTokenPMF p).toMeasure
      (PMF.uniformFintype (ZMod 3)).toMeasure) :
    TauCeti.IsOptimalCoupling c2 (μ.map (Prod.map (σ : Fin 3 → Fin 3) (Equiv.addRight d)))
      (pairTokenPMF q).toMeasure (PMF.uniformFintype (ZMod 3)).toMeasure := by
  let e1 : Fin 3 ≃ᵐ Fin 3 := ⟨σ, Measurable.of_discrete, Measurable.of_discrete⟩
  let e2 : ZMod 3 ≃ᵐ ZMod 3 := ⟨Equiv.addRight d, Measurable.of_discrete, Measurable.of_discrete⟩
  have hmapped := ((funext fun ⟨x, v⟩ ↦ hcost x v :
    (fun z : Fin 3 × ZMod 3 ↦ c2 (e1 z.1, e2 z.2)) = c1) ▸ hμ).map e1 e2
  have hfst : (pairTokenPMF p).toMeasure.map e1 = (pairTokenPMF q).toMeasure := by
    rw [PMF.toMeasure_map _ _ e1.measurable, show (pairTokenPMF p).map e1 =
      (pairTokenPMF p).map σ from rfl, map_pairTokenPMF_perm, hp]
  have hsnd : (PMF.uniformFintype (ZMod 3)).toMeasure.map e2 =
      (PMF.uniformFintype (ZMod 3)).toMeasure := by
    rw [PMF.toMeasure_map _ _ e2.measurable, PMF.toMeasure_inj]; ext v
    rw [PMF.map_apply, tsum_eq_single (e2.symm v) fun w hw ↦ by
      split_ifs with h <;> [exact absurd (by rw [h, e2.symm_apply_apply]) hw; rfl]]
    simp [PMF.uniformFintype_apply]
  rwa [hfst, hsnd] at hmapped

private lemma coupling3_row_col {p : OrderedPair 3} {μ : Measure (Fin 3 × ZMod 3)}
    (hμ : TauCeti.IsCoupling μ (pairTokenPMF p).toMeasure
      (PMF.uniformFintype (ZMod 3)).toMeasure) :
    (∀ v : ZMod 3, 3 * (μ {(0, v)}).toReal + 3 * (μ {(1, v)}).toReal +
      3 * (μ {(2, v)}).toReal = 1) ∧ (∀ x : Fin 3, 3 * (μ {(x, 0)}).toReal +
      3 * (μ {(x, 1)}).toReal + 3 * (μ {(x, 2)}).toReal = 3 * (pairTokenPMF p x).toReal) :=
  ⟨fun v ↦ by simpa [Fin.sum_univ_three, add_assoc, toReal_couplingCondPMF_apply] using
    (couplingCondPMF μ hμ v).sum_toReal_eq_one, fun x ↦ by
    have h := sum_couplingCondPMF_div_r μ hμ x
    rw [sum_zmod_three] at h; simp only [toReal_couplingCondPMF_apply] at h; linarith⟩

private lemma lintegral_arcMarkCost3 (ρ : Measure (Fin 3 × ZMod 3)) [IsProbabilityMeasure ρ] :
    (∫⁻ z, arcMarkCost 3 3 3 (Real.pi / 6) 1 0 z ∂ρ).toReal = ∑ z : Fin 3 × ZMod 3,
      dist (tokenAngle 3 1 z.1) (targetAngle 3 3 (Real.pi / 6) 0 z.2) * (ρ {z}).toReal := by
  rw [MeasureTheory.lintegral_fintype, ENNReal.toReal_sum fun z _ ↦
    ENNReal.mul_ne_top (arcMarkCost_ne_top _ _ _ _ _ _ z) (measure_ne_top ρ _)]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [ENNReal.toReal_mul, toReal_arcMarkCost]

private lemma optCoupling_pair01_slack_zero {μ : Measure (Fin 3 × ZMod 3)}
    (hμ : TauCeti.IsOptimalCoupling (arcMarkCost 3 3 3 (Real.pi / 6) 1 0) μ
      (pairTokenPMF pair01).toMeasure (PMF.uniformFintype (ZMod 3)).toMeasure) :
    (μ {(0, 1)}).toReal = 0 := by
  let w : Fin 3 → ZMod 3 → ℝ := fun x v ↦ match x.1, v.val with
    | 0, 0 => 1 / 3 | 0, 2 => 1 / 6 | 1, 1 => 1 / 3 | 1, 2 => 1 / 6 | _, _ => 0
  have hw_nn : ∀ x v, 0 ≤ w x v := fun x v ↦ by dsimp [w]; split <;> norm_num
  have hrow : ∀ x, ∑ v : ZMod 3, w x v = (pairTokenPMF pair01 x).toReal := fun x ↦ by
    rw [sum_zmod_three]; rcases fin_three_cases x with rfl | rfl | rfl <;>
      [rw [show pairTokenPMF pair01 0 = (2 : ℝ≥0∞)⁻¹ from pairTokenPMF_fst pair01];
       rw [show pairTokenPMF pair01 1 = (2 : ℝ≥0∞)⁻¹ from pairTokenPMF_snd pair01];
       rw [pairTokenPMF_of_ne pair01 (by decide) (by decide)]] <;>
      simp [w, ZMod.val_one, zmod3_two_val] <;> norm_num
  have hcol : ∀ v, ∑ x : Fin 3, w x v = (3 : ℝ)⁻¹ := fun v ↦ by
    rw [Fin.sum_univ_three]; rcases zmod_three_cases v with rfl | rfl | rfl <;>
      simp [w, ZMod.val_one, zmod3_two_val]; norm_num
  let σ_pmf : PMF (Fin 3 × ZMod 3) :=
    PMF.ofFintype (fun z : Fin 3 × ZMod 3 ↦ ENNReal.ofReal (w z.1 z.2)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hw_nn z.1 z.2, Fintype.sum_prod_type_right]
      simp_rw [hcol, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; norm_num)
  have hσ : TauCeti.IsCoupling σ_pmf.toMeasure (pairTokenPMF pair01).toMeasure
      (PMF.uniformFintype (ZMod 3)).toMeasure := ⟨by
    rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, PMF.toMeasure_inj,
      PMF.map_fst_eq_iff_fintype]
    exact fun x ↦ by simp_rw [σ_pmf, PMF.ofFintype_apply, ← ENNReal.ofReal_sum_of_nonneg
      fun v _ ↦ hw_nn x v, hrow x, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)], by
    rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, PMF.toMeasure_inj,
      PMF.map_snd_eq_iff_fintype]
    exact fun v ↦ by simp_rw [σ_pmf, PMF.ofFintype_apply, ← ENNReal.ofReal_sum_of_nonneg
      fun x _ ↦ hw_nn x v, hcol v, PMF.uniformFintype_apply, ZMod.card, Nat.cast_ofNat,
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3), ENNReal.ofReal_ofNat]⟩
  have hle := ENNReal.toReal_mono (by
    rw [MeasureTheory.lintegral_fintype]; exact ENNReal.sum_ne_top.mpr fun z _ ↦
      ENNReal.mul_ne_top (arcMarkCost_ne_top _ _ _ _ _ _ z) (measure_ne_top _ _))
    (hμ.lintegral_le hσ)
  have _ := hμ.toIsCoupling.isProbabilityMeasure
  rw [lintegral_arcMarkCost3 μ, lintegral_arcMarkCost3 σ_pmf.toMeasure, Fintype.sum_prod_type,
    Fintype.sum_prod_type] at hle
  let s (x : Fin 3) (v : ZMod 3) : ℝ := 3 * (μ {(x, v)}).toReal
  have hs_nn : ∀ x v, 0 ≤ s x v := fun _ _ ↦ mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  obtain ⟨hcolμ, hrowμ⟩ := coupling3_row_col hμ.toIsCoupling
  simp_rw [sum_zmod_three, dist_tokenAngle_targetAngle_three,
    show ∀ x v, (μ {(x, v)}).toReal = s x v / 3 from fun x v ↦ by dsimp [s]; ring,
    show ∀ x v, (σ_pmf.toMeasure {(x, v)}).toReal = w x v from fun x v ↦ by
      dsimp only [σ_pmf]; rw [PMF.toMeasure_apply_singleton _ (x, v) (measurableSet_singleton _),
        PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_nn x v)], w] at hle
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hle
  simp only [Fin.val_zero, Fin.val_one, fin3_two_val,
    ZMod.val_zero, ZMod.val_one, zmod3_two_val] at hle
  have h2 : s 2 0 + s 2 1 + s 2 2 = 0 := by
    have h := hrowμ 2; rw [pairTokenPMF_of_ne pair01 (by decide) (by decide)] at h
    simpa [s] using h
  have h0 : s 0 0 + s 0 1 + s 0 2 = 3 / 2 := by
    have h := hrowμ 0; rw [show pairTokenPMF pair01 0 = (2 : ℝ≥0∞)⁻¹ from pairTokenPMF_fst pair01]
      at h; norm_num at h; exact h
  have hlin := (mul_le_mul_iff_right₀ Real.pi_pos).mp (show Real.pi * ((1 / 18 : ℝ) * s 0 0 +
      5 / 18 * s 0 1 + 1 / 6 * s 0 2 + 1 / 6 * s 1 0 + 1 / 18 * s 1 1 + 5 / 18 * s 1 2 +
      5 / 18 * s 2 0 + 1 / 6 * s 2 1 + 1 / 18 * s 2 2) ≤ Real.pi * (1 / 3) by
    convert hle using 1 <;> ring)
  have hs0 : s 0 1 = 0 := le_antisymm
    (by linarith [hcolμ 0, hcolμ 1, hcolμ 2, hs_nn 2 0, hs_nn 2 1, hs_nn 2 2]) (hs_nn 0 1)
  dsimp [s] at hs0; linarith

private lemma dist_rotFin3 (x : Fin 3) (v : ZMod 3) :
    dist (tokenAngle 3 1 (x + 1)) (targetAngle 3 3 (Real.pi / 6) 0 (v + 1)) =
      dist (tokenAngle 3 1 x) (targetAngle 3 3 (Real.pi / 6) 0 v) := by
  have h2f : (2 : Fin 3) + 1 = 0 := rfl; have h2z : (2 : ZMod 3) + 1 = 0 := by decide
  rcases fin_three_cases x with rfl | rfl | rfl <;>
    rcases zmod_three_cases v with rfl | rfl | rfl <;> (try rw [h2f]) <;> (try rw [h2z]) <;>
    rw [dist_tokenAngle_targetAngle_three, dist_tokenAngle_targetAngle_three] <;> rfl

private lemma optCoupling_slack_of_rot (σ : Equiv.Perm (Fin 3)) (d : ZMod 3) {q : OrderedPair 3}
    (hrot : permOrderedPair σ q = pair01)
    (hdist : ∀ x v, dist (tokenAngle 3 1 (σ x)) (targetAngle 3 3 (Real.pi / 6) 0 (v + d)) =
      dist (tokenAngle 3 1 x) (targetAngle 3 3 (Real.pi / 6) 0 v))
    {μ : Measure (Fin 3 × ZMod 3)}
    (hμ : TauCeti.IsOptimalCoupling (arcMarkCost 3 3 3 (Real.pi / 6) 1 0) μ
      (pairTokenPMF q).toMeasure (PMF.uniformFintype (ZMod 3)).toMeasure) :
    (μ {(σ.symm 0, 1 - d)}).toReal = 0 := by
  have h0 := optCoupling_pair01_slack_zero (isOptimalCoupling_pushforward σ d hrot (fun x v ↦ by
    simp only [arcMarkCost_apply]; exact congrArg ENNReal.ofReal (hdist x v)) hμ)
  have hpre : (Prod.map (σ : Fin 3 → Fin 3) (Equiv.addRight d)) ⁻¹' {(0, 1)} =
      {(σ.symm 0, 1 - d)} := by
    ext ⟨a, b⟩; simp [Prod.ext_iff, σ.eq_symm_apply.symm, eq_sub_iff_add_eq]
  rwa [Measure.map_apply (Measurable.of_discrete.prodMap Measurable.of_discrete)
    (measurableSet_singleton _), hpre] at h0

private noncomputable def cubeAffineEntry (t : ℝ × ℝ × ℝ) (v : ZMod 3) (x : Fin 3) : ℝ :=
  match v.val, x.1 with
  | 0, 0 => (2 - t.1) / 3 | 0, 1 => (1 + t.1 - t.2.2) / 3 | 0, _ => t.2.2 / 3
  | 1, 0 => t.2.1 / 3 | 1, 1 => (3 / 2 + t.2.2) / 3 | 1, _ => (3 / 2 - t.2.1 - t.2.2) / 3
  | _, 0 => (1 + t.1 - t.2.1) / 3 | _, 1 => (1 / 2 - t.1) / 3 | _, _ => (3 / 2 + t.2.1) / 3

private lemma avgCondToken_param (optPlan : OrderedPair 3 → Measure (Fin 3 × ZMod 3))
    (hOpt : ∀ p : OrderedPair 3, TauCeti.IsOptimalCoupling (arcMarkCost 3 3 3 (Real.pi / 6) 1 0)
      (optPlan p) (pairTokenPMF p).toMeasure (PMF.uniformFintype (ZMod 3)).toMeasure) :
    ∃ (α β γ : ℝ), α ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ β ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
      γ ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
      (∀ v : ZMod 3, ∀ x : Fin 3, avgCondToken optPlan v x = cubeAffineEntry (α, β, γ) v x) := by
  let s (p : OrderedPair 3) (x : Fin 3) (v : ZMod 3) : ℝ := 3 * (optPlan p {(x, v)}).toReal
  have hs_nn : ∀ p x v, 0 ≤ s p x v := fun _ _ _ ↦ mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  have hcol : ∀ p v, s p 0 v + s p 1 v + s p 2 v = 1 :=
    fun p v ↦ (coupling3_row_col (hOpt p).toIsCoupling).1 v
  have hzero : ∀ p x v, x ≠ p.1.1 → x ≠ p.1.2 → s p x v = 0 := fun p x v h1 h2 ↦ by
    have hr := (coupling3_row_col (hOpt p).toIsCoupling).2 x
    rw [pairTokenPMF_of_ne p h1 h2, ENNReal.toReal_zero, mul_zero] at hr
    rcases zmod_three_cases v with rfl | rfl | rfl <;>
      linarith [hs_nn p x 0, hs_nn p x 1, hs_nn p x 2]
  have hfst : ∀ p : OrderedPair 3, s p p.1.1 0 + s p p.1.1 1 + s p p.1.1 2 = 3 / 2 := fun p ↦ by
    have hr := (coupling3_row_col (hOpt p).toIsCoupling).2 p.1.1
    rw [pairTokenPMF_fst] at hr; norm_num at hr; linarith
  let rot : Equiv.Perm (Fin 3) := Equiv.addRight (1 : Fin 3)
  have hs01_01 : s pair01 0 1 = 0 := by simp [s, optCoupling_pair01_slack_zero (hOpt pair01)]
  have hs02_20 : s pair02 2 0 = 0 := by
    have h := optCoupling_slack_of_rot rot 1 (Subtype.ext (by decide)) dist_rotFin3 (hOpt pair02)
    rw [show rot.symm 0 = (2 : Fin 3) by decide, show (1 - (1 : ZMod 3)) = 0 by decide] at h
    simp [s, h]
  have hs12_12 : s pair12 1 2 = 0 := by
    have h := optCoupling_slack_of_rot rot⁻¹ (-1) (Subtype.ext (by decide)) (fun x v ↦ by
      have hdr := dist_rotFin3 (rot⁻¹ x) (v + (-1))
      rw [show rot⁻¹ x + 1 = x from rot.apply_symm_apply x, neg_add_cancel_right] at hdr
      exact hdr.symm) (hOpt pair12)
    rw [show (rot⁻¹).symm 0 = (1 : Fin 3) by decide, show (1 - (-1 : ZMod 3)) = 2 by decide] at h
    simp [s, h]
  let α := s pair01 1 0; let β := s pair02 0 1; let γ := s pair12 2 0
  have hz01 := fun v ↦ hzero pair01 2 v (by decide) (by decide)
  have hz02 := fun v ↦ hzero pair02 1 v (by decide) (by decide)
  have hz12 := fun v ↦ hzero pair12 0 v (by decide) (by decide)
  have hc01 := hcol pair01; have hc02 := hcol pair02; have hc12 := hcol pair12
  have hr01 : s pair01 0 0 + s pair01 0 1 + s pair01 0 2 = 3 / 2 := hfst pair01
  have hr02 : s pair02 0 0 + s pair02 0 1 + s pair02 0 2 = 3 / 2 := hfst pair02
  have hr12 : s pair12 1 0 + s pair12 1 1 + s pair12 1 2 = 3 / 2 := hfst pair12
  refine ⟨α, β, γ,
    ⟨hs_nn _ _ _, by linarith [hc01 0, hc01 1, hc01 2, hz01 0, hz01 1, hz01 2, hs_nn pair01 1 2]⟩,
    ⟨hs_nn _ _ _, by linarith [hc02 0, hc02 1, hc02 2, hz02 0, hz02 1, hz02 2, hs_nn pair02 0 2]⟩,
    ⟨hs_nn _ _ _, by linarith [hc12 0, hc12 1, hc12 2, hz12 0, hz12 1, hz12 2, hs_nn pair12 2 1]⟩,
    fun v x ↦ ?_⟩
  rw [avgCondToken_apply, show Nat.choose 3 2 = 3 by decide, sum_orderedPair_three]
  change (3 : ℝ)⁻¹ * (s pair01 x v + s pair02 x v + s pair12 x v) = _
  rcases zmod_three_cases v with rfl | rfl | rfl <;>
    rcases fin_three_cases x with rfl | rfl | rfl <;>
    · simp only [cubeAffineEntry, Fin.val_zero, Fin.val_one, fin3_two_val, ZMod.val_zero,
        ZMod.val_one, zmod3_two_val, α, β, γ]
      linarith [hc01 0, hc01 1, hc01 2, hc02 0, hc02 1, hc02 2, hc12 0, hc12 1, hc12 2,
        hz01 0, hz01 1, hz01 2, hz02 0, hz02 1, hz02 2, hz12 0, hz12 1, hz12 2]

private lemma sum_negMulLog_cubeAffineEntry_ge {α β γ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 2)) (hγ : γ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    3 * Real.log 2 ≤ ∑ v : ZMod 3, ∑ x : Fin 3, Real.negMulLog (cubeAffineEntry (α, β, γ) v x) := by
  let w1 : Bool → ℝ → ℝ := fun b u ↦ if b then 2 * u else 1 - 2 * u
  let W : Bool × Bool × Bool → ℝ := fun b ↦ w1 b.1 α * w1 b.2.1 β * w1 b.2.2 γ
  let V : Bool × Bool × Bool → ℝ × ℝ × ℝ := fun b ↦
    (if b.1 then 1 / 2 else 0, if b.2.1 then 1 / 2 else 0, if b.2.2 then 1 / 2 else 0)
  have hW_nn : ∀ b ∈ (Finset.univ : Finset (Bool × Bool × Bool)), 0 ≤ W b := fun b _ ↦
    mul_nonneg (mul_nonneg (by cases b.1 <;> dsimp [w1] <;> linarith [hα.1, hα.2])
      (by cases b.2.1 <;> dsimp [w1] <;> linarith [hβ.1, hβ.2]))
      (by cases b.2.2 <;> dsimp [w1] <;> linarith [hγ.1, hγ.2])
  have hW_sum : ∑ b : Bool × Bool × Bool, W b = 1 := by simp [W, w1, Fintype.sum_prod_type]; ring
  have hv_nn : ∀ b v x, 0 ≤ cubeAffineEntry (V b) v x := fun b v x ↦ by
    rcases b with ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ <;> rcases zmod_three_cases v with rfl | rfl | rfl <;>
      rcases fin_three_cases x with rfl | rfl | rfl <;>
      · simp only [V, cubeAffineEntry, Fin.val_zero, Fin.val_one, fin3_two_val,
          ZMod.val_zero, ZMod.val_one, zmod3_two_val]; norm_num
  have hv_ent : ∀ b : Bool × Bool × Bool,
      3 * Real.log 2 ≤ ∑ v : ZMod 3, ∑ x : Fin 3, Real.negMulLog (cubeAffineEntry (V b) v x) := by
    have hlog : 4 * Real.log 2 ≤ 3 * Real.log 3 := by
      rw [show (4 : ℝ) * Real.log 2 = Real.log (2 ^ 4 : ℝ) by rw [Real.log_pow]; norm_num,
        show (3 : ℝ) * Real.log 3 = Real.log (3 ^ 3 : ℝ) by rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (by norm_num) (by norm_num)
    have h16 : Real.negMulLog (1 / 6) = (Real.log 2 + Real.log 3) / 6 := by
      rw [Real.negMulLog, one_div, Real.log_inv, show (6 : ℝ) = 2 * 3 by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]; ring
    have h13 : Real.negMulLog (1 / 3) = Real.log 3 / 3 := by
      rw [Real.negMulLog, one_div, Real.log_inv]; ring
    have h12 : Real.negMulLog (1 / 2) = Real.log 2 / 2 := by
      rw [Real.negMulLog, one_div, Real.log_inv]; ring
    have h23 : Real.negMulLog (2 / 3) = 2 * (Real.log 3 - Real.log 2) / 3 := by
      rw [Real.negMulLog, Real.log_div (by norm_num) (by norm_num)]; ring
    intro b; rcases b with ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ <;>
      · rw [sum_zmod_three]; simp only [Fin.sum_univ_three, V, cubeAffineEntry, Fin.val_zero,
          Fin.val_one, fin3_two_val, ZMod.val_zero, ZMod.val_one, zmod3_two_val]
        norm_num [Real.negMulLog_zero, h16, h13, h12, h23]; linarith
  have hconc : ∀ v : ZMod 3, ∀ x : Fin 3,
      ∑ b : Bool × Bool × Bool, W b * Real.negMulLog (cubeAffineEntry (V b) v x) ≤
        Real.negMulLog (cubeAffineEntry (α, β, γ) v x) := fun v x ↦ by
    have hj := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := W)
      (p := fun b ↦ cubeAffineEntry (V b) v x) hW_nn hW_sum fun b _ ↦ hv_nn b v x
    have hmix : ∑ b : Bool × Bool × Bool, W b • cubeAffineEntry (V b) v x =
        cubeAffineEntry (α, β, γ) v x := by
      rcases zmod_three_cases v with rfl | rfl | rfl <;>
        rcases fin_three_cases x with rfl | rfl | rfl <;>
        · simp [W, V, w1, cubeAffineEntry, ZMod.val_one, zmod3_two_val, Fintype.sum_prod_type]
          ring
    rw [hmix] at hj; simpa only [smul_eq_mul] using hj
  calc 3 * Real.log 2
      = ∑ b : Bool × Bool × Bool, W b * (3 * Real.log 2) := by
          rw [← Finset.sum_mul, hW_sum, one_mul]
    _ ≤ ∑ b : Bool × Bool × Bool, W b * ∑ v : ZMod 3, ∑ x : Fin 3,
          Real.negMulLog (cubeAffineEntry (V b) v x) := Finset.sum_le_sum fun b _ ↦
        mul_le_mul_of_nonneg_left (hv_ent b) (hW_nn b (Finset.mem_univ b))
    _ = ∑ v : ZMod 3, ∑ x : Fin 3, ∑ b : Bool × Bool × Bool,
          W b * Real.negMulLog (cubeAffineEntry (V b) v x) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ ≤ ∑ v : ZMod 3, ∑ x : Fin 3, Real.negMulLog (cubeAffineEntry (α, β, γ) v x) :=
        Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun x _ ↦ hconc v x

private lemma avgCondToken_entropy_ge_std (optPlan : OrderedPair 3 → Measure (Fin 3 × ZMod 3))
    (hOpt : ∀ p : OrderedPair 3, TauCeti.IsOptimalCoupling (arcMarkCost 3 3 3 (Real.pi / 6) 1 0)
      (optPlan p) (pairTokenPMF p).toMeasure (PMF.uniformFintype (ZMod 3)).toMeasure) :
    1 ≤ (3 : ℝ)⁻¹ * ∑ v : ZMod 3,
      (∑ x : Fin 3, Real.negMulLog (avgCondToken optPlan v x)) / Real.log 2 := by
  obtain ⟨α, β, γ, hα, hβ, hγ, havg⟩ := avgCondToken_param optPlan hOpt
  have hsum : 3 * Real.log 2 ≤
      ∑ v : ZMod 3, ∑ x : Fin 3, Real.negMulLog (avgCondToken optPlan v x) :=
    (sum_negMulLog_cubeAffineEntry_ge hα hβ hγ).trans_eq (Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun x _ ↦ congrArg Real.negMulLog (havg v x).symm)
  rw [← Finset.sum_div, ← mul_div_assoc, one_le_div (Real.log_pos (by norm_num))]; linarith

private lemma targetAngle_three_shift (φ : ℝ) (c v : ZMod 3) :
    targetAngle 3 3 φ c v = targetAngle 3 3 φ 0 (v + c) := by
  rw [targetAngle_eq_coe, targetAngle_eq_coe, ZMod.val_zero, Nat.cast_zero, Nat.cast_ofNat]
  have hreal : (v.val : ℝ) + c.val =
      ((v + c).val : ℝ) + 3 * (((v.val + c.val) / 3 : ℕ) : ℝ) := by
    exact_mod_cast (show v.val + c.val = (v + c).val + 3 * ((v.val + c.val) / 3) by
      rw [ZMod.val_add]; linarith [Nat.div_add_mod (v.val + c.val) 3])
  rw [← sub_eq_zero, ← AddCircle.coe_sub, show (2 * Real.pi * c.val / 3 +
      2 * Real.pi * v.val / 3 + φ) - (2 * Real.pi * 0 / 3 + 2 * Real.pi * (v + c).val / 3 + φ) =
      (((v.val + c.val) / 3 : ℕ) : ℤ) • (2 * Real.pi) by
    simp only [zsmul_eq_mul, Int.cast_natCast]; linear_combination ((2 * Real.pi) / 3) * hreal,
    AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]

/-- Generalization of `erratum_arcMark_odd_three_entropy_gap` to arbitrary `(π, c)`. -/
theorem erratum_arcMark_odd_three_entropy_gap_general
    (π : Equiv.Perm (Fin 3)) (c : ZMod 3) (optPlan : OrderedPair 3 → Measure (Fin 3 × ZMod 3))
    (hOpt : ∀ p : OrderedPair 3, TauCeti.IsOptimalCoupling (arcMarkCost 3 3 3 (Real.pi / 6) π c)
      (optPlan p) (pairTokenPMF p).toMeasure (PMF.uniformFintype (ZMod 3)).toMeasure) :
    (1 ≤ (3 : ℝ)⁻¹ * ∑ v : ZMod 3,
        (∑ x : Fin 3, Real.negMulLog (avgCondToken optPlan v x)) / Real.log 2) ∧
      (Real.logb 2 3 - (3 : ℝ)⁻¹ * ∑ v : ZMod 3,
        (∑ x : Fin 3, Real.negMulLog (avgCondToken optPlan v x)) / Real.log 2 ≤
          Real.logb 2 3 - 1) ∧ Real.logb 2 3 - 1 < 2 / 3 ∧ 2 / 3 = pairCapacityFormula 3 := by
  let optPlan' : OrderedPair 3 → Measure (Fin 3 × ZMod 3) := fun q ↦
    (optPlan ((permOrderedPairEquiv π).symm q)).map
      (Prod.map (π : Fin 3 → Fin 3) (Equiv.addRight c))
  have hOpt' : ∀ q : OrderedPair 3,
      TauCeti.IsOptimalCoupling (arcMarkCost 3 3 3 (Real.pi / 6) 1 0) (optPlan' q)
        (pairTokenPMF q).toMeasure (PMF.uniformFintype (ZMod 3)).toMeasure := fun q ↦
    isOptimalCoupling_pushforward π c ((permOrderedPairEquiv π).apply_symm_apply q) (fun x v ↦ by
      simp only [arcMarkCost_apply, tokenAngle_apply, Equiv.Perm.coe_one, id_eq]
      exact congrArg (fun a ↦ ENNReal.ofReal (dist _ a)) (targetAngle_three_shift _ c v).symm)
      (hOpt ((permOrderedPairEquiv π).symm q))
  have hsum_eq :
      ∑ v : ZMod 3, (∑ x : Fin 3, Real.negMulLog (avgCondToken optPlan v x)) / Real.log 2 =
        ∑ v : ZMod 3, (∑ x : Fin 3, Real.negMulLog (avgCondToken optPlan' v x)) / Real.log 2 := by
    rw [← Equiv.sum_comp (Equiv.addRight c) fun v' ↦
      (∑ x' : Fin 3, Real.negMulLog (avgCondToken optPlan' v' x')) / Real.log 2]
    refine Finset.sum_congr rfl fun v _ ↦ congrArg (· / Real.log 2) ?_
    change _ = ∑ x' : Fin 3, Real.negMulLog (avgCondToken optPlan' (v + c) x')
    rw [← Equiv.sum_comp π fun x' ↦ Real.negMulLog (avgCondToken optPlan' (v + c) x')]
    refine Finset.sum_congr rfl fun x _ ↦ congrArg Real.negMulLog ?_
    rw [avgCondToken_apply, avgCondToken_apply]; congr 1
    refine ((permOrderedPairEquiv π).symm.sum_comp
      (fun p ↦ ((3 : ℕ) : ℝ) * (optPlan p {(x, v)}).toReal)).symm.trans
      (Finset.sum_congr rfl fun q _ ↦ congrArg (((3 : ℕ) : ℝ) * ·) ?_)
    rw [Measure.map_apply (Measurable.of_discrete.prodMap Measurable.of_discrete)
      (measurableSet_singleton _), show (Prod.map (π : Fin 3 → Fin 3) (Equiv.addRight c))
      ⁻¹' {(π x, v + c)} = {(x, v)} by ext ⟨a, b⟩; simp [π.injective.eq_iff]]
  have hbits : 1 ≤ (3 : ℝ)⁻¹ * ∑ v : ZMod 3,
      (∑ x : Fin 3, Real.negMulLog (avgCondToken optPlan v x)) / Real.log 2 := by
    rw [hsum_eq]; exact avgCondToken_entropy_ge_std optPlan' hOpt'
  exact ⟨hbits, by linarith, logb_two_three_sub_one_lt_two_thirds, pairCapacityFormula_three.symm⟩

/-- **Discrepancy 3b (`mydraft.tex:402-408, 883-951`)**: for `N = 3, p = r = 3, φ = π / 6`,
at `π = 1, c = 0`, EVERY family of optimal couplings `optPlan` has averaged conditional entropy
`≥ 1` bit. -/
theorem erratum_arcMark_odd_three_entropy_gap
    (optPlan : OrderedPair 3 → Measure (Fin 3 × ZMod 3))
    (hOpt : ∀ p : OrderedPair 3, TauCeti.IsOptimalCoupling (arcMarkCost 3 3 3 (Real.pi / 6) 1 0)
      (optPlan p) (pairTokenPMF p).toMeasure (PMF.uniformFintype (ZMod 3)).toMeasure) :
    (1 ≤ (3 : ℝ)⁻¹ * ∑ v : ZMod 3,
        (∑ x : Fin 3, Real.negMulLog (avgCondToken optPlan v x)) / Real.log 2) ∧
      (Real.logb 2 3 - (3 : ℝ)⁻¹ * ∑ v : ZMod 3,
        (∑ x : Fin 3, Real.negMulLog (avgCondToken optPlan v x)) / Real.log 2 ≤
          Real.logb 2 3 - 1) ∧ Real.logb 2 3 - 1 < 2 / 3 ∧ 2 / 3 = pairCapacityFormula 3 :=
  erratum_arcMark_odd_three_entropy_gap_general 1 0 optPlan hOpt

/-- Averaged optimal-transport conditional token distribution at `(π, c, v)` for
`N = p = r = 3, φ = π / 6`. -/
@[nolint defsWithUnderscore]
noncomputable def arcMarkOddThreeCondPMF (π : Equiv.Perm (Fin 3)) (c v : ZMod 3) : PMF (Fin 3) :=
  avgCondTokenPMF (fun p ↦ arcMarkOptimalPlan 3 3 3 (Real.pi / 6) π c (pairTokenPMF p))
    (fun p ↦ arcMarkOptimalPlan_isCoupling 3 3 3 (Real.pi / 6) π c (pairTokenPMF p))
    (by norm_num) v

lemma arcMarkOddThreeCondPMF_def (π : Equiv.Perm (Fin 3)) (c v : ZMod 3) :
    arcMarkOddThreeCondPMF π c v = avgCondTokenPMF
      (fun p ↦ arcMarkOptimalPlan 3 3 3 (Real.pi / 6) π c (pairTokenPMF p))
      (fun p ↦ arcMarkOptimalPlan_isCoupling 3 3 3 (Real.pi / 6) π c (pairTokenPMF p))
      (by norm_num) v := by rfl

/-- Fixed-permutation ArcMark `N = 3, p = r = 3, φ = π / 6` channel `c ↦ (x, v)`. -/
@[nolint defsWithUnderscore]
noncomputable def arcMarkOddThreeChannel (π : Equiv.Perm (Fin 3)) :
    DiscreteChannel (ZMod 3) (Fin 3 × ZMod 3) := fun c ↦
  (PMF.uniformFintype (ZMod 3)).bind fun v ↦ (arcMarkOddThreeCondPMF π c v).map fun x ↦ (x, v)

lemma arcMarkOddThreeChannel_def (π : Equiv.Perm (Fin 3)) : arcMarkOddThreeChannel π = fun c ↦
    (PMF.uniformFintype (ZMod 3)).bind fun v ↦
      (arcMarkOddThreeCondPMF π c v).map fun x ↦ (x, v) := by rfl

/-- Full side-information ArcMark `N = 3, p = r = 3, φ = π / 6` channel `c ↦ (x, (v, π))`. -/
@[nolint defsWithUnderscore]
noncomputable def arcMarkOddThreeFullChannel :
    DiscreteChannel (ZMod 3) (Fin 3 × ZMod 3 × Equiv.Perm (Fin 3)) := fun c ↦
  (PMF.uniformFintype (ZMod 3 × Equiv.Perm (Fin 3))).bind fun s ↦
    (arcMarkOddThreeCondPMF s.2 c s.1).map fun x ↦ (x, s)

lemma arcMarkOddThreeFullChannel_def : arcMarkOddThreeFullChannel = fun c ↦
    (PMF.uniformFintype (ZMod 3 × Equiv.Perm (Fin 3))).bind fun s ↦
      (arcMarkOddThreeCondPMF s.2 c s.1).map fun x ↦ (x, s) := by rfl

/-- For every `(π, c)`, the averaged conditional entropy of `arcMarkOddThreeCondPMF π c`
is at least `Real.log 2` nats (`1` bit). -/
theorem arcMarkOpt_avg_entropy_ge (π : Equiv.Perm (Fin 3)) (c : ZMod 3) :
    Real.log 2 ≤ (3 : ℝ)⁻¹ * ∑ v : ZMod 3,
      pmfShannonEntropyReal (arcMarkOddThreeCondPMF π c v) := by
  have hgap := (erratum_arcMark_odd_three_entropy_gap_general π c
    (fun p ↦ arcMarkOptimalPlan 3 3 3 (Real.pi / 6) π c (pairTokenPMF p))
    (fun p ↦ arcMarkOptimalPlan_spec 3 3 3 (Real.pi / 6) π c (pairTokenPMF p))).1
  simp_rw [arcMarkOddThreeCondPMF_def, pmfShannonEntropyReal_def, toReal_avgCondTokenPMF_apply]
  rw [← Finset.sum_div, ← mul_div_assoc, one_le_div (Real.log_pos (by norm_num))] at hgap; linarith

private lemma sideInfoChannel_mutualInfo_le {S : Type*} [Fintype S] [Nonempty S]
    (condLaw : ZMod 3 → S → PMF (Fin 3)) (hcond : ∀ c : ZMod 3,
      Real.log 2 ≤ (Fintype.card S : ℝ)⁻¹ * ∑ s : S, pmfShannonEntropyReal (condLaw c s))
    (p_in : PMF (ZMod 3)) :
    let W : DiscreteChannel (ZMod 3) (Fin 3 × S) := fun c ↦
      (PMF.uniformFintype S).bind fun s ↦ (condLaw c s).map fun x ↦ (x, s)
    channelMutualInfo p_in W ≤ Real.logb 2 3 - 1 := by
  intro W; have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS_pos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have hW_apply : ∀ (c : ZMod 3) (x : Fin 3) (s : S),
      (W c (x, s)).toReal = (Fintype.card S : ℝ)⁻¹ * (condLaw c s x).toReal := fun c x s ↦ by
    dsimp only [W]; rw [PMF.bind_apply, tsum_eq_single s]
    · rw [PMF.map_apply, tsum_eq_single x (fun x' hx' ↦ by simp [hx'.symm])]
      simp [PMF.uniformFintype_apply]
    · intro s' hs'; rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [hs'.symm], mul_zero]
  have hW_ent : ∀ c : ZMod 3,
      Real.log (Fintype.card S) + Real.log 2 ≤ pmfShannonEntropyReal (W c) := fun c ↦ by
    rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [hW_apply, Real.negMulLog_mul, Finset.sum_add_distrib]
    have h1 : ∑ s : S, ∑ x : Fin 3, (condLaw c s x).toReal *
        Real.negMulLog (Fintype.card S : ℝ)⁻¹ = Real.log (Fintype.card S) := by
      simp_rw [fun s ↦ show ∑ x : Fin 3, (condLaw c s x).toReal *
          Real.negMulLog (Fintype.card S : ℝ)⁻¹ = Real.negMulLog (Fintype.card S : ℝ)⁻¹ by
        rw [← Finset.sum_mul, (condLaw c s).sum_toReal_eq_one, one_mul],
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.negMulLog, Real.log_inv]
      field_simp [hS_pos.ne']
    have h2 : ∑ s : S, ∑ x : Fin 3, (Fintype.card S : ℝ)⁻¹ *
        Real.negMulLog (condLaw c s x).toReal =
        (Fintype.card S : ℝ)⁻¹ * ∑ s : S, pmfShannonEntropyReal (condLaw c s) := by
      simp_rw [← Finset.mul_sum, pmfShannonEntropyReal_def]
    rw [h1, h2]; linarith [hcond c]
  have hout : pmfShannonEntropyReal (channelOutputPMF p_in W) ≤
      Real.log 3 + Real.log (Fintype.card S) := by
    refine (pmfShannonEntropyReal_le_log_card _).trans_eq ?_
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Real.log_mul (by norm_num) hS_pos.ne']
    norm_num
  have havg : Real.log (Fintype.card S) + Real.log 2 ≤
      ∑ c : ZMod 3, (p_in c).toReal * pmfShannonEntropyReal (W c) := calc
    Real.log (Fintype.card S) + Real.log 2
      = ∑ c : ZMod 3, (p_in c).toReal * (Real.log (Fintype.card S) + Real.log 2) := by
          rw [← Finset.sum_mul, p_in.sum_toReal_eq_one, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hW_ent c) ENNReal.toReal_nonneg
  rw [channelMutualInfo_def, Real.logb, sub_div, show Real.log 3 / Real.log 2 - 1 =
    (Real.log 3 - Real.log 2) / Real.log 2 by rw [sub_div, div_self hlog2.ne'], ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) hlog2.le

private lemma odd_three_channel_cap_lt {Y : Type*} [Fintype Y]
    {W : DiscreteChannel (ZMod 3) Y}
    (hbound : ∀ p_in : PMF (ZMod 3), channelMutualInfo p_in W ≤ Real.logb 2 3 - 1) :
    (∀ p_in : PMF (ZMod 3), channelMutualInfo p_in W ≤ Real.logb 2 3 - 1) ∧
      channelMutualInfo (PMF.uniformFintype (ZMod 3)) W < pairCapacityFormula 3 ∧
      infoCapacity W ≤ Real.logb 2 3 - 1 ∧ infoCapacity W < pairCapacityFormula 3 := by
  have hcap : infoCapacity W ≤ Real.logb 2 3 - 1 := by
    rw [infoCapacity_def]
    exact csSup_le ⟨_, ⟨PMF.uniformFintype (ZMod 3), rfl⟩⟩ fun _ ⟨p, hp⟩ ↦ hp ▸ hbound p
  have hlt : Real.logb 2 3 - 1 < pairCapacityFormula 3 :=
    logb_two_three_sub_one_lt_two_thirds.trans_eq pairCapacityFormula_three.symm
  exact ⟨hbound, (hbound (PMF.uniformFintype (ZMod 3))).trans_lt hlt, hcap, hcap.trans_lt hlt⟩

/-- **Channel mutual information corollary (`N = 3, p = r = 3, φ = π / 6`, fixed `π`)**:
both `channelMutualInfo` and `infoCapacity` of `arcMarkOddThreeChannel π` are strictly below
`pairCapacityFormula 3 = 2 / 3`. -/
theorem erratum_arcMark_odd_three_channelMutualInfo_lt (π : Equiv.Perm (Fin 3)) :
    (∀ p_in : PMF (ZMod 3), channelMutualInfo p_in (arcMarkOddThreeChannel π) ≤ Real.logb 2 3 - 1) ∧
      channelMutualInfo (PMF.uniformFintype (ZMod 3)) (arcMarkOddThreeChannel π) <
        pairCapacityFormula 3 ∧ infoCapacity (arcMarkOddThreeChannel π) ≤ Real.logb 2 3 - 1 ∧
      infoCapacity (arcMarkOddThreeChannel π) < pairCapacityFormula 3 :=
  odd_three_channel_cap_lt fun p_in ↦ sideInfoChannel_mutualInfo_le (S := ZMod 3)
    (arcMarkOddThreeCondPMF π) (fun c ↦ by simpa using arcMarkOpt_avg_entropy_ge π c) p_in

/-- **Full side-information channel mutual information corollary (`N = 3, p = r = 3, φ = π / 6`)**:
`channelMutualInfo` and `infoCapacity` of `arcMarkOddThreeFullChannel` are strictly below
`pairCapacityFormula 3 = 2 / 3`. -/
theorem erratum_arcMark_odd_three_full_channelMutualInfo_lt :
    (∀ p_in : PMF (ZMod 3),
      channelMutualInfo p_in arcMarkOddThreeFullChannel ≤ Real.logb 2 3 - 1) ∧
      channelMutualInfo (PMF.uniformFintype (ZMod 3)) arcMarkOddThreeFullChannel <
        pairCapacityFormula 3 ∧ infoCapacity arcMarkOddThreeFullChannel ≤ Real.logb 2 3 - 1 ∧
      infoCapacity arcMarkOddThreeFullChannel < pairCapacityFormula 3 := by
  refine odd_three_channel_cap_lt fun p_in ↦ sideInfoChannel_mutualInfo_le
    (S := ZMod 3 × Equiv.Perm (Fin 3)) (fun c s ↦ arcMarkOddThreeCondPMF s.2 c s.1)
    (fun c ↦ ?_) p_in
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_ofNat, mul_inv, mul_comm (3 : ℝ)⁻¹,
    mul_assoc, Fintype.sum_prod_type_right]
  have havg := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin 3))))
    fun π _ ↦ arcMarkOpt_avg_entropy_ge π c
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at havg
  have hcard : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin 3)) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Finset.mul_sum]; exact (le_inv_mul_iff₀ hcard).mpr (by simpa [mul_comm] using havg)

private lemma arcMarkPairChannel_three_eq :
    arcMarkPairChannel 3 3 = arcMarkOddThreeFullChannel := by
  ext c ⟨x, v, π⟩
  rw [arcMarkPairChannel_apply 3 3 (by norm_num) c x v π,
    arcMarkOddThreeFullChannel_def, PMF.bind_apply, tsum_fintype,
    Fintype.sum_prod_type]
  have hinner : ∀ v' : ZMod 3,
      (∑ π' : Equiv.Perm (Fin 3),
        PMF.uniformFintype (ZMod 3 × Equiv.Perm (Fin 3)) (v', π') *
          ((arcMarkOddThreeCondPMF π' c v').map fun x' ↦ (x', (v', π'))) (x, v, π)) =
      if v' = v then
        PMF.uniformFintype (ZMod 3 × Equiv.Perm (Fin 3)) (v, π) *
          arcMarkOddThreeCondPMF π c v x
      else 0 := fun v' ↦ by
    by_cases hv : v' = v
    · subst hv; simp only [ite_true]
      rw [Finset.sum_eq_single π (fun π' _ hπ' ↦ by
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun x' ↦ by simp [hπ'.symm], mul_zero])
        (fun h ↦ absurd (Finset.mem_univ π) h)]
      rw [PMF.map_apply, tsum_eq_single x (fun x' hx' ↦ by simp [hx'.symm])]; simp
    · simp only [hv, ite_false]
      refine Finset.sum_eq_zero fun π' _ ↦ ?_
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun x' ↦ by simp [Ne.symm hv], mul_zero]
  simp_rw [hinner]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [PMF.uniformFintype_apply,
    Fintype.card_prod, ZMod.card, Fintype.card_perm, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_ofNat, arcMarkOddThreeCondPMF_def, avgCondTokenPMF_def, PMF.bind_apply,
    tsum_fintype]
  simp_rw [PMF.uniformFintype_apply, card_orderedPair, ← Finset.mul_sum,
    show Real.pi / (2 * ((3 : ℕ) : ℝ)) = Real.pi / 6 by push_cast; ring]

private lemma logb_two_three_sub_one_lt_three_fifths : Real.logb 2 3 - 1 < (3 : ℝ) / 5 := by
  rw [sub_lt_iff_lt_add, Real.logb, div_lt_iff₀ (Real.log_pos (by norm_num))]
  have hlt : Real.log (3 ^ 5 : ℝ) < Real.log (2 ^ 8 : ℝ) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hlt; push_cast at hlt; linarith

/-- **General operational counterexample to Theorem 4.3 (`mydraft.tex:402-408`) at `N = p = r = 3`**
for every rate `R > Real.logb 2 3 - 1`, every bit-count schedule `k : ℕ → ℕ` with
`∀ n, 1 ≤ n → R ≤ (k n : ℝ) / n`, and every penalty `f : ℝ → WithTop ℝ`, NO sequence of
generator matrices `G n` makes `schemeErrProb` of `arcMarkWatermarkScheme` converge to `0`. -/
theorem erratum_arcMark_odd_three_not_achieves_capacity_general
    {R : ℝ} (hR : Real.logb 2 3 - 1 < R) (k : ℕ → ℕ) (hk : ∀ n : ℕ, 1 ≤ n → R ≤ (k n : ℝ) / n)
    (f : ℝ → WithTop ℝ) :
    ¬ ∃ G : ∀ n : ℕ, Matrix (Fin (k n)) (Fin n) (ZMod 3),
        Filter.Tendsto (fun n : ℕ ↦ schemeErrProb
          (arcMarkWatermarkScheme 3 3 3 (Real.pi / (2 * 3)) (G n) f)
          (arcMarkSecretMeasure 3 3) (uniformPairMeasure 3) pairTokenPMF)
          Filter.atTop (nhds 0) := by
  rintro ⟨G, hG⟩
  let C : ∀ n : ℕ,
      ChannelBlockCode (ZMod 3) (Fin 3 × ZMod 3 × Equiv.Perm (Fin 3)) n (2 ^ k n) := fun n ↦
    ⟨fun m ↦ arcMarkCodeword (G n) (finPowTwoEquivBitVec _ m),
      fun y ↦ arcMarkDecode (Real.pi / (2 * 3)) (G n) f
        (fun t ↦ (y t).1) (fun t ↦ ((y t).2.1, (y t).2.2))⟩
  have herr : Filter.Tendsto (fun n ↦ avgBlockError (arcMarkPairChannel 3 3) (C n))
      Filter.atTop (nhds 0) := by
    refine hG.congr fun n ↦ ?_
    exact schemeErrProb_arcMarkWatermarkScheme_eq_avgBlockError (N := 3) (r := 3)
      (by norm_num) (G n) f
  have hR_le : R ≤ infoCapacity (arcMarkPairChannel 3 3) := by
    refine le_infoCapacity_of_tendsto_avgBlockError (arcMarkPairChannel 3 3)
      (M := fun n ↦ 2 ^ k n) (C := C) ?_ herr
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    refine ⟨Nat.one_le_two_pow, ?_⟩
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    exact hk n hn
  have hcap_le := erratum_arcMark_odd_three_full_channelMutualInfo_lt.2.2.1
  rw [← arcMarkPairChannel_three_eq] at hcap_le
  linarith

/-- **Operational counterexample to Theorem 4.3 (`mydraft.tex:402-408`) at `N = p = r = 3`**:
at rate `R = 3 / 5 < 2 / 3 = watermarkOperationalCapacity (uniformPairMeasure 3) pairTokenPMF`,
NO sequence of generator matrices `G n` makes `schemeErrProb` of `arcMarkWatermarkScheme`
converge to `0`. -/
theorem erratum_arcMark_odd_three_not_achieves_capacity :
    let R : ℝ := 3 / 5
    0 ≤ R ∧ R < watermarkOperationalCapacity (uniformPairMeasure 3) pairTokenPMF ∧
      ¬ ∃ G : ∀ n : ℕ, Matrix (Fin ⌈(n : ℝ) * R⌉₊) (Fin n) (ZMod 3),
          Filter.Tendsto (fun n : ℕ ↦ schemeErrProb
            (arcMarkWatermarkScheme 3 3 3 (Real.pi / (2 * 3)) (G n)
              (arcMarkLogPenalty (Real.pi - Real.pi / (2 * 3))))
            (arcMarkSecretMeasure 3 3) (uniformPairMeasure 3) pairTokenPMF)
            Filter.atTop (nhds 0) := by
  intro R
  refine ⟨by norm_num, ?_, erratum_arcMark_odd_three_not_achieves_capacity_general
    logb_two_three_sub_one_lt_three_fifths (fun n ↦ ⌈(n : ℝ) * R⌉₊) (fun n hn ↦ ?_) _⟩
  · rw [watermarkOperationalCapacity_uniformPairMeasure_three]; norm_num
  · rw [le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm]; exact Nat.le_ceil _

end ArcMarkOddThreeGap

end Papers.arxiv_2602_07235
