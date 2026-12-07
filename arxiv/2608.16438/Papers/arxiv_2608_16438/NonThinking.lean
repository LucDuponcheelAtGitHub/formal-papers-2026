module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Pass, "The Value of a Prompt: An
   LLM-Relative Kolmogorov-Complexity Approach", arXiv:2608.16438 (v2),
   https://arxiv.org/abs/2608.16438v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16438.ProgramDefs

import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Non-Thinking Prompt Value, Arithmetic Decoding, and Dyadic Interval Bounds

This module formalizes the non-thinking LLM-relative Kolmogorov complexity results, arithmetic
decoding and successive interval refinement, likelihood-ratio decomposition, two-bit coding
equivalence, prompt-leverage witnesses, and linear-query log-probability evaluation of Rafael Pass,
*"The Value of a Prompt: An LLM-Relative Kolmogorov-Complexity Approach"* (`arXiv:2608.16438v2`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_16438.dyadic_subinterval_exists`, `intervalProgK_ne_top_of_Ico`,
  `intervalProgK_bounds`, `intervalProgK_eq_top_of_empty`: dyadic subinterval existence and
  two-bit bounds on minimum dyadic program length `K(J)`.
* `Papers.arxiv_2608_16438.AutoregressiveLLM.progLeftEndpoint_mem_outputInterval_of_forces`,
  `forces_unique_output`, `exists_dyadicInterval_of_length_subset_Ico_iff`, `progK_eq_natFind`,
  `refinedInterval`, `refinedInterval_terminatedSeq`,
  `progLeftEndpoint_mem_refinedInterval_iff_of_forces`: unique arithmetic-decoding recovery from
  `ω_π`, closed-form leftmost dyadic interval test, and equivalence of successive interval
  refinement with `outputInterval`.
* `Papers.arxiv_2608_16438.AutoregressiveLLM.aprioriPromptVal_eq_logb_ratio`,
  `aprioriPromptVal_eq_tokenwise_sum`: likelihood-ratio and tokenwise log-ratio formulas for
  measured non-thinking prompt value.
* `Papers.arxiv_2608_16438.AutoregressiveLLM.aprioriK_le_progK`,
  `progK_lt_aprioriK_add_two`, `progK_sub_aprioriK_bounds`,
  `abs_progPromptVal_sub_aprioriPromptVal_lt_two`: algorithmic semantics relating `K_M` and
  `\widetilde{K}_M` (and `Val_M` and `\widetilde{Val}_M`) within two bits.
* `Papers.arxiv_2608_16438.rem_leverage_arbitrarily_negative`,
  `rem_leverage_one_token_arbitrarily_large`: constructive `AutoregressiveLLM Bool` witnesses
  exhibiting arbitrarily negative prompt value and arbitrarily large single-token prompt value.
* `Papers.arxiv_2608_16438.promptValLogQueries`, `evalPromptValFromLogProbs`,
  `AutoregressiveLLM.evalPromptValFromLogProbs_exact`,
  `AutoregressiveLLM.evalPromptValFromLogProbs_approx`: exact and approximate linear-query
  evaluation of `\widetilde{Val}_M(p; z)` from `2(|z| + 1)` next-token log-probability queries.

## Source correspondence

* `prompt_value_final.tex`, lines 538–599 (arithmetic decoding and Footnote 2).
* `prompt_value_final.tex`, Corollary `\label{cor:ratio}` and `\label{eq:tokenwise}`
  (lines 623–632).
* `prompt_value_final.tex`, Theorem `\label{thm:semantics}`, and
  `\label{eq:threebits}` (lines 643–656, 2041–2063).
* `prompt_value_final.tex`, Remark `\label{rem:leverage}` (lines 668–677).
* `prompt_value_final.tex`, Theorem `\label{thm:efficient}` (lines 682–697).
* `prompt_value_final.tex`, Appendix `\label{app:dyadic}`, Lemma `\label{lem:subinterval}`,
  Lemma `\label{thm:dyadic}`, and `\label{eq:dyadicbound}` (lines 1984–2040).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_16438

open Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Dyadic subintervals and minimum program-length bounds -/

private theorem Ico_endpoints_of_subset_Ico {L R a b : ℝ} (hLR : L < R)
    (hsub : Set.Ico L R ⊆ Set.Ico a b) : a ≤ L ∧ R ≤ b := by
  have hL : L ∈ Set.Ico a b := hsub ⟨le_rfl, hLR⟩
  refine ⟨hL.1, ?_⟩
  by_contra hbR
  rw [not_le] at hbR
  have hb_mem : b ∈ Set.Ico a b := hsub ⟨hL.2.le, hbR⟩
  exact lt_irrefl b hb_mem.2

private theorem logb_two_one_div_two_pow (m : ℕ) :
    Real.logb 2 ((1 : ℝ) / (2 : ℝ) ^ m) = -(m : ℝ) := by
  rw [one_div, ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]

/-- Every half-open interval `[a, b) ⊆ [0, 1)` of positive length `b - a > 0` contains a dyadic
program interval `D_π` of length `(1 : ℝ) / 2 ^ |π|` strictly greater than `(b - a) / 4`. -/
theorem dyadic_subinterval_exists {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ π : List Bool, dyadicInterval π ⊆ Set.Ico a b ∧
      (b - a) / 4 < (1 : ℝ) / (2 : ℝ) ^ π.length := by
  classical
  have hlen_pos : 0 < b - a := sub_pos.mpr hab
  have hex : ∃ m : ℕ, (1 : ℝ) / (2 : ℝ) ^ m ≤ (b - a) / 2 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / (b - a))
    refine ⟨N, ?_⟩
    have hpow : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    have hgt : 2 / (b - a) < (2 : ℝ) ^ N := hN.trans hpow
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)]
    have hmul : 2 < (2 : ℝ) ^ N * (b - a) := (div_lt_iff₀ hlen_pos).mp hgt
    linarith
  let m : ℕ := Nat.find hex
  have hm_spec : (1 : ℝ) / (2 : ℝ) ^ m ≤ (b - a) / 2 := Nat.find_spec hex
  have hm_ne_zero : m ≠ 0 := by
    intro hm0
    have h1 : (1 : ℝ) ≤ (b - a) / 2 := by simpa [hm0] using hm_spec
    linarith
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne_zero
  let j : ℕ := m - 1
  have hjm : j + 1 = m := Nat.sub_add_cancel hm_pos
  have hj_min : (b - a) / 2 < (1 : ℝ) / (2 : ℝ) ^ j := not_le.mp (Nat.find_min hex (by omega))
  have hs_gt : (b - a) / 4 < (1 : ℝ) / (2 : ℝ) ^ m := by
    have hpow_eq : (1 : ℝ) / (2 : ℝ) ^ j = 2 * ((1 : ℝ) / (2 : ℝ) ^ m) := by
      rw [← hjm, pow_succ]; ring
    linarith
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  let k : ℕ := ⌈a * (2 : ℝ) ^ m⌉₊
  have ha_le : a ≤ (k : ℝ) / (2 : ℝ) ^ m := (le_div_iff₀ hpow_pos).mpr (Nat.le_ceil _)
  have hk_lt_add : (k : ℝ) < a * (2 : ℝ) ^ m + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg ha hpow_pos.le)
  have hk_right_lt : ((k : ℝ) + 1) / (2 : ℝ) ^ m < b := by
    have h1 : ((k : ℝ) + 1) / (2 : ℝ) ^ m < a + 2 * ((1 : ℝ) / (2 : ℝ) ^ m) := by
      rw [div_lt_iff₀ hpow_pos]
      have h2 : (a + 2 * ((1 : ℝ) / (2 : ℝ) ^ m)) * (2 : ℝ) ^ m = a * (2 : ℝ) ^ m + 2 := by
        field_simp
      linarith
    linarith
  have hk_lt_pow : k < 2 ^ m := by
    have hltR : (k : ℝ) + 1 < (2 : ℝ) ^ m := (div_lt_one hpow_pos).mp (hk_right_lt.trans_le hb)
    have hk_le : k + 1 ≤ 2 ^ m := by exact_mod_cast hltR.le
    omega
  refine ⟨natToProg m k, ?_, by simpa [length_natToProg] using hs_gt⟩
  rw [dyadicInterval_def, length_natToProg, progNat_natToProg m k hk_lt_pow]
  exact fun r ⟨hr1, hr2⟩ ↦ ⟨ha_le.trans hr1, hr2.trans hk_right_lt⟩

@[simp]
theorem intervalProgK_empty : intervalProgK ∅ = ⊤ := by
  rw [intervalProgK_def, sInf_eq_top]
  rintro n ⟨π, hsub, -⟩
  exact (hsub (progLeftEndpoint_mem_dyadicInterval π)).elim

/-- When `b ≤ a`, the half-open interval `[a, b)` is empty, so its minimum dyadic program length
`intervalProgK (Set.Ico a b)` is `⊤`. -/
theorem intervalProgK_eq_top_of_empty {a b : ℝ} (hab : b ≤ a) :
    intervalProgK (Set.Ico a b) = ⊤ := by
  rw [Set.Ico_eq_empty (not_lt.mpr hab), intervalProgK_empty]

/-- Whenever `intervalProgK J ≠ ⊤`, there exists a shortest binary program `π` with
`dyadicInterval π ⊆ J` and `(π.length : ℕ∞) = intervalProgK J`. -/
theorem exists_dyadicInterval_eq_intervalProgK {J : Set ℝ} (hne : intervalProgK J ≠ ⊤) :
    ∃ π : List Bool, dyadicInterval π ⊆ J ∧ (π.length : ℕ∞) = intervalProgK J := by
  lift intervalProgK J to ℕ using hne with m hm
  by_contra hno
  push Not at hno
  have hge : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := by
    rw [hm, intervalProgK_def]
    refine le_sInf ?_
    rintro _ ⟨π, hsub, rfl⟩
    have hle : (m : ℕ∞) ≤ (π.length : ℕ∞) := by
      rw [hm, intervalProgK_def]
      exact sInf_le ⟨π, hsub, rfl⟩
    have hlt : m < π.length :=
      ENat.natCast_lt_natCast.mp (lt_of_le_of_ne hle (hno π hsub).symm)
    exact_mod_cast hlt
  exact (Nat.not_succ_le_self m) (Nat.cast_le.mp hge)

/-- Every half-open interval `[a, b) ⊆ [0, 1)` of positive length has finite minimum dyadic program
length `intervalProgK (Set.Ico a b) ≠ ⊤`. -/
theorem intervalProgK_ne_top_of_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    intervalProgK (Set.Ico a b) ≠ ⊤ := by
  obtain ⟨π, hsub, -⟩ := dyadic_subinterval_exists ha hab hb
  have hle : intervalProgK (Set.Ico a b) ≤ (π.length : ℕ∞) := by
    rw [intervalProgK_def]
    exact sInf_le ⟨π, hsub, rfl⟩
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top π.length) hle

private theorem neg_logb_le_length_of_dyadicInterval_subset_Ico {a b : ℝ} {π : List Bool}
    (hsub : dyadicInterval π ⊆ Set.Ico a b) :
    -Real.logb 2 (b - a) ≤ (π.length : ℝ) := by
  rw [dyadicInterval_def] at hsub
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ π.length := by positivity
  have hLR : (progNat π : ℝ) / (2 : ℝ) ^ π.length <
      ((progNat π : ℝ) + 1) / (2 : ℝ) ^ π.length :=
    div_lt_div_of_pos_right (by linarith) hpow_pos
  obtain ⟨haL, hRb⟩ := Ico_endpoints_of_subset_Ico hLR hsub
  have hwidth_le : (1 : ℝ) / (2 : ℝ) ^ π.length ≤ b - a := by
    have hdiff : ((progNat π : ℝ) + 1) / (2 : ℝ) ^ π.length -
        (progNat π : ℝ) / (2 : ℝ) ^ π.length = (1 : ℝ) / (2 : ℝ) ^ π.length := by ring
    linarith
  have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hwidth_le
  rw [logb_two_one_div_two_pow] at hlog_le
  linarith

/-- Two-sided dyadic interval bound: for any `[a, b) ⊆ [0, 1)` with `a < b`, the minimum dyadic
program length `K(J) = intervalProgK (Set.Ico a b)` satisfies
`-log₂ (b - a) ≤ K(J) < -log₂ (b - a) + 2`. -/
theorem intervalProgK_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    -Real.logb 2 (b - a) ≤ ((intervalProgK (Set.Ico a b) : ℝ≥0∞)).toReal ∧
      ((intervalProgK (Set.Ico a b) : ℝ≥0∞)).toReal < -Real.logb 2 (b - a) + 2 := by
  obtain ⟨π_min, hsub_min, hlen_min⟩ :=
    exists_dyadicInterval_eq_intervalProgK (intervalProgK_ne_top_of_Ico ha hab hb)
  have htoReal_min : ((intervalProgK (Set.Ico a b) : ℝ≥0∞)).toReal = (π_min.length : ℝ) := by
    rw [← hlen_min]; simp
  refine ⟨htoReal_min ▸ neg_logb_le_length_of_dyadicInterval_subset_Ico hsub_min, ?_⟩
  obtain ⟨π_up, hsub_up, hgt_up⟩ := dyadic_subinterval_exists ha hab hb
  have hle_min : π_min.length ≤ π_up.length := by
    have h1 : (π_min.length : ℕ∞) ≤ (π_up.length : ℕ∞) := by
      rw [hlen_min, intervalProgK_def]
      exact sInf_le ⟨π_up, hsub_up, rfl⟩
    exact Nat.cast_le.mp h1
  have hlen_pos : 0 < b - a := sub_pos.mpr hab
  have hlog_lt :
      Real.logb 2 ((b - a) / 4) < Real.logb 2 ((1 : ℝ) / (2 : ℝ) ^ π_up.length) :=
    Real.logb_lt_logb (by norm_num) (by positivity) hgt_up
  have hlog_div4 : Real.logb 2 ((b - a) / 4) = Real.logb 2 (b - a) - 2 := by
    rw [Real.logb_div hlen_pos.ne' (by norm_num),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)]
  rw [hlog_div4, logb_two_one_div_two_pow] at hlog_lt
  have hcast_le : (π_min.length : ℝ) ≤ (π_up.length : ℝ) := Nat.cast_le.mpr hle_min
  rw [htoReal_min]
  linarith

/-! ### Arithmetic decoding, leftmost dyadic test, and successive interval refinement -/

/-- A dyadic interval of length `2 ^ (-m)` lies inside `[a, b)` (with `b ≤ 1`) if and only if the
leftmost dyadic candidate `k_m = ⌈a · 2^m⌉₊` satisfies `(k_m + 1) / 2^m ≤ b`. -/
theorem exists_dyadicInterval_of_length_subset_Ico_iff {a b : ℝ} (hb : b ≤ 1) (m : ℕ) :
    (∃ π : List Bool, π.length = m ∧ dyadicInterval π ⊆ Set.Ico a b) ↔
      ((⌈a * (2 : ℝ) ^ m⌉₊ : ℝ) + 1) / (2 : ℝ) ^ m ≤ b := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  constructor
  · rintro ⟨π, rfl, hsub⟩
    rw [dyadicInterval_def] at hsub
    have hLR : (progNat π : ℝ) / (2 : ℝ) ^ π.length <
        ((progNat π : ℝ) + 1) / (2 : ℝ) ^ π.length :=
      div_lt_div_of_pos_right (by linarith) hpow_pos
    obtain ⟨haL, hRb⟩ := Ico_endpoints_of_subset_Ico hLR hsub
    have hceil_le : ⌈a * (2 : ℝ) ^ π.length⌉₊ ≤ progNat π :=
      Nat.ceil_le.mpr ((le_div_iff₀ hpow_pos).mp haL)
    have hcast_le : (⌈a * (2 : ℝ) ^ π.length⌉₊ : ℝ) + 1 ≤ (progNat π : ℝ) + 1 := by
      have : (⌈a * (2 : ℝ) ^ π.length⌉₊ : ℝ) ≤ (progNat π : ℝ) := Nat.cast_le.mpr hceil_le
      linarith
    exact (div_le_div_of_nonneg_right hcast_le hpow_pos.le).trans hRb
  · intro hle
    let k : ℕ := ⌈a * (2 : ℝ) ^ m⌉₊
    have hk_lt : k < 2 ^ m := by
      have hleR : (k : ℝ) + 1 ≤ (2 : ℝ) ^ m := (div_le_one hpow_pos).mp (hle.trans hb)
      have hleN : k + 1 ≤ 2 ^ m := by exact_mod_cast hleR
      omega
    refine ⟨natToProg m k, length_natToProg m k, ?_⟩
    rw [dyadicInterval_def, length_natToProg, progNat_natToProg m k hk_lt]
    have ha_le : a ≤ (k : ℝ) / (2 : ℝ) ^ m := (le_div_iff₀ hpow_pos).mpr (Nat.le_ceil _)
    exact fun r ⟨hr1, hr2⟩ ↦ ⟨ha_le.trans hr1, hr2.trans_le hle⟩

/-- Leftmost dyadic property: when `k_m = ⌈a · 2^m⌉₊ < 2^m`, the `m`-bit program `natToProg m k_m`
has left endpoint at least `a`, and its left endpoint is less than or equal to `progLeftEndpoint π`
for every `m`-bit program `π` whose left endpoint is at least `a`. -/
theorem progLeftEndpoint_natToProg_ceil_le {a : ℝ} {m : ℕ} (hk : ⌈a * (2 : ℝ) ^ m⌉₊ < 2 ^ m) :
    let π₀ := natToProg m ⌈a * (2 : ℝ) ^ m⌉₊
    a ≤ progLeftEndpoint π₀ ∧
      ∀ π : List Bool, π.length = m → a ≤ progLeftEndpoint π →
        progLeftEndpoint π₀ ≤ progLeftEndpoint π := by
  dsimp only
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [progLeftEndpoint_def, length_natToProg, progNat_natToProg m _ hk]
  refine ⟨(le_div_iff₀ hpow_pos).mpr (Nat.le_ceil _), fun π hlen haπ ↦ ?_⟩
  rw [progLeftEndpoint_def, hlen] at haπ ⊢
  have hceil : ⌈a * (2 : ℝ) ^ m⌉₊ ≤ progNat π := Nat.ceil_le.mpr ((le_div_iff₀ hpow_pos).mp haπ)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hceil) hpow_pos.le

private theorem tsum_list_eq_nil_add_sum_cons {Sigma : Type*} [Fintype Sigma]
    {g : List Sigma → ℝ} (hg : Summable g) :
    (∑' x : List Sigma, g x) = g [] + ∑ b : Sigma, ∑' w : List Sigma, g (b :: w) := by
  classical
  have hsplit : ∀ x : List Sigma,
      g x = ({[]} : Set (List Sigma)).indicator g x +
        ({[]}ᶜ : Set (List Sigma)).indicator g x := by
    intro x
    by_cases hx : x = [] <;> simp [hx]
  rw [tsum_congr hsplit, (hg.indicator {[]}).tsum_add (hg.indicator {[]}ᶜ)]
  congr 1
  · rw [tsum_eq_single []]
    · simp
    · intro x hx; simp [hx]
  · rw [← tsum_subtype ({[]}ᶜ : Set (List Sigma)) g]
    let eCons : Sigma × List Sigma ≃ ({[]}ᶜ : Set (List Sigma)) :=
      { toFun := fun p ↦ ⟨p.1 :: p.2, by simp⟩
        invFun := fun x ↦
          match x with
          | ⟨[], hx⟩ => (hx (by simp)).elim
          | ⟨b :: w, _⟩ => (b, w)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨x, hx⟩ ↦ by
          cases x with
          | nil => exact (hx (by simp)).elim
          | cons b w => rfl }
    rw [← Equiv.tsum_eq eCons]
    have hg_prod : Summable (fun p : Sigma × List Sigma ↦ g (eCons p).1) :=
      (hg.subtype _).comp_injective eCons.injective
    rw [hg_prod.tsum_prod, tsum_fintype]
    rfl

private theorem terminatedLexLt_nil_right_iff {Sigma : Type*}
    (ordΓ : LinearOrder (NextToken Sigma)) (x' : List Sigma) :
    terminatedLexLt ordΓ x' [] ↔
      match x' with
      | [] => False
      | b :: _ => @LT.lt (NextToken Sigma) ordΓ.toLT (some b) none := by
  let _ : LinearOrder (NextToken Sigma) := ordΓ
  rw [terminatedLexLt_def, terminatedSeq_def, terminatedSeq_def]
  cases x' with
  | nil => simp
  | cons b w => simp [List.cons_lt_cons_iff]

private theorem terminatedLexLt_cons_right_iff {Sigma : Type*}
    (ordΓ : LinearOrder (NextToken Sigma)) (x' : List Sigma) (a : Sigma) (xs : List Sigma) :
    terminatedLexLt ordΓ x' (a :: xs) ↔
      match x' with
      | [] => @LT.lt (NextToken Sigma) ordΓ.toLT none (some a)
      | b :: w =>
        @LT.lt (NextToken Sigma) ordΓ.toLT (some b) (some a) ∨
          (b = a ∧ terminatedLexLt ordΓ w xs) := by
  let _ : LinearOrder (NextToken Sigma) := ordΓ
  rw [terminatedLexLt_def]
  cases x' with
  | nil =>
    rw [terminatedSeq_def, terminatedSeq_def]
    simp [List.cons_lt_cons_iff]
  | cons b w =>
    rw [terminatedSeq_def, terminatedSeq_def]
    simp only [List.map_cons, List.cons_append, List.cons_lt_cons_iff, Option.some.injEq]
    rw [← terminatedSeq_def, ← terminatedSeq_def, ← terminatedLexLt_def]

namespace AutoregressiveLLM

variable {Sigma : Type*} [Fintype Sigma] (M : AutoregressiveLLM Sigma)

/-- If a binary program `π` forces output `x` in context `y`, then its left endpoint `ω_π` lies in
the output interval `I_y(x)` so deterministic arithmetic decoding at `ω_π` recovers `x`. -/
theorem progLeftEndpoint_mem_outputInterval_of_forces
    (ordΓ : LinearOrder (NextToken Sigma)) {y x : List Sigma} {π : List Bool}
    (h : M.Forces ordΓ y x π) :
    progLeftEndpoint π ∈ M.outputInterval ordΓ y x := by
  rw [M.forces_iff] at h
  exact h (progLeftEndpoint_mem_dyadicInterval π)

/-- A binary program `π` can force at most one output string `x`: if `π` forces both `x₁` and `x₂`
in context `y`, then `x₁ = x₂`. -/
theorem forces_unique_output (ordΓ : LinearOrder (NextToken Sigma))
    {y x₁ x₂ : List Sigma} {π : List Bool}
    (h₁ : M.Forces ordΓ y x₁ π) (h₂ : M.Forces ordΓ y x₂ π) :
    x₁ = x₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (M.pairwise_disjoint_outputInterval ordΓ y hne)
    (M.progLeftEndpoint_mem_outputInterval_of_forces ordΓ h₁)
    (M.progLeftEndpoint_mem_outputInterval_of_forces ordΓ h₂)

/-- Closed-form leftmost-dyadic characterization of `K_M(x | y)`: when `P_M(x | y) > 0`, the least
`m* : ℕ` satisfying `(⌈F_M(x | y) · 2^m⌉₊ + 1) / 2^m ≤ F_M(x | y) + P_M(x | y)` equals
`K_M(x | y)`, and the `m*`-bit binary representation of `⌈F_M(x | y) · 2^{m*}⌉₊` is a shortest
program forcing `x`. -/
theorem progK_eq_natFind (ordΓ : LinearOrder (NextToken Sigma)) (y x : List Sigma)
    (hx : 0 < M.seqProb y x) :
    let S : Set ℕ :=
      {m : ℕ | ((⌈M.cumProb ordΓ y x * (2 : ℝ) ^ m⌉₊ : ℝ) + 1) / (2 : ℝ) ^ m ≤
        M.cumProb ordΓ y x + (M.seqProb y x).toReal}
    let mStar : ℕ := sInf S
    let πStar : List Bool := natToProg mStar ⌈M.cumProb ordΓ y x * (2 : ℝ) ^ mStar⌉₊
    IsLeast S mStar ∧
      M.progK ordΓ y x = (mStar : ℝ≥0∞) ∧
      M.Forces ordΓ y x πStar ∧
      (πStar.length : ℝ≥0∞) = M.progK ordΓ y x := by
  dsimp only
  set a : ℝ := M.cumProb ordΓ y x
  set b : ℝ := M.cumProb ordΓ y x + (M.seqProb y x).toReal
  set S : Set ℕ := {m : ℕ | ((⌈a * (2 : ℝ) ^ m⌉₊ : ℝ) + 1) / (2 : ℝ) ^ m ≤ b}
  have ha : 0 ≤ a := M.cumProb_nonneg ordΓ y x
  have hpos_real : 0 < (M.seqProb y x).toReal :=
    ENNReal.toReal_pos hx.ne' (M.seqProb_ne_top y x)
  have hab : a < b := by linarith
  have hb : b ≤ 1 := M.cumProb_add_seqProb_le_one ordΓ y x
  obtain ⟨π₀, hsub₀, -⟩ := dyadic_subinterval_exists ha hab hb
  have hmem₀ : π₀.length ∈ S :=
    (exists_dyadicInterval_of_length_subset_Ico_iff hb π₀.length).mp
      ⟨π₀, rfl, by simpa [M.outputInterval_def, a, b] using hsub₀⟩
  have hm_mem : sInf S ∈ S := Nat.sInf_mem ⟨π₀.length, hmem₀⟩
  have hleast : IsLeast S (sInf S) := ⟨hm_mem, fun _ hm ↦ Nat.sInf_le hm⟩
  have hk_lt : ⌈a * (2 : ℝ) ^ (sInf S)⌉₊ < 2 ^ (sInf S) := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (sInf S) := by positivity
    have hleR : (⌈a * (2 : ℝ) ^ (sInf S)⌉₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (sInf S) :=
      (div_le_one hpow_pos).mp (hm_mem.trans hb)
    have hleN : ⌈a * (2 : ℝ) ^ (sInf S)⌉₊ + 1 ≤ 2 ^ (sInf S) := by exact_mod_cast hleR
    omega
  let πStar : List Bool := natToProg (sInf S) ⌈a * (2 : ℝ) ^ (sInf S)⌉₊
  have hforces : M.Forces ordΓ y x πStar := by
    rw [M.forces_iff, M.outputInterval_def]
    change dyadicInterval πStar ⊆ Set.Ico a b
    rw [dyadicInterval_def, length_natToProg, progNat_natToProg _ _ hk_lt]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (sInf S) := by positivity
    have ha_le : a ≤ (⌈a * (2 : ℝ) ^ (sInf S)⌉₊ : ℝ) / (2 : ℝ) ^ (sInf S) :=
      (le_div_iff₀ hpow_pos).mpr (Nat.le_ceil _)
    exact fun r ⟨hr1, hr2⟩ ↦ ⟨ha_le.trans hr1, hr2.trans_le hm_mem⟩
  have hK_eq : intervalProgK (M.outputInterval ordΓ y x) = ((sInf S : ℕ) : ℕ∞) := by
    apply le_antisymm
    · rw [intervalProgK_def]
      exact sInf_le ⟨πStar, (M.forces_iff ordΓ y x πStar).mp hforces, by simp [πStar]⟩
    · rw [intervalProgK_def]
      refine le_sInf ?_
      rintro _ ⟨π, hsub, rfl⟩
      have hπ_mem : π.length ∈ S :=
        (exists_dyadicInterval_of_length_subset_Ico_iff hb π.length).mp
          ⟨π, rfl, by simpa [M.outputInterval_def, a, b] using hsub⟩
      exact_mod_cast Nat.sInf_le hπ_mem
  have hprogK : M.progK ordΓ y x = ((sInf S : ℕ) : ℝ≥0∞) := by
    rw [M.progK_def, hK_eq]; simp
  refine ⟨hleast, hprogK, hforces, ?_⟩
  rw [hprogK, length_natToProg]

private noncomputable def refineStepPMF (ctx : Option (List Sigma)) : PMF (NextToken Sigma) :=
  match ctx with
  | some c => M.nextProb c
  | none => PMF.pure none

private def refineNextCtx (ctx : Option (List Sigma)) (a : NextToken Sigma) :
    Option (List Sigma) :=
  match ctx, a with
  | some c, some b => some (c ++ [b])
  | _, _ => none

private noncomputable def refineStep (ordΓ : LinearOrder (NextToken Sigma))
    (st : Option (List Sigma) × ℝ × ℝ) (a : NextToken Sigma) :
    Option (List Sigma) × ℝ × ℝ :=
  let _ : LinearOrder (NextToken Sigma) := ordΓ
  let (ctx, L, R) := st
  let off : ℝ := ∑ a' : NextToken Sigma,
    if a' < a then (refineStepPMF M ctx a').toReal else 0
  let L' : ℝ := L + (R - L) * off
  let R' : ℝ := L' + (R - L) * (refineStepPMF M ctx a).toReal
  (refineNextCtx ctx a, L', R')

private noncomputable def refinedState (ordΓ : LinearOrder (NextToken Sigma)) (y : List Sigma)
    (u : List (NextToken Sigma)) : Option (List Sigma) × ℝ × ℝ :=
  u.foldl (refineStep M ordΓ) (some y, 0, 1)

/-- Left endpoint `L_u` of the arithmetic-coding interval `J_u` after processing prefix `u` from
`[0, 1)` in context `y`. -/
noncomputable def refinedLeft (ordΓ : LinearOrder (NextToken Sigma)) (y : List Sigma)
    (u : List (NextToken Sigma)) : ℝ :=
  (refinedState M ordΓ y u).2.1

/-- Right endpoint `R_u` of the arithmetic-coding interval `J_u` after processing prefix `u` from
`[0, 1)` in context `y`. -/
noncomputable def refinedRight (ordΓ : LinearOrder (NextToken Sigma)) (y : List Sigma)
    (u : List (NextToken Sigma)) : ℝ :=
  (refinedState M ordΓ y u).2.2

/-- Interval `J_u = [L_u, R_u) ⊆ [0, 1)` obtained by successive arithmetic-coding interval
refinement starting from `J_[] = [0, 1)` and partitioning each `J_v` in token order `ordΓ`
according to next-token probabilities in context `y`. -/
noncomputable def refinedInterval (ordΓ : LinearOrder (NextToken Sigma)) (y : List Sigma)
    (u : List (NextToken Sigma)) : Set ℝ :=
  Set.Ico (M.refinedLeft ordΓ y u) (M.refinedRight ordΓ y u)

theorem refinedInterval_def (ordΓ : LinearOrder (NextToken Sigma)) (y : List Sigma)
    (u : List (NextToken Sigma)) :
    M.refinedInterval ordΓ y u =
      Set.Ico (M.refinedLeft ordΓ y u) (M.refinedRight ordΓ y u) := by
  rfl

@[simp]
theorem refinedLeft_nil (ordΓ : LinearOrder (NextToken Sigma)) (y : List Sigma) :
    M.refinedLeft ordΓ y [] = 0 := by
  rfl

@[simp]
theorem refinedRight_nil (ordΓ : LinearOrder (NextToken Sigma)) (y : List Sigma) :
    M.refinedRight ordΓ y [] = 1 := by
  rfl

@[simp]
theorem refinedInterval_nil (ordΓ : LinearOrder (NextToken Sigma)) (y : List Sigma) :
    M.refinedInterval ordΓ y [] = Set.Ico 0 1 := by
  rfl

private theorem foldl_refineStep_fst_map_some (ordΓ : LinearOrder (NextToken Sigma))
    (y : List Sigma) :
    ∀ (w : List Sigma) (L R : ℝ),
      ((w.map some).foldl (refineStep M ordΓ) (some y, L, R)).1 = some (y ++ w)
  | [], _, _ => by simp
  | b :: ws, L, R => by
    simp only [List.map_cons, List.foldl_cons, refineStep, refineNextCtx]
    rw [foldl_refineStep_fst_map_some ordΓ (y ++ [b]) ws]
    simp [List.append_assoc]

/-- One-step arithmetic-coding refinement law after a non-terminated prefix `w`: appending next
token `a ∈ Γ` partitions `J_{w.map some} = [L, R)` in token order `ordΓ` into the subinterval of
length `(R - L) · P_M(a | y ++ w)` preceded by `(R - L) · ∑_{a' < a} P_M(a' | y ++ w)`. -/
theorem refinedInterval_map_some_append_singleton (ordΓ : LinearOrder (NextToken Sigma))
    (y w : List Sigma) (a : NextToken Sigma) :
    let _ : LinearOrder (NextToken Sigma) := ordΓ
    let L := M.refinedLeft ordΓ y (w.map some)
    let R := M.refinedRight ordΓ y (w.map some)
    let L' := L + (R - L) *
      ∑ a' : NextToken Sigma, if a' < a then (M.nextProb (y ++ w) a').toReal else 0
    M.refinedInterval ordΓ y (w.map some ++ [a]) =
      Set.Ico L' (L' + (R - L) * (M.nextProb (y ++ w) a).toReal) := by
  have hfst : (refinedState M ordΓ y (w.map some)).1 = some (y ++ w) :=
    foldl_refineStep_fst_map_some M ordΓ y w 0 1
  dsimp only [refinedInterval, refinedLeft, refinedRight, refinedState] at hfst ⊢
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rcases hst : (w.map some).foldl (refineStep M ordΓ) (some y, 0, 1) with ⟨ctx, L, R⟩
  rw [hst] at hfst
  subst hfst
  rfl

private theorem foldl_refineStep_affine (ordΓ : LinearOrder (NextToken Sigma)) :
    ∀ (u : List (NextToken Sigma)) (ctx₀ : Option (List Sigma)) (L R : ℝ),
      let base := u.foldl (refineStep M ordΓ) (ctx₀, 0, 1)
      u.foldl (refineStep M ordΓ) (ctx₀, L, R) =
        (base.1, L + (R - L) * base.2.1, L + (R - L) * base.2.2)
  | [], ctx₀, L, R => by
    dsimp only [List.foldl_nil]
    ext <;> simp
  | a :: ts, ctx₀, L, R => by
    dsimp only [List.foldl_cons]
    let _ : LinearOrder (NextToken Sigma) := ordΓ
    set off : ℝ := ∑ a' : NextToken Sigma,
      if a' < a then (refineStepPMF M ctx₀ a').toReal else 0
    set p : ℝ := (refineStepPMF M ctx₀ a).toReal
    have hstep_LR :
        refineStep M ordΓ (ctx₀, L, R) a =
          (refineNextCtx ctx₀ a, L + (R - L) * off, L + (R - L) * off + (R - L) * p) := rfl
    have hstep_01 :
        refineStep M ordΓ (ctx₀, 0, 1) a = (refineNextCtx ctx₀ a, off, off + p) := by
      simp [refineStep, off, p]
    rw [hstep_LR, hstep_01,
      foldl_refineStep_affine ordΓ ts (refineNextCtx ctx₀ a)
        (L + (R - L) * off) (L + (R - L) * off + (R - L) * p),
      foldl_refineStep_affine ordΓ ts (refineNextCtx ctx₀ a) off (off + p)]
    ext
    · rfl
    · dsimp only; ring
    · dsimp only; ring

private theorem cumProb_nil_eq_sum_lt (ordΓ : LinearOrder (NextToken Sigma)) (y : List Sigma) :
    M.cumProb ordΓ y [] =
      let _ : LinearOrder (NextToken Sigma) := ordΓ
      ∑ a' : NextToken Sigma, if a' < none then (M.nextProb y a').toReal else 0 := by
  classical
  let _ : LinearOrder (NextToken Sigma) := ordΓ
  let f : List Sigma → ℝ := fun z ↦ (M.seqProb y z).toReal
  have hf : Summable f := M.summable_seqProb_toReal y
  let S : Set (List Sigma) := {x' | terminatedLexLt ordΓ x' []}
  rw [M.cumProb_def]
  change (∑' x' : S, f x'.1) = _
  rw [tsum_subtype S f, tsum_list_eq_nil_add_sum_cons (hf.indicator S)]
  have hnil : S.indicator f [] = 0 := by simp [S, terminatedLexLt_irrefl]
  rw [hnil, zero_add]
  have hcons : ∀ b : Sigma,
      (∑' w : List Sigma, S.indicator f (b :: w)) =
        if (some b : NextToken Sigma) < none then (M.nextProb y (some b)).toReal else 0 := by
    intro b
    by_cases hlt : (some b : NextToken Sigma) < none
    · have hind : ∀ w : List Sigma,
          S.indicator f (b :: w) =
            (M.nextProb y (some b)).toReal * (M.seqProb (y ++ [b]) w).toReal := by
        intro w
        rw [Set.indicator_of_mem ((terminatedLexLt_nil_right_iff ordΓ (b :: w)).mpr hlt)]
        simp only [f, M.seqProb_cons]
        exact ENNReal.toReal_mul
      simp_rw [hind, tsum_mul_left, M.tsum_seqProb_toReal (y ++ [b]), mul_one,
        ite_eq_left_iff.mpr fun hn ↦ (hn hlt).elim]
    · have hind : ∀ w : List Sigma, S.indicator f (b :: w) = 0 := by
        intro w
        have hnot : b :: w ∉ S := fun hm ↦
          hlt ((terminatedLexLt_nil_right_iff ordΓ (b :: w)).mp hm)
        exact Set.indicator_of_notMem hnot f
      simp_rw [hind, tsum_zero, ite_eq_right_iff.mpr fun hp ↦ (hlt hp).elim]
  simp_rw [hcons]
  conv_rhs => rw [Fintype.sum_option]
  simp

private theorem cumProb_cons_eq_sum_lt_add (ordΓ : LinearOrder (NextToken Sigma))
    (y : List Sigma) (a : Sigma) (xs : List Sigma) :
    M.cumProb ordΓ y (a :: xs) =
      (let _ : LinearOrder (NextToken Sigma) := ordΓ
       ∑ a' : NextToken Sigma, if a' < some a then (M.nextProb y a').toReal else 0) +
        (M.nextProb y (some a)).toReal * M.cumProb ordΓ (y ++ [a]) xs := by
  classical
  let _ : LinearOrder (NextToken Sigma) := ordΓ
  let f : List Sigma → ℝ := fun z ↦ (M.seqProb y z).toReal
  have hf : Summable f := M.summable_seqProb_toReal y
  let S : Set (List Sigma) := {x' | terminatedLexLt ordΓ x' (a :: xs)}
  rw [M.cumProb_def]
  change (∑' x' : S, f x'.1) = _
  rw [tsum_subtype S f, tsum_list_eq_nil_add_sum_cons (hf.indicator S)]
  have hnil : S.indicator f [] =
      if (none : NextToken Sigma) < some a then (M.nextProb y none).toReal else 0 := by
    by_cases hlt : (none : NextToken Sigma) < some a
    · have hmem : ([] : List Sigma) ∈ S := (terminatedLexLt_cons_right_iff ordΓ [] a xs).mpr hlt
      simp [f, hmem, hlt]
    · have hnot : ([] : List Sigma) ∉ S :=
        mt (terminatedLexLt_cons_right_iff ordΓ [] a xs).mp hlt
      simp [hnot, hlt]
  have hcons : ∀ b : Sigma,
      (∑' w : List Sigma, S.indicator f (b :: w)) =
        (if (some b : NextToken Sigma) < some a then (M.nextProb y (some b)).toReal else 0) +
          (if b = a then (M.nextProb y (some a)).toReal * M.cumProb ordΓ (y ++ [a]) xs else 0) := by
    intro b
    by_cases hba : b = a
    · subst hba
      let S' : Set (List Sigma) := {w | terminatedLexLt ordΓ w xs}
      have hind : ∀ w : List Sigma,
          S.indicator f (b :: w) =
            (M.nextProb y (some b)).toReal *
              S'.indicator (fun w ↦ (M.seqProb (y ++ [b]) w).toReal) w := by
        intro w
        have hmem_iff : b :: w ∈ S ↔ w ∈ S' := by
          simp [S, S', terminatedLexLt_cons_right_iff]
        by_cases hw : w ∈ S'
        · rw [Set.indicator_of_mem (hmem_iff.mpr hw), Set.indicator_of_mem hw]
          simp only [f, M.seqProb_cons]
          exact ENNReal.toReal_mul
        · rw [Set.indicator_of_notMem (mt hmem_iff.mp hw), Set.indicator_of_notMem hw, mul_zero]
      simp_rw [hind, tsum_mul_left, ← tsum_subtype S' (fun w ↦ (M.seqProb (y ++ [b]) w).toReal)]
      have hcum : (∑' w : S', (M.seqProb (y ++ [b]) w.1).toReal) =
          M.cumProb ordΓ (y ++ [b]) xs := by
        rw [M.cumProb_def]; rfl
      rw [hcum]
      simp
    · by_cases hlt : (some b : NextToken Sigma) < some a
      · have hind : ∀ w : List Sigma,
            S.indicator f (b :: w) =
              (M.nextProb y (some b)).toReal * (M.seqProb (y ++ [b]) w).toReal := by
          intro w
          have hmem : b :: w ∈ S :=
            (terminatedLexLt_cons_right_iff ordΓ (b :: w) a xs).mpr (Or.inl hlt)
          rw [Set.indicator_of_mem hmem]
          simp only [f, M.seqProb_cons]
          exact ENNReal.toReal_mul
        simp_rw [hind, tsum_mul_left, M.tsum_seqProb_toReal (y ++ [b]), mul_one]
        simp [hlt, hba]
      · have hind : ∀ w : List Sigma, S.indicator f (b :: w) = 0 := by
          intro w
          have hnot : b :: w ∉ S := by
            intro hm
            rcases (terminatedLexLt_cons_right_iff ordΓ (b :: w) a xs).mp hm with h1 | ⟨h2, -⟩
            · exact hlt h1
            · exact hba h2
          exact Set.indicator_of_notMem hnot f
        simp_rw [hind, tsum_zero]
        simp [hlt, hba]
  rw [hnil]
  simp_rw [hcons]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  conv_rhs => rw [Fintype.sum_option]
  ring

private theorem refinedState_terminatedSeq_endpoints (ordΓ : LinearOrder (NextToken Sigma)) :
    ∀ (x y : List Sigma),
      (refinedState M ordΓ y (terminatedSeq x)).2 =
        (M.cumProb ordΓ y x, M.cumProb ordΓ y x + (M.seqProb y x).toReal)
  | [], y => by
    rw [terminatedSeq_def, cumProb_nil_eq_sum_lt M ordΓ y, M.seqProb_nil]
    simp [refinedState, refineStep, refineStepPMF]
  | a :: xs, y => by
    let _ : LinearOrder (NextToken Sigma) := ordΓ
    have hcons : terminatedSeq (a :: xs) = some a :: terminatedSeq xs := by
      simp [terminatedSeq_def]
    rw [hcons]
    dsimp only [refinedState, List.foldl_cons]
    set off : ℝ := ∑ a' : NextToken Sigma,
      if a' < some a then (M.nextProb y a').toReal else 0
    set p : ℝ := (M.nextProb y (some a)).toReal
    have hstep :
        refineStep M ordΓ (some y, 0, 1) (some a) = (some (y ++ [a]), off, off + p) := by
      simp [refineStep, refineStepPMF, refineNextCtx, off, p]
    rw [hstep, foldl_refineStep_affine M ordΓ (terminatedSeq xs) (some (y ++ [a])) off (off + p)]
    change (_, _ + _ * (refinedState M ordΓ (y ++ [a]) (terminatedSeq xs)).2.1,
      _ + _ * (refinedState M ordΓ (y ++ [a]) (terminatedSeq xs)).2.2).2 = _
    rw [congr_arg Prod.fst (refinedState_terminatedSeq_endpoints ordΓ xs (y ++ [a])),
      congr_arg Prod.snd (refinedState_terminatedSeq_endpoints ordΓ xs (y ++ [a])),
      cumProb_cons_eq_sum_lt_add M ordΓ y a xs, M.seqProb_cons, ENNReal.toReal_mul]
    ext <;> dsimp only [off, p] <;> ring

/-- Processing the terminated output sequence `\bar x = x ++ [EOS]` by successive arithmetic-coding
interval refinement produces the exact output interval
`I_y(x) = [F_M(x | y), F_M(x | y) + P_M(x | y))`. -/
theorem refinedInterval_terminatedSeq (ordΓ : LinearOrder (NextToken Sigma))
    (y x : List Sigma) :
    M.refinedInterval ordΓ y (terminatedSeq x) = M.outputInterval ordΓ y x := by
  have hend := refinedState_terminatedSeq_endpoints M ordΓ x y
  rw [M.refinedInterval_def, M.outputInterval_def]
  exact congr_arg₂ Set.Ico (congr_arg Prod.fst hend) (congr_arg Prod.snd hend)

private theorem sum_pmf_toReal_eq_one (μ : PMF (NextToken Sigma)) :
    (∑ a' : NextToken Sigma, (μ a').toReal) = 1 := by
  rw [← ENNReal.toReal_sum fun a' _ ↦ μ.apply_ne_top a',
    (hasSum_fintype μ).unique μ.hasSum_coe_one, ENNReal.toReal_one]

private theorem foldl_refineStep_unit_bounds (ordΓ : LinearOrder (NextToken Sigma)) :
    ∀ (u : List (NextToken Sigma)) (ctx : Option (List Sigma)) (L R : ℝ),
      0 ≤ L → L ≤ R → R ≤ 1 →
      let res := u.foldl (refineStep M ordΓ) (ctx, L, R)
      0 ≤ res.2.1 ∧ res.2.1 ≤ res.2.2 ∧ res.2.2 ≤ 1
  | [], _, _, _, h0L, hLR, hR1 => ⟨h0L, hLR, hR1⟩
  | a :: ts, ctx, L, R, h0L, hLR, hR1 => by
    classical
    let _ : LinearOrder (NextToken Sigma) := ordΓ
    dsimp only [List.foldl_cons]
    have hdiff : 0 ≤ R - L := sub_nonneg.mpr hLR
    let p : NextToken Sigma → ℝ := fun a' ↦ (refineStepPMF M ctx a').toReal
    have hp_nonneg : ∀ a', 0 ≤ p a' := fun _ ↦ ENNReal.toReal_nonneg
    set off : ℝ := ∑ a' : NextToken Sigma, if a' < a then p a' else 0
    have hoff_nonneg : 0 ≤ off :=
      Finset.sum_nonneg fun a' _ ↦ by split_ifs <;> [exact hp_nonneg a'; exact le_rfl]
    have hoff_add_le : off + p a ≤ 1 := by
      have hpa : p a = ∑ a' : NextToken Sigma, if a' = a then p a' else 0 := by
        rw [Finset.sum_ite_eq']; simp
      calc
        off + p a = ∑ a' : NextToken Sigma,
            ((if a' < a then p a' else 0) + (if a' = a then p a' else 0)) := by
          rw [hpa, ← Finset.sum_add_distrib]
        _ ≤ ∑ a' : NextToken Sigma, p a' := by
          refine Finset.sum_le_sum fun a' _ ↦ ?_
          by_cases hlt : a' < a
          · simp [hlt, ne_of_lt hlt]
          · by_cases heq : a' = a <;> simp [hlt, heq, hp_nonneg a']
        _ = 1 := sum_pmf_toReal_eq_one (refineStepPMF M ctx)
    have hL' : 0 ≤ L + (R - L) * off := add_nonneg h0L (mul_nonneg hdiff hoff_nonneg)
    have hL'R' : L + (R - L) * off ≤ L + (R - L) * off + (R - L) * p a :=
      le_add_of_nonneg_right (mul_nonneg hdiff (hp_nonneg a))
    have hR'1 : L + (R - L) * off + (R - L) * p a ≤ 1 := by
      have hmul : (R - L) * (off + p a) ≤ R - L := mul_le_of_le_one_right hdiff hoff_add_le
      linarith
    exact foldl_refineStep_unit_bounds ordΓ ts (refineNextCtx ctx a) _ _ hL' hL'R' hR'1

/-- Extending a token prefix `u` to `u ++ v` shrinks the arithmetic-coding interval monotonically:
`J_{u ++ v} ⊆ J_u`. -/
theorem refinedInterval_append_subset (ordΓ : LinearOrder (NextToken Sigma))
    (y : List Sigma) (u v : List (NextToken Sigma)) :
    M.refinedInterval ordΓ y (u ++ v) ⊆ M.refinedInterval ordΓ y u := by
  dsimp only [refinedInterval, refinedLeft, refinedRight, refinedState]
  have hu_bds := foldl_refineStep_unit_bounds M ordΓ u (some y) 0 1 le_rfl zero_le_one le_rfl
  rcases hst : u.foldl (refineStep M ordΓ) (some y, 0, 1) with ⟨ctx_u, Lu, Ru⟩
  rw [hst] at hu_bds
  rw [List.foldl_append, hst, foldl_refineStep_affine M ordΓ v ctx_u Lu Ru]
  have hv_bds := foldl_refineStep_unit_bounds M ordΓ v ctx_u 0 1 le_rfl zero_le_one le_rfl
  set base := v.foldl (refineStep M ordΓ) (ctx_u, 0, 1)
  have hdiff : 0 ≤ Ru - Lu := sub_nonneg.mpr hu_bds.2.1
  have hL_le : Lu ≤ Lu + (Ru - Lu) * base.2.1 :=
    le_add_of_nonneg_right (mul_nonneg hdiff hv_bds.1)
  have hR_le : Lu + (Ru - Lu) * base.2.2 ≤ Ru := by
    have : (Ru - Lu) * base.2.2 ≤ Ru - Lu := mul_le_of_le_one_right hdiff hv_bds.2.2
    linarith
  exact fun r ⟨hr1, hr2⟩ ↦ ⟨hL_le.trans hr1, hr2.trans_le hR_le⟩

/-- At any active prefix `w`, the next-token subintervals `J_{w.map some ++ [a]}` (`a ∈ Γ`) are
pairwise disjoint. -/
theorem pairwise_disjoint_refinedInterval_map_some_append
    (ordΓ : LinearOrder (NextToken Sigma)) (y w : List Sigma) :
    Pairwise (Disjoint on fun a : NextToken Sigma ↦
      M.refinedInterval ordΓ y (w.map some ++ [a])) := by
  classical
  let _ : LinearOrder (NextToken Sigma) := ordΓ
  have hdisj_lt : ∀ {a₁ a₂ : NextToken Sigma}, a₁ < a₂ →
      Disjoint (M.refinedInterval ordΓ y (w.map some ++ [a₁]))
        (M.refinedInterval ordΓ y (w.map some ++ [a₂])) := by
    intro a₁ a₂ hlt
    rw [M.refinedInterval_map_some_append_singleton ordΓ y w a₁,
      M.refinedInterval_map_some_append_singleton ordΓ y w a₂, Set.Ico_disjoint_Ico]
    have hbds :=
      foldl_refineStep_unit_bounds M ordΓ (w.map some) (some y) 0 1 le_rfl zero_le_one le_rfl
    have hdiff : 0 ≤ M.refinedRight ordΓ y (w.map some) - M.refinedLeft ordΓ y (w.map some) :=
      sub_nonneg.mpr hbds.2.1
    let p : NextToken Sigma → ℝ := fun a' ↦ (M.nextProb (y ++ w) a').toReal
    have hp_a₁ : p a₁ = ∑ a' : NextToken Sigma, if a' = a₁ then p a' else 0 := by
      rw [Finset.sum_ite_eq']; simp
    have hsum_le :
        (∑ a' : NextToken Sigma, if a' < a₁ then p a' else 0) + p a₁ ≤
          ∑ a' : NextToken Sigma, if a' < a₂ then p a' else 0 := by
      rw [hp_a₁, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a' _ ↦ ?_
      by_cases h1 : a' < a₁
      · simp [h1, ne_of_lt h1, lt_trans h1 hlt]
      · by_cases heq : a' = a₁
        · subst heq; simp [hlt]
        · simp only [h1, heq, ite_false, add_zero]
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    have hR_le_L :
        M.refinedLeft ordΓ y (w.map some) +
            (M.refinedRight ordΓ y (w.map some) - M.refinedLeft ordΓ y (w.map some)) *
              (∑ a' : NextToken Sigma, if a' < a₁ then p a' else 0) +
            (M.refinedRight ordΓ y (w.map some) - M.refinedLeft ordΓ y (w.map some)) * p a₁ ≤
          M.refinedLeft ordΓ y (w.map some) +
            (M.refinedRight ordΓ y (w.map some) - M.refinedLeft ordΓ y (w.map some)) *
              (∑ a' : NextToken Sigma, if a' < a₂ then p a' else 0) := by
      have hmul := mul_le_mul_of_nonneg_left hsum_le hdiff
      linarith
    exact (min_le_left _ _).trans (hR_le_L.trans (le_max_right _ _))
  intro a₁ a₂ hne
  rw [Function.onFun]
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · exact hdisj_lt hlt
  · exact (hne rfl).elim
  · exact (hdisj_lt hgt).symm

/-- Step-by-step deterministic arithmetic-decoding recovery: whenever `π` forces output `x` in
context `y`, at every token index `i < |x ++ [EOS]|` the left endpoint `ω_π` belongs to the
next-token subinterval for `a ∈ Γ` if and only if `a` is the `i`-th token of `x ++ [EOS]`. -/
theorem progLeftEndpoint_mem_refinedInterval_iff_of_forces
    (ordΓ : LinearOrder (NextToken Sigma)) {y x : List Sigma} {π : List Bool}
    (h : M.Forces ordΓ y x π) (i : Fin (terminatedSeq x).length) (a : NextToken Sigma) :
    progLeftEndpoint π ∈ M.refinedInterval ordΓ y ((x.take i.1).map some ++ [a]) ↔
      a = (terminatedSeq x).get i := by
  have hi_le : i.1 ≤ x.length := by
    have hi_lt : i.1 < x.length + 1 := by simpa [length_terminatedSeq] using i.2
    omega
  have htake_k : ∀ {k : ℕ}, k ≤ x.length → (terminatedSeq x).take k = (x.take k).map some := by
    intro k hk
    rw [terminatedSeq_def, List.take_append_of_le_length (by simpa using hk), List.map_take]
  have htake_eq :
      (terminatedSeq x).take (i.1 + 1) =
        (x.take i.1).map some ++ [(terminatedSeq x).get i] := by
    rw [List.take_add_one, List.getElem?_eq_getElem i.2, Option.toList_some, List.get_eq_getElem,
      htake_k hi_le]
  have hmem_true :
      progLeftEndpoint π ∈
        M.refinedInterval ordΓ y ((x.take i.1).map some ++ [(terminatedSeq x).get i]) := by
    have hω : progLeftEndpoint π ∈ M.refinedInterval ordΓ y (terminatedSeq x) := by
      rw [M.refinedInterval_terminatedSeq]
      exact M.progLeftEndpoint_mem_outputInterval_of_forces ordΓ h
    have hsplit :
        terminatedSeq x =
          (terminatedSeq x).take (i.1 + 1) ++ (terminatedSeq x).drop (i.1 + 1) :=
      (List.take_append_drop (i.1 + 1) (terminatedSeq x)).symm
    rw [← htake_eq]
    exact M.refinedInterval_append_subset ordΓ y _ _ (hsplit ▸ hω)
  constructor
  · intro hmem
    by_contra hne
    exact Set.disjoint_left.mp
      (M.pairwise_disjoint_refinedInterval_map_some_append ordΓ y (x.take i.1) hne) hmem hmem_true
  · rintro rfl
    exact hmem_true

/-! ### Likelihood-ratio and tokenwise log-ratio form of `\widetilde{Val}_M(p; z)` -/

/-- If `P_M(z | y) > 0`, every token transition `P_M(z_i | y ++ z_{<i})` along `z` is strictly
positive. -/
theorem nextProb_some_pos_of_seqProb_pos {y z : List Sigma} (hz : 0 < M.seqProb y z)
    (i : Fin z.length) :
    0 < M.nextProb (y ++ z.take i.1) (some (z.get i)) := by
  rw [M.seqProb_def] at hz
  have hprod_ne : (∏ j : Fin z.length, M.nextProb (y ++ z.take j.1) (some (z.get j))) ≠ 0 :=
    left_ne_zero_of_mul hz.ne'
  rw [Finset.prod_ne_zero_iff] at hprod_ne
  exact pos_iff_ne_zero.mpr (hprod_ne i (Finset.mem_univ i))

/-- If `P_M(z | y) > 0`, the final `EOS` transition `P_M(EOS | y ++ z)` is strictly positive. -/
theorem nextProb_none_pos_of_seqProb_pos {y z : List Sigma} (hz : 0 < M.seqProb y z) :
    0 < M.nextProb (y ++ z) none := by
  rw [M.seqProb_def] at hz
  exact pos_iff_ne_zero.mpr (right_ne_zero_of_mul hz.ne')

private theorem logb_seqProb_eq_tokenwise_sum {y z : List Sigma} (hz : 0 < M.seqProb y z) :
    Real.logb 2 (M.seqProb y z).toReal =
      (∑ i : Fin z.length,
        Real.logb 2 (M.nextProb (y ++ z.take i.1) (some (z.get i))).toReal) +
      Real.logb 2 (M.nextProb (y ++ z) none).toReal := by
  have htok_pos : ∀ i : Fin z.length,
      0 < (M.nextProb (y ++ z.take i.1) (some (z.get i))).toReal := fun i ↦
    ENNReal.toReal_pos (M.nextProb_some_pos_of_seqProb_pos hz i).ne' (PMF.apply_ne_top _ _)
  have heos_pos : 0 < (M.nextProb (y ++ z) none).toReal :=
    ENNReal.toReal_pos (M.nextProb_none_pos_of_seqProb_pos hz).ne' (PMF.apply_ne_top _ _)
  have hprod_pos :
      0 < ∏ i : Fin z.length, (M.nextProb (y ++ z.take i.1) (some (z.get i))).toReal :=
    Finset.prod_pos fun i _ ↦ htok_pos i
  have htoReal :
      (M.seqProb y z).toReal =
        (∏ i : Fin z.length, (M.nextProb (y ++ z.take i.1) (some (z.get i))).toReal) *
          (M.nextProb (y ++ z) none).toReal := by
    rw [M.seqProb_def, ENNReal.toReal_mul, ENNReal.toReal_prod]
  rw [htoReal, Real.logb_mul hprod_pos.ne' heos_pos.ne']
  congr 1
  have hlog_prod :
      ∀ (s : Finset (Fin z.length)),
        Real.logb 2 (∏ i ∈ s, (M.nextProb (y ++ z.take i.1) (some (z.get i))).toReal) =
          ∑ i ∈ s, Real.logb 2 (M.nextProb (y ++ z.take i.1) (some (z.get i))).toReal := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      rw [Finset.prod_cons, Finset.sum_cons,
        Real.logb_mul (htok_pos a).ne' (Finset.prod_pos fun i _ ↦ htok_pos i).ne', ih]
  exact hlog_prod Finset.univ

/-- Likelihood-ratio formula: whenever `z` has positive unprompted probability `P_M(z) > 0` and
positive prompted probability `P_M(z | p) > 0`,
`\widetilde{Val}_M(p; z) = log₂ (P_M(z | p) / P_M(z))`. -/
theorem aprioriPromptVal_eq_logb_ratio {p z : List Sigma}
    (hε : 0 < M.unpromptedProb z) (hp : 0 < M.seqProb p z) :
    M.aprioriPromptVal p z =
      Real.logb 2 ((M.seqProb p z).toReal / (M.unpromptedProb z).toReal) := by
  have hε' : 0 < M.seqProb [] z := by simpa using hε
  have hε_real : 0 < (M.seqProb [] z).toReal :=
    ENNReal.toReal_pos hε'.ne' (M.seqProb_ne_top [] z)
  have hp_real : 0 < (M.seqProb p z).toReal :=
    ENNReal.toReal_pos hp.ne' (M.seqProb_ne_top p z)
  rw [M.aprioriPromptVal_def, M.unpromptedAprioriK_apply, M.unpromptedProb_apply,
    M.toReal_aprioriK hε', M.toReal_aprioriK hp, Real.logb_div hp_real.ne' hε_real.ne']
  ring

/-- Tokenwise log-likelihood-ratio decomposition of `\widetilde{Val}_M(p; z)` over the tokens of
`z` and the final `EOS` token when `P_M(z) > 0` and `P_M(z | p) > 0`. -/
theorem aprioriPromptVal_eq_tokenwise_sum {p z : List Sigma}
    (hε : 0 < M.unpromptedProb z) (hp : 0 < M.seqProb p z) :
    M.aprioriPromptVal p z =
      (∑ i : Fin z.length,
        Real.logb 2 ((M.nextProb (p ++ z.take i.1) (some (z.get i))).toReal /
          (M.nextProb (z.take i.1) (some (z.get i))).toReal)) +
      Real.logb 2 ((M.nextProb (p ++ z) none).toReal / (M.nextProb z none).toReal) := by
  have hε' : 0 < M.seqProb [] z := by simpa using hε
  rw [M.aprioriPromptVal_def, M.unpromptedAprioriK_apply, M.toReal_aprioriK hε',
    M.toReal_aprioriK hp, logb_seqProb_eq_tokenwise_sum M hε',
    logb_seqProb_eq_tokenwise_sum M hp]
  have hsum_eq :
      (∑ i : Fin z.length,
          Real.logb 2 ((M.nextProb (p ++ z.take i.1) (some (z.get i))).toReal /
            (M.nextProb (z.take i.1) (some (z.get i))).toReal)) =
        (∑ i : Fin z.length,
          Real.logb 2 (M.nextProb (p ++ z.take i.1) (some (z.get i))).toReal) -
        (∑ i : Fin z.length,
          Real.logb 2 (M.nextProb ([] ++ z.take i.1) (some (z.get i))).toReal) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hp_i : 0 < (M.nextProb (p ++ z.take i.1) (some (z.get i))).toReal :=
      ENNReal.toReal_pos (M.nextProb_some_pos_of_seqProb_pos hp i).ne' (PMF.apply_ne_top _ _)
    have hε_i : 0 < (M.nextProb (z.take i.1) (some (z.get i))).toReal := by
      simpa using
        ENNReal.toReal_pos (M.nextProb_some_pos_of_seqProb_pos hε' i).ne' (PMF.apply_ne_top _ _)
    rw [List.nil_append, Real.logb_div hp_i.ne' hε_i.ne']
  have heos_eq :
      Real.logb 2 ((M.nextProb (p ++ z) none).toReal / (M.nextProb z none).toReal) =
        Real.logb 2 (M.nextProb (p ++ z) none).toReal -
          Real.logb 2 (M.nextProb ([] ++ z) none).toReal := by
    have hp_e : 0 < (M.nextProb (p ++ z) none).toReal :=
      ENNReal.toReal_pos (M.nextProb_none_pos_of_seqProb_pos hp).ne' (PMF.apply_ne_top _ _)
    have hε_e : 0 < (M.nextProb z none).toReal := by
      simpa using
        ENNReal.toReal_pos (M.nextProb_none_pos_of_seqProb_pos hε').ne' (PMF.apply_ne_top _ _)
    rw [List.nil_append, Real.logb_div hp_e.ne' hε_e.ne']
  rw [hsum_eq, heos_eq]
  ring

/-! ### Algorithmic semantics of `K_M`, `\widetilde{K}_M`, `Val_M`, and `\widetilde{Val}_M` -/

@[simp]
theorem progK_eq_top_iff (ordΓ : LinearOrder (NextToken Sigma)) {y z : List Sigma} :
    M.progK ordΓ y z = ⊤ ↔ M.seqProb y z = 0 := by
  rw [M.progK_def, M.outputInterval_def]
  constructor
  · intro htop
    by_contra hne
    have hpos : 0 < M.seqProb y z := pos_iff_ne_zero.mpr hne
    have hposR : 0 < (M.seqProb y z).toReal :=
      ENNReal.toReal_pos hpos.ne' (M.seqProb_ne_top y z)
    have hfin : intervalProgK
        (Set.Ico (M.cumProb ordΓ y z) (M.cumProb ordΓ y z + (M.seqProb y z).toReal)) ≠ ⊤ :=
      intervalProgK_ne_top_of_Ico (M.cumProb_nonneg ordΓ y z) (by linarith)
        (M.cumProb_add_seqProb_le_one ordΓ y z)
    exact hfin (ENat.toENNReal_eq_top.mp htop)
  · intro hzero
    rw [hzero, ENNReal.toReal_zero, add_zero, intervalProgK_eq_top_of_empty le_rfl]
    simp

theorem progK_ne_top_iff (ordΓ : LinearOrder (NextToken Sigma)) {y z : List Sigma} :
    M.progK ordΓ y z ≠ ⊤ ↔ M.seqProb y z ≠ 0 :=
  (M.progK_eq_top_iff ordΓ).not

/-- Program-based complexity `K_M(z | y)` is finite if and only if a-priori complexity
`\widetilde{K}_M(z | y)` is finite. -/
theorem progK_ne_top_iff_aprioriK_ne_top (ordΓ : LinearOrder (NextToken Sigma))
    {y z : List Sigma} :
    M.progK ordΓ y z ≠ ⊤ ↔ M.aprioriK y z ≠ ⊤ := by
  rw [M.progK_ne_top_iff, M.aprioriK_ne_top_iff]

/-- Two-bit coding-gap bounds in `ℝ`: for every context `y` and output `z` with `P_M(z | y) > 0`,
`0 ≤ K_M(z | y) - \widetilde{K}_M(z | y) < 2`. -/
theorem progK_sub_aprioriK_bounds (ordΓ : LinearOrder (NextToken Sigma)) {y z : List Sigma}
    (hz : 0 < M.seqProb y z) :
    0 ≤ (M.progK ordΓ y z).toReal - (M.aprioriK y z).toReal ∧
      (M.progK ordΓ y z).toReal - (M.aprioriK y z).toReal < 2 := by
  have hposR : 0 < (M.seqProb y z).toReal :=
    ENNReal.toReal_pos hz.ne' (M.seqProb_ne_top y z)
  have hbds := intervalProgK_bounds (M.cumProb_nonneg ordΓ y z)
    (by linarith : M.cumProb ordΓ y z < M.cumProb ordΓ y z + (M.seqProb y z).toReal)
    (M.cumProb_add_seqProb_le_one ordΓ y z)
  have hsub : M.cumProb ordΓ y z + (M.seqProb y z).toReal - M.cumProb ordΓ y z =
      (M.seqProb y z).toReal := by ring
  rw [hsub] at hbds
  rw [M.progK_def, M.outputInterval_def, M.toReal_aprioriK hz]
  exact ⟨by linarith [hbds.1], by linarith [hbds.2]⟩

/-- Unconditional `ℝ≥0∞` lower bound `\widetilde{K}_M(z | y) ≤ K_M(z | y)`. -/
theorem aprioriK_le_progK (ordΓ : LinearOrder (NextToken Sigma)) (y z : List Sigma) :
    M.aprioriK y z ≤ M.progK ordΓ y z := by
  by_cases hz : M.seqProb y z = 0
  · rw [(M.progK_eq_top_iff ordΓ).mpr hz]
    exact le_top
  · have hpos : 0 < M.seqProb y z := pos_iff_ne_zero.mpr hz
    have hap_ne : M.aprioriK y z ≠ ⊤ := M.aprioriK_ne_top_iff.mpr hz
    have hpr_ne : M.progK ordΓ y z ≠ ⊤ := (M.progK_ne_top_iff ordΓ).mpr hz
    have hleR : (M.aprioriK y z).toReal ≤ (M.progK ordΓ y z).toReal := by
      linarith [(M.progK_sub_aprioriK_bounds ordΓ hpos).1]
    rw [← ENNReal.ofReal_toReal hap_ne, ← ENNReal.ofReal_toReal hpr_ne]
    exact ENNReal.ofReal_le_ofReal hleR

/-- Strict `ℝ≥0∞` upper bound `K_M(z | y) < \widetilde{K}_M(z | y) + 2` when `P_M(z | y) > 0`. -/
theorem progK_lt_aprioriK_add_two (ordΓ : LinearOrder (NextToken Sigma)) {y z : List Sigma}
    (hz : 0 < M.seqProb y z) :
    M.progK ordΓ y z < M.aprioriK y z + 2 := by
  have hap_ne : M.aprioriK y z ≠ ⊤ := M.aprioriK_ne_top_iff.mpr hz.ne'
  have hpr_ne : M.progK ordΓ y z ≠ ⊤ := (M.progK_ne_top_iff ordΓ).mpr hz.ne'
  have hltR : (M.progK ordΓ y z).toReal < (M.aprioriK y z).toReal + 2 := by
    linarith [(M.progK_sub_aprioriK_bounds ordΓ hz).2]
  have hsum_ne : M.aprioriK y z + 2 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hap_ne, by norm_num⟩
  rw [← ENNReal.ofReal_toReal hpr_ne, ← ENNReal.ofReal_toReal hsum_ne,
    ENNReal.toReal_add hap_ne (by norm_num), ENNReal.toReal_ofNat]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hltR

/-- Unconditional `ℝ≥0∞` upper bound `K_M(z | y) ≤ \widetilde{K}_M(z | y) + 2`. -/
theorem progK_le_aprioriK_add_two (ordΓ : LinearOrder (NextToken Sigma)) (y z : List Sigma) :
    M.progK ordΓ y z ≤ M.aprioriK y z + 2 := by
  by_cases hz : M.seqProb y z = 0
  · rw [M.aprioriK_eq_top_iff.mpr hz, top_add]
    exact le_top
  · exact (M.progK_lt_aprioriK_add_two ordΓ (pos_iff_ne_zero.mpr hz)).le

/-- Program-based prompt value `Val_M(p; z)` and measured prompt value `\widetilde{Val}_M(p; z)`
agree within two bits whenever `z` has positive probability under both `ε` and `p`. -/
theorem abs_progPromptVal_sub_aprioriPromptVal_lt_two
    (ordΓ : LinearOrder (NextToken Sigma)) {p z : List Sigma}
    (hε : 0 < M.unpromptedProb z) (hp : 0 < M.seqProb p z) :
    |M.progPromptVal ordΓ p z - M.aprioriPromptVal p z| < 2 := by
  have hε' : 0 < M.seqProb [] z := by simpa using hε
  have hb_ε := M.progK_sub_aprioriK_bounds ordΓ hε'
  have hb_p := M.progK_sub_aprioriK_bounds ordΓ hp
  rw [M.progPromptVal_def, M.aprioriPromptVal_def, M.unpromptedProgK_apply,
    M.unpromptedAprioriK_apply, abs_lt]
  exact ⟨by linarith, by linarith⟩

end AutoregressiveLLM

/-! ### Constructive prompt-leverage witnesses on `AutoregressiveLLM Bool` -/

section LeverageWitnesses

private noncomputable def bernoulliTrueOrEOS (q : ℝ≥0) (hq : q ≤ 1) : PMF (NextToken Bool) :=
  ⟨fun t ↦
      match t with
      | some true => (q : ℝ≥0∞)
      | some false => 0
      | none => ((1 - q : ℝ≥0) : ℝ≥0∞),
    by
      have hsum :
          (∑ t : NextToken Bool,
            match t with
            | some true => (q : ℝ≥0∞)
            | some false => 0
            | none => ((1 - q : ℝ≥0) : ℝ≥0∞)) = 1 := by
        rw [Fintype.sum_option, Fintype.sum_bool]
        simp only [add_zero]
        rw [← ENNReal.coe_add, tsub_add_cancel_of_le hq, ENNReal.coe_one]
      rw [← hsum]
      exact hasSum_fintype _⟩

private theorem bernoulliTrueOrEOS_some_true (q : ℝ≥0) (hq : q ≤ 1) :
    bernoulliTrueOrEOS q hq (some true) = (q : ℝ≥0∞) :=
  rfl

private noncomputable def twoStepNextProb (q₀ q₁ : ℝ≥0) (hq₀ : q₀ ≤ 1) (hq₁ : q₁ ≤ 1) :
    List Bool → PMF (NextToken Bool)
  | [] => bernoulliTrueOrEOS q₀ hq₀
  | [false] => bernoulliTrueOrEOS q₁ hq₁
  | _ => PMF.pure none

private theorem twoStepNextProb_of_length_ge_two (q₀ q₁ : ℝ≥0) (hq₀ : q₀ ≤ 1) (hq₁ : q₁ ≤ 1)
    {c : List Bool} (hc : 2 ≤ c.length) :
    twoStepNextProb q₀ q₁ hq₀ hq₁ c = PMF.pure none := by
  rcases c with _ | ⟨_ | _, _ | ⟨b, cs⟩⟩
  · simp at hc
  · simp at hc
  · rfl
  · simp at hc
  · rfl

private theorem llmStepKernel_twoStep_one_eq_dirac (q₀ q₁ : ℝ≥0) (hq₀ : q₀ ≤ 1) (hq₁ : q₁ ≤ 1)
    (y : List Bool) :
    let _ : MeasurableSpace (NextToken Bool) := ⊤
    have _ : DiscreteMeasurableSpace (NextToken Bool) := ⟨fun _ ↦ trivial⟩
    ∀ u : Π _i : Finset.Iic 1, NextToken Bool,
      llmStepKernel (twoStepNextProb q₀ q₁ hq₀ hq₁) y 1 u = Measure.dirac none := by
  dsimp only
  let _ : MeasurableSpace (NextToken Bool) := ⊤
  have _ : DiscreteMeasurableSpace (NextToken Bool) := ⟨fun _ ↦ trivial⟩
  intro u
  rw [llmStepKernel_apply]
  dsimp only
  split_ifs with hall
  · have hu0_ne : u ⟨0, Finset.mem_Iic.mpr (by omega)⟩ ≠ none := hall ⟨0, by omega⟩
    have hu1_ne : u ⟨1, Finset.mem_Iic.mpr (by omega)⟩ ≠ none := hall ⟨1, by omega⟩
    cases hu0 : u ⟨0, Finset.mem_Iic.mpr (by omega)⟩ with
    | none => exact (hu0_ne hu0).elim
    | some a₀ =>
      cases hu1 : u ⟨1, Finset.mem_Iic.mpr (by omega)⟩ with
      | none => exact (hu1_ne hu1).elim
      | some a₁ =>
        let ω₀ : ℕ → NextToken Bool := fun k ↦
          if k = 0 then some a₀ else if k = 1 then some a₁ else none
        have hrest : Preorder.frestrictLe 1 ω₀ = u := by
          funext ⟨i, hi⟩
          have hi_le : i ≤ 1 := Finset.mem_Iic.mp hi
          have hi_cases : i = 0 ∨ i = 1 := by omega
          rcases hi_cases with rfl | rfl
          · simp [ω₀, Preorder.frestrictLe, hu0]
          · simp [ω₀, Preorder.frestrictLe, hu1]
        have hact : activePrefixIic 1 u = [a₀, a₁] := by
          rw [← hrest, activePrefixIic_frestrictLe]
          exact activePrefix_of_forall_some [a₀, a₁] ω₀ fun j ↦ by
            fin_cases j <;> rfl
        have hlen : 2 ≤ (y ++ activePrefixIic 1 u).length := by simp [hact]
        rw [twoStepNextProb_of_length_ge_two q₀ q₁ hq₀ hq₁ hlen, PMF.toMeasure_pure]
  · rfl

private theorem ae_omega_two_eq_none_twoStep (q₀ q₁ : ℝ≥0) (hq₀ : q₀ ≤ 1) (hq₁ : q₁ ≤ 1)
    (y : List Bool) :
    let _ : MeasurableSpace (NextToken Bool) := ⊤
    have _ : DiscreteMeasurableSpace (NextToken Bool) := ⟨fun _ ↦ trivial⟩
    ∀ᵐ ω ∂llmTrajMeasure (twoStepNextProb q₀ q₁ hq₀ hq₁) y, ω 2 = none := by
  dsimp only
  let _ : MeasurableSpace (NextToken Bool) := ⊤
  have _ : DiscreteMeasurableSpace (NextToken Bool) := ⟨fun _ ↦ trivial⟩
  let nextP := twoStepNextProb q₀ q₁ hq₀ hq₁
  rw [ae_iff]
  have hpre :
      {ω : ℕ → NextToken Bool | ¬ ω 2 = none} =
        (fun ω : ℕ → NextToken Bool ↦ (Preorder.frestrictLe 1 ω, ω 2)) ⁻¹'
          (Set.univ ×ˢ ({none}ᶜ : Set (NextToken Bool))) := by
    ext ω; simp
  rw [hpre, ← Measure.map_apply
    ((Preorder.measurable_frestrictLe 1).prodMk (measurable_pi_apply 2))
    MeasurableSet.of_discrete, llmTrajMeasure_def]
  dsimp only
  have hstep :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ ↦ NextToken Bool)
      (μ₀ := (nextP y).toMeasure) (κ := llmStepKernel nextP y) (a := 1)
  rw [← hstep, Measure.compProd_apply_prod MeasurableSet.univ MeasurableSet.of_discrete]
  have hzero : ∀ u : Π _i : Finset.Iic 1, NextToken Bool,
      llmStepKernel nextP y 1 u ({none}ᶜ) = 0 := by
    intro u
    rw [llmStepKernel_twoStep_one_eq_dirac q₀ q₁ hq₀ hq₁ y u]
    simp
  simp [hzero]

private noncomputable def twoStepLLM (q₀ q₁ : ℝ≥0) (hq₀ : q₀ ≤ 1) (hq₁ : q₁ ≤ 1) :
    AutoregressiveLLM Bool where
  nextProb := twoStepNextProb q₀ q₁ hq₀ hq₁
  ae_terminates y := by
    let _ : MeasurableSpace (NextToken Bool) := ⊤
    have _ : DiscreteMeasurableSpace (NextToken Bool) := ⟨fun _ ↦ trivial⟩
    filter_upwards [ae_omega_two_eq_none_twoStep q₀ q₁ hq₀ hq₁ y] with ω hω
    have hle : eosStoppingTime ω ≤ (2 : ℕ∞) := by
      rw [eosStoppingTime_def]
      exact sInf_le ⟨2, rfl, hω⟩
    exact hle.trans_lt (ENat.natCast_lt_top 2)
  expected_tokens_lt_top y := by
    let _ : MeasurableSpace (NextToken Bool) := ⊤
    have _ : DiscreteMeasurableSpace (NextToken Bool) := ⟨fun _ ↦ trivial⟩
    let μ := llmTrajMeasure (twoStepNextProb q₀ q₁ hq₀ hq₁) y
    have hae_le : ∀ᵐ ω ∂μ, (eosStoppingTime ω : ℝ≥0∞) ≤ 2 := by
      filter_upwards [ae_omega_two_eq_none_twoStep q₀ q₁ hq₀ hq₁ y] with ω hω
      have hle : eosStoppingTime ω ≤ (2 : ℕ∞) := by
        rw [eosStoppingTime_def]
        exact sInf_le ⟨2, rfl, hω⟩
      exact_mod_cast hle
    have hint_le : (∫⁻ ω, (eosStoppingTime ω : ℝ≥0∞) ∂μ) ≤ ∫⁻ _ω, (2 : ℝ≥0∞) ∂μ :=
      lintegral_mono_ae hae_le
    have hconst : (∫⁻ _ω, (2 : ℝ≥0∞) ∂μ) = 2 := by simp [μ]
    exact (hint_le.trans_eq hconst).trans_lt (by norm_num)

private theorem twoStepLLM_unpromptedProb_true (q₀ q₁ : ℝ≥0) (hq₀ : q₀ ≤ 1) (hq₁ : q₁ ≤ 1) :
    (twoStepLLM q₀ q₁ hq₀ hq₁).unpromptedProb [true] = (q₀ : ℝ≥0∞) := by
  rw [AutoregressiveLLM.unpromptedProb_apply, AutoregressiveLLM.seqProb_cons,
    AutoregressiveLLM.seqProb_nil]
  change bernoulliTrueOrEOS q₀ hq₀ (some true) * (PMF.pure none : PMF (NextToken Bool)) none = _
  rw [bernoulliTrueOrEOS_some_true]
  simp

private theorem twoStepLLM_seqProb_false_true (q₀ q₁ : ℝ≥0) (hq₀ : q₀ ≤ 1) (hq₁ : q₁ ≤ 1) :
    (twoStepLLM q₀ q₁ hq₀ hq₁).seqProb [false] [true] = (q₁ : ℝ≥0∞) := by
  rw [AutoregressiveLLM.seqProb_cons, AutoregressiveLLM.seqProb_nil]
  change bernoulliTrueOrEOS q₁ hq₁ (some true) * (PMF.pure none : PMF (NextToken Bool)) none = _
  rw [bernoulliTrueOrEOS_some_true]
  simp

/-- Non-thinking prompt value can be arbitrarily negative: for every bound `B : ℝ`, there exist an
autoregressive LLM `M` over `Bool`, a prompt `p`, and an output `z` in the support of both `ε` and
`p` such that both `\widetilde{Val}_M(p; z) < -B` and `Val_M(p; z) < -B` for every token order. -/
theorem rem_leverage_arbitrarily_negative (B : ℝ) :
    ∃ (M : AutoregressiveLLM Bool) (p z : List Bool),
      0 < M.unpromptedProb z ∧
        0 < M.seqProb p z ∧
        M.aprioriPromptVal p z < -B ∧
        ∀ ordΓ : LinearOrder (NextToken Bool), M.progPromptVal ordΓ p z < -B := by
  let K : ℕ := ⌈max 0 B⌉₊ + 3
  have hB_le : B ≤ (⌈max 0 B⌉₊ : ℝ) := (le_max_right 0 B).trans (Nat.le_ceil _)
  let q₁ : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ K
  have hq₁_le : q₁ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hq₁_pos : 0 < (q₁ : ℝ≥0∞) := ENNReal.coe_pos.mpr (by positivity)
  let M : AutoregressiveLLM Bool := twoStepLLM 1 q₁ le_rfl hq₁_le
  have hε : 0 < M.unpromptedProb [true] := by rw [twoStepLLM_unpromptedProb_true]; norm_num
  have hp : 0 < M.seqProb [false] [true] := by rw [twoStepLLM_seqProb_false_true]; exact hq₁_pos
  have hap : M.aprioriPromptVal [false] [true] = -(K : ℝ) := by
    rw [M.aprioriPromptVal_eq_logb_ratio hε hp, twoStepLLM_unpromptedProb_true,
      twoStepLLM_seqProb_false_true]
    simp only [ENNReal.coe_one, ENNReal.toReal_one, div_one, ENNReal.coe_toReal, q₁,
      NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
    rw [inv_pow, ← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.logb_rpow (by norm_num) (by norm_num)]
  have hap_lt : M.aprioriPromptVal [false] [true] < -B - 2 := by
    rw [hap]; push_cast [K]; linarith
  refine ⟨M, [false], [true], hε, hp, by linarith, fun ordΓ ↦ ?_⟩
  have hgap := (abs_lt.mp (M.abs_progPromptVal_sub_aprioriPromptVal_lt_two ordΓ hε hp)).2
  linarith

/-- A single-token prompt can carry arbitrarily large prompt value: for every bound `B : ℝ`, there
exist an autoregressive LLM `M` over `Bool`, a single token `tok : Bool`, and an output `z` in the
support of both `ε` and `[tok]` such that `B < \widetilde{Val}_M([tok]; z)` and
`B < Val_M([tok]; z)` for every token order. -/
theorem rem_leverage_one_token_arbitrarily_large (B : ℝ) :
    ∃ (M : AutoregressiveLLM Bool) (tok : Bool) (z : List Bool),
      0 < M.unpromptedProb z ∧
        0 < M.seqProb [tok] z ∧
        B < M.aprioriPromptVal [tok] z ∧
        ∀ ordΓ : LinearOrder (NextToken Bool), B < M.progPromptVal ordΓ [tok] z := by
  let K : ℕ := ⌈max 0 B⌉₊ + 3
  have hB_le : B ≤ (⌈max 0 B⌉₊ : ℝ) := (le_max_right 0 B).trans (Nat.le_ceil _)
  let q₀ : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ K
  have hq₀_le : q₀ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hq₀_pos : 0 < (q₀ : ℝ≥0∞) := ENNReal.coe_pos.mpr (by positivity)
  let M : AutoregressiveLLM Bool := twoStepLLM q₀ 1 hq₀_le le_rfl
  have hε : 0 < M.unpromptedProb [true] := by rw [twoStepLLM_unpromptedProb_true]; exact hq₀_pos
  have hp : 0 < M.seqProb [false] [true] := by rw [twoStepLLM_seqProb_false_true]; norm_num
  have hap : M.aprioriPromptVal [false] [true] = (K : ℝ) := by
    rw [M.aprioriPromptVal_eq_logb_ratio hε hp, twoStepLLM_unpromptedProb_true,
      twoStepLLM_seqProb_false_true]
    simp only [ENNReal.coe_one, ENNReal.toReal_one, ENNReal.coe_toReal, q₀,
      NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
    rw [inv_pow, div_inv_eq_mul, one_mul, ← Real.rpow_natCast (2 : ℝ) K,
      Real.logb_rpow (by norm_num) (by norm_num)]
  have hap_gt : B + 2 < M.aprioriPromptVal [false] [true] := by
    rw [hap]; push_cast [K]; linarith
  refine ⟨M, false, [true], hε, hp, by linarith, fun ordΓ ↦ ?_⟩
  have hgap := (abs_lt.mp (M.abs_progPromptVal_sub_aprioriPromptVal_lt_two ordΓ hε hp)).1
  linarith

end LeverageWitnesses

/-! ### Exact and approximate linear-query evaluation of `\widetilde{Val}_M(p; z)` -/

/-- The `2(|z| + 1)` context-token pairs `(c, a)` queried along `z ++ [EOS]` under prompt `p` and
empty context `[]` to evaluate `\widetilde{Val}_M(p; z)`. -/
def promptValLogQueries {Sigma : Type*} (p z : List Sigma) :
    List (List Sigma × NextToken Sigma) :=
  (List.finRange z.length).map (fun i ↦ (p ++ z.take i.1, some (z.get i))) ++
    [(p ++ z, none)] ++
    ((List.finRange z.length).map (fun i ↦ (z.take i.1, some (z.get i))) ++
      [(z, none)])

theorem promptValLogQueries_def {Sigma : Type*} (p z : List Sigma) :
    promptValLogQueries p z =
      (List.finRange z.length).map (fun i ↦ (p ++ z.take i.1, some (z.get i))) ++
        [(p ++ z, none)] ++
        ((List.finRange z.length).map (fun i ↦ (z.take i.1, some (z.get i))) ++
          [(z, none)]) := by
  rfl

@[simp]
theorem length_promptValLogQueries {Sigma : Type*} (p z : List Sigma) :
    (promptValLogQueries p z).length = 2 * (z.length + 1) := by
  simp [promptValLogQueries]
  omega

/-- Linear-time signed-sum evaluator computing `\widetilde{Val}_M(p; z)` from next-token
log-probability values `logQ c a` at the `2(|z| + 1)` pairs of `promptValLogQueries p z`. -/
noncomputable def evalPromptValFromLogProbs {Sigma : Type*}
    (logQ : List Sigma → NextToken Sigma → ℝ) (p z : List Sigma) : ℝ :=
  (∑ i : Fin z.length,
    (logQ (p ++ z.take i.1) (some (z.get i)) - logQ (z.take i.1) (some (z.get i)))) +
    (logQ (p ++ z) none - logQ z none)

theorem evalPromptValFromLogProbs_def {Sigma : Type*}
    (logQ : List Sigma → NextToken Sigma → ℝ) (p z : List Sigma) :
    evalPromptValFromLogProbs logQ p z =
      (∑ i : Fin z.length,
        (logQ (p ++ z.take i.1) (some (z.get i)) - logQ (z.take i.1) (some (z.get i)))) +
        (logQ (p ++ z) none - logQ z none) := by
  rfl

private theorem mem_promptValLogQueries_prompted_some {Sigma : Type*} (p z : List Sigma)
    (i : Fin z.length) :
    (p ++ z.take i.1, some (z.get i)) ∈ promptValLogQueries p z := by
  rw [promptValLogQueries_def]
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))

private theorem mem_promptValLogQueries_prompted_none {Sigma : Type*} (p z : List Sigma) :
    (p ++ z, none) ∈ promptValLogQueries p z := by
  rw [promptValLogQueries_def]; simp

private theorem mem_promptValLogQueries_unprompted_some {Sigma : Type*} (p z : List Sigma)
    (i : Fin z.length) :
    (z.take i.1, some (z.get i)) ∈ promptValLogQueries p z := by
  rw [promptValLogQueries_def]
  exact List.mem_append_right _ (List.mem_append_left _
    (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))

private theorem mem_promptValLogQueries_unprompted_none {Sigma : Type*} (p z : List Sigma) :
    (z, none) ∈ promptValLogQueries p z := by
  rw [promptValLogQueries_def]; simp

namespace AutoregressiveLLM

variable {Sigma : Type*} [Fintype Sigma] (M : AutoregressiveLLM Sigma)

/-- Exact `2(|z| + 1)`-query evaluation: if `logQ` agrees with `log₂ P_M(a | c)` at every pair
`(c, a) ∈ promptValLogQueries p z`, then `evalPromptValFromLogProbs logQ p z` equals
`\widetilde{Val}_M(p; z)`. -/
theorem evalPromptValFromLogProbs_exact
    {logQ : List Sigma → NextToken Sigma → ℝ} {p z : List Sigma}
    (hε : 0 < M.unpromptedProb z) (hp : 0 < M.seqProb p z)
    (horacle : ∀ q ∈ promptValLogQueries p z,
      logQ q.1 q.2 = Real.logb 2 (M.nextProb q.1 q.2).toReal) :
    evalPromptValFromLogProbs logQ p z = M.aprioriPromptVal p z := by
  have hε' : 0 < M.seqProb [] z := by simpa using hε
  rw [evalPromptValFromLogProbs_def, M.aprioriPromptVal_eq_tokenwise_sum hε hp]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hp_i : 0 < (M.nextProb (p ++ z.take i.1) (some (z.get i))).toReal :=
      ENNReal.toReal_pos (M.nextProb_some_pos_of_seqProb_pos hp i).ne' (PMF.apply_ne_top _ _)
    have hε_i : 0 < (M.nextProb (z.take i.1) (some (z.get i))).toReal := by
      simpa using
        ENNReal.toReal_pos (M.nextProb_some_pos_of_seqProb_pos hε' i).ne' (PMF.apply_ne_top _ _)
    rw [horacle _ (mem_promptValLogQueries_prompted_some p z i),
      horacle _ (mem_promptValLogQueries_unprompted_some p z i),
      Real.logb_div hp_i.ne' hε_i.ne']
  · have hp_e : 0 < (M.nextProb (p ++ z) none).toReal :=
      ENNReal.toReal_pos (M.nextProb_none_pos_of_seqProb_pos hp).ne' (PMF.apply_ne_top _ _)
    have hε_e : 0 < (M.nextProb z none).toReal := by
      simpa using
        ENNReal.toReal_pos (M.nextProb_none_pos_of_seqProb_pos hε').ne' (PMF.apply_ne_top _ _)
    rw [horacle _ (mem_promptValLogQueries_prompted_none p z),
      horacle _ (mem_promptValLogQueries_unprompted_none p z),
      Real.logb_div hp_e.ne' hε_e.ne']

/-- Approximate `2(|z| + 1)`-query evaluation: if each queried next-token log probability in
`promptValLogQueries p z` is approximated within additive error `ρ`, then
`evalPromptValFromLogProbs approxLogQ p z` approximates `\widetilde{Val}_M(p; z)` within additive
error `2(|z| + 1)ρ`. -/
theorem evalPromptValFromLogProbs_approx
    {approxLogQ : List Sigma → NextToken Sigma → ℝ} {p z : List Sigma} {ρ : ℝ}
    (hε : 0 < M.unpromptedProb z) (hp : 0 < M.seqProb p z)
    (happrox : ∀ q ∈ promptValLogQueries p z,
      |approxLogQ q.1 q.2 - Real.logb 2 (M.nextProb q.1 q.2).toReal| ≤ ρ) :
    |evalPromptValFromLogProbs approxLogQ p z - M.aprioriPromptVal p z| ≤
      2 * ((z.length : ℝ) + 1) * ρ := by
  let exactLogQ : List Sigma → NextToken Sigma → ℝ :=
    fun c a ↦ Real.logb 2 (M.nextProb c a).toReal
  rw [← M.evalPromptValFromLogProbs_exact hε hp (logQ := exactLogQ) (fun _ _ ↦ rfl),
    evalPromptValFromLogProbs_def, evalPromptValFromLogProbs_def]
  have hrearr :
      ((∑ i : Fin z.length,
          (approxLogQ (p ++ z.take i.1) (some (z.get i)) -
            approxLogQ (z.take i.1) (some (z.get i)))) +
        (approxLogQ (p ++ z) none - approxLogQ z none)) -
      ((∑ i : Fin z.length,
          (exactLogQ (p ++ z.take i.1) (some (z.get i)) -
            exactLogQ (z.take i.1) (some (z.get i)))) +
        (exactLogQ (p ++ z) none - exactLogQ z none)) =
      (∑ i : Fin z.length,
        ((approxLogQ (p ++ z.take i.1) (some (z.get i)) -
            exactLogQ (p ++ z.take i.1) (some (z.get i))) -
          (approxLogQ (z.take i.1) (some (z.get i)) -
            exactLogQ (z.take i.1) (some (z.get i))))) +
      ((approxLogQ (p ++ z) none - exactLogQ (p ++ z) none) -
        (approxLogQ z none - exactLogQ z none)) := by
    calc
      _ = ((∑ i : Fin z.length,
              (approxLogQ (p ++ z.take i.1) (some (z.get i)) -
                approxLogQ (z.take i.1) (some (z.get i)))) -
            (∑ i : Fin z.length,
              (exactLogQ (p ++ z.take i.1) (some (z.get i)) -
                exactLogQ (z.take i.1) (some (z.get i))))) +
          ((approxLogQ (p ++ z) none - exactLogQ (p ++ z) none) -
            (approxLogQ z none - exactLogQ z none)) := by ring
      _ = _ := by
        rw [← Finset.sum_sub_distrib]
        congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrearr]
  have hsum_le :
      |∑ i : Fin z.length,
          ((approxLogQ (p ++ z.take i.1) (some (z.get i)) -
              exactLogQ (p ++ z.take i.1) (some (z.get i))) -
            (approxLogQ (z.take i.1) (some (z.get i)) -
              exactLogQ (z.take i.1) (some (z.get i))))| ≤
        (z.length : ℝ) * (2 * ρ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin z.length)),
        |(approxLogQ (p ++ z.take i.1) (some (z.get i)) -
            exactLogQ (p ++ z.take i.1) (some (z.get i))) -
          (approxLogQ (z.take i.1) (some (z.get i)) -
            exactLogQ (z.take i.1) (some (z.get i)))| ≤ 2 * ρ := by
      intro i _
      have h1 := happrox _ (mem_promptValLogQueries_prompted_some p z i)
      have h2 := happrox _ (mem_promptValLogQueries_unprompted_some p z i)
      refine (abs_sub _ _).trans ?_
      dsimp only [exactLogQ]
      linarith
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    simp
  have heos_le :
      |(approxLogQ (p ++ z) none - exactLogQ (p ++ z) none) -
          (approxLogQ z none - exactLogQ z none)| ≤ 2 * ρ := by
    have h1 := happrox _ (mem_promptValLogQueries_prompted_none p z)
    have h2 := happrox _ (mem_promptValLogQueries_unprompted_none p z)
    refine (abs_sub _ _).trans ?_
    dsimp only [exactLogQ]
    linarith
  refine (abs_add_le _ _).trans ?_
  linarith

end AutoregressiveLLM

end Papers.arxiv_2608_16438
