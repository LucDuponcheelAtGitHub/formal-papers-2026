module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Michèle Wigger, "Necessity of
   Cooperative Transmissions for Wireless MapReduce", arXiv:2601.11844 (v1),
   https://arxiv.org/abs/2601.11844. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11844.CooperativeNonCoopEmbed

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Operational NDT-SDoF Equivalence (Lemma 1, Achievability Direction)

Formalizes the achievability bridge from cooperative Sum Degrees of Freedom to combinatorial
wireless MapReduce Normalized Delivery Time (`combinatorialNDT_le_div_of_le_sdof`, Lemma 1,
Eq. (11)): for $1 \le \mathsf{r} < \mathsf{K}$, bounded fading, and
$0 < s \le \mathrm{SDoF}(\mathsf{r})$, the achievable combinatorial NDT set is nonempty and
$\Delta(\mathsf{r}) \le (1 - \mathsf{r}/\mathsf{K}) / s$.

The converse direction (`div_le_combinatorialNDT_of_sdof_le`), full equality
(`combinatorialNDT_eq_div_sdof`), non-cooperative converse bridge
(`div_le_nonCoopCombinatorialNDT_of_nonCoopSDoF_le`), Section IV-B identities (`schemeNodeDoF`,
`schemeSDoF`), Corollary 1 (`achievableNDTBound_lt_nonCoopConverseNDTBound`), and the line 344
odd-`K` formula discrepancy live in `CooperativeBounds.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

/-! ### 1. Analytical and Order-Theoretic Helpers for `EReal` `Filter.liminf` -/

private lemma ereal_liminf_le_of_subseq_le {f : ℕ → ℝ} {φ : ℕ → ℕ}
    (hφ : Filter.Tendsto φ Filter.atTop Filter.atTop) {L : ℝ}
    (hlev : ∀ᶠ k in Filter.atTop, f (φ k) ≤ L) :
    Filter.liminf (fun n ↦ (f n : EReal)) Filter.atTop ≤ (L : EReal) := by
  have h1 :
      Filter.liminf (fun n ↦ (f n : EReal)) Filter.atTop ≤
        Filter.liminf (fun k ↦ (f (φ k) : EReal)) Filter.atTop :=
    hφ.liminf_le_liminf_comp
  have h2 : Filter.liminf (fun k ↦ (f (φ k) : EReal)) Filter.atTop ≤ (L : EReal) := by
    refine Filter.liminf_le_of_frequently_le ?_ (by isBoundedDefault)
    exact hlev.frequently.mono fun k hk ↦ EReal.coe_le_coe_iff.mpr hk
  exact h1.trans h2

private lemma exists_strictMono_subseq_of_liminf_ereal_lt {f : ℕ → ℝ} {b : ℝ}
    (h : Filter.liminf (fun n ↦ (f n : EReal)) Filter.atTop < (b : EReal)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, f (φ k) < b := by
  have hfreq : ∃ᶠ n : ℕ in Filter.atTop, (f n : EReal) < (b : EReal) :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) h
  have hfreq' : ∃ᶠ n : ℕ in Filter.atTop, f n < b :=
    hfreq.mono fun n hn ↦ EReal.coe_lt_coe_iff.mp hn
  exact Filter.extraction_of_frequently_atTop hfreq'

private lemma exists_frequently_atTop_real {p : ℝ → Prop}
    (h : ∃ᶠ P : ℝ in Filter.atTop, p P) (M : ℝ) : ∃ P : ℝ, M ≤ P ∧ p P :=
  Filter.frequently_atTop.mp h M

private lemma tendsto_logb2_atTop :
    Filter.Tendsto (fun P : ℝ ↦ Real.logb 2 P) Filter.atTop Filter.atTop := by
  simp only [Real.logb]
  exact Filter.Tendsto.atTop_div_const (Real.log_pos (by norm_num)) Real.tendsto_log_atTop

private lemma tendsto_logb2_const_mul_div (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun P : ℝ ↦ Real.logb 2 (c * P) / Real.logb 2 P) Filter.atTop (nhds 1) := by
  have hev :
      ∀ᶠ P : ℝ in Filter.atTop,
        Real.logb 2 (c * P) / Real.logb 2 P = 1 + Real.logb 2 c / Real.logb 2 P := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with P hP2
    have hP0 : 0 < P := by linarith
    have hlogP : Real.logb 2 P ≠ 0 := (Real.logb_pos (by norm_num) (by linarith)).ne'
    rw [Real.logb_mul hc.ne' hP0.ne', add_div, div_self hlogP, add_comm]
  have hlim :
      Filter.Tendsto (fun P : ℝ ↦ 1 + Real.logb 2 c / Real.logb 2 P) Filter.atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_logb2_atTop)
  rw [add_zero] at hlim
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

private lemma exists_achievableCoop_sum_gt_of_lt_sdof {K r : ℕ} {μ : Measure ℝ}
    {s' : ℝ} (hs'0 : 0 ≤ s') (hs' : s' < sdof K r μ) :
    ∃ᶠ P : ℝ in Filter.atTop,
      2 < P ∧ ∃ R : CoopMsgIdx K r → ℝ,
        IsAchievableCoopRateTuple K r μ P R ∧ s' * Real.logb 2 P < ∑ m, R m := by
  have hfreq :
      ∃ᶠ P : ℝ in Filter.atTop,
        s' <
          sSup ((fun R : CoopMsgIdx K r → ℝ ↦ ∑ m, R m) '' achievableCoopRates K r μ P) /
            Real.logb 2 P := by
    rw [sdof_def] at hs'
    exact Filter.frequently_lt_of_lt_limsup (isBoundedUnder_sdofRatio_ge K r μ).isCoboundedUnder_le
      hs'
  refine (hfreq.and_eventually (Filter.eventually_gt_atTop (2 : ℝ))).mono ?_
  rintro P ⟨hsup, hP2⟩
  refine ⟨hP2, ?_⟩
  have hlogP : 0 < Real.logb 2 P := Real.logb_pos (by norm_num) (by linarith)
  have hs_lt :
      s' * Real.logb 2 P <
        sSup ((fun R : CoopMsgIdx K r → ℝ ↦ ∑ m, R m) '' achievableCoopRates K r μ P) :=
    (lt_div_iff₀ hlogP).mp hsup
  by_cases hne : ((fun R : CoopMsgIdx K r → ℝ ↦ ∑ m, R m) '' achievableCoopRates K r μ P).Nonempty
  · obtain ⟨x, ⟨R, hR, rfl⟩, hx⟩ := exists_lt_of_lt_csSup hne hs_lt
    exact ⟨R, mem_achievableCoopRates_iff.mp hR, hx⟩
  · exfalso
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty] at hs_lt
    have h0 : 0 ≤ s' * Real.logb 2 P := mul_nonneg hs'0 hlogP.le
    linarith

/-! ### 2. Lemma 1 (Eq. (11)): Operational Equivalence of NDT and SDoF -/

private lemma exists_baseline_comb_shuffle_of_pos_sdof {K r : ℕ} (hK : 1 ≤ K) (hrK : r < K)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hsdof : 0 < sdof K r μ) :
    ∃ (P₀ : ℝ) (n₀ : ℕ → ℕ)
        (c₀ : ∀ A : ℕ, MapReduceShuffleCode K (Nat.choose K r * 1) A (n₀ A)
          (combinatorialFileAssignment K r 1)),
      1 < P₀ ∧
      (∀ A ≥ 1, (c₀ A).SatisfiesPower μ P₀) ∧
      Filter.Tendsto (fun A ↦ (c₀ A).errorProb μ) Filter.atTop (nhds 0) := by
  have hfreq := exists_achievableCoop_sum_gt_of_lt_sdof (K := K) (r := r) (μ := μ)
    (s' := sdof K r μ / 2) (by linarith) (by linarith)
  obtain ⟨P₀_base, -, hP₀_2, R₀, hR₀, hR₀_gt⟩ := exists_frequently_atTop_real hfreq 2
  have hP₀_base1 : 1 < P₀_base := by linarith
  have hlogP₀ : 0 < Real.logb 2 P₀_base := Real.logb_pos (by norm_num) hP₀_base1
  have hsum_pos : 0 < ∑ m : CoopMsgIdx K r, R₀ m :=
    lt_trans (mul_pos (by linarith) hlogP₀) hR₀_gt
  rcases isAchievableCoopRateTuple_iff.mp hR₀ with
    ⟨hR₀_nn, n_seq, L_seq, hL_seq, code_seq, hn_top, hn1, hPow_seq, hlim_seq, herr_seq⟩
  let C_fact : ℕ := Nat.factorial K
  let M_card : ℕ := Fintype.card (CoopMsgIdx K r)
  have hM_pos : 0 < M_card := by
    dsimp [M_card]
    rw [card_coopMsgIdx]
    exact Nat.mul_pos (Nat.choose_pos hrK.le) (Nat.sub_pos_of_lt hrK)
  have hL_sym_spec : ∀ l : ℕ,
      ∃ L_sym : ℕ,
        (∀ m : CoopMsgIdx K r, symmAlphabetCard (L_seq l) m = L_sym) ∧
        (L_sym : ℝ) ^ M_card =
          (∏ m' : CoopMsgIdx K r, (L_seq l m' : ℝ)) ^ C_fact :=
    fun l ↦ symmAlphabetCard_const hrK (L_seq l)
  let L_sym : ℕ → ℕ := fun l ↦ (hL_sym_spec l).choose
  have hL_sym_eq : ∀ l m, symmAlphabetCard (L_seq l) m = L_sym l :=
    fun l ↦ (hL_sym_spec l).choose_spec.1
  have hL_sym_pow : ∀ l,
      (L_sym l : ℝ) ^ M_card = (∏ m' : CoopMsgIdx K r, (L_seq l m' : ℝ)) ^ C_fact :=
    fun l ↦ (hL_sym_spec l).choose_spec.2
  have hL_sym_pos : ∀ l, 1 ≤ L_sym l := by
    intro l
    obtain ⟨m₀⟩ := Fintype.card_pos_iff.mp hM_pos
    rw [← hL_sym_eq l m₀]
    exact one_le_symmAlphabetCard (hL_seq l) m₀
  let r_avg : ℝ := (∑ m : CoopMsgIdx K r, R₀ m) / (2 * (M_card : ℝ))
  have hr_avg : 0 < r_avg := by positivity
  have hev_log_sum :
      ∀ᶠ l in Filter.atTop,
        ((∑ m : CoopMsgIdx K r, R₀ m) / 2) * (n_seq l : ℝ) <
          ∑ m : CoopMsgIdx K r, Real.logb 2 (L_seq l m : ℝ) := by
    let η : ℝ := (∑ m : CoopMsgIdx K r, R₀ m) / (2 * (M_card : ℝ))
    have hη : 0 < η := by positivity
    have hcoord : ∀ m : CoopMsgIdx K r,
        ∀ᶠ l in Filter.atTop, R₀ m - η < Real.logb 2 (L_seq l m) / (n_seq l : ℝ) := by
      intro m
      have hlt : ((R₀ m - η : ℝ) : EReal) <
          Filter.liminf (fun l ↦ ((Real.logb 2 (L_seq l m) / (n_seq l : ℝ) : ℝ) : EReal))
            Filter.atTop :=
        (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le (hlim_seq m)
      filter_upwards [Filter.eventually_lt_of_lt_liminf hlt] with l hl
      exact EReal.coe_lt_coe_iff.mp hl
    have hall :
        ∀ᶠ l in Filter.atTop,
          ∀ m ∈ (Finset.univ : Finset (CoopMsgIdx K r)),
            R₀ m - η < Real.logb 2 (L_seq l m) / (n_seq l : ℝ) :=
      (Filter.eventually_all_finset (Finset.univ : Finset (CoopMsgIdx K r))).mpr fun m _ ↦ hcoord m
    filter_upwards [hall] with l hl
    have hsum_lt :
        ∑ m : CoopMsgIdx K r, (R₀ m - η) <
          ∑ m : CoopMsgIdx K r, Real.logb 2 (L_seq l m) / (n_seq l : ℝ) := by
      refine Finset.sum_lt_sum (fun m hm ↦ (hl m hm).le) ?_
      obtain ⟨m₀⟩ := Fintype.card_pos_iff.mp hM_pos
      exact ⟨m₀, Finset.mem_univ _, hl m₀ (Finset.mem_univ _)⟩
    have hsub_eq :
        ∑ m : CoopMsgIdx K r, (R₀ m - η) = (∑ m : CoopMsgIdx K r, R₀ m) / 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hMne : (M_card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM_pos).ne'
      change (∑ m : CoopMsgIdx K r, R₀ m) - (M_card : ℝ) * η = _
      dsimp [η]
      field_simp [hMne]
      ring
    rw [hsub_eq, ← Finset.sum_div] at hsum_lt
    exact (lt_div_iff₀ (Nat.cast_pos.mpr (hn1 l))).mp hsum_lt
  have hev_L_sym :
      ∀ᶠ l in Filter.atTop, (C_fact : ℝ) * r_avg * (n_seq l : ℝ) < Real.logb 2 (L_sym l) := by
    filter_upwards [hev_log_sum] with l hl
    have hMposR : (0 : ℝ) < M_card := Nat.cast_pos.mpr hM_pos
    have hlog_eq :
        (M_card : ℝ) * Real.logb 2 (L_sym l) =
          (C_fact : ℝ) * ∑ m' : CoopMsgIdx K r, Real.logb 2 (L_seq l m') := by
      have hprod_log :
          Real.logb 2 (∏ m' : CoopMsgIdx K r, (L_seq l m' : ℝ)) =
            ∑ m' : CoopMsgIdx K r, Real.logb 2 (L_seq l m') := by
        simp only [Real.logb]
        rw [Real.log_prod (fun m' _ ↦ (Nat.cast_pos.mpr (hL_seq l m')).ne'), Finset.sum_div]
      have h1 := congrArg (Real.logb 2) (hL_sym_pow l)
      have hpow2 :
          Real.logb 2 ((∏ m' : CoopMsgIdx K r, (L_seq l m' : ℝ)) ^ C_fact) =
            (C_fact : ℝ) * Real.logb 2 (∏ m' : CoopMsgIdx K r, (L_seq l m' : ℝ)) := by
        have h := Real.logb_pow 2 (∏ m' : CoopMsgIdx K r, (L_seq l m' : ℝ)) C_fact
        simpa [Real.rpow_natCast] using h
      have hpow1 : Real.logb 2 ((L_sym l : ℝ) ^ M_card) = (M_card : ℝ) * Real.logb 2 (L_sym l) := by
        have h := Real.logb_pow 2 (L_sym l : ℝ) M_card
        simpa [Real.rpow_natCast] using h
      rw [hpow1, hpow2, hprod_log] at h1
      exact h1
    have h1 :
        (M_card : ℝ) * ((C_fact : ℝ) * r_avg * (n_seq l : ℝ)) <
          (M_card : ℝ) * Real.logb 2 (L_sym l) := by
      rw [hlog_eq]
      have hle_eq :
          (M_card : ℝ) * ((C_fact : ℝ) * r_avg * (n_seq l : ℝ)) =
            (C_fact : ℝ) * (((∑ m : CoopMsgIdx K r, R₀ m) / 2) * (n_seq l : ℝ)) := by
        have hMne : (M_card : ℝ) ≠ 0 := hMposR.ne'
        dsimp [r_avg]
        field_simp [hMne]
      rw [hle_eq]
      exact mul_lt_mul_of_pos_left hl (Nat.cast_pos.mpr (Nat.factorial_pos K))
    exact lt_of_mul_lt_mul_left h1 hMposR.le
  have hlog_sym_top :
      Filter.Tendsto (fun l ↦ Real.logb 2 (L_sym l)) Filter.atTop Filter.atTop := by
    have hlin :
        Filter.Tendsto (fun l ↦ (C_fact : ℝ) * r_avg * (n_seq l : ℝ))
          Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop.comp hn_top).const_mul_atTop
        (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos K)) hr_avg)
    exact Filter.tendsto_atTop_mono' Filter.atTop (hev_L_sym.mono fun _ h ↦ h.le) hlin
  have h_ex_l : ∀ A : ℕ,
      ∃ l : ℕ, 2 ^ A ≤ L_sym l ∧
        (Nat.factorial K : ℝ) * (code_seq l).errorProb (hL_seq l) μ <
          1 / ((A : ℝ) + 1) := by
    intro A
    have hev1 : ∀ᶠ l in Filter.atTop, (A : ℝ) < Real.logb 2 (L_sym l) :=
      hlog_sym_top.eventually_gt_atTop (A : ℝ)
    have hev2 :
        ∀ᶠ l in Filter.atTop,
          (Nat.factorial K : ℝ) * (code_seq l).errorProb (hL_seq l) μ <
            1 / ((A : ℝ) + 1) := by
      have hmul :
          Filter.Tendsto
            (fun l ↦ (Nat.factorial K : ℝ) * (code_seq l).errorProb (hL_seq l) μ)
            Filter.atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul herr_seq
      exact hmul.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / ((A : ℝ) + 1)))
    obtain ⟨l, hl1, hl2⟩ := (hev1.and hev2).exists
    refine ⟨l, ?_, hl2⟩
    have hpow2 : (2 : ℝ) ^ (A : ℝ) < (L_sym l : ℝ) := by
      rw [← Real.rpow_logb (b := 2) (by norm_num) (by norm_num) (Nat.cast_pos.mpr (hL_sym_pos l))]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hl1
    rw [Real.rpow_natCast] at hpow2
    exact_mod_cast hpow2.le
  let pickL : ℕ → ℕ := fun A ↦ (h_ex_l A).choose
  let εA : ℕ → ℝ := fun A ↦ 1 / ((A : ℝ) + 1)
  have hsh_spec : ∀ A : ℕ,
      ∃ c_sh :
          MapReduceShuffleCode K (Nat.choose K r * 1) A (C_fact * n_seq (pickL A))
            (combinatorialFileAssignment K r 1),
        c_sh.SatisfiesPower μ (2 * (K : ℝ) * P₀_base) ∧ c_sh.errorProb μ ≤ 2 * εA A := by
    intro A
    let l := pickL A
    have hL2 : 2 ^ A ≤ L_sym l := (h_ex_l A).choose_spec.1
    have herr_lt : (C_fact : ℝ) * (code_seq l).errorProb (hL_seq l) μ < εA A :=
      (h_ex_l A).choose_spec.2
    have hsym := symmCoopBlockCode_satisfiesPower_and_errorProb (hn1 l) (hL_seq l) (code_seq l)
      (hPow_seq l)
    let c_sym := symmCoopBlockCode (code_seq l)
    have herr_sym : c_sym.errorProb (one_le_symmAlphabetCard (hL_seq l)) μ < εA A :=
      hsym.2.trans_lt herr_lt
    have hLA : ∀ m : CoopMsgIdx K r, 2 ^ A ≤ symmAlphabetCard (L_seq l) m := fun m ↦ by
      rw [hL_sym_eq l m]
      exact hL2
    have h1_eq :
        (fun m ↦ le_trans (Nat.one_le_pow A 2 (by norm_num)) (hLA m)) =
          one_le_symmAlphabetCard (hL_seq l) :=
      funext fun _ ↦ rfl
    have hε_pos : 0 < εA A := by dsimp [εA]; positivity
    exact exists_shiftedShuffleCode_of_coopBlockCode (A := A) hK hLA c_sym
      (by linarith) (by simpa [h1_eq] using hsym.1) hε_pos
      (by simpa [h1_eq] using herr_sym)
  refine ⟨2 * (K : ℝ) * P₀_base, fun A ↦ C_fact * n_seq (pickL A), fun A ↦ (hsh_spec A).choose,
    ?_, fun A _ ↦ (hsh_spec A).choose_spec.1, ?_⟩
  · have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    nlinarith
  · have hten_eps : Filter.Tendsto (fun A : ℕ ↦ 2 * εA A) Filter.atTop (nhds 0) := by
      have hden : Filter.Tendsto (fun A : ℕ ↦ (A : ℝ) + 1) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h1 : Filter.Tendsto εA Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hden
      simpa using tendsto_const_nhds.mul h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hten_eps ?_ ?_
    · filter_upwards with A
      rw [MapReduceShuffleCode.errorProb_def]
      exact measureReal_nonneg
    · filter_upwards with A
      exact (hsh_spec A).choose_spec.2

private lemma exists_comb_subseq_codes_of_lt_sdof {K r H_max : ℕ} (hK1 : 1 ≤ K) (hrK : r < K)
    {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ) {s' P : ℝ} (hs' : 0 < s')
    (hP1 : 1 < P)
    (P₀ : ℝ) (n₀ : ℕ → ℕ)
    (c₀ : ∀ A : ℕ, MapReduceShuffleCode K (Nat.choose K r * 1) A (n₀ A)
      (combinatorialFileAssignment K r 1))
    (hPow₀ : ∀ A ≥ 1, (c₀ A).SatisfiesPower μ P₀)
    (herr₀ : Filter.Tendsto (fun A ↦ (c₀ A).errorProb μ) Filter.atTop (nhds 0)) :
    ∃ (φ : ℕ → ℕ) (n_fn : ℕ → ℕ)
      (c_fn : ∀ k : ℕ, MapReduceShuffleCode K (Nat.choose K r * 1) (φ k) (n_fn k)
        (combinatorialFileAssignment K r 1)),
      StrictMono φ ∧
      (∀ k, 1 ≤ φ k) ∧
      (∀ k, (c_fn k).SatisfiesPower μ P) ∧
      Filter.Tendsto (fun k ↦ (c_fn k).errorProb μ) Filter.atTop (nhds 0) ∧
      (2 * (K : ℝ) < P →
        ∀ R : CoopMsgIdx K r → ℝ,
          IsAchievableCoopRateTuple K r μ (P / (2 * (K : ℝ))) R →
          s' * Real.logb 2 (P / (2 * (K : ℝ))) < ∑ m, R m →
          ∀ k : ℕ,
            ((n_fn k : ℝ) / ((φ k : ℝ) * (K : ℝ) * ((Nat.choose K r * 1 : ℕ) : ℝ))) *
              Real.logb 2 P ≤
            (1 - (r : ℝ) / (K : ℝ)) / s' *
              (Real.logb 2 P / Real.logb 2 (P / (2 * (K : ℝ))))) := by
  let _ : IsProbabilityMeasure μ := hμ.isProb
  let C_fact : ℕ := Nat.factorial K
  let M_card : ℕ := Fintype.card (CoopMsgIdx K r)
  have hM_pos : 0 < M_card := by
    dsimp [M_card]
    rw [card_coopMsgIdx]
    exact Nat.mul_pos (Nat.choose_pos hrK.le) (Nat.sub_pos_of_lt hrK)
  have hM_eq : (M_card : ℝ) = ((Nat.choose K r * 1 : ℕ) : ℝ) * ((K : ℝ) - (r : ℝ)) := by
    dsimp [M_card]
    rw [card_coopMsgIdx, mul_one]
    push_cast [hrK.le]
    rfl
  by_cases hhigh :
      2 * (K : ℝ) < P ∧
      ∃ R : CoopMsgIdx K r → ℝ,
        IsAchievableCoopRateTuple K r μ (P / (2 * (K : ℝ))) R ∧
          s' * Real.logb 2 (P / (2 * (K : ℝ))) < ∑ m, R m
  · have hP2K : 2 * (K : ℝ) < P := hhigh.1
    let R := hhigh.2.choose
    have hR : IsAchievableCoopRateTuple K r μ (P / (2 * (K : ℝ))) R := hhigh.2.choose_spec.1
    have hR_gt : s' * Real.logb 2 (P / (2 * (K : ℝ))) < ∑ m, R m := hhigh.2.choose_spec.2
    have hP_sub : 1 < P / (2 * (K : ℝ)) := by
      have hK_pos : (0 : ℝ) < 2 * (K : ℝ) := by positivity
      exact (one_lt_div hK_pos).mpr hP2K
    have hlogP_sub : 0 < Real.logb 2 (P / (2 * (K : ℝ))) := Real.logb_pos (by norm_num) hP_sub
    rcases isAchievableCoopRateTuple_iff.mp hR with
      ⟨hR_nn, n_seq, L_seq, hL_seq, code_seq, hn_top, hn1, hPow_seq, hlim_seq, herr_seq⟩
    have hL_sym_spec : ∀ l : ℕ,
        ∃ L_sym : ℕ,
          (∀ m : CoopMsgIdx K r, symmAlphabetCard (L_seq l) m = L_sym) ∧
          (L_sym : ℝ) ^ M_card =
            (∏ m' : CoopMsgIdx K r, (L_seq l m' : ℝ)) ^ C_fact :=
      fun l ↦ symmAlphabetCard_const hrK (L_seq l)
    let L_sym : ℕ → ℕ := fun l ↦ (hL_sym_spec l).choose
    have hL_sym_eq : ∀ l m, symmAlphabetCard (L_seq l) m = L_sym l :=
      fun l ↦ (hL_sym_spec l).choose_spec.1
    have hL_sym_pow : ∀ l,
        (L_sym l : ℝ) ^ M_card =
          (∏ m' : CoopMsgIdx K r, (L_seq l m' : ℝ)) ^ C_fact :=
      fun l ↦ (hL_sym_spec l).choose_spec.2
    have hL_sym_pos : ∀ l, 1 ≤ L_sym l := by
      intro l
      obtain ⟨m₀⟩ := Fintype.card_pos_iff.mp hM_pos
      rw [← hL_sym_eq l m₀]
      exact one_le_symmAlphabetCard (hL_seq l) m₀
    let sumR := ∑ m : CoopMsgIdx K r, R m
    let δR := (sumR - s' * Real.logb 2 (P / (2 * (K : ℝ)))) / 2
    have hδR : 0 < δR := by
      dsimp [δR, sumR]
      linarith
    have hev_rate :
        ∀ᶠ l in Filter.atTop,
          (sumR - δR) * (n_seq l : ℝ) <
            ∑ m : CoopMsgIdx K r, Real.logb 2 (L_seq l m : ℝ) := by
      let η : ℝ := δR / (2 * (M_card : ℝ))
      have hη : 0 < η := by positivity
      have hcoord : ∀ m : CoopMsgIdx K r,
          ∀ᶠ l in Filter.atTop, R m - η < Real.logb 2 (L_seq l m) / (n_seq l : ℝ) := by
        intro m
        have hlt : ((R m - η : ℝ) : EReal) <
            Filter.liminf
              (fun l ↦ ((Real.logb 2 (L_seq l m) / (n_seq l : ℝ) : ℝ) : EReal))
              Filter.atTop :=
          (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le (hlim_seq m)
        filter_upwards [Filter.eventually_lt_of_lt_liminf hlt] with l hl
        exact EReal.coe_lt_coe_iff.mp hl
      have hall :
          ∀ᶠ l in Filter.atTop,
            ∀ m ∈ (Finset.univ : Finset (CoopMsgIdx K r)),
              R m - η < Real.logb 2 (L_seq l m) / (n_seq l : ℝ) :=
        (Filter.eventually_all_finset (Finset.univ : Finset (CoopMsgIdx K r))).mpr
          fun m _ ↦ hcoord m
      filter_upwards [hall] with l hl
      have hsum_lt :
          ∑ m : CoopMsgIdx K r, (R m - η) <
            ∑ m : CoopMsgIdx K r, Real.logb 2 (L_seq l m) / (n_seq l : ℝ) := by
        refine Finset.sum_lt_sum (fun m hm ↦ (hl m hm).le) ?_
        obtain ⟨m₀⟩ := Fintype.card_pos_iff.mp hM_pos
        exact ⟨m₀, Finset.mem_univ _, hl m₀ (Finset.mem_univ _)⟩
      have hsub_ge : sumR - δR ≤ ∑ m : CoopMsgIdx K r, (R m - η) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hMne : (M_card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM_pos).ne'
        change sumR - δR ≤ sumR - (M_card : ℝ) * η
        have hme : (M_card : ℝ) * η = δR / 2 := by
          dsimp [η]
          field_simp [hMne]
        linarith
      rw [← Finset.sum_div] at hsum_lt
      exact (lt_div_iff₀ (Nat.cast_pos.mpr (hn1 l))).mp (hsub_ge.trans_lt hsum_lt)
    have hev_log_Lsym :
        ∀ᶠ l in Filter.atTop,
          (C_fact : ℝ) * (sumR - δR) / (M_card : ℝ) * (n_seq l : ℝ) <
            Real.logb 2 (L_sym l) := by
      filter_upwards [hev_rate] with l hl
      have hMposR : (0 : ℝ) < M_card := Nat.cast_pos.mpr hM_pos
      have hlog_eq :
          (M_card : ℝ) * Real.logb 2 (L_sym l) =
            (C_fact : ℝ) * ∑ m' : CoopMsgIdx K r, Real.logb 2 (L_seq l m') := by
        have h1 := congrArg (Real.logb 2) (hL_sym_pow l)
        have hprod_log :
            Real.logb 2 (∏ m' : CoopMsgIdx K r, (L_seq l m' : ℝ)) =
              ∑ m' : CoopMsgIdx K r, Real.logb 2 (L_seq l m') := by
          simp only [Real.logb]
          rw [Real.log_prod (fun m' _ ↦ (Nat.cast_pos.mpr (hL_seq l m')).ne'), Finset.sum_div]
        have hpow1 : Real.logb 2 ((L_sym l : ℝ) ^ M_card) =
            (M_card : ℝ) * Real.logb 2 (L_sym l) := by
          have h := Real.logb_pow 2 (L_sym l : ℝ) M_card
          simpa [Real.rpow_natCast] using h
        have hpow2 :
            Real.logb 2 ((∏ m' : CoopMsgIdx K r, (L_seq l m' : ℝ)) ^ C_fact) =
              (C_fact : ℝ) * Real.logb 2 (∏ m' : CoopMsgIdx K r, (L_seq l m' : ℝ)) := by
          have h := Real.logb_pow 2 (∏ m' : CoopMsgIdx K r, (L_seq l m' : ℝ)) C_fact
          simpa [Real.rpow_natCast] using h
        rw [hpow1, hpow2, hprod_log] at h1
        exact h1
      have h1 :
          (M_card : ℝ) * ((C_fact : ℝ) * (sumR - δR) / (M_card : ℝ) * (n_seq l : ℝ)) <
            (M_card : ℝ) * Real.logb 2 (L_sym l) := by
        rw [hlog_eq]
        have hMne : (M_card : ℝ) ≠ 0 := hMposR.ne'
        have heq :
            (M_card : ℝ) * ((C_fact : ℝ) * (sumR - δR) / (M_card : ℝ) * (n_seq l : ℝ)) =
              (C_fact : ℝ) * ((sumR - δR) * (n_seq l : ℝ)) := by
          field_simp [hMne]
        rw [heq]
        exact mul_lt_mul_of_pos_left hl (Nat.cast_pos.mpr (Nat.factorial_pos K))
      exact lt_of_mul_lt_mul_left h1 hMposR.le
    have hpos_slope : 0 < (C_fact : ℝ) * (sumR - δR) / (M_card : ℝ) := by
      have hsub_pos : 0 < sumR - δR := by
        dsimp [δR, sumR]
        linarith [mul_pos hs' hlogP_sub]
      have hCpos : (0 : ℝ) < C_fact := Nat.cast_pos.mpr (Nat.factorial_pos K)
      have hMposR : (0 : ℝ) < M_card := Nat.cast_pos.mpr hM_pos
      positivity
    have hlog_sym_top :
        Filter.Tendsto (fun l ↦ Real.logb 2 (L_sym l)) Filter.atTop Filter.atTop := by
      have hlin :
          Filter.Tendsto
            (fun l ↦ (C_fact : ℝ) * (sumR - δR) / (M_card : ℝ) * (n_seq l : ℝ))
            Filter.atTop Filter.atTop :=
        (tendsto_natCast_atTop_atTop.comp hn_top).const_mul_atTop hpos_slope
      exact Filter.tendsto_atTop_mono' Filter.atTop (hev_log_Lsym.mono fun _ h ↦ h.le) hlin
    let r_tgt : ℝ := s' * Real.logb 2 (P / (2 * (K : ℝ)))
    have hr_tgt_pos : 0 < r_tgt := mul_pos hs' hlogP_sub
    have hr_tgt_lt : r_tgt < sumR - δR := by
      dsimp [r_tgt, δR, sumR]
      linarith
    have hnat_log_ratio :
        ∀ᶠ l in Filter.atTop,
          (C_fact : ℝ) * r_tgt / (M_card : ℝ) * (n_seq l : ℝ) ≤
            ((Nat.log 2 (L_sym l) : ℕ) : ℝ) := by
      have hlog_gt1 : ∀ᶠ l in Filter.atTop, 1 ≤ Real.logb 2 (L_sym l) :=
        hlog_sym_top.eventually_ge_atTop 1
      have hslope_diff :
          (C_fact : ℝ) * r_tgt / (M_card : ℝ) <
            (C_fact : ℝ) * (sumR - δR) / (M_card : ℝ) := by
        have hCpos : (0 : ℝ) < C_fact := Nat.cast_pos.mpr (Nat.factorial_pos K)
        have hMposR : (0 : ℝ) < M_card := Nat.cast_pos.mpr hM_pos
        gcongr
      have hgap_top :
          Filter.Tendsto
            (fun l ↦
              ((C_fact : ℝ) * (sumR - δR) / (M_card : ℝ) -
                (C_fact : ℝ) * r_tgt / (M_card : ℝ)) * (n_seq l : ℝ))
            Filter.atTop Filter.atTop :=
        (tendsto_natCast_atTop_atTop.comp hn_top).const_mul_atTop (sub_pos.mpr hslope_diff)
      have hev_gap :
          ∀ᶠ l in Filter.atTop,
            1 ≤
              ((C_fact : ℝ) * (sumR - δR) / (M_card : ℝ) -
                (C_fact : ℝ) * r_tgt / (M_card : ℝ)) * (n_seq l : ℝ) :=
        hgap_top.eventually_ge_atTop 1
      filter_upwards [hev_log_Lsym, hev_gap, hlog_gt1] with l hl_log hl_gap _
      have h_nat_log : Real.logb 2 (L_sym l) - 1 < (Nat.log 2 (L_sym l) : ℝ) := by
        have hlt : L_sym l < 2 ^ (Nat.log 2 (L_sym l) + 1) :=
          Nat.lt_pow_succ_log_self (by norm_num) (L_sym l)
        have hltR : (L_sym l : ℝ) < (2 : ℝ) ^ (Nat.log 2 (L_sym l) + 1 : ℕ) := by
          exact_mod_cast hlt
        have hlog_lt :
            Real.logb 2 (L_sym l) < ((Nat.log 2 (L_sym l) + 1 : ℕ) : ℝ) := by
          rw [← Real.rpow_logb (b := 2) (by norm_num) (by norm_num)
              (Nat.cast_pos.mpr (hL_sym_pos l)),
            ← Real.rpow_natCast] at hltR
          exact (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hltR
        push_cast at hlog_lt
        linarith
      linarith
    have h_pick_step : ∀ N : ℕ,
        ∃ l : ℕ,
          N < Nat.log 2 (L_sym l) ∧
          1 ≤ Nat.log 2 (L_sym l) ∧
          (C_fact : ℝ) * r_tgt / (M_card : ℝ) * (n_seq l : ℝ) ≤
            ((Nat.log 2 (L_sym l) : ℕ) : ℝ) ∧
          (C_fact : ℝ) * (code_seq l).errorProb (hL_seq l) μ <
            1 / ((N : ℝ) + 2) := by
      intro N
      have hev_N : ∀ᶠ l in Filter.atTop, (N : ℝ) + 1 < Real.logb 2 (L_sym l) :=
        hlog_sym_top.eventually_gt_atTop ((N : ℝ) + 1)
      have hev_err :
          ∀ᶠ l in Filter.atTop,
            (C_fact : ℝ) * (code_seq l).errorProb (hL_seq l) μ < 1 / ((N : ℝ) + 2) := by
        have hmul :
            Filter.Tendsto
              (fun l ↦ (C_fact : ℝ) * (code_seq l).errorProb (hL_seq l) μ)
              Filter.atTop (nhds 0) := by
          simpa using tendsto_const_nhds.mul herr_seq
        exact hmul.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / ((N : ℝ) + 2)))
      obtain ⟨l, hl1, hl2, hl3⟩ := (hev_N.and (hnat_log_ratio.and hev_err)).exists
      have hlog_gt : N < Nat.log 2 (L_sym l) := by
        have h_pow : (2 : ℝ) ^ ((N : ℝ) + 1) < (L_sym l : ℝ) := by
          rw [← Real.rpow_logb (b := 2) (by norm_num) (by norm_num)
            (Nat.cast_pos.mpr (hL_sym_pos l))]
          exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hl1
        have h_powN : 2 ^ (N + 1) ≤ L_sym l := by
          have h1 : (2 : ℝ) ^ (N + 1 : ℕ) < (L_sym l : ℝ) := by
            rw [← Real.rpow_natCast]
            push_cast
            exact h_pow
          exact Nat.le_of_lt (by exact_mod_cast h1)
        have h2 : N + 1 ≤ Nat.log 2 (L_sym l) :=
          (Nat.le_log_iff_pow_le (by norm_num) (Nat.ne_of_gt (hL_sym_pos l))).mpr h_powN
        omega
      exact ⟨l, hlog_gt, by omega, hl2, hl3⟩
    let pickSeq : ℕ → ℕ :=
      Nat.rec (h_pick_step 0).choose fun _ prev ↦ (h_pick_step (Nat.log 2 (L_sym prev))).choose
    let φ : ℕ → ℕ := fun k ↦ Nat.log 2 (L_sym (pickSeq k))
    have hφ_mono : StrictMono φ := by
      refine strictMono_nat_of_lt_succ fun k ↦ ?_
      exact (h_pick_step (Nat.log 2 (L_sym (pickSeq k)))).choose_spec.1
    have hφ1 : ∀ k, 1 ≤ φ k := by
      intro k
      cases k with
      | zero => exact (h_pick_step 0).choose_spec.2.1
      | succ k => exact (h_pick_step (Nat.log 2 (L_sym (pickSeq k)))).choose_spec.2.1
    have hφ_bound : ∀ k,
        (C_fact : ℝ) * r_tgt / (M_card : ℝ) * (n_seq (pickSeq k) : ℝ) ≤ (φ k : ℝ) := by
      intro k
      cases k with
      | zero => exact (h_pick_step 0).choose_spec.2.2.1
      | succ k => exact (h_pick_step (Nat.log 2 (L_sym (pickSeq k)))).choose_spec.2.2.1
    have hφ_err : ∀ k,
        (C_fact : ℝ) * (code_seq (pickSeq k)).errorProb (hL_seq (pickSeq k)) μ <
          1 / ((k : ℝ) + 2) := by
      intro k
      cases k with
      | zero =>
          dsimp [pickSeq]
          simpa using (h_pick_step 0).choose_spec.2.2.2
      | succ k =>
          have hk_le : k + 1 ≤ φ k := by
            have hstep : ∀ j, j + 1 ≤ φ j := by
              intro j
              induction j with
              | zero => exact hφ1 0
              | succ j ih =>
                  exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hφ_mono (Nat.lt_succ_self j)))
            exact hstep k
          have hinv_le : (1 : ℝ) / ((φ k : ℝ) + 2) ≤ 1 / (((k + 1 : ℕ) : ℝ) + 2) := by
            have hleR : (((k + 1 : ℕ) : ℝ) + 2) ≤ (φ k : ℝ) + 2 := by
              have : ((k + 1 : ℕ) : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr hk_le
              linarith
            exact one_div_le_one_div_of_le (by positivity) hleR
          exact ((h_pick_step (Nat.log 2 (L_sym (pickSeq k)))).choose_spec.2.2.2).trans_le
            hinv_le
    let εk : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    have hsh : ∀ k : ℕ,
        ∃ c_sh :
            MapReduceShuffleCode K (Nat.choose K r * 1) (φ k) (C_fact * n_seq (pickSeq k))
              (combinatorialFileAssignment K r 1),
          c_sh.SatisfiesPower μ P ∧ c_sh.errorProb μ ≤ 2 * εk k := by
      intro k
      let l := pickSeq k
      have hL2 : 2 ^ (φ k) ≤ L_sym l :=
        Nat.pow_log_le_self 2 (Nat.ne_of_gt (hL_sym_pos l))
      have hsym := symmCoopBlockCode_satisfiesPower_and_errorProb (hn1 l) (hL_seq l)
        (code_seq l) (hPow_seq l)
      let c_sym := symmCoopBlockCode (code_seq l)
      have herr_sym : c_sym.errorProb (one_le_symmAlphabetCard (hL_seq l)) μ < εk k :=
        hsym.2.trans_lt (hφ_err k)
      have hLA : ∀ m : CoopMsgIdx K r, 2 ^ (φ k) ≤ symmAlphabetCard (L_seq l) m := fun m ↦ by
        rw [hL_sym_eq l m]
        exact hL2
      have h1_eq :
          (fun m ↦ le_trans (Nat.one_le_pow (φ k) 2 (by norm_num)) (hLA m)) =
            one_le_symmAlphabetCard (hL_seq l) :=
        funext fun _ ↦ rfl
      have hP_sub_pos : 0 < P / (2 * (K : ℝ)) := div_pos (by linarith) (by positivity)
      have hεk_pos : 0 < εk k := by dsimp [εk]; positivity
      have hsh0 := exists_shiftedShuffleCode_of_coopBlockCode (A := φ k) hK1 hLA c_sym
        hP_sub_pos (by simpa [h1_eq] using hsym.1) hεk_pos
        (by simpa [h1_eq] using herr_sym)
      rcases hsh0 with ⟨c_sh, hPow_sh, hErr_sh⟩
      have hP_eq : 2 * (K : ℝ) * (P / (2 * (K : ℝ))) = P := by
        have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
        field_simp [hKpos.ne']
      rw [hP_eq] at hPow_sh
      exact ⟨c_sh, hPow_sh, hErr_sh⟩
    refine ⟨φ, fun k ↦ C_fact * n_seq (pickSeq k), fun k ↦ (hsh k).choose,
      hφ_mono, hφ1, fun k ↦ (hsh k).choose_spec.1, ?_, fun _ _ _ _ k ↦ ?_⟩
    · have hten_eps : Filter.Tendsto (fun k : ℕ ↦ 2 * εk k) Filter.atTop (nhds 0) := by
        have hden : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) Filter.atTop Filter.atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        have h1 : Filter.Tendsto εk Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hden
        simpa using tendsto_const_nhds.mul h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hten_eps ?_ ?_
      · filter_upwards with k
        rw [MapReduceShuffleCode.errorProb_def]
        exact measureReal_nonneg
      · filter_upwards with k
        exact (hsh k).choose_spec.2
    · have hφpos : (0 : ℝ) < φ k := Nat.cast_pos.mpr (hφ1 k)
      have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
      have hch_pos : (0 : ℝ) < ((Nat.choose K r * 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.choose_pos hrK.le) Nat.one_pos
      have hlogP_pos : 0 < Real.logb 2 P := Real.logb_pos (by norm_num) hP1
      have hrat :
          (C_fact : ℝ) * (n_seq (pickSeq k) : ℝ) / (φ k : ℝ) ≤
            (M_card : ℝ) / r_tgt := by
        rw [div_le_div_iff₀ hφpos hr_tgt_pos]
        have hb := hφ_bound k
        have hMne : (M_card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM_pos).ne'
        have h1 := mul_le_mul_of_nonneg_left hb (Nat.cast_pos.mpr hM_pos).le
        have heq :
            (M_card : ℝ) * ((C_fact : ℝ) * r_tgt / (M_card : ℝ) * (n_seq (pickSeq k) : ℝ)) =
              (C_fact : ℝ) * (n_seq (pickSeq k) : ℝ) * r_tgt := by
          field_simp [hMne]
        linarith
      have hstep1 :
          (((C_fact * n_seq (pickSeq k) : ℕ) : ℝ) /
              ((φ k : ℝ) * (K : ℝ) * ((Nat.choose K r * 1 : ℕ) : ℝ))) *
            Real.logb 2 P ≤
          ((M_card : ℝ) / ((K : ℝ) * ((Nat.choose K r * 1 : ℕ) : ℝ) * r_tgt)) *
            Real.logb 2 P := by
        push_cast
        have hlhs :
            ((C_fact : ℝ) * (n_seq (pickSeq k) : ℝ) /
                ((φ k : ℝ) * (K : ℝ) * ((Nat.choose K r : ℕ) : ℝ))) =
              ((C_fact : ℝ) * (n_seq (pickSeq k) : ℝ) / (φ k : ℝ)) /
                ((K : ℝ) * ((Nat.choose K r : ℕ) : ℝ)) := by
          ring
        have hrhs :
            (M_card : ℝ) / ((K : ℝ) * ((Nat.choose K r : ℕ) * 1 : ℝ) * r_tgt) =
              ((M_card : ℝ) / r_tgt) / ((K : ℝ) * ((Nat.choose K r : ℕ) : ℝ)) := by
          ring
        rw [mul_one] at *
        rw [hlhs, hrhs]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hrat (by positivity)) hlogP_pos.le
      refine hstep1.trans_eq ?_
      rw [hM_eq]
      dsimp [r_tgt]
      have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
      have hchne : ((Nat.choose K r * 1 : ℕ) : ℝ) ≠ 0 := hch_pos.ne'
      have hsne : s' ≠ 0 := hs'.ne'
      have hlog_sub_ne : Real.logb 2 (P / (2 * (K : ℝ))) ≠ 0 := hlogP_sub.ne'
      field_simp [hKne, hchne, hsne, hlog_sub_ne]
  · let q : ℕ := max 1 (Nat.ceil (P₀ / P))
    have hq1 : 1 ≤ q := le_max_left 1 _
    have hP₀_le : P₀ ≤ (q : ℝ) * P := by
      have hPpos : 0 < P := by linarith
      have hceil : P₀ / P ≤ (Nat.ceil (P₀ / P) : ℝ) := Nat.le_ceil _
      have hq_ge : (Nat.ceil (P₀ / P) : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_max_right 1 _
      exact (div_le_iff₀ hPpos).mp (hceil.trans hq_ge)
    let c_pad :
        ∀ k : ℕ, MapReduceShuffleCode K (Nat.choose K r * 1) (k + 1) (q * n₀ (k + 1))
          (combinatorialFileAssignment K r 1) := fun k ↦
      { enc := fun u loc H t ↦
          if ht : t.1 < n₀ (k + 1) then
            (c₀ (k + 1)).enc u loc (fun s ↦ H ⟨s.1, lt_of_lt_of_le s.2
              (Nat.le_mul_of_pos_left _ hq1)⟩) ⟨t.1, ht⟩
          else 0
        measurable_enc := fun u _ ↦ by
          refine Measurable.of_eval fun t ↦ ?_
          split_ifs with ht
          · exact ((measurable_pi_apply ⟨t.1, ht⟩).comp
              ((c₀ (k + 1)).measurable_enc u _)).comp
              (Measurable.of_eval fun s : Fin (n₀ (k + 1)) ↦
                measurable_pi_apply (⟨s.1, lt_of_lt_of_le s.2
                  (Nat.le_mul_of_pos_left _ hq1)⟩ : Fin (q * n₀ (k + 1))))
          · exact measurable_const
        dec := fun u p hp loc Y H ↦
          (c₀ (k + 1)).dec u p hp loc
            (fun s ↦ Y ⟨s.1, lt_of_lt_of_le s.2 (Nat.le_mul_of_pos_left _ hq1)⟩)
            (fun s ↦ H ⟨s.1, lt_of_lt_of_le s.2 (Nat.le_mul_of_pos_left _ hq1)⟩)
        measurable_dec := fun u p hp loc ↦ by
          let ι : Fin (n₀ (k + 1)) ↪ Fin (q * n₀ (k + 1)) :=
            ⟨fun s ↦ ⟨s.1, lt_of_lt_of_le s.2 (Nat.le_mul_of_pos_left _ hq1)⟩,
              fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
          have hm : Measurable (fun pair : (Fin (q * n₀ (k + 1)) → ℂ) ×
                ChannelRealization K (q * n₀ (k + 1)) ↦
              ((fun s ↦ pair.1 (ι s)), (fun s ↦ pair.2 (ι s)))) :=
            (Measurable.of_eval fun s ↦
                (measurable_pi_apply (ι s)).comp measurable_fst).prodMk
              (Measurable.of_eval fun s ↦
                (measurable_pi_apply (ι s)).comp measurable_snd)
          exact ((c₀ (k + 1)).measurable_dec u p hp loc).comp hm }
    have hpad_prop : ∀ k : ℕ,
        (c_pad k).SatisfiesPower μ P ∧ (c_pad k).errorProb μ = (c₀ (k + 1)).errorProb μ := by
      intro k
      let n := n₀ (k + 1)
      let ι : Fin n ↪ Fin (q * n) :=
        ⟨fun s ↦ ⟨s.1, lt_of_lt_of_le s.2 (Nat.le_mul_of_pos_left _ hq1)⟩,
          fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
      let projH : ChannelRealization K (q * n) → ChannelRealization K n := fun H s ↦ H (ι s)
      let projZ : (Fin (q * n) → Fin K → ℂ) → (Fin n → Fin K → ℂ) := fun Z s ↦ Z (ι s)
      let mapΦ :
          ((Fin K → Fin (Nat.choose K r * 1) → Fin (k + 1) → Bool) ×
            ChannelRealization K (q * n) × (Fin (q * n) → Fin K → ℂ)) →
          ((Fin K → Fin (Nat.choose K r * 1) → Fin (k + 1) → Bool) ×
            ChannelRealization K n × (Fin n → Fin K → ℂ)) :=
        Prod.map id (Prod.map projH projZ)
      let _ : IsProbabilityMeasure (channelFadingMeasure K n μ) :=
        isProbabilityMeasure_channelFadingMeasure K n
      let _ : IsProbabilityMeasure (channelFadingMeasure K (q * n) μ) :=
        isProbabilityMeasure_channelFadingMeasure K (q * n)
      let _ : IsProbabilityMeasure
          (shuffleSampleMeasure K (Nat.choose K r * 1) (k + 1) n μ) :=
        isProbabilityMeasure_shuffleSampleMeasure K (Nat.choose K r * 1) (k + 1) n
      let _ : IsProbabilityMeasure
          (shuffleSampleMeasure K (Nat.choose K r * 1) (k + 1) (q * n) μ) :=
        isProbabilityMeasure_shuffleSampleMeasure K (Nat.choose K r * 1) (k + 1) (q * n)
      have hprojH_m : Measurable projH := Measurable.of_eval fun s ↦ measurable_pi_apply (ι s)
      have hprojZ_m : Measurable projZ := Measurable.of_eval fun s ↦ measurable_pi_apply (ι s)
      have hmap_m : Measurable mapΦ := measurable_id.prodMap (hprojH_m.prodMap hprojZ_m)
      have hmap_eq :
          (shuffleSampleMeasure K (Nat.choose K r * 1) (k + 1) (q * n) μ).map mapΦ =
            shuffleSampleMeasure K (Nat.choose K r * 1) (k + 1) n μ := by
        rw [shuffleSampleMeasure_def, shuffleSampleMeasure_def,
          ← Measure.map_prod_map _ _ measurable_id (hprojH_m.prodMap hprojZ_m),
          ← Measure.map_prod_map _ _ hprojH_m hprojZ_m, Measure.map_id,
          channelFadingMeasure_map_emb ι, channelNoiseMeasure_map_emb ι]
      have hPow_base := ((c₀ (k + 1)).satisfiesPower_iff μ P₀).mp
        (hPow₀ (k + 1) (Nat.succ_pos k))
      have htx_eq : ∀ ω u (t : Fin (q * n)),
          (c_pad k).txSignal ω u t =
            if ht : t.1 < n then (c₀ (k + 1)).txSignal (mapΦ ω) u ⟨t.1, ht⟩ else 0 := by
        intro ω u t
        rw [MapReduceShuffleCode.txSignal_apply]
        dsimp only [c_pad]
        split_ifs with ht
        · rw [MapReduceShuffleCode.txSignal_apply]
          rfl
        · rfl
      constructor
      · rw [MapReduceShuffleCode.satisfiesPower_iff]
        refine ⟨by linarith, fun u t ↦ ?_, fun u ↦ ?_⟩
        · simp_rw [htx_eq]
          split_ifs with ht
          · have hcomp :
                (fun ω ↦ ‖(c₀ (k + 1)).txSignal (mapΦ ω) u ⟨t.1, ht⟩‖ ^ 2) =
                  (fun ω' ↦ ‖(c₀ (k + 1)).txSignal ω' u ⟨t.1, ht⟩‖ ^ 2) ∘ mapΦ := rfl
            rw [hcomp]
            have hi := hPow_base.2.1 u ⟨t.1, ht⟩
            rw [← hmap_eq] at hi
            exact (integrable_map_measure hi.aestronglyMeasurable
              hmap_m.aemeasurable).mp hi
          · simp
        · have hsum_eq :
              (∑ t : Fin (q * n), ∫ ω, ‖(c_pad k).txSignal ω u t‖ ^ 2
                  ∂shuffleSampleMeasure K (Nat.choose K r * 1) (k + 1) (q * n) μ) =
                ∑ s : Fin n, ∫ ω', ‖(c₀ (k + 1)).txSignal ω' u s‖ ^ 2
                  ∂shuffleSampleMeasure K (Nat.choose K r * 1) (k + 1) n μ := by
            have hterm : ∀ t : Fin (q * n),
                (∫ ω, ‖(c_pad k).txSignal ω u t‖ ^ 2
                    ∂shuffleSampleMeasure K (Nat.choose K r * 1) (k + 1) (q * n) μ) =
                  if ht : t.1 < n then
                    ∫ ω', ‖(c₀ (k + 1)).txSignal ω' u ⟨t.1, ht⟩‖ ^ 2
                      ∂shuffleSampleMeasure K (Nat.choose K r * 1) (k + 1) n μ
                  else 0 := by
              intro t
              simp_rw [htx_eq]
              split_ifs with ht
              · have hi := hPow_base.2.1 u ⟨t.1, ht⟩
                rw [← hmap_eq] at hi ⊢
                exact (integral_map hmap_m.aemeasurable hi.aestronglyMeasurable).symm
              · simp
            simp_rw [hterm]
            let g : Fin (q * n) → ℝ := fun t ↦
              if ht : t.1 < n then
                ∫ ω', ‖(c₀ (k + 1)).txSignal ω' u ⟨t.1, ht⟩‖ ^ 2
                  ∂shuffleSampleMeasure K (Nat.choose K r * 1) (k + 1) n μ
              else 0
            change (∑ t : Fin (q * n), g t) = _
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.image ι Finset.univ))]
            · rw [Finset.sum_image (fun a _ b _ h ↦ ι.injective h)]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              dsimp [g, ι]
              split_ifs with hs
              · rfl
              · exact False.elim (hs s.2)
            · intro t _ ht
              dsimp [g]
              split_ifs with hlt
              · exact False.elim (ht (Finset.mem_image.mpr ⟨⟨t.1, hlt⟩, Finset.mem_univ _, rfl⟩))
              · rfl
          rw [hsum_eq]
          calc
            ∑ s : Fin n, ∫ ω', ‖(c₀ (k + 1)).txSignal ω' u s‖ ^ 2
                ∂shuffleSampleMeasure K (Nat.choose K r * 1) (k + 1) n μ
                ≤ (n : ℝ) * P₀ := hPow_base.2.2 u
            _ ≤ (n : ℝ) * ((q : ℝ) * P) :=
                mul_le_mul_of_nonneg_left hP₀_le (Nat.cast_nonneg n)
            _ = ((q * n : ℕ) : ℝ) * P := by push_cast; ring
      · rw [MapReduceShuffleCode.errorProb_def, MapReduceShuffleCode.errorProb_def, ← hmap_eq]
        let E : Set ((Fin K → Fin (Nat.choose K r * 1) → Fin (k + 1) → Bool) ×
              ChannelRealization K n × (Fin n → Fin K → ℂ)) :=
          {ω' | ∃ (u : Fin K) (p : Fin (Nat.choose K r * 1))
            (hp : p ∉ combinatorialFileAssignment K r 1 u),
            (c₀ (k + 1)).dec u p hp (localIvas (combinatorialFileAssignment K r 1) ω'.1 u)
              ((c₀ (k + 1)).rxSignal ω' u) ω'.2.1 ≠ ω'.1 u p}
        have hE_meas : MeasurableSet E := by
          have heq :
              E = ⋃ (v : Fin K → Fin (Nat.choose K r * 1) → Fin (k + 1) → Bool)
                  (u : Fin K) (p : Fin (Nat.choose K r * 1))
                  (hp : p ∉ combinatorialFileAssignment K r 1 u),
                ({v} : Set _) ×ˢ
                  {q0 : ChannelRealization K n × (Fin n → Fin K → ℂ) |
                    (c₀ (k + 1)).dec u p hp (localIvas (combinatorialFileAssignment K r 1) v u)
                      ((c₀ (k + 1)).rxSignal (v, q0) u) q0.1 ≠ v u p} := by
            ext ⟨v0, q0⟩
            simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod,
              Set.mem_singleton_iff]
            constructor
            · rintro ⟨u, p, hp, hne⟩; exact ⟨v0, u, p, hp, rfl, hne⟩
            · rintro ⟨v, u, p, hp, rfl, hne⟩; exact ⟨u, p, hp, hne⟩
          rw [heq]
          refine MeasurableSet.iUnion fun v ↦ MeasurableSet.iUnion fun u ↦
            MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun hp ↦ ?_
          refine (measurableSet_singleton v).prod ?_
          have hrx_m : Measurable (fun q0 : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
              (c₀ (k + 1)).rxSignal (v, q0) u) := by
            have hsum :
                (fun q0 : ChannelRealization K n × (Fin n → Fin K → ℂ) ↦
                    (c₀ (k + 1)).rxSignal (v, q0) u) =
                  fun q0 s ↦
                    (∑ k' : {k' : Fin K // k' ≠ u},
                      q0.1 s ⟨(u, k'.1), k'.2.symm⟩ *
                        (c₀ (k + 1)).enc k'.1
                          (localIvas (combinatorialFileAssignment K r 1) v k'.1) q0.1 s) +
                      q0.2 s u := by
              ext q0 s
              simp [MapReduceShuffleCode.rxSignal_apply, channelOutput_apply,
                MapReduceShuffleCode.txSignal_apply]
            rw [hsum]
            refine Measurable.add (Measurable.of_eval fun s ↦ Finset.measurable_sum _
              fun k' _ ↦ Measurable.mul ?_ ?_) (by fun_prop)
            · fun_prop
            · exact ((measurable_pi_apply s).comp
                ((c₀ (k + 1)).measurable_enc k'.1 _)).comp measurable_fst
          exact (((c₀ (k + 1)).measurable_dec u p hp _).comp (hrx_m.prodMk measurable_fst))
            (measurableSet_singleton (v u p)).compl
        rw [Measure.real, Measure.real, Measure.map_apply hmap_m hE_meas]
        congr 2
        ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, E]
        have hrx : ∀ (u : Fin K) (s : Fin n),
            (c_pad k).rxSignal ω u (ι s) = (c₀ (k + 1)).rxSignal (mapΦ ω) u s := by
          intro u s
          simp only [MapReduceShuffleCode.rxSignal_apply, channelOutput_apply, htx_eq]
          congr 1
          refine Finset.sum_congr rfl fun k' _ ↦ ?_
          have hlt : (ι s).1 < n := s.2
          simp only [hlt, ↓reduceDIte]
          have hfin : (⟨(ι s).1, hlt⟩ : Fin n) = s := Fin.ext rfl
          rw [hfin]
          rfl
        refine exists_congr fun u ↦ exists_congr fun p ↦ exists_congr fun hp ↦ ?_
        have hrx_eq :
            (fun s ↦ (c_pad k).rxSignal ω u (ι s)) =
              (c₀ (k + 1)).rxSignal (mapΦ ω) u :=
          funext fun s ↦ hrx u s
        have hdec_eq :
            (c_pad k).dec u p hp (localIvas (combinatorialFileAssignment K r 1) ω.1 u)
                ((c_pad k).rxSignal ω u) ω.2.1 =
              (c₀ (k + 1)).dec u p hp
                (localIvas (combinatorialFileAssignment K r 1) (mapΦ ω).1 u)
                ((c₀ (k + 1)).rxSignal (mapΦ ω) u) (mapΦ ω).2.1 := by
          dsimp only [c_pad]
          exact congrArg (fun Y ↦ (c₀ (k + 1)).dec u p hp
            (localIvas (combinatorialFileAssignment K r 1) ω.1 u) Y (projH ω.2.1)) hrx_eq
        rw [hdec_eq]
        rfl
    refine ⟨fun k ↦ k + 1, fun k ↦ q * n₀ (k + 1), c_pad,
      fun a b h ↦ Nat.add_lt_add_right h 1, fun k ↦ Nat.succ_pos k,
      fun k ↦ (hpad_prop k).1, ?_, fun hP2K R hR hR_gt _ ↦ ?_⟩
    · have herr_eq : (fun k ↦ (c_pad k).errorProb μ) = fun k ↦ (c₀ (k + 1)).errorProb μ :=
        funext fun k ↦ (hpad_prop k).2
      rw [herr_eq]
      exact herr₀.comp (Filter.tendsto_add_atTop_nat 1)
    · exact False.elim (hhigh ⟨hP2K, R, hR, hR_gt⟩)

private def castBitLengthShuffleCode {K M A₁ A₂ n₁ n₂ : ℕ} {assign : FileAssignment K M}
    (hA : A₁ = A₂) (hn : n₁ = n₂) (c : MapReduceShuffleCode K M A₁ n₁ assign) :
    MapReduceShuffleCode K M A₂ n₂ assign where
  enc k loc H t := c.enc k (fun q p i ↦ loc q p (Fin.cast hA i)) (fun s ↦ H (Fin.cast hn s))
    (Fin.cast hn.symm t)
  measurable_enc k loc := by
    refine Measurable.of_eval fun t ↦ ?_
    exact ((measurable_pi_apply (Fin.cast hn.symm t)).comp (c.measurable_enc k _)).comp
      (Measurable.of_eval fun s ↦ measurable_pi_apply (Fin.cast hn s))
  dec k p hp loc Y H i :=
    c.dec k p hp (fun q p' j ↦ loc q p' (Fin.cast hA j))
      (fun s ↦ Y (Fin.cast hn s)) (fun s ↦ H (Fin.cast hn s)) (Fin.cast hA.symm i)
  measurable_dec k p hp loc := by
    refine Measurable.of_eval fun i ↦ ?_
    have hmY : Measurable (fun q : (Fin n₂ → ℂ) × ChannelRealization K n₂ ↦
        ((fun s ↦ q.1 (Fin.cast hn s)), (fun s ↦ q.2 (Fin.cast hn s)))) :=
      (Measurable.of_eval fun s ↦
        (measurable_pi_apply (Fin.cast hn s)).comp measurable_fst).prodMk
        (Measurable.of_eval fun s ↦ (measurable_pi_apply (Fin.cast hn s)).comp measurable_snd)
    have hcomp :
        (fun q : (Fin n₂ → ℂ) × ChannelRealization K n₂ ↦
          c.dec k p hp (fun q' p' j ↦ loc q' p' (Fin.cast hA j))
            (fun s ↦ q.1 (Fin.cast hn s)) (fun s ↦ q.2 (Fin.cast hn s))
            (Fin.cast hA.symm i)) =
          (fun w : Fin A₁ → Bool ↦ w (Fin.cast hA.symm i)) ∘
            Function.uncurry (c.dec k p hp _) ∘
            (fun q : (Fin n₂ → ℂ) × ChannelRealization K n₂ ↦
              ((fun s ↦ q.1 (Fin.cast hn s)), (fun s ↦ q.2 (Fin.cast hn s)))) := rfl
    change Measurable
      (fun q : (Fin n₂ → ℂ) × ChannelRealization K n₂ ↦
        c.dec k p hp (fun q' p' j ↦ loc q' p' (Fin.cast hA j))
          (fun s ↦ q.1 (Fin.cast hn s)) (fun s ↦ q.2 (Fin.cast hn s))
          (Fin.cast hA.symm i))
    rw [hcomp]
    exact Measurable.of_discrete.comp ((c.measurable_dec k p hp _).comp hmY)

private lemma castBitLengthShuffleCode_props {K M A₁ A₂ n₁ n₂ : ℕ} {assign : FileAssignment K M}
    (hA : A₁ = A₂) (hn : n₁ = n₂) (c : MapReduceShuffleCode K M A₁ n₁ assign) {μ : Measure ℝ}
    {P : ℝ} :
    ((castBitLengthShuffleCode hA hn c).SatisfiesPower μ P ↔ c.SatisfiesPower μ P) ∧
      (castBitLengthShuffleCode hA hn c).errorProb μ = c.errorProb μ := by
  subst hA hn
  exact ⟨Iff.rfl, rfl⟩

private def trivialZeroShuffleCode {K M A : ℕ} (assign : FileAssignment K M) :
    MapReduceShuffleCode K M A 0 assign where
  enc _ _ _ t := Fin.elim0 t
  measurable_enc _ _ := measurable_const
  dec _ _ _ _ _ _ _ := false
  measurable_dec _ _ _ _ := measurable_const

private lemma trivialZeroShuffleCode_satisfiesPower {K M A : ℕ} (assign : FileAssignment K M)
    (μ : Measure ℝ) {P : ℝ} (hP : 0 ≤ P) :
    (trivialZeroShuffleCode (K := K) (M := M) (A := A) assign).SatisfiesPower μ P := by
  rw [MapReduceShuffleCode.satisfiesPower_iff]
  refine ⟨hP, fun _ t ↦ Fin.elim0 t, fun _ ↦ by simp⟩

private noncomputable def combSubseqData {K r H_max : ℕ} (hK1 : 1 ≤ K) (hrK : r < K)
    {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ) {s' : ℝ} (hs' : 0 < s')
    (P₀ : ℝ) (n₀ : ℕ → ℕ)
    (c₀ : ∀ A : ℕ, MapReduceShuffleCode K (Nat.choose K r * 1) A (n₀ A)
      (combinatorialFileAssignment K r 1))
    (hPow₀ : ∀ A ≥ 1, (c₀ A).SatisfiesPower μ P₀)
    (herr₀ : Filter.Tendsto (fun A ↦ (c₀ A).errorProb μ) Filter.atTop (nhds 0))
    (P : ℝ) (hP : 1 < P) :
    Σ' (φ : ℕ → ℕ) (n_fn : ℕ → ℕ)
      (c_fn : ∀ k : ℕ, MapReduceShuffleCode K (Nat.choose K r * 1) (φ k) (n_fn k)
        (combinatorialFileAssignment K r 1)),
      StrictMono φ ∧
      (∀ k, 1 ≤ φ k) ∧
      (∀ k, (c_fn k).SatisfiesPower μ P) ∧
      Filter.Tendsto (fun k ↦ (c_fn k).errorProb μ) Filter.atTop (nhds 0) ∧
      (2 * (K : ℝ) < P →
        ∀ R : CoopMsgIdx K r → ℝ,
          IsAchievableCoopRateTuple K r μ (P / (2 * (K : ℝ))) R →
          s' * Real.logb 2 (P / (2 * (K : ℝ))) < ∑ m, R m →
          ∀ k : ℕ,
            ((n_fn k : ℝ) / ((φ k : ℝ) * (K : ℝ) * ((Nat.choose K r * 1 : ℕ) : ℝ))) *
              Real.logb 2 P ≤
            (1 - (r : ℝ) / (K : ℝ)) / s' *
              (Real.logb 2 P / Real.logb 2 (P / (2 * (K : ℝ))))) :=
  let hex := exists_comb_subseq_codes_of_lt_sdof hK1 hrK hμ hs' hP P₀ n₀ c₀ hPow₀ herr₀
  let φ := hex.choose
  let h1 := hex.choose_spec
  let n_fn := h1.choose
  let h2 := h1.choose_spec
  ⟨φ, n_fn, Classical.choose h2, (Classical.choose_spec h2).1, (Classical.choose_spec h2).2.1,
    (Classical.choose_spec h2).2.2.1, (Classical.choose_spec h2).2.2.2.1,
    (Classical.choose_spec h2).2.2.2.2⟩

/-- **Lemma 1, achievability direction**: under $1 \le \mathsf{r} < \mathsf{K}$,
for every positive $s \le \mathrm{SDoF}(\mathsf{r})$, the combinatorial NDT is achievable and
satisfies $\Delta(\mathsf{r}) \le (1 - \mathsf{r}/\mathsf{K}) / s$. -/
theorem combinatorialNDT_le_div_of_le_sdof {K r H_max : ℕ} (hr1 : 1 ≤ r) (hrK : r < K)
    {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ) {s : ℝ} (hs : 0 < s)
    (hs_le : s ≤ sdof K r μ) :
    {Δ | IsAchievableCombinatorialNDT K r μ Δ}.Nonempty ∧
      combinatorialNDT K r μ ≤ (1 - (r : ℝ) / (K : ℝ)) / s := by
  classical
  let _ : IsProbabilityMeasure μ := hμ.isProb
  have hK1 : 1 ≤ K := (lt_of_le_of_lt hr1 hrK).le
  have hsdof_pos : 0 < sdof K r μ := lt_of_lt_of_le hs hs_le
  obtain ⟨P₀, n₀, c₀, _, hPow₀, herr₀⟩ :=
    exists_baseline_comb_shuffle_of_pos_sdof hK1 hrK hsdof_pos
  have hC :
      ∀ s' : ℝ, 0 < s' → s' < s →
        IsAchievableCombinatorialNDT K r μ ((1 - (r : ℝ) / (K : ℝ)) / s') := by
    intro s' hs' hs'_lt
    have hs'_sdof : s' < sdof K r μ := lt_of_lt_of_le hs'_lt hs_le
    let data : ∀ (P : ℝ), 1 < P → _ := fun P hP ↦
      combSubseqData hK1 hrK hμ hs' P₀ n₀ c₀ hPow₀ herr₀ P hP
    let n : ℝ → ℕ → ℕ := fun P A ↦
      if hP : 1 < P then
        let d := data P hP
        let k := Nat.find (⟨A, d.2.2.2.1.id_le A⟩ : ∃ k, A ≤ d.1 k)
        if ∃ j : ℕ, d.1 j = A then d.2.1 k else 2 * K * d.2.1 k
      else 0
    have hpack : ∀ (P : ℝ) (A : ℕ),
        {c : MapReduceShuffleCode K (Nat.choose K r * 1) A (n P A)
            (combinatorialFileAssignment K r 1) //
          ∀ hP : 1 < P,
            let d := data P hP
            let k := Nat.find (⟨A, d.2.2.2.1.id_le A⟩ : ∃ k, A ≤ d.1 k)
            c.SatisfiesPower μ P ∧
            (∀ _ : ∃ j, d.1 j = A, c.errorProb μ = (d.2.2.1 k).errorProb μ) ∧
            (∀ _ : ¬ ∃ j, d.1 j = A,
              c.errorProb μ ≤ 2 * ((d.2.2.1 k).errorProb μ + 1 / ((A : ℝ) + 1)))} := fun P A ↦
      if hP : 1 < P then
        let d := data P hP
        let φ := d.1
        let n_fn := d.2.1
        let c_fn := d.2.2.1
        let hφ_mono := d.2.2.2.1
        let hPow_fn := d.2.2.2.2.2.1
        let k := Nat.find (⟨A, hφ_mono.id_le A⟩ : ∃ k, A ≤ φ k)
        have hk_le : A ≤ φ k := Nat.find_spec (⟨A, hφ_mono.id_le A⟩ : ∃ k, A ≤ φ k)
        if hEx : ∃ j : ℕ, φ j = A then
          have hk_eq : φ k = A := by
            obtain ⟨j, hj⟩ := hEx
            have hkj : k ≤ j := Nat.find_min' _ hj.ge
            exact le_antisymm (hj ▸ hφ_mono.monotone hkj) hk_le
          have hn_eq : n_fn k = n P A := by
            change n_fn k = if hP' : 1 < P then
              let d' := data P hP'
              let k' := Nat.find (⟨A, d'.2.2.2.1.id_le A⟩ : ∃ k, A ≤ d'.1 k)
              if ∃ j : ℕ, d'.1 j = A then d'.2.1 k' else 2 * K * d'.2.1 k'
            else 0
            simp only [hP, ↓reduceDIte]
            split_ifs with hEx'
            · rfl
            · exact False.elim (hEx' hEx)
          let c := castBitLengthShuffleCode hk_eq hn_eq (c_fn k)
          have hpr := castBitLengthShuffleCode_props hk_eq hn_eq (c_fn k) (μ := μ) (P := P)
          ⟨c, fun hP' ↦ by
            have hsub : hP' = hP := Subsingleton.elim _ _
            subst hsub
            refine ⟨hpr.1.mpr (hPow_fn k), fun _ ↦ hpr.2, fun hNo ↦ False.elim (hNo hEx)⟩⟩
        else
          let εk : ℝ := (c_fn k).errorProb μ + 1 / ((A : ℝ) + 1)
          have he0 : 0 ≤ (c_fn k).errorProb μ := by
            rw [MapReduceShuffleCode.errorProb_def]
            exact measureReal_nonneg
          have hεk : 0 < εk := by dsimp [εk]; positivity
          have herr_lt : (c_fn k).errorProb μ < εk := by
            dsimp [εk]
            linarith [show (0 : ℝ) < 1 / ((A : ℝ) + 1) by positivity]
          have hk_1 : 1 * φ k = φ k := one_mul _
          let c_mul : MapReduceShuffleCode K (Nat.choose K r * 1) (1 * φ k) (n_fn k)
              (combinatorialFileAssignment K r 1) :=
            castBitLengthShuffleCode hk_1.symm rfl (c_fn k)
          have hpr_mul :=
            castBitLengthShuffleCode_props hk_1.symm rfl (c_fn k) (μ := μ) (P := P)
          have hrem_le : A ≤ 1 * φ k := hk_1.symm ▸ hk_le
          have hpad := exists_paddedSubCode (assign := combinatorialFileAssignment K r 1) hK1
            c_mul (by linarith) (hpr_mul.1.mpr (hPow_fn k)) hrem_le
            hεk (hpr_mul.2 ▸ herr_lt)
          have hn_eq : 2 * K * n_fn k = n P A := by
            change 2 * K * n_fn k = if hP' : 1 < P then
              let d' := data P hP'
              let k' := Nat.find (⟨A, d'.2.2.2.1.id_le A⟩ : ∃ k, A ≤ d'.1 k)
              if ∃ j : ℕ, d'.1 j = A then d'.2.1 k' else 2 * K * d'.2.1 k'
            else 0
            simp only [hP, ↓reduceDIte]
            split_ifs with hEx'
            · exact False.elim (hEx hEx')
            · rfl
          let c := castBitLengthShuffleCode rfl hn_eq hpad.choose
          have hpr := castBitLengthShuffleCode_props rfl hn_eq hpad.choose (μ := μ) (P := P)
          ⟨c, fun hP' ↦ by
            have hsub : hP' = hP := Subsingleton.elim _ _
            subst hsub
            refine ⟨hpr.1.mpr hpad.choose_spec.1, fun hEx' ↦ False.elim (hEx hEx'), fun _ ↦ ?_⟩
            rw [hpr.2]
            exact hpad.choose_spec.2⟩
      else
        ⟨castBitLengthShuffleCode rfl (by simp [n, hP])
            (trivialZeroShuffleCode (combinatorialFileAssignment K r 1)),
          fun hP' ↦ False.elim (hP hP')⟩
    let code : ∀ (P : ℝ) (A : ℕ), MapReduceShuffleCode K (Nat.choose K r * 1) A (n P A)
        (combinatorialFileAssignment K r 1) := fun P A ↦ (hpack P A).1
    refine isAchievableCombinatorialNDT_iff.mpr ⟨by
      have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
      have hrK_lt : (r : ℝ) ≤ K := Nat.cast_le.mpr hrK.le
      exact div_nonneg (sub_nonneg.mpr ((div_le_one hK_pos).mpr hrK_lt)) hs'.le,
      1, n, code, le_rfl, fun P hP ↦ ⟨?_, ?_⟩, ?_⟩
    · intro A _
      exact ((hpack P A).2 hP).1
    · let d := data P hP
      let φ := d.1
      let hφ_mono := d.2.2.2.1
      let c_fn := d.2.2.1
      let herr_fn := d.2.2.2.2.2.2.1
      let pickK : ℕ → ℕ := fun A ↦
        Nat.find (⟨A, hφ_mono.id_le A⟩ : ∃ k, A ≤ φ k)
      have hpick_top : Filter.Tendsto pickK Filter.atTop Filter.atTop := by
        refine Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨φ N + 1, fun A hA ↦ ?_⟩
        by_contra hlt
        push Not at hlt
        have h1 : φ (pickK A) < φ N := hφ_mono hlt
        have h2 : A ≤ φ (pickK A) := Nat.find_spec (⟨A, hφ_mono.id_le A⟩ : ∃ k, A ≤ φ k)
        omega
      have herr_up :
          ∀ᶠ A : ℕ in Filter.atTop,
            (code P A).errorProb μ ≤ 2 * ((c_fn (pickK A)).errorProb μ + 1 / ((A : ℝ) + 1)) := by
        filter_upwards with A
        by_cases hEx : ∃ j, φ j = A
        · have heq := ((hpack P A).2 hP).2.1 hEx
          have hnn : 0 ≤ (c_fn (pickK A)).errorProb μ := by
            rw [MapReduceShuffleCode.errorProb_def]
            exact measureReal_nonneg
          have hpos : (0 : ℝ) < 1 / ((A : ℝ) + 1) := by positivity
          change (code P A).errorProb μ = (c_fn (pickK A)).errorProb μ at heq
          linarith
        · exact ((hpack P A).2 hP).2.2 hEx
      have hlim_up :
          Filter.Tendsto
            (fun A : ℕ ↦ 2 * ((c_fn (pickK A)).errorProb μ + 1 / ((A : ℝ) + 1)))
            Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun A ↦ (c_fn (pickK A)).errorProb μ) Filter.atTop (nhds 0) :=
          herr_fn.comp hpick_top
        have hden : Filter.Tendsto (fun A : ℕ ↦ (A : ℝ) + 1) Filter.atTop Filter.atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        have h2 : Filter.Tendsto (fun A : ℕ ↦ 1 / ((A : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop hden
        simpa using tendsto_const_nhds.mul (h1.add h2)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_up ?_ herr_up
      · filter_upwards with A
        rw [MapReduceShuffleCode.errorProb_def]
        exact measureReal_nonneg
    · have hfreq_P :
          ∃ᶠ P : ℝ in Filter.atTop,
            2 * (K : ℝ) < P ∧
            Filter.liminf (fun A : ℕ ↦
              ((((n P A : ℝ) /
                ((A : ℝ) * (K : ℝ) * ((Nat.choose K r * 1 : ℕ) : ℝ))) *
                Real.logb 2 P : ℝ) : EReal)) Filter.atTop ≤
              (((1 - (r : ℝ) / (K : ℝ)) / s' *
                (Real.logb 2 P / Real.logb 2 (P / (2 * (K : ℝ)))) : ℝ) : EReal) := by
        have hfreq_raw := exists_achievableCoop_sum_gt_of_lt_sdof (K := K) (r := r) (μ := μ)
          hs'.le hs'_sdof
        have hmap :
            ∃ᶠ P : ℝ in Filter.atTop,
              2 < P / (2 * (K : ℝ)) ∧ ∃ R : CoopMsgIdx K r → ℝ,
                IsAchievableCoopRateTuple K r μ (P / (2 * (K : ℝ))) R ∧
                s' * Real.logb 2 (P / (2 * (K : ℝ))) < ∑ m, R m := by
          rw [Filter.frequently_atTop] at hfreq_raw ⊢
          intro M
          have hK_pos : (0 : ℝ) < 2 * (K : ℝ) := by positivity
          obtain ⟨P', hP'_ge, hP'_2, R, hR, hR_gt⟩ := hfreq_raw (max 1 (M / (2 * (K : ℝ))))
          refine ⟨2 * (K : ℝ) * P', ?_, ?_⟩
          · exact (div_le_iff₀' hK_pos).mp ((le_max_right 1 _).trans hP'_ge)
          · have heq : 2 * (K : ℝ) * P' / (2 * (K : ℝ)) = P' := by
              field_simp [hK_pos.ne']
            rw [heq]
            exact ⟨hP'_2, R, hR, hR_gt⟩
        refine hmap.mono ?_
        rintro P ⟨hP_sub2, R, hR, hR_gt⟩
        have hP2K : 2 * (K : ℝ) < P := by
          have hK_pos : (0 : ℝ) < 2 * (K : ℝ) := by positivity
          have : 1 < P / (2 * (K : ℝ)) := by linarith
          exact (one_lt_div hK_pos).mp this
        have hP1 : 1 < P := by
          have hK1R : (1 : ℝ) ≤ K := by exact_mod_cast hK1
          linarith
        refine ⟨hP2K, ?_⟩
        let d := data P hP1
        let φ := d.1
        let n_fn := d.2.1
        let hφ_mono := d.2.2.2.1
        have hφ_top : Filter.Tendsto φ Filter.atTop Filter.atTop := hφ_mono.tendsto_atTop
        have h_sub_bound := d.2.2.2.2.2.2.2 hP2K R hR hR_gt
        refine ereal_liminf_le_of_subseq_le hφ_top ?_
        filter_upwards with k
        have hEx : ∃ j : ℕ, φ j = φ k := ⟨k, rfl⟩
        have hk_eq : Nat.find (⟨φ k, hφ_mono.id_le (φ k)⟩ : ∃ j, φ k ≤ φ j) = k := by
          refine le_antisymm (Nat.find_min' _ le_rfl) ?_
          by_contra hlt
          push Not at hlt
          have h1 : φ _ < φ k := hφ_mono hlt
          have h2 : φ k ≤ φ _ := Nat.find_spec (⟨φ k, hφ_mono.id_le (φ k)⟩ : ∃ j, φ k ≤ φ j)
          omega
        have hn_eq : n P (φ k) = n_fn k := by
          change (if hP' : 1 < P then
              let d' := data P hP'
              let k' := Nat.find (⟨φ k, d'.2.2.2.1.id_le (φ k)⟩ : ∃ j, φ k ≤ d'.1 j)
              if ∃ j : ℕ, d'.1 j = φ k then d'.2.1 k' else 2 * K * d'.2.1 k'
            else 0) = n_fn k
          simp only [hP1, ↓reduceDIte]
          split_ifs with hEx'
          · exact congrArg n_fn hk_eq
          · exact False.elim (hEx' hEx)
        rw [hn_eq]
        exact h_sub_bound k
      let U_fn : ℝ → ℝ := fun P ↦
        (1 - (r : ℝ) / (K : ℝ)) / s' * (Real.logb 2 P / Real.logb 2 (P / (2 * (K : ℝ))))
      let F_fn : ℝ → EReal := fun P ↦
        Filter.liminf (fun A : ℕ ↦
          ((((n P A : ℝ) /
            ((A : ℝ) * (K : ℝ) * ((Nat.choose K r * 1 : ℕ) : ℝ))) *
            Real.logb 2 P : ℝ) : EReal)) Filter.atTop
      have hU_tend : Filter.Tendsto U_fn Filter.atTop (nhds ((1 - (r : ℝ) / (K : ℝ)) / s')) := by
        have hten :
            Filter.Tendsto (fun P : ℝ ↦ Real.logb 2 (P / (2 * (K : ℝ))) / Real.logb 2 P)
              Filter.atTop (nhds 1) := by
          have heq : (fun P : ℝ ↦ Real.logb 2 (P / (2 * (K : ℝ))) / Real.logb 2 P) =
              fun P ↦ Real.logb 2 ((2 * (K : ℝ))⁻¹ * P) / Real.logb 2 P := by
            ext P
            rw [div_eq_inv_mul P (2 * (K : ℝ)), mul_comm]
          rw [heq]
          exact tendsto_logb2_const_mul_div (2 * (K : ℝ))⁻¹ (by positivity)
        have hinv :
            Filter.Tendsto (fun P : ℝ ↦ Real.logb 2 P / Real.logb 2 (P / (2 * (K : ℝ))))
              Filter.atTop (nhds 1) := by
          have heq :
              (fun P : ℝ ↦ Real.logb 2 P / Real.logb 2 (P / (2 * (K : ℝ)))) =
                fun P ↦ (Real.logb 2 (P / (2 * (K : ℝ))) / Real.logb 2 P)⁻¹ := by
            ext P
            rw [inv_div]
          rw [heq]
          simpa using hten.inv₀ one_ne_zero
        simpa [U_fn] using tendsto_const_nhds.mul hinv
      have hF_le_U : ∀ ε > 0,
          ∃ᶠ P : ℝ in Filter.atTop,
            F_fn P ≤ (((1 - (r : ℝ) / (K : ℝ)) / s' + ε : ℝ) : EReal) := by
        intro ε hε
        have hevU : ∀ᶠ P : ℝ in Filter.atTop, U_fn P < (1 - (r : ℝ) / (K : ℝ)) / s' + ε :=
          hU_tend.eventually (gt_mem_nhds (by linarith))
        exact (hfreq_P.and_eventually hevU).mono fun P ⟨hP, hU⟩ ↦
          hP.2.trans (EReal.coe_le_coe_iff.mpr hU.le)
      have hlim_le_eps : ∀ ε > 0,
          Filter.liminf F_fn Filter.atTop ≤
            (((1 - (r : ℝ) / (K : ℝ)) / s' + ε : ℝ) : EReal) := fun ε hε ↦
        Filter.liminf_le_of_frequently_le (hF_le_U ε hε) (by isBoundedDefault)
      by_contra hlt_bad
      push Not at hlt_bad
      have hε : ∃ ε : ℝ, 0 < ε ∧
          (((1 - (r : ℝ) / (K : ℝ)) / s' + ε : ℝ) : EReal) < Filter.liminf F_fn Filter.atTop := by
        cases hL_eq : Filter.liminf F_fn Filter.atTop with
        | bot => rw [hL_eq] at hlt_bad; exact False.elim (hlt_bad.not_ge bot_le)
        | top => exact ⟨1, one_pos, EReal.coe_lt_top _⟩
        | coe y =>
            have hy : (1 - (r : ℝ) / (K : ℝ)) / s' < y := by
              rw [hL_eq] at hlt_bad
              exact EReal.coe_lt_coe_iff.mp hlt_bad
            exact ⟨(y - (1 - (r : ℝ) / (K : ℝ)) / s') / 2, by linarith,
              EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      obtain ⟨ε, hε0, hε_lt⟩ := hε
      exact not_lt_of_ge (hlim_le_eps ε hε0) hε_lt
  have hne : {Δ | IsAchievableCombinatorialNDT K r μ Δ}.Nonempty := by
    obtain ⟨s', hs'0, hs's⟩ := exists_between hs
    exact ⟨(1 - (r : ℝ) / (K : ℝ)) / s', hC s' hs'0 hs's⟩
  refine ⟨hne, ?_⟩
  rw [combinatorialNDT_def]
  let seqS : ℕ → ℝ := fun k ↦ s * (1 - 1 / ((k : ℝ) + 2))
  have hbdd : ∀ k : ℕ,
      sInf {Δ | IsAchievableCombinatorialNDT K r μ Δ} ≤ (1 - (r : ℝ) / (K : ℝ)) / seqS k := by
    intro k
    have hk0 : 0 < seqS k := by
      dsimp [seqS]
      have h1 : 1 / ((k : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      exact mul_pos hs (sub_pos.mpr h1)
    have hks : seqS k < s := by
      dsimp [seqS]
      have hpos : 0 < 1 / ((k : ℝ) + 2) := by positivity
      nlinarith
    exact csInf_le ⟨0, fun Δ hΔ ↦ (isAchievableCombinatorialNDT_iff.mp hΔ).1⟩ (hC (seqS k) hk0 hks)
  have hseq_lim : Filter.Tendsto seqS Filter.atTop (nhds s) := by
    have hden : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h1 : Filter.Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
    simpa [seqS] using tendsto_const_nhds.mul h1
  have hlim :
      Filter.Tendsto (fun k : ℕ ↦ (1 - (r : ℝ) / (K : ℝ)) / seqS k) Filter.atTop
        (nhds ((1 - (r : ℝ) / (K : ℝ)) / s)) :=
    tendsto_const_nhds.div hseq_lim hs.ne'
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall hbdd)

end Papers.arxiv_2601_11844

