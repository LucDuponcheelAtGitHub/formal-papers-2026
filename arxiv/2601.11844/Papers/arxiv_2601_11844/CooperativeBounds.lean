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

public import Papers.arxiv_2601_11844.CooperativeBridge
public import Papers.arxiv_2601_11844.PrecodingAssignment

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Papers.arxiv_2601_11844.PointToPointSDoF

/-!
# Converse NDT-SDoF Bridges, Closed-Form Bounds (Section IV-B), and Corollary 1

Formalizes the converse bridges between Normalized Delivery Time and Sum Degrees of Freedom
(completing Lemma 1, Eq. (11), together with the non-cooperative sub-IVA converse bridge),
the Section IV-B node DoF and total SDoF identities (`isit2026_ver7.tex:478–481`),
Corollary 1 comparing Eq. (12) and Eq. (13) for $\mathsf{K} \ge 5$, and the odd-`K` formula
discrepancy at line 344 of `isit2026_ver7.tex`.

## Main declarations

- `div_le_combinatorialNDT_of_sdof_le`, `combinatorialNDT_eq_div_sdof`: converse direction and full
  equality of Lemma 1 (Eq. (11)):
  $\Delta(\mathsf{r}) = (1 - \mathsf{r}/\mathsf{K}) / \mathrm{SDoF}(\mathsf{r})$ for
  $1 \le \mathsf{r} < \mathsf{K}$, using `pos_sdof` (`PointToPointSDoF`) to discharge
  $0 < \mathrm{SDoF}(\mathsf{r})$ unconditionally under `IsBoundedFadingLaw`.
- `div_le_nonCoopCombinatorialNDT_of_nonCoopSDoF_le`: non-cooperative sub-IVA converse bridge
  $\Delta_{\mathrm{nc}}(\mathsf{r}) \ge (1 - \mathsf{r}/\mathsf{K}) / B_{\mathrm{nc}}$ whenever
  $\mathrm{SDoF}_{\mathrm{nc}}(\mathsf{r}) \le B_{\mathrm{nc}}$ (and every achievable non-coop
  NDT is bounded below).
- `schemeNodeDoF`, `schemeSDoF`, `schemeNodeDoF_eq_binom_ratio`,
  `one_sub_div_div_schemeSDoF_eq_achievableNDTBound`: Section IV-B node DoF
  (`isit2026_ver7.tex:478–481`), total SDoF, and closed-form NDT identity for $\mathsf{K} \ge 5$.
- `achievableNDTBound_lt_nonCoopConverseNDTBound`: Corollary 1 for all $\mathsf{K} \ge 5$ and
  $\mathsf{r} = \lfloor (\mathsf{K} - 1) / 2 \rfloor$.
- `oddKSimplifiedErratum`, `nonCoopConverseNDTBound_of_odd_halfLoad`,
  `oddKSimplifiedErratum_lt_achievableNDTBound`,
  `oddKSimplifiedErratum_lt_nonCoopConverseNDTBound`: formalizes the exact factor missing in
  `isit2026_ver7.tex:344` for odd $\mathsf{K}$.

## Source correspondence

In `isit2026_ver7.tex` (`arXiv:2601.11844v1`):
- Section II-A, Lemma 1, Eq. (11) (lines 240–249):
  `div_le_combinatorialNDT_of_sdof_le`, `combinatorialNDT_eq_div_sdof`.
- Section III, Theorem 2 proof (lines 329–331):
  `div_le_nonCoopCombinatorialNDT_of_nonCoopSDoF_le`.
- Section III, Corollary 1 (lines 333–347): `achievableNDTBound_lt_nonCoopConverseNDTBound`,
  `oddKSimplifiedErratum`, `nonCoopConverseNDTBound_of_odd_halfLoad`,
  `oddKSimplifiedErratum_lt_achievableNDTBound`, `oddKSimplifiedErratum_lt_nonCoopConverseNDTBound`.
- Section IV-B, node DoF equations (`isit2026_ver7.tex:471–487`): `schemeNodeDoF`,
  `schemeNodeDoF_eq_binom_ratio`, `schemeSDoF`,
  `one_sub_div_div_schemeSDoF_eq_achievableNDTBound`.

## Formalization Notes

- Section III, line 344: for odd $\mathsf{K}$, evaluating Eq. (13) at
  $\mathsf{r} = (\mathsf{K}-1)/2$ yields $\frac{1}{\mathsf{K}}(1 - \frac{\mathsf{r}}{\mathsf{K}})
  \cdot \frac{\mathsf{K}}{\mathsf{K}-1}$ (`nonCoopConverseNDTBound_of_odd_halfLoad`), whereas line
  344 writes $\frac{1}{\mathsf{K}(\mathsf{K}-1)}(1 - \frac{\mathsf{r}}{\mathsf{K}})$
  (`oddKSimplifiedErratum`), omitting a factor of $\mathsf{K}$ and making the stated expression
  smaller than Eq. (12) (`oddKSimplifiedErratum_lt_achievableNDTBound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

/-! ### 1. Converse Bridges from NDT to SDoF (Cooperative & Non-Cooperative) -/

private lemma card_subIvaIdx_bounds (K r : ℕ) :
    Fintype.card (SubIvaIdx K r) = r * (Nat.choose K r * (K - r)) := by
  let e : SubIvaIdx K r ≃ Σ m : CoopMsgIdx K r, {t : Fin K // t ∈ m.1.2} :=
    { toFun := fun a ↦ ⟨⟨(a.1.1, a.1.2.2), a.2.1, a.2.2.2⟩, ⟨a.1.2.1, a.2.2.1⟩⟩
      invFun := fun p ↦ ⟨(p.1.1.1, p.2.1, p.1.1.2), p.1.2.1, p.2.2, p.1.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hterm : ∀ m : CoopMsgIdx K r, Fintype.card {t : Fin K // t ∈ m.1.2} = r := by
    intro m
    rw [Fintype.card_coe]
    exact mem_rSubsets_iff.mp m.2.1
  simp only [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_coopMsgIdx]
  ring

private lemma exists_strictMono_subseq_of_liminf_ereal_lt_bounds {f : ℕ → ℝ} {b : ℝ}
    (h : Filter.liminf (fun n ↦ (f n : EReal)) Filter.atTop < (b : EReal)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, f (φ k) < b := by
  have hfreq : ∃ᶠ n : ℕ in Filter.atTop, (f n : EReal) < (b : EReal) :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) h
  have hfreq' : ∃ᶠ n : ℕ in Filter.atTop, f n < b :=
    hfreq.mono fun n hn ↦ EReal.coe_lt_coe_iff.mp hn
  exact Filter.extraction_of_frequently_atTop hfreq'

private lemma tendsto_logb2_atTop_bounds :
    Filter.Tendsto (fun P : ℝ ↦ Real.logb 2 P) Filter.atTop Filter.atTop := by
  simp only [Real.logb]
  exact Filter.Tendsto.atTop_div_const (Real.log_pos (by norm_num)) Real.tendsto_log_atTop

private lemma tendsto_logb2_const_mul_div_bounds (c : ℝ) (hc : 0 < c) :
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
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_logb2_atTop_bounds)
  rw [add_zero] at hlim
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

private lemma coopBlockCode_blocklength_tendsto_atTop_of_const_error
    {K r H_max B : ℕ} (hrK : r < K) (hB : 1 ≤ B) {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) {P : ℝ}
    {φ : ℕ → ℕ} (hφ : Filter.Tendsto φ Filter.atTop Filter.atTop)
    {n_seq : ℕ → ℕ}
    (c_seq : ∀ l, CoopBlockCode K r (n_seq l) (fun _ ↦ 2 ^ (φ l * B)))
    (hPow : ∀ l, (c_seq l).SatisfiesPower (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ P)
    (herr : Filter.Tendsto
      (fun l ↦ (c_seq l).errorProb (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto n_seq Filter.atTop Filter.atTop ∧ ∀ᶠ l in Filter.atTop, 1 ≤ n_seq l := by
  let _ : IsProbabilityMeasure μ := hμ.isProb
  let M_card : ℕ := Fintype.card (CoopMsgIdx K r)
  have hM_pos : 0 < M_card := by
    dsimp [M_card]
    rw [card_coopMsgIdx]
    exact Nat.mul_pos (Nat.choose_pos hrK.le) (Nat.sub_pos_of_lt hrK)
  have hP : 0 ≤ P := ((c_seq 0).satisfiesPower_iff _ μ P).mp (hPow 0) |>.1
  have hbound : ∀ l : ℕ,
      ((M_card : ℝ) * ((B : ℝ) * (φ l : ℝ))) *
          (1 - (c_seq l).errorProb (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ) - (K : ℝ) ≤
        (n_seq l : ℝ) * ((K : ℝ) *
          Real.logb 2 (1 + 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * P * (H_max : ℝ) ^ 2)) := by
    intro l
    have hfano := coopBlockCode_fano_awgn_logb_bound
      (fun _ : CoopMsgIdx K r ↦ Nat.one_le_pow (φ l * B) 2 (by norm_num)) hμ (c_seq l) (hPow l)
    have hsum :
        (∑ _ : CoopMsgIdx K r, Real.logb 2 ((2 ^ (φ l * B) : ℕ) : ℝ)) =
          (M_card : ℝ) * ((B : ℝ) * (φ l : ℝ)) := by
      have hterm : Real.logb 2 ((2 ^ (φ l * B) : ℕ) : ℝ) = ((φ l * B : ℕ) : ℝ) := by
        push_cast
        have h := Real.logb_pow 2 (2 : ℝ) (φ l * B)
        simpa [Real.rpow_natCast, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      push_cast
      ring
    rw [hsum] at hfano
    linarith
  let C_cap : ℝ := (K : ℝ) *
    Real.logb 2 (1 + 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * P * (H_max : ℝ) ^ 2)
  have hC_nn : 0 ≤ C_cap := mul_nonneg (Nat.cast_nonneg K)
    (Real.logb_nonneg (by norm_num) (by
      linarith [show 0 ≤ 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * P * (H_max : ℝ) ^ 2 by positivity]))
  have hM_B_pos : 0 < (M_card : ℝ) * (B : ℝ) := by positivity
  have hev_err : ∀ᶠ l in Filter.atTop,
      (c_seq l).errorProb (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ < 1 / 2 :=
    herr.eventually (Iio_mem_nhds (by norm_num))
  have hev_one : ∀ᶠ l in Filter.atTop, 1 ≤ n_seq l := by
    have hev_φ : ∀ᶠ l in Filter.atTop, (2 * ((K : ℝ) + 1) / ((M_card : ℝ) * (B : ℝ))) <
        (φ l : ℝ) :=
      (tendsto_natCast_atTop_atTop.comp hφ).eventually_gt_atTop _
    filter_upwards [hev_err, hev_φ] with l hl_err hl_φ
    by_contra hlt
    push Not at hlt
    have hn0 : (n_seq l : ℝ) = 0 := by
      have : n_seq l = 0 := by omega
      simp [this]
    have hb := hbound l
    rw [hn0, zero_mul] at hb
    have h1m : (1 : ℝ) / 2 <
        1 - (c_seq l).errorProb (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ := by linarith
    have hmbφ : (K : ℝ) + 1 < (M_card : ℝ) * ((B : ℝ) * (φ l : ℝ)) * (1 / 2) := by
      have h1 := (div_lt_iff₀ hM_B_pos).mp hl_φ
      nlinarith
    have h2 : (K : ℝ) + 1 < (M_card : ℝ) * ((B : ℝ) * (φ l : ℝ)) *
        (1 - (c_seq l).errorProb (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ) := by
      have hpos : 0 < (M_card : ℝ) * ((B : ℝ) * (φ l : ℝ)) := by
        have hnn : 0 ≤ 2 * ((K : ℝ) + 1) / ((M_card : ℝ) * (B : ℝ)) := by positivity
        have hφp : (0 : ℝ) < φ l := lt_of_le_of_lt hnn hl_φ
        positivity
      nlinarith
    linarith
  have hten : Filter.Tendsto n_seq Filter.atTop Filter.atTop := by
    rcases eq_or_lt_of_le hC_nn with hC0 | hCpos
    · have hev_false : ∀ᶠ _ : ℕ in Filter.atTop, False := by
        have hev_φ : ∀ᶠ l in Filter.atTop, (2 * ((K : ℝ) + 1) / ((M_card : ℝ) * (B : ℝ))) <
            (φ l : ℝ) :=
          (tendsto_natCast_atTop_atTop.comp hφ).eventually_gt_atTop _
        filter_upwards [hev_err, hev_φ] with l hl_err hl_φ
        have hb := hbound l
        change _ ≤ (n_seq l : ℝ) * C_cap at hb
        rw [← hC0, mul_zero] at hb
        have h1m : (1 : ℝ) / 2 <
            1 - (c_seq l).errorProb (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ := by linarith
        have hmbφ : (K : ℝ) + 1 < (M_card : ℝ) * ((B : ℝ) * (φ l : ℝ)) * (1 / 2) := by
          have h1 := (div_lt_iff₀ hM_B_pos).mp hl_φ
          nlinarith
        have h2 : (K : ℝ) + 1 < (M_card : ℝ) * ((B : ℝ) * (φ l : ℝ)) *
            (1 - (c_seq l).errorProb (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ) := by
          have hpos : 0 < (M_card : ℝ) * ((B : ℝ) * (φ l : ℝ)) := by
            have hnn : 0 ≤ 2 * ((K : ℝ) + 1) / ((M_card : ℝ) * (B : ℝ)) := by positivity
            have hφp : (0 : ℝ) < φ l := lt_of_le_of_lt hnn hl_φ
            positivity
          nlinarith
        linarith
      rw [Filter.tendsto_atTop]
      intro N
      exact hev_false.mono fun _ hf ↦ False.elim hf
    · rw [Filter.tendsto_atTop]
      intro N
      have hev_φ : ∀ᶠ l in Filter.atTop,
          (2 * (((N : ℝ) * C_cap + (K : ℝ) + 1) / ((M_card : ℝ) * (B : ℝ)))) < (φ l : ℝ) :=
        (tendsto_natCast_atTop_atTop.comp hφ).eventually_gt_atTop _
      filter_upwards [hev_err, hev_φ] with l hl_err hl_φ
      have hb := hbound l
      change _ ≤ (n_seq l : ℝ) * C_cap at hb
      have hpos : 0 < (M_card : ℝ) * ((B : ℝ) * (φ l : ℝ)) := by
        have hnn : 0 ≤ 2 * (((N : ℝ) * C_cap + (K : ℝ) + 1) / ((M_card : ℝ) * (B : ℝ))) := by
          positivity
        have hφp : (0 : ℝ) < φ l := lt_of_le_of_lt hnn hl_φ
        positivity
      have hmbφ : (N : ℝ) * C_cap + (K : ℝ) <
          (M_card : ℝ) * ((B : ℝ) * (φ l : ℝ)) * (1 / 2) := by
        have h1 : 2 * (((N : ℝ) * C_cap + (K : ℝ) + 1) / ((M_card : ℝ) * (B : ℝ))) *
            ((M_card : ℝ) * (B : ℝ)) < (φ l : ℝ) * ((M_card : ℝ) * (B : ℝ)) :=
          mul_lt_mul_of_pos_right hl_φ hM_B_pos
        have heq1 : 2 * (((N : ℝ) * C_cap + (K : ℝ) + 1) / ((M_card : ℝ) * (B : ℝ))) *
            ((M_card : ℝ) * (B : ℝ)) = 2 * ((N : ℝ) * C_cap + (K : ℝ) + 1) := by
          field_simp [hM_B_pos.ne']
        rw [heq1] at h1
        linarith
      have h2 : (N : ℝ) * C_cap < (n_seq l : ℝ) * C_cap := by
        have h1m : (1 : ℝ) / 2 <
            1 - (c_seq l).errorProb (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ := by linarith
        nlinarith
      have hNlt : (N : ℝ) < (n_seq l : ℝ) := lt_of_mul_lt_mul_right h2 hCpos.le
      exact Nat.le_of_lt (by exact_mod_cast hNlt)
  exact ⟨hten, hev_one⟩

private lemma nonCoopSubIvaCode_blocklength_tendsto_atTop_of_const_error
    {K r H_max B : ℕ} (hr1 : 1 ≤ r) (hrK : r < K) (hB : 1 ≤ B) {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) {P : ℝ}
    {φ : ℕ → ℕ} (hφ : Filter.Tendsto φ Filter.atTop Filter.atTop)
    {n_seq : ℕ → ℕ}
    (c_seq : ∀ l, NonCoopSubIvaCode K r (n_seq l) (fun _ ↦ 2 ^ (B * φ l)))
    (hPow : ∀ l, (c_seq l).SatisfiesPower (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ P)
    (herr : Filter.Tendsto
      (fun l ↦ (c_seq l).errorProb (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto n_seq Filter.atTop Filter.atTop ∧ ∀ᶠ l in Filter.atTop, 1 ≤ n_seq l := by
  let _ : IsProbabilityMeasure μ := hμ.isProb
  let M_nc : ℕ := Fintype.card (SubIvaIdx K r)
  have hM_pos : 0 < M_nc := by
    dsimp [M_nc]
    rw [card_subIvaIdx_bounds]
    exact Nat.mul_pos hr1 (Nat.mul_pos (Nat.choose_pos hrK.le) (Nat.sub_pos_of_lt hrK))
  have hP : 0 ≤ P := ((c_seq 0).satisfiesPower_iff _ μ P).mp (hPow 0) |>.1
  have hbound : ∀ l : ℕ,
      ((M_nc : ℝ) * ((B : ℝ) * (φ l : ℝ))) *
          (1 - (c_seq l).errorProb (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ) - (K : ℝ) ≤
        (n_seq l : ℝ) * ((K : ℝ) *
          Real.logb 2 (1 + 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * P * (H_max : ℝ) ^ 2)) := by
    intro l
    let hL_nc : ∀ a : SubIvaIdx K r, 1 ≤ (fun _ ↦ 2 ^ (B * φ l)) a :=
      fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)
    have hPow_coop :=
      ((c_seq l).toCoopBlockCode_satisfiesPower_iff hL_nc μ P).mpr (hPow l)
    have herr_coop := (c_seq l).toCoopBlockCode_errorProb hL_nc μ
    have hfano := coopBlockCode_fano_awgn_logb_bound (one_le_bundledMsgCard hL_nc) hμ
      (c_seq l).toCoopBlockCode hPow_coop
    rw [herr_coop] at hfano
    have hsum_coop :
        (∑ m : CoopMsgIdx K r, Real.logb 2 (bundledMsgCard (fun _ ↦ 2 ^ (B * φ l)) m)) =
          (M_nc : ℝ) * ((B : ℝ) * (φ l : ℝ)) := by
      have hterm : ∀ m : CoopMsgIdx K r,
          Real.logb 2 (bundledMsgCard (fun _ ↦ 2 ^ (B * φ l)) m) =
            (r : ℝ) * ((B : ℝ) * (φ l : ℝ)) := by
        intro m
        rw [bundledMsgCard_def]
        have hcardT : Fintype.card {x : Fin K // x ∈ m.1.2} = r := by
          rw [Fintype.card_coe]
          exact mem_rSubsets_iff.mp m.2.1
        rw [Finset.prod_const, Finset.card_univ, hcardT, ← pow_mul]
        push_cast
        have h := Real.logb_pow 2 (2 : ℝ) (B * φ l * r)
        have heq : Real.logb 2 ((2 : ℝ) ^ (B * φ l * r)) = ((B * φ l * r : ℕ) : ℝ) := by
          simpa [Real.rpow_natCast, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
        rw [heq]
        push_cast
        ring
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_coopMsgIdx]
      have hM_eq : (M_nc : ℝ) = (r : ℝ) * ((Nat.choose K r : ℝ) * ((K - r : ℕ) : ℝ)) := by
        dsimp [M_nc]
        rw [card_subIvaIdx_bounds]
        push_cast
        ring
      rw [hM_eq]
      push_cast
      ring
    rw [hsum_coop] at hfano
    linarith
  let C_cap : ℝ := (K : ℝ) *
    Real.logb 2 (1 + 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * P * (H_max : ℝ) ^ 2)
  have hC_nn : 0 ≤ C_cap := mul_nonneg (Nat.cast_nonneg K)
    (Real.logb_nonneg (by norm_num) (by
      linarith [show 0 ≤ 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * P * (H_max : ℝ) ^ 2 by positivity]))
  have hM_B_pos : 0 < (M_nc : ℝ) * (B : ℝ) := by positivity
  have hev_err : ∀ᶠ l in Filter.atTop,
      (c_seq l).errorProb (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ < 1 / 2 :=
    herr.eventually (Iio_mem_nhds (by norm_num))
  have hev_one : ∀ᶠ l in Filter.atTop, 1 ≤ n_seq l := by
    have hev_φ : ∀ᶠ l in Filter.atTop, (2 * ((K : ℝ) + 1) / ((M_nc : ℝ) * (B : ℝ))) <
        (φ l : ℝ) :=
      (tendsto_natCast_atTop_atTop.comp hφ).eventually_gt_atTop _
    filter_upwards [hev_err, hev_φ] with l hl_err hl_φ
    by_contra hlt
    push Not at hlt
    have hn0 : (n_seq l : ℝ) = 0 := by
      have : n_seq l = 0 := by omega
      simp [this]
    have hb := hbound l
    rw [hn0, zero_mul] at hb
    have h1m : (1 : ℝ) / 2 <
        1 - (c_seq l).errorProb (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ := by linarith
    have hmbφ : (K : ℝ) + 1 < (M_nc : ℝ) * ((B : ℝ) * (φ l : ℝ)) * (1 / 2) := by
      have h1 := (div_lt_iff₀ hM_B_pos).mp hl_φ
      nlinarith
    have h2 : (K : ℝ) + 1 < (M_nc : ℝ) * ((B : ℝ) * (φ l : ℝ)) *
        (1 - (c_seq l).errorProb (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ) := by
      have hpos : 0 < (M_nc : ℝ) * ((B : ℝ) * (φ l : ℝ)) := by
        have hnn : 0 ≤ 2 * ((K : ℝ) + 1) / ((M_nc : ℝ) * (B : ℝ)) := by positivity
        have hφp : (0 : ℝ) < φ l := lt_of_le_of_lt hnn hl_φ
        positivity
      nlinarith
    linarith
  have hten : Filter.Tendsto n_seq Filter.atTop Filter.atTop := by
    rcases eq_or_lt_of_le hC_nn with hC0 | hCpos
    · have hev_false : ∀ᶠ _ : ℕ in Filter.atTop, False := by
        have hev_φ : ∀ᶠ l in Filter.atTop, (2 * ((K : ℝ) + 1) / ((M_nc : ℝ) * (B : ℝ))) <
            (φ l : ℝ) :=
          (tendsto_natCast_atTop_atTop.comp hφ).eventually_gt_atTop _
        filter_upwards [hev_err, hev_φ] with l hl_err hl_φ
        have hb := hbound l
        change _ ≤ (n_seq l : ℝ) * C_cap at hb
        rw [← hC0, mul_zero] at hb
        have h1m : (1 : ℝ) / 2 <
            1 - (c_seq l).errorProb (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ := by linarith
        have hmbφ : (K : ℝ) + 1 < (M_nc : ℝ) * ((B : ℝ) * (φ l : ℝ)) * (1 / 2) := by
          have h1 := (div_lt_iff₀ hM_B_pos).mp hl_φ
          nlinarith
        have h2 : (K : ℝ) + 1 < (M_nc : ℝ) * ((B : ℝ) * (φ l : ℝ)) *
            (1 - (c_seq l).errorProb (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ) := by
          have hpos : 0 < (M_nc : ℝ) * ((B : ℝ) * (φ l : ℝ)) := by
            have hnn : 0 ≤ 2 * ((K : ℝ) + 1) / ((M_nc : ℝ) * (B : ℝ)) := by positivity
            have hφp : (0 : ℝ) < φ l := lt_of_le_of_lt hnn hl_φ
            positivity
          nlinarith
        linarith
      rw [Filter.tendsto_atTop]
      intro N
      exact hev_false.mono fun _ hf ↦ False.elim hf
    · rw [Filter.tendsto_atTop]
      intro N
      have hev_φ : ∀ᶠ l in Filter.atTop,
          (2 * (((N : ℝ) * C_cap + (K : ℝ) + 1) / ((M_nc : ℝ) * (B : ℝ)))) < (φ l : ℝ) :=
        (tendsto_natCast_atTop_atTop.comp hφ).eventually_gt_atTop _
      filter_upwards [hev_err, hev_φ] with l hl_err hl_φ
      have hb := hbound l
      change _ ≤ (n_seq l : ℝ) * C_cap at hb
      have hpos : 0 < (M_nc : ℝ) * ((B : ℝ) * (φ l : ℝ)) := by
        have hnn : 0 ≤ 2 * (((N : ℝ) * C_cap + (K : ℝ) + 1) / ((M_nc : ℝ) * (B : ℝ))) := by
          positivity
        have hφp : (0 : ℝ) < φ l := lt_of_le_of_lt hnn hl_φ
        positivity
      have hmbφ : (N : ℝ) * C_cap + (K : ℝ) <
          (M_nc : ℝ) * ((B : ℝ) * (φ l : ℝ)) * (1 / 2) := by
        have h1 : 2 * (((N : ℝ) * C_cap + (K : ℝ) + 1) / ((M_nc : ℝ) * (B : ℝ))) *
            ((M_nc : ℝ) * (B : ℝ)) < (φ l : ℝ) * ((M_nc : ℝ) * (B : ℝ)) :=
          mul_lt_mul_of_pos_right hl_φ hM_B_pos
        have heq1 : 2 * (((N : ℝ) * C_cap + (K : ℝ) + 1) / ((M_nc : ℝ) * (B : ℝ))) *
            ((M_nc : ℝ) * (B : ℝ)) = 2 * ((N : ℝ) * C_cap + (K : ℝ) + 1) := by
          field_simp [hM_B_pos.ne']
        rw [heq1] at h1
        linarith
      have h2 : (N : ℝ) * C_cap < (n_seq l : ℝ) * C_cap := by
        have h1m : (1 : ℝ) / 2 <
            1 - (c_seq l).errorProb (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ := by linarith
        nlinarith
      have hNlt : (N : ℝ) < (n_seq l : ℝ) := lt_of_mul_lt_mul_right h2 hCpos.le
      exact Nat.le_of_lt (by exact_mod_cast hNlt)
  exact ⟨hten, hev_one⟩

private lemma exists_shift_positive_n_coop
    {K r H_max B : ℕ} (hrK : r < K) (hB : 1 ≤ B) {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) {P : ℝ}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {n_seq : ℕ → ℕ}
    (c_seq : ∀ l, CoopBlockCode K r (n_seq l) (fun _ ↦ 2 ^ (φ l * B)))
    (hPow : ∀ l, (c_seq l).SatisfiesPower (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ P)
    (herr : Filter.Tendsto
      (fun l ↦ (c_seq l).errorProb (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ)
      Filter.atTop (nhds 0))
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hlim_ratio : ∀ l, (n_seq l : ℝ) ≤ (φ l : ℝ) * (B : ℝ) / R₀) :
    IsAchievableCoopRateTuple K r μ P (fun _ ↦ R₀) := by
  have ⟨hn_top, hev_one⟩ := coopBlockCode_blocklength_tendsto_atTop_of_const_error
    hrK hB hμ hφ.tendsto_atTop c_seq hPow herr
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_one
  refine isAchievableCoopRateTuple_iff.mpr ⟨fun _ ↦ hR₀.le,
    fun l ↦ n_seq (l + N₀), fun l _ ↦ 2 ^ (φ (l + N₀) * B),
    fun l _ ↦ Nat.one_le_pow _ 2 (by norm_num), fun l ↦ c_seq (l + N₀),
    hn_top.comp (Filter.tendsto_add_atTop_nat N₀), fun l ↦ hN₀ _ (Nat.le_add_left N₀ l),
    fun l ↦ hPow (l + N₀), fun m ↦ ?_, herr.comp (Filter.tendsto_add_atTop_nat N₀)⟩
  refine Filter.le_liminf_of_le (by isBoundedDefault) (Filter.Eventually.of_forall fun l ↦ ?_)
  rw [EReal.coe_le_coe_iff]
  have hn_pos : (0 : ℝ) < n_seq (l + N₀) := Nat.cast_pos.mpr (hN₀ _ (Nat.le_add_left N₀ l))
  have hlog : Real.logb 2 ((2 ^ (φ (l + N₀) * B) : ℕ) : ℝ) =
      (φ (l + N₀) : ℝ) * (B : ℝ) := by
    push_cast
    have h := Real.logb_pow 2 (2 : ℝ) (φ (l + N₀) * B)
    simpa [Real.rpow_natCast, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  rw [hlog, le_div_iff₀ hn_pos]
  have hr1 := (le_div_iff₀ hR₀).mp (hlim_ratio (l + N₀))
  linarith

private lemma exists_shift_positive_n_nonCoop
    {K r H_max B : ℕ} (hr1 : 1 ≤ r) (hrK : r < K) (hB : 1 ≤ B) {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) {P : ℝ}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {n_seq : ℕ → ℕ}
    (c_seq : ∀ l, NonCoopSubIvaCode K r (n_seq l) (fun _ ↦ 2 ^ (B * φ l)))
    (hPow : ∀ l, (c_seq l).SatisfiesPower (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ P)
    (herr : Filter.Tendsto
      (fun l ↦ (c_seq l).errorProb (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ)
      Filter.atTop (nhds 0))
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hlim_ratio : ∀ l, (n_seq l : ℝ) ≤ (φ l : ℝ) * (B : ℝ) / R₀) :
    IsAchievableNonCoopRateTuple K r μ P (fun _ ↦ R₀) := by
  have ⟨hn_top, hev_one⟩ := nonCoopSubIvaCode_blocklength_tendsto_atTop_of_const_error
    hr1 hrK hB hμ hφ.tendsto_atTop c_seq hPow herr
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_one
  refine isAchievableNonCoopRateTuple_iff.mpr ⟨fun _ ↦ hR₀.le,
    fun l ↦ n_seq (l + N₀), fun l _ ↦ 2 ^ (B * φ (l + N₀)),
    fun l _ ↦ Nat.one_le_pow _ 2 (by norm_num), fun l ↦ c_seq (l + N₀),
    hn_top.comp (Filter.tendsto_add_atTop_nat N₀), fun l ↦ hN₀ _ (Nat.le_add_left N₀ l),
    fun l ↦ hPow (l + N₀), fun a ↦ ?_, herr.comp (Filter.tendsto_add_atTop_nat N₀)⟩
  refine Filter.le_liminf_of_le (by isBoundedDefault) (Filter.Eventually.of_forall fun l ↦ ?_)
  rw [EReal.coe_le_coe_iff]
  have hn_pos : (0 : ℝ) < n_seq (l + N₀) := Nat.cast_pos.mpr (hN₀ _ (Nat.le_add_left N₀ l))
  have hlog : Real.logb 2 ((2 ^ (B * φ (l + N₀)) : ℕ) : ℝ) =
      (φ (l + N₀) : ℝ) * (B : ℝ) := by
    push_cast
    have h := Real.logb_pow 2 (2 : ℝ) (B * φ (l + N₀))
    simpa [Real.rpow_natCast, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      mul_comm] using h
  rw [hlog, le_div_iff₀ hn_pos]
  have hr1 := (le_div_iff₀ hR₀).mp (hlim_ratio (l + N₀))
  linarith

/-- **Lemma 1, converse direction**: under $1 \le \mathsf{r} < \mathsf{K}$ and
bounded fading, if $\mathrm{SDoF}(\mathsf{r}) \le B_c$ with $0 < B_c$, then every achievable
combinatorial NDT satisfies $(1 - \mathsf{r}/\mathsf{K}) / B_c \le \Delta$. If the achievable
combinatorial NDT set is nonempty, then $(1 - \mathsf{r}/\mathsf{K}) / B_c \le
\Delta(\mathsf{r})$. -/
theorem div_le_combinatorialNDT_of_sdof_le {K r H_max : ℕ} (hr1 : 1 ≤ r) (hrK : r < K)
    {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ) {B_c : ℝ} (hBc : 0 < B_c)
    (hsdof_le : sdof K r μ ≤ B_c) :
    (∀ Δ : ℝ, IsAchievableCombinatorialNDT K r μ Δ → (1 - (r : ℝ) / (K : ℝ)) / B_c ≤ Δ) ∧
      ({Δ | IsAchievableCombinatorialNDT K r μ Δ}.Nonempty →
        (1 - (r : ℝ) / (K : ℝ)) / B_c ≤ combinatorialNDT K r μ) := by
  classical
  let _ : IsProbabilityMeasure μ := hμ.isProb
  have hK1 : 1 ≤ K := (lt_of_le_of_lt hr1 hrK).le
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  let M_card : ℕ := Fintype.card (CoopMsgIdx K r)
  have hM_eq : (M_card : ℝ) = (Nat.choose K r : ℝ) * ((K : ℝ) - (r : ℝ)) := by
    dsimp [M_card]
    rw [card_coopMsgIdx]
    push_cast [hrK.le]
    rfl
  have hM_pos : 0 < M_card := by
    dsimp [M_card]
    rw [card_coopMsgIdx]
    exact Nat.mul_pos (Nat.choose_pos hrK.le) (Nat.sub_pos_of_lt hrK)
  have hforall :
      ∀ Δ : ℝ, IsAchievableCombinatorialNDT K r μ Δ → (1 - (r : ℝ) / (K : ℝ)) / B_c ≤ Δ := by
    intro Δ hΔ
    by_contra hlt
    push Not at hlt
    have hΔ0 : 0 ≤ Δ := (isAchievableCombinatorialNDT_iff.mp hΔ).1
    have hnum_pos : 0 < 1 - (r : ℝ) / (K : ℝ) := by
      rw [sub_pos, div_lt_one hKpos]
      exact_mod_cast hrK
    let Δ' : ℝ := (Δ + (1 - (r : ℝ) / (K : ℝ)) / B_c) / 2
    have hΔ_lt_Δ' : Δ < Δ' := by dsimp [Δ']; linarith
    have hΔ'_lt : Δ' < (1 - (r : ℝ) / (K : ℝ)) / B_c := by dsimp [Δ']; linarith
    have hΔ'_pos : 0 < Δ' := lt_of_le_of_lt hΔ0 hΔ_lt_Δ'
    let s₀ : ℝ := (1 - (r : ℝ) / (K : ℝ)) / Δ'
    have hs₀_gt : B_c < s₀ := by
      dsimp [s₀]
      rwa [lt_div_iff₀ hΔ'_pos, mul_comm, ← lt_div_iff₀ hBc]
    rcases isAchievableCombinatorialNDT_iff.mp hΔ with
      ⟨_, B, n, code, hB, hPow_all, hlim_P⟩
    have hch_pos : 0 < Nat.choose K r := Nat.choose_pos hrK.le
    have hfreq_P :
        ∃ᶠ P : ℝ in Filter.atTop,
          Filter.liminf (fun A : ℕ ↦
            ((((n P A : ℝ) /
              ((A : ℝ) * (K : ℝ) * ((Nat.choose K r * B : ℕ) : ℝ))) *
              Real.logb 2 P : ℝ) : EReal)) Filter.atTop < (Δ' : EReal) :=
      Filter.frequently_lt_of_liminf_lt (by isBoundedDefault)
        (hlim_P.trans_lt (EReal.coe_lt_coe_iff.mpr hΔ_lt_Δ'))
    have hlim_ratio :
        Filter.Tendsto (fun P : ℝ ↦ Real.logb 2 P / Real.logb 2 (2 * (K : ℝ) * P))
          Filter.atTop (nhds 1) := by
      have heq :
          (fun P : ℝ ↦ Real.logb 2 P / Real.logb 2 (2 * (K : ℝ) * P)) =
            fun P ↦ (Real.logb 2 (2 * (K : ℝ) * P) / Real.logb 2 P)⁻¹ := by
        ext P
        rw [inv_div]
      rw [heq]
      simpa using
        (tendsto_logb2_const_mul_div_bounds (2 * (K : ℝ)) (by positivity)).inv₀ one_ne_zero
    have hbound_rate :
        ∃ᶠ P : ℝ in Filter.atTop,
          2 < P ∧
          s₀ * (Real.logb 2 P / Real.logb 2 (2 * (K : ℝ) * P)) ≤
            sSup ((fun R : CoopMsgIdx K r → ℝ ↦ ∑ m, R m) ''
              achievableCoopRates K r μ (2 * (K : ℝ) * P)) /
              Real.logb 2 (2 * (K : ℝ) * P) := by
      refine (hfreq_P.and_eventually (Filter.eventually_gt_atTop (2 : ℝ))).mono ?_
      rintro P ⟨hlimA, hP2⟩
      refine ⟨hP2, ?_⟩
      have hP1 : 1 < P := by linarith
      have hlogP : 0 < Real.logb 2 P := Real.logb_pos (by norm_num) hP1
      have hlog2KP : 0 < Real.logb 2 (2 * (K : ℝ) * P) := by
        refine Real.logb_pos (by norm_num) ?_
        have hK1R : (1 : ℝ) ≤ K := by exact_mod_cast hK1
        nlinarith
      obtain ⟨φ, hφ_mono, hφ_lt⟩ := exists_strictMono_subseq_of_liminf_ereal_lt_bounds hlimA
      let ψ : ℕ → ℕ := fun l ↦ φ (l + 1)
      have hψ_mono : StrictMono ψ := fun a b hab ↦ hφ_mono (Nat.add_lt_add_right hab 1)
      have hψ_pos : ∀ l, 1 ≤ ψ l := fun l ↦ by
        have : l + 1 ≤ φ (l + 1) := hφ_mono.id_le (l + 1)
        exact le_trans (Nat.succ_le_succ (Nat.zero_le l)) this
      let εl : ℕ → ℝ := fun l ↦ (code P (ψ l)).errorProb μ + 1 / ((l : ℝ) + 1)
      have hε_pos : ∀ l, 0 < εl l := fun l ↦ by
        have h0 : 0 ≤ (code P (ψ l)).errorProb μ := by
          rw [MapReduceShuffleCode.errorProb_def]
          exact measureReal_nonneg
        dsimp [εl]
        positivity
      have herr_lt : ∀ l, (code P (ψ l)).errorProb μ < εl l := fun l ↦ by
        dsimp [εl]
        linarith [show (0 : ℝ) < 1 / ((l : ℝ) + 1) by positivity]
      have hcoop_spec : ∀ l : ℕ,
          ∃ c : CoopBlockCode K r (n P (ψ l)) (fun _ ↦ 2 ^ (ψ l * B)),
            c.SatisfiesPower (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ (2 * (K : ℝ) * P) ∧
            c.errorProb (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ ≤ 2 * εl l := fun l ↦
        exists_coopBlockCode_of_shuffleCode hK1 (code P (ψ l)) (by linarith)
          ((hPow_all P hP1).1 (ψ l) (hψ_pos l)) (hε_pos l) (herr_lt l)
      let c_seq : ∀ l : ℕ, CoopBlockCode K r (n P (ψ l)) (fun _ ↦ 2 ^ (ψ l * B)) :=
        fun l ↦ (hcoop_spec l).choose
      have hPow_seq :
          ∀ l, (c_seq l).SatisfiesPower (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ
            (2 * (K : ℝ) * P) := fun l ↦ (hcoop_spec l).choose_spec.1
      have herr_seq :
          Filter.Tendsto
            (fun l ↦ (c_seq l).errorProb (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ)
            Filter.atTop (nhds 0) := by
        have herr_ψ : Filter.Tendsto (fun l ↦ (code P (ψ l)).errorProb μ) Filter.atTop (nhds 0) :=
          (hPow_all P hP1).2.comp hψ_mono.tendsto_atTop
        have hinv : Filter.Tendsto (fun l : ℕ ↦ 1 / ((l : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hup : Filter.Tendsto (fun l ↦ 2 * εl l) Filter.atTop (nhds 0) := by
          simpa [εl] using tendsto_const_nhds.mul (herr_ψ.add hinv)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
        · filter_upwards with l
          rw [CoopBlockCode.errorProb_def]
          exact measureReal_nonneg
        · filter_upwards with l
          exact (hcoop_spec l).choose_spec.2
      let R₀ : ℝ :=
        ((B : ℝ) / ((K : ℝ) * ((Nat.choose K r * B : ℕ) : ℝ) * Δ')) * Real.logb 2 P
      have hR₀_pos : 0 < R₀ := by
        have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
        have hchpos : (0 : ℝ) < (Nat.choose K r * B : ℕ) :=
          Nat.cast_pos.mpr (Nat.mul_pos hch_pos hB)
        positivity
      have hratio_le : ∀ l : ℕ, (n P (ψ l) : ℝ) ≤ (ψ l : ℝ) * (B : ℝ) / R₀ := by
        intro l
        have hlt := hφ_lt (l + 1)
        change ((n P (ψ l) : ℝ) / ((ψ l : ℝ) * (K : ℝ) * ((Nat.choose K r * B : ℕ) : ℝ))) *
          Real.logb 2 P < Δ' at hlt
        have hden_pos : 0 < (ψ l : ℝ) * (K : ℝ) * ((Nat.choose K r * B : ℕ) : ℝ) := by
          have h1 : (0 : ℝ) < ψ l := Nat.cast_pos.mpr (hψ_pos l)
          have h2 : (0 : ℝ) < (Nat.choose K r * B : ℕ) :=
            Nat.cast_pos.mpr (Nat.mul_pos hch_pos hB)
          positivity
        have hmul : (n P (ψ l) : ℝ) * Real.logb 2 P <
            ((ψ l : ℝ) * (K : ℝ) * ((Nat.choose K r * B : ℕ) : ℝ)) * Δ' := by
          have h1 : (n P (ψ l) : ℝ) * Real.logb 2 P /
              ((ψ l : ℝ) * (K : ℝ) * ((Nat.choose K r * B : ℕ) : ℝ)) < Δ' := by
            simpa [div_mul_eq_mul_div] using hlt
          linarith [(div_lt_iff₀ hden_pos).mp h1]
        dsimp [R₀]
        have hBne : (B : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB).ne'
        have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
        have hchne : ((Nat.choose K r * B : ℕ) : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr (Nat.mul_pos hch_pos hB)).ne'
        have hlogne : Real.logb 2 P ≠ 0 := hlogP.ne'
        have hrhs_eq :
            (ψ l : ℝ) * (B : ℝ) /
              ((B : ℝ) / ((K : ℝ) * ((Nat.choose K r * B : ℕ) : ℝ) * Δ') * Real.logb 2 P) =
              ((ψ l : ℝ) * (K : ℝ) * ((Nat.choose K r * B : ℕ) : ℝ) * Δ') / Real.logb 2 P := by
          field_simp [hBne, hKne, hchne, hlogne]
        rw [hrhs_eq, le_div_iff₀ hlogP]
        exact hmul.le
      have hach : IsAchievableCoopRateTuple K r μ (2 * (K : ℝ) * P) (fun _ ↦ R₀) :=
        exists_shift_positive_n_coop hrK hB hμ hψ_mono c_seq hPow_seq herr_seq hR₀_pos hratio_le
      have hsum_eq :
          (∑ _ : CoopMsgIdx K r, R₀) = s₀ * Real.logb 2 P := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change (M_card : ℝ) * R₀ = s₀ * Real.logb 2 P
        rw [hM_eq]
        dsimp [R₀, s₀]
        have hBne : (B : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB).ne'
        have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
        have hchne : (Nat.choose K r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hch_pos).ne'
        have hΔne : Δ' ≠ 0 := hΔ'_pos.ne'
        push_cast
        field_simp [hBne, hKne, hchne, hΔne]
      have hsup_ge :
          s₀ * Real.logb 2 P ≤
            sSup ((fun R : CoopMsgIdx K r → ℝ ↦ ∑ m, R m) ''
              achievableCoopRates K r μ (2 * (K : ℝ) * P)) := by
        rw [← hsum_eq]
        exact le_csSup (bddAbove_sum_achievableCoopRates hμ (2 * (K : ℝ) * P))
          ⟨fun _ ↦ R₀, mem_achievableCoopRates_iff.mpr hach, rfl⟩
      have hdiv := div_le_div_of_nonneg_right hsup_ge hlog2KP.le
      have heq_mul : s₀ * (Real.logb 2 P / Real.logb 2 (2 * (K : ℝ) * P)) =
          s₀ * Real.logb 2 P / Real.logb 2 (2 * (K : ℝ) * P) := by ring
      rw [heq_mul]
      exact hdiv
    have hfreq_large :
        ∃ᶠ P' : ℝ in Filter.atTop,
          (B_c + s₀) / 2 ≤
            sSup ((fun R : CoopMsgIdx K r → ℝ ↦ ∑ m, R m) '' achievableCoopRates K r μ P') /
              Real.logb 2 P' := by
      let θ : ℝ := (B_c + s₀) / 2
      have hθ_lt : θ < s₀ := by dsimp [θ]; linarith
      have hten_s : Filter.Tendsto
          (fun P : ℝ ↦ s₀ * (Real.logb 2 P / Real.logb 2 (2 * (K : ℝ) * P)))
          Filter.atTop (nhds s₀) := by
        simpa using tendsto_const_nhds.mul hlim_ratio
      have hev_ratio :
          ∀ᶠ P : ℝ in Filter.atTop, θ ≤ s₀ * (Real.logb 2 P / Real.logb 2 (2 * (K : ℝ) * P)) :=
        (hten_s.eventually (le_mem_nhds hθ_lt)).mono fun _ h ↦ h
      have hcomb := hbound_rate.and_eventually hev_ratio
      rw [Filter.frequently_atTop] at hcomb ⊢
      intro M
      have hK2pos : 0 < 2 * (K : ℝ) := by positivity
      obtain ⟨P, hP_ge, ⟨hP2, hle_sup⟩, hθ_le⟩ := hcomb (max 1 (M / (2 * (K : ℝ))))
      refine ⟨2 * (K : ℝ) * P, ?_, hθ_le.trans hle_sup⟩
      exact (div_le_iff₀' hK2pos).mp ((le_max_right 1 _).trans hP_ge)
    have hle_limsup :
        (B_c + s₀) / 2 ≤ sdof K r μ := by
      rw [sdof_def]
      exact Filter.le_limsup_of_frequently_le hfreq_large (isBoundedUnder_sdofRatio_le hμ)
    linarith
  refine ⟨hforall, fun hne ↦ ?_⟩
  rw [combinatorialNDT_def]
  exact le_csInf hne hforall

/-- **Lemma 1 (Eq. (11), `isit2026_ver7.tex:242–249`)**: under $1 \le \mathsf{r} < \mathsf{K}$
and bounded fading `IsBoundedFadingLaw H_max μ`,
$$\Delta(\mathsf{r}) = \left(1 - \frac{\mathsf{r}}{\mathsf{K}}\right)
\frac{1}{\mathrm{SDoF}(\mathsf{r})}.$$ -/
theorem combinatorialNDT_eq_div_sdof {K r H_max : ℕ} (hr1 : 1 ≤ r) (hrK : r < K)
    {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ) :
    combinatorialNDT K r μ = (1 - (r : ℝ) / (K : ℝ)) / sdof K r μ := by
  have hsdof : 0 < sdof K r μ := pos_sdof hr1 hrK hμ
  have h_ach := combinatorialNDT_le_div_of_le_sdof hr1 hrK hμ hsdof le_rfl
  have h_conv := div_le_combinatorialNDT_of_sdof_le hr1 hrK hμ hsdof le_rfl
  exact le_antisymm h_ach.2 (h_conv.2 h_ach.1)

/-- **Non-cooperative NDT--SDoF converse bridge** (Theorem 2 proof, lines 329–331):
under $1 \le \mathsf{r} < \mathsf{K}$ and bounded fading, if
$\mathrm{SDoF}_{\mathrm{nc}}(\mathsf{r}) \le B_{\mathrm{nc}}$ with $0 < B_{\mathrm{nc}}$,
then every achievable non-cooperative NDT satisfies
$(1 - \mathsf{r}/\mathsf{K}) / B_{\mathrm{nc}} \le \Delta$. If the achievable non-cooperative
NDT set is nonempty, then $(1 - \mathsf{r}/\mathsf{K}) / B_{\mathrm{nc}} \le
\Delta_{\mathrm{nc}}(\mathsf{r})$. -/
theorem div_le_nonCoopCombinatorialNDT_of_nonCoopSDoF_le {K r H_max : ℕ} (hr1 : 1 ≤ r)
    (hrK : r < K) {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ) {B_nc : ℝ}
    (hBnc : 0 < B_nc) (hnc_le : nonCoopSDoF K r μ ≤ B_nc) :
    (∀ Δ : ℝ, IsAchievableNonCoopNDT K r μ Δ → (1 - (r : ℝ) / (K : ℝ)) / B_nc ≤ Δ) ∧
      ({Δ | IsAchievableNonCoopNDT K r μ Δ}.Nonempty →
        (1 - (r : ℝ) / (K : ℝ)) / B_nc ≤ nonCoopCombinatorialNDT K r μ) := by
  classical
  let _ : IsProbabilityMeasure μ := hμ.isProb
  have hK1 : 1 ≤ K := (lt_of_le_of_lt hr1 hrK).le
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  let M_nc : ℕ := Fintype.card (SubIvaIdx K r)
  have hM_eq : (M_nc : ℝ) = (r : ℝ) * ((Nat.choose K r : ℝ) * ((K : ℝ) - (r : ℝ))) := by
    dsimp [M_nc]
    rw [card_subIvaIdx_bounds]
    push_cast [hrK.le]
    rfl
  have hM_pos : 0 < M_nc := by
    dsimp [M_nc]
    rw [card_subIvaIdx_bounds]
    exact Nat.mul_pos hr1 (Nat.mul_pos (Nat.choose_pos hrK.le) (Nat.sub_pos_of_lt hrK))
  have hforall :
      ∀ Δ : ℝ, IsAchievableNonCoopNDT K r μ Δ → (1 - (r : ℝ) / (K : ℝ)) / B_nc ≤ Δ := by
    intro Δ hΔ
    by_contra hlt
    push Not at hlt
    have hΔ0 : 0 ≤ Δ := (isAchievableNonCoopNDT_iff.mp hΔ).1
    have hnum_pos : 0 < 1 - (r : ℝ) / (K : ℝ) := by
      rw [sub_pos, div_lt_one hKpos]
      exact_mod_cast hrK
    let Δ' : ℝ := (Δ + (1 - (r : ℝ) / (K : ℝ)) / B_nc) / 2
    have hΔ_lt_Δ' : Δ < Δ' := by dsimp [Δ']; linarith
    have hΔ'_lt : Δ' < (1 - (r : ℝ) / (K : ℝ)) / B_nc := by dsimp [Δ']; linarith
    have hΔ'_pos : 0 < Δ' := lt_of_le_of_lt hΔ0 hΔ_lt_Δ'
    let s₀ : ℝ := (1 - (r : ℝ) / (K : ℝ)) / Δ'
    have hs₀_gt : B_nc < s₀ := by
      dsimp [s₀]
      rwa [lt_div_iff₀ hΔ'_pos, mul_comm, ← lt_div_iff₀ hBnc]
    rcases isAchievableNonCoopNDT_iff.mp hΔ with
      ⟨_, B, n, code, hB, hPow_all, hlim_P⟩
    have hch_pos : 0 < Nat.choose K r := Nat.choose_pos hrK.le
    have hfreq_P :
        ∃ᶠ P : ℝ in Filter.atTop,
          Filter.liminf (fun A_sub : ℕ ↦
            ((((n P A_sub : ℝ) /
              (((r * A_sub : ℕ) : ℝ) * (K : ℝ) * ((Nat.choose K r * B : ℕ) : ℝ))) *
              Real.logb 2 P : ℝ) : EReal)) Filter.atTop < (Δ' : EReal) :=
      Filter.frequently_lt_of_liminf_lt (by isBoundedDefault)
        (hlim_P.trans_lt (EReal.coe_lt_coe_iff.mpr hΔ_lt_Δ'))
    have hlim_ratio :
        Filter.Tendsto (fun P : ℝ ↦ Real.logb 2 P / Real.logb 2 (2 * (K : ℝ) * P))
          Filter.atTop (nhds 1) := by
      have heq :
          (fun P : ℝ ↦ Real.logb 2 P / Real.logb 2 (2 * (K : ℝ) * P)) =
            fun P ↦ (Real.logb 2 (2 * (K : ℝ) * P) / Real.logb 2 P)⁻¹ := by
        ext P
        rw [inv_div]
      rw [heq]
      simpa using
        (tendsto_logb2_const_mul_div_bounds (2 * (K : ℝ)) (by positivity)).inv₀ one_ne_zero
    have hbound_rate :
        ∃ᶠ P : ℝ in Filter.atTop,
          2 < P ∧
          s₀ * (Real.logb 2 P / Real.logb 2 (2 * (K : ℝ) * P)) ≤
            sSup ((fun R : SubIvaIdx K r → ℝ ↦ ∑ a, R a) ''
              achievableNonCoopRates K r μ (2 * (K : ℝ) * P)) /
              Real.logb 2 (2 * (K : ℝ) * P) := by
      refine (hfreq_P.and_eventually (Filter.eventually_gt_atTop (2 : ℝ))).mono ?_
      rintro P ⟨hlimA, hP2⟩
      refine ⟨hP2, ?_⟩
      have hP1 : 1 < P := by linarith
      have hlogP : 0 < Real.logb 2 P := Real.logb_pos (by norm_num) hP1
      have hlog2KP : 0 < Real.logb 2 (2 * (K : ℝ) * P) := by
        refine Real.logb_pos (by norm_num) ?_
        have hK1R : (1 : ℝ) ≤ K := by exact_mod_cast hK1
        nlinarith
      obtain ⟨φ, hφ_mono, hφ_lt⟩ := exists_strictMono_subseq_of_liminf_ereal_lt_bounds hlimA
      let ψ : ℕ → ℕ := fun l ↦ φ (l + 1)
      have hψ_mono : StrictMono ψ := fun a b hab ↦ hφ_mono (Nat.add_lt_add_right hab 1)
      have hψ_pos : ∀ l, 1 ≤ ψ l := fun l ↦ by
        have : l + 1 ≤ φ (l + 1) := hφ_mono.id_le (l + 1)
        exact le_trans (Nat.succ_le_succ (Nat.zero_le l)) this
      let εl : ℕ → ℝ := fun l ↦ ((code P (ψ l)).toMapReduceShuffleCode).errorProb μ +
        1 / ((l : ℝ) + 1)
      have hε_pos : ∀ l, 0 < εl l := fun l ↦ by
        have h0 : 0 ≤ ((code P (ψ l)).toMapReduceShuffleCode).errorProb μ := by
          rw [MapReduceShuffleCode.errorProb_def]
          exact measureReal_nonneg
        dsimp [εl]
        positivity
      have herr_lt : ∀ l, ((code P (ψ l)).toMapReduceShuffleCode).errorProb μ < εl l := fun l ↦ by
        dsimp [εl]
        linarith [show (0 : ℝ) < 1 / ((l : ℝ) + 1) by positivity]
      have hnc_spec : ∀ l : ℕ,
          ∃ c : NonCoopSubIvaCode K r (n P (ψ l)) (fun _ ↦ 2 ^ (B * ψ l)),
            c.SatisfiesPower (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ (2 * (K : ℝ) * P) ∧
            c.errorProb (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ ≤ 2 * εl l := fun l ↦
        exists_nonCoopSubIvaCode_of_shuffleCode hK1 (code P (ψ l)) (by linarith)
          ((hPow_all P hP1).1 (ψ l) (hψ_pos l)) (hε_pos l) (herr_lt l)
      let c_seq : ∀ l : ℕ, NonCoopSubIvaCode K r (n P (ψ l)) (fun _ ↦ 2 ^ (B * ψ l)) :=
        fun l ↦ (hnc_spec l).choose
      have hPow_seq :
          ∀ l, (c_seq l).SatisfiesPower (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ
            (2 * (K : ℝ) * P) := fun l ↦ (hnc_spec l).choose_spec.1
      have herr_seq :
          Filter.Tendsto
            (fun l ↦ (c_seq l).errorProb (fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)) μ)
            Filter.atTop (nhds 0) := by
        have herr_ψ : Filter.Tendsto
            (fun l ↦ ((code P (ψ l)).toMapReduceShuffleCode).errorProb μ) Filter.atTop (nhds 0) :=
          (hPow_all P hP1).2.comp hψ_mono.tendsto_atTop
        have hinv : Filter.Tendsto (fun l : ℕ ↦ 1 / ((l : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hup : Filter.Tendsto (fun l ↦ 2 * εl l) Filter.atTop (nhds 0) := by
          simpa [εl] using tendsto_const_nhds.mul (herr_ψ.add hinv)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
        · filter_upwards with l
          rw [NonCoopSubIvaCode.errorProb_def]
          exact measureReal_nonneg
        · filter_upwards with l
          exact (hnc_spec l).choose_spec.2
      let R₀ : ℝ :=
        ((B : ℝ) / ((r : ℝ) * (K : ℝ) * ((Nat.choose K r * B : ℕ) : ℝ) * Δ')) *
          Real.logb 2 P
      have hR₀_pos : 0 < R₀ := by
        have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
        have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
        have hchpos : (0 : ℝ) < (Nat.choose K r * B : ℕ) :=
          Nat.cast_pos.mpr (Nat.mul_pos hch_pos hB)
        positivity
      have hratio_le : ∀ l : ℕ, (n P (ψ l) : ℝ) ≤ (ψ l : ℝ) * (B : ℝ) / R₀ := by
        intro l
        have hlt := hφ_lt (l + 1)
        change ((n P (ψ l) : ℝ) /
          (((r * ψ l : ℕ) : ℝ) * (K : ℝ) * ((Nat.choose K r * B : ℕ) : ℝ))) *
          Real.logb 2 P < Δ' at hlt
        have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
        have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
        have hden_pos :
            0 < (((r * ψ l : ℕ) : ℝ) * (K : ℝ) * ((Nat.choose K r * B : ℕ) : ℝ)) := by
          have h1 : (0 : ℝ) < ψ l := Nat.cast_pos.mpr (hψ_pos l)
          have h2 : (0 : ℝ) < (Nat.choose K r * B : ℕ) :=
            Nat.cast_pos.mpr (Nat.mul_pos hch_pos hB)
          push_cast
          positivity
        have hmul : (n P (ψ l) : ℝ) * Real.logb 2 P <
            ((((r * ψ l : ℕ) : ℝ) * (K : ℝ) * ((Nat.choose K r * B : ℕ) : ℝ))) * Δ' := by
          have h1 : (n P (ψ l) : ℝ) * Real.logb 2 P /
              (((r * ψ l : ℕ) : ℝ) * (K : ℝ) * ((Nat.choose K r * B : ℕ) : ℝ)) < Δ' := by
            simpa [div_mul_eq_mul_div] using hlt
          linarith [(div_lt_iff₀ hden_pos).mp h1]
        dsimp [R₀]
        have hrne : (r : ℝ) ≠ 0 := hrpos.ne'
        have hBne : (B : ℝ) ≠ 0 := hBpos.ne'
        have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
        have hchne : ((Nat.choose K r * B : ℕ) : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr (Nat.mul_pos hch_pos hB)).ne'
        have hlogne : Real.logb 2 P ≠ 0 := hlogP.ne'
        have hrhs_eq :
            (ψ l : ℝ) * (B : ℝ) /
              ((B : ℝ) / ((r : ℝ) * (K : ℝ) * ((Nat.choose K r * B : ℕ) : ℝ) * Δ') *
                Real.logb 2 P) =
              (((r * ψ l : ℕ) : ℝ) * (K : ℝ) * ((Nat.choose K r * B : ℕ) : ℝ) * Δ') /
                Real.logb 2 P := by
          push_cast
          field_simp [hrne, hBne, hKne, hchne, hlogne]
        rw [hrhs_eq, le_div_iff₀ hlogP]
        exact hmul.le
      have hach : IsAchievableNonCoopRateTuple K r μ (2 * (K : ℝ) * P) (fun _ ↦ R₀) :=
        exists_shift_positive_n_nonCoop hr1 hrK hB hμ hψ_mono c_seq hPow_seq herr_seq
          hR₀_pos hratio_le
      have hsum_eq :
          (∑ _ : SubIvaIdx K r, R₀) = s₀ * Real.logb 2 P := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change (M_nc : ℝ) * R₀ = s₀ * Real.logb 2 P
        rw [hM_eq]
        dsimp [R₀, s₀]
        have hrne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr1).ne'
        have hBne : (B : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB).ne'
        have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
        have hchne : (Nat.choose K r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hch_pos).ne'
        have hΔne : Δ' ≠ 0 := hΔ'_pos.ne'
        push_cast
        field_simp [hrne, hBne, hKne, hchne, hΔne]
      have hsup_ge :
          s₀ * Real.logb 2 P ≤
            sSup ((fun R : SubIvaIdx K r → ℝ ↦ ∑ a, R a) ''
              achievableNonCoopRates K r μ (2 * (K : ℝ) * P)) := by
        rw [← hsum_eq]
        exact le_csSup (bddAbove_sum_achievableNonCoopRates hμ (2 * (K : ℝ) * P))
          ⟨fun _ ↦ R₀, mem_achievableNonCoopRates_iff.mpr hach, rfl⟩
      have hdiv := div_le_div_of_nonneg_right hsup_ge hlog2KP.le
      have heq_mul : s₀ * (Real.logb 2 P / Real.logb 2 (2 * (K : ℝ) * P)) =
          s₀ * Real.logb 2 P / Real.logb 2 (2 * (K : ℝ) * P) := by ring
      rw [heq_mul]
      exact hdiv
    have hfreq_large :
        ∃ᶠ P' : ℝ in Filter.atTop,
          (B_nc + s₀) / 2 ≤
            sSup ((fun R : SubIvaIdx K r → ℝ ↦ ∑ a, R a) '' achievableNonCoopRates K r μ P') /
              Real.logb 2 P' := by
      let θ : ℝ := (B_nc + s₀) / 2
      have hθ_lt : θ < s₀ := by dsimp [θ]; linarith
      have hten_s : Filter.Tendsto
          (fun P : ℝ ↦ s₀ * (Real.logb 2 P / Real.logb 2 (2 * (K : ℝ) * P)))
          Filter.atTop (nhds s₀) := by
        simpa using tendsto_const_nhds.mul hlim_ratio
      have hev_ratio :
          ∀ᶠ P : ℝ in Filter.atTop, θ ≤ s₀ * (Real.logb 2 P / Real.logb 2 (2 * (K : ℝ) * P)) :=
        (hten_s.eventually (le_mem_nhds hθ_lt)).mono fun _ h ↦ h
      have hcomb := hbound_rate.and_eventually hev_ratio
      rw [Filter.frequently_atTop] at hcomb ⊢
      intro M
      have hK2pos : 0 < 2 * (K : ℝ) := by positivity
      obtain ⟨P, hP_ge, ⟨hP2, hle_sup⟩, hθ_le⟩ := hcomb (max 1 (M / (2 * (K : ℝ))))
      refine ⟨2 * (K : ℝ) * P, ?_, hθ_le.trans hle_sup⟩
      exact (div_le_iff₀' hK2pos).mp ((le_max_right 1 _).trans hP_ge)
    have hle_limsup :
        (B_nc + s₀) / 2 ≤ nonCoopSDoF K r μ := by
      rw [nonCoopSDoF_def]
      exact Filter.le_limsup_of_frequently_le hfreq_large (isBoundedUnder_nonCoopSDoFRatio_le hμ)
    linarith
  refine ⟨hforall, fun hne ↦ ?_⟩
  rw [nonCoopCombinatorialNDT_def]
  exact le_csInf hne hforall

/-! ### 2. Section IV-B Node DoF & SDoF Identities (`isit2026_ver7.tex:478–481`) -/

/-- Closed-form per-node Degrees of Freedom achieved by the cyclic IA & ZF scheme in Section IV-B
(`isit2026_ver7.tex:478–481`) for $\mathsf{r} = \lfloor (\mathsf{K} - 1) / 2 \rfloor$:
$\frac{(\mathsf{K} - 2)^2}{(\mathsf{K} - 2)^2 + 4}$ when $\mathsf{K}$ is even and
$\frac{(\mathsf{K} - 1)(\mathsf{K} - 2)}{(\mathsf{K} - 1)(\mathsf{K} - 2) + 1}$ when
$\mathsf{K}$ is odd. -/
def schemeNodeDoF (K : ℕ) : ℝ :=
  if Even K then
    (((K : ℝ) - 2) ^ 2) / ((((K : ℝ) - 2) ^ 2) + 4)
  else
    (((K : ℝ) - 1) * ((K : ℝ) - 2)) / ((((K : ℝ) - 1) * ((K : ℝ) - 2)) + 1)

lemma schemeNodeDoF_of_even {K : ℕ} (hK : Even K) :
    schemeNodeDoF K = (((K : ℝ) - 2) ^ 2) / ((((K : ℝ) - 2) ^ 2) + 4) := by
  simp [schemeNodeDoF, hK]

lemma schemeNodeDoF_of_odd {K : ℕ} (hK : Odd K) :
    schemeNodeDoF K =
      (((K : ℝ) - 1) * ((K : ℝ) - 2)) / ((((K : ℝ) - 1) * ((K : ℝ) - 2)) + 1) := by
  simp [schemeNodeDoF, Nat.not_even_iff_odd.mpr hK]

/-- Total cooperative SDoF achieved by the symmetric cyclic IA & ZF scheme (`schemeSDoF K =
K * schemeNodeDoF K`). -/
def schemeSDoF (K : ℕ) : ℝ :=
  (K : ℝ) * schemeNodeDoF K

lemma schemeSDoF_def (K : ℕ) : schemeSDoF K = (K : ℝ) * schemeNodeDoF K := by rfl

/-- Exact Section IV-B binomial ratio derivation (`isit2026_ver7.tex:471–487`) for all
$\mathsf{K} \ge 5$, where $\mathsf{r} = \lfloor (\mathsf{K} - 1) / 2 \rfloor$, $\mathsf{c} =
\mathsf{r}$ for even $\mathsf{K}$ and $\mathsf{c} = \mathsf{K} - 2$ for odd $\mathsf{K}$, and the
desired-vs-interfering matrix counts are $\binom{\mathsf{K}-1}{\mathsf{K}-2\mathsf{r}}$ and
$\binom{\mathsf{K}-1}{\mathsf{K}-2\mathsf{r}-1}$. -/
theorem schemeNodeDoF_eq_binom_ratio {K : ℕ} (hK : 5 ≤ K) :
    let r := halfLoad K
    let c := if Even K then r else K - 2
    let desired := (Nat.choose (K - 1) (K - 2 * r) : ℝ) * (c : ℝ)
    let interf := (Nat.choose (K - 1) (K - 2 * r - 1) : ℝ)
    desired / (desired + interf) = schemeNodeDoF K := by
  intro r c desired interf
  have hle := two_mul_halfLoad_le K
  rcases Nat.even_or_odd K with heven | hodd
  · obtain ⟨m, hm⟩ := heven
    have hm3 : 3 ≤ m := by omega
    have hK_eq : K = 2 * m := by omega
    have heven' : Even K := ⟨m, hm⟩
    have hr_eq : r = m - 1 := by dsimp [r]; rw [halfLoad_def]; omega
    have hc_eq : c = m - 1 := by dsimp [c]; simp [heven', hr_eq]
    have hk2r : K - 2 * r = 2 := by omega
    have hk2r1 : K - 2 * r - 1 = 1 := by omega
    have hch2 : Nat.choose (K - 1) 2 = ((K - 1) * (K - 2)) / 2 := by
      rw [Nat.choose_two_right]
      have h1 : K - 1 - 1 = K - 2 := by omega
      rw [h1]
    have hch1 : Nat.choose (K - 1) 1 = K - 1 := Nat.choose_one_right (K - 1)
    have hdes_eq : desired = ((K : ℝ) - 1) * ((K : ℝ) - 2) ^ 2 / 4 := by
      dsimp [desired]
      rw [hk2r, hc_eq, hch2]
      have hdiv : 2 ∣ (K - 1) * (K - 2) := by
        rw [hK_eq]
        exact dvd_mul_of_dvd_right (⟨m - 1, by omega⟩) _
      have hcast_div : (((K - 1) * (K - 2) / 2 : ℕ) : ℝ) =
          (((K : ℝ) - 1) * ((K : ℝ) - 2)) / 2 := by
        rw [Nat.cast_div hdiv (by norm_num)]
        push_cast [show 1 ≤ K by omega, show 2 ≤ K by omega]
        rfl
      rw [hcast_div]
      have hm1_cast : ((m - 1 : ℕ) : ℝ) = ((K : ℝ) - 2) / 2 := by
        have hsub : (m : ℝ) = (K : ℝ) / 2 := by
          have : (K : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hK_eq
          linarith
        rw [Nat.cast_sub (by omega), Nat.cast_one, hsub]
        ring
      rw [hm1_cast]
      ring
    have hint_eq : interf = (K : ℝ) - 1 := by
      dsimp [interf]
      rw [hk2r1, hch1]
      push_cast [show 1 ≤ K by omega]
      rfl
    rw [schemeNodeDoF_of_even heven', hdes_eq, hint_eq]
    have hK1ne : (K : ℝ) - 1 ≠ 0 := by
      have : (5 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    have hden_ne : (((K : ℝ) - 2) ^ 2 + 4) ≠ 0 := by positivity
    have hden_ne2 :
        (((K : ℝ) - 1) * ((K : ℝ) - 2) ^ 2 / 4 + ((K : ℝ) - 1)) ≠ 0 := by
      have h1 : 0 < (K : ℝ) - 1 := by
        have : (5 : ℝ) ≤ K := by exact_mod_cast hK
        linarith
      positivity
    field_simp [hK1ne, hden_ne, hden_ne2]
  · obtain ⟨m, hm⟩ := hodd
    have hm2 : 2 ≤ m := by omega
    have hK_eq : K = 2 * m + 1 := hm
    have hodd' : Odd K := ⟨m, hm⟩
    have hr_eq : r = m := by dsimp [r]; rw [halfLoad_def]; omega
    have hc_eq : c = K - 2 := by dsimp [c]; simp [Nat.not_even_iff_odd.mpr hodd']
    have hk2r : K - 2 * r = 1 := by omega
    have hk2r1 : K - 2 * r - 1 = 0 := by omega
    have hch1 : Nat.choose (K - 1) 1 = K - 1 := Nat.choose_one_right (K - 1)
    have hch0 : Nat.choose (K - 1) 0 = 1 := Nat.choose_zero_right (K - 1)
    have hdes_eq : desired = ((K : ℝ) - 1) * ((K : ℝ) - 2) := by
      dsimp [desired]
      rw [hk2r, hc_eq, hch1]
      push_cast [show 1 ≤ K by omega, show 2 ≤ K by omega]
      rfl
    have hint_eq : interf = 1 := by
      dsimp [interf]
      rw [hk2r1, hch0]
      norm_num
    rw [schemeNodeDoF_of_odd hodd', hdes_eq, hint_eq]

/-- Algebraic equivalence connecting `schemeSDoF K` to the closed-form upper bound
`achievableNDTBound K (halfLoad K)` for all $\mathsf{K} \ge 5$:
$(1 - \mathsf{r} / \mathsf{K}) / \mathrm{SDoF}_{\mathrm{scheme}}(\mathsf{K})$ equals
Eq. (12). -/
theorem one_sub_div_div_schemeSDoF_eq_achievableNDTBound {K : ℕ} (hK : 5 ≤ K) :
    (1 - (halfLoad K : ℝ) / (K : ℝ)) / schemeSDoF K =
      achievableNDTBound K (halfLoad K) := by
  have hKR : (5 : ℝ) ≤ K := by exact_mod_cast hK
  have hKne : (K : ℝ) ≠ 0 := by linarith
  rw [schemeSDoF_def]
  rcases Nat.even_or_odd K with heven | hodd
  · rw [schemeNodeDoF_of_even heven, achievableNDTBound_of_even heven]
    have hKm2 : (K : ℝ) - 2 ≠ 0 := by linarith
    field_simp [hKne, hKm2]
  · rw [schemeNodeDoF_of_odd hodd, achievableNDTBound_of_odd hodd]
    have hKm1 : (K : ℝ) - 1 ≠ 0 := by linarith
    have hKm2 : (K : ℝ) - 2 ≠ 0 := by linarith
    field_simp [hKne, hKm1, hKm2]

/-! ### 3. Corollary 1 (Eq. (12) < Eq. (13)), Line 344 Note -/

/-- **Corollary 1** (`isit2026_ver7.tex:333–347`): for every $\mathsf{K} \ge 5$ and
$\mathsf{r} = \lfloor (\mathsf{K} - 1) / 2 \rfloor$, the closed-form cooperative IA & ZF bound
Eq. (12) is strictly smaller than the non-cooperative converse lower bound Eq. (13). -/
theorem achievableNDTBound_lt_nonCoopConverseNDTBound {K : ℕ} (hK : 5 ≤ K) :
    achievableNDTBound K (halfLoad K) < nonCoopConverseNDTBound K (halfLoad K) := by
  have hKR : (5 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith
  have hr_le : halfLoad K < K := by rw [halfLoad_def]; omega
  have h1mr_pos : 0 < 1 - (halfLoad K : ℝ) / (K : ℝ) := by
    rw [sub_pos, div_lt_one hKpos]
    exact_mod_cast hr_le
  have hpref_pos : 0 < (1 / (K : ℝ)) * (1 - (halfLoad K : ℝ) / (K : ℝ)) := by positivity
  rw [nonCoopConverseNDTBound_def]
  rcases Nat.even_or_odd K with heven | hodd
  · obtain ⟨m, hm⟩ := heven
    have heven' : Even K := ⟨m, hm⟩
    have hK_eq : K = 2 * m := by omega
    have hr_eq : halfLoad K = m - 1 := by rw [halfLoad_def]; omega
    have hrR : (halfLoad K : ℝ) = ((K : ℝ) - 2) / 2 := by
      have hmR : (m : ℝ) = (K : ℝ) / 2 := by
        have : (K : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hK_eq
        linarith
      have h1m : 1 ≤ m := by omega
      rw [hr_eq, Nat.cast_sub h1m, Nat.cast_one, hmR]
      ring
    rw [achievableNDTBound_of_even heven']
    refine mul_lt_mul_of_pos_left ?_ hpref_pos
    rw [hrR]
    have hKm1 : 0 < (K : ℝ) - 1 := by linarith
    have hKm2 : 0 < (K : ℝ) - 2 := by linarith
    have hden1 : 0 < ((K : ℝ) - 2) ^ 2 := by positivity
    have hden2 : 0 < (((K : ℝ) - 2) / 2) * ((K : ℝ) - 1) := by positivity
    have hnum_lt :
        (1 + 4 / ((K : ℝ) - 2) ^ 2) * ((((K : ℝ) - 2) / 2) * ((K : ℝ) - 1)) <
          (((K : ℝ) - 2) * (((K : ℝ) - 2) / 2) + (K : ℝ) - 1) := by
      have hid1 :
          (1 + 4 / ((K : ℝ) - 2) ^ 2) * ((((K : ℝ) - 2) / 2) * ((K : ℝ) - 1)) =
            (((K : ℝ) - 2) * ((K : ℝ) - 1)) / 2 + 2 * ((K : ℝ) - 1) / ((K : ℝ) - 2) := by
        field_simp [hKm2.ne']
        ring
      have hid2 :
          ((K : ℝ) - 2) * (((K : ℝ) - 2) / 2) + (K : ℝ) - 1 =
            (((K : ℝ) - 2) * ((K : ℝ) - 1)) / 2 + ((K : ℝ) - 2) / 2 + 1 := by
        ring
      rw [hid1, hid2]
      have hK6 : (6 : ℝ) ≤ K := by
        have hm3 : 6 ≤ K := by omega
        exact_mod_cast hm3
      have hnum : 2 * ((K : ℝ) - 1) / ((K : ℝ) - 2) = 2 + 2 / ((K : ℝ) - 2) := by
        field_simp [hKm2.ne']
        ring
      have hlt2 : 2 / ((K : ℝ) - 2) < 1 := by
        rw [div_lt_one hKm2]
        linarith
      linarith
    have hlt_mul :
        (1 + 4 / ((K : ℝ) - 2) ^ 2) <
          (((K : ℝ) - 2) * (((K : ℝ) - 2) / 2) + (K : ℝ) - 1) /
            ((((K : ℝ) - 2) / 2) * ((K : ℝ) - 1)) := by
      rwa [lt_div_iff₀ hden2]
    exact hlt_mul
  · obtain ⟨m, hm⟩ := hodd
    have hodd' : Odd K := ⟨m, hm⟩
    have hr_eq : halfLoad K = m := by rw [halfLoad_def]; omega
    have hrR : (halfLoad K : ℝ) = ((K : ℝ) - 1) / 2 := by
      have hmR : (m : ℝ) = ((K : ℝ) - 1) / 2 := by
        have : (K : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
        linarith
      rw [hr_eq, hmR]
    rw [achievableNDTBound_of_odd hodd']
    refine mul_lt_mul_of_pos_left ?_ hpref_pos
    rw [hrR]
    have hKm1 : 0 < (K : ℝ) - 1 := by linarith
    have hKm2 : 0 < (K : ℝ) - 2 := by linarith
    have heval :
        (((K : ℝ) - 2) * (((K : ℝ) - 1) / 2) + (K : ℝ) - 1) /
            ((((K : ℝ) - 1) / 2) * ((K : ℝ) - 1)) =
          (K : ℝ) / ((K : ℝ) - 1) := by
      field_simp [hKm1.ne']
      ring
    rw [heval]
    have heq_lt :
        (1 + 1 / (((K : ℝ) - 1) * ((K : ℝ) - 2))) * ((K : ℝ) - 1) < (K : ℝ) := by
      have hid :
          (1 + 1 / (((K : ℝ) - 1) * ((K : ℝ) - 2))) * ((K : ℝ) - 1) =
            (K : ℝ) - 1 + 1 / ((K : ℝ) - 2) := by
        field_simp [hKm1.ne', hKm2.ne']
      rw [hid]
      have hlt1 : 1 / ((K : ℝ) - 2) < 1 := by
        rw [div_lt_one hKm2]
        linarith
      linarith
    exact (lt_div_iff₀ hKm1).mpr heq_lt

/-- The expression printed in line 344 of `isit2026_ver7.tex` for odd $\mathsf{K}$:
$\frac{1}{\mathsf{K}(\mathsf{K}-1)}\left(1 - \frac{\mathsf{r}}{\mathsf{K}}\right)$. -/
def oddKSimplifiedErratum (K r : ℕ) : ℝ :=
  (1 / ((K : ℝ) * ((K : ℝ) - 1))) * (1 - (r : ℝ) / (K : ℝ))

lemma oddKSimplifiedErratum_def (K r : ℕ) :
    oddKSimplifiedErratum K r = (1 / ((K : ℝ) * ((K : ℝ) - 1))) * (1 - (r : ℝ) / (K : ℝ)) := by
  rfl

/-- Exact evaluation of Eq. (13) for odd $\mathsf{K}$ and
$\mathsf{r} = \lfloor (\mathsf{K} - 1) / 2 \rfloor = (\mathsf{K} - 1) / 2$:
$$\frac{1}{\mathsf{K}}\left(1 - \frac{\mathsf{r}}{\mathsf{K}}\right) \cdot
\frac{\mathsf{K}}{\mathsf{K} - 1},$$
which differs by a factor of $\mathsf{K}$ from line 344 of `isit2026_ver7.tex`. -/
theorem nonCoopConverseNDTBound_of_odd_halfLoad {K : ℕ} (hK : 3 ≤ K) (hodd : Odd K) :
    nonCoopConverseNDTBound K (halfLoad K) =
      (1 / (K : ℝ)) * (1 - (halfLoad K : ℝ) / (K : ℝ)) * ((K : ℝ) / ((K : ℝ) - 1)) := by
  obtain ⟨m, hm⟩ := hodd
  have hr_eq : halfLoad K = m := by rw [halfLoad_def]; omega
  have hrR : (halfLoad K : ℝ) = ((K : ℝ) - 1) / 2 := by
    have : (K : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
    rw [hr_eq]
    linarith
  have hKm1 : (K : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  rw [nonCoopConverseNDTBound_def, hrR]
  congr 1
  field_simp [hKm1]
  ring

/-- The literal expression printed at line 344 of `isit2026_ver7.tex` is strictly smaller than
the achievable cooperative bound Eq. (12) for every odd $\mathsf{K} \ge 3$ (and
strictly smaller than Eq. (13) itself). -/
theorem oddKSimplifiedErratum_lt_achievableNDTBound {K : ℕ} (hK : 3 ≤ K) (hodd : Odd K) :
    oddKSimplifiedErratum K (halfLoad K) < achievableNDTBound K (halfLoad K) := by
  have hKR : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith
  have hr_lt : halfLoad K < K := by rw [halfLoad_def]; omega
  have h1mr_pos : 0 < 1 - (halfLoad K : ℝ) / (K : ℝ) := by
    rw [sub_pos, div_lt_one hKpos]
    exact_mod_cast hr_lt
  rw [oddKSimplifiedErratum_def, achievableNDTBound_of_odd hodd]
  have hKm1 : 0 < (K : ℝ) - 1 := by linarith
  have hKm2 : 0 < (K : ℝ) - 2 := by linarith
  have hstep1 : 1 / ((K : ℝ) * ((K : ℝ) - 1)) < 1 / (K : ℝ) := by
    refine one_div_lt_one_div_of_lt hKpos ?_
    nlinarith
  have hstep2 : (1 / (K : ℝ)) < (1 / (K : ℝ)) * (1 + 1 / (((K : ℝ) - 1) * ((K : ℝ) - 2))) := by
    have hpos : 0 < 1 / (((K : ℝ) - 1) * ((K : ℝ) - 2)) := by positivity
    have hk1pos : 0 < 1 / (K : ℝ) := by positivity
    nlinarith
  have hstep : 1 / ((K : ℝ) * ((K : ℝ) - 1)) <
      (1 / (K : ℝ)) * (1 + 1 / (((K : ℝ) - 1) * ((K : ℝ) - 2))) := hstep1.trans hstep2
  have hmul := mul_lt_mul_of_pos_right hstep h1mr_pos
  linarith

theorem oddKSimplifiedErratum_lt_nonCoopConverseNDTBound {K : ℕ} (hK : 3 ≤ K) (hodd : Odd K) :
    oddKSimplifiedErratum K (halfLoad K) < nonCoopConverseNDTBound K (halfLoad K) := by
  have hKR : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith
  have hr_lt : halfLoad K < K := by rw [halfLoad_def]; omega
  have h1mr_pos : 0 < 1 - (halfLoad K : ℝ) / (K : ℝ) := by
    rw [sub_pos, div_lt_one hKpos]
    exact_mod_cast hr_lt
  rw [oddKSimplifiedErratum_def, nonCoopConverseNDTBound_of_odd_halfLoad hK hodd]
  have hKm1 : 0 < (K : ℝ) - 1 := by linarith
  have hratio : 1 / ((K : ℝ) * ((K : ℝ) - 1)) <
      (1 / (K : ℝ)) * ((K : ℝ) / ((K : ℝ) - 1)) := by
    have heq : (1 / (K : ℝ)) * ((K : ℝ) / ((K : ℝ) - 1)) = 1 / ((K : ℝ) - 1) := by
      field_simp [hKpos.ne', hKm1.ne']
    rw [heq]
    refine one_div_lt_one_div_of_lt hKm1 ?_
    nlinarith
  have hmul := mul_lt_mul_of_pos_right hratio h1mr_pos
  linarith

end Papers.arxiv_2601_11844
