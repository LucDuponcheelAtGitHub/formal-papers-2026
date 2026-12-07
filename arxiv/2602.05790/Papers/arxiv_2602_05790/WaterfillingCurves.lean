module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Harbuzova, Or Ordentlich, Yury
   Polyanskiy, "Price of metric universality in vector quantization is at most 0.11 bit",
   arXiv:2602.05790 (v1), https://arxiv.org/abs/2602.05790. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05790.Defs
import Mathlib.Topology.Order.IntermediateValue

/-!
# Implicit Waterfilling Rate-Distortion Curves

This module formalizes the implicit waterfilling distortion-rate and rate-distortion curves from
`arXiv:2602.05790v2` under standard Lean axioms:

* Permutation invariance of the parametric waterfilling and random-coding curves.
* Implicit waterfilling level of rate `wfLevelOfRate`, vector curve `wfDistortionVec`, matrix curve
  `wfDistortion` ($\mathbf{D}_{\mathrm{wf}}(R, \Sigma_X)$), and the reverse-waterfilling inequality
  `wfDistortionVec_le_avg_weighted` (`intro.tex`, lines 176–180).
* Implicit waterfilling level of distortion `wfLevelOfDistortion` and rate curve `wfRate`
  ($\mathbf{R}_{\mathrm{wf}}(\lambda, D)$), including permutation invariance and scale invariance
  `wfRate_smul`.

## Main declarations

* `Papers.arxiv_2602_05790.wfLevelOfRate`
* `Papers.arxiv_2602_05790.wfDistortionVec`
* `Papers.arxiv_2602_05790.wfDistortionVec_le_avg_weighted`
* `Papers.arxiv_2602_05790.wfDistortion`
* `Papers.arxiv_2602_05790.wfLevelOfDistortion`
* `Papers.arxiv_2602_05790.wfRate`
* `Papers.arxiv_2602_05790.wfRate_smul`

## Source correspondence

* `intro.tex` (`\label{eq:wf_cruve}`,
  lines 176–180).
* `worst_case_gap.tex` (`\label{eq:wf_rd_worst}`, lines 11–14).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_05790

open Matrix Real BigOperators

/-! ### Permutation Invariance of Parametric Curves -/

theorem wfDistortionParam_comp_equiv {n : ℕ} (lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (t : ℝ) :
    wfDistortionParam (lam ∘ σ) t = wfDistortionParam lam t := by
  simp only [wfDistortionParam_apply, Function.comp_apply]
  congr 1
  exact Equiv.sum_comp σ fun i ↦ min (lam i) t

theorem wfRateParam_comp_equiv {n : ℕ} (lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (t : ℝ) :
    wfRateParam (lam ∘ σ) t = wfRateParam lam t := by
  simp only [wfRateParam_apply, Function.comp_apply]
  congr 1
  exact Equiv.sum_comp σ fun i ↦ max 0 (Real.logb 2 (lam i / t))

theorem rcDistortionParam_comp_equiv {n : ℕ} (lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (T : ℝ) :
    rcDistortionParam (lam ∘ σ) T = rcDistortionParam lam T := by
  simp only [rcDistortionParam_apply, Function.comp_apply]
  congr 1
  exact Equiv.sum_comp σ fun i ↦ lam i / (1 + lam i * T)

theorem rcRateParam_comp_equiv {n : ℕ} (lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (T : ℝ) :
    rcRateParam (lam ∘ σ) T = rcRateParam lam T := by
  simp only [rcRateParam_apply, Function.comp_apply]
  congr 1
  exact Equiv.sum_comp σ fun i ↦ Real.logb 2 (1 + lam i * T)

theorem rcDistortionVecParam_comp_equiv {n : ℕ} (lam V : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (T : ℝ) :
    rcDistortionVecParam (lam ∘ σ) (V ∘ σ) T = rcDistortionVecParam lam V T := by
  simp only [rcDistortionVecParam_apply, Function.comp_apply]
  congr 1
  exact Equiv.sum_comp σ fun i ↦ V i ^ 2 * lam i / (1 + lam i * T)

/-! ### Internal Helpers -/

private lemma continuousOn_sum_fin {n : ℕ} {s : Set ℝ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i : Fin n, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i : Fin n, f i x) s := by
  suffices ∀ u : Finset (Fin n), ContinuousOn (fun x ↦ ∑ i ∈ u, f i x) s from this Finset.univ
  intro u
  classical
  induction u using Finset.induction_on with
  | empty => intro x _; simpa using continuousWithinAt_const
  | @insert a u ha ih =>
    intro x hx
    simp only [Finset.sum_insert ha]
    exact continuous_add.continuousAt.comp_continuousWithinAt ((hf a x hx).prodMk (ih x hx))

private lemma logb_two_eq_div (x : ℝ) : Real.logb 2 x = Real.log x / Real.log 2 := rfl

private lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma logb_two_nonpos_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.logb 2 x ≤ 0 := by
  rw [logb_two_eq_div]
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp
  · exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hpos.le hx1) log_two_pos'.le

private lemma logb_two_pos_of_one_lt {x : ℝ} (hx : 1 < x) : 0 < Real.logb 2 x := by
  rw [logb_two_eq_div]
  exact div_pos (Real.log_pos hx) log_two_pos'

private lemma logb_two_strictMonoOn : StrictMonoOn (Real.logb 2) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [logb_two_eq_div, logb_two_eq_div]
  exact div_lt_div_of_pos_right (Real.log_lt_log hx hxy) log_two_pos'

private lemma exists_pos_of_sum_pos {n : ℕ} {lam : Fin n → ℝ} (hpos : 0 < ∑ i : Fin n, lam i) :
    ∃ i₀ : Fin n, 0 < lam i₀ := by
  by_contra! hle
  have : ∑ i : Fin n, lam i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hle i
  linarith

/-! ### Implicit Waterfilling Distortion of Rate -/

private lemma wfRateParam_strictAnti_of_pos {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hlt : t₁ < t₂)
    (hrate : 0 < wfRateParam lam t₁) :
    wfRateParam lam t₂ < wfRateParam lam t₁ := by
  have ht₂ : 0 < t₂ := lt_trans ht₁ hlt
  have hn_pos : 0 < (2 * (n : ℝ)) := by positivity
  rw [wfRateParam_apply] at hrate ⊢
  rw [wfRateParam_apply]
  refine mul_lt_mul_of_pos_left ?_ (one_div_pos.mpr hn_pos)
  have hex : ∃ i₀ : Fin n, 0 < max 0 (Real.logb 2 (lam i₀ / t₁)) := by
    by_contra! hall
    have hsum : ∑ i : Fin n, max 0 (Real.logb 2 (lam i / t₁)) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ hall i
    have hprod : 1 / (2 * (n : ℝ)) * ∑ i : Fin n, max 0 (Real.logb 2 (lam i / t₁)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hsum
    linarith
  rcases hex with ⟨i₀, hi₀⟩
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · refine max_le_max_left 0 ?_
    rcases eq_or_lt_of_le (hlam i) with h0 | hpos_i
    · simp [← h0]
    · exact (logb_two_strictMonoOn (div_pos hpos_i ht₂) (div_pos hpos_i ht₁)
        (div_lt_div_of_pos_left hpos_i ht₁ hlt)).le
  · have hlog_pos : 0 < Real.logb 2 (lam i₀ / t₁) := by
      by_contra! hle
      simp [max_eq_left hle] at hi₀
    have hli₀ : 0 < lam i₀ := by
      by_contra! hle
      have h0 : lam i₀ = 0 := le_antisymm hle (hlam i₀)
      simp [h0] at hlog_pos
    have hstrict : Real.logb 2 (lam i₀ / t₂) < Real.logb 2 (lam i₀ / t₁) :=
      logb_two_strictMonoOn (div_pos hli₀ ht₂) (div_pos hli₀ ht₁)
        (div_lt_div_of_pos_left hli₀ ht₁ hlt)
    rw [max_eq_right hlog_pos.le]
    exact max_lt hlog_pos hstrict

/-- Existence and uniqueness of the waterfilling level $t = t_{\mathrm{wf}}(\lambda, R) > 0$
solving $R_{\mathrm{wf}}(\lambda, t) = R$ for $R > 0$ and $\sum_i \lambda_i > 0$. -/
theorem existsUnique_wfLevelOfRate {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hpos : 0 < ∑ i, lam i) {R : ℝ} (hR : 0 < R) :
    ∃! t : ℝ, 0 < t ∧ wfRateParam lam t = R := by
  obtain ⟨i₀, hi₀⟩ := exists_pos_of_sum_pos hpos
  set t_hi : ℝ := ∑ i : Fin n, lam i
  set t_lo : ℝ := lam i₀ * (2 : ℝ) ^ (-(2 * (n : ℝ) * R))
  have ht_lo_pos : 0 < t_lo := mul_pos hi₀ (Real.rpow_pos_of_pos (by norm_num) _)
  have ht_hi_pos : 0 < t_hi := hpos
  have hlo_le_hi : t_lo ≤ t_hi := by
    have hrpow_le : (2 : ℝ) ^ (-(2 * (n : ℝ) * R)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
        have : 0 ≤ 2 * (n : ℝ) * R := by positivity
        linarith)
    have h1 : t_lo ≤ lam i₀ := by
      simpa [t_lo] using mul_le_mul_of_nonneg_left hrpow_le hi₀.le
    have h2 : lam i₀ ≤ t_hi :=
      Finset.single_le_sum (fun j _ ↦ hlam j) (Finset.mem_univ i₀)
    exact le_trans h1 h2
  have hcont : ContinuousOn (wfRateParam lam) (Set.Icc t_lo t_hi) := by
    rw [wfRateParam_def]
    have hsum_cont : ContinuousOn
        (fun t : ℝ ↦ ∑ i : Fin n, max 0 (Real.logb 2 (lam i / t))) (Set.Icc t_lo t_hi) := by
      refine continuousOn_sum_fin fun i ↦ ?_
      have hinner : ContinuousOn (fun t : ℝ ↦ Real.logb 2 (lam i / t)) (Set.Icc t_lo t_hi) := by
        rcases eq_or_lt_of_le (hlam i) with h0 | hli
        · have hzero : (fun t : ℝ ↦ Real.logb 2 (lam i / t)) = fun _ ↦ 0 := by
            ext t; simp [← h0]
          rw [hzero]; exact continuousOn_const
        · intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le ht_lo_pos ht.1
          have hdiv_ne : lam i / t ≠ 0 := (div_pos hli ht_pos).ne'
          have hdiv_c : ContinuousWithinAt (fun t : ℝ ↦ lam i / t) (Set.Icc t_lo t_hi) t :=
            (continuousAt_const.div continuousAt_id ht_pos.ne').continuousWithinAt
          exact ((Real.continuousAt_log hdiv_ne).div_const (Real.log 2)).comp_continuousWithinAt
            hdiv_c
      intro t ht
      exact continuous_max.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_const.prodMk (hinner t ht))
    intro t ht
    exact continuous_mul.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_const.prodMk (hsum_cont t ht))
  have h_at_hi : wfRateParam lam t_hi = 0 := by
    rw [wfRateParam_apply]
    have hsum0 : ∑ i : Fin n, max 0 (Real.logb 2 (lam i / t_hi)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ max_eq_left ?_
      apply logb_two_nonpos_of_le_one (div_nonneg (hlam i) ht_hi_pos.le)
      rw [div_le_one ht_hi_pos]
      exact Finset.single_le_sum (fun j _ ↦ hlam j) (Finset.mem_univ i)
    simp [hsum0]
  have h_at_lo : R ≤ wfRateParam lam t_lo := by
    rw [wfRateParam_apply]
    have hterm : 2 * (n : ℝ) * R ≤ ∑ i : Fin n, max 0 (Real.logb 2 (lam i / t_lo)) := by
      have hsingle : 2 * (n : ℝ) * R ≤ max 0 (Real.logb 2 (lam i₀ / t_lo)) := by
        have hratio : lam i₀ / t_lo = (2 : ℝ) ^ (2 * (n : ℝ) * R) := by
          simp only [t_lo, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          field_simp [hi₀.ne']
        rw [hratio, Real.logb_rpow (by norm_num) (by norm_num)]
        exact le_max_right 0 _
      have hle_sum : max (0 : ℝ) (Real.logb 2 (lam i₀ / t_lo)) ≤
          ∑ i : Fin n, max (0 : ℝ) (Real.logb 2 (lam i / t_lo)) :=
        Finset.single_le_sum (fun i _ ↦ le_max_left (0 : ℝ) (Real.logb 2 (lam i / t_lo)))
          (Finset.mem_univ i₀)
      exact le_trans hsingle hle_sum
    have hn_ne : (2 * (n : ℝ)) ≠ 0 := by positivity
    calc
      R = 1 / (2 * (n : ℝ)) * (2 * (n : ℝ) * R) := by field_simp [hn_ne]
      _ ≤ 1 / (2 * (n : ℝ)) * ∑ i : Fin n, max 0 (Real.logb 2 (lam i / t_lo)) :=
        mul_le_mul_of_nonneg_left hterm (by positivity)
  have hmem : R ∈ Set.Icc (wfRateParam lam t_hi) (wfRateParam lam t_lo) := by
    rw [h_at_hi]; exact ⟨hR.le, h_at_lo⟩
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc' hlo_le_hi hcont hmem
  refine ⟨t, ⟨lt_of_lt_of_le ht_lo_pos ht_mem.1, ht_eq⟩, ?_⟩
  rintro t' ⟨ht'_pos, ht'_eq⟩
  rcases lt_trichotomy t' t with hlt | rfl | hgt
  · have := wfRateParam_strictAnti_of_pos hn hlam ht'_pos hlt (by linarith)
    linarith
  · rfl
  · have := wfRateParam_strictAnti_of_pos hn hlam (lt_of_lt_of_le ht_lo_pos ht_mem.1) hgt
      (by linarith)
    linarith

/-- Implicit waterfilling level $t_{\mathrm{wf}}(\lambda, R)$. -/
noncomputable def wfLevelOfRate {n : ℕ} (lam : Fin n → ℝ) (R : ℝ) : ℝ :=
  if h : 0 < n ∧ (∀ i, 0 ≤ lam i) ∧ 0 < ∑ i, lam i ∧ 0 < R then
    Classical.choose (existsUnique_wfLevelOfRate h.1 h.2.1 h.2.2.1 h.2.2.2)
  else
    max 0 (∑ i, lam i)

private lemma wfLevelOfRate_eq_choose {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hpos : 0 < ∑ i, lam i) {R : ℝ} (hR : 0 < R) :
    wfLevelOfRate lam R = Classical.choose (existsUnique_wfLevelOfRate hn hlam hpos hR) :=
  dite_eq_left_of_eq_true (eq_true ⟨hn, hlam, hpos, hR⟩)

theorem wfLevelOfRate_pos {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hpos : 0 < ∑ i, lam i) {R : ℝ} (hR : 0 < R) :
    0 < wfLevelOfRate lam R := by
  rw [wfLevelOfRate_eq_choose hn hlam hpos hR]
  exact (Classical.choose_spec (existsUnique_wfLevelOfRate hn hlam hpos hR)).1.1

theorem wfRateParam_wfLevelOfRate {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hpos : 0 < ∑ i, lam i) {R : ℝ} (hR : 0 < R) :
    wfRateParam lam (wfLevelOfRate lam R) = R := by
  rw [wfLevelOfRate_eq_choose hn hlam hpos hR]
  exact (Classical.choose_spec (existsUnique_wfLevelOfRate hn hlam hpos hR)).1.2

theorem wfLevelOfRate_eq_of_wfRateParam_eq {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hpos : 0 < ∑ i, lam i) {R t : ℝ} (hR : 0 < R)
    (ht : 0 < t) (heq : wfRateParam lam t = R) :
    wfLevelOfRate lam R = t := by
  rw [wfLevelOfRate_eq_choose hn hlam hpos hR]
  exact ((Classical.choose_spec (existsUnique_wfLevelOfRate hn hlam hpos hR)).2 t ⟨ht, heq⟩).symm

theorem wfLevelOfRate_comp_equiv {n : ℕ} (lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (R : ℝ) :
    wfLevelOfRate (lam ∘ σ) R = wfLevelOfRate lam R := by
  have hsum : ∑ i : Fin n, (lam ∘ σ) i = ∑ i : Fin n, lam i := Equiv.sum_comp σ lam
  by_cases h : 0 < n ∧ (∀ i, 0 ≤ lam i) ∧ 0 < ∑ i, lam i ∧ 0 < R
  · rcases h with ⟨hn, hlam, hpos, hR⟩
    have hlam' : ∀ i, 0 ≤ (lam ∘ σ) i := fun i ↦ hlam (σ i)
    have hpos' : 0 < ∑ i, (lam ∘ σ) i := by rw [hsum]; exact hpos
    refine wfLevelOfRate_eq_of_wfRateParam_eq hn hlam' hpos' hR
      (wfLevelOfRate_pos hn hlam hpos hR) ?_
    rw [wfRateParam_comp_equiv, wfRateParam_wfLevelOfRate hn hlam hpos hR]
  · have h' : ¬(0 < n ∧ (∀ i, 0 ≤ (lam ∘ σ) i) ∧ 0 < ∑ i, (lam ∘ σ) i ∧ 0 < R) := by
      intro hc
      refine h ⟨hc.1, fun i ↦ ?_, by rw [← hsum]; exact hc.2.2.1, hc.2.2.2⟩
      simpa using hc.2.1 (σ.symm i)
    have hd1 : wfLevelOfRate (lam ∘ σ) R = max 0 (∑ i, (lam ∘ σ) i) :=
      dite_eq_right_of_eq_false (eq_false h')
    have hd2 : wfLevelOfRate lam R = max 0 (∑ i, lam i) :=
      dite_eq_right_of_eq_false (eq_false h)
    rw [hd1, hd2, hsum]

/-- Implicit waterfilling distortion $\mathbf{D}_{\mathrm{wf}}(R, \lambda)$ on a spectrum vector
`lam`. -/
noncomputable def wfDistortionVec {n : ℕ} (lam : Fin n → ℝ) (R : ℝ) : ℝ :=
  wfDistortionParam lam (wfLevelOfRate lam R)

theorem wfDistortionVec_def {n : ℕ} (lam : Fin n → ℝ) (R : ℝ) :
    wfDistortionVec lam R = wfDistortionParam lam (wfLevelOfRate lam R) := by
  rfl

theorem wfDistortionVec_comp_equiv {n : ℕ} (lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (R : ℝ) :
    wfDistortionVec (lam ∘ σ) R = wfDistortionVec lam R := by
  rw [wfDistortionVec_def, wfDistortionVec_def, wfLevelOfRate_comp_equiv,
    wfDistortionParam_comp_equiv]

theorem wfDistortionVec_of_rate_nonpos {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {R : ℝ} (hR : R ≤ 0) :
    wfDistortionVec lam R = (1 / (n : ℝ)) * ∑ i : Fin n, lam i := by
  have hnot : ¬(0 < n ∧ (∀ i, 0 ≤ lam i) ∧ 0 < ∑ i, lam i ∧ 0 < R) := by
    intro hc; linarith [hc.2.2.2]
  have hsum_nn : 0 ≤ ∑ i : Fin n, lam i := Finset.sum_nonneg fun i _ ↦ hlam i
  have hlev : wfLevelOfRate lam R = ∑ i : Fin n, lam i := by
    rw [show wfLevelOfRate lam R = max 0 (∑ i, lam i) from
      dite_eq_right_of_eq_false (eq_false hnot)]
    exact max_eq_right hsum_nn
  rw [wfDistortionVec_def, hlev, wfDistortionParam_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ min_eq_left ?_
  exact Finset.single_le_sum (fun j _ ↦ hlam j) (Finset.mem_univ i)

theorem wfDistortionVec_of_sum_eq_zero {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hsum : ∑ i : Fin n, lam i = 0) (R : ℝ) :
    wfDistortionVec lam R = 0 := by
  have hnot : ¬(0 < n ∧ (∀ i, 0 ≤ lam i) ∧ 0 < ∑ i, lam i ∧ 0 < R) := by
    intro hc; linarith [hc.2.2.1]
  have hlev : wfLevelOfRate lam R = 0 := by
    rw [show wfLevelOfRate lam R = max 0 (∑ i, lam i) from
      dite_eq_right_of_eq_false (eq_false hnot), hsum, max_self]
  have hall0 : ∀ i : Fin n, lam i = 0 :=
    fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hlam j).mp hsum i (Finset.mem_univ i)
  simp [wfDistortionVec_def, hlev, wfDistortionParam_apply, hall0]

/-- Reverse-waterfilling inequality (`intro.tex`, lines 176–180): for any per-coordinate
distortions $D_i > 0$ satisfying $\frac{1}{2n}\sum_{i=1}^n \max\{0, \log_2(1/D_i)\} \le R$, we have
$\mathbf{D}_{\mathrm{wf}}(R, \lambda) \le \frac{1}{n}\sum_{i=1}^n \lambda_i D_i$. -/
theorem wfDistortionVec_le_avg_weighted {n : ℕ} (hn : 0 < n) {lam D : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hD : ∀ i, 0 < D i) {R : ℝ}
    (hRate : (1 / (2 * (n : ℝ))) * ∑ i : Fin n, max 0 (Real.logb 2 (1 / D i)) ≤ R) :
    wfDistortionVec lam R ≤ (1 / (n : ℝ)) * ∑ i : Fin n, lam i * D i := by
  have hRate_nn : 0 ≤ R := by
    refine le_trans ?_ hRate
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ le_max_left 0 _)
  have hsum_nn : 0 ≤ ∑ i : Fin n, lam i := Finset.sum_nonneg fun i _ ↦ hlam i
  rcases eq_or_lt_of_le hsum_nn with hsum0 | hsum_pos
  · rw [wfDistortionVec_of_sum_eq_zero hlam hsum0.symm]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i) (hD i).le)
  rcases eq_or_lt_of_le hRate_nn with rfl | hR_pos
  · rw [wfDistortionVec_of_rate_nonpos hlam le_rfl]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    have hsum_max0 : ∑ j : Fin n, max (0 : ℝ) (Real.logb 2 (1 / D j)) ≤ 0 := by
      have hn_pos : 0 < 1 / (2 * (n : ℝ)) := by positivity
      by_contra! hgt
      linarith [mul_pos hn_pos hgt]
    have hle_single : max (0 : ℝ) (Real.logb 2 (1 / D i)) ≤
        ∑ j : Fin n, max (0 : ℝ) (Real.logb 2 (1 / D j)) :=
      Finset.single_le_sum (fun j _ ↦ le_max_left (0 : ℝ) (Real.logb 2 (1 / D j)))
        (Finset.mem_univ i)
    have hmax_i : max (0 : ℝ) (Real.logb 2 (1 / D i)) = 0 :=
      le_antisymm (le_trans hle_single hsum_max0) (le_max_left 0 _)
    have hDi_ge : 1 ≤ D i := by
      by_contra! hlt
      have hgt1 : 1 < 1 / D i := (one_lt_div (hD i)).mpr hlt
      have hpos_log : 0 < Real.logb 2 (1 / D i) := logb_two_pos_of_one_lt hgt1
      have : 0 < max (0 : ℝ) (Real.logb 2 (1 / D i)) := lt_of_lt_of_le hpos_log (le_max_right _ _)
      linarith
    nlinarith [hlam i]
  · set t := wfLevelOfRate lam R
    have ht_pos : 0 < t := wfLevelOfRate_pos hn hlam hsum_pos hR_pos
    have hR_eq : wfRateParam lam t = R := wfRateParam_wfLevelOfRate hn hlam hsum_pos hR_pos
    rw [wfDistortionVec_def, wfDistortionParam_apply]
    set u : Fin n → ℝ := fun i ↦ min (D i) 1
    have hu_pos : ∀ i, 0 < u i := fun i ↦ lt_min (hD i) zero_lt_one
    have hu_le1 : ∀ i, u i ≤ 1 := fun i ↦ min_le_right _ _
    have hu_le_D : ∀ i, u i ≤ D i := fun i ↦ min_le_left _ _
    have hmax_u : ∀ i, max 0 (Real.logb 2 (1 / D i)) = -Real.log (u i) / Real.log 2 := by
      intro i
      by_cases hDi1 : D i ≤ 1
      · have hui : u i = D i := min_eq_left hDi1
        have h1ge : 1 ≤ 1 / D i := (one_le_div (hD i)).mpr hDi1
        have hnn : 0 ≤ Real.logb 2 (1 / D i) := by
          rw [logb_two_eq_div]
          exact div_nonneg (Real.log_nonneg h1ge) log_two_pos'.le
        rw [max_eq_right hnn, logb_two_eq_div, one_div, Real.log_inv, hui]
      · push Not at hDi1
        have hui : u i = 1 := min_eq_right hDi1.le
        have h1le : 1 / D i ≤ 1 := div_le_one_of_le₀ hDi1.le (hD i).le
        rw [max_eq_left (logb_two_nonpos_of_le_one (by positivity) h1le), hui, Real.log_one,
          neg_zero, zero_div]
    have hpt : ∀ i : Fin n,
        min (lam i) t - lam i * u i ≤
          t * Real.log 2 *
            (max 0 (Real.logb 2 (1 / D i)) - max 0 (Real.logb 2 (lam i / t))) := by
      intro i
      have hlog2 := log_two_pos'
      by_cases hlt : t < lam i
      · have hli_pos : 0 < lam i := lt_trans ht_pos hlt
        have hmin_eq : min (lam i) t = t := min_eq_right hlt.le
        have hmax_lam : max 0 (Real.logb 2 (lam i / t)) = Real.log (lam i / t) / Real.log 2 := by
          rw [max_eq_right (logb_two_pos_of_one_lt ((one_lt_div ht_pos).mpr hlt)).le,
            logb_two_eq_div]
        have hx_pos : 0 < lam i * u i / t := div_pos (mul_pos hli_pos (hu_pos i)) ht_pos
        have hln : Real.log (lam i * u i / t) ≤ lam i * u i / t - 1 :=
          Real.log_le_sub_one_of_pos hx_pos
        have hrhs : t * Real.log 2 *
            (max 0 (Real.logb 2 (1 / D i)) - max 0 (Real.logb 2 (lam i / t))) =
            -t * Real.log (lam i * u i / t) := by
          rw [hmax_u i, hmax_lam, Real.log_div hli_pos.ne' ht_pos.ne',
            Real.log_div (mul_pos hli_pos (hu_pos i)).ne' ht_pos.ne',
            Real.log_mul hli_pos.ne' (hu_pos i).ne']
          field_simp [hlog2.ne']
          ring
        have hmul := mul_le_mul_of_nonneg_left hln ht_pos.le
        have hcalc : t * (lam i * u i / t - 1) = lam i * u i - t := by
          field_simp [ht_pos.ne']
        rw [hmin_eq, hrhs]
        linarith
      · push Not at hlt
        have hmin_eq : min (lam i) t = lam i := min_eq_left hlt
        have hmax_lam : max 0 (Real.logb 2 (lam i / t)) = 0 :=
          max_eq_left (logb_two_nonpos_of_le_one (div_nonneg (hlam i) ht_pos.le)
            ((div_le_one ht_pos).mpr hlt))
        have hrhs : t * Real.log 2 *
            (max 0 (Real.logb 2 (1 / D i)) - max 0 (Real.logb 2 (lam i / t))) =
            -t * Real.log (u i) := by
          rw [hmax_u i, hmax_lam, sub_zero]
          field_simp [hlog2.ne']
        have hln : Real.log (u i) ≤ u i - 1 := Real.log_le_sub_one_of_pos (hu_pos i)
        have h1 : lam i * (1 - u i) ≤ t * (1 - u i) :=
          mul_le_mul_of_nonneg_right hlt (by linarith [hu_le1 i])
        have h2 : t * (1 - u i) ≤ -t * Real.log (u i) := by
          have := mul_le_mul_of_nonneg_left hln ht_pos.le
          linarith
        rw [hmin_eq, hrhs]
        linarith
    have hpt_D : ∀ i : Fin n,
        min (lam i) t - lam i * D i ≤
          t * Real.log 2 *
            (max 0 (Real.logb 2 (1 / D i)) - max 0 (Real.logb 2 (lam i / t))) := by
      intro i
      have hle : lam i * u i ≤ lam i * D i := mul_le_mul_of_nonneg_left (hu_le_D i) (hlam i)
      linarith [hpt i]
    have hsum_pt := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt_D i
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_pt
    have hrate_sum : ∑ i : Fin n, max 0 (Real.logb 2 (1 / D i)) ≤
        ∑ i : Fin n, max 0 (Real.logb 2 (lam i / t)) := by
      have hle : (1 / (2 * (n : ℝ))) * ∑ i : Fin n, max 0 (Real.logb 2 (1 / D i)) ≤
          wfRateParam lam t := by
        rwa [hR_eq]
      rw [wfRateParam_apply] at hle
      have hn_pos : 0 < 1 / (2 * (n : ℝ)) := by positivity
      exact le_of_mul_le_mul_left hle hn_pos
    have hdiff_nonpos :
        t * Real.log 2 *
          (∑ i : Fin n, max 0 (Real.logb 2 (1 / D i)) -
            ∑ i : Fin n, max 0 (Real.logb 2 (lam i / t))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht_pos.le log_two_pos'.le) (by linarith)
    have hsum_le : ∑ i : Fin n, min (lam i) t ≤ ∑ i : Fin n, lam i * D i := by linarith
    exact mul_le_mul_of_nonneg_left hsum_le (by positivity)

/-- Implicit waterfilling distortion $\mathbf{D}_{\mathrm{wf}}(R, \Sigma_X)$ on a matrix
$\Sigma_X$. -/
noncomputable def wfDistortion {n : ℕ} (R : ℝ) (SigmaX : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  wfDistortionVec (symmSpectrum SigmaX) R

theorem wfDistortion_def {n : ℕ} (R : ℝ) (SigmaX : Matrix (Fin n) (Fin n) ℝ) :
    wfDistortion R SigmaX = wfDistortionVec (symmSpectrum SigmaX) R := by
  rfl

theorem wfDistortion_orthogonal_diagonal {n : ℕ} (R : ℝ) {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ) :
    wfDistortion R (U * Matrix.diagonal lam * Uᵀ) = wfDistortionVec lam R := by
  obtain ⟨σ, hσ⟩ := exists_perm_symmSpectrum_orthogonal_diagonal hU lam
  have heq : symmSpectrum (U * Matrix.diagonal lam * Uᵀ) = lam ∘ σ := funext hσ
  rw [wfDistortion_def, heq, wfDistortionVec_comp_equiv]

theorem wfDistortion_of_rate_nonpos {n : ℕ} {SigmaX : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : SigmaX.PosSemidef) {R : ℝ} (hR : R ≤ 0) :
    wfDistortion R SigmaX = (1 / (n : ℝ)) * SigmaX.trace := by
  rw [wfDistortion_def, wfDistortionVec_of_rate_nonpos (symmSpectrum_nonneg hSigma) hR,
    sum_symmSpectrum_eq_trace hSigma.isHermitian]

/-! ### Implicit Waterfilling Rate of Distortion (`\RRwf(\lambda, D)`) -/

private lemma wfDistortionParam_strictMono_of_lt_mean {n : ℕ} {lam : Fin n → ℝ}
    {t₁ t₂ : ℝ} (hlt : t₁ < t₂)
    (hd : wfDistortionParam lam t₁ < (1 / (n : ℝ)) * ∑ i : Fin n, lam i) :
    wfDistortionParam lam t₁ < wfDistortionParam lam t₂ := by
  rw [wfDistortionParam_apply] at hd ⊢
  rw [wfDistortionParam_apply]
  have hex : ∃ i₀ : Fin n, min (lam i₀) t₁ < lam i₀ := by
    by_contra! hall
    have hsum : ∑ i : Fin n, min (lam i) t₁ = ∑ i : Fin n, lam i :=
      Finset.sum_congr rfl fun i _ ↦ le_antisymm (min_le_left _ _) (hall i)
    rw [hsum] at hd
    linarith
  rcases hex with ⟨i₀, hi₀⟩
  have hn : 0 < n := i₀.pos
  have hn_pos : 0 < 1 / (n : ℝ) := by positivity
  refine mul_lt_mul_of_pos_left ?_ hn_pos
  refine Finset.sum_lt_sum (fun i _ ↦ min_le_min_left (lam i) hlt.le)
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  have hti₀ : t₁ < lam i₀ := by
    by_contra! hle
    rw [min_eq_left hle] at hi₀
    exact lt_irrefl _ hi₀
  rw [min_eq_right hti₀.le]
  exact lt_min hti₀ hlt

/-- Existence and uniqueness of $t = t_{\mathrm{wf}}(\lambda, D) > 0$ solving
$D_{\mathrm{wf}}(\lambda, t) = D$ for $0 < D < \frac{1}{n}\sum_i \lambda_i$. -/
theorem existsUnique_wfLevelOfDistortion {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) {D : ℝ} (hD₀ : 0 < D)
    (hD₁ : D < (1 / (n : ℝ)) * ∑ i : Fin n, lam i) :
    ∃! t : ℝ, 0 < t ∧ wfDistortionParam lam t = D := by
  set t_hi : ℝ := ∑ i : Fin n, lam i
  have ht_hi_pos : 0 < t_hi := by
    by_contra! hle
    have : (1 / (n : ℝ)) * ∑ i : Fin n, lam i ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    linarith
  have hcont : ContinuousOn (wfDistortionParam lam) (Set.Icc 0 t_hi) := by
    rw [wfDistortionParam_def]
    have hsum_cont : ContinuousOn (fun t : ℝ ↦ ∑ i : Fin n, min (lam i) t) (Set.Icc 0 t_hi) :=
      continuousOn_sum_fin fun i _ _ ↦ continuous_min.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_const.prodMk continuousWithinAt_id)
    intro t ht
    exact continuous_mul.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_const.prodMk (hsum_cont t ht))
  have h_at_0 : wfDistortionParam lam 0 = 0 := by
    rw [wfDistortionParam_apply]
    have : ∑ i : Fin n, min (lam i) 0 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ min_eq_right (hlam i)
    simp [this]
  have h_at_hi : wfDistortionParam lam t_hi = (1 / (n : ℝ)) * ∑ i : Fin n, lam i := by
    rw [wfDistortionParam_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦
      min_eq_left (Finset.single_le_sum (fun j _ ↦ hlam j) (Finset.mem_univ i))
  have hmem : D ∈ Set.Icc (wfDistortionParam lam 0) (wfDistortionParam lam t_hi) := by
    rw [h_at_0, h_at_hi]; exact ⟨hD₀.le, hD₁.le⟩
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc ht_hi_pos.le hcont hmem
  have ht_pos : 0 < t := by
    rcases eq_or_lt_of_le ht_mem.1 with rfl | hpos
    · rw [h_at_0] at ht_eq; linarith
    · exact hpos
  refine ⟨t, ⟨ht_pos, ht_eq⟩, ?_⟩
  rintro t' ⟨ht'_pos, ht'_eq⟩
  rcases lt_trichotomy t' t with hlt | rfl | hgt
  · have := wfDistortionParam_strictMono_of_lt_mean hlt (by linarith)
    linarith
  · rfl
  · have := wfDistortionParam_strictMono_of_lt_mean hgt (by linarith)
    linarith

/-- Implicit waterfilling level $t_{\mathrm{wf}}(\lambda, D)$ (`worst_case_gap.tex`, line 11). -/
noncomputable def wfLevelOfDistortion {n : ℕ} (lam : Fin n → ℝ) (D : ℝ) : ℝ :=
  if h : 0 < n ∧ (∀ i, 0 ≤ lam i) ∧ 0 < D ∧ D < (1 / (n : ℝ)) * ∑ i, lam i then
    Classical.choose (existsUnique_wfLevelOfDistortion h.1 h.2.1 h.2.2.1 h.2.2.2)
  else if D ≤ 0 then
    0
  else
    max 0 (∑ i, lam i)

private lemma wfLevelOfDistortion_eq_choose {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) {D : ℝ} (hD₀ : 0 < D)
    (hD₁ : D < (1 / (n : ℝ)) * ∑ i, lam i) :
    wfLevelOfDistortion lam D =
      Classical.choose (existsUnique_wfLevelOfDistortion hn hlam hD₀ hD₁) :=
  dite_eq_left_of_eq_true (eq_true ⟨hn, hlam, hD₀, hD₁⟩)

theorem wfLevelOfDistortion_pos {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) {D : ℝ} (hD₀ : 0 < D)
    (hD₁ : D < (1 / (n : ℝ)) * ∑ i, lam i) :
    0 < wfLevelOfDistortion lam D := by
  rw [wfLevelOfDistortion_eq_choose hn hlam hD₀ hD₁]
  exact (Classical.choose_spec (existsUnique_wfLevelOfDistortion hn hlam hD₀ hD₁)).1.1

theorem wfDistortionParam_wfLevelOfDistortion {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) {D : ℝ} (hD₀ : 0 < D)
    (hD₁ : D < (1 / (n : ℝ)) * ∑ i, lam i) :
    wfDistortionParam lam (wfLevelOfDistortion lam D) = D := by
  rw [wfLevelOfDistortion_eq_choose hn hlam hD₀ hD₁]
  exact (Classical.choose_spec (existsUnique_wfLevelOfDistortion hn hlam hD₀ hD₁)).1.2

theorem wfLevelOfDistortion_eq_of_wfDistortionParam_eq {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) {D t : ℝ} (hD₀ : 0 < D)
    (hD₁ : D < (1 / (n : ℝ)) * ∑ i, lam i) (ht : 0 < t)
    (heq : wfDistortionParam lam t = D) :
    wfLevelOfDistortion lam D = t := by
  rw [wfLevelOfDistortion_eq_choose hn hlam hD₀ hD₁]
  exact ((Classical.choose_spec (existsUnique_wfLevelOfDistortion hn hlam hD₀ hD₁)).2 t
    ⟨ht, heq⟩).symm

/-- Implicit waterfilling rate $\mathbf{R}_{\mathrm{wf}}(\lambda, D)$ (`intro.tex`, line 271;
`worst_case_gap.tex`, line 13). -/
noncomputable def wfRate {n : ℕ} (lam : Fin n → ℝ) (D : ℝ) : ℝ :=
  wfRateParam lam (wfLevelOfDistortion lam D)

theorem wfRate_def {n : ℕ} (lam : Fin n → ℝ) (D : ℝ) :
    wfRate lam D = wfRateParam lam (wfLevelOfDistortion lam D) := by
  rfl

theorem wfLevelOfDistortion_of_nonpos {n : ℕ} (lam : Fin n → ℝ) {D : ℝ} (hD : D ≤ 0) :
    wfLevelOfDistortion lam D = 0 := by
  have hnot : ¬(0 < n ∧ (∀ i, 0 ≤ lam i) ∧ 0 < D ∧ D < (1 / (n : ℝ)) * ∑ i, lam i) :=
    fun hc ↦ not_lt_of_ge hD hc.2.2.1
  rw [show wfLevelOfDistortion lam D = (if D ≤ 0 then 0 else max 0 (∑ i, lam i)) from
    dite_eq_right_of_eq_false (eq_false hnot)]
  simp [hD]

theorem wfRate_of_nonpos {n : ℕ} (lam : Fin n → ℝ) {D : ℝ} (hD : D ≤ 0) :
    wfRate lam D = 0 := by
  rw [wfRate_def, wfLevelOfDistortion_of_nonpos lam hD, wfRateParam_apply]
  simp

theorem wfRate_nonneg {n : ℕ} (lam : Fin n → ℝ) (D : ℝ) : 0 ≤ wfRate lam D := by
  rw [wfRate_def, wfRateParam_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _)

theorem wfLevelOfDistortion_comp_equiv {n : ℕ} (lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (D : ℝ) :
    wfLevelOfDistortion (lam ∘ σ) D = wfLevelOfDistortion lam D := by
  have hsum : ∑ i : Fin n, (lam ∘ σ) i = ∑ i : Fin n, lam i := Equiv.sum_comp σ lam
  by_cases h : 0 < n ∧ (∀ i, 0 ≤ lam i) ∧ 0 < D ∧ D < (1 / (n : ℝ)) * ∑ i, lam i
  · rcases h with ⟨hn, hlam, hD₀, hD₁⟩
    have hlam' : ∀ i, 0 ≤ (lam ∘ σ) i := fun i ↦ hlam (σ i)
    have hD₁' : D < (1 / (n : ℝ)) * ∑ i, (lam ∘ σ) i := by rw [hsum]; exact hD₁
    refine wfLevelOfDistortion_eq_of_wfDistortionParam_eq hn hlam' hD₀ hD₁'
      (wfLevelOfDistortion_pos hn hlam hD₀ hD₁) ?_
    rw [wfDistortionParam_comp_equiv, wfDistortionParam_wfLevelOfDistortion hn hlam hD₀ hD₁]
  · have h' : ¬(0 < n ∧ (∀ i, 0 ≤ (lam ∘ σ) i) ∧ 0 < D ∧
        D < (1 / (n : ℝ)) * ∑ i, (lam ∘ σ) i) := by
      intro hc
      refine h ⟨hc.1, fun i ↦ ?_, hc.2.2.1, by rw [← hsum]; exact hc.2.2.2⟩
      simpa using hc.2.1 (σ.symm i)
    have hd1 : wfLevelOfDistortion (lam ∘ σ) D =
        (if D ≤ 0 then 0 else max 0 (∑ i, (lam ∘ σ) i)) :=
      dite_eq_right_of_eq_false (eq_false h')
    have hd2 : wfLevelOfDistortion lam D =
        (if D ≤ 0 then 0 else max 0 (∑ i, lam i)) :=
      dite_eq_right_of_eq_false (eq_false h)
    rw [hd1, hd2, hsum]

theorem wfRate_comp_equiv {n : ℕ} (lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (D : ℝ) :
    wfRate (lam ∘ σ) D = wfRate lam D := by
  rw [wfRate_def, wfRate_def, wfLevelOfDistortion_comp_equiv, wfRateParam_comp_equiv]

theorem wfRate_smul {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {a D : ℝ} (ha : 0 < a) (hD₀ : 0 < D) :
    wfRate (a • lam) (a * D) = wfRate lam D := by
  have hsum : ∑ i : Fin n, (a • lam) i = a * ∑ i : Fin n, lam i := by
    simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  by_cases hD₁ : D < (1 / (n : ℝ)) * ∑ i, lam i
  · have hlam' : ∀ i, 0 ≤ (a • lam) i := fun i ↦ mul_nonneg ha.le (hlam i)
    have haD₀ : 0 < a * D := mul_pos ha hD₀
    have haD₁ : a * D < (1 / (n : ℝ)) * ∑ i, (a • lam) i := by
      rw [hsum, ← mul_assoc, mul_comm (1 / (n : ℝ)) a, mul_assoc]
      exact mul_lt_mul_of_pos_left hD₁ ha
    set t := wfLevelOfDistortion lam D with ht_def
    have ht_pos : 0 < t := wfLevelOfDistortion_pos hn hlam hD₀ hD₁
    have hlev : wfLevelOfDistortion (a • lam) (a * D) = a * t := by
      refine wfLevelOfDistortion_eq_of_wfDistortionParam_eq hn hlam' haD₀ haD₁
        (mul_pos ha ht_pos) ?_
      rw [wfDistortionParam_apply]
      have hmin : ∀ i : Fin n, min ((a • lam) i) (a * t) = a * min (lam i) t :=
        fun i ↦ (mul_min_of_nonneg (lam i) t ha.le).symm
      simp_rw [hmin, ← Finset.mul_sum]
      calc
        1 / (n : ℝ) * (a * ∑ i : Fin n, min (lam i) t)
          = a * wfDistortionParam lam t := by rw [wfDistortionParam_apply]; ring
        _ = a * D := by rw [ht_def, wfDistortionParam_wfLevelOfDistortion hn hlam hD₀ hD₁]
    rw [wfRate_def, wfRate_def, hlev, ← ht_def, wfRateParam_apply, wfRateParam_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ha.ne']
  · push Not at hD₁
    have hnot1 : ¬(0 < n ∧ (∀ i, 0 ≤ lam i) ∧ 0 < D ∧ D < (1 / (n : ℝ)) * ∑ i, lam i) :=
      fun hc ↦ not_lt_of_ge hD₁ hc.2.2.2
    have hnot2 : ¬(0 < n ∧ (∀ i, 0 ≤ (a • lam) i) ∧ 0 < a * D ∧
        a * D < (1 / (n : ℝ)) * ∑ i, (a • lam) i) := by
      intro hc
      have hlt : a * D < (1 / (n : ℝ)) * (a * ∑ i, lam i) := by
        have := hc.2.2.2
        rwa [hsum] at this
      have hlt' : a * D < a * ((1 / (n : ℝ)) * ∑ i, lam i) := by linarith
      linarith [lt_of_mul_lt_mul_left hlt' ha.le]
    have hsum_nn : 0 ≤ ∑ i : Fin n, lam i := Finset.sum_nonneg fun i _ ↦ hlam i
    have hlev1 : wfLevelOfDistortion lam D = ∑ i, lam i := by
      rw [show wfLevelOfDistortion lam D = (if D ≤ 0 then 0 else max 0 (∑ i, lam i)) from
        dite_eq_right_of_eq_false (eq_false hnot1)]
      simp [not_le.mpr hD₀, max_eq_right hsum_nn]
    have hlev2 : wfLevelOfDistortion (a • lam) (a * D) = a * ∑ i, lam i := by
      rw [show wfLevelOfDistortion (a • lam) (a * D) =
          (if a * D ≤ 0 then 0 else max 0 (∑ i, (a • lam) i)) from
        dite_eq_right_of_eq_false (eq_false hnot2), hsum]
      simp [not_le.mpr (mul_pos ha hD₀), max_eq_right (mul_nonneg ha.le hsum_nn)]
    have hr1 : wfRate lam D = 0 := by
      rw [wfRate_def, hlev1, wfRateParam_apply]
      rcases eq_or_lt_of_le hsum_nn with h0 | hpos
      · have hall0 : ∀ i : Fin n, lam i = 0 :=
          fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hlam j).mp h0.symm i
            (Finset.mem_univ i)
        simp [hall0]
      · have h0 : ∑ i : Fin n, max 0 (Real.logb 2 (lam i / ∑ j, lam j)) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ max_eq_left
            (logb_two_nonpos_of_le_one (div_nonneg (hlam i) hpos.le)
              ((div_le_one hpos).mpr
                (Finset.single_le_sum (fun j _ ↦ hlam j) (Finset.mem_univ i))))
        rw [h0, mul_zero]
    have hr2 : wfRate (a • lam) (a * D) = 0 := by
      rw [wfRate_def, hlev2, wfRateParam_apply]
      rcases eq_or_lt_of_le hsum_nn with h0 | hpos
      · have hall0 : ∀ i : Fin n, lam i = 0 :=
          fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hlam j).mp h0.symm i
            (Finset.mem_univ i)
        simp [hall0]
      · have hapos : 0 < a * ∑ j, lam j := mul_pos ha hpos
        have h0 : ∑ i : Fin n, max 0 (Real.logb 2 ((a • lam) i / (a * ∑ j, lam j))) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ max_eq_left
            (logb_two_nonpos_of_le_one (div_nonneg (mul_nonneg ha.le (hlam i)) hapos.le)
              ((div_le_one hapos).mpr (mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun j _ ↦ hlam j) (Finset.mem_univ i)) ha.le)))
        rw [h0, mul_zero]
    rw [hr1, hr2]

/-- Outside the active regime $0 < n$, $0 < D < \frac{1}{n} \sum_i \lambda_i$,
$\mathbf{R}_{\mathrm{wf}}(\lambda, D) = 0$ for $\lambda \ge 0$ and $D > 0$. -/
theorem wfRate_eq_zero_of_not {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) {D : ℝ}
    (hD₀ : 0 < D) (hnot : ¬(0 < n ∧ D < (1 / (n : ℝ)) * ∑ i, lam i)) :
    wfRate lam D = 0 := by
  have hnot' : ¬(0 < n ∧ (∀ i, 0 ≤ lam i) ∧ 0 < D ∧ D < (1 / (n : ℝ)) * ∑ i, lam i) :=
    fun hc ↦ hnot ⟨hc.1, hc.2.2.2⟩
  have hsum_nn : 0 ≤ ∑ i : Fin n, lam i := Finset.sum_nonneg fun i _ ↦ hlam i
  have hlev : wfLevelOfDistortion lam D = ∑ i, lam i := by
    rw [show wfLevelOfDistortion lam D = (if D ≤ 0 then 0 else max 0 (∑ i, lam i)) from
      dite_eq_right_of_eq_false (eq_false hnot')]
    simp [not_le.mpr hD₀, max_eq_right hsum_nn]
  rw [wfRate_def, hlev, wfRateParam_apply]
  rcases eq_or_lt_of_le hsum_nn with h0 | hpos
  · have hall0 : ∀ i : Fin n, lam i = 0 :=
      fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hlam j).mp h0.symm i (Finset.mem_univ i)
    simp [hall0]
  · have h0 : ∑ i : Fin n, max 0 (Real.logb 2 (lam i / ∑ j, lam j)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ max_eq_left
        (logb_two_nonpos_of_le_one (div_nonneg (hlam i) hpos.le)
          ((div_le_one hpos).mpr (Finset.single_le_sum (fun j _ ↦ hlam j) (Finset.mem_univ i))))
    rw [h0, mul_zero]

/-- Implicit waterfilling rate $\mathbf{R}_{\mathrm{wf}}(\lambda, D)$ is antitone in $D > 0$. -/
theorem wfRate_antitoneOn {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    AntitoneOn (wfRate lam) (Set.Ioi 0) := by
  intro D₁ hD₁ D₂ hD₂ hle
  have hD₁₀ : 0 < D₁ := hD₁
  have hD₂₀ : 0 < D₂ := hD₂
  by_cases hact2 : 0 < n ∧ D₂ < (1 / (n : ℝ)) * ∑ i, lam i
  · have hn : 0 < n := hact2.1
    have hD₂₁ : D₂ < (1 / (n : ℝ)) * ∑ i, lam i := hact2.2
    have hD₁₁ : D₁ < (1 / (n : ℝ)) * ∑ i, lam i := lt_of_le_of_lt hle hD₂₁
    set t₁ := wfLevelOfDistortion lam D₁
    set t₂ := wfLevelOfDistortion lam D₂
    have ht₁_pos : 0 < t₁ := wfLevelOfDistortion_pos hn hlam hD₁₀ hD₁₁
    have ht₂_pos : 0 < t₂ := wfLevelOfDistortion_pos hn hlam hD₂₀ hD₂₁
    have ht_le : t₁ ≤ t₂ := by
      by_contra! hgt
      have hd1 := wfDistortionParam_wfLevelOfDistortion hn hlam hD₁₀ hD₁₁
      have hd2 := wfDistortionParam_wfLevelOfDistortion hn hlam hD₂₀ hD₂₁
      have hlt : wfDistortionParam lam t₂ < wfDistortionParam lam t₁ := by
        rw [wfDistortionParam_apply, wfDistortionParam_apply]
        refine mul_lt_mul_of_pos_left ?_ (by positivity)
        have hex : ∃ i₀ : Fin n, t₂ < lam i₀ := by
          by_contra! hall
          have hsum_le : ∑ i : Fin n, min (lam i) t₂ = ∑ i : Fin n, lam i :=
            Finset.sum_congr rfl fun i _ ↦ min_eq_left (hall i)
          have hmean : wfDistortionParam lam t₂ = (1 / (n : ℝ)) * ∑ i, lam i := by
            rw [wfDistortionParam_apply, hsum_le]
          linarith
        rcases hex with ⟨i₀, hi₀⟩
        refine Finset.sum_lt_sum (fun i _ ↦ min_le_min le_rfl hgt.le)
          ⟨i₀, Finset.mem_univ i₀, ?_⟩
        rw [min_eq_right hi₀.le]
        exact lt_min hi₀ hgt
      linarith
    rw [wfRate_def, wfRate_def, wfRateParam_apply, wfRateParam_apply]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ max_le_max le_rfl ?_)
      (by positivity)
    rcases eq_or_lt_of_le (hlam i) with h0 | hpos_i
    · simp [← h0]
    · have hdiv : lam i / t₂ ≤ lam i / t₁ := div_le_div_of_nonneg_left hpos_i.le ht₁_pos ht_le
      exact (div_le_div_of_nonneg_right (Real.log_le_log (div_pos hpos_i ht₂_pos) hdiv)
        log_two_pos'.le)
  · rw [wfRate_eq_zero_of_not hlam hD₂₀ hact2]
    exact wfRate_nonneg lam D₁

end Papers.arxiv_2602_05790
