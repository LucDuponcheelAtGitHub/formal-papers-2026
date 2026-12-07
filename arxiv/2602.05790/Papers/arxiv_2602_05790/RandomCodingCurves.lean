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

public import Papers.arxiv_2602_05790.WaterfillingCurves
import Mathlib.Topology.Order.IntermediateValue

/-!
# Implicit Random-Coding Rate-Distortion Curves

This module formalizes the implicit random-coding distortion-rate and rate-distortion curves from
`arXiv:2602.05790v2` under standard Lean axioms:

* Implicit random-coding parameter of rate `rcParamOfRate`, vector curve `rcDistortionVec`
  ($\mathbf{D}_{\mathrm{rc}}^\lambda(V, R)$), Gaussian-input curve `rcDistortion`
  ($\mathbf{D}_{\mathrm{rc}}(\lambda, R)$), 1-homogeneity `rcDistortion_smul`, and parameter bounds
  `rcParamOfRate_bounds_of_sum_eq_n`.
* Implicit random-coding parameter of distortion `rcParamOfDistortion`, rate curve `rcRate`
  ($\mathbf{R}_{\mathrm{rc}}(\lambda, D)$), scale invariance `rcRate_smul`, and inversion identity
  `rcRate_rcDistortion`.

## Main declarations

* `Papers.arxiv_2602_05790.rcParamOfRate`
* `Papers.arxiv_2602_05790.rcDistortionVec`
* `Papers.arxiv_2602_05790.rcDistortion`
* `Papers.arxiv_2602_05790.rcDistortion_smul`
* `Papers.arxiv_2602_05790.rcParamOfRate_bounds_of_sum_eq_n`
* `Papers.arxiv_2602_05790.rcParamOfDistortion`
* `Papers.arxiv_2602_05790.rcRate`
* `Papers.arxiv_2602_05790.rcRate_smul`
* `Papers.arxiv_2602_05790.rcRate_rcDistortion`

## Source correspondence

* `intro.tex`.
* `random_coding_general.tex` (`\label{eq:rd_d}`, line 128).
* `worst_case_gap.tex` (`\label{eq:rc_rd_worst}`, lines 11–14).
* `proofs.tex` (line 35).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_05790

open Matrix Real BigOperators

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

private lemma logb_two_lt_logb_two {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    Real.logb 2 x < Real.logb 2 y := by
  rw [logb_two_eq_div, logb_two_eq_div]
  exact div_lt_div_of_pos_right (Real.log_lt_log hx hxy) log_two_pos'

private lemma exists_pos_of_sum_pos {n : ℕ} {lam : Fin n → ℝ} (hpos : 0 < ∑ i : Fin n, lam i) :
    ∃ i₀ : Fin n, 0 < lam i₀ := by
  by_contra! hle
  have : ∑ i : Fin n, lam i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hle i
  linarith

/-! ### Implicit Random-Coding Distortion of Rate -/

private lemma rcRateParam_strictMono {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hpos : 0 < ∑ i, lam i) :
    StrictMonoOn (rcRateParam lam) (Set.Ici 0) := by
  intro T₁ hT₁ T₂ _hT₂ hlt
  have hT₁0 : 0 ≤ T₁ := hT₁
  obtain ⟨i₀, hi₀⟩ := exists_pos_of_sum_pos hpos
  have hn : 0 < n := i₀.pos
  rw [rcRateParam_apply, rcRateParam_apply]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have h1 : 0 < 1 + lam i * T₁ := by nlinarith [hlam i]
    rcases eq_or_lt_of_le (hlam i) with h0 | hli
    · simp [← h0]
    · have hmul : lam i * T₁ < lam i * T₂ := mul_lt_mul_of_pos_left hlt hli
      exact (logb_two_lt_logb_two h1 (by linarith)).le
  · have h1 : 0 < 1 + lam i₀ * T₁ := by nlinarith
    have hmul : lam i₀ * T₁ < lam i₀ * T₂ := mul_lt_mul_of_pos_left hlt hi₀
    exact logb_two_lt_logb_two h1 (by linarith)

/-- Existence and uniqueness of $T = T_{\mathrm{rc}}(\lambda, R) > 0$ solving
$R_{\mathrm{rc}}(\lambda, T) = R$ for $R > 0$ and $\sum_i \lambda_i > 0$. -/
theorem existsUnique_rcParamOfRate {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hpos : 0 < ∑ i, lam i) {R : ℝ} (hR : 0 < R) :
    ∃! T : ℝ, 0 < T ∧ rcRateParam lam T = R := by
  obtain ⟨i₀, hi₀⟩ := exists_pos_of_sum_pos hpos
  set T_hi : ℝ := ((2 : ℝ) ^ (2 * (n : ℝ) * R) - 1) / lam i₀
  have hpow_gt : 1 < (2 : ℝ) ^ (2 * (n : ℝ) * R) :=
    Real.one_lt_rpow (by norm_num) (by positivity)
  have hT_hi_pos : 0 < T_hi := div_pos (by linarith) hi₀
  have hcont : ContinuousOn (rcRateParam lam) (Set.Icc 0 T_hi) := by
    rw [rcRateParam_def]
    have hsum_cont : ContinuousOn
        (fun T : ℝ ↦ ∑ i : Fin n, Real.logb 2 (1 + lam i * T)) (Set.Icc 0 T_hi) := by
      refine continuousOn_sum_fin fun i T hT ↦ ?_
      have h1 : 1 + lam i * T ≠ 0 :=
        (by nlinarith [hlam i, hT.1] : 0 < 1 + lam i * T).ne'
      have hlin : ContinuousWithinAt (fun T : ℝ ↦ 1 + lam i * T) (Set.Icc 0 T_hi) T :=
        continuous_add.continuousAt.comp_continuousWithinAt
          (continuousWithinAt_const.prodMk
            (continuous_mul.continuousAt.comp_continuousWithinAt
              (continuousWithinAt_const.prodMk continuousWithinAt_id)))
      exact ContinuousAt.comp_continuousWithinAt
        (g := fun z : ℝ ↦ Real.log z / Real.log 2)
        (f := fun T : ℝ ↦ 1 + lam i * T)
        ((Real.continuousAt_log h1).div_const (Real.log 2)) hlin
    intro T hT
    exact continuous_mul.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_const.prodMk (hsum_cont T hT))
  have h_at_0 : rcRateParam lam 0 = 0 := by simp [rcRateParam_apply]
  have h_at_hi : R ≤ rcRateParam lam T_hi := by
    rw [rcRateParam_apply]
    have hnonneg : ∀ i : Fin n, 0 ≤ Real.logb 2 (1 + lam i * T_hi) := by
      intro i
      rw [logb_two_eq_div]
      exact div_nonneg (Real.log_nonneg (by nlinarith [hlam i])) log_two_pos'.le
    have hsingle : 2 * (n : ℝ) * R ≤ Real.logb 2 (1 + lam i₀ * T_hi) := by
      have heq : 1 + lam i₀ * T_hi = (2 : ℝ) ^ (2 * (n : ℝ) * R) := by
        simp only [T_hi]; field_simp [hi₀.ne']; ring
      rw [heq, Real.logb_rpow (by norm_num) (by norm_num)]
    have hsum : 2 * (n : ℝ) * R ≤ ∑ i : Fin n, Real.logb 2 (1 + lam i * T_hi) :=
      le_trans hsingle (Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ i₀))
    have hn_ne : (2 * (n : ℝ)) ≠ 0 := by positivity
    calc
      R = 1 / (2 * (n : ℝ)) * (2 * (n : ℝ) * R) := by field_simp [hn_ne]
      _ ≤ 1 / (2 * (n : ℝ)) * ∑ i : Fin n, Real.logb 2 (1 + lam i * T_hi) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
  obtain ⟨T, hT_mem, hT_eq⟩ := intermediate_value_Icc hT_hi_pos.le hcont
    ⟨by rw [h_at_0]; exact hR.le, h_at_hi⟩
  have hT_pos : 0 < T := by
    rcases eq_or_lt_of_le hT_mem.1 with rfl | hposT
    · rw [h_at_0] at hT_eq; linarith
    · exact hposT
  refine ⟨T, ⟨hT_pos, hT_eq⟩, ?_⟩
  rintro T' ⟨hT'_pos, hT'_eq⟩
  have hmono := rcRateParam_strictMono hlam hpos
  rcases lt_trichotomy T' T with hlt | rfl | hgt
  · linarith [hmono hT'_pos.le hT_pos.le hlt]
  · rfl
  · linarith [hmono hT_pos.le hT'_pos.le hgt]

/-- Implicit random-coding parameter $T_{\mathrm{rc}}(\lambda, R)$. -/
noncomputable def rcParamOfRate {n : ℕ} (lam : Fin n → ℝ) (R : ℝ) : ℝ :=
  if h : 0 < n ∧ (∀ i, 0 ≤ lam i) ∧ 0 < ∑ i, lam i ∧ 0 < R then
    Classical.choose (existsUnique_rcParamOfRate h.1 h.2.1 h.2.2.1 h.2.2.2)
  else
    0

private lemma rcParamOfRate_eq_choose {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hpos : 0 < ∑ i, lam i) {R : ℝ} (hR : 0 < R) :
    rcParamOfRate lam R = Classical.choose (existsUnique_rcParamOfRate hn hlam hpos hR) :=
  dite_eq_left_of_eq_true (eq_true ⟨hn, hlam, hpos, hR⟩)

theorem rcParamOfRate_nonneg {n : ℕ} (lam : Fin n → ℝ) (R : ℝ) : 0 ≤ rcParamOfRate lam R := by
  by_cases h : 0 < n ∧ (∀ i, 0 ≤ lam i) ∧ 0 < ∑ i, lam i ∧ 0 < R
  · rw [rcParamOfRate_eq_choose h.1 h.2.1 h.2.2.1 h.2.2.2]
    exact (Classical.choose_spec (existsUnique_rcParamOfRate h.1 h.2.1 h.2.2.1 h.2.2.2)).1.1.le
  · rw [show rcParamOfRate lam R = 0 from dite_eq_right_of_eq_false (eq_false h)]

theorem rcParamOfRate_pos {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hpos : 0 < ∑ i, lam i) {R : ℝ} (hR : 0 < R) :
    0 < rcParamOfRate lam R := by
  rw [rcParamOfRate_eq_choose hn hlam hpos hR]
  exact (Classical.choose_spec (existsUnique_rcParamOfRate hn hlam hpos hR)).1.1

theorem rcRateParam_rcParamOfRate {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hpos : 0 < ∑ i, lam i) {R : ℝ} (hR : 0 < R) :
    rcRateParam lam (rcParamOfRate lam R) = R := by
  rw [rcParamOfRate_eq_choose hn hlam hpos hR]
  exact (Classical.choose_spec (existsUnique_rcParamOfRate hn hlam hpos hR)).1.2

theorem rcParamOfRate_eq_of_rcRateParam_eq {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hpos : 0 < ∑ i, lam i) {R T : ℝ} (hR : 0 < R)
    (hT : 0 < T) (heq : rcRateParam lam T = R) :
    rcParamOfRate lam R = T := by
  rw [rcParamOfRate_eq_choose hn hlam hpos hR]
  exact ((Classical.choose_spec (existsUnique_rcParamOfRate hn hlam hpos hR)).2 T ⟨hT, heq⟩).symm

theorem rcParamOfRate_comp_equiv {n : ℕ} (lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (R : ℝ) :
    rcParamOfRate (lam ∘ σ) R = rcParamOfRate lam R := by
  have hsum : ∑ i : Fin n, (lam ∘ σ) i = ∑ i : Fin n, lam i := Equiv.sum_comp σ lam
  by_cases h : 0 < n ∧ (∀ i, 0 ≤ lam i) ∧ 0 < ∑ i, lam i ∧ 0 < R
  · rcases h with ⟨hn, hlam, hpos, hR⟩
    have hlam' : ∀ i, 0 ≤ (lam ∘ σ) i := fun i ↦ hlam (σ i)
    have hpos' : 0 < ∑ i, (lam ∘ σ) i := by rw [hsum]; exact hpos
    refine rcParamOfRate_eq_of_rcRateParam_eq hn hlam' hpos' hR
      (rcParamOfRate_pos hn hlam hpos hR) ?_
    rw [rcRateParam_comp_equiv, rcRateParam_rcParamOfRate hn hlam hpos hR]
  · have h' : ¬(0 < n ∧ (∀ i, 0 ≤ (lam ∘ σ) i) ∧ 0 < ∑ i, (lam ∘ σ) i ∧ 0 < R) := by
      intro hc
      refine h ⟨hc.1, fun i ↦ ?_, by rw [← hsum]; exact hc.2.2.1, hc.2.2.2⟩
      simpa using hc.2.1 (σ.symm i)
    rw [show rcParamOfRate (lam ∘ σ) R = 0 from dite_eq_right_of_eq_false (eq_false h'),
      show rcParamOfRate lam R = 0 from dite_eq_right_of_eq_false (eq_false h)]

/-- Vector-dependent random-coding distortion $\mathbf{D}_{\mathrm{rc}}^\lambda(V, R)$. -/
noncomputable def rcDistortionVec {n : ℕ} (lam V : Fin n → ℝ) (R : ℝ) : ℝ :=
  rcDistortionVecParam lam V (rcParamOfRate lam R)

theorem rcDistortionVec_def {n : ℕ} (lam V : Fin n → ℝ) (R : ℝ) :
    rcDistortionVec lam V R = rcDistortionVecParam lam V (rcParamOfRate lam R) := by
  rfl

/-- Gaussian-input random-coding distortion $\mathbf{D}_{\mathrm{rc}}(\lambda, R)$. -/
noncomputable def rcDistortion {n : ℕ} (lam : Fin n → ℝ) (R : ℝ) : ℝ :=
  rcDistortionParam lam (rcParamOfRate lam R)

theorem rcDistortion_def {n : ℕ} (lam : Fin n → ℝ) (R : ℝ) :
    rcDistortion lam R = rcDistortionParam lam (rcParamOfRate lam R) := by
  rfl

theorem rcDistortion_comp_equiv {n : ℕ} (lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (R : ℝ) :
    rcDistortion (lam ∘ σ) R = rcDistortion lam R := by
  rw [rcDistortion_def, rcDistortion_def, rcParamOfRate_comp_equiv, rcDistortionParam_comp_equiv]

theorem rcDistortionVec_comp_equiv {n : ℕ} (lam V : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (R : ℝ) :
    rcDistortionVec (lam ∘ σ) (V ∘ σ) R = rcDistortionVec lam V R := by
  rw [rcDistortionVec_def, rcDistortionVec_def, rcParamOfRate_comp_equiv,
    rcDistortionVecParam_comp_equiv]

theorem rcDistortionVec_smul_vec {n : ℕ} (lam : Fin n → ℝ) (a : ℝ) (V : Fin n → ℝ) (R : ℝ) :
    rcDistortionVec lam (a • V) R = a ^ 2 * rcDistortionVec lam V R := by
  rw [rcDistortionVec_def, rcDistortionVec_def, rcDistortionVecParam_apply,
    rcDistortionVecParam_apply]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, mul_assoc, mul_div_assoc, ← Finset.mul_sum]
  ring

theorem rcParamOfRate_smul {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hpos : 0 < ∑ i, lam i) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    rcParamOfRate (a • lam) R = rcParamOfRate lam R / a := by
  have hlam' : ∀ i, 0 ≤ (a • lam) i := fun i ↦ mul_nonneg ha.le (hlam i)
  have hpos' : 0 < ∑ i, (a • lam) i := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact mul_pos ha hpos
  refine rcParamOfRate_eq_of_rcRateParam_eq hn hlam' hpos' hR
    (div_pos (rcParamOfRate_pos hn hlam hpos hR) ha) ?_
  have hprod : rcRateParam (a • lam) (rcParamOfRate lam R / a) =
      rcRateParam lam (rcParamOfRate lam R) := by
    rw [rcRateParam_apply, rcRateParam_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [ha.ne']
  rw [hprod, rcRateParam_rcParamOfRate hn hlam hpos hR]

/-- 1-homogeneity $\mathbf{D}_{\mathrm{rc}}(a \lambda, R) = a \mathbf{D}_{\mathrm{rc}}(\lambda, R)$
for $a > 0$, used in Corollary 2.1. -/
theorem rcDistortion_smul {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    rcDistortion (a • lam) R = a * rcDistortion lam R := by
  have hsum_nn : 0 ≤ ∑ i : Fin n, lam i := Finset.sum_nonneg fun i _ ↦ hlam i
  rcases eq_or_lt_of_le hsum_nn with h0 | hpos
  · have hall0 : ∀ i : Fin n, lam i = 0 :=
      fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hlam j).mp h0.symm i (Finset.mem_univ i)
    simp [rcDistortion_def, rcDistortionParam_apply, hall0]
  · rw [rcDistortion_def, rcParamOfRate_smul hn hlam hpos ha hR, rcDistortion_def,
      rcDistortionParam_apply, rcDistortionParam_apply]
    have hterm : ∀ i : Fin n,
        (a • lam) i / (1 + (a • lam) i * (rcParamOfRate lam R / a)) =
          a * (lam i / (1 + lam i * rcParamOfRate lam R)) := by
      intro i
      simp only [Pi.smul_apply, smul_eq_mul]
      have hden : 1 + a * lam i * (rcParamOfRate lam R / a) =
          1 + lam i * rcParamOfRate lam R := by
        field_simp [ha.ne']
      rw [hden, mul_div_assoc]
    simp_rw [hterm, ← Finset.mul_sum]
    ring

/-- Fundamental bounds on $T = T_{\mathrm{rc}}(\lambda, R)$ when $\sum_{i=1}^n \lambda_i = n$:
$2 (\ln 2) R \le T$ and $1 + T \le 2^{2 n R}$ (`random_coding_general.tex`, line 128;
`proofs.tex`, line 35). -/
theorem rcParamOfRate_bounds_of_sum_eq_n {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = (n : ℝ)) {R : ℝ} (hR : 0 < R) :
    2 * Real.log 2 * R ≤ rcParamOfRate lam R ∧
      1 + rcParamOfRate lam R ≤ (2 : ℝ) ^ (2 * (n : ℝ) * R) := by
  have hpos : 0 < ∑ i, lam i := by rw [hsum]; exact Nat.cast_pos.mpr hn
  set T := rcParamOfRate lam R
  have hT_pos : 0 < T := rcParamOfRate_pos hn hlam hpos hR
  have hReq : rcRateParam lam T = R := rcRateParam_rcParamOfRate hn hlam hpos hR
  rw [rcRateParam_apply] at hReq
  have hlog2 := log_two_pos'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set S_logb := ∑ i : Fin n, Real.logb 2 (1 + lam i * T)
  have hS_logb_eq : S_logb = 2 * (n : ℝ) * R := by
    have : (1 / (2 * (n : ℝ))) * S_logb = R := hReq
    calc
      S_logb = 2 * (n : ℝ) * ((1 / (2 * (n : ℝ))) * S_logb) := by field_simp [hn_ne]
      _ = 2 * (n : ℝ) * R := by rw [this]
  constructor
  · have hsum_ln : ∑ i : Fin n, Real.log (1 + lam i * T) ≤ (n : ℝ) * T := by
      calc
        ∑ i : Fin n, Real.log (1 + lam i * T)
          ≤ ∑ i : Fin n, lam i * T := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have := Real.log_le_sub_one_of_pos (by nlinarith [hlam i] : 0 < 1 + lam i * T)
            linarith
        _ = (∑ i : Fin n, lam i) * T := (Finset.sum_mul _ _ _).symm
        _ = (n : ℝ) * T := by rw [hsum]
    have hsum_logb : S_logb = (∑ i : Fin n, Real.log (1 + lam i * T)) / Real.log 2 := by
      simp_rw [S_logb, logb_two_eq_div, ← Finset.sum_div]
    have h1 : 2 * (n : ℝ) * Real.log 2 * R = ∑ i : Fin n, Real.log (1 + lam i * T) := by
      have hdiv := hS_logb_eq.symm.trans hsum_logb
      rw [eq_div_iff hlog2.ne'] at hdiv
      linarith
    have h2 : (n : ℝ) * (2 * Real.log 2 * R) ≤ (n : ℝ) * T := by linarith
    exact le_of_mul_le_mul_left h2 (Nat.cast_pos.mpr hn)
  · have hex_ge1 : ∃ j₀ : Fin n, 1 ≤ lam j₀ := by
      by_contra! hall
      have hlt : ∑ i : Fin n, lam i < ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun i _ ↦ hall i
      simp [hsum] at hlt
    rcases hex_ge1 with ⟨j₀, hj₀⟩
    have hnonneg : ∀ i : Fin n, 0 ≤ Real.logb 2 (1 + lam i * T) := by
      intro i
      rw [logb_two_eq_div]
      exact div_nonneg (Real.log_nonneg (by nlinarith [hlam i])) hlog2.le
    have hle_sum : Real.logb 2 (1 + T) ≤ S_logb := by
      refine le_trans ?_ (Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ j₀))
      rcases eq_or_lt_of_le hj₀ with h1 | hgt
      · simp [← h1]
      · have hmul : T < lam j₀ * T := by simpa using mul_lt_mul_of_pos_right hgt hT_pos
        exact (logb_two_lt_logb_two (by linarith) (by linarith)).le
    rw [hS_logb_eq, logb_two_eq_div, div_le_iff₀ hlog2] at hle_sum
    have hexp := Real.exp_le_exp.mpr hle_sum
    rw [Real.exp_log (by linarith : 0 < 1 + T)] at hexp
    have hrpow : Real.exp (2 * (n : ℝ) * R * Real.log 2) = (2 : ℝ) ^ (2 * (n : ℝ) * R) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
    linarith

/-! ### Implicit Random-Coding Rate of Distortion (`\RRrc(\lambda, D)`) -/

private lemma rcDistortionParam_strictAnti {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hpos : 0 < ∑ i, lam i) :
    StrictAntiOn (rcDistortionParam lam) (Set.Ici 0) := by
  intro T₁ hT₁ T₂ _hT₂ hlt
  have hT₁0 : 0 ≤ T₁ := hT₁
  obtain ⟨i₀, hi₀⟩ := exists_pos_of_sum_pos hpos
  have hn : 0 < n := i₀.pos
  rw [rcDistortionParam_apply, rcDistortionParam_apply]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · rcases eq_or_lt_of_le (hlam i) with h0 | hli
    · simp [← h0]
    · have hmul : lam i * T₁ < lam i * T₂ := mul_lt_mul_of_pos_left hlt hli
      exact div_le_div_of_nonneg_left hli.le (by nlinarith) (by linarith)
  · have hmul : lam i₀ * T₁ < lam i₀ * T₂ := mul_lt_mul_of_pos_left hlt hi₀
    exact div_lt_div_of_pos_left hi₀ (by nlinarith) (by linarith)

/-- Existence and uniqueness of $T = T_{\mathrm{rc}}(\lambda, D) > 0$ solving
$D_{\mathrm{rc}}(\lambda, T) = D$ for $0 < D < \frac{1}{n}\sum_i \lambda_i$. -/
theorem existsUnique_rcParamOfDistortion {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) {D : ℝ} (hD₀ : 0 < D)
    (hD₁ : D < (1 / (n : ℝ)) * ∑ i : Fin n, lam i) :
    ∃! T : ℝ, 0 < T ∧ rcDistortionParam lam T = D := by
  have hpos : 0 < ∑ i, lam i := by
    by_contra! hle
    have : (1 / (n : ℝ)) * ∑ i : Fin n, lam i ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    linarith
  set T_hi : ℝ := 1 / D
  have hT_hi_pos : 0 < T_hi := one_div_pos.mpr hD₀
  have hcont : ContinuousOn (rcDistortionParam lam) (Set.Icc 0 T_hi) := by
    rw [rcDistortionParam_def]
    have hsum_cont : ContinuousOn
        (fun T : ℝ ↦ ∑ i : Fin n, lam i / (1 + lam i * T)) (Set.Icc 0 T_hi) := by
      refine continuousOn_sum_fin fun i T hT ↦ ?_
      have h1 : 1 + lam i * T ≠ 0 :=
        (by nlinarith [hlam i, hT.1] : 0 < 1 + lam i * T).ne'
      have hlin : ContinuousWithinAt (fun T : ℝ ↦ 1 + lam i * T) (Set.Icc 0 T_hi) T :=
        continuous_add.continuousAt.comp_continuousWithinAt
          (continuousWithinAt_const.prodMk
            (continuous_mul.continuousAt.comp_continuousWithinAt
              (continuousWithinAt_const.prodMk continuousWithinAt_id)))
      exact ContinuousAt.comp_continuousWithinAt
        (g := fun z : ℝ ↦ lam i / z)
        (f := fun T : ℝ ↦ 1 + lam i * T)
        (continuousAt_const.div continuousAt_id h1) hlin
    intro T hT
    exact continuous_mul.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_const.prodMk (hsum_cont T hT))
  have h_at_0 : rcDistortionParam lam 0 = (1 / (n : ℝ)) * ∑ i : Fin n, lam i := by
    simp [rcDistortionParam_apply]
  have h_at_hi : rcDistortionParam lam T_hi ≤ D := by
    rw [rcDistortionParam_apply]
    have hle : ∑ i : Fin n, lam i / (1 + lam i * T_hi) ≤ ∑ _i : Fin n, D := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hden_pos : 0 < 1 + lam i * T_hi := by nlinarith [hlam i]
      rw [div_le_iff₀ hden_pos]
      have : D * (lam i * T_hi) = lam i := by simp only [T_hi]; field_simp [hD₀.ne']
      linarith
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    calc
      1 / (n : ℝ) * ∑ i : Fin n, lam i / (1 + lam i * T_hi)
        ≤ 1 / (n : ℝ) * ((n : ℝ) * D) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa using hle
      _ = D := by field_simp [hn_ne]
  obtain ⟨T, hT_mem, hT_eq⟩ := intermediate_value_Icc' hT_hi_pos.le hcont
    ⟨h_at_hi, by rw [h_at_0]; exact hD₁.le⟩
  have hT_pos : 0 < T := by
    rcases eq_or_lt_of_le hT_mem.1 with rfl | hposT
    · rw [h_at_0] at hT_eq; linarith
    · exact hposT
  refine ⟨T, ⟨hT_pos, hT_eq⟩, ?_⟩
  rintro T' ⟨hT'_pos, hT'_eq⟩
  have hanti := rcDistortionParam_strictAnti hlam hpos
  rcases lt_trichotomy T' T with hlt | rfl | hgt
  · linarith [hanti hT'_pos.le hT_pos.le hlt]
  · rfl
  · linarith [hanti hT_pos.le hT'_pos.le hgt]

/-- Implicit random-coding parameter $T_{\mathrm{rc}}(\lambda, D)$ (`worst_case_gap.tex`,
line 11). -/
noncomputable def rcParamOfDistortion {n : ℕ} (lam : Fin n → ℝ) (D : ℝ) : ℝ :=
  if h : 0 < n ∧ (∀ i, 0 ≤ lam i) ∧ 0 < D ∧ D < (1 / (n : ℝ)) * ∑ i, lam i then
    Classical.choose (existsUnique_rcParamOfDistortion h.1 h.2.1 h.2.2.1 h.2.2.2)
  else
    0

private lemma rcParamOfDistortion_eq_choose {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) {D : ℝ} (hD₀ : 0 < D)
    (hD₁ : D < (1 / (n : ℝ)) * ∑ i, lam i) :
    rcParamOfDistortion lam D =
      Classical.choose (existsUnique_rcParamOfDistortion hn hlam hD₀ hD₁) :=
  dite_eq_left_of_eq_true (eq_true ⟨hn, hlam, hD₀, hD₁⟩)

theorem rcParamOfDistortion_pos {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) {D : ℝ} (hD₀ : 0 < D)
    (hD₁ : D < (1 / (n : ℝ)) * ∑ i, lam i) :
    0 < rcParamOfDistortion lam D := by
  rw [rcParamOfDistortion_eq_choose hn hlam hD₀ hD₁]
  exact (Classical.choose_spec (existsUnique_rcParamOfDistortion hn hlam hD₀ hD₁)).1.1

theorem rcDistortionParam_rcParamOfDistortion {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) {D : ℝ} (hD₀ : 0 < D)
    (hD₁ : D < (1 / (n : ℝ)) * ∑ i, lam i) :
    rcDistortionParam lam (rcParamOfDistortion lam D) = D := by
  rw [rcParamOfDistortion_eq_choose hn hlam hD₀ hD₁]
  exact (Classical.choose_spec (existsUnique_rcParamOfDistortion hn hlam hD₀ hD₁)).1.2

theorem rcParamOfDistortion_eq_of_rcDistortionParam_eq {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) {D T : ℝ} (hD₀ : 0 < D)
    (hD₁ : D < (1 / (n : ℝ)) * ∑ i, lam i) (hT : 0 < T)
    (heq : rcDistortionParam lam T = D) :
    rcParamOfDistortion lam D = T := by
  rw [rcParamOfDistortion_eq_choose hn hlam hD₀ hD₁]
  exact ((Classical.choose_spec (existsUnique_rcParamOfDistortion hn hlam hD₀ hD₁)).2 T
    ⟨hT, heq⟩).symm

/-- Implicit random-coding rate $\mathbf{R}_{\mathrm{rc}}(\lambda, D)$ (`intro.tex`, line 273;
`worst_case_gap.tex`, line 13). -/
noncomputable def rcRate {n : ℕ} (lam : Fin n → ℝ) (D : ℝ) : ℝ :=
  rcRateParam lam (rcParamOfDistortion lam D)

theorem rcRate_def {n : ℕ} (lam : Fin n → ℝ) (D : ℝ) :
    rcRate lam D = rcRateParam lam (rcParamOfDistortion lam D) := by
  rfl

theorem rcParamOfDistortion_comp_equiv {n : ℕ} (lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (D : ℝ) :
    rcParamOfDistortion (lam ∘ σ) D = rcParamOfDistortion lam D := by
  have hsum : ∑ i : Fin n, (lam ∘ σ) i = ∑ i : Fin n, lam i := Equiv.sum_comp σ lam
  by_cases h : 0 < n ∧ (∀ i, 0 ≤ lam i) ∧ 0 < D ∧ D < (1 / (n : ℝ)) * ∑ i, lam i
  · rcases h with ⟨hn, hlam, hD₀, hD₁⟩
    have hlam' : ∀ i, 0 ≤ (lam ∘ σ) i := fun i ↦ hlam (σ i)
    have hD₁' : D < (1 / (n : ℝ)) * ∑ i, (lam ∘ σ) i := by rw [hsum]; exact hD₁
    refine rcParamOfDistortion_eq_of_rcDistortionParam_eq hn hlam' hD₀ hD₁'
      (rcParamOfDistortion_pos hn hlam hD₀ hD₁) ?_
    rw [rcDistortionParam_comp_equiv, rcDistortionParam_rcParamOfDistortion hn hlam hD₀ hD₁]
  · have h' : ¬(0 < n ∧ (∀ i, 0 ≤ (lam ∘ σ) i) ∧ 0 < D ∧
        D < (1 / (n : ℝ)) * ∑ i, (lam ∘ σ) i) := by
      intro hc
      refine h ⟨hc.1, fun i ↦ ?_, hc.2.2.1, by rw [← hsum]; exact hc.2.2.2⟩
      simpa using hc.2.1 (σ.symm i)
    rw [show rcParamOfDistortion (lam ∘ σ) D = 0 from dite_eq_right_of_eq_false (eq_false h'),
      show rcParamOfDistortion lam D = 0 from dite_eq_right_of_eq_false (eq_false h)]

theorem rcRate_comp_equiv {n : ℕ} (lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (D : ℝ) :
    rcRate (lam ∘ σ) D = rcRate lam D := by
  rw [rcRate_def, rcRate_def, rcParamOfDistortion_comp_equiv, rcRateParam_comp_equiv]

theorem rcRate_smul {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {a D : ℝ} (ha : 0 < a) (hD₀ : 0 < D) :
    rcRate (a • lam) (a * D) = rcRate lam D := by
  have hsum : ∑ i : Fin n, (a • lam) i = a * ∑ i : Fin n, lam i := by
    simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  by_cases hD₁ : D < (1 / (n : ℝ)) * ∑ i, lam i
  · have hlam' : ∀ i, 0 ≤ (a • lam) i := fun i ↦ mul_nonneg ha.le (hlam i)
    have haD₀ : 0 < a * D := mul_pos ha hD₀
    have haD₁ : a * D < (1 / (n : ℝ)) * ∑ i, (a • lam) i := by
      rw [hsum, ← mul_assoc, mul_comm (1 / (n : ℝ)) a, mul_assoc]
      exact mul_lt_mul_of_pos_left hD₁ ha
    set T := rcParamOfDistortion lam D with hT_def
    have hT_pos : 0 < T := rcParamOfDistortion_pos hn hlam hD₀ hD₁
    have hpar : rcParamOfDistortion (a • lam) (a * D) = T / a := by
      refine rcParamOfDistortion_eq_of_rcDistortionParam_eq hn hlam' haD₀ haD₁
        (div_pos hT_pos ha) ?_
      rw [rcDistortionParam_apply]
      have hterm : ∀ i : Fin n,
          (a • lam) i / (1 + (a • lam) i * (T / a)) = a * (lam i / (1 + lam i * T)) := by
        intro i
        simp only [Pi.smul_apply, smul_eq_mul]
        have hden : 1 + a * lam i * (T / a) = 1 + lam i * T := by field_simp [ha.ne']
        rw [hden, mul_div_assoc]
      simp_rw [hterm, ← Finset.mul_sum]
      calc
        1 / (n : ℝ) * (a * ∑ i : Fin n, lam i / (1 + lam i * T))
          = a * rcDistortionParam lam T := by rw [rcDistortionParam_apply]; ring
        _ = a * D := by rw [hT_def, rcDistortionParam_rcParamOfDistortion hn hlam hD₀ hD₁]
    rw [rcRate_def, rcRate_def, hpar, ← hT_def, rcRateParam_apply, rcRateParam_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [ha.ne']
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
    have hp1 : rcParamOfDistortion lam D = 0 := dite_eq_right_of_eq_false (eq_false hnot1)
    have hp2 : rcParamOfDistortion (a • lam) (a * D) = 0 :=
      dite_eq_right_of_eq_false (eq_false hnot2)
    simp [rcRate_def, hp1, hp2, rcRateParam_apply]

theorem rcRate_rcDistortion {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hpos : 0 < ∑ i, lam i) {R : ℝ} (hR : 0 < R) :
    rcRate lam (rcDistortion lam R) = R := by
  set T := rcParamOfRate lam R
  have hT_pos : 0 < T := rcParamOfRate_pos hn hlam hpos hR
  obtain ⟨i₀, hi₀⟩ := exists_pos_of_sum_pos hpos
  have hD_pos : 0 < rcDistortion lam R := by
    rw [rcDistortion_def, rcDistortionParam_apply]
    refine mul_pos (by positivity) ?_
    refine lt_of_lt_of_le (div_pos hi₀ (by nlinarith))
      (Finset.single_le_sum (fun i _ ↦ div_nonneg (hlam i) (by nlinarith [hlam i]))
        (Finset.mem_univ i₀))
  have hD_lt : rcDistortion lam R < (1 / (n : ℝ)) * ∑ i : Fin n, lam i := by
    have hanti := rcDistortionParam_strictAnti hlam hpos (le_refl 0) hT_pos.le hT_pos
    simpa [rcDistortion_def, rcDistortionParam_apply] using hanti
  have hpar : rcParamOfDistortion lam (rcDistortion lam R) = T :=
    rcParamOfDistortion_eq_of_rcDistortionParam_eq hn hlam hD_pos hD_lt hT_pos rfl
  rw [rcRate_def, hpar, rcRateParam_rcParamOfRate hn hlam hpos hR]

theorem rcDistortion_nonneg {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) (R : ℝ) :
    0 ≤ rcDistortion lam R := by
  rw [rcDistortion_def, rcDistortionParam_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
    div_nonneg (hlam i) (by nlinarith [hlam i, rcParamOfRate_nonneg lam R]))

theorem rcDistortion_pos {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hpos : 0 < ∑ i, lam i) (R : ℝ) : 0 < rcDistortion lam R := by
  obtain ⟨i₀, hi₀⟩ := exists_pos_of_sum_pos hpos
  have hT := rcParamOfRate_nonneg lam R
  rw [rcDistortion_def, rcDistortionParam_apply]
  exact mul_pos (by positivity) (lt_of_lt_of_le (div_pos hi₀ (by nlinarith))
    (Finset.single_le_sum (fun i _ ↦ div_nonneg (hlam i) (by nlinarith [hlam i]))
      (Finset.mem_univ i₀)))

theorem rcDistortion_lt_mean {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hpos : 0 < ∑ i, lam i) {R : ℝ} (hR : 0 < R) :
    rcDistortion lam R < (1 / (n : ℝ)) * ∑ i : Fin n, lam i := by
  have hT_pos : 0 < rcParamOfRate lam R := rcParamOfRate_pos hn hlam hpos hR
  simpa [rcDistortion_def, rcDistortionParam_apply] using
    rcDistortionParam_strictAnti hlam hpos le_rfl hT_pos.le hT_pos

theorem rcParamOfDistortion_eq_zero_of_not {n : ℕ} (lam : Fin n → ℝ) (D : ℝ)
    (hnot : ¬(0 < n ∧ (∀ i, 0 ≤ lam i) ∧ 0 < D ∧ D < (1 / (n : ℝ)) * ∑ i, lam i)) :
    rcParamOfDistortion lam D = 0 :=
  dite_eq_right_of_eq_false (eq_false hnot)

theorem rcRate_eq_zero_of_not {n : ℕ} (lam : Fin n → ℝ) (D : ℝ)
    (hnot : ¬(0 < n ∧ (∀ i, 0 ≤ lam i) ∧ 0 < D ∧ D < (1 / (n : ℝ)) * ∑ i, lam i)) :
    rcRate lam D = 0 := by
  rw [rcRate_def, rcParamOfDistortion_eq_zero_of_not lam D hnot, rcRateParam_apply]
  simp

end Papers.arxiv_2602_05790
