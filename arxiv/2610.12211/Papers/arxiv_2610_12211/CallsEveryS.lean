module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hazar Yueksel, "Verification with Transfer:
   Exact Information Frontiers and Their Price in Calls", arXiv:2610.12211 (v1),
   https://arxiv.org/abs/2610.12211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12211.Calls

import Papers.arxiv_2610_12211.Duality
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Coverage-Conditioning Grouping Bound, Every-Level Call Coding, and Interleaving Savings

Formalizes the arbitrary-level half of Theorem 4(ii) (`\label{thm:calls}`) and Proposition 6
(`\label{prop:interleave}`) together with their Appendix I proofs (`\label{app:calls}`) from
`arXiv:2610.12211v1` under standard Lean axioms:
- **Theorem 4(ii) (all success levels)**: `covProf`, `coveredPosterior`, `coveredChannel`,
  `listCov_coveredChannel`, `grouping_mutualInfo_le`, `grouping_Rn_le`,
  `binEntropyBase2_add_two_mul_le_logb_five`, `binEntropyBase2_add_two_mul_four_fifths`,
  `designedCovBank`, `thm4ii_every_s`.
- **Proposition 6**: `prop6_given_bank`, `prop6_given_bank_unbounded`, `prop6_unbounded_factor`,
  `prop6_factor_unbounded`, `prop6_ratio_tendsto`, `one_add_logb_five_lt`,
  `prop6_designed_saving_zero_error`, `prop6_designed_saving_every_s`.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal
open Finset InformationTheory
namespace Papers.arxiv_2610_12211
universe u

section BasicHelpers
private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
private lemma logb_two_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.logb 2 (x / y) = Real.logb 2 x - Real.logb 2 y := by
  simp only [Real.logb, Real.log_div hx hy, sub_div]
private lemma logb_two_pow (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = n := by
  rw [Real.logb, Real.log_pow, mul_div_cancel_right₀ _ log_two_pos.ne']
private lemma logb_two_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : Real.logb 2 x ≤ Real.logb 2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) log_two_pos.le
private lemma toReal_pos_of_ne_zero {α : Type*} {p : PMF α} {x : α} (hx : p x ≠ 0) :
    0 < (p x).toReal := ENNReal.toReal_pos hx (p.apply_ne_top x)
private lemma ne_zero_of_toReal_pos {α : Type*} {p : PMF α} {x : α} (hx : 0 < (p x).toReal) :
    p x ≠ 0 := fun h0 ↦ by simp [h0] at hx
private lemma proto_ecalls_nonneg {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) : ∀ (t : Proto Θ Y Z) (θ : Θ), 0 ≤ t.ecalls f G θ
  | .stop _, _ => le_rfl
  | .verify _ g, θ => sum_nonneg fun b _ ↦
      mul_nonneg ENNReal.toReal_nonneg (proto_ecalls_nonneg f G (g b) θ)
  | .call _ g, θ => add_nonneg zero_le_one
      (sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (proto_ecalls_nonneg f G (g z) θ))
  | .rand _ g, θ => sum_nonneg fun z _ ↦
      mul_nonneg ENNReal.toReal_nonneg (proto_ecalls_nonneg f G (g z) θ)
private lemma proto_acc_le_one {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (t : Proto Θ Y Z) (θ : Θ) : t.acc f G θ ≤ 1 := by
  rw [← Proto.succ_eq_acc_of_vdepth_le f G le_rfl θ]; exact Proto.succ_le_one f G t θ t.vdepth
private lemma pmf_sum_mul_eq_one_imp {α : Type*} [Fintype α] {μ : PMF α} {g : α → ℝ}
    (hg1 : ∀ a, g a ≤ 1) (hsum : ∑ a : α, (μ a).toReal * g a = 1) {a : α} (ha : μ a ≠ 0) :
    g a = 1 := by
  have hd : ∑ a' : α, (μ a').toReal * (1 - g a') = 0 := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib, μ.sum_toReal_eq_one, hsum, sub_self]
  have ht := (sum_eq_zero_iff_of_nonneg fun a' _ ↦
    mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hg1 a'))).mp hd a (mem_univ a)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (toReal_pos_of_ne_zero ha).ne')).symm
private lemma sum_pure_bool (b₀ : Bool) (g : Bool → ℝ) :
    ∑ b : Bool, (PMF.pure b₀ b).toReal * g b = g b₀ := by cases b₀ <;> simp
private lemma bernoulli_pmf_sum {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ b : Bool, ENNReal.ofReal (if b then p else 1 - p) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ by cases b <;> simp <;> linarith),
    Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [show p + (1 - p) = 1 by ring, ENNReal.ofReal_one]
end BasicHelpers

/-! ### Coverage-conditioning grouping bound and unique-answer achievability at every level `s` -/

section EverySuccessLevel

/-- Per-world coverage probability `c_θ = ∑_L W(L | θ) c_{θ, L}` of a list channel `W`. -/
def covProf {Θ Y : Type*} [Fintype Y] {n : ℕ} (f : Θ → Y → Bool)
    (W : DiscreteChannel Θ (ListCand Y n)) (θ : Θ) : ℝ :=
  ∑ L : ListCand Y n, (W θ L).toReal * cov f θ L.val

lemma covProf_def {Θ Y : Type*} [Fintype Y] {n : ℕ} (f : Θ → Y → Bool)
    (W : DiscreteChannel Θ (ListCand Y n)) (θ : Θ) :
    covProf f W θ = ∑ L : ListCand Y n, (W θ L).toReal * cov f θ L.val := by rfl

lemma covProf_nonneg {Θ Y : Type*} [Fintype Y] {n : ℕ} (f : Θ → Y → Bool)
    (W : DiscreteChannel Θ (ListCand Y n)) (θ : Θ) : 0 ≤ covProf f W θ :=
  sum_nonneg fun L _ ↦ mul_nonneg ENNReal.toReal_nonneg (cov_nonneg f θ L.val)

lemma covProf_le_one {Θ Y : Type*} [Fintype Y] {n : ℕ} (f : Θ → Y → Bool)
    (W : DiscreteChannel Θ (ListCand Y n)) (θ : Θ) : covProf f W θ ≤ 1 := by
  rw [covProf_def]; exact (W θ).sum_toReal_mul_le univ zero_le_one fun L _ ↦ cov_le_one f θ L.val

lemma sum_covProf_eq_listCov {Θ Y : Type*} [Fintype Θ] [Fintype Y] {n : ℕ} (f : Θ → Y → Bool)
    (q : PMF Θ) (W : DiscreteChannel Θ (ListCand Y n)) :
    ∑ θ : Θ, (q θ).toReal * covProf f W θ = listCov f q W := by
  rw [listCov_def]; refine sum_congr rfl fun θ _ ↦ ?_
  rw [covProf_def, mul_sum]; exact sum_congr rfl fun L _ ↦ by ring

/-- Conditional prior `q₁(θ) = q(θ) * covProf f W θ / listCov f q W` given `C = 1`. -/
def coveredPosterior {Θ Y : Type*} [Fintype Θ] [Fintype Y] {n : ℕ} (f : Θ → Y → Bool)
    (q : PMF Θ) (W : DiscreteChannel Θ (ListCand Y n)) (hs : 0 < listCov f q W) : PMF Θ :=
  weightPMF (fun θ ↦ (q θ).toReal * covProf f W θ)
    (fun θ ↦ mul_nonneg ENNReal.toReal_nonneg (covProf_nonneg f W θ))
    (by rwa [sum_covProf_eq_listCov])

@[simp] lemma toReal_coveredPosterior {Θ Y : Type*} [Fintype Θ] [Fintype Y] {n : ℕ}
    (f : Θ → Y → Bool) (q : PMF Θ) (W : DiscreteChannel Θ (ListCand Y n))
    (hs : 0 < listCov f q W) (θ : Θ) :
    (coveredPosterior f q W hs θ).toReal = (q θ).toReal * covProf f W θ / listCov f q W := by
  rw [coveredPosterior, weightPMF_toReal, sum_covProf_eq_listCov]

/-- Conditional list channel `W₁(L | θ) = W(L | θ) c_{θ, L} / covProf f W θ` given `C = 1`
(extended by `W θ` where `covProf f W θ = 0`). -/
def coveredChannel {Θ Y : Type*} [Fintype Y] {n : ℕ} (f : Θ → Y → Bool)
    (W : DiscreteChannel Θ (ListCand Y n)) : DiscreteChannel Θ (ListCand Y n) := fun θ ↦
  if h : 0 < covProf f W θ then
    weightPMF (fun L ↦ (W θ L).toReal * cov f θ L.val)
      (fun L ↦ mul_nonneg ENNReal.toReal_nonneg (cov_nonneg f θ L.val)) h
  else W θ

lemma toReal_coveredChannel_of_pos {Θ Y : Type*} [Fintype Y] {n : ℕ} (f : Θ → Y → Bool)
    (W : DiscreteChannel Θ (ListCand Y n)) {θ : Θ} (h : 0 < covProf f W θ) (L : ListCand Y n) :
    (coveredChannel f W θ L).toReal = (W θ L).toReal * cov f θ L.val / covProf f W θ := by
  have h' : 0 < ∑ L' : ListCand Y n, (W θ L').toReal * cov f θ L'.val := covProf_def f W θ ▸ h
  dsimp only [coveredChannel]; rw [dite_eq_left h]
  convert weightPMF_toReal (fun L' : ListCand Y n ↦ (W θ L').toReal * cov f θ L'.val)
    (fun L' ↦ mul_nonneg ENNReal.toReal_nonneg (cov_nonneg f θ L'.val)) h' L using 1
  rw [covProf_def]

/-- The covered conditional channel achieves exact zero error (`listCov = 1`) under the covered
posterior `coveredPosterior`. -/
theorem listCov_coveredChannel {Θ Y : Type*} [Fintype Θ] [Fintype Y] {n : ℕ} (f : Θ → Y → Bool)
    (q : PMF Θ) (W : DiscreteChannel Θ (ListCand Y n)) (hs : 0 < listCov f q W) :
    listCov f (coveredPosterior f q W hs) (coveredChannel f W) = 1 := by
  rw [listCov_def]
  have hterm (θ : Θ) : ∑ L : ListCand Y n,
      (coveredPosterior f q W hs θ).toReal * (coveredChannel f W θ L).toReal * cov f θ L.val =
      (coveredPosterior f q W hs θ).toReal := by
    rw [toReal_coveredPosterior]
    rcases (covProf_nonneg f W θ).eq_or_lt with h0 | hpos; · simp [← h0]
    · simp_rw [toReal_coveredChannel_of_pos f W hpos]
      have hsq (L : ListCand Y n) : cov f θ L.val * cov f θ L.val = cov f θ L.val := by
        rw [cov_def]; split_ifs <;> norm_num
      have h1 (L : ListCand Y n) : (q θ).toReal * covProf f W θ / listCov f q W *
          ((W θ L).toReal * cov f θ L.val / covProf f W θ) * cov f θ L.val =
          ((q θ).toReal / listCov f q W) * ((W θ L).toReal * cov f θ L.val) := by
        have hmul : (q θ).toReal * covProf f W θ / listCov f q W *
            ((W θ L).toReal * cov f θ L.val / covProf f W θ) * cov f θ L.val =
            ((q θ).toReal / listCov f q W) *
              ((W θ L).toReal * (cov f θ L.val * cov f θ L.val)) :=
          by field_simp [hpos.ne']
        rw [hmul, hsq L]
      simp_rw [h1, ← mul_sum, ← covProf_def]; ring
  simp_rw [hterm, (coveredPosterior f q W hs).sum_toReal_eq_one]

/-- Coverage-conditioning lower bound (grouping inequality): for any acceptance predicate `f`,
prior `q`, and list channel `W` with positive coverage `s = listCov f q W`,
`s * channelMutualInfo (coveredPosterior f q W hs) (coveredChannel f W) - binEntropyBase2 s ≤
channelMutualInfo q W`. -/
theorem grouping_mutualInfo_le {Θ Y : Type*} [Fintype Θ] [Fintype Y] {n : ℕ} (f : Θ → Y → Bool)
    (q : PMF Θ) (W : DiscreteChannel Θ (ListCand Y n)) (hs : 0 < listCov f q W) :
    listCov f q W * channelMutualInfo (coveredPosterior f q W hs) (coveredChannel f W) -
      binEntropyBase2 (listCov f q W) ≤ channelMutualInfo q W := by
  let s := listCov f q W; let q₁ := coveredPosterior f q W hs; let W₁ := coveredChannel f W
  let m : ListCand Y n → ℝ := fun L ↦ (channelOutputPMF q W L).toReal
  let mp : ListCand Y n → ℝ := fun L ↦ ∑ θ : Θ, (q θ).toReal * (W θ L).toReal * cov f θ L.val
  let mm : ListCand Y n → ℝ :=
    fun L ↦ ∑ θ : Θ, (q θ).toReal * (W θ L).toReal * (1 - cov f θ L.val)
  have hJ (θ : Θ) (L : ListCand Y n) : 0 ≤ (q θ).toReal * (W θ L).toReal :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hm_eq (L : ListCand Y n) : m L = ∑ θ : Θ, (q θ).toReal * (W θ L).toReal :=
    toReal_channelOutputPMF_apply q W L
  have hm1 : ∑ L : ListCand Y n, m L = 1 := (channelOutputPMF q W).sum_toReal_eq_one
  have hmp1 : ∑ L : ListCand Y n, mp L = s := by dsimp [s, mp]; rw [listCov_def, sum_comm]
  have hmm_eq (L : ListCand Y n) : mm L = m L - mp L := by
    simp only [mm, mp, hm_eq, ← sum_sub_distrib]; exact sum_congr rfl fun θ _ ↦ by ring
  have hmm1 : ∑ L : ListCand Y n, mm L = 1 - s := by simp_rw [hmm_eq, sum_sub_distrib, hm1, hmp1]
  have hmge (θ : Θ) (L : ListCand Y n) : (q θ).toReal * (W θ L).toReal ≤ m L :=
    hm_eq L ▸ single_le_sum (fun θ' _ ↦ hJ θ' L) (mem_univ θ)
  have hmpge (θ : Θ) (L : ListCand Y n) : (q θ).toReal * (W θ L).toReal * cov f θ L.val ≤ mp L :=
    single_le_sum (fun θ' _ ↦ mul_nonneg (hJ θ' L) (cov_nonneg f θ' L.val)) (mem_univ θ)
  have hmp0 (L : ListCand Y n) : 0 ≤ mp L :=
    sum_nonneg fun θ _ ↦ mul_nonneg (hJ θ L) (cov_nonneg f θ L.val)
  have hmm0 (L : ListCand Y n) : 0 ≤ mm L :=
    sum_nonneg fun θ _ ↦ mul_nonneg (hJ θ L) (sub_nonneg.mpr (cov_le_one f θ L.val))
  have hprod (θ : Θ) (L : ListCand Y n) :
      (q₁ θ).toReal * (W₁ θ L).toReal = (q θ).toReal * (W θ L).toReal * cov f θ L.val / s := by
    dsimp only [q₁, W₁]; rw [toReal_coveredPosterior]
    rcases (covProf_nonneg f W θ).eq_or_lt with h0 | hpos
    · have hw0 : (W θ L).toReal * cov f θ L.val = 0 := le_antisymm
        (h0 ▸ single_le_sum (f := fun L' : ListCand Y n ↦ (W θ L').toReal * cov f θ L'.val)
          (fun L' _ ↦ mul_nonneg ENNReal.toReal_nonneg (cov_nonneg f θ L'.val)) (mem_univ L))
        (mul_nonneg ENNReal.toReal_nonneg (cov_nonneg f θ L.val))
      rw [mul_assoc (q θ).toReal, hw0, ← h0]; simp
    · rw [toReal_coveredChannel_of_pos f W hpos]; dsimp only [s]; field_simp [hpos.ne', hs.ne']
  have hmarg1 (L : ListCand Y n) : (channelOutputPMF q₁ W₁ L).toReal = mp L / s := by
    rw [toReal_channelOutputPMF_apply]; simp_rw [hprod]; rw [← sum_div]
  have hI1 : s * channelMutualInfo q₁ W₁ = ∑ θ : Θ, ∑ L : ListCand Y n,
      (q θ).toReal * (W θ L).toReal * cov f θ L.val *
        Real.logb 2 ((W₁ θ L).toReal / (mp L / s)) := by
    rw [channelMutualInfo_eq_sum, mul_sum]; refine sum_congr rfl fun θ _ ↦ ?_
    rw [mul_sum]; refine sum_congr rfl fun L _ ↦ ?_
    rw [hmarg1 L, hprod θ L, ← mul_assoc, mul_div_cancel₀ _ (show s ≠ 0 from hs.ne')]
  have hcov_cases (θ : Θ) (L : ListCand Y n) : cov f θ L.val = 0 ∨ cov f θ L.val = 1 := by
    rw [cov_def]; split_ifs <;> simp
  have hterm (θ : Θ) (L : ListCand Y n) :
      (q θ).toReal * (W θ L).toReal * cov f θ L.val *
          Real.logb 2 ((W₁ θ L).toReal / (mp L / s)) =
        (q θ).toReal * (W θ L).toReal * cov f θ L.val * Real.logb 2 ((W θ L).toReal / m L) -
          (q θ).toReal * (W θ L).toReal * cov f θ L.val * Real.logb 2 (covProf f W θ / s) -
          (q θ).toReal * (W θ L).toReal * cov f θ L.val * Real.logb 2 (mp L / m L) := by
    by_cases h0 : (q θ).toReal * (W θ L).toReal * cov f θ L.val = 0; · simp [h0]
    · have hcv : cov f θ L.val = 1 := (hcov_cases θ L).resolve_left fun h ↦ h0 (by simp [h])
      have hqW : 0 < (q θ).toReal * (W θ L).toReal :=
        lt_of_le_of_ne (hJ θ L) fun h ↦ h0 (by simp [← h])
      have hWp : 0 < (W θ L).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg fun h ↦ by simp [← h] at hqW
      have hc : 0 < covProf f W θ := lt_of_lt_of_le (by rw [hcv, mul_one]; exact hWp)
        (single_le_sum (f := fun L' : ListCand Y n ↦ (W θ L').toReal * cov f θ L'.val)
          (fun L' _ ↦ mul_nonneg ENNReal.toReal_nonneg (cov_nonneg f θ L'.val)) (mem_univ L))
      have hmpp : 0 < mp L := lt_of_lt_of_le (by rw [hcv, mul_one]; exact hqW) (hmpge θ L)
      have hmp : 0 < m L := lt_of_lt_of_le hqW (hmge θ L)
      have hW1 : (W₁ θ L).toReal = (W θ L).toReal / covProf f W θ := by
        dsimp only [W₁]; rw [toReal_coveredChannel_of_pos f W hc, hcv, mul_one]
      rw [hW1, hcv, mul_one, logb_two_div (div_pos hWp hc).ne' (div_pos hmpp hs).ne',
        logb_two_div hWp.ne' hc.ne', logb_two_div hmpp.ne' hs.ne', logb_two_div hWp.ne' hmp.ne',
        logb_two_div hc.ne' hs.ne', logb_two_div hmpp.ne' hmp.ne']; ring
  have hsplit : channelMutualInfo q W =
      ∑ θ : Θ, ∑ L : ListCand Y n,
        (q θ).toReal * (W θ L).toReal * cov f θ L.val * Real.logb 2 ((W θ L).toReal / m L) +
      ∑ θ : Θ, ∑ L : ListCand Y n,
        (q θ).toReal * (W θ L).toReal * (1 - cov f θ L.val) *
          Real.logb 2 ((W θ L).toReal / m L) := by
    rw [channelMutualInfo_eq_sum, ← sum_add_distrib]
    refine sum_congr rfl fun θ _ ↦ by
      rw [← sum_add_distrib]; exact sum_congr rfl fun L _ ↦ by ring
  have hC : 0 ≤ ∑ θ : Θ, ∑ L : ListCand Y n,
      (q θ).toReal * (W θ L).toReal * cov f θ L.val * Real.logb 2 (covProf f W θ / s) := by
    have he (θ : Θ) : ∑ L : ListCand Y n, (q θ).toReal * (W θ L).toReal * cov f θ L.val *
        Real.logb 2 (covProf f W θ / s) = (q θ).toReal * covProf f W θ *
          Real.logb 2 ((q θ).toReal * covProf f W θ / ((q θ).toReal * s)) := by
      rw [← sum_mul]
      rcases (ENNReal.toReal_nonneg : 0 ≤ (q θ).toReal).eq_or_lt with hq0 | hqp; · simp [← hq0]
      · rw [mul_div_mul_left _ _ hqp.ne']; congr 1
        rw [covProf_def, mul_sum]; exact sum_congr rfl fun L _ ↦ by ring
    simp_rw [he]
    refine gibbs_bits univ (fun θ ↦ (q θ).toReal * covProf f W θ) (fun θ ↦ (q θ).toReal * s)
      (fun θ _ ↦ mul_nonneg ENNReal.toReal_nonneg (covProf_nonneg f W θ))
      (fun θ _ ↦ mul_nonneg ENNReal.toReal_nonneg hs.le) (fun θ _ h ↦ ?_) ?_
    · have hqp : 0 < (q θ).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦ h (by simp [← h0])
      exact (mul_pos hqp hs).ne'
    · rw [← sum_mul, q.sum_toReal_eq_one, one_mul, sum_covProf_eq_listCov]
  have hD : s * Real.logb 2 s ≤ ∑ θ : Θ, ∑ L : ListCand Y n,
      (q θ).toReal * (W θ L).toReal * cov f θ L.val * Real.logb 2 (mp L / m L) := by
    rw [sum_comm]; simp_rw [← sum_mul]
    have h := log_sum_le_bits univ mp m (fun L _ ↦ hmp0 L) (fun _ _ ↦ ENNReal.toReal_nonneg)
      fun L _ hne ↦ ((lt_of_le_of_ne (hmp0 L) (Ne.symm hne)).trans_le (hm_eq L ▸
        sum_le_sum fun θ _ ↦ mul_le_of_le_one_right (hJ θ L) (cov_le_one f θ L.val))).ne'
    rwa [hmp1, hm1, div_one] at h
  have hB : (1 - s) * Real.logb 2 (1 - s) ≤ ∑ θ : Θ, ∑ L : ListCand Y n,
      (q θ).toReal * (W θ L).toReal * (1 - cov f θ L.val) *
        Real.logb 2 ((W θ L).toReal / m L) := by
    rw [sum_comm]
    have hL (L : ListCand Y n) : mm L * Real.logb 2 (mm L / m L) ≤
        ∑ θ : Θ, (q θ).toReal * (W θ L).toReal * (1 - cov f θ L.val) *
          Real.logb 2 ((W θ L).toReal / m L) := by
      have h := log_sum_le_bits univ
        (fun θ ↦ (q θ).toReal * (W θ L).toReal * (1 - cov f θ L.val))
        (fun θ ↦ (q θ).toReal * m L)
        (fun θ _ ↦ mul_nonneg (hJ θ L) (sub_nonneg.mpr (cov_le_one f θ L.val)))
        (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) fun θ _ hne ↦ by
          have hpos : 0 < (q θ).toReal * (W θ L).toReal * (1 - cov f θ L.val) :=
            lt_of_le_of_ne (mul_nonneg (hJ θ L) (sub_nonneg.mpr (cov_le_one f θ L.val)))
              (Ne.symm hne)
          have hqW : 0 < (q θ).toReal * (W θ L).toReal := by
            rcases hcov_cases θ L with hc | hc
            · rwa [hc, sub_zero, mul_one] at hpos
            · rw [hc, sub_self, mul_zero] at hpos; exact absurd hpos (lt_irrefl 0)
          have hqp : 0 < (q θ).toReal :=
            lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦ by simp [← h0] at hqW
          exact (mul_pos hqp (hqW.trans_le (hmge θ L))).ne'
      rw [← sum_mul, q.sum_toReal_eq_one, one_mul] at h
      refine h.trans_eq (sum_congr rfl fun θ _ ↦ ?_)
      rcases hcov_cases θ L with hc | hc
      · simp only [hc, sub_zero, mul_one]
        rcases (ENNReal.toReal_nonneg : 0 ≤ (q θ).toReal).eq_or_lt with hq0 | hqp
        · simp [← hq0]
        · rw [mul_div_mul_left _ _ hqp.ne']
      · simp [hc]
    have h := log_sum_le_bits univ mm m (fun L _ ↦ hmm0 L) (fun _ _ ↦ ENNReal.toReal_nonneg)
      fun L _ hne ↦ ((lt_of_le_of_ne (hmm0 L) (Ne.symm hne)).trans_le
        (by rw [hmm_eq L]; linarith [hmp0 L])).ne'
    rw [hmm1, hm1, div_one] at h; exact h.trans (sum_le_sum fun L _ ↦ hL L)
  simp_rw [hterm, sum_sub_distrib] at hI1; rw [hsplit, binEntropyBase2_eq_logb]; linarith

/-- Rate–distortion consequence of the grouping inequality. -/
theorem grouping_Rn_le {Θ Y : Type*} [Fintype Θ] [Fintype Y] {n : ℕ} (f : Θ → Y → Bool)
    (q : PMF Θ) (W : DiscreteChannel Θ (ListCand Y n)) (hs : 0 < listCov f q W) :
    listCov f q W * Rn f n (coveredPosterior f q W hs) 1 - binEntropyBase2 (listCov f q W) ≤
      channelMutualInfo q W := by
  have hRn := Rn_le_of_le_listCov f n (coveredPosterior f q W hs)
    (listCov_coveredChannel f q W hs).ge
  linarith [mul_le_mul_of_nonneg_left hRn hs.le, grouping_mutualInfo_le f q W hs]

/-- Universal bound `binEntropyBase2 s + 2 * s ≤ log₂ 5` for `s ∈ [0, 1]`. -/
theorem binEntropyBase2_add_two_mul_le_logb_five {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    binEntropyBase2 s + 2 * s ≤ Real.logb 2 5 := by
  rcases hs.1.eq_or_lt with rfl | hs0
  · simp only [binEntropyBase2_zero, mul_zero, add_zero]
    exact div_nonneg (Real.log_nonneg (by norm_num)) log_two_pos.le
  rcases hs.2.eq_or_lt with rfl | hs1
  · simp only [binEntropyBase2_one, zero_add, mul_one]
    have h4 : (2 : ℝ) = Real.logb 2 4 := by
      have h := logb_two_pow 2; norm_num at h; exact h.symm
    exact h4.le.trans (logb_two_le (by norm_num) (by norm_num))
  · have h1s : 0 < 1 - s := by linarith
    have e1 := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (show 0 < 4 / (5 * s) by positivity)) hs0.le
    have e2 := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (show 0 < 1 / (5 * (1 - s)) by positivity)) h1s.le
    rw [Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) hs0.ne'] at e1
    rw [Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) h1s.ne',
      Real.log_one] at e2
    have k1 : s * (4 / (5 * s) - 1) = 4 / 5 - s := by field_simp [hs0.ne']
    have k2 : (1 - s) * (1 / (5 * (1 - s)) - 1) = 1 / 5 - (1 - s) := by field_simp [h1s.ne']
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [k1] at e1; rw [k2] at e2
    rw [binEntropyBase2_eq_logb, Real.logb, Real.logb, Real.logb]
    rw [show -s * (Real.log s / Real.log 2) - (1 - s) * (Real.log (1 - s) / Real.log 2) + 2 * s =
        (-s * Real.log s - (1 - s) * Real.log (1 - s) + 2 * s * Real.log 2) / Real.log 2 by
      field_simp [log_two_pos.ne']]
    exact div_le_div_of_nonneg_right (by nlinarith) log_two_pos.le

/-- Equality in `binEntropyBase2_add_two_mul_le_logb_five` at `s = 4 / 5`. -/
theorem binEntropyBase2_add_two_mul_four_fifths :
    binEntropyBase2 (4 / 5) + 2 * (4 / 5) = Real.logb 2 5 := by
  have h4 : Real.log (4 / 5) = 2 * Real.log 2 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.log_pow]; norm_num
  have h1 : Real.log (1 - 4 / 5) = -Real.log 5 := by
    rw [show (1 : ℝ) - 4 / 5 = 5⁻¹ by norm_num, Real.log_inv]
  simp only [binEntropyBase2_eq_logb, Real.logb, h4, h1]
  field_simp [log_two_pos.ne']; ring

/-- History-independent designed binary source bank for arbitrary success levels: request `none`
returns a world-only `Bernoulli(p θ)` coverage indicator and `some j` returns codeword bit `j`. -/
def designedCovBank {Θ : Type*} (p : Θ → ℝ) (hp : ∀ θ, 0 ≤ p θ ∧ p θ ≤ 1)
    (c : Θ → List Bool) : FixedBank Θ (Option ℕ) Bool where
  avail _ _ := True
  kernel _
    | none => fun θ ↦ PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then p θ else 1 - p θ))
        (bernoulli_pmf_sum (hp θ).1 (hp θ).2)
    | some j => fun θ ↦ PMF.pure ((c θ).getD j false)

@[simp] lemma designedCovBank_kernel_none {Θ : Type*} (p : Θ → ℝ) (hp : ∀ θ, 0 ≤ p θ ∧ p θ ≤ 1)
    (c : Θ → List Bool) (tr : List (Option ℕ × Bool)) (θ : Θ) (b : Bool) :
    ((designedCovBank p hp c).kernel tr none θ b).toReal = if b then p θ else 1 - p θ := by
  have hnn : 0 ≤ if b then p θ else 1 - p θ := by
    cases b <;> simp <;> linarith [(hp θ).1, (hp θ).2]
  simp only [designedCovBank, PMF.ofFintype_apply, ENNReal.toReal_ofReal hnn]

@[simp] lemma designedCovBank_kernel_some {Θ : Type*} (p : Θ → ℝ) (hp : ∀ θ, 0 ≤ p θ ∧ p θ ≤ 1)
    (c : Θ → List Bool) (tr : List (Option ℕ × Bool)) (j : ℕ) (θ : Θ) :
    (designedCovBank p hp c).kernel tr (some j) θ = PMF.pure ((c θ).getD j false) := by rfl

private def mapReq {Θ Y J J' Z : Type*} (φ : J → J') :
    FixedProto Θ Y J Z → FixedProto Θ Y J' Z
  | .stop y => .stop y | .verify y g => .verify y fun b ↦ mapReq φ (g b)
  | .call r K g => .call (φ r) K fun z ↦ mapReq φ (g z)
  | .rand μ g => .rand μ fun z ↦ mapReq φ (g z)

private lemma mapReq_toProto {Θ Y J J' Z : Type*} (φ : J → J') :
    ∀ t : FixedProto Θ Y J Z, (mapReq φ t).toProto = t.toProto
  | .stop _ => rfl | .verify _ g => by simp [mapReq, mapReq_toProto φ]
  | .call _ _ g => by simp [mapReq, mapReq_toProto φ]
  | .rand _ g => by simp [mapReq, mapReq_toProto φ]

private lemma mapReq_some_respectsBank {Θ : Type*} (p : Θ → ℝ) (hp : ∀ θ, 0 ≤ p θ ∧ p θ ≤ 1)
    (c : Θ → List Bool) :
    ∀ (t : FixedProto Θ Θ ℕ Bool) (tr : List (ℕ × Bool)) (tr' : List (Option ℕ × Bool)),
      t.RespectsBank (bitSourceBank c) tr →
        (mapReq Option.some t).RespectsBank (designedCovBank p hp c) tr'
  | .stop _, _, _, _ => trivial
  | .verify _ g, tr, tr', ⟨hT, hF⟩ =>
      ⟨mapReq_some_respectsBank p hp c (g true) tr tr' hT,
       mapReq_some_respectsBank p hp c (g false) tr tr' hF⟩
  | .call _ _ g, _, _, ⟨_, hK, hg⟩ =>
      ⟨trivial, funext fun θ ↦ by rw [hK, bitSourceBank_kernel, designedCovBank_kernel_some],
       fun z ↦ mapReq_some_respectsBank p hp c (g z) _ _ (hg z)⟩
  | .rand _ g, tr, tr', hg => fun z ↦ mapReq_some_respectsBank p hp c (g z) tr tr' (hg z)

/-- Unique-answer achievability at every success level `s ∈ [0, 1]`: history-independent designed
binary sources support a source-first zero-shared-randomness protocol with `vdepth ≤ n`, bounded
`qdepth`, `s ≤ pAcc`, and
`pEcalls < Rn uniqAcc n q s + 1 + binEntropyBase2 s + 2 * s ≤ Rn + 1 + log₂ 5`. -/
theorem thm4ii_every_s {Θ : Type*} [Fintype Θ] [DecidableEq Θ] (q : PMF Θ)
    (hq : ∀ θ : Θ, q θ ≠ 0) (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    ∃ (p : Θ → ℝ) (hp : ∀ θ, 0 ≤ p θ ∧ p θ ≤ 1) (c : Θ → List Bool)
      (t : FixedProto Θ Θ (Option ℕ) Bool),
      t.RespectsBank (designedCovBank p hp c) [] ∧ t.toProto.IsSourceFirst ∧ t.toProto.NoRand ∧
      t.toProto.vdepth ≤ n ∧
      t.toProto.qdepth ≤
        1 + (univ.filter fun θ ↦ 0 < p θ).sup
          (fun θ ↦ ⌈Real.logb 2 (s / ((q θ).toReal * p θ))⌉₊ + 1) ∧
      s ≤ t.toProto.pAcc uniqAcc exactVerifier q ∧
      t.toProto.pEcalls uniqAcc exactVerifier q <
        Rn uniqAcc n q s + 1 + binEntropyBase2 s + 2 * s ∧
      Rn uniqAcc n q s + 1 + binEntropyBase2 s + 2 * s ≤
        Rn uniqAcc n q s + 1 + Real.logb 2 5 := by
  have hlast : Rn uniqAcc n q s + 1 + binEntropyBase2 s + 2 * s ≤
      Rn uniqAcc n q s + 1 + Real.logb 2 5 := by
    linarith [binEntropyBase2_add_two_mul_le_logb_five hs]
  obtain ⟨θ₀, _⟩ := q.support_nonempty; have _ : Nonempty Θ := ⟨θ₀⟩
  have hacc : ∀ θ : Θ, ∃ y : Θ, uniqAcc θ y = true := fun θ ↦ ⟨θ, by simp⟩
  rcases le_or_gt s (coverageVal uniqAcc n fun θ ↦ (q θ).toReal) with hsV | hsV
  · obtain ⟨L₀, hL₀⟩ := exists_listCand_eq_coverageVal uniqAcc n fun θ ↦ (q θ).toReal
    let t : FixedProto Θ Θ (Option ℕ) Bool := fixedListProto θ₀ L₀.val.toList
    have hv : t.toProto.vdepth ≤ n := by
      rw [fixedListProto_toProto]
      have h1 := listProto_vdepth_le (Θ := Θ) (Z := Bool) θ₀ L₀.val.toList
      rw [length_toList] at h1; have := L₀.card_le; omega
    have hsf0 : t.toProto.IsSourceFirst := by
      rw [fixedListProto_toProto]; exact isTargetOnly_isSourceFirst (listProto_isTargetOnly θ₀ _)
    have hnr0 : t.toProto.NoRand := by rw [fixedListProto_toProto]; exact listProto_noRand θ₀ _
    refine ⟨fun _ ↦ 0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ [], t,
      fixedListProto_respectsBank _ θ₀ _ [], hsf0, hnr0, hv,
      by rw [fixedListProto_toProto, listProto_qdepth]; exact Nat.zero_le _, ?_, ?_, hlast⟩
    · rw [Proto.pAcc_def]
      calc s ≤ ∑ θ : Θ, (q θ).toReal * cov uniqAcc θ L₀.val := hL₀ ▸ hsV
        _ ≤ ∑ θ : Θ, (q θ).toReal * t.toProto.acc uniqAcc exactVerifier θ :=
          sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left (by
            rw [← Proto.succ_eq_acc_of_vdepth_le uniqAcc exactVerifier hv θ,
              fixedListProto_toProto]
            exact cov_le_listProto_succ θ₀ uniqAcc L₀.val n L₀.card_le θ) ENNReal.toReal_nonneg
    · have hp0 : t.toProto.pEcalls uniqAcc exactVerifier q = 0 := by
        rw [Proto.pEcalls_def, fixedListProto_toProto]
        simp_rw [listProto_ecalls, mul_zero, sum_const_zero]
      linarith [Rn_nonneg uniqAcc n q s, binEntropyBase2_nonneg hs.1 hs.2, hs.1]
  · have hVpos := coverageVal_pos_of_pos uniqAcc n (fun _ ↦ ENNReal.toReal_nonneg)
      (toReal_pos_of_ne_zero (hq θ₀)) (hacc θ₀)
    have hspos : 0 < s := hVpos.trans hsV
    obtain ⟨W, hWcov, hWopt⟩ := Rn_attained uniqAcc n q hacc hs.2
    have hWcov_eq : listCov uniqAcc q W = s :=
      opt_channel_coverage_eq uniqAcc n q hacc ⟨hsV.le, hs.2⟩ hWcov hWopt
    let p : Θ → ℝ := covProf uniqAcc W
    have hp : ∀ θ, 0 ≤ p θ ∧ p θ ≤ 1 := fun θ ↦ ⟨covProf_nonneg _ W θ, covProf_le_one _ W θ⟩
    have hWpos : 0 < listCov uniqAcc q W := hWcov_eq.symm ▸ hspos
    let q₁ : PMF Θ := coveredPosterior uniqAcc q W hWpos
    have hq₁_val (θ : Θ) : (q₁ θ).toReal = (q θ).toReal * p θ / s := by
      rw [toReal_coveredPosterior, hWcov_eq]
    let S := univ.filter fun θ : Θ ↦ 0 < p θ
    have hS (θ : Θ) : θ ∈ S ↔ q₁ θ ≠ 0 := by
      simp only [S, mem_filter, mem_univ, true_and]
      exact ⟨fun hpθ ↦ ne_zero_of_toReal_pos (by
          rw [hq₁_val]; exact div_pos (mul_pos (toReal_pos_of_ne_zero (hq θ)) hpθ) hspos),
        fun hne ↦ by
          have hpos := toReal_pos_of_ne_zero hne
          rw [hq₁_val, div_pos_iff_of_pos_right hspos] at hpos
          exact (mul_pos_iff_of_pos_left (toReal_pos_of_ne_zero (hq θ))).mp hpos⟩
    have hcov_proto (a : Θ → ℝ) (ha0 : ∀ θ ∈ S, 0 < a θ) (ha1 : ∀ θ ∈ S, a θ ≤ 1)
        (hqa : ∀ θ ∈ S, (q₁ θ).toReal ≤ a θ) (hsum : ∑ θ ∈ S, a θ ≤ n + 1)
        (hbound : ∑ θ ∈ S, (q₁ θ).toReal * Real.logb 2 (1 / a θ) ≤ Rn uniqAcc n q₁ 1) :
        ∃ (c : Θ → List Bool) (t : FixedProto Θ Θ (Option ℕ) Bool),
          t.RespectsBank (designedCovBank p hp c) [] ∧ t.toProto.IsSourceFirst ∧
          t.toProto.NoRand ∧ t.toProto.vdepth ≤ n ∧
          t.toProto.qdepth ≤
            1 + S.sup (fun θ ↦ ⌈Real.logb 2 (s / ((q θ).toReal * p θ))⌉₊ + 1) ∧
          s ≤ t.toProto.pAcc uniqAcc exactVerifier q ∧
          t.toProto.pEcalls uniqAcc exactVerifier q <
            Rn uniqAcc n q s + 1 + binEntropyBase2 s + 2 * s := by
      obtain ⟨c, t₁, hB₁, hsf₁, hnr₁, hvd₁, hqd₁, hspec₁⟩ :=
        exists_zeroError_codeProto S a ha0 ha1 n hsum
      let B := designedCovBank p hp c
      let t : FixedProto Θ Θ (Option ℕ) Bool :=
        .call none (B.kernel [] none) fun b ↦ if b then mapReq Option.some t₁ else .stop θ₀
      have htB : t.RespectsBank B [] := ⟨trivial, rfl, fun b ↦ by
        cases b; · exact trivial
        · exact mapReq_some_respectsBank p hp c t₁ [] _ hB₁⟩
      have htsf : t.toProto.IsSourceFirst := fun b ↦ by
        cases b; · exact trivial
        · simp only [ite_true, mapReq_toProto]; exact hsf₁
      have htnr : t.toProto.NoRand := (Proto.noRand_call _ _).mpr fun b ↦ by
        cases b; · simp
        · simp only [ite_true, mapReq_toProto]; exact hnr₁
      have htvd : t.toProto.vdepth ≤ n := by
        rw [FixedProto.toProto_call, Proto.vdepth_call]
        refine Finset.sup_le fun b _ ↦ ?_
        cases b; · simp
        · simp only [ite_true, mapReq_toProto]; exact hvd₁
      refine ⟨c, t, htB, htsf, htnr, htvd, ?_, ?_, ?_⟩
      · rw [FixedProto.toProto_call, Proto.qdepth_call]
        refine Nat.add_le_add_left (Finset.sup_le fun b _ ↦ ?_) 1
        cases b; · exact Nat.zero_le _
        · simp only [ite_true, mapReq_toProto]
          refine hqd₁.trans (Finset.sup_mono_fun fun θ hθ ↦
            Nat.add_le_add_right (Nat.ceil_mono ?_) 1)
          have hq₁p := toReal_pos_of_ne_zero ((hS θ).mp hθ)
          rw [show s / ((q θ).toReal * p θ) = 1 / (q₁ θ).toReal by rw [hq₁_val θ, one_div_div]]
          exact logb_two_le (one_div_pos.mpr (ha0 θ hθ))
            (one_div_le_one_div_of_le hq₁p (hqa θ hθ))
      · rw [Proto.pAcc_def, ← hWcov_eq, ← sum_covProf_eq_listCov]
        refine sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [FixedProto.toProto_call, Proto.acc_call, Fintype.sum_bool]
        simp only [ite_true, Bool.false_eq_true, ite_false, B, designedCovBank_kernel_none,
          mapReq_toProto, FixedProto.toProto_stop, Proto.acc_stop]
        have hnn : 0 ≤ (1 - p θ) * (if uniqAcc θ θ₀ then (1 : ℝ) else 0) :=
          mul_nonneg (sub_nonneg.mpr (hp θ).2) (by split_ifs <;> norm_num)
        rcases (hp θ).1.eq_or_lt with hp0 | hpp
        · have hp0' : p θ = 0 := hp0.symm
          change p θ ≤ _; rw [hp0']; simpa [hp0'] using hnn
        · rw [(hspec₁ θ (mem_filter.mpr ⟨mem_univ θ, hpp⟩)).1, mul_one]; linarith
      · have hterm (θ : Θ) : t.toProto.ecalls uniqAcc exactVerifier θ =
            1 + p θ * t₁.toProto.ecalls uniqAcc exactVerifier θ := by
          rw [FixedProto.toProto_call, Proto.ecalls_call, Fintype.sum_bool]
          simp [B, mapReq_toProto]
        have hsum_ec : t.toProto.pEcalls uniqAcc exactVerifier q =
            1 + s * ∑ θ ∈ S, (q₁ θ).toReal * t₁.toProto.ecalls uniqAcc exactVerifier θ := by
          rw [Proto.pEcalls_def]; simp_rw [hterm, mul_add, mul_one, sum_add_distrib,
            q.sum_toReal_eq_one]
          congr 1; rw [mul_sum]
          rw [← sum_subset (subset_univ S) fun θ _ hθ ↦ by
            have hp0 : p θ = 0 := le_antisymm
              (not_lt.mp fun h ↦ hθ (mem_filter.mpr ⟨mem_univ θ, h⟩)) (hp θ).1
            simp [hp0]]
          refine sum_congr rfl fun θ _ ↦ ?_; rw [hq₁_val θ]; field_simp [hspos.ne']
        have hSne : S.Nonempty := by
          obtain ⟨θ₁, hθ₁⟩ := q₁.support_nonempty
          exact ⟨θ₁, (hS θ₁).mpr ((q₁.mem_support_iff θ₁).mp hθ₁)⟩
        have hq₁_sumS : ∑ θ ∈ S, (q₁ θ).toReal = 1 := q₁.sum_toReal_eq_one ▸
          sum_subset (subset_univ S) fun θ _ hθ ↦ by simp [not_not.mp (mt (hS θ).mpr hθ)]
        have hlt : ∑ θ ∈ S, (q₁ θ).toReal * t₁.toProto.ecalls uniqAcc exactVerifier θ <
            Rn uniqAcc n q₁ 1 + 2 := by
          calc _ < ∑ θ ∈ S, (q₁ θ).toReal * (Real.logb 2 (1 / a θ) + 2) :=
                sum_lt_sum_of_nonempty hSne fun θ hθ ↦
                  mul_lt_mul_of_pos_left (hspec₁ θ hθ).2.2 (toReal_pos_of_ne_zero ((hS θ).mp hθ))
            _ = (∑ θ ∈ S, (q₁ θ).toReal * Real.logb 2 (1 / a θ)) + 2 := by
                simp_rw [mul_add, sum_add_distrib, ← sum_mul, hq₁_sumS, one_mul]
            _ ≤ Rn uniqAcc n q₁ 1 + 2 := add_le_add_left hbound 2
        have hgr := grouping_Rn_le uniqAcc q W hWpos; rw [hWcov_eq, hWopt] at hgr
        have hmul := mul_lt_mul_of_pos_left hlt hspos; rw [hsum_ec]; linarith
    rcases le_or_gt S.card (n + 1) with hsmall | hlarge
    · obtain ⟨c, t, hB, hsf, hnr, hvd, hqd, hpacc, hpec⟩ := hcov_proto (fun _ ↦ 1)
        (fun _ _ ↦ one_pos) (fun _ _ ↦ le_rfl) (fun θ _ ↦ q₁.sum_toReal_eq_one ▸
          single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (mem_univ θ))
        (by rw [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hsmall) (by simp [Rn_nonneg])
      exact ⟨p, hp, c, t, hB, hsf, hnr, hvd, hqd, hpacc, hpec, hlast⟩
    · obtain ⟨τ, hτ0, hτ1, hτ_sum⟩ := exists_tau_on_support q₁ n hS hlarge.le
      obtain ⟨c, t, hB, hsf, hnr, hvd, hqd, hpacc, hpec⟩ := hcov_proto
        (fun θ ↦ min 1 ((q₁ θ).toReal / τ))
        (fun θ hθ ↦ lt_min one_pos (div_pos (toReal_pos_of_ne_zero ((hS θ).mp hθ)) hτ0))
        (fun _ _ ↦ min_le_left _ _) (fun θ _ ↦ le_min (q₁.sum_toReal_eq_one ▸
          single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (mem_univ θ))
          (le_div_self ENNReal.toReal_nonneg hτ0 hτ1))
        hτ_sum.le (waterfill_le_Rn q₁ n hS hτ0 hτ_sum)
      exact ⟨p, hp, c, t, hB, hsf, hnr, hvd, hqd, hpacc, hpec, hlast⟩

end EverySuccessLevel

/-! ### What interleaving saves: given banks, unbounded factor, and designed-source bounds -/

section InterleavingSaves

/-- Index map on `Fin (2 ^ m + 1)` identifying worlds `0` and `1` at index `0`. -/
def prop6Idx (m : ℕ) (θ : Fin (2 ^ m + 1)) : ℕ := θ.val - 1

lemma prop6Idx_def (m : ℕ) (θ : Fin (2 ^ m + 1)) : prop6Idx m θ = θ.val - 1 := by rfl

/-- Prior `(1 - ε, ε / 2^m, ..., ε / 2^m)` on `Fin (2 ^ m + 1)`. -/
def prop6BankPrior (m : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : PMF (Fin (2 ^ m + 1)) :=
  PMF.ofFintype
    (fun θ : Fin (2 ^ m + 1) ↦ ENNReal.ofReal (if θ = 0 then 1 - ε else ε / 2 ^ m)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun θ _ ↦ by split_ifs <;> positivity),
        Fin.sum_univ_succ]
      simp only [↓reduceIte, Fin.succ_ne_zero, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [show (2 ^ m : ℕ) * (ε / (2 : ℝ) ^ m) = ε by push_cast; field_simp,
        show 1 - ε + ε = 1 by ring, ENNReal.ofReal_one])

@[simp] lemma toReal_prop6BankPrior (m : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (θ : Fin (2 ^ m + 1)) :
    (prop6BankPrior m hε0 hε1 θ).toReal = if θ = 0 then 1 - ε else ε / 2 ^ m := by
  have hnn : 0 ≤ if θ = 0 then 1 - ε else ε / (2 : ℝ) ^ m := by split_ifs <;> positivity
  simp only [prop6BankPrior, PMF.ofFintype_apply, ENNReal.toReal_ofReal hnn]

/-- Fixed index-bit source bank on `Fin (2 ^ m + 1)`. -/
def prop6IndexBank (m : ℕ) : FixedBank (Fin (2 ^ m + 1)) (Fin m) Bool where
  avail _ _ := True
  kernel _ j θ := PMF.pure (Nat.testBit (prop6Idx m θ) j)

@[simp] lemma prop6IndexBank_avail (m : ℕ) (tr : List (Fin m × Bool)) (j : Fin m) :
    (prop6IndexBank m).avail tr j := by trivial

@[simp] lemma prop6IndexBank_kernel (m : ℕ) (tr : List (Fin m × Bool)) (j : Fin m)
    (θ : Fin (2 ^ m + 1)) :
    (prop6IndexBank m).kernel tr j θ = PMF.pure (Nat.testBit (prop6Idx m θ) j) := by rfl

private def prop6ToWorld (m v : ℕ) : Fin (2 ^ m + 1) :=
  if h : v + 1 < 2 ^ m + 1 then ⟨v + 1, h⟩ else 0

private def prop6ReadBits (m : ℕ) :
    ℕ → ℕ → FixedProto (Fin (2 ^ m + 1)) (Fin (2 ^ m + 1)) (Fin m) Bool
  | 0, v => .stop (prop6ToWorld m v)
  | k + 1, v =>
      if h : k < m then
        .call ⟨k, h⟩ ((prop6IndexBank m).kernel [] ⟨k, h⟩) fun z ↦
          prop6ReadBits m k (v + if z then 2 ^ k else 0)
      else .stop 0

/-- Interleaved protocol against `prop6IndexBank m`: verify world `0`, then read the `m` bits. -/
def prop6Interleaved (m : ℕ) : FixedProto (Fin (2 ^ m + 1)) (Fin (2 ^ m + 1)) (Fin m) Bool :=
  .verify 0 fun b ↦ if b then .stop 0 else prop6ReadBits m m 0

private lemma prop6ReadBits_respectsBank (m : ℕ) :
    ∀ k v tr, (prop6ReadBits m k v).RespectsBank (prop6IndexBank m) tr
  | 0, _, _ => trivial
  | k + 1, v, tr => by
      dsimp only [prop6ReadBits]; split_ifs
      · exact ⟨trivial, rfl, fun _ ↦ prop6ReadBits_respectsBank m k _ _⟩
      · exact trivial

private lemma prop6ReadBits_vdepth (m : ℕ) : ∀ k v, (prop6ReadBits m k v).toProto.vdepth = 0
  | 0, _ => rfl
  | k + 1, v => by
      dsimp only [prop6ReadBits]; split_ifs
      · simp [prop6ReadBits_vdepth m k]
      · rfl

private lemma prop6ReadBits_acc (m : ℕ) : ∀ k v θ, k ≤ m →
    (prop6ReadBits m k v).toProto.acc uniqAcc exactVerifier θ =
      if prop6ToWorld m (v + prop6Idx m θ % 2 ^ k) = θ then 1 else 0
  | 0, v, θ, _ => by
      simp only [prop6ReadBits, FixedProto.toProto_stop, Proto.acc_stop, pow_zero, Nat.mod_one,
        add_zero, uniqAcc_eq_true]
      by_cases h : prop6ToWorld m v = θ
      · simp [h]
      · simp [h, Ne.symm h]
  | k + 1, v, θ, hk => by
      have hkm : k < m := by omega
      simp only [prop6ReadBits, hkm, ↓reduceDIte, FixedProto.toProto_call, Proto.acc_call,
        prop6IndexBank, sum_pure_bool]
      rw [prop6ReadBits_acc m k _ θ (by omega), add_assoc]
      have hbit : (if Nat.testBit (prop6Idx m θ) k then 2 ^ k else 0) +
          prop6Idx m θ % 2 ^ k = prop6Idx m θ % 2 ^ (k + 1) := by
        rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
        rcases Nat.mod_two_eq_zero_or_one (prop6Idx m θ / 2 ^ k) with h | h
        · simp [h]
        · simp [h]; ring
      rw [hbit]

private lemma prop6ReadBits_ecalls (m : ℕ) : ∀ k v θ, k ≤ m →
    (prop6ReadBits m k v).toProto.ecalls uniqAcc exactVerifier θ = k
  | 0, _, _, _ => by simp [prop6ReadBits]
  | k + 1, v, θ, hk => by
      have hkm : k < m := by omega
      simp only [prop6ReadBits, hkm, ↓reduceDIte, FixedProto.toProto_call, Proto.ecalls_call,
        prop6IndexBank, sum_pure_bool]
      rw [prop6ReadBits_ecalls m k _ θ (by omega)]; push_cast; ring

private lemma targetOnly_sum_acc_le {Θ Z : Type*} [Finite Θ] [DecidableEq Θ] [Fintype Z]
    [Nonempty Θ] {t : Proto Θ Θ Z} (hto : t.IsTargetOnly) {n : ℕ} (hv : t.vdepth ≤ n)
    (S : Finset Θ) : ∑ θ ∈ S, t.acc uniqAcc exactVerifier θ ≤ n + 1 := by
  let _ := Fintype.ofFinite Θ; let w : Θ → ℝ := fun θ ↦ if θ ∈ S then 1 else 0
  have hw (θ : Θ) : 0 ≤ w θ := by dsimp [w]; split_ifs <;> norm_num
  have hup := (prop1_upper_blind uniqAcc exactVerifier t hto.isBlind w hw n).trans_eq
    (Vg_exactVerifier_eq uniqAcc n hw)
  have hV : coverageVal uniqAcc n w ≤ n + 1 := by
    rw [coverageVal_def]; refine sup'_le _ _ fun L _ ↦ ?_
    calc ∑ θ : Θ, w θ * cov uniqAcc θ L.val
        ≤ ∑ θ : Θ, if θ ∈ L.val then (1 : ℝ) else 0 := sum_le_sum fun θ _ ↦ by
          rw [cov_uniqAcc]; dsimp [w]; split_ifs <;> norm_num
      _ = L.val.card := by rw [← sum_filter]; simp
      _ ≤ n + 1 := by exact_mod_cast L.card_le
  have hlhs : ∑ θ ∈ S, t.acc uniqAcc exactVerifier θ =
      ∑ θ : Θ, w θ * t.succ uniqAcc exactVerifier θ n := by
    simp_rw [Proto.succ_eq_acc_of_vdepth_le uniqAcc exactVerifier hv, w, ite_mul, one_mul,
      zero_mul, ← sum_filter]
    exact sum_congr (by ext; simp) fun _ _ ↦ rfl
  linarith

private lemma prop6_bank_lower_aux (m : ℕ) :
    ∀ (t : FixedProto (Fin (2 ^ m + 1)) (Fin (2 ^ m + 1)) (Fin m) Bool)
      (tr : List (Fin m × Bool)) (J : Finset (Fin m)),
      t.RespectsBank (prop6IndexBank m) tr → t.toProto.IsSourceFirst → t.toProto.vdepth ≤ 1 →
      (∀ θ, (∀ j ∈ J, Nat.testBit (prop6Idx m θ) j = false) →
        t.toProto.acc uniqAcc exactVerifier θ = 1) →
      (m : ℝ) - J.card ≤ t.toProto.ecalls uniqAcc exactVerifier 0 := by
  have hto (t : Proto (Fin (2 ^ m + 1)) (Fin (2 ^ m + 1)) Bool) (J : Finset (Fin m))
      (ht : t.IsTargetOnly) (hv : t.vdepth ≤ 1)
      (hz : ∀ θ, (∀ j ∈ J, Nat.testBit (prop6Idx m θ) j = false) →
        t.acc uniqAcc exactVerifier θ = 1) :
      (m : ℝ) - J.card ≤ t.ecalls uniqAcc exactVerifier 0 := by
    by_cases hJ : J.card < m
    · exfalso
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, j₀ ∉ J := by
        by_contra h; push Not at h
        have := card_le_card (show (univ : Finset (Fin m)) ⊆ J from fun j _ ↦ h j)
        simp at this; omega
      have hpow : 2 ^ (j₀ : ℕ) < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) j₀.isLt
      have hpos : 1 ≤ 2 ^ (j₀ : ℕ) := Nat.one_le_two_pow
      let a : Fin (2 ^ m + 1) := ⟨0, by omega⟩; let b : Fin (2 ^ m + 1) := ⟨1, by omega⟩
      let c : Fin (2 ^ m + 1) := ⟨2 ^ (j₀ : ℕ) + 1, by omega⟩
      let S : Finset (Fin (2 ^ m + 1)) := {a, b, c}
      have hSc : S.card = 3 := by
        have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
        have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
        have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
        rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
      have h1 := targetOnly_sum_acc_le ht hv S
      have hS1 : ∑ θ ∈ S, t.acc uniqAcc exactVerifier θ = 3 := by
        have haccS (θ : Fin (2 ^ m + 1)) (hθ : θ ∈ S) : t.acc uniqAcc exactVerifier θ = 1 :=
          hz θ fun j hj ↦ by
            simp only [S, mem_insert, mem_singleton] at hθ
            rcases hθ with rfl | rfl | rfl
            · simp [prop6Idx, a]
            · simp [prop6Idx, b]
            · have hne : (j₀ : ℕ) ≠ j := fun e ↦ hj₀ (Fin.ext e ▸ hj)
              simp [prop6Idx, c, hne]
        rw [sum_congr rfl haccS, sum_const, hSc]; norm_num
      norm_num at h1; linarith
    · have : (m : ℝ) ≤ J.card := by exact_mod_cast not_lt.mp hJ
      linarith [proto_ecalls_nonneg uniqAcc exactVerifier t 0]
  intro t; induction t with
  | stop _ => intro _ J _ _ hv hz; exact hto _ J trivial hv hz
  | verify _ _ _ => intro _ J _ hsf hv hz; exact hto _ J hsf hv hz
  | call j K next ih =>
      intro tr J hB hsf hv hz; obtain ⟨_, hK, hnext⟩ := hB; subst hK
      rw [FixedProto.toProto_call, Proto.vdepth_call] at hv
      have hv' : (next false).toProto.vdepth ≤ 1 :=
        (Finset.le_sup (f := fun z ↦ (next z).toProto.vdepth) (mem_univ false)).trans hv
      have hz' (θ : Fin (2 ^ m + 1))
          (hθ : ∀ i ∈ insert j J, Nat.testBit (prop6Idx m θ) i = false) :
          (next false).toProto.acc uniqAcc exactVerifier θ = 1 := by
        have h1 := hz θ fun i hi ↦ hθ i (mem_insert_of_mem hi)
        rw [FixedProto.toProto_call, Proto.acc_call, prop6IndexBank, sum_pure_bool,
          hθ j (mem_insert_self j J)] at h1; exact h1
      have hrec := ih false _ (insert j J) (hnext false) (hsf false) hv' hz'
      have hcard : ((insert j J).card : ℝ) ≤ J.card + 1 := by exact_mod_cast card_insert_le j J
      rw [FixedProto.toProto_call, Proto.ecalls_call, prop6IndexBank, sum_pure_bool]
      simp only [prop6Idx, Fin.val_zero, zero_tsub, Nat.zero_testBit]; linarith
  | rand μ next ih =>
      intro tr J hB hsf hv hz
      rw [FixedProto.toProto_rand, Proto.vdepth_rand] at hv
      rw [FixedProto.toProto_rand, Proto.ecalls_rand]
      calc (m : ℝ) - J.card = ∑ z : Bool, (μ z).toReal * ((m : ℝ) - J.card) := by
            rw [← sum_mul, μ.sum_toReal_eq_one, one_mul]
        _ ≤ ∑ z : Bool, (μ z).toReal * (next z).toProto.ecalls uniqAcc exactVerifier 0 :=
            sum_le_sum fun z _ ↦ by
              by_cases hz0 : μ z = 0; · simp [hz0]
              · refine mul_le_mul_of_nonneg_left (ih z tr J (hB z) (hsf z)
                  ((Finset.le_sup (f := fun z' ↦ (next z').toProto.vdepth) (mem_univ z)).trans hv)
                  fun θ hθ ↦ pmf_sum_mul_eq_one_imp
                    (fun z' ↦ proto_acc_le_one uniqAcc exactVerifier (next z').toProto θ)
                    (by simpa [Proto.acc_rand] using hz θ hθ) hz0) ENNReal.toReal_nonneg

/-- Against the fixed index-bit bank on `2^m + 1` worlds with prior `(1 - ε, ε/2^m, ..., ε/2^m)`,
`prop6Interleaved m` achieves zero error with `vdepth ≤ 1` and `pEcalls = ε * m`, while every
source-first zero-error protocol respecting the bank with `vdepth ≤ 1` uses at least `(1 - ε) * m`
expected calls. -/
theorem prop6_given_bank (m : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let q := prop6BankPrior m hε0.le hε1.le
    ((prop6Interleaved m).RespectsBank (prop6IndexBank m) [] ∧
      (prop6Interleaved m).toProto.vdepth ≤ 1 ∧
      (∀ θ, (prop6Interleaved m).toProto.acc uniqAcc exactVerifier θ = 1) ∧
      (prop6Interleaved m).toProto.pEcalls uniqAcc exactVerifier q = ε * m) ∧
    ∀ t : FixedProto (Fin (2 ^ m + 1)) (Fin (2 ^ m + 1)) (Fin m) Bool,
      t.RespectsBank (prop6IndexBank m) [] → t.toProto.IsSourceFirst → t.toProto.vdepth ≤ 1 →
      t.toProto.pAcc uniqAcc exactVerifier q = 1 →
      (1 - ε) * m ≤ t.toProto.pEcalls uniqAcc exactVerifier q := by
  dsimp only; refine ⟨⟨⟨trivial, prop6ReadBits_respectsBank m m 0 []⟩, ?_, ?_, ?_⟩, ?_⟩
  · simp [prop6Interleaved, prop6ReadBits_vdepth]
  · intro θ
    by_cases hθ : θ = 0; · subst hθ; simp [prop6Interleaved]
    · have h0 : uniqAcc θ 0 = false := Bool.eq_false_iff.mpr (by simp [uniqAcc_eq_true, hθ])
      have htw : prop6ToWorld m (prop6Idx m θ % 2 ^ m) = θ := by
        have hpos : 1 ≤ θ.val := Nat.pos_of_ne_zero fun h ↦ hθ (Fin.ext h)
        have hlt : prop6Idx m θ < 2 ^ m := by dsimp [prop6Idx]; omega
        rw [Nat.mod_eq_of_lt hlt]; dsimp [prop6ToWorld, prop6Idx]
        rw [dite_eq_left (by omega)]; ext; dsimp; omega
      simp only [prop6Interleaved, FixedProto.toProto_verify, Proto.acc_verify, h0,
        exactVerifier_def, sum_pure_bool, Bool.false_eq_true, ↓reduceIte]
      simp [prop6ReadBits_acc m m 0 θ le_rfl, htw]
  · rw [Proto.pEcalls_def, Fin.sum_univ_succ]
    have hec0 : (prop6Interleaved m).toProto.ecalls uniqAcc exactVerifier 0 = 0 := by
      simp [prop6Interleaved]
    have hecs (i : Fin (2 ^ m)) :
        (prop6Interleaved m).toProto.ecalls uniqAcc exactVerifier i.succ = m := by
      have h0 : uniqAcc i.succ 0 = false :=
        Bool.eq_false_iff.mpr (by simp [uniqAcc_eq_true, Fin.succ_ne_zero])
      simp [prop6Interleaved, h0, prop6ReadBits_ecalls m m 0 _ le_rfl]
    simp only [hec0, hecs, mul_zero, zero_add, toReal_prop6BankPrior, Fin.succ_ne_zero, ite_false,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  · intro t hB hsf hv hpacc
    have hq_ne (θ : Fin (2 ^ m + 1)) : prop6BankPrior m hε0.le hε1.le θ ≠ 0 :=
      ne_zero_of_toReal_pos (by rw [toReal_prop6BankPrior]; split_ifs <;> positivity)
    have hacc (θ : Fin (2 ^ m + 1)) : t.toProto.acc uniqAcc exactVerifier θ = 1 :=
      pmf_sum_mul_eq_one_imp (fun θ' ↦ proto_acc_le_one uniqAcc exactVerifier t.toProto θ')
        (by simpa [Proto.pAcc_def] using hpacc) (hq_ne θ)
    have h0 : (m : ℝ) ≤ t.toProto.ecalls uniqAcc exactVerifier 0 := by
      simpa using prop6_bank_lower_aux m t [] ∅ hB hsf hv fun θ _ ↦ hacc θ
    rw [Proto.pEcalls_def]
    calc (1 - ε) * m ≤ (prop6BankPrior m hε0.le hε1.le 0).toReal *
            t.toProto.ecalls uniqAcc exactVerifier 0 := by
          rw [toReal_prop6BankPrior]; simp only [ite_true]
          exact mul_le_mul_of_nonneg_left h0 (by linarith)
      _ ≤ ∑ θ : Fin (2 ^ m + 1), (prop6BankPrior m hε0.le hε1.le θ).toReal *
            t.toProto.ecalls uniqAcc exactVerifier θ :=
          single_le_sum (fun θ _ ↦ mul_nonneg ENNReal.toReal_nonneg
            (proto_ecalls_nonneg uniqAcc exactVerifier t.toProto θ)) (mem_univ 0)

/-- For `0 < ε < 1 / 2`, the additive call gap `(1 - 2 * ε) * m` against `prop6IndexBank m` is
unbounded over `m`. -/
theorem prop6_given_bank_unbounded {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) (B : ℝ) :
    ∃ m : ℕ, 2 ≤ m ∧
      let q := prop6BankPrior m hε0.le (by linarith)
      ∀ t : FixedProto (Fin (2 ^ m + 1)) (Fin (2 ^ m + 1)) (Fin m) Bool,
        t.RespectsBank (prop6IndexBank m) [] → t.toProto.IsSourceFirst → t.toProto.vdepth ≤ 1 →
        t.toProto.pAcc uniqAcc exactVerifier q = 1 →
        B < t.toProto.pEcalls uniqAcc exactVerifier q -
          (prop6Interleaved m).toProto.pEcalls uniqAcc exactVerifier q := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (B / (1 - 2 * ε))
  let m := max 2 m₀; refine ⟨m, le_max_left _ _, fun t hB hsf hv hpacc ↦ ?_⟩
  obtain ⟨⟨_, _, _, hi⟩, hsf_lb⟩ := prop6_given_bank m hε0 (by linarith : ε < 1)
  have hm1 : (m₀ : ℝ) ≤ m := by exact_mod_cast le_max_right 2 m₀
  have hm_gt := (div_lt_iff₀ (show 0 < 1 - 2 * ε by linarith)).mp (hm₀.trans_le hm1)
  linarith [hsf_lb t hB hsf hv hpacc]

/-- Unbounded multiplicative factor on three worlds with prior `q = (1 - 2p, p, p)` (`0 < p ≤
1 / 4`), `n = 1`, and `s = 1`: `Rn uniqAcc 1 q 1 = 2 * p`, an interleaved binary protocol
achieves zero error with `pEcalls = 2 * p`, while every source-first zero-error protocol with
`vdepth ≤ 1` uses `pEcalls ≥ 1`. -/
theorem prop6_unbounded_factor {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 4) :
    let q := infoBoundaryPrior hp0 (by linarith)
    Rn uniqAcc 1 q 1 = 2 * p ∧
    (∃ t : FixedProto (Fin 3) (Fin 3) PUnit.{1} Bool,
      t.RespectsBank (infoBoundaryBank PUnit.{1}) [] ∧ t.toProto.vdepth ≤ 1 ∧
      t.toProto.pAcc uniqAcc exactVerifier q = 1 ∧
      t.toProto.pEcalls uniqAcc exactVerifier q = 2 * p) ∧
    (∀ {Z : Type u} [Fintype Z] (t : Proto (Fin 3) (Fin 3) Z),
      t.IsSourceFirst → t.vdepth ≤ 1 → t.pAcc uniqAcc exactVerifier q = 1 →
      1 ≤ t.pEcalls uniqAcc exactVerifier q) := by
  have hp2 : p < 1 / 2 := by linarith
  refine ⟨?_, ?_, (fixed_expected_info_boundary.{u, 0} hp0 hp2).2.1⟩
  · let q := infoBoundaryPrior hp0 hp2
    have hq_ne (θ : Fin 3) : q θ ≠ 0 :=
      ne_zero_of_toReal_pos (by fin_cases θ <;> simp [q] <;> linarith)
    have hS (θ : Fin 3) : θ ∈ (univ : Finset (Fin 3)) ↔ q θ ≠ 0 := by simp [hq_ne θ]
    have hle1 : (1 : ℝ) ≤ (1 - 2 * p) / (2 * p) := (one_le_div (by positivity)).mpr (by linarith)
    have hp_div : p / (2 * p) = 1 / 2 := by field_simp [hp0.ne']
    have hτ_sum : ∑ θ ∈ (univ : Finset (Fin 3)), min 1 ((q θ).toReal / (2 * p)) =
        (1 : ℕ) + 1 := by
      rw [Fin.sum_univ_three]; simp [q, min_eq_left hle1, hp_div]; norm_num
    have heq := le_antisymm (Rn_le_waterfill q 1 hS (by simp) (by positivity) hτ_sum)
      (waterfill_le_Rn q 1 hS (by positivity) hτ_sum)
    rw [heq, Fin.sum_univ_three]
    simp only [q, toReal_infoBoundaryPrior, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, min_eq_left hle1, hp_div,
      min_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num, Real.logb_self_eq_one (by norm_num)]; simp; ring
  · obtain ⟨t, hB, hvd, _, hpacc, hpec, _⟩ := (fixed_expected_info_boundary.{0, 0} hp0 hp2).1
    exact ⟨t, hB, hvd, hpacc, hpec⟩

/-- For every multiplier `M : ℝ`, there exists `p ∈ (0, 1 / 4]` where every source-first
zero-error protocol on `Fin 3` with `vdepth ≤ 1` uses strictly more than `M` times `2 * p`
calls. -/
theorem prop6_factor_unbounded (M : ℝ) :
    ∃ p : ℝ, ∃ (hp0 : 0 < p) (hp1 : p ≤ 1 / 4),
      let q := infoBoundaryPrior hp0 (by linarith)
      M * (2 * p) < 1 ∧
      ∀ {Z : Type u} [Fintype Z] (t : Proto (Fin 3) (Fin 3) Z),
        t.IsSourceFirst → t.vdepth ≤ 1 → t.pAcc uniqAcc exactVerifier q = 1 →
        M * (2 * p) < t.pEcalls uniqAcc exactVerifier q := by
  let p : ℝ := 1 / (4 * (|M| + 1))
  have hM : 0 < |M| + 1 := by positivity
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [abs_nonneg M]
  have hMp : M * (2 * p) < 1 := by
    rw [show M * (2 * p) = M / (2 * (|M| + 1)) by dsimp [p]; field_simp; ring,
      div_lt_one (by positivity)]; linarith [le_abs_self M, abs_nonneg M]
  exact ⟨p, hp0, hp1, hMp, fun t hsf hv hpacc ↦
    hMp.trans_le ((prop6_unbounded_factor.{u} hp0 hp1).2.2 t hsf hv hpacc)⟩

/-- The multiplicative call ratio `1 / (2 * p)` tends to `+∞` as `p → 0⁺`. -/
theorem prop6_ratio_tendsto :
    Filter.Tendsto (fun p : ℝ ↦ 1 / (2 * p)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have h : Filter.Tendsto (fun p : ℝ ↦ 2 * p) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun p : ℝ ↦ 2 * p) := continuous_const.mul continuous_id
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p hp; exact mul_pos two_pos hp
  exact (tendsto_inv_nhdsGT_zero.comp h).congr fun p ↦ by simp [one_div]

/-- Numerical bound `1 + log₂ 5 < 3.33` from `5^100 < 2^233`. -/
theorem one_add_logb_five_lt : 1 + Real.logb 2 5 < 333 / 100 := by
  have hpow : (5 : ℝ) ^ (100 : ℕ) < (2 : ℝ) ^ (233 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog; norm_num at hlog; rw [Real.logb]
  have hdiv : Real.log 5 / Real.log 2 < 233 / 100 := by
    rw [div_lt_iff₀ log_two_pos]; linarith
  linarith

/-- Designed-source interleaving saving bound at zero error (`< 2` calls). -/
theorem prop6_designed_saving_zero_error {Θ : Type*} [Fintype Θ] [DecidableEq Θ] (q : PMF Θ)
    (hq : ∀ θ : Θ, q θ ≠ 0) (n : ℕ) :
    ∃ (c : Θ → List Bool) (t_sf : FixedProto Θ Θ ℕ Bool),
      t_sf.RespectsBank (bitSourceBank c) [] ∧ t_sf.toProto.IsSourceFirst ∧ t_sf.toProto.NoRand ∧
      t_sf.toProto.vdepth ≤ n ∧ (∀ θ : Θ, t_sf.toProto.acc uniqAcc exactVerifier θ = 1) ∧
      ∀ {Z : Type*} [Fintype Z], Fintype.card Z = 2 → ∀ (t_int : Proto Θ Θ Z),
        (∀ θ ∈ q.support, t_int.haltLe uniqAcc exactVerifier θ n = 1) →
        1 ≤ t_int.pAcc uniqAcc exactVerifier q →
        t_sf.toProto.pEcalls uniqAcc exactVerifier q <
          t_int.pEcalls uniqAcc exactVerifier q + 2 := by
  obtain ⟨θ₀, _⟩ := q.support_nonempty; have _ : Nonempty Θ := ⟨θ₀⟩
  obtain ⟨c, t, hB, hsf, hnr, hvd, _, hacc, _, hlt⟩ := thm4ii_zero_error q hq n
  refine ⟨c, t, hB, hsf, hnr, hvd, hacc, fun hZ t_int has hpacc ↦ ?_⟩
  linarith [thm4i_converse_as hZ uniqAcc (fun θ ↦ ⟨θ, by simp⟩) t_int q n has hpacc]

/-- Designed-source interleaving saving bound at every success level (`< 1 + log₂ 5 < 3.33`). -/
theorem prop6_designed_saving_every_s {Θ : Type*} [Fintype Θ] [DecidableEq Θ] (q : PMF Θ)
    (hq : ∀ θ : Θ, q θ ≠ 0) (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    ∃ (p : Θ → ℝ) (hp : ∀ θ, 0 ≤ p θ ∧ p θ ≤ 1) (c : Θ → List Bool)
      (t_sf : FixedProto Θ Θ (Option ℕ) Bool),
      t_sf.RespectsBank (designedCovBank p hp c) [] ∧ t_sf.toProto.IsSourceFirst ∧
      t_sf.toProto.NoRand ∧ t_sf.toProto.vdepth ≤ n ∧
      s ≤ t_sf.toProto.pAcc uniqAcc exactVerifier q ∧
      ∀ {Z : Type*} [Fintype Z], Fintype.card Z = 2 → ∀ (t_int : Proto Θ Θ Z),
        (∀ θ ∈ q.support, t_int.haltLe uniqAcc exactVerifier θ n = 1) →
        s ≤ t_int.pAcc uniqAcc exactVerifier q →
        t_sf.toProto.pEcalls uniqAcc exactVerifier q <
          t_int.pEcalls uniqAcc exactVerifier q + 1 + Real.logb 2 5 ∧
        t_sf.toProto.pEcalls uniqAcc exactVerifier q <
          t_int.pEcalls uniqAcc exactVerifier q + 333 / 100 := by
  obtain ⟨θ₀, _⟩ := q.support_nonempty; have _ : Nonempty Θ := ⟨θ₀⟩
  obtain ⟨p, hp, c, t, hB, hsf, hnr, hvd, _, hpacc, hlt, h5⟩ := thm4ii_every_s q hq n hs
  refine ⟨p, hp, c, t, hB, hsf, hnr, hvd, hpacc, fun hZ t_int has hacc_int ↦ ?_⟩
  have hconv := thm4i_converse_as hZ uniqAcc (fun θ ↦ ⟨θ, by simp⟩) t_int q n has hacc_int
  have h333 := one_add_logb_five_lt
  exact ⟨by linarith, by linarith⟩

end InterleavingSaves

end Papers.arxiv_2610_12211

end
