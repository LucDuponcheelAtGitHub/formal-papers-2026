module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adcock, Simone Brugiapaglia, Xuemeng
   Wang, "Into the danger zone: stable extrapolation in high-dimensional function and operator
   learning", arXiv:2609.36709, https://arxiv.org/abs/2609.36709. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36709.LegendreL2

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Weighted and Anchored Stechkin Inequalities and Remainder Bounds (`arXiv:2609.36709`)

Formalizes the weighted and anchored Stechkin inequalities used in
`arXiv:2609.36709` (`§A.1`, `§A.2`):

- **Weighted Stechkin's inequality** (`weightedStechkinFinset`,
  `weightedLpwNorm_sub_truncSeq_weightedStechkin_le`, `weightedBestError_le_weightedLpwNorm`, and
  the uniform envelope form `weightedStechkin_envelope_bound`), showing that for $0 < p \le q$ and
  weights $w_{\bm{n}} \ge 1$, a single threshold set $S$ depending only on $(p, \bm{w}, \bm{e}, k)$
  achieves $|S|_{\bm{w}} \le k$ and
  $\|\bm{c} - \bm{c}_S\|_{q, \bm{w}} \le \|\bm{e}\|_{p, \bm{w}} k^{1/q - 1/p}$ uniformly over all
  $\bm{c}$ dominated by $\bm{e}$ and all $q \ge p$.
- **Minimal anchored majorant** (`norm_le_minAnchoredMajorant`, `isAnchoredSeq_minAnchoredMajorant`,
  `minAnchoredMajorant_le_of_isAnchoredSeq`) and **anchored Stechkin inequality**
  (`anchoredStechkinFinset`, `isAnchoredIndexSet_anchoredStechkinFinset`,
  `card_anchoredStechkinFinset_le`, `weightedLpwNorm_sub_truncSeq_anchoredStechkin_le`).
- **Out-of-distribution polynomial and truncation $L^\infty_\mu$ bounds**
  (`bochnerNorm_top_sum_tensorLegPoly_le_sqrt_weightedCard`,
  `bochnerNorm_top_sub_partialLegExpansion_le`).

## Source correspondence

Corresponds to `arXiv_supplement_renamed.tex` (`§A.1`, Lemma
`lem:weighted-stechkin`, Eqs. `def:min_anch`–`def:best_anch`, and `§A.2` remainder estimates).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2609_36709

/-! ### 1. Weighted Stechkin's Inequality (`lem:weighted-stechkin`) -/

section WeightedStechkin

private lemma tsum_rpow_eq_zero_iff_eq_zero {Y : Type*} [NormedAddCommGroup Y]
    {p : ℝ} (_hp : 0 < p) {w : (ℕ →₀ ℕ) → ℝ} (hw : ∀ n, 1 ≤ w n)
    {c : (ℕ →₀ ℕ) → Y} (hc : InWeightedLpw p w c)
    (h0 : (∑' n : ℕ →₀ ℕ, w n ^ (2 - p) * ‖c n‖ ^ p) = 0) :
    ∀ n : ℕ →₀ ℕ, c n = 0 := by
  intro n
  have hnn : ∀ m : ℕ →₀ ℕ, 0 ≤ w m ^ (2 - p) * ‖c m‖ ^ p := fun m ↦
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hw m)) _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hterm0 : w n ^ (2 - p) * ‖c n‖ ^ p = 0 := by
    have hle : w n ^ (2 - p) * ‖c n‖ ^ p ≤
        ∑' m : ℕ →₀ ℕ, w m ^ (2 - p) * ‖c m‖ ^ p :=
      hc.le_tsum n (fun m _ ↦ hnn m)
    linarith [hnn n]
  have hw_pos : 0 < w n ^ (2 - p) := Real.rpow_pos_of_pos (zero_lt_one.trans_le (hw n)) _
  rcases mul_eq_zero.mp hterm0 with h | h
  · exact False.elim (hw_pos.ne' h)
  · by_contra hcn
    have hcn_pos : 0 < ‖c n‖ := norm_pos_iff.mpr hcn
    exact (Real.rpow_pos_of_pos hcn_pos p).ne' h

private lemma weightedStechkinSet_sum_le {Y : Type*} [NormedAddCommGroup Y]
    {p : ℝ} (hp : 0 < p) {w : (ℕ →₀ ℕ) → ℝ} (hw : ∀ n, 1 ≤ w n)
    {c : (ℕ →₀ ℕ) → Y} (hc : InWeightedLpw p w c) {k : ℝ} (hk : 0 < k)
    (F : Finset (ℕ →₀ ℕ))
    (hF : ∀ n ∈ F, weightedLpwNorm p w c * k ^ (-(1 / p)) < ‖c n‖ / w n) :
    weightedCard w F ≤ k := by
  by_cases hzero : (∑' n : ℕ →₀ ℕ, w n ^ (2 - p) * ‖c n‖ ^ p) = 0
  · have hc0 := tsum_rpow_eq_zero_iff_eq_zero hp hw hc hzero
    by_cases hFe : F = ∅
    · subst hFe; simp [hk.le]
    · obtain ⟨n, hnF⟩ := Finset.nonempty_iff_ne_empty.mpr hFe
      have hn := hF n hnF
      rw [weightedLpwNorm_def, hzero, Real.zero_rpow (by positivity), zero_mul, hc0 n,
        norm_zero, zero_div] at hn
      exact False.elim (lt_irrefl 0 hn)
  · have hsum_nn : 0 ≤ ∑' n : ℕ →₀ ℕ, w n ^ (2 - p) * ‖c n‖ ^ p :=
      tsum_nonneg fun n ↦ mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hw n)) _)
        (Real.rpow_nonneg (norm_nonneg _) _)
    have hsum_pos : 0 < ∑' n : ℕ →₀ ℕ, w n ^ (2 - p) * ‖c n‖ ^ p :=
      lt_of_le_of_ne hsum_nn (Ne.symm hzero)
    have hnorm_pos : 0 < weightedLpwNorm p w c := by
      rw [weightedLpwNorm_def]
      exact Real.rpow_pos_of_pos hsum_pos _
    set θ : ℝ := weightedLpwNorm p w c * k ^ (-(1 / p))
    have hθ_pos : 0 < θ := mul_pos hnorm_pos (Real.rpow_pos_of_pos hk _)
    have hterm : ∀ n ∈ F, θ ^ p * w n ^ 2 ≤ w n ^ (2 - p) * ‖c n‖ ^ p := fun n hn ↦ by
      have hw_pos : 0 < w n := zero_lt_one.trans_le (hw n)
      have hlt : θ < ‖c n‖ / w n := hF n hn
      have hpow : θ ^ p ≤ (‖c n‖ / w n) ^ p :=
        Real.rpow_le_rpow hθ_pos.le hlt.le hp.le
      rw [Real.div_rpow (norm_nonneg _) hw_pos.le] at hpow
      have hmul := mul_le_mul_of_nonneg_right hpow (pow_nonneg hw_pos.le 2)
      have hrw : ‖c n‖ ^ p / w n ^ p * w n ^ 2 = w n ^ (2 - p) * ‖c n‖ ^ p := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hw_pos.le,
          show w n ^ 2 = w n ^ (2 : ℝ) by norm_cast]
        calc ‖c n‖ ^ p * w n ^ (-p) * w n ^ (2 : ℝ)
          _ = (w n ^ (2 : ℝ) * w n ^ (-p)) * ‖c n‖ ^ p := by ring
          _ = w n ^ (2 + -p) * ‖c n‖ ^ p := by rw [← Real.rpow_add hw_pos]
          _ = w n ^ (2 - p) * ‖c n‖ ^ p := by ring_nf
      linarith [hmul, hrw]
    have hsum_F : θ ^ p * weightedCard w F ≤ weightedLpwNorm p w c ^ p := by
      rw [weightedCard_def, Finset.mul_sum]
      calc ∑ n ∈ F, θ ^ p * w n ^ 2
        _ ≤ ∑ n ∈ F, w n ^ (2 - p) * ‖c n‖ ^ p := Finset.sum_le_sum hterm
        _ ≤ ∑' n : ℕ →₀ ℕ, w n ^ (2 - p) * ‖c n‖ ^ p :=
            hc.sum_le_tsum F fun n _ ↦
              mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hw n)) _)
                (Real.rpow_nonneg (norm_nonneg _) _)
        _ = weightedLpwNorm p w c ^ p := by
            rw [weightedLpwNorm_def, ← Real.rpow_mul hsum_nn, one_div_mul_cancel hp.ne',
              Real.rpow_one]
    have hθ_pow : θ ^ p = weightedLpwNorm p w c ^ p * k⁻¹ := by
      dsimp only [θ]
      rw [Real.mul_rpow hnorm_pos.le (Real.rpow_nonneg hk.le _),
        ← Real.rpow_mul hk.le, neg_mul, one_div_mul_cancel hp.ne', Real.rpow_neg hk.le,
        Real.rpow_one]
    rw [hθ_pow, mul_assoc, mul_comm k⁻¹ (weightedCard w F), ← mul_assoc] at hsum_F
    have hdiv : weightedCard w F * k⁻¹ ≤ 1 := by
      have hp_pos : 0 < weightedLpwNorm p w c ^ p := Real.rpow_pos_of_pos hnorm_pos p
      exact le_of_mul_le_mul_left (by simpa [mul_assoc] using hsum_F) hp_pos
    exact (mul_inv_le_iff₀ hk).mp hdiv |>.trans_eq (one_mul k)

/-- The weighted Stechkin threshold set $\{ \bm{n} : \|c_{\bm{n}}\| / w_{\bm{n}} >
\|\bm{c}\|_{p,\bm{w}} k^{-1/p} \}$. -/
def weightedStechkinSet {Y : Type*} [NormedAddCommGroup Y] (p : ℝ) (w : (ℕ →₀ ℕ) → ℝ)
    (c : (ℕ →₀ ℕ) → Y) (k : ℝ) : Set (ℕ →₀ ℕ) :=
  {n : ℕ →₀ ℕ | weightedLpwNorm p w c * k ^ (-(1 / p)) < ‖c n‖ / w n}

theorem mem_weightedStechkinSet_iff {Y : Type*} [NormedAddCommGroup Y] {p : ℝ}
    {w : (ℕ →₀ ℕ) → ℝ} {c : (ℕ →₀ ℕ) → Y} {k : ℝ} {n : ℕ →₀ ℕ} :
    n ∈ weightedStechkinSet p w c k ↔
      weightedLpwNorm p w c * k ^ (-(1 / p)) < ‖c n‖ / w n := Iff.rfl

theorem finite_weightedStechkinSet {Y : Type*} [NormedAddCommGroup Y] {p : ℝ} (hp : 0 < p)
    {w : (ℕ →₀ ℕ) → ℝ} (hw : ∀ n, 1 ≤ w n) {c : (ℕ →₀ ℕ) → Y} (hc : InWeightedLpw p w c)
    {k : ℝ} (hk : 0 < k) :
    (weightedStechkinSet p w c k).Finite := by
  by_contra hinf
  have hinf' : (weightedStechkinSet p w c k).Infinite := hinf
  obtain ⟨F, hF_sub, hF_card⟩ := hinf'.exists_subset_card_eq (Nat.floor k + 1)
  have hwc := weightedStechkinSet_sum_le hp hw hc hk F fun n hn ↦ hF_sub hn
  have hcard_le : (F.card : ℝ) ≤ weightedCard w F := card_le_weightedCard hw F
  have hle_floor : k < (Nat.floor k : ℝ) + 1 := Nat.lt_floor_add_one k
  have hcast : ((Nat.floor k + 1 : ℕ) : ℝ) = (Nat.floor k : ℝ) + 1 := by push_cast; rfl
  rw [hF_card, hcast] at hcard_le
  linarith

/-- The finite weighted Stechkin support `weightedStechkinFinset p w c k`. -/
noncomputable def weightedStechkinFinset {Y : Type*} [NormedAddCommGroup Y] (p : ℝ)
    (w : (ℕ →₀ ℕ) → ℝ) (c : (ℕ →₀ ℕ) → Y) (k : ℝ) : Finset (ℕ →₀ ℕ) := by
  classical
  exact if h : (weightedStechkinSet p w c k).Finite then h.toFinset else ∅

theorem mem_weightedStechkinFinset_iff {Y : Type*} [NormedAddCommGroup Y] {p : ℝ} (hp : 0 < p)
    {w : (ℕ →₀ ℕ) → ℝ} (hw : ∀ n, 1 ≤ w n) {c : (ℕ →₀ ℕ) → Y} (hc : InWeightedLpw p w c)
    {k : ℝ} (hk : 0 < k) {n : ℕ →₀ ℕ} :
    n ∈ weightedStechkinFinset p w c k ↔
      weightedLpwNorm p w c * k ^ (-(1 / p)) < ‖c n‖ / w n := by
  classical
  have hfin := finite_weightedStechkinSet hp hw hc hk
  simp [weightedStechkinFinset, hfin, mem_weightedStechkinSet_iff]

theorem weightedStechkinFinset_weightedCard_le {Y : Type*} [NormedAddCommGroup Y]
    {p : ℝ} (hp : 0 < p) {w : (ℕ →₀ ℕ) → ℝ} (hw : ∀ n, 1 ≤ w n)
    {c : (ℕ →₀ ℕ) → Y} (hc : InWeightedLpw p w c) {k : ℝ} (hk : 0 < k) :
    weightedCard w (weightedStechkinFinset p w c k) ≤ k :=
  weightedStechkinSet_sum_le hp hw hc hk _ fun _ hn ↦
    (mem_weightedStechkinFinset_iff hp hw hc hk).mp hn

/-- Continuous embedding $\ell^p_{\bm{w}} \hookrightarrow \ell^q_{\bm{w}}$ for $0 < p \le q$ and
weights $\bm{w} \ge \bm{1}$. -/
theorem inWeightedLpw_of_le {Y : Type*} [NormedAddCommGroup Y] {p q : ℝ} (hp : 0 < p)
    (hpq : p ≤ q) {w : (ℕ →₀ ℕ) → ℝ} (hw : ∀ n, 1 ≤ w n)
    {c : (ℕ →₀ ℕ) → Y} (hc : InWeightedLpw p w c) :
    InWeightedLpw q w c := by
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ →₀ ℕ, ‖c n‖ / w n ≤ M := by
    have h0 : ∀ n : ℕ →₀ ℕ, (‖c n‖ / w n) ^ p ≤ w n ^ (2 - p) * ‖c n‖ ^ p := fun n ↦ by
      have hw_pos : 0 < w n := zero_lt_one.trans_le (hw n)
      rw [Real.div_rpow (norm_nonneg _) hw_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg hw_pos.le, mul_comm (‖c n‖ ^ p)]
      have h1 : 1 ≤ w n ^ (2 : ℝ) := by
        simpa using Real.one_le_rpow (hw n) (by norm_num : (0 : ℝ) ≤ 2)
      calc w n ^ (-p) * ‖c n‖ ^ p
        _ = (1 * w n ^ (-p)) * ‖c n‖ ^ p := by rw [one_mul]
        _ ≤ (w n ^ (2 : ℝ) * w n ^ (-p)) * ‖c n‖ ^ p := by gcongr
        _ = w n ^ (2 - p) * ‖c n‖ ^ p := by rw [← Real.rpow_add hw_pos]; ring_nf
    let T : ℝ := (∑' n : ℕ →₀ ℕ, w n ^ (2 - p) * ‖c n‖ ^ p) ^ (1 / p)
    have hT_nn : 0 ≤ T := Real.rpow_nonneg (tsum_nonneg fun n ↦
      mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hw n)) _)
        (Real.rpow_nonneg (norm_nonneg _) _)) _
    refine ⟨T, hT_nn, fun n ↦ ?_⟩
    have hle_tsum : (‖c n‖ / w n) ^ p ≤ ∑' m : ℕ →₀ ℕ, w m ^ (2 - p) * ‖c m‖ ^ p :=
      (h0 n).trans (hc.le_tsum n fun m _ ↦
        mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hw m)) _)
          (Real.rpow_nonneg (norm_nonneg _) _))
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg (norm_nonneg _)
      (zero_le_one.trans (hw n))) p) hle_tsum (one_div_nonneg.mpr hp.le)
    rw [← Real.rpow_mul (div_nonneg (norm_nonneg _) (zero_le_one.trans (hw n))),
      mul_one_div_cancel hp.ne', Real.rpow_one] at hrpow
    exact hrpow
  obtain ⟨M, hM_nn, hM⟩ := hbdd
  refine (hc.mul_left (M ^ (q - p))).of_nonneg_of_le (fun n ↦
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hw n)) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) fun n ↦ ?_
  have hw_pos : 0 < w n := zero_lt_one.trans_le (hw n)
  have hle_qp : (‖c n‖ / w n) ^ (q - p) ≤ M ^ (q - p) :=
    Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hw_pos.le) (hM n) (sub_nonneg.mpr hpq)
  have heq : w n ^ (2 - q) * ‖c n‖ ^ q =
      (‖c n‖ / w n) ^ (q - p) * (w n ^ (2 - p) * ‖c n‖ ^ p) := by
    by_cases hcn : ‖c n‖ = 0
    · have hq_pos : 0 < q := hp.trans_le hpq
      simp [hcn, hp.ne', hq_pos.ne']
    · have hcn_pos : 0 < ‖c n‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hcn)
      rw [Real.div_rpow hcn_pos.le hw_pos.le, div_eq_mul_inv, ← Real.rpow_neg hw_pos.le]
      calc w n ^ (2 - q) * ‖c n‖ ^ q
        _ = (w n ^ (-(q - p)) * w n ^ (2 - p)) * (‖c n‖ ^ (q - p) * ‖c n‖ ^ p) := by
            rw [← Real.rpow_add hw_pos, ← Real.rpow_add hcn_pos]
            ring_nf
        _ = (‖c n‖ ^ (q - p) * w n ^ (-(q - p))) * (w n ^ (2 - p) * ‖c n‖ ^ p) := by ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right hle_qp
    (mul_nonneg (Real.rpow_nonneg hw_pos.le _) (Real.rpow_nonneg (norm_nonneg _) _))

theorem inWeightedLpw_sub_truncSeq {Y : Type*} [NormedAddCommGroup Y] {q : ℝ} (hq : 0 < q)
    {w : (ℕ →₀ ℕ) → ℝ} (hw : ∀ n, 0 ≤ w n) {c : (ℕ →₀ ℕ) → Y}
    (hc : InWeightedLpw q w c) (S : Finset (ℕ →₀ ℕ)) :
    InWeightedLpw q w (c - truncSeq S c) := by
  refine hc.of_nonneg_of_le (fun n ↦
    mul_nonneg (Real.rpow_nonneg (hw n) _) (Real.rpow_nonneg (norm_nonneg _) _)) fun n ↦ ?_
  rw [sub_truncSeq_apply]
  split_ifs
  · simp only [norm_zero, Real.zero_rpow hq.ne', mul_zero]
    exact mul_nonneg (Real.rpow_nonneg (hw n) _) (Real.rpow_nonneg (norm_nonneg _) _)
  · exact le_rfl

/-- **Envelope weighted Stechkin bound**: if $\|c_{\bm{n}}\| \le e_{\bm{n}}$ pointwise for a
nonnegative envelope $\bm{e} \in \ell^p_{\bm{w}}$, then the threshold set $S$ built solely from
$(p, \bm{w}, \bm{e}, k)$ (hence independent of $\bm{c}$ and $q$) achieves $|S|_{\bm{w}} \le k$ and
$\|\bm{c} - \bm{c}_S\|_{q, \bm{w}} \le \|\bm{e}\|_{p, \bm{w}} k^{1/q - 1/p}$ for every $q \ge p$. -/
theorem weightedStechkin_envelope_bound {Y : Type*} [NormedAddCommGroup Y] {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) {w : (ℕ →₀ ℕ) → ℝ} (hw : ∀ n, 1 ≤ w n)
    {e : (ℕ →₀ ℕ) → ℝ} (he_nn : ∀ n, 0 ≤ e n) (he : InWeightedLpw p w e)
    {k : ℝ} (hk : 0 < k) {c : (ℕ →₀ ℕ) → Y} (hce : ∀ n, ‖c n‖ ≤ e n) :
    let S := weightedStechkinFinset p w e k
    weightedCard w S ≤ k ∧
      InWeightedLpw p w c ∧
      InWeightedLpw q w (c - truncSeq S c) ∧
      weightedLpwNorm q w (c - truncSeq S c) ≤ weightedLpwNorm p w e * k ^ (1 / q - 1 / p) := by
  intro S
  have hq_pos : 0 < q := hp.trans_le hpq
  have hc_p : InWeightedLpw p w c := by
    refine he.of_nonneg_of_le (fun n ↦
      mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hw n)) _)
        (Real.rpow_nonneg (norm_nonneg _) _)) fun n ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (zero_le_one.trans (hw n)) _)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (he_nn n)] using
      Real.rpow_le_rpow (norm_nonneg _) (hce n) hp.le
  have hc_q : InWeightedLpw q w c := inWeightedLpw_of_le hp hpq hw hc_p
  have htrunc_q : InWeightedLpw q w (c - truncSeq S c) :=
    inWeightedLpw_sub_truncSeq hq_pos (fun n ↦ zero_le_one.trans (hw n)) hc_q S
  have hS_wc : weightedCard w S ≤ k := weightedStechkinFinset_weightedCard_le hp hw he hk
  refine ⟨hS_wc, hc_p, htrunc_q, ?_⟩
  set θ : ℝ := weightedLpwNorm p w e * k ^ (-(1 / p))
  have he_norm_nn : 0 ≤ weightedLpwNorm p w e :=
    weightedLpwNorm_nonneg p w e fun n ↦ zero_le_one.trans (hw n)
  have hθ_nn : 0 ≤ θ := mul_nonneg he_norm_nn (Real.rpow_nonneg hk.le _)
  have hterm : ∀ n : ℕ →₀ ℕ,
      w n ^ (2 - q) * ‖(c - truncSeq S c) n‖ ^ q ≤
        θ ^ (q - p) * (w n ^ (2 - p) * ‖e n‖ ^ p) := fun n ↦ by
    have hw_pos : 0 < w n := zero_lt_one.trans_le (hw n)
    rw [sub_truncSeq_apply]
    split_ifs with hnS
    · simp only [norm_zero, Real.zero_rpow hq_pos.ne', mul_zero]
      exact mul_nonneg (Real.rpow_nonneg hθ_nn _)
        (mul_nonneg (Real.rpow_nonneg hw_pos.le _) (Real.rpow_nonneg (norm_nonneg _) _))
    · have hnot : ¬ θ < ‖e n‖ / w n := fun h ↦
        hnS ((mem_weightedStechkinFinset_iff hp hw he hk).mpr h)
      have hle_θ : e n / w n ≤ θ := by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (he_nn n), not_lt] using hnot
      have hce_nn : ‖c n‖ ≤ e n := hce n
      have hratio_le : ‖c n‖ / w n ≤ θ :=
        (div_le_div_of_nonneg_right hce_nn hw_pos.le).trans hle_θ
      have hpow_qp : (‖c n‖ / w n) ^ (q - p) ≤ θ ^ (q - p) :=
        Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hw_pos.le) hratio_le (sub_nonneg.mpr hpq)
      have hcp : ‖c n‖ ^ p ≤ ‖e n‖ ^ p := by
        rw [Real.norm_eq_abs, abs_of_nonneg (he_nn n)]
        exact Real.rpow_le_rpow (norm_nonneg _) hce_nn hp.le
      by_cases hcn0 : ‖c n‖ = 0
      · simp only [hcn0, Real.zero_rpow hq_pos.ne', mul_zero]
        exact mul_nonneg (Real.rpow_nonneg hθ_nn _)
          (mul_nonneg (Real.rpow_nonneg hw_pos.le _) (Real.rpow_nonneg (norm_nonneg _) _))
      · have hcn_pos : 0 < ‖c n‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hcn0)
        have heq_c : w n ^ (2 - q) * ‖c n‖ ^ q =
            (‖c n‖ / w n) ^ (q - p) * (w n ^ (2 - p) * ‖c n‖ ^ p) := by
          rw [Real.div_rpow hcn_pos.le hw_pos.le, div_eq_mul_inv, ← Real.rpow_neg hw_pos.le]
          calc w n ^ (2 - q) * ‖c n‖ ^ q
            _ = (w n ^ (-(q - p)) * w n ^ (2 - p)) * (‖c n‖ ^ (q - p) * ‖c n‖ ^ p) := by
                rw [← Real.rpow_add hw_pos, ← Real.rpow_add hcn_pos]
                ring_nf
            _ = (‖c n‖ ^ (q - p) * w n ^ (-(q - p))) * (w n ^ (2 - p) * ‖c n‖ ^ p) := by ring
        rw [heq_c]
        exact mul_le_mul hpow_qp (mul_le_mul_of_nonneg_left hcp (Real.rpow_nonneg hw_pos.le _))
          (mul_nonneg (Real.rpow_nonneg hw_pos.le _) (Real.rpow_nonneg (norm_nonneg _) _))
          (Real.rpow_nonneg hθ_nn _)
  have hsum_le :
      ∑' n : ℕ →₀ ℕ, w n ^ (2 - q) * ‖(c - truncSeq S c) n‖ ^ q ≤
        θ ^ (q - p) * ∑' n : ℕ →₀ ℕ, w n ^ (2 - p) * ‖e n‖ ^ p := by
    simpa only [tsum_mul_left] using htrunc_q.tsum_le_tsum hterm (he.mul_left _)
  have hrhs_eq :
      θ ^ (q - p) * (∑' n : ℕ →₀ ℕ, w n ^ (2 - p) * ‖e n‖ ^ p) =
        (weightedLpwNorm p w e * k ^ (1 / q - 1 / p)) ^ q := by
    have he_tsum_nn : 0 ≤ ∑' n : ℕ →₀ ℕ, w n ^ (2 - p) * ‖e n‖ ^ p :=
      tsum_nonneg fun n ↦ mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hw n)) _)
        (Real.rpow_nonneg (norm_nonneg _) _)
    have he_pow_p : (∑' n : ℕ →₀ ℕ, w n ^ (2 - p) * ‖e n‖ ^ p) = weightedLpwNorm p w e ^ p := by
      rw [weightedLpwNorm_def, ← Real.rpow_mul he_tsum_nn, one_div_mul_cancel hp.ne',
        Real.rpow_one]
    conv_lhs => rw [he_pow_p]
    have hθ_qp : θ ^ (q - p) =
        weightedLpwNorm p w e ^ (q - p) * k ^ (-(q - p) / p) := by
      dsimp only [θ]
      rw [Real.mul_rpow he_norm_nn (Real.rpow_nonneg hk.le _), ← Real.rpow_mul hk.le]
      ring_nf
    conv_rhs => rw [Real.mul_rpow he_norm_nn (Real.rpow_nonneg hk.le _), ← Real.rpow_mul hk.le]
    rw [hθ_qp]
    by_cases he0 : weightedLpwNorm p w e = 0
    · simp [he0, hp.ne', hq_pos.ne']
    · have he_pos : 0 < weightedLpwNorm p w e := lt_of_le_of_ne he_norm_nn (Ne.symm he0)
      calc (weightedLpwNorm p w e ^ (q - p) * k ^ (-(q - p) / p)) * weightedLpwNorm p w e ^ p
        _ = (weightedLpwNorm p w e ^ (q - p) * weightedLpwNorm p w e ^ p) *
              k ^ (-(q - p) / p) := by ring
        _ = weightedLpwNorm p w e ^ ((q - p) + p) * k ^ (-(q - p) / p) := by
            rw [← Real.rpow_add he_pos]
        _ = weightedLpwNorm p w e ^ q * k ^ ((1 / q - 1 / p) * q) := by
            congr 2
            · ring
            · field_simp [hp.ne', hq_pos.ne']; ring
  rw [weightedLpwNorm_def]
  have hsum_nn : 0 ≤ ∑' n : ℕ →₀ ℕ, w n ^ (2 - q) * ‖(c - truncSeq S c) n‖ ^ q :=
    tsum_nonneg fun n ↦ mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hw n)) _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hrpow := Real.rpow_le_rpow hsum_nn (hsum_le.trans_eq hrhs_eq) (one_div_nonneg.mpr hq_pos.le)
  rwa [← Real.rpow_mul (mul_nonneg he_norm_nn (Real.rpow_nonneg hk.le _)),
    mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hrpow

/-- **Weighted Stechkin's inequality** (`arXiv_supplement_renamed.tex` Lemma
`lem:weighted-stechkin`): for $0 < p \le q$, $k > 0$, weights $w_{\bm{n}} \ge 1$, and
$\bm{c} \in \ell^p_{\bm{w}}(\mathcal{F}; \mathcal{Y})$, the single threshold set
$S = \mathrm{weightedStechkinFinset}\,p\,\bm{w}\,\bm{c}\,k$ (independent of $q$) satisfies
$|S|_{\bm{w}} \le k$ and $\|\bm{c} - \bm{c}_S\|_{q, \bm{w}} \le \|\bm{c}\|_{p, \bm{w}}
k^{1/q - 1/p}$. -/
theorem weightedLpwNorm_sub_truncSeq_weightedStechkin_le {Y : Type*} [NormedAddCommGroup Y]
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {w : (ℕ →₀ ℕ) → ℝ} (hw : ∀ n, 1 ≤ w n)
    {c : (ℕ →₀ ℕ) → Y} (hc : InWeightedLpw p w c) {k : ℝ} (hk : 0 < k) :
    weightedLpwNorm q w (c - truncSeq (weightedStechkinFinset p w c k) c) ≤
      weightedLpwNorm p w c * k ^ (1 / q - 1 / p) := by
  have hS_wc := weightedStechkinFinset_weightedCard_le hp hw hc hk
  set S := weightedStechkinFinset p w c k
  have hq_pos : 0 < q := hp.trans_le hpq
  have hc_q : InWeightedLpw q w c := inWeightedLpw_of_le hp hpq hw hc
  have htrunc_q : InWeightedLpw q w (c - truncSeq S c) :=
    inWeightedLpw_sub_truncSeq hq_pos (fun n ↦ zero_le_one.trans (hw n)) hc_q S
  let e : (ℕ →₀ ℕ) → ℝ := fun n ↦ ‖c n‖
  have he_p : InWeightedLpw p w e := by simpa only [inWeightedLpw_iff, norm_norm, e] using hc
  have he_norm : weightedLpwNorm p w e = weightedLpwNorm p w c := by
    simp [weightedLpwNorm_def, e]
  have hS_eq : weightedStechkinFinset p w e k = S := by
    ext n
    rw [mem_weightedStechkinFinset_iff hp hw he_p hk, mem_weightedStechkinFinset_iff hp hw hc hk,
      he_norm]
    simp [e]
  have hres := (weightedStechkin_envelope_bound hp hpq hw (fun n ↦ norm_nonneg (c n)) he_p hk
    (c := c) (fun _ ↦ le_rfl)).2.2.2
  rwa [hS_eq, he_norm] at hres

/-- Best-error form of **Weighted Stechkin's inequality** (`lem:weighted-stechkin`):
$\sigma_{k, \bm{w}}(\bm{c})_{q, \bm{w}} \le \|\bm{c}\|_{p, \bm{w}} k^{1/q - 1/p}$. -/
theorem weightedBestError_le_weightedLpwNorm {Y : Type*} [NormedAddCommGroup Y]
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {w : (ℕ →₀ ℕ) → ℝ} (hw : ∀ n, 1 ≤ w n)
    {c : (ℕ →₀ ℕ) → Y} (hc : InWeightedLpw p w c) {k : ℝ} (hk : 0 < k) :
    weightedBestError q w c k ≤ weightedLpwNorm p w c * k ^ (1 / q - 1 / p) :=
  (weightedBestError_le_of_mem q w c (fun n ↦ zero_le_one.trans (hw n))
    (weightedStechkinFinset_weightedCard_le hp hw hc hk)).trans
    (weightedLpwNorm_sub_truncSeq_weightedStechkin_le hp hpq hw hc hk)

end WeightedStechkin

/-! ### 2. Minimal Anchored Majorants and Anchored Stechkin Inequality -/

section AnchoredStechkin

private lemma single_one_injective : Function.Injective (fun j : ℕ ↦ Finsupp.single j 1) := by
  intro i j hij
  by_contra hne
  have h1 : (Finsupp.single i (1 : ℕ)) i = (Finsupp.single j (1 : ℕ)) i := congrArg (· i) hij
  simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h1

private lemma le_single_one_cases {m : ℕ →₀ ℕ} {j : ℕ} (hm : m ≤ Finsupp.single j 1) :
    m = 0 ∨ m = Finsupp.single j 1 := by
  have hm_other : ∀ k : ℕ, k ≠ j → m k = 0 := fun k hkj ↦ by
    have hle := hm k
    rw [Finsupp.single_eq_of_ne hkj] at hle
    exact Nat.eq_zero_of_le_zero hle
  have hmj : m j ≤ 1 := by simpa [Finsupp.single_eq_same] using hm j
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmj with hj0 | hj1
  · left
    ext k
    by_cases hkj : k = j
    · subst hkj; simpa using hj0
    · simp [hm_other k hkj]
  · right
    ext k
    by_cases hkj : k = j
    · subst hkj; simpa [Finsupp.single_eq_same] using hj1
    · rw [hm_other k hkj, Finsupp.single_eq_of_ne hkj]

private lemma single_one_ne_zero (j : ℕ) : Finsupp.single j (1 : ℕ) ≠ 0 := by
  intro h
  have h1 : (Finsupp.single j (1 : ℕ)) j = (0 : ℕ →₀ ℕ) j := congrArg (· j) h
  simp at h1

theorem norm_le_minAnchoredMajorant {Y : Type*} [NormedAddCommGroup Y] {c : (ℕ →₀ ℕ) → Y}
    (hbdd : BddAbove (Set.range (fun n ↦ ‖c n‖))) (n : ℕ →₀ ℕ) :
    ‖c n‖ ≤ minAnchoredMajorant c n := by
  classical
  obtain ⟨M, hM⟩ := hbdd
  by_cases h : ∃ j : ℕ, n = Finsupp.single j 1
  · rw [minAnchoredMajorant_of_exists_single h]
    let j₀ := Classical.choose h
    have hj₀ : n = Finsupp.single j₀ 1 := Classical.choose_spec h
    refine le_ciSup_of_le ⟨M, by rintro _ ⟨p, rfl⟩; exact hM ⟨p.1.2, rfl⟩⟩
      ⟨⟨j₀, n⟩, le_rfl, hj₀.ge⟩ le_rfl
  · rw [minAnchoredMajorant_of_not_single h]
    refine le_ciSup_of_le ⟨M, by rintro _ ⟨μ, rfl⟩; exact hM ⟨μ.1, rfl⟩⟩ ⟨n, le_rfl⟩ le_rfl

theorem minAnchoredMajorant_nonneg {Y : Type*} [NormedAddCommGroup Y] {c : (ℕ →₀ ℕ) → Y}
    (hbdd : BddAbove (Set.range (fun n ↦ ‖c n‖))) (n : ℕ →₀ ℕ) :
    0 ≤ minAnchoredMajorant c n :=
  (norm_nonneg (c n)).trans (norm_le_minAnchoredMajorant hbdd n)

theorem isAnchoredSeq_minAnchoredMajorant {Y : Type*} [NormedAddCommGroup Y] {c : (ℕ →₀ ℕ) → Y}
    (hbdd : BddAbove (Set.range (fun n ↦ ‖c n‖))) :
    IsAnchoredSeq (minAnchoredMajorant c) := by
  classical
  obtain ⟨M, hM⟩ := hbdd
  have hne_pair : ∀ k : ℕ,
      Nonempty {p : Σ' i : ℕ, ℕ →₀ ℕ // k ≤ p.1 ∧ Finsupp.single p.1 1 ≤ p.2} := fun k ↦
    ⟨⟨⟨k, Finsupp.single k 1⟩, le_rfl, le_rfl⟩⟩
  have hsingle_eval : ∀ j : ℕ, minAnchoredMajorant c (Finsupp.single j 1) =
      ⨆ p : {p : Σ' i : ℕ, ℕ →₀ ℕ // j ≤ p.1 ∧ Finsupp.single p.1 1 ≤ p.2}, ‖c p.1.2‖ := by
    intro j
    have hex : ∃ k : ℕ, Finsupp.single j 1 = Finsupp.single k 1 := ⟨j, rfl⟩
    have hch : Classical.choose hex = j := single_one_injective (Classical.choose_spec hex).symm
    let _ := hne_pair (Classical.choose hex)
    let _ := hne_pair j
    rw [minAnchoredMajorant_of_exists_single hex]
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun p ↦ ?_
      have hp1 : j ≤ p.1.1 := le_of_eq_of_le hch.symm p.2.1
      exact le_ciSup_of_le ⟨M, by rintro _ ⟨q, rfl⟩; exact hM ⟨q.1.2, rfl⟩⟩ ⟨p.1, hp1, p.2.2⟩ le_rfl
    · refine ciSup_le fun p ↦ ?_
      have hp1 : Classical.choose hex ≤ p.1.1 := le_of_eq_of_le hch p.2.1
      exact le_ciSup_of_le ⟨M, by rintro _ ⟨q, rfl⟩; exact hM ⟨q.1.2, rfl⟩⟩ ⟨p.1, hp1, p.2.2⟩ le_rfl
  refine ⟨?_, ?_⟩
  · intro m n hmn
    by_cases hm_single : ∃ i : ℕ, m = Finsupp.single i 1
    · obtain ⟨i, rfl⟩ := hm_single
      rw [hsingle_eval i]
      by_cases hn_single : ∃ j : ℕ, n = Finsupp.single j 1
      · obtain ⟨j, rfl⟩ := hn_single
        have hij : i = j := by
          rcases le_single_one_cases hmn with h0 | heq
          · exact False.elim (single_one_ne_zero i h0)
          · exact single_one_injective heq
        subst hij
        rw [hsingle_eval i]
      · let _ := hne_pair i
        rw [minAnchoredMajorant_of_not_single hn_single]
        refine ciSup_le fun μ ↦ ?_
        have hle : Finsupp.single i 1 ≤ μ.1 := hmn.trans μ.2
        exact le_ciSup_of_le ⟨M, by rintro _ ⟨q, rfl⟩; exact hM ⟨q.1.2, rfl⟩⟩
          ⟨⟨i, μ.1⟩, le_rfl, hle⟩ le_rfl
    · have hm0_or_not : m = 0 ∨ (m ≠ 0 ∧ ¬ ∃ i : ℕ, m = Finsupp.single i 1) := by
        by_cases hm0 : m = 0
        · exact Or.inl hm0
        · exact Or.inr ⟨hm0, hm_single⟩
      have hm_eq : minAnchoredMajorant c m = ⨆ μ : {μ : ℕ →₀ ℕ // m ≤ μ}, ‖c μ.1‖ :=
        minAnchoredMajorant_of_not_single hm_single
      rw [hm_eq]
      by_cases hn_single : ∃ j : ℕ, n = Finsupp.single j 1
      · obtain ⟨j, rfl⟩ := hn_single
        rcases hm0_or_not with rfl | ⟨hm0, hnot⟩
        · let _ := hne_pair j
          rw [hsingle_eval j]
          refine ciSup_le fun p ↦ ?_
          exact le_ciSup_of_le ⟨M, by rintro _ ⟨μ, rfl⟩; exact hM ⟨μ.1, rfl⟩⟩
            ⟨p.1.2, bot_le⟩ le_rfl
        · rcases le_single_one_cases hmn with h0 | heq
          · exact False.elim (hm0 h0)
          · exact False.elim (hnot ⟨j, heq⟩)
      · have hn_eq : minAnchoredMajorant c n = ⨆ μ : {μ : ℕ →₀ ℕ // n ≤ μ}, ‖c μ.1‖ :=
          minAnchoredMajorant_of_not_single hn_single
        rw [hn_eq]
        refine ciSup_le fun μ ↦ ?_
        exact le_ciSup_of_le ⟨M, by rintro _ ⟨ν, rfl⟩; exact hM ⟨ν.1, rfl⟩⟩
          ⟨μ.1, hmn.trans μ.2⟩ le_rfl
  · intro i j hij
    let _ := hne_pair i
    let _ := hne_pair j
    rw [hsingle_eval i, hsingle_eval j]
    refine ciSup_le fun p ↦ ?_
    exact le_ciSup_of_le ⟨M, by rintro _ ⟨q, rfl⟩; exact hM ⟨q.1.2, rfl⟩⟩
      ⟨p.1, hij.trans p.2.1, p.2.2⟩ le_rfl

theorem minAnchoredMajorant_le_of_isAnchoredSeq {Y : Type*} [NormedAddCommGroup Y]
    {c : (ℕ →₀ ℕ) → Y} {d : (ℕ →₀ ℕ) → ℝ} (hd : IsAnchoredSeq d) (hcd : ∀ n, ‖c n‖ ≤ d n)
    (n : ℕ →₀ ℕ) :
    minAnchoredMajorant c n ≤ d n := by
  classical
  by_cases h : ∃ j : ℕ, n = Finsupp.single j 1
  · rw [minAnchoredMajorant_of_exists_single h]
    let j₀ := Classical.choose h
    have hj₀ : n = Finsupp.single j₀ 1 := Classical.choose_spec h
    have _ : Nonempty {p : Σ' i : ℕ, ℕ →₀ ℕ // j₀ ≤ p.1 ∧ Finsupp.single p.1 1 ≤ p.2} :=
      ⟨⟨⟨j₀, Finsupp.single j₀ 1⟩, le_rfl, le_rfl⟩⟩
    refine ciSup_le fun p ↦ ?_
    calc ‖c p.1.2‖
      _ ≤ d p.1.2 := hcd p.1.2
      _ ≤ d (Finsupp.single p.1.1 1) := hd.1 p.2.2
      _ ≤ d (Finsupp.single j₀ 1) := hd.2 p.2.1
      _ = d n := by rw [hj₀]
  · rw [minAnchoredMajorant_of_not_single h]
    refine ciSup_le fun μ ↦ (hcd μ.1).trans (hd.1 μ.2)

theorem inAnchoredLp_of_isAnchoredSeq {Y : Type*} [NormedAddCommGroup Y] {p : ℝ} (hp : 0 < p)
    {c : (ℕ →₀ ℕ) → Y} {d : (ℕ →₀ ℕ) → ℝ} (_hd_nn : ∀ n, 0 ≤ d n) (hd_anch : IsAnchoredSeq d)
    (hd_sum : Summable (fun n ↦ d n ^ p)) (hcd : ∀ n, ‖c n‖ ≤ d n) :
    InAnchoredLp p c ∧ anchoredLpNorm p c ≤ (∑' n : ℕ →₀ ℕ, d n ^ p) ^ (1 / p) := by
  have hbdd : BddAbove (Set.range (fun n ↦ ‖c n‖)) := by
    refine ⟨d 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hcd n).trans (hd_anch.1 bot_le)
  have hle : ∀ n : ℕ →₀ ℕ, (minAnchoredMajorant c n) ^ p ≤ d n ^ p := fun n ↦
    Real.rpow_le_rpow (minAnchoredMajorant_nonneg hbdd n)
      (minAnchoredMajorant_le_of_isAnchoredSeq hd_anch hcd n) hp.le
  have hsum_c : Summable (fun n ↦ (minAnchoredMajorant c n) ^ p) :=
    hd_sum.of_nonneg_of_le
      (fun n ↦ Real.rpow_nonneg (minAnchoredMajorant_nonneg hbdd n) p) hle
  refine ⟨⟨hbdd, hsum_c⟩, ?_⟩
  rw [anchoredLpNorm_def]
  exact Real.rpow_le_rpow
    (tsum_nonneg fun n ↦ Real.rpow_nonneg (minAnchoredMajorant_nonneg hbdd n) p)
    (hsum_c.tsum_le_tsum hle hd_sum) (one_div_nonneg.mpr hp.le)

/-- The anchored Stechkin threshold set $\{ \bm{n} : d_{\bm{n}} > \|d\|_p s^{-1/p} \}$. -/
noncomputable def anchoredStechkinSet (p : ℝ) (d : (ℕ →₀ ℕ) → ℝ) (s : ℕ) : Set (ℕ →₀ ℕ) :=
  if 0 < s ∧ 0 < (∑' n : ℕ →₀ ℕ, d n ^ p) then
    {n : ℕ →₀ ℕ | (∑' m : ℕ →₀ ℕ, d m ^ p) ^ (1 / p) * (s : ℝ) ^ (-(1 / p)) < d n}
  else ∅

theorem finite_anchoredStechkinSet {p : ℝ} (hp : 0 < p) {d : (ℕ →₀ ℕ) → ℝ}
    (hd_nn : ∀ n, 0 ≤ d n) (hd_sum : Summable (fun n ↦ d n ^ p)) (s : ℕ) :
    (anchoredStechkinSet p d s).Finite := by
  by_cases hcond : 0 < s ∧ 0 < (∑' n : ℕ →₀ ℕ, d n ^ p)
  · have hcond_eq : anchoredStechkinSet p d s =
        {n : ℕ →₀ ℕ | (∑' m : ℕ →₀ ℕ, d m ^ p) ^ (1 / p) * (s : ℝ) ^ (-(1 / p)) < d n} := by
      simp [anchoredStechkinSet, hcond]
    rw [hcond_eq]
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hcond.1
    set D : ℝ := ∑' n : ℕ →₀ ℕ, d n ^ p
    set θ : ℝ := D ^ (1 / p) * (s : ℝ) ^ (-(1 / p))
    have hθ_pos : 0 < θ := mul_pos (Real.rpow_pos_of_pos hcond.2 _) (Real.rpow_pos_of_pos hs_pos _)
    have hθ_pow : θ ^ p = D / (s : ℝ) := by
      dsimp only [θ]
      rw [Real.mul_rpow (Real.rpow_nonneg hcond.2.le _) (Real.rpow_nonneg hs_pos.le _),
        ← Real.rpow_mul hcond.2.le, one_div_mul_cancel hp.ne', Real.rpow_one,
        ← Real.rpow_mul hs_pos.le, neg_mul, one_div_mul_cancel hp.ne', Real.rpow_neg hs_pos.le,
        Real.rpow_one, div_eq_mul_inv]
    by_contra hinf
    have hinf' : {n : ℕ →₀ ℕ | θ < d n}.Infinite := hinf
    obtain ⟨F, hF_sub, hF_card⟩ := hinf'.exists_subset_card_eq (s + 1)
    have hF_sum : (F.card : ℝ) * θ ^ p ≤ D := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      calc ∑ n ∈ F, θ ^ p
        _ ≤ ∑ n ∈ F, d n ^ p := Finset.sum_le_sum fun n hn ↦
            Real.rpow_le_rpow hθ_pos.le (hF_sub hn).le hp.le
        _ ≤ D := hd_sum.sum_le_tsum F fun n _ ↦ Real.rpow_nonneg (hd_nn n) p
    rw [hθ_pow, mul_div_assoc', div_le_iff₀ hs_pos] at hF_sum
    have hs_le : (F.card : ℝ) ≤ s := by
      nlinarith [hcond.2]
    rw [hF_card] at hs_le
    have hnat : s + 1 ≤ s := by exact_mod_cast hs_le
    omega
  · simp [anchoredStechkinSet, hcond]

/-- The finite anchored Stechkin index set `anchoredStechkinFinset p d s`. -/
noncomputable def anchoredStechkinFinset (p : ℝ) (d : (ℕ →₀ ℕ) → ℝ) (s : ℕ) :
    Finset (ℕ →₀ ℕ) := by
  classical
  exact if h : (anchoredStechkinSet p d s).Finite then h.toFinset else ∅

theorem mem_anchoredStechkinFinset_iff {p : ℝ} (hp : 0 < p) {d : (ℕ →₀ ℕ) → ℝ}
    (hd_nn : ∀ n, 0 ≤ d n) (hd_sum : Summable (fun n ↦ d n ^ p)) {s : ℕ} {n : ℕ →₀ ℕ} :
    n ∈ anchoredStechkinFinset p d s ↔ n ∈ anchoredStechkinSet p d s := by
  classical
  have hfin := finite_anchoredStechkinSet hp hd_nn hd_sum s
  simp [anchoredStechkinFinset, hfin]

theorem isAnchoredIndexSet_anchoredStechkinFinset {p : ℝ} (hp : 0 < p) {d : (ℕ →₀ ℕ) → ℝ}
    (hd_nn : ∀ n, 0 ≤ d n) (hd_anch : IsAnchoredSeq d) (hd_sum : Summable (fun n ↦ d n ^ p))
    (s : ℕ) :
    IsAnchoredIndexSet (anchoredStechkinFinset p d s : Set (ℕ →₀ ℕ)) := by
  have hcoe : (anchoredStechkinFinset p d s : Set (ℕ →₀ ℕ)) = anchoredStechkinSet p d s := by
    ext n
    exact mem_anchoredStechkinFinset_iff hp hd_nn hd_sum
  rw [hcoe]
  by_cases hcond : 0 < s ∧ 0 < (∑' n : ℕ →₀ ℕ, d n ^ p)
  · simp only [anchoredStechkinSet, hcond, and_self, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · intro n hn m hmn
      exact lt_of_lt_of_le hn (hd_anch.1 hmn)
    · intro j hj i hij
      exact lt_of_lt_of_le hj (hd_anch.2 hij)
  · simp only [anchoredStechkinSet, hcond, ↓reduceIte]
    exact isAnchoredIndexSet_empty

theorem card_anchoredStechkinFinset_le {p : ℝ} (hp : 0 < p) {d : (ℕ →₀ ℕ) → ℝ}
    (hd_nn : ∀ n, 0 ≤ d n) (hd_sum : Summable (fun n ↦ d n ^ p)) (s : ℕ) :
    (anchoredStechkinFinset p d s).card ≤ s := by
  by_cases hcond : 0 < s ∧ 0 < (∑' n : ℕ →₀ ℕ, d n ^ p)
  · have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hcond.1
    set D : ℝ := ∑' n : ℕ →₀ ℕ, d n ^ p
    set θ : ℝ := D ^ (1 / p) * (s : ℝ) ^ (-(1 / p))
    have hθ_pos : 0 < θ := mul_pos (Real.rpow_pos_of_pos hcond.2 _) (Real.rpow_pos_of_pos hs_pos _)
    have hθ_pow : θ ^ p = D / (s : ℝ) := by
      dsimp only [θ]
      rw [Real.mul_rpow (Real.rpow_nonneg hcond.2.le _) (Real.rpow_nonneg hs_pos.le _),
        ← Real.rpow_mul hcond.2.le, one_div_mul_cancel hp.ne', Real.rpow_one,
        ← Real.rpow_mul hs_pos.le, neg_mul, one_div_mul_cancel hp.ne', Real.rpow_neg hs_pos.le,
        Real.rpow_one, div_eq_mul_inv]
    set S := anchoredStechkinFinset p d s
    have hS_sub : ∀ n ∈ S, θ < d n := fun n hn ↦ by
      have hm := (mem_anchoredStechkinFinset_iff hp hd_nn hd_sum).mp hn
      dsimp only [anchoredStechkinSet] at hm
      split_ifs at hm with hc'
      · exact hm
      · exact False.elim (hc' hcond)
    have hS_sum : (S.card : ℝ) * θ ^ p ≤ D := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      calc ∑ _n ∈ S, θ ^ p
        _ ≤ ∑ n ∈ S, d n ^ p := Finset.sum_le_sum fun n hn ↦
            Real.rpow_le_rpow hθ_pos.le (hS_sub n hn).le hp.le
        _ ≤ D := hd_sum.sum_le_tsum S fun n _ ↦ Real.rpow_nonneg (hd_nn n) p
    rw [hθ_pow, mul_div_assoc', div_le_iff₀ hs_pos] at hS_sum
    have hle_real : (S.card : ℝ) ≤ s := by nlinarith [hcond.2]
    exact_mod_cast hle_real
  · have hS_empty : anchoredStechkinFinset p d s = ∅ := by
      ext n
      rw [mem_anchoredStechkinFinset_iff hp hd_nn hd_sum]
      simp [anchoredStechkinSet, hcond]
    simp [hS_empty]

/-- **Weighted-anchored Stechkin bound** for coefficient bounds of the form
$\|c_{\bm{n}}\| \le w_{\bm{n}}^{1 - 2/p} d_{\bm{n}}$ with $d$ anchored and $d \in \ell^p$:
the single anchored index set $S = \mathrm{anchoredStechkinFinset}\,p\,d\,s$ (independent of
$q$ and $\bm{c}$) satisfies $|S| \le s$ and
$\|\bm{c} - \bm{c}_S\|_{q, \bm{w}} \le \|d\|_p\, s^{1/q - 1/p}$ for all $q \ge p$. -/
theorem weightedLpwNorm_sub_truncSeq_anchoredStechkin_le {Y : Type*} [NormedAddCommGroup Y]
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {w : (ℕ →₀ ℕ) → ℝ} (hw : ∀ n, 1 ≤ w n)
    {d : (ℕ →₀ ℕ) → ℝ} (hd_nn : ∀ n, 0 ≤ d n) (hd_anch : IsAnchoredSeq d)
    (hd_sum : Summable (fun n ↦ d n ^ p)) {c : (ℕ →₀ ℕ) → Y}
    (hc_bd : ∀ n, ‖c n‖ ≤ w n ^ (1 - 2 / p) * d n) {s : ℕ} (hs : 0 < s) :
    let S := anchoredStechkinFinset p d s
    IsAnchoredIndexSet (S : Set (ℕ →₀ ℕ)) ∧
      S.card ≤ s ∧
      InWeightedLpw p w c ∧
      InWeightedLpw q w (c - truncSeq S c) ∧
      weightedLpwNorm q w (c - truncSeq S c) ≤
        (∑' n : ℕ →₀ ℕ, d n ^ p) ^ (1 / p) * (s : ℝ) ^ (1 / q - 1 / p) := by
  intro S
  have hq_pos : 0 < q := hp.trans_le hpq
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hAnch := isAnchoredIndexSet_anchoredStechkinFinset hp hd_nn hd_anch hd_sum s
  have hCard := card_anchoredStechkinFinset_le hp hd_nn hd_sum s
  have hc_p : InWeightedLpw p w c := by
    refine hd_sum.of_nonneg_of_le (fun n ↦
      mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hw n)) _)
        (Real.rpow_nonneg (norm_nonneg _) _)) fun n ↦ ?_
    have hw_pos : 0 < w n := zero_lt_one.trans_le (hw n)
    have hpow : ‖c n‖ ^ p ≤ (w n ^ (1 - 2 / p) * d n) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (hc_bd n) hp.le
    rw [Real.mul_rpow (Real.rpow_nonneg hw_pos.le _) (hd_nn n), ← Real.rpow_mul hw_pos.le] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hw_pos.le (2 - p))
    have hexp : w n ^ (2 - p) * (w n ^ ((1 - 2 / p) * p) * d n ^ p) = d n ^ p := by
      rw [← mul_assoc, ← Real.rpow_add hw_pos]
      have h0 : 2 - p + (1 - 2 / p) * p = 0 := by field_simp [hp.ne']; ring
      rw [h0, Real.rpow_zero, one_mul]
    exact hmul.trans_eq hexp
  have hc_q : InWeightedLpw q w c := inWeightedLpw_of_le hp hpq hw hc_p
  have htrunc_q : InWeightedLpw q w (c - truncSeq S c) :=
    inWeightedLpw_sub_truncSeq hq_pos (fun n ↦ zero_le_one.trans (hw n)) hc_q S
  refine ⟨hAnch, hCard, hc_p, htrunc_q, ?_⟩
  set D : ℝ := ∑' n : ℕ →₀ ℕ, d n ^ p
  have hD_nn : 0 ≤ D := tsum_nonneg fun n ↦ Real.rpow_nonneg (hd_nn n) p
  set θ : ℝ := D ^ (1 / p) * (s : ℝ) ^ (-(1 / p))
  have hθ_nn : 0 ≤ θ := mul_nonneg (Real.rpow_nonneg hD_nn _) (Real.rpow_nonneg hs_pos.le _)
  have hterm : ∀ n : ℕ →₀ ℕ,
      w n ^ (2 - q) * ‖(c - truncSeq S c) n‖ ^ q ≤ θ ^ (q - p) * d n ^ p := fun n ↦ by
    have hw_pos : 0 < w n := zero_lt_one.trans_le (hw n)
    rw [sub_truncSeq_apply]
    split_ifs with hnS
    · simp only [norm_zero, Real.zero_rpow hq_pos.ne', mul_zero]
      exact mul_nonneg (Real.rpow_nonneg hθ_nn _) (Real.rpow_nonneg (hd_nn n) p)
    · have hle_d : w n ^ (2 - q) * ‖c n‖ ^ q ≤ d n ^ q := by
        have hpow : ‖c n‖ ^ q ≤ (w n ^ (1 - 2 / p) * d n) ^ q :=
          Real.rpow_le_rpow (norm_nonneg _) (hc_bd n) hq_pos.le
        rw [Real.mul_rpow (Real.rpow_nonneg hw_pos.le _) (hd_nn n),
          ← Real.rpow_mul hw_pos.le] at hpow
        have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hw_pos.le (2 - q))
        have hw_exp : w n ^ (2 - q) * w n ^ ((1 - 2 / p) * q) ≤ 1 := by
          rw [← Real.rpow_add hw_pos]
          have hexp_le : 2 - q + (1 - 2 / p) * q ≤ 0 := by
            have hdiv : 1 ≤ q / p := (one_le_div hp).mpr hpq
            have heq : 2 - q + (1 - 2 / p) * q = 2 - 2 * (q / p) := by
              field_simp [hp.ne']; ring
            linarith
          exact Real.rpow_le_one_of_one_le_of_nonpos (hw n) hexp_le
        calc w n ^ (2 - q) * ‖c n‖ ^ q
          _ ≤ (w n ^ (2 - q) * w n ^ ((1 - 2 / p) * q)) * d n ^ q := by
              linarith [hmul]
          _ ≤ 1 * d n ^ q :=
              mul_le_mul_of_nonneg_right hw_exp (Real.rpow_nonneg (hd_nn n) q)
          _ = d n ^ q := one_mul _
      have hd_le_θ : d n ≤ θ := by
        by_cases hD0 : D = 0
        · have hd0 : d n = 0 := by
            have hle0 : d n ^ p ≤ 0 := hD0 ▸ hd_sum.le_tsum n fun m _ ↦ Real.rpow_nonneg (hd_nn m) p
            have hpos_eq0 : d n ^ p = 0 := le_antisymm hle0 (Real.rpow_nonneg (hd_nn n) p)
            by_contra hdn0
            have hdp : 0 < d n := lt_of_le_of_ne (hd_nn n) (Ne.symm hdn0)
            exact (Real.rpow_pos_of_pos hdp p).ne' hpos_eq0
          rw [hd0]; exact hθ_nn
        · have hD_pos : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hD0)
          have hnot : n ∉ anchoredStechkinSet p d s := fun hm ↦
            hnS ((mem_anchoredStechkinFinset_iff hp hd_nn hd_sum).mpr hm)
          dsimp only [anchoredStechkinSet] at hnot
          split_ifs at hnot with hc'
          · exact not_lt.mp hnot
          · exact False.elim (hc' ⟨hs, hD_pos⟩)
      have hd_qp : d n ^ q = d n ^ (q - p) * d n ^ p := by
        by_cases hd0 : d n = 0
        · simp [hd0, hq_pos.ne', hp.ne']
        · have hd_pos : 0 < d n := lt_of_le_of_ne (hd_nn n) (Ne.symm hd0)
          rw [← Real.rpow_add hd_pos]
          ring_nf
      calc w n ^ (2 - q) * ‖c n‖ ^ q
        _ ≤ d n ^ q := hle_d
        _ = d n ^ (q - p) * d n ^ p := hd_qp
        _ ≤ θ ^ (q - p) * d n ^ p :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (hd_nn n) hd_le_θ (sub_nonneg.mpr hpq))
              (Real.rpow_nonneg (hd_nn n) p)
  have hsum_le :
      ∑' n : ℕ →₀ ℕ, w n ^ (2 - q) * ‖(c - truncSeq S c) n‖ ^ q ≤ θ ^ (q - p) * D := by
    simpa only [tsum_mul_left] using htrunc_q.tsum_le_tsum hterm (hd_sum.mul_left _)
  have hrhs_eq : θ ^ (q - p) * D = (D ^ (1 / p) * (s : ℝ) ^ (1 / q - 1 / p)) ^ q := by
    by_cases hD0 : D = 0
    · simp [θ, hD0, hp.ne', hq_pos.ne']
    · have hD_pos : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hD0)
      rw [Real.mul_rpow (Real.rpow_nonneg hD_nn _) (Real.rpow_nonneg hs_pos.le _)]
      rw [Real.mul_rpow (Real.rpow_nonneg hD_nn _) (Real.rpow_nonneg hs_pos.le _),
        ← Real.rpow_mul hD_nn, ← Real.rpow_mul hs_pos.le,
        ← Real.rpow_mul hD_nn, ← Real.rpow_mul hs_pos.le]
      calc (D ^ (1 / p * (q - p)) * (s : ℝ) ^ (-(1 / p) * (q - p))) * D
        _ = (D ^ (1 / p * (q - p)) * D ^ (1 : ℝ)) * (s : ℝ) ^ (-(1 / p) * (q - p)) := by
            rw [Real.rpow_one]; ring
        _ = D ^ (1 / p * (q - p) + 1) * (s : ℝ) ^ (-(1 / p) * (q - p)) := by
            rw [← Real.rpow_add hD_pos]
        _ = D ^ (1 / p * q) * (s : ℝ) ^ ((1 / q - 1 / p) * q) := by
            congr 2
            · field_simp [hp.ne']; ring
            · field_simp [hp.ne', hq_pos.ne']; ring
  rw [weightedLpwNorm_def]
  have hsum_nn : 0 ≤ ∑' n : ℕ →₀ ℕ, w n ^ (2 - q) * ‖(c - truncSeq S c) n‖ ^ q :=
    tsum_nonneg fun n ↦ mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hw n)) _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hrpow := Real.rpow_le_rpow hsum_nn (hsum_le.trans_eq hrhs_eq) (one_div_nonneg.mpr hq_pos.le)
  rwa [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hD_nn _) (Real.rpow_nonneg hs_pos.le _)),
    mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hrpow

end AnchoredStechkin

/-! ### 3. Out-of-Distribution $L^\infty_\mu$ Polynomial and Truncation Bounds -/

section OODRemainderBounds

/-- Pointwise hyperrectangle bound for finite sums $\sum_{\bm{n} \in S} d_{\bm{n}}
\Psi_{\bm{n}}(\bm{x})$: $\|P(\bm{x})\| \le \sum_{\bm{n} \in S} w_{\bm{n}} \|d_{\bm{n}}\|
\le \sqrt{|S|_{\bm{w}}} \bigl(\sum_{\bm{n} \in S} \|d_{\bm{n}}\|^2\bigr)^{1/2}$ whenever
$|\Psi_{\bm{n}}(\bm{x})| \le w_{\bm{n}}$. -/
theorem norm_sum_tensorLegPoly_le_sqrt_weightedCard {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {w : (ℕ →₀ ℕ) → ℝ} (S : Finset (ℕ →₀ ℕ)) (d : (ℕ →₀ ℕ) → Y)
    {x : ℕ → ℝ} (hx_bd : ∀ n ∈ S, |tensorLegPoly n x| ≤ w n) :
    ‖∑ n ∈ S, tensorLegPoly n x • d n‖ ≤
      Real.sqrt (weightedCard w S) * Real.sqrt (∑ n ∈ S, ‖d n‖ ^ 2) := by
  have h1 : ‖∑ n ∈ S, tensorLegPoly n x • d n‖ ≤ ∑ n ∈ S, w n * ‖d n‖ := by
    refine (norm_sum_le S _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hx_bd n hn) (norm_nonneg _)
  have hcs : (∑ n ∈ S, w n * ‖d n‖) ^ 2 ≤ (∑ n ∈ S, w n ^ 2) * ∑ n ∈ S, ‖d n‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq S w (fun n ↦ ‖d n‖)
  have hsqrt := Real.le_sqrt_of_sq_le hcs
  rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← weightedCard_def] at hsqrt
  exact h1.trans hsqrt

/-- $L^\infty_\mu$ bound for truncated expansions when pointwise `HasSum` holds on
$D_{\bm{\omega}}$ and $\bm{c} = (c_{\bm{n}}(f))$ satisfies $\sum w_{\bm{n}} \|c_{\bm{n}}(f)\| <
\infty$. -/
theorem bochnerNorm_top_sub_partialLegExpansion_le {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {μ : Measure (ℕ → ℝ)} {ω : ℕ → ℝ} (hω : ∀ i, 1 ≤ ω i)
    (hμ_supp : ∀ᵐ x ∂μ, x ∈ hyperrectBox ω) {f : (ℕ → ℝ) → Y}
    (habs : ∀ x ∈ hyperrectBox ω, ∀ n : ℕ →₀ ℕ, |tensorLegPoly n x| ≤ oodWeight ω n)
    (hsum : ∀ x ∈ hyperrectBox ω, HasSum (fun n : ℕ →₀ ℕ ↦ tensorLegPoly n x • legCoeff f n) (f x))
    (hL1 : InWeightedLpw 1 (oodWeight ω) (legCoeff f)) (S : Finset (ℕ →₀ ℕ)) :
    bochnerNorm μ ⊤ (f - partialLegExpansion f S) ≤
      weightedLpwNorm 1 (oodWeight ω) (legCoeff f - truncSeq S (legCoeff f)) := by
  have hsumm_norm : ∀ x ∈ hyperrectBox ω,
      Summable (fun n : ℕ →₀ ℕ ↦ ‖tensorLegPoly n x • legCoeff f n‖) := fun x hx ↦ by
    have hL1' : Summable (fun n : ℕ →₀ ℕ ↦ oodWeight ω n * ‖legCoeff f n‖) := by
      simpa only [inWeightedLpw_iff, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using hL1
    refine hL1'.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (habs x hx n) (norm_nonneg _)
  have hw_nn : ∀ n, 0 ≤ oodWeight ω n := fun n ↦ zero_le_one.trans (one_le_oodWeight hω n)
  have hnorm_eq : weightedLpwNorm 1 (oodWeight ω) (legCoeff f - truncSeq S (legCoeff f)) =
      ∑' n : ℕ →₀ ℕ, oodWeight ω n * ‖(legCoeff f - truncSeq S (legCoeff f)) n‖ := by
    simp [weightedLpwNorm_def, show (2 : ℝ) - 1 = 1 by norm_num]
  rw [hnorm_eq]
  refine bochnerNorm_top_le_of_ae_bound (tsum_nonneg fun n ↦
      mul_nonneg (hw_nn n) (norm_nonneg _)) ?_
  filter_upwards [hμ_supp] with x hx
  have hsum_all : Summable (fun n : ℕ →₀ ℕ ↦ tensorLegPoly n x • legCoeff f n) :=
    (hsum x hx).summable
  have hsum_tail :
      HasSum (fun n : ℕ →₀ ℕ ↦
          if n ∈ S then (0 : Y) else tensorLegPoly n x • legCoeff f n)
        (f x - partialLegExpansion f S x) := by
    have hfin : HasSum (fun n : ℕ →₀ ℕ ↦
        if n ∈ S then tensorLegPoly n x • legCoeff f n else 0)
        (partialLegExpansion f S x) := by
      rw [partialLegExpansion_def, HasSum]
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨S, fun F hSF ↦ ?_⟩)
      dsimp only
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext n
      simp only [Finset.mem_filter]
      exact ⟨fun hnS ↦ ⟨hSF hnS, hnS⟩, fun h ↦ h.2⟩
    have hsub := (hsum x hx).sub hfin
    refine hsub.congr_fun fun n ↦ ?_
    split_ifs <;> simp
  have htail_norm :
      Summable (fun n : ℕ →₀ ℕ ↦
        ‖if n ∈ S then (0 : Y) else tensorLegPoly n x • legCoeff f n‖) :=
    (hsumm_norm x hx).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      split_ifs <;> simp
  have hnorm_le : ‖f x - partialLegExpansion f S x‖ ≤
      ∑' n : ℕ →₀ ℕ, ‖if n ∈ S then (0 : Y) else tensorLegPoly n x • legCoeff f n‖ := by
    rw [← hsum_tail.tsum_eq]
    exact norm_tsum_le_tsum_norm htail_norm
  have hrhs_sum : Summable
      (fun n : ℕ →₀ ℕ ↦ oodWeight ω n * ‖(legCoeff f - truncSeq S (legCoeff f)) n‖) := by
    have hL1' := inWeightedLpw_sub_truncSeq one_pos hw_nn hL1 S
    simpa only [inWeightedLpw_iff, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using hL1'
  refine hnorm_le.trans (htail_norm.tsum_le_tsum (fun n ↦ ?_) hrhs_sum)
  rw [sub_truncSeq_apply]
  split_ifs
  · simp
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (habs x hx n) (norm_nonneg _)

end OODRemainderBounds

end Papers.arxiv_2609_36709
