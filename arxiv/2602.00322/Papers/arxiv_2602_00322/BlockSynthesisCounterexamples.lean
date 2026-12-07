module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Alejandro Villegas Acuña,
   "Bourgain-Morrey sequence spaces: structural properties, relations to classical $\ell^{p}$
   spaces and duality", arXiv:2602.00322, https://arxiv.org/abs/2602.00322. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00322.BlockSynthesis

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sharp Parameter Boundaries and Counterexamples for Dyadic Synthesis

This module formalizes the counterexamples showing that the unrestricted dyadic synthesis norm
estimate in Lemma 6.5 of `arXiv:2602.00322v2` fails outside the parameter regime $r < q$ and
$1/r + 1/q < 2/p$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_00322.not_exists_const_dyadicSynthesis_of_q_le_r`: failure of uniform
  dyadic synthesis bounds whenever $1 \le p < q \le r < \infty$.
* `Papers.arxiv_2602_00322.not_exists_const_dyadicSynthesis_of_two_div_lt`: failure of uniform
  dyadic synthesis bounds whenever $1 \le p < q < \infty$, $1 \le r < \infty$, and
  $2/p < 1/r + 1/q$ (including $1 < r < p < q$).
* `Papers.arxiv_2602_00322.not_exists_const_dyadicSynthesis_2_3_4`,
  `Papers.arxiv_2602_00322.not_exists_const_dyadicSynthesis_2_3_3`,
  `Papers.arxiv_2602_00322.not_exists_const_dyadicSynthesis_3_4_3halves`: concrete interior
  parameter counterexamples.

## Source correspondence

* Section 6.2 & Appendix (Lemma 6.5): sharpness boundaries
  (`not_exists_const_dyadicSynthesis_of_q_le_r`, `not_exists_const_dyadicSynthesis_of_two_div_lt`).
-/

public noncomputable section

open Filter Function Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2602_00322

/-! ### Section 6: Counterexamples outside the sharp parameter range -/

section Counterexamples

private theorem exists_nat_pow_gt {a : ℝ} (ha : 1 < a) (C : ℝ) : ∃ M : ℕ, C < a ^ M := by
  have ht : Tendsto (fun M : ℕ ↦ a ^ M) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt ha
  obtain ⟨M, hM⟩ := (tendsto_atTop.mp ht (C + 1)).exists
  exact ⟨M, by linarith⟩

private theorem dyadicInterval_subset_of_mem {j d : ℕ} {k l : ℤ}
    (hk : k ∈ dyadicInterval d l) :
    dyadicInterval j k ⊆ dyadicInterval (j + d) l := by
  rw [mem_dyadicInterval] at hk
  intro n hn
  rw [mem_dyadicInterval] at hn ⊢
  have h2j : (0 : ℤ) < (2 : ℤ) ^ j := by positivity
  have hpow : (2 : ℤ) ^ (j + d) = (2 : ℤ) ^ j * (2 : ℤ) ^ d := pow_add 2 j d
  refine ⟨?_, ?_⟩
  · calc (2 : ℤ) ^ (j + d) * l = (2 : ℤ) ^ j * ((2 : ℤ) ^ d * l) := by rw [hpow]; ring
      _ ≤ (2 : ℤ) ^ j * k := Int.mul_le_mul_of_nonneg_left hk.1 h2j.le
      _ ≤ n := hn.1
  · have hk1 : k + 1 ≤ (2 : ℤ) ^ d * (l + 1) := Int.add_one_le_iff.mpr hk.2
    calc n < (2 : ℤ) ^ j * (k + 1) := hn.2
      _ ≤ (2 : ℤ) ^ j * ((2 : ℤ) ^ d * (l + 1)) :=
          Int.mul_le_mul_of_nonneg_left hk1 h2j.le
      _ = (2 : ℤ) ^ (j + d) * (l + 1) := by rw [hpow]; ring

/-- Failure of dyadic synthesis boundedness whenever $1 \le p < q \le r < \infty$. -/
theorem not_exists_const_dyadicSynthesis_of_q_le_r {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hpq : p < q) (hqr : q ≤ r) (hr : r ≠ ∞) :
    ¬ ∃ C : ℝ, ∀ (lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r) (u : ℕ × ℤ → ℤ → ℝ),
      IsUnitDyadicFamily p u →
      ∃ hx : MemBourgainMorrey p q r (dyadicSynthesis p q (⇑lam) u),
        ‖(⟨dyadicSynthesis p q (⇑lam) u, hx⟩ : BourgainMorreySeq p q r)‖ ≤ C * ‖lam‖ := by
  rintro ⟨C, hC⟩
  have hq : q ≠ ∞ := (hqr.trans_lt hr.lt_top).ne
  have hp : p ≠ ∞ := (hpq.trans hq.lt_top).ne
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hq_pos : 0 < q.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le ((Fact.out : 1 ≤ p).trans hpq.le)).ne' hq
  have hr_pos : 0 < r.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  let u : ℕ × ℤ → ℤ → ℝ := fun jk ↦ if jk.1 = 0 then unitSeq jk.2 else 0
  have hu : IsUnitDyadicFamily p u := by
    rw [isUnitDyadicFamily_iff]
    intro ⟨j, k⟩
    by_cases hj : j = 0
    · subst hj
      refine ⟨fun m hm ↦ ?_, ?_⟩
      · have hmk : m ≠ k := by simpa [dyadicInterval_zero] using hm
        simp [u, unitSeq_of_ne hmk]
      · rw [norm_localLpSlice_eq hp]
        simp [u, dyadicInterval_zero, unitSeq_self]
    · refine ⟨fun m _ ↦ by simp [u, hj], ?_⟩
      have hzero : u (j, k) = 0 := by simp [u, hj]
      rw [hzero, localLpSlice_zero, norm_zero]
      exact zero_le_one
  let lam : ℕ → lp (fun _ : ℕ × ℤ ↦ ℝ) r := fun M ↦
    ∑ k ∈ dyadicInterval M 0, lp.single (E := fun _ : ℕ × ℤ ↦ ℝ) r (0, k) (1 : ℝ)
  have hlam_apply : ∀ M j k, lam M (j, k) = if j = 0 ∧ k ∈ dyadicInterval M 0 then 1 else 0 := by
    intro M j k
    change (∑ l ∈ dyadicInterval M 0,
      lp.single (E := fun _ : ℕ × ℤ ↦ ℝ) r (0, l) (1 : ℝ)) (j, k) = _
    rw [lp.coeFn_sum, Finset.sum_apply]
    by_cases hj : j = 0
    · subst hj
      by_cases hk : k ∈ dyadicInterval M 0
      · simp only [hk, and_self, ↓reduceIte]
        rw [Finset.sum_eq_single k]
        · simp [lp.single_apply]
        · intro l _ hlk
          have hne : ((0 : ℕ), k) ≠ (0, l) := fun h ↦ hlk (Prod.mk.inj h).2.symm
          simp [lp.single_apply, hne]
        · intro h; exact absurd hk h
      · simp only [hk, and_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hne : ((0 : ℕ), k) ≠ (0, l) := fun h ↦ hk ((Prod.mk.inj h).2 ▸ hl)
        simp [lp.single_apply, hne]
    · simp only [hj, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hne : (j, k) ≠ (0, l) := fun h ↦ hj (Prod.mk.inj h).1
      simp [lp.single_apply, hne]
  have hlam_norm : ∀ M : ℕ, ‖lam M‖ = ((2 : ℝ) ^ M) ^ (1 / r.toReal) := by
    intro M
    rw [lp.norm_eq_tsum_rpow hr_pos]
    congr 1
    let S : Finset (ℕ × ℤ) := (dyadicInterval M 0).image (fun k ↦ (0, k))
    rw [tsum_eq_sum (s := S) fun jk hjk ↦ ?_]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
      calc ∑ k ∈ dyadicInterval M 0, ‖lam M (0, k)‖ ^ r.toReal
          = ∑ k ∈ dyadicInterval M 0, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            simp [hlam_apply, hk]
        _ = (2 : ℝ) ^ M := by simp [card_dyadicInterval]
    · rcases jk with ⟨j, k⟩
      have hnot : ¬ (j = 0 ∧ k ∈ dyadicInterval M 0) := by
        rintro ⟨rfl, hk⟩
        exact hjk (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
      rw [hlam_apply M j k, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), norm_zero,
        Real.zero_rpow hr_pos.ne']
  have hx_eval : ∀ M n, dyadicSynthesis p q (⇑(lam M)) u n =
      if n ∈ dyadicInterval M 0 then 1 else 0 := by
    intro M n
    rw [dyadicSynthesis_apply, tsum_eq_single ((0 : ℕ), n)]
    · rw [hlam_apply M 0 n, dyadicWeight_zero]
      simp [u, unitSeq_self]
    · rintro ⟨j, k⟩ hne
      by_cases hj : j = 0
      · subst hj
        have hnk : n ≠ k := fun h ↦ hne (Prod.ext rfl h.symm)
        simp [u, unitSeq_of_ne hnk]
      · simp [u, hj]
  rcases hqr.lt_or_eq with hlt | rfl
  · have hqR_lt_rR : q.toReal < r.toReal := (ENNReal.toReal_lt_toReal hq hr).mpr hlt
    have hexp_pos : 0 < 1 / q.toReal - 1 / r.toReal :=
      sub_pos.mpr (one_div_lt_one_div_of_lt hq_pos hqR_lt_rR)
    have hbase : 1 < (2 : ℝ) ^ (1 / q.toReal - 1 / r.toReal) :=
      Real.one_lt_rpow one_lt_two hexp_pos
    obtain ⟨M, hM⟩ := exists_nat_pow_gt hbase C
    obtain ⟨hx, hbound⟩ := hC (lam M) u hu
    let xBM : BourgainMorreySeq p q r := ⟨dyadicSynthesis p q (⇑(lam M)) u, hx⟩
    have hslice_le : ‖dyadicSlice p q (⇑xBM) (M, 0)‖ ≤ ‖xBM‖ := by
      rw [← BourgainMorreySeq.norm_toDyadicLp, ← BourgainMorreySeq.toDyadicLp_apply]
      exact lp.norm_apply_le_norm hr0 (BourgainMorreySeq.toDyadicLp xBM) (M, 0)
    have hslice_eq : ‖dyadicSlice p q (⇑xBM) (M, 0)‖ = ((2 : ℝ) ^ M) ^ (1 / q.toReal) := by
      rw [norm_dyadicSlice_eq hp]
      have hsum : ∑ l ∈ dyadicInterval M 0, |xBM l| ^ p.toReal = (2 : ℝ) ^ M := by
        calc ∑ l ∈ dyadicInterval M 0, |xBM l| ^ p.toReal
            = ∑ l ∈ dyadicInterval M 0, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun l hl ↦ ?_
              change |dyadicSynthesis p q (⇑(lam M)) u l| ^ p.toReal = 1
              rw [hx_eval M l, ite_eq_left_iff.mpr (fun h ↦ absurd hl h), abs_one, Real.one_rpow]
          _ = (2 : ℝ) ^ M := by simp [card_dyadicInterval]
      rw [hsum, dyadicWeight_def, ← Real.rpow_add (by positivity), ENNReal.toReal_inv,
        ENNReal.toReal_inv, one_div, one_div]
      congr 1; ring
    have hineq : ((2 : ℝ) ^ M) ^ (1 / q.toReal) ≤ C * ((2 : ℝ) ^ M) ^ (1 / r.toReal) := by
      rw [← hslice_eq, ← hlam_norm M]
      exact hslice_le.trans hbound
    have hpos_r : 0 < ((2 : ℝ) ^ M) ^ (1 / r.toReal) := by positivity
    have hdiv : ((2 : ℝ) ^ (1 / q.toReal - 1 / r.toReal)) ^ M ≤ C := by
      have h1 : ((2 : ℝ) ^ M) ^ (1 / q.toReal) / ((2 : ℝ) ^ M) ^ (1 / r.toReal) ≤ C :=
        (div_le_iff₀ hpos_r).mpr hineq
      rw [← Real.rpow_sub (by positivity), two_pow_rpow_eq] at h1
      exact h1
    linarith
  · obtain ⟨M, hM⟩ := exists_nat_gt ((max C 0) ^ q.toReal)
    obtain ⟨hx, hbound⟩ := hC (lam M) u hu
    let xBM : BourgainMorreySeq p q q := ⟨dyadicSynthesis p q (⇑(lam M)) u, hx⟩
    have hsum_all : Summable fun jk : ℕ × ℤ ↦ ‖dyadicSlice p q (⇑xBM) jk‖ ^ q.toReal :=
      (memℓp_gen_iff hq_pos).mp ((memBourgainMorrey_def p q q (⇑xBM)).mp hx)
    have hnorm_rpow : ‖xBM‖ ^ q.toReal = ∑' jk : ℕ × ℤ, ‖dyadicSlice p q (⇑xBM) jk‖ ^ q.toReal := by
      rw [← BourgainMorreySeq.norm_toDyadicLp, lp.norm_rpow_eq_tsum hq_pos]
      refine tsum_congr fun jk ↦ ?_
      rw [BourgainMorreySeq.toDyadicLp_apply]
    let F : Finset (ℕ × ℤ) :=
      (Finset.range (M + 1)).biUnion fun j ↦
        (dyadicInterval (M - j) 0).image fun k ↦ (j, k)
    have hF_sum : ∑ jk ∈ F, ‖dyadicSlice p q (⇑xBM) jk‖ ^ q.toReal =
        ((M + 1 : ℕ) : ℝ) * (2 : ℝ) ^ M := by
      rw [Finset.sum_biUnion]
      · calc ∑ j ∈ Finset.range (M + 1),
              ∑ jk ∈ (dyadicInterval (M - j) 0).image (fun k ↦ (j, k)),
                ‖dyadicSlice p q (⇑xBM) jk‖ ^ q.toReal
            = ∑ j ∈ Finset.range (M + 1),
                ∑ k ∈ dyadicInterval (M - j) 0, (2 : ℝ) ^ j := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [norm_dyadicSlice_eq hp]
              have hsub : dyadicInterval j k ⊆ dyadicInterval M 0 := by
                have h := dyadicInterval_subset_of_mem (j := j) hk
                rwa [Nat.add_sub_of_le hjM] at h
              have hinner : ∑ l ∈ dyadicInterval j k, |xBM l| ^ p.toReal = (2 : ℝ) ^ j := by
                calc ∑ l ∈ dyadicInterval j k, |xBM l| ^ p.toReal
                    = ∑ l ∈ dyadicInterval j k, (1 : ℝ) := by
                      refine Finset.sum_congr rfl fun l hl ↦ ?_
                      change |dyadicSynthesis p q (⇑(lam M)) u l| ^ p.toReal = 1
                      rw [hx_eval M l, ite_eq_left_iff.mpr (fun h ↦ absurd (hsub hl) h), abs_one,
                        Real.one_rpow]
                  _ = (2 : ℝ) ^ j := by simp [card_dyadicInterval]
              rw [hinner, dyadicWeight_def, ← Real.rpow_add (by positivity),
                ENNReal.toReal_inv, ENNReal.toReal_inv, one_div]
              have hexp : q.toReal⁻¹ - p.toReal⁻¹ + p.toReal⁻¹ = q.toReal⁻¹ := by ring
              rw [hexp, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hq_pos.ne', Real.rpow_one]
          _ = ∑ j ∈ Finset.range (M + 1), (2 : ℝ) ^ M := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rw [Finset.sum_const, card_dyadicInterval, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
                ← pow_add, Nat.sub_add_cancel hjM]
          _ = ((M + 1 : ℕ) : ℝ) * (2 : ℝ) ^ M := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · intro j₁ _ j₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro jk h1 h2
        obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨k₂, _, h2'⟩ := Finset.mem_image.mp h2
        exact hne (Prod.mk.inj h2').1.symm
    have hlow : ((M + 1 : ℕ) : ℝ) * (2 : ℝ) ^ M ≤ ‖xBM‖ ^ q.toReal := by
      rw [hnorm_rpow, ← hF_sum]
      exact hsum_all.sum_le_tsum F (fun _ _ ↦ by positivity)
    have hup : ‖xBM‖ ^ q.toReal ≤ (max C 0) ^ q.toReal * (2 : ℝ) ^ M := by
      have h1 : ‖xBM‖ ≤ max C 0 * ‖lam M‖ :=
        hbound.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
      calc ‖xBM‖ ^ q.toReal
          ≤ (max C 0 * ‖lam M‖) ^ q.toReal := Real.rpow_le_rpow (norm_nonneg _) h1 hq_pos.le
        _ = (max C 0) ^ q.toReal * ‖lam M‖ ^ q.toReal :=
            Real.mul_rpow (le_max_right C 0) (norm_nonneg _)
        _ = (max C 0) ^ q.toReal * (2 : ℝ) ^ M := by
            rw [hlam_norm M, ← Real.rpow_mul (by positivity), one_div_mul_cancel hq_pos.ne',
              Real.rpow_one]
    have hcomp : ((M + 1 : ℕ) : ℝ) ≤ (max C 0) ^ q.toReal :=
      le_of_mul_le_mul_right (hlow.trans hup) (by positivity : (0 : ℝ) < (2 : ℝ) ^ M)
    push_cast at hcomp
    linarith

/-- Failure of dyadic synthesis boundedness whenever $1 \le p < q < \infty$, $1 \le r < \infty$,
and $2/p < 1/r + 1/q$ (including the interior regime $1 < r < p < q$). -/
theorem not_exists_const_dyadicSynthesis_of_two_div_lt {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hpq : p < q) (hq : q ≠ ∞) (hr : r ≠ ∞)
    (hviol : 2 * p⁻¹.toReal < r⁻¹.toReal + q⁻¹.toReal) :
    ¬ ∃ C : ℝ, ∀ (lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r) (u : ℕ × ℤ → ℤ → ℝ),
      IsUnitDyadicFamily p u →
      ∃ hx : MemBourgainMorrey p q r (dyadicSynthesis p q (⇑lam) u),
        ‖(⟨dyadicSynthesis p q (⇑lam) u, hx⟩ : BourgainMorreySeq p q r)‖ ≤ C * ‖lam‖ := by
  rintro ⟨C, hC⟩
  have hp : p ≠ ∞ := (hpq.trans hq.lt_top).ne
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hr_pos : 0 < r.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr
  have hexp_pos : 0 < r⁻¹.toReal + q⁻¹.toReal - 2 * p⁻¹.toReal := sub_pos.mpr hviol
  have hbase : 1 < (2 : ℝ) ^ (r⁻¹.toReal + q⁻¹.toReal - 2 * p⁻¹.toReal) :=
    Real.one_lt_rpow one_lt_two hexp_pos
  obtain ⟨M, hM⟩ := exists_nat_pow_gt hbase C
  let lam : lp (fun _ : ℕ × ℤ ↦ ℝ) r := lp.single (E := fun _ : ℕ × ℤ ↦ ℝ) r (M, 0) (1 : ℝ)
  have hlam_norm : ‖lam‖ = 1 := by
    rw [lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ r)), norm_one]
  let u : ℕ × ℤ → ℤ → ℝ := fun jk n ↦
    if jk = (M, 0) ∧ n ∈ dyadicInterval M 0 then ((2 : ℝ) ^ M) ^ (-1 / p.toReal) else 0
  have hu : IsUnitDyadicFamily p u := by
    rw [isUnitDyadicFamily_iff]
    intro jk
    by_cases hjk : jk = (M, 0)
    · subst hjk
      refine ⟨fun m hm ↦ by simp only [u, hm, and_false, ↓reduceIte], ?_⟩
      rw [norm_localLpSlice_eq hp]
      have hpos_u : 0 < ((2 : ℝ) ^ M) ^ (-1 / p.toReal) := by positivity
      have hsum : ∑ m ∈ dyadicInterval M 0, |u (M, 0) m| ^ p.toReal = 1 := by
        calc ∑ m ∈ dyadicInterval M 0, |u (M, 0) m| ^ p.toReal
            = ∑ m ∈ dyadicInterval M 0, (((2 : ℝ) ^ M) ^ (-1 / p.toReal)) ^ p.toReal := by
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              simp only [u, hm, and_self, ↓reduceIte, abs_of_pos hpos_u]
          _ = (2 : ℝ) ^ M * ((2 : ℝ) ^ M) ^ (-1 : ℝ) := by
              rw [Finset.sum_const, card_dyadicInterval, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
                ← Real.rpow_mul (by positivity), neg_div, neg_mul, one_div_mul_cancel hp_pos.ne']
          _ = 1 := by
              rw [Real.rpow_neg_one, mul_inv_cancel₀ (by positivity)]
      rw [hsum, Real.one_rpow]
    · refine ⟨fun m _ ↦ by simp [u, hjk], ?_⟩
      have hzero : u jk = 0 := by ext m; simp [u, hjk]
      rw [hzero, localLpSlice_zero, norm_zero]
      exact zero_le_one
  obtain ⟨hx, hbound⟩ := hC lam u hu
  let xBM : BourgainMorreySeq p q r := ⟨dyadicSynthesis p q (⇑lam) u, hx⟩
  have hx_eval : ∀ n : ℤ, xBM n =
      if n ∈ dyadicInterval M 0 then ((2 : ℝ) ^ M) ^ (q⁻¹.toReal - 2 * p⁻¹.toReal) else 0 := by
    intro n
    change dyadicSynthesis p q (⇑lam) u n = _
    rw [dyadicSynthesis_apply, tsum_eq_single ((M : ℕ), (0 : ℤ))]
    · by_cases hn : n ∈ dyadicInterval M 0
      · simp only [hn, ↓reduceIte, lam, lp.single_apply, Pi.single_eq_same, one_mul, u, and_self,
          dyadicWeight_def]
        rw [← Real.rpow_add (by positivity), ENNReal.toReal_inv, ENNReal.toReal_inv,
          neg_div, one_div]
        congr 1; ring
      · simp only [hn, ↓reduceIte, u, and_false, mul_zero]
    · intro jk hne
      simp [lam, lp.single_apply, hne]
  have hpos_val : 0 < ((2 : ℝ) ^ M) ^ (q⁻¹.toReal - 2 * p⁻¹.toReal) := by positivity
  have htoLp_eq : ‖BourgainMorreySeq.toLp xBM‖ =
      ((2 : ℝ) ^ (r⁻¹.toReal + q⁻¹.toReal - 2 * p⁻¹.toReal)) ^ M := by
    rw [lp.norm_eq_tsum_rpow hr_pos]
    have htsum : ∑' n : ℤ, ‖BourgainMorreySeq.toLp xBM n‖ ^ r.toReal =
        ((2 : ℝ) ^ M) ^ (1 + r.toReal * (q⁻¹.toReal - 2 * p⁻¹.toReal)) := by
      rw [tsum_eq_sum (s := dyadicInterval M 0) fun n hn ↦ ?_]
      · calc ∑ n ∈ dyadicInterval M 0, ‖BourgainMorreySeq.toLp xBM n‖ ^ r.toReal
            = ∑ n ∈ dyadicInterval M 0,
                (((2 : ℝ) ^ M) ^ (q⁻¹.toReal - 2 * p⁻¹.toReal)) ^ r.toReal := by
              refine Finset.sum_congr rfl fun n hn ↦ ?_
              rw [BourgainMorreySeq.toLp_apply, hx_eval n]
              simp only [hn, ↓reduceIte, Real.norm_eq_abs, abs_of_pos hpos_val]
          _ = (2 : ℝ) ^ M * ((2 : ℝ) ^ M) ^ ((q⁻¹.toReal - 2 * p⁻¹.toReal) * r.toReal) := by
              rw [Finset.sum_const, card_dyadicInterval, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
                ← Real.rpow_mul (by positivity)]
          _ = ((2 : ℝ) ^ M) ^ (1 : ℝ) *
                ((2 : ℝ) ^ M) ^ ((q⁻¹.toReal - 2 * p⁻¹.toReal) * r.toReal) := by
              rw [Real.rpow_one]
          _ = ((2 : ℝ) ^ M) ^ (1 + r.toReal * (q⁻¹.toReal - 2 * p⁻¹.toReal)) := by
              rw [← Real.rpow_add (by positivity)]
              congr 1; ring
      · rw [BourgainMorreySeq.toLp_apply, hx_eval n, ite_eq_right_iff.mpr (fun h ↦ absurd h hn),
          norm_zero, Real.zero_rpow hr_pos.ne']
    rw [htsum, ← Real.rpow_mul (by positivity), ← two_pow_rpow_eq]
    congr 1
    rw [ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv]
    calc (1 + r.toReal * (q.toReal⁻¹ - 2 * p.toReal⁻¹)) * (1 / r.toReal)
        = 1 * (1 / r.toReal) + (r.toReal * (1 / r.toReal)) * (q.toReal⁻¹ - 2 * p.toReal⁻¹) := by
            ring
      _ = r.toReal⁻¹ + q.toReal⁻¹ - 2 * p.toReal⁻¹ := by
            rw [mul_one_div_cancel hr_pos.ne', one_mul, one_div]; ring
  have hineq : ((2 : ℝ) ^ (r⁻¹.toReal + q⁻¹.toReal - 2 * p⁻¹.toReal)) ^ M ≤ C := by
    calc ((2 : ℝ) ^ (r⁻¹.toReal + q⁻¹.toReal - 2 * p⁻¹.toReal)) ^ M
        = ‖BourgainMorreySeq.toLp xBM‖ := htoLp_eq.symm
      _ ≤ ‖xBM‖ := BourgainMorreySeq.norm_toLp_apply_le xBM
      _ ≤ C * ‖lam‖ := hbound
      _ = C := by rw [hlam_norm, mul_one]
  linarith

/-- Concrete interior-regime counterexample at $(p, q, r) = (2, 3, 4)$, where $q < r$. -/
theorem not_exists_const_dyadicSynthesis_2_3_4 :
    let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    let _ : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
    ¬ ∃ C : ℝ, ∀ (lam : lp (fun _ : ℕ × ℤ ↦ ℝ) 4) (u : ℕ × ℤ → ℤ → ℝ),
      IsUnitDyadicFamily 2 u →
      ∃ hx : MemBourgainMorrey 2 3 4 (dyadicSynthesis 2 3 (⇑lam) u),
        ‖(⟨dyadicSynthesis 2 3 (⇑lam) u, hx⟩ : BourgainMorreySeq 2 3 4)‖ ≤ C * ‖lam‖ := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let _ : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  exact not_exists_const_dyadicSynthesis_of_q_le_r (p := 2) (q := 3) (r := 4)
    (by norm_num) (by norm_num) (by norm_num)

/-- Concrete interior-regime counterexample at $(p, q, r) = (2, 3, 3)$, where $q = r$. -/
theorem not_exists_const_dyadicSynthesis_2_3_3 :
    let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    let _ : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    ¬ ∃ C : ℝ, ∀ (lam : lp (fun _ : ℕ × ℤ ↦ ℝ) 3) (u : ℕ × ℤ → ℤ → ℝ),
      IsUnitDyadicFamily 2 u →
      ∃ hx : MemBourgainMorrey 2 3 3 (dyadicSynthesis 2 3 (⇑lam) u),
        ‖(⟨dyadicSynthesis 2 3 (⇑lam) u, hx⟩ : BourgainMorreySeq 2 3 3)‖ ≤ C * ‖lam‖ := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let _ : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  exact not_exists_const_dyadicSynthesis_of_q_le_r (p := 2) (q := 3) (r := 3)
    (by norm_num) le_rfl (by norm_num)

/-- Concrete interior-regime counterexample at $(p, q, r) = (3, 4, 3/2)$, where
$1 < r < p < q$ and $1/r + 1/q = 11/12 > 2/3 = 2/p$. -/
theorem not_exists_const_dyadicSynthesis_3_4_3halves :
    let _ : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    let _ : Fact ((1 : ℝ≥0∞) ≤ 3 / 2) := ⟨by rw [ENNReal.le_div_iff_mul_le] <;> norm_num⟩
    ¬ ∃ C : ℝ, ∀ (lam : lp (fun _ : ℕ × ℤ ↦ ℝ) (3 / 2)) (u : ℕ × ℤ → ℤ → ℝ),
      IsUnitDyadicFamily 3 u →
      ∃ hx : MemBourgainMorrey 3 4 (3 / 2) (dyadicSynthesis 3 4 (⇑lam) u),
        ‖(⟨dyadicSynthesis 3 4 (⇑lam) u, hx⟩ : BourgainMorreySeq 3 4 (3 / 2))‖ ≤ C * ‖lam‖ := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  let _ : Fact ((1 : ℝ≥0∞) ≤ 3 / 2) := ⟨by rw [ENNReal.le_div_iff_mul_le] <;> norm_num⟩
  have hr_ne_top : (3 : ℝ≥0∞) / 2 ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hviol : 2 * (3 : ℝ≥0∞)⁻¹.toReal < ((3 : ℝ≥0∞) / 2)⁻¹.toReal + (4 : ℝ≥0∞)⁻¹.toReal := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_div]
    norm_num
  exact not_exists_const_dyadicSynthesis_of_two_div_lt (p := 3) (q := 4) (r := 3 / 2)
    (by norm_num) (by norm_num) hr_ne_top hviol

end Counterexamples

end Papers.arxiv_2602_00322
