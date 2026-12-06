module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanyi Liu and Rafael Pass, "One-Way Functions
   and Boundary Hardness of Randomized Time-Bounded Kolmogorov Complexity", lipics-itcs-2026-97,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.97. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_97.Defs
import Papers.lipics_itcs_2026_97.LanguageCompressionCore
import CslibFrontier.Computability.Complexity.Classes.BPP.Amplification
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Language Compression for Sparse `PromiseBPP` Problems (Theorem 2.5)

This module proves Theorem 2.5: every promise problem `P ∈ PromiseBPP encBits` and every `k : ℕ`
admits a `(1 / n^k, n - (k - 3) * Nat.log 2 n)`-language-compression scheme.
-/

public section

namespace Papers.lipics_itcs_2026_97

open Filter Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Probability LC
open scoped BigOperators ENNReal

private theorem prefixDensity_nil_le (P : PromiseProblem (List Bool))
    (V : List Bool × List Bool → Bool) (R n k : ℕ)
    (hsparse : IsSparseAt P (1 / (n : ℝ) ^ k) n)
    (hno : ∀ x : List Bool, x.length = n → x ∈ P.no → accProb V R x ≤ 1 / (4 * (n : ℝ) ^ k)) :
    prefixDensity V R n [] ≤ 3 / (2 * (n : ℝ) ^ k) := by
  classical
  unfold prefixDensity
  simp only [List.length_nil, Nat.sub_zero, List.nil_append]
  have hsplit : ∑ t : BitString n, accProb V R (List.ofFn t) =
      (∑ t ∈ Finset.univ.filter (fun t : BitString n => List.ofFn t ∉ P.no),
        accProb V R (List.ofFn t)) +
      (∑ t ∈ Finset.univ.filter (fun t : BitString n => List.ofFn t ∈ P.no),
        accProb V R (List.ofFn t)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun t : BitString n => List.ofFn t ∈ P.no)]
    rw [add_comm]
  have h1 : ∑ t ∈ Finset.univ.filter (fun t : BitString n => List.ofFn t ∉ P.no),
      accProb V R (List.ofFn t) ≤
      ((Finset.univ.filter (fun t : BitString n => List.ofFn t ∉ P.no)).card : ℝ) := by
    calc ∑ t ∈ _, accProb V R (List.ofFn t)
        ≤ ∑ _t ∈ _, (1 : ℝ) := Finset.sum_le_sum fun t _ => accProb_le_one V R _
      _ = _ := by simp
  have h2 : ∑ t ∈ Finset.univ.filter (fun t : BitString n => List.ofFn t ∈ P.no),
      accProb V R (List.ofFn t) ≤ (2 : ℝ) ^ n * (1 / (4 * (n : ℝ) ^ k)) := by
    calc ∑ t ∈ _, accProb V R (List.ofFn t)
        ≤ ∑ _t ∈ Finset.univ.filter (fun t : BitString n => List.ofFn t ∈ P.no),
            (1 / (4 * (n : ℝ) ^ k)) :=
          Finset.sum_le_sum fun t ht =>
            hno (List.ofFn t) List.length_ofFn (Finset.mem_filter.mp ht).2
      _ = ((Finset.univ.filter (fun t : BitString n => List.ofFn t ∈ P.no)).card : ℝ) *
            (1 / (4 * (n : ℝ) ^ k)) := by simp
      _ ≤ (2 : ℝ) ^ n * (1 / (4 * (n : ℝ) ^ k)) := by
          gcongr
          have hcard : (Finset.univ.filter (fun t : BitString n => List.ofFn t ∈ P.no)).card ≤
              2 ^ n := by
            simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
              Finset.card_filter_le (Finset.univ : Finset (BitString n)) _
          exact_mod_cast hcard
  have hsp :
      (((Finset.univ : Finset (BitString n)).filter fun x => List.ofFn x ∉ P.no).card : ℝ) /
        (2 : ℝ) ^ n ≤ 1 / (n : ℝ) ^ k :=
    (isSparseAt_iff P (1 / (n : ℝ) ^ k) n).mp hsparse
  rw [hsplit, add_div]
  have hdiv1 : (∑ t ∈ Finset.univ.filter (fun t : BitString n => List.ofFn t ∉ P.no),
      accProb V R (List.ofFn t)) / (2 : ℝ) ^ n ≤ 1 / (n : ℝ) ^ k :=
    (div_le_div_of_nonneg_right h1 (by positivity)).trans hsp
  have hdiv2 : (∑ t ∈ Finset.univ.filter (fun t : BitString n => List.ofFn t ∈ P.no),
      accProb V R (List.ofFn t)) / (2 : ℝ) ^ n ≤ 1 / (4 * (n : ℝ) ^ k) := by
    refine (div_le_div_of_nonneg_right h2 (by positivity)).trans ?_
    rw [mul_div_cancel_left₀ _ (by positivity)]
  have hcomb : 1 / (n : ℝ) ^ k + 1 / (4 * (n : ℝ) ^ k) ≤ 3 / (2 * (n : ℝ) ^ k) := by
    rcases eq_or_ne ((n : ℝ) ^ k) 0 with h0 | h0
    · simp [h0]
    · have hp : 0 < (n : ℝ) ^ k := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      field_simp
      linarith
  linarith

private theorem exists_cut_index (V : List Bool × List Bool → Bool) (R n k : ℕ)
    (hk : 4 ≤ k) (hn : 2 ≤ n) (x : List Bool) (hx : x.length = n)
    (hroot : prefixDensity V R n [] ≤ 3 / (2 * (n : ℝ) ^ k))
    (hleaf : (3 : ℝ) / 4 ≤ prefixDensity V R n x) :
    ∃ iStar < n,
      prefixDensity V R n (x.take (iStar + 1)) ≤ 3 / (n : ℝ) ^ k ∧
      ∀ j, iStar + 1 ≤ j → j ≤ n → 3 / (2 * (n : ℝ) ^ k) < prefixDensity V R n (x.take j) := by
  classical
  let Sx : Finset ℕ := (Finset.range n).filter fun i =>
    prefixDensity V R n (x.take i) ≤ 3 / (2 * (n : ℝ) ^ k)
  have h0_mem : 0 ∈ Sx := by
    simp only [Sx, Finset.mem_filter, Finset.mem_range, List.take_zero]
    exact ⟨by omega, hroot⟩
  have hne : Sx.Nonempty := ⟨0, h0_mem⟩
  let iStar := Sx.max' hne
  have hiStar_mem : iStar ∈ Sx := Finset.max'_mem Sx hne
  have hiStar_lt : iStar < n := (Finset.mem_filter.mp hiStar_mem).1 |> Finset.mem_range.mp
  have hiStar_le : prefixDensity V R n (x.take iStar) ≤ 3 / (2 * (n : ℝ) ^ k) :=
    (Finset.mem_filter.mp hiStar_mem).2
  have hstep_le : prefixDensity V R n (x.take (iStar + 1)) ≤ 3 / (n : ℝ) ^ k := by
    have htake_len : (x.take iStar).length < n := by simp [hx]; omega
    have hmart := prefixDensity_martingale V R n htake_len
    have htake_succ : x.take (iStar + 1) = x.take iStar ++ [x[iStar]'(by omega)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
      simp
    rw [htake_succ]
    have hnonneg0 := prefixDensity_nonneg V R n (x.take iStar ++ [false])
    have hnonneg1 := prefixDensity_nonneg V R n (x.take iStar ++ [true])
    have h2 : 2 * (3 / (2 * (n : ℝ) ^ k)) = 3 / (n : ℝ) ^ k := by ring
    cases hb : x[iStar]'(by omega) <;> linarith
  refine ⟨iStar, hiStar_lt, hstep_le, fun j hj1 hj2 => ?_⟩
  by_cases hjn : j = n
  · rw [hjn, List.take_of_length_le (by omega)]
    have hnk : (16 : ℝ) ≤ (n : ℝ) ^ k := by
      have h1 : 2 ^ 4 ≤ n ^ k :=
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk).trans (Nat.pow_le_pow_left hn k)
      exact_mod_cast h1
    have hpos : (0 : ℝ) < (n : ℝ) ^ k := by linarith
    have hlt : 3 / (2 * (n : ℝ) ^ k) < 3 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact hlt.trans_le hleaf
  · have hj_lt : j < n := by omega
    by_contra hle
    push Not at hle
    have hj_mem : j ∈ Sx := by
      simp only [Sx, Finset.mem_filter, Finset.mem_range]
      exact ⟨hj_lt, hle⟩
    have := Finset.le_max' Sx j hj_mem
    omega

private theorem decodeStep_foldl_good (V : List Bool × List Bool → Bool)
    (k n R D S N θ iStar m zLen Z : ℕ) (x coins : List Bool)
    (qs : List ℕ) (bs : List Bool) (ε : ℝ)
    (hx : x.length = n) (hm : m = n - (iStar + 1)) (hiStar : iStar < n)
    (hn : 1 ≤ n) (hD : 2 ≤ D) (hS : 1 ≤ S) (hN : 0 < N)
    (hε_pos : 0 < ε) (hε_def : ε = 1 / (4 * (n : ℝ) ^ k * (D : ℝ) * (S : ℝ)))
    (h2ε : 2 * ε ≤ 1 / (n : ℝ) ^ k)
    (hqs_len : qs.length = m) (hbs_len : bs.length = m)
    (hqs_bd : ∀ q ∈ qs, 1 ≤ q ∧ q ≤ D - 1)
    (hqs_val : ∀ t (ht : t < m),
      qs[t]'(by omega) = min (D - 1) (max 1
        ⌊(prefixDensity V R n (x.take (iStar + 1 + t) ++ [false]) /
          (2 * prefixDensity V R n (x.take (iStar + 1 + t)))) * (D : ℝ) +
          (θ : ℝ) / (S : ℝ)⌋₊))
    (hbs_val : ∀ t (ht : t < m), bs[t]'(by omega) = x[iStar + 1 + t]'(by omega))
    (htail_gt : ∀ j, iStar + 1 ≤ j → j ≤ n →
      3 / (2 * (n : ℝ) ^ k) < prefixDensity V R n (x.take j))
    (hθ_sep : ∀ (t : ℕ), t < m → ∀ (z : ℤ),
      1 / (4 * (S : ℝ)) ≤
        |(prefixDensity V R n (x.take (iStar + 1 + t) ++ [false]) /
          (2 * prefixDensity V R n (x.take (iStar + 1 + t)))) * (D : ℝ) +
          (θ : ℝ) / (S : ℝ) - (z : ℝ)|)
    (hZ_lo : (exactIntervalLoop D qs bs).1 * 2 ^ zLen ≤ Z * D ^ m)
    (hZ_hi : Z * D ^ m <
      ((exactIntervalLoop D qs bs).1 + (exactIntervalLoop D qs bs).2.1) * 2 ^ zLen)
    (hcoins : ∀ (t : ℕ), t < m → ∀ (b : Bool),
      |(countAcceptsForPrefix V n R N coins (x.take (iStar + 1 + t)) b (2 * t + b.toNat) : ℝ) /
        (N : ℝ) - prefixDensity V R n (x.take (iStar + 1 + t) ++ [b])| < ε) :
    let par : DecodeParams :=
      { n := n, R := R, D := D, S := S, N := N, θ := θ,
        pow2Z := 2 ^ zLen, Z := Z, coins := coins }
    ((List.range m).foldl (decodeStep V par) (x.take (iStar + 1), 0, 1, 1)).1 = x := by
  intro par
  set stM := exactIntervalLoop D qs bs
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have hloop : ∀ t (ht : t ≤ m),
      (List.range t).foldl (decodeStep V par) (x.take (iStar + 1), 0, 1, 1) =
        (x.take (iStar + 1 + t), exactIntervalLoop D (qs.take t) (bs.take t)) := by
    intro t ht
    induction t with
    | zero => simp [exactIntervalLoop]
    | succ t ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      set st_t := exactIntervalLoop D (qs.take t) (bs.take t)
      have hmart : prefixDensity V R n (x.take (iStar + 1 + t)) =
          (prefixDensity V R n (x.take (iStar + 1 + t) ++ [false]) +
            prefixDensity V R n (x.take (iStar + 1 + t) ++ [true])) / 2 :=
        prefixDensity_martingale V R n (by simp [hx]; omega)
      have hgt : 3 / (2 * (n : ℝ) ^ k) < prefixDensity V R n (x.take (iStar + 1 + t)) :=
        htail_gt (iStar + 1 + t) (by omega) (by omega)
      have hsum_eq : prefixDensity V R n (x.take (iStar + 1 + t) ++ [false]) +
          prefixDensity V R n (x.take (iStar + 1 + t) ++ [true]) =
          2 * prefixDensity V R n (x.take (iStar + 1 + t)) := by
        linarith only [hmart]
      have hμ_sum : 3 / (n : ℝ) ^ k <
          prefixDensity V R n (x.take (iStar + 1 + t) ++ [false]) +
            prefixDensity V R n (x.take (iStar + 1 + t) ++ [true]) := by
        rw [hsum_eq]
        have htwon : (3 : ℝ) / (n : ℝ) ^ k = 2 * (3 / (2 * (n : ℝ) ^ k)) := by ring
        linarith only [hgt, htwon]
      have hq_exact :
          quantizeCounts D S θ
            (countAcceptsForPrefix V n R N coins (x.take (iStar + 1 + t)) false (2 * t))
            (countAcceptsForPrefix V n R N coins (x.take (iStar + 1 + t)) true (2 * t + 1)) =
            qs[t]'(by omega) := by
        have hqeq := quantizeCounts_eq_exact
          (D := D) (S := S) (θ := θ)
          (c₀ := countAcceptsForPrefix V n R N coins (x.take (iStar + 1 + t)) false (2 * t))
          (c₁ := countAcceptsForPrefix V n R N coins (x.take (iStar + 1 + t)) true (2 * t + 1))
          (N := N)
          (μ₀ := prefixDensity V R n (x.take (iStar + 1 + t) ++ [false]))
          (μ₁ := prefixDensity V R n (x.take (iStar + 1 + t) ++ [true]))
          (ε := ε)
          (by omega) hS hN
          (prefixDensity_nonneg _ _ _ _) (prefixDensity_nonneg _ _ _ _)
          (by linarith only [hμ_sum, show (0 : ℝ) < 3 / (n : ℝ) ^ k by positivity])
          hε_pos
          (by
            have hthird : (1 : ℝ) / (n : ℝ) ^ k = (3 / (n : ℝ) ^ k) / 3 := by ring
            linarith only [h2ε, hμ_sum, hthird])
          (by
            have h1 : ε /
                ((prefixDensity V R n (x.take (iStar + 1 + t) ++ [false]) +
                  prefixDensity V R n (x.take (iStar + 1 + t) ++ [true])) / 2) <
                ε / (3 / (2 * (n : ℝ) ^ k)) := by
              refine div_lt_div_of_pos_left hε_pos (by positivity) ?_
              linarith only [hgt, hmart]
            have h2 : ε / (3 / (2 * (n : ℝ) ^ k)) = 1 / (6 * (D : ℝ) * (S : ℝ)) := by
              rw [hε_def]; field_simp; ring
            have h3 : 1 / (6 * (D : ℝ) * (S : ℝ)) < 1 / (4 * (D : ℝ) * (S : ℝ)) :=
              one_div_lt_one_div_of_lt (by positivity) (by nlinarith only [hDR, hSR])
            linarith only [h1, h2, h3])
          (by simpa only [Bool.toNat_false, add_zero] using hcoins t (by omega) false)
          (by simpa only [Bool.toNat_true] using hcoins t (by omega) true)
          (by rw [hsum_eq]; exact hθ_sep t (by omega))
        rw [hqeq, hsum_eq, hqs_val t (by omega)]
      have hpow_st : st_t.2.2 = D ^ t := by
        have ht_le : t ≤ m := by omega
        have h := exactIntervalLoop_invariant D (qs.take t) (bs.take t)
          (fun q hq => hqs_bd q (List.mem_of_mem_take hq)) hD
        rw [List.length_take, List.length_take, hqs_len, hbs_len,
          Nat.min_eq_left ht_le, min_self] at h
        exact h.2
      have hzip_split : qs.zip bs =
          ((qs.take t).zip (bs.take t) ++ [(qs[t]'(by omega), bs[t]'(by omega))]) ++
            (qs.drop (t + 1)).zip (bs.drop (t + 1)) := by
        have h1 : qs = qs.take (t + 1) ++ qs.drop (t + 1) := (List.take_append_drop _ _).symm
        have h2 : bs = bs.take (t + 1) ++ bs.drop (t + 1) := (List.take_append_drop _ _).symm
        have hlen_t1 : (qs.take (t + 1)).length = (bs.take (t + 1)).length := by
          simp [hqs_len, hbs_len]
        conv_lhs => rw [h1, h2]
        rw [List.zip_append hlen_t1]
        congr 1
        rw [List.take_add_one, List.take_add_one,
          List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
        simp only [Option.toList_some]
        rw [List.zip_append (by simp [hqs_len, hbs_len])]
        rfl
      have hmono := exactIntervalLoop_monotone D
        ((qs.take t).zip (bs.take t) ++ [(qs[t]'(by omega), bs[t]'(by omega))])
        ((qs.drop (t + 1)).zip (bs.drop (t + 1))) 0 1 1
        (fun p hp => by
          have := hqs_bd p.1 (List.mem_of_mem_drop (List.of_mem_zip hp).1)
          omega)
      rw [← hzip_split] at hmono
      have hrem_len : ((qs.drop (t + 1)).zip (bs.drop (t + 1))).length = m - (t + 1) := by
        simp [List.length_zip, hqs_len, hbs_len]
      rw [hrem_len] at hmono
      set st_next :=
        intervalStep D st_t.1 st_t.2.1 st_t.2.2 (qs[t]'(by omega)) (bs[t]'(by omega))
      have hst_next_eq : (((qs.take t).zip (bs.take t) ++
          [(qs[t]'(by omega), bs[t]'(by omega))]).foldl
          (fun st p => intervalStep D st.1 st.2.1 st.2.2 p.1 p.2) (0, 1, 1)) = st_next := by
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        rfl
      rw [hst_next_eq] at hmono
      have hD_split : D ^ m = D ^ (t + 1) * D ^ (m - (t + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' ht]
      have hDrem_pos : 0 < D ^ (m - (t + 1)) := pow_pos (by omega) _
      have hcmp :
          decide (Z * (st_t.2.2 * D) <
            (st_t.1 * D + st_t.2.1 * qs[t]'(by omega)) * 2 ^ zLen) = !(bs[t]'(by omega)) := by
        rw [hpow_st, ← pow_succ]
        cases hb : bs[t]'(by omega)
        · simp only [Bool.not_false, decide_eq_true_eq]
          have hst_up : st_next.1 + st_next.2.1 = st_t.1 * D + st_t.2.1 * qs[t]'(by omega) := by
            simp [st_next, intervalStep, hb]
          have hmul : Z * D ^ (t + 1) * D ^ (m - (t + 1)) <
              (st_t.1 * D + st_t.2.1 * qs[t]'(by omega)) * 2 ^ zLen * D ^ (m - (t + 1)) := by
            calc Z * D ^ (t + 1) * D ^ (m - (t + 1))
                = Z * D ^ m := by rw [Nat.mul_assoc, ← hD_split]
              _ < (stM.1 + stM.2.1) * 2 ^ zLen := hZ_hi
              _ ≤ ((st_next.1 + st_next.2.1) * D ^ (m - (t + 1))) * 2 ^ zLen :=
                  Nat.mul_le_mul_right _ hmono.2
              _ = (st_t.1 * D + st_t.2.1 * qs[t]'(by omega)) * 2 ^ zLen *
                    D ^ (m - (t + 1)) := by
                  rw [hst_up]; ring
          exact Nat.lt_of_mul_lt_mul_right hmul
        · simp only [Bool.not_true, decide_eq_false_iff_not, not_lt]
          have hst_lo : st_next.1 = st_t.1 * D + st_t.2.1 * qs[t]'(by omega) := by
            simp [st_next, intervalStep, hb]
          have hmul :
              (st_t.1 * D + st_t.2.1 * qs[t]'(by omega)) * 2 ^ zLen * D ^ (m - (t + 1)) ≤
                Z * D ^ (t + 1) * D ^ (m - (t + 1)) := by
            calc (st_t.1 * D + st_t.2.1 * qs[t]'(by omega)) * 2 ^ zLen * D ^ (m - (t + 1))
                = (st_next.1 * D ^ (m - (t + 1))) * 2 ^ zLen := by rw [hst_lo]; ring
              _ ≤ stM.1 * 2 ^ zLen := Nat.mul_le_mul_right _ hmono.1
              _ ≤ Z * D ^ m := hZ_lo
              _ = Z * D ^ (t + 1) * D ^ (m - (t + 1)) := by rw [Nat.mul_assoc, ← hD_split]
          exact Nat.le_of_mul_le_mul_right hmul hDrem_pos
      have hnext_loop : exactIntervalLoop D (qs.take (t + 1)) (bs.take (t + 1)) = st_next := by
        unfold exactIntervalLoop
        rw [List.take_add_one, List.take_add_one,
          List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
        simp only [Option.toList_some]
        rw [List.zip_append (by simp [hqs_len, hbs_len])]
        exact hst_next_eq
      have hpref_next : x.take (iStar + 1 + (t + 1)) =
          x.take (iStar + 1 + t) ++ [bs[t]'(by omega)] := by
        rw [hbs_val t (by omega), ← Nat.add_assoc, List.take_add_one,
          List.getElem?_eq_getElem (by omega)]
        simp
      unfold decodeStep
      dsimp only [par]
      rw [hq_exact, hcmp, hnext_loop, hpref_next]
      cases hb : bs[t]'(by omega) <;> simp [st_next, intervalStep, hb]
  rw [hloop m le_rfl, hm, show iStar + 1 + (n - (iStar + 1)) = n by omega,
    List.take_of_length_le (by omega)]

/-- **Theorem 2.5** (Liu, ITCS 2026): Every promise problem `P ∈ PromiseBPP encBits` and every
`k : ℕ` admits a `(fun n => 1 / (n : ℝ) ^ k, fun n => n - (k - 3) * Nat.log 2 n)`-language
compression scheme. -/
theorem theorem_2_5 {P : PromiseProblem (List Bool)} (hP : P ∈ PromiseBPP encBits) (k : ℕ) :
    AdmitsLanguageCompression P (fun n => 1 / (n : ℝ) ^ k)
      (fun n => n - (k - 3) * Nat.log 2 n) := by
  by_cases hk : k ≤ 3
  · have hsub : k - 3 = 0 := by omega
    let idDec : List Bool → ProbComp (List Bool) := fun y => pure y
    have hid_ppt : IsPPTOn encBits encBits idDec :=
      (ComputableInPolyTime.id' (encIn := encBits)).isPPTOn
    refine ⟨idDec, hid_ppt, Eventually.of_forall fun n _ x hx _ => ?_⟩
    refine ⟨x, by simp [hx, hsub], ?_⟩
    simp only [idDec, ProbComp.eval_pure, PMF.pure_apply_self, ENNReal.toReal_one]
    norm_num
  · have hk4 : 4 ≤ k := by omega
    let qErr : Polynomial ℕ := Polynomial.C k * Polynomial.X + Polynomial.C 2
    obtain ⟨r, V, hV, herr⟩ :=
      (mem_PromiseBPP_iff_forall_solvesWithErrorExponent.mp hP) qErr
    refine ⟨compressorDecompressor k r V, isPPTOn_compressorDecompressor k r hV, ?_⟩
    have hevt_log : ∀ᶠ n : ℕ in atTop, 2 * (k - 3) * Nat.log 2 n ≤ n := by
      let C := 2 * (k - 3) + 1
      have h1 : ∀ᶠ n : ℕ in atTop, Nat.log 2 n ≤ n / C := by
        refine (eventually_ge_atTop (16 * C ^ 2 + 16)).mono fun n hn => ?_
        have hC_pos : 0 < C := by omega
        set t := n / C + 1
        have ht_ge : 4 * C ≤ t := by
          have h16 : 4 * C * C ≤ n := by nlinarith
          have := (Nat.le_div_iff_mul_le hC_pos).mpr h16
          omega
        have hpow_sq : t ^ 2 < 2 ^ t := by
          have hgen : ∀ m, 5 ≤ m → m ^ 2 < 2 ^ m := by
            intro m hm
            induction m with
            | zero => omega
            | succ m ih =>
              by_cases hm5 : m = 4
              · subst hm5; decide
              · have hih := ih (by omega)
                have h2m : m + 1 ≤ m ^ 2 := by nlinarith
                have h2m2 : 2 * m + 1 ≤ m ^ 2 := by nlinarith
                calc (m + 1) ^ 2
                    = m ^ 2 + (2 * m + 1) := by ring
                  _ ≤ m ^ 2 + m ^ 2 := Nat.add_le_add_left h2m2 _
                  _ < 2 ^ m + 2 ^ m := by omega
                  _ = 2 ^ (m + 1) := by rw [pow_succ]; ring
          exact hgen t (by omega)
        have hCt : n < C * t := by
          have hrem : n < C * (n / C + 1) := by
            have hmod : n % C < C := Nat.mod_lt n hC_pos
            have hdiv := Nat.div_add_mod n C
            nlinarith
          exact hrem
        have hlt : n < 2 ^ t := by
          have hC_le_t : C ≤ t := by omega
          have h1 : C * t ≤ t ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right t hC_le_t
          omega
        have hlog_lt := Nat.log_lt_of_lt_pow (by omega : n ≠ 0) hlt
        omega
      refine h1.mono fun n hn => ?_
      have hmul := Nat.mul_div_le n C
      have hle : 2 * (k - 3) ≤ C := by omega
      calc 2 * (k - 3) * Nat.log 2 n
          ≤ C * Nat.log 2 n := Nat.mul_le_mul_right _ hle
        _ ≤ C * (n / C) := Nat.mul_le_mul_left _ hn
        _ ≤ n := hmul
    filter_upwards [eventually_ge_atTop 512, hevt_log] with n hn512 hlog_half hsparse x hx hxyes
    set g := Nat.log 2 n
    set ℓ := n - (k - 3) * g
    have hg_ge : 9 ≤ g := by
      have : 2 ^ 9 ≤ n := by omega
      exact Nat.le_log_of_pow_le (by decide) this
    have hpow_g_le : 2 ^ g ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hn_lt_pow : n < 2 ^ (g + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hℓ_ge : n / 2 ≤ ℓ := by
      have hdiv2 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
      have hk_g : 2 * ((k - 3) * g) ≤ n := by nlinarith only [hlog_half]
      omega
    have hℓ_le : ℓ ≤ n := Nat.sub_le _ _
    have hℓ_pos : 0 < ℓ := by omega
    -- Step 2: Acceptance probability bounds on YES and NO strings of length `n`.
    have hacc_yes : (3 : ℝ) / 4 ≤ accProb V (r.eval n) x := by
      have h1 := errorExponentAt_true_iff.mp ((herr x).1 hxyes)
      have hq : qErr.eval (encBits x).length = k * n + 2 := by simp [qErr, hx]
      rw [hq, encBits_apply, hx] at h1
      have h4 : 4 ≤ 2 ^ (k * n + 2) := by
        have : 2 ^ 2 ≤ 2 ^ (k * n + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this
      have hle_cnt : acceptCount V x (r.eval n) ≤ 2 ^ (r.eval n) := by
        simpa [acceptCount, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
          Finset.card_filter_le (Finset.univ : Finset (Fin (r.eval n) → Bool)) _
      have h4' : 4 * (2 ^ (r.eval n) - acceptCount V x (r.eval n)) ≤ 2 ^ (r.eval n) :=
        (Nat.mul_le_mul_right _ h4).trans h1
      have hcast : (4 : ℝ) * ((2 : ℝ) ^ (r.eval n) - (acceptCount V x (r.eval n) : ℝ)) ≤
          (2 : ℝ) ^ (r.eval n) := by
        have hnat : ((4 * (2 ^ r.eval n - acceptCount V x (r.eval n)) : ℕ) : ℝ) ≤
            ((2 ^ r.eval n : ℕ) : ℝ) := by exact_mod_cast h4'
        rw [Nat.cast_mul, Nat.cast_sub hle_cnt] at hnat
        simpa using hnat
      unfold accProb
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hacc_no : ∀ z : List Bool, z.length = n → z ∈ P.no →
        accProb V (r.eval n) z ≤ 1 / (4 * (n : ℝ) ^ k) := by
      intro z hz hzno
      have h1 := errorExponentAt_false_iff.mp ((herr z).2 hzno)
      have hq : qErr.eval (encBits z).length = k * n + 2 := by simp [qErr, hz]
      rw [hq, encBits_apply, hz] at h1
      have hpow_kn : 4 * n ^ k ≤ 2 ^ (k * n + 2) := by
        have hlt : n ≤ 2 ^ n := Nat.le_of_lt (Nat.lt_two_pow_self)
        have hpk : n ^ k ≤ (2 ^ n) ^ k := Nat.pow_le_pow_left hlt k
        rw [← pow_mul, Nat.mul_comm n k] at hpk
        rw [pow_add]
        have : 2 ^ 2 = 4 := rfl
        omega
      have h2 : (4 * n ^ k) * acceptCount V z (r.eval n) ≤ 2 ^ (r.eval n) :=
        (Nat.mul_le_mul_right _ hpow_kn).trans h1
      have hcast : (4 * (n : ℝ) ^ k) * (acceptCount V z (r.eval n) : ℝ) ≤
          (2 : ℝ) ^ (r.eval n) := by exact_mod_cast h2
      unfold accProb
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    -- Step 3: Cut index `iStar < n` and suffix length `m`.
    have hroot : prefixDensity V (r.eval n) n [] ≤ 3 / (2 * (n : ℝ) ^ k) :=
      prefixDensity_nil_le P V (r.eval n) n k hsparse hacc_no
    have hleaf : (3 : ℝ) / 4 ≤ prefixDensity V (r.eval n) n x := by
      rw [prefixDensity_leaf V (r.eval n) n hx]
      exact hacc_yes
    obtain ⟨iStar, hiStar_lt, huStar_le, htail_gt⟩ :=
      exists_cut_index V (r.eval n) n k hk4 (by omega) x hx hroot hleaf
    set uStar := x.take (iStar + 1)
    set m := n - (iStar + 1)
    set D := paramD k n
    set S := paramS n
    set N := paramN k n
    have hD_ge : 2 ≤ D := by
      unfold D paramD
      have : 1 ≤ n ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
      omega
    have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
    have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show 0 < S by simp [S, paramS])
    -- Step 4: Exact conditional probabilities `pCond` along suffix `j < m`, and good shift `θ`.
    let pref (j : ℕ) : List Bool := x.take (iStar + 1 + j)
    let pCond (j : Fin m) : ℝ :=
      prefixDensity V (r.eval n) n (pref j.1 ++ [false]) /
        (2 * prefixDensity V (r.eval n) n (pref j.1))
    obtain ⟨θ, hθ_lt, hθ_sep⟩ :=
      exists_good_shift m S (by simp [S, paramS]; omega) (fun j => pCond j * (D : ℝ))
    have hθ_lt_pow : θ < 2 ^ (g + 1) := by
      have : S ≤ 2 ^ (g + 1) := by simp [S, paramS]; omega
      omega
    -- Step 5: Exact quantized thresholds `qs` and suffix bits `bs`, and width lower bound.
    let qs : List ℕ := (List.finRange m).map fun j =>
      min (D - 1) (max 1 ⌊pCond j * (D : ℝ) + (θ : ℝ) / (S : ℝ)⌋₊)
    let bs : List Bool := (List.finRange m).map fun j => x[iStar + 1 + j.1]'(by omega)
    have hqs_len : qs.length = m := by simp [qs]
    have hbs_len : bs.length = m := by simp [bs]
    have hqs_bd : ∀ q ∈ qs, 1 ≤ q ∧ q ≤ D - 1 := by
      intro q hq
      simp only [qs, List.mem_map, List.mem_finRange, true_and] at hq
      obtain ⟨j, rfl⟩ := hq
      omega
    have hinv := exactIntervalLoop_invariant D qs bs hqs_bd hD_ge
    rw [hqs_len, hbs_len, min_self] at hinv
    set stM := exactIntervalLoop D qs bs
    have hwidth_ge : (n : ℝ) ^ k / (8 * (2 : ℝ) ^ m) ≤ (stM.2.1 : ℝ) / (D : ℝ) ^ m := by
      have hstep_ratio : ∀ j : Fin m,
          (1 - 1 / (2 * (n : ℝ))) *
            (prefixDensity V (r.eval n) n (pref (j.1 + 1)) /
              (2 * prefixDensity V (r.eval n) n (pref j.1))) ≤
            (if bs[j.1]'(by omega) then
              ((D - qs[j.1]'(by omega) : ℕ) : ℝ) / (D : ℝ)
            else (qs[j.1]'(by omega) : ℝ) / (D : ℝ)) := by
        intro j
        have hj_pref_pos : 3 / (2 * (n : ℝ) ^ k) < prefixDensity V (r.eval n) n (pref j.1) :=
          htail_gt (iStar + 1 + j.1) (by omega) (by omega)
        have hj_next_pos : 3 / (2 * (n : ℝ) ^ k) < prefixDensity V (r.eval n) n (pref (j.1 + 1)) :=
          htail_gt (iStar + 1 + j.1 + 1) (by omega) (by omega)
        have hj_pref_le : prefixDensity V (r.eval n) n (pref j.1) ≤ 1 :=
          prefixDensity_le_one V (r.eval n) n _
        have hpref_len : (pref j.1).length < n := by simp [pref, hx]; omega
        have hmart := prefixDensity_martingale V (r.eval n) n hpref_len
        have hden_pos : 0 < 2 * prefixDensity V (r.eval n) n (pref j.1) := by
          linarith [show (0 : ℝ) < 3 / (2 * (n : ℝ) ^ k) by positivity]
        have hp0 : 0 ≤ pCond j :=
          div_nonneg (prefixDensity_nonneg _ _ _ _) hden_pos.le
        have hp1 : pCond j ≤ 1 := by
          unfold pCond
          rw [div_le_one hden_pos]
          linarith [prefixDensity_nonneg V (r.eval n) n (pref j.1 ++ [true])]
        have htake_succ : pref (j.1 + 1) = pref j.1 ++ [x[iStar + 1 + j.1]'(by omega)] := by
          simp only [pref, ← Nat.add_assoc]
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
          simp
        have hpb_eq : (if x[iStar + 1 + j.1]'(by omega) then 1 - pCond j else pCond j) =
            prefixDensity V (r.eval n) n (pref (j.1 + 1)) /
              (2 * prefixDensity V (r.eval n) n (pref j.1)) := by
          rw [htake_succ]
          cases hb : x[iStar + 1 + j.1]'(by omega)
          · simp [pCond]
          · simp only [↓reduceIte, pCond]
            have hne0 : prefixDensity V (r.eval n) n (pref j.1) ≠ 0 := by linarith
            field_simp [hden_pos.ne', hne0]
            linarith only [hmart]
        have hpb_gt : 3 / (4 * (n : ℝ) ^ k) <
            prefixDensity V (r.eval n) n (pref (j.1 + 1)) /
              (2 * prefixDensity V (r.eval n) n (pref j.1)) := by
          rw [div_lt_div_iff₀ (by positivity) hden_pos]
          have h1 : 3 * (2 * prefixDensity V (r.eval n) n (pref j.1)) ≤ 6 := by linarith
          have h2 : 6 < 4 * (n : ℝ) ^ k * prefixDensity V (r.eval n) n (pref (j.1 + 1)) := by
            have hmul := mul_lt_mul_of_pos_left hj_next_pos
              (show (0 : ℝ) < 4 * (n : ℝ) ^ k by positivity)
            have hlhs : 4 * (n : ℝ) ^ k * (3 / (2 * (n : ℝ) ^ k)) = 6 := by field_simp; ring
            linarith
          linarith
        have hwf := widthFactor_ge (D := D) (S := S) (θ := θ)
          (p := pCond j) (b := x[iStar + 1 + j.1]'(by omega)) hD_ge hθ_lt hp0 hp1
        have h1D : 1 / (D : ℝ) ≤ (1 / (2 * (n : ℝ))) *
            (prefixDensity V (r.eval n) n (pref (j.1 + 1)) /
              (2 * prefixDensity V (r.eval n) n (pref j.1))) := by
          have hD_gt : (n : ℝ) ^ (k + 2) < (D : ℝ) := by
            unfold D paramD; push_cast; linarith
          have hinvD : 1 / (D : ℝ) < 1 / (n : ℝ) ^ (k + 2) :=
            one_div_lt_one_div_of_lt (by positivity) hD_gt
          have hmid : 1 / (n : ℝ) ^ (k + 2) ≤ (1 / (2 * (n : ℝ))) * (3 / (4 * (n : ℝ) ^ k)) := by
            rw [pow_add, pow_two, div_mul_div_comm, one_mul,
              div_le_div_iff₀ (by positivity) (by positivity)]
            have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
            have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := by positivity
            have h1 : 8 * (n : ℝ) ≤ 3 * ((n : ℝ) * (n : ℝ)) := by nlinarith only [hnR]
            nlinarith only [h1, hnk_pos]
          have hright : (1 / (2 * (n : ℝ))) * (3 / (4 * (n : ℝ) ^ k)) ≤
              (1 / (2 * (n : ℝ))) *
                (prefixDensity V (r.eval n) n (pref (j.1 + 1)) /
                  (2 * prefixDensity V (r.eval n) n (pref j.1))) :=
            mul_le_mul_of_nonneg_left hpb_gt.le (by positivity)
          linarith only [hinvD, hmid, hright]
        have hqs_j : qs[j.1]'(by omega) =
            min (D - 1) (max 1 ⌊pCond j * (D : ℝ) + (θ : ℝ) / (S : ℝ)⌋₊) := by simp [qs]
        have hbs_j : bs[j.1]'(by omega) = x[iStar + 1 + j.1]'(by omega) := by simp [bs]
        rw [hqs_j, hbs_j]
        dsimp only at hwf
        rw [hpb_eq] at hwf
        have hfactor : (1 - 1 / (2 * (n : ℝ))) *
            (prefixDensity V (r.eval n) n (pref (j.1 + 1)) /
              (2 * prefixDensity V (r.eval n) n (pref j.1))) =
            prefixDensity V (r.eval n) n (pref (j.1 + 1)) /
              (2 * prefixDensity V (r.eval n) n (pref j.1)) -
            (1 / (2 * (n : ℝ))) *
              (prefixDensity V (r.eval n) n (pref (j.1 + 1)) /
                (2 * prefixDensity V (r.eval n) n (pref j.1))) := by ring
        linarith only [h1D, hwf, hfactor]
      have hprod_lhs : (∏ j : Fin m, (1 - 1 / (2 * (n : ℝ))) *
          (prefixDensity V (r.eval n) n (pref (j.1 + 1)) /
            (2 * prefixDensity V (r.eval n) n (pref j.1)))) ≤
          (∏ j : Fin m, if bs[j.1]'(by omega) then
            ((D - qs[j.1]'(by omega) : ℕ) : ℝ) / (D : ℝ)
          else (qs[j.1]'(by omega) : ℝ) / (D : ℝ)) := by
        have hnonneg : ∀ j : Fin m, 0 ≤ (1 - 1 / (2 * (n : ℝ))) *
            (prefixDensity V (r.eval n) n (pref (j.1 + 1)) /
              (2 * prefixDensity V (r.eval n) n (pref j.1))) := fun j => by
          have h1 : 0 ≤ 1 - 1 / (2 * (n : ℝ)) := by
            have : (1 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (show 1 ≤ 2 * n by omega)
            have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) this
            linarith only [this]
          have h2 : 0 ≤ prefixDensity V (r.eval n) n (pref (j.1 + 1)) /
              (2 * prefixDensity V (r.eval n) n (pref j.1)) :=
            div_nonneg (prefixDensity_nonneg _ _ _ _)
              (by linarith only [prefixDensity_nonneg V (r.eval n) n (pref j.1)])
          exact mul_nonneg h1 h2
        have hgen : ∀ (s : Finset (Fin m)),
            (∏ j ∈ s, (1 - 1 / (2 * (n : ℝ))) *
              (prefixDensity V (r.eval n) n (pref (j.1 + 1)) /
                (2 * prefixDensity V (r.eval n) n (pref j.1)))) ≤
            (∏ j ∈ s, if bs[j.1]'(by omega) then
              ((D - qs[j.1]'(by omega) : ℕ) : ℝ) / (D : ℝ)
            else (qs[j.1]'(by omega) : ℝ) / (D : ℝ)) := by
          intro s
          induction s using Finset.induction with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hstep_ratio a) ih (Finset.prod_nonneg fun j _ => hnonneg j)
              ((hnonneg a).trans (hstep_ratio a))
        exact hgen Finset.univ
      have hrhs_eq : (∏ j : Fin m, if bs[j.1]'(by omega) then
            ((D - qs[j.1]'(by omega) : ℕ) : ℝ) / (D : ℝ)
          else (qs[j.1]'(by omega) : ℝ) / (D : ℝ)) = (stM.2.1 : ℝ) / (D : ℝ) ^ m := by
        have h1 : (∏ j : Fin m, if bs[j.1]'(by omega) then
              ((D - qs[j.1]'(by omega) : ℕ) : ℝ) / (D : ℝ)
            else (qs[j.1]'(by omega) : ℝ) / (D : ℝ)) =
            (∏ j : Fin m, (if bs[j.1]'(by omega) then
              ((D - qs[j.1]'(by omega) : ℕ) : ℝ)
            else (qs[j.1]'(by omega) : ℝ))) / (D : ℝ) ^ m := by
          have hcongr : (∏ j : Fin m, if bs[j.1]'(by omega) then
                ((D - qs[j.1]'(by omega) : ℕ) : ℝ) / (D : ℝ)
              else (qs[j.1]'(by omega) : ℝ) / (D : ℝ)) =
              ∏ j : Fin m, (if bs[j.1]'(by omega) then
                ((D - qs[j.1]'(by omega) : ℕ) : ℝ)
              else (qs[j.1]'(by omega) : ℝ)) / (D : ℝ) :=
            Finset.prod_congr rfl fun j _ => by cases bs[j.1]'(by omega) <;> rfl
          rw [hcongr, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
        rw [h1]
        congr 1
        rw [exactIntervalLoop_width_prod]
        have hlist_eq : ((qs.zip bs).map fun p =>
            if p.2 then ((D - p.1 : ℕ) : ℝ) else (p.1 : ℝ)) =
            (List.finRange m).map fun j =>
              if bs[j.1]'(by omega) then ((D - qs[j.1]'(by omega) : ℕ) : ℝ)
              else (qs[j.1]'(by omega) : ℝ) := by
          apply List.ext_getElem
          · simp [hqs_len, hbs_len]
          · intro i h1 h2
            simp [qs, bs]
        rw [hlist_eq, ← Fin.prod_univ_def]
      have htele : ∏ j : Fin m,
          (prefixDensity V (r.eval n) n (pref (j.1 + 1)) /
            (2 * prefixDensity V (r.eval n) n (pref j.1))) =
          (prefixDensity V (r.eval n) n (pref m) / prefixDensity V (r.eval n) n (pref 0)) /
            (2 : ℝ) ^ m := by
        have hgen : ∀ t ≤ m,
            (∏ j : Fin t, (prefixDensity V (r.eval n) n (pref (j.1 + 1)) /
              (2 * prefixDensity V (r.eval n) n (pref j.1)))) =
            (prefixDensity V (r.eval n) n (pref t) / prefixDensity V (r.eval n) n (pref 0)) /
              (2 : ℝ) ^ t := by
          intro t ht
          induction t with
          | zero =>
            have h0pos : 0 < prefixDensity V (r.eval n) n (pref 0) :=
              lt_trans (by positivity) (htail_gt (iStar + 1) (by omega) (by omega))
            simp [div_self h0pos.ne']
          | succ t ih =>
            rw [Fin.prod_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [ih (by omega), pow_succ]
            have htpos : 0 < prefixDensity V (r.eval n) n (pref t) :=
              lt_trans (by positivity) (htail_gt (iStar + 1 + t) (by omega) (by omega))
            have h0pos : 0 < prefixDensity V (r.eval n) n (pref 0) :=
              lt_trans (by positivity) (htail_gt (iStar + 1) (by omega) (by omega))
            have hhtne : prefixDensity V (r.eval n) n (pref t) ≠ 0 := htpos.ne'
            have hh0ne : prefixDensity V (r.eval n) n (pref 0) ≠ 0 := h0pos.ne'
            field_simp [hhtne, hh0ne]
        exact hgen m le_rfl
      have hbern : (1 : ℝ) / 2 ≤ (1 - 1 / (2 * (n : ℝ))) ^ m := by
        have hbase : 1 - (m : ℝ) * (1 / (2 * (n : ℝ))) ≤ (1 - 1 / (2 * (n : ℝ))) ^ m := by
          have hge : (-2 : ℝ) ≤ -(1 / (2 * (n : ℝ))) := by
            have : (1 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (show 1 ≤ 2 * n by omega)
            have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) this
            linarith
          have h1 := one_add_mul_le_pow hge m
          rw [show (1 + -(1 / (2 * (n : ℝ)))) = 1 - 1 / (2 * (n : ℝ)) by ring] at h1
          linarith only [h1]
        have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
        have hmn : (m : ℝ) * (1 / (2 * (n : ℝ))) ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith only [hm_le]
        linarith only [hbase, hmn]
      have hlhs_eq : (∏ j : Fin m, (1 - 1 / (2 * (n : ℝ))) *
          (prefixDensity V (r.eval n) n (pref (j.1 + 1)) /
            (2 * prefixDensity V (r.eval n) n (pref j.1)))) =
          (1 - 1 / (2 * (n : ℝ))) ^ m *
            ((prefixDensity V (r.eval n) n x / prefixDensity V (r.eval n) n uStar) /
              (2 : ℝ) ^ m) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, htele]
        have hm_eq : pref m = x := by
          simp only [pref, m]
          rw [show iStar + 1 + (n - (iStar + 1)) = n by omega, List.take_of_length_le (by omega)]
        have h0_eq : pref 0 = uStar := by simp [pref, uStar]
        rw [hm_eq, h0_eq]
      have hratio : (n : ℝ) ^ k / 4 ≤
          prefixDensity V (r.eval n) n x / prefixDensity V (r.eval n) n uStar := by
        have hu_pos : 0 < prefixDensity V (r.eval n) n uStar :=
          lt_trans (by positivity) (htail_gt (iStar + 1) (by omega) (by omega))
        rw [div_le_div_iff₀ (by positivity) hu_pos]
        have : (n : ℝ) ^ k * prefixDensity V (r.eval n) n uStar ≤ 3 := by
          calc (n : ℝ) ^ k * prefixDensity V (r.eval n) n uStar
              ≤ (n : ℝ) ^ k * (3 / (n : ℝ) ^ k) :=
                mul_le_mul_of_nonneg_left huStar_le (by positivity)
            _ = 3 := by field_simp
        linarith
      rw [hlhs_eq, hrhs_eq] at hprod_lhs
      have hcomb : (n : ℝ) ^ k / (8 * (2 : ℝ) ^ m) ≤
          (1 - 1 / (2 * (n : ℝ))) ^ m *
            ((prefixDensity V (r.eval n) n x / prefixDensity V (r.eval n) n uStar) /
              (2 : ℝ) ^ m) := by
        have h1 : (n : ℝ) ^ k / (4 * (2 : ℝ) ^ m) ≤
            (prefixDensity V (r.eval n) n x / prefixDensity V (r.eval n) n uStar) /
              (2 : ℝ) ^ m := by
          rw [← div_div]
          exact div_le_div_of_nonneg_right hratio (by positivity)
        have h2 : (1 : ℝ) / 2 * ((n : ℝ) ^ k / (4 * (2 : ℝ) ^ m)) ≤
            (1 - 1 / (2 * (n : ℝ))) ^ m *
              ((prefixDensity V (r.eval n) n x / prefixDensity V (r.eval n) n uStar) /
                (2 : ℝ) ^ m) :=
          mul_le_mul hbern h1 (by positivity) (by linarith)
        have heq : (1 : ℝ) / 2 * ((n : ℝ) ^ k / (4 * (2 : ℝ) ^ m)) =
            (n : ℝ) ^ k / (8 * (2 : ℝ) ^ m) := by ring
        linarith
      exact hcomb.trans hprod_lhs
    -- Step 6: Show `zLen = m + 4 - k * g` satisfies `2 / 2^{zLen} ≤ stM.2.1 / D^m` and find `Z`.
    have hm_ge : k * g ≤ m + 3 := by
      have hle1 : (stM.2.1 : ℝ) / (D : ℝ) ^ m ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : stM.2.1 ≤ D ^ m := by
          have := hinv.1; rw [hinv.2] at this; omega
        exact_mod_cast this
      have h8 : (n : ℝ) ^ k ≤ 8 * (2 : ℝ) ^ m := by
        have := hwidth_ge.trans hle1
        rwa [div_le_one (by positivity)] at this
      have hpow_kg : (2 : ℝ) ^ (k * g) ≤ (n : ℝ) ^ k := by
        have hnat : 2 ^ (k * g) ≤ n ^ k := by
          rw [Nat.mul_comm, pow_mul]
          exact Nat.pow_le_pow_left hpow_g_le k
        exact_mod_cast hnat
      have hnat2 : 2 ^ (k * g) ≤ 2 ^ (m + 3) := by
        have : ((2 ^ (k * g) : ℕ) : ℝ) ≤ ((2 ^ (m + 3) : ℕ) : ℝ) := by
          push_cast; rw [pow_add]; norm_num; linarith
        exact_mod_cast this
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hnat2
    set zLen := m + 4 - k * g
    have hzLen_eq : zLen + k * g = m + 4 := by omega
    have hwidth_two : (2 : ℝ) ≤ ((stM.2.1 : ℝ) / (D : ℝ) ^ m) * (2 : ℝ) ^ zLen := by
      have hpow_kg : (2 : ℝ) ^ (k * g) ≤ (n : ℝ) ^ k := by
        have hnat : 2 ^ (k * g) ≤ n ^ k := by
          rw [Nat.mul_comm, pow_mul]
          exact Nat.pow_le_pow_left hpow_g_le k
        exact_mod_cast hnat
      have h2 : (2 : ℝ) = (2 : ℝ) ^ (k * g) / (8 * (2 : ℝ) ^ m) * (2 : ℝ) ^ zLen := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add, Nat.add_comm 3 m,
          div_mul_eq_mul_div, ← pow_add, Nat.add_comm (k * g) zLen, hzLen_eq]
        rw [show m + 4 = (m + 3) + 1 by omega, pow_succ]
        field_simp
      calc (2 : ℝ)
          = (2 : ℝ) ^ (k * g) / (8 * (2 : ℝ) ^ m) * (2 : ℝ) ^ zLen := h2
        _ ≤ (n : ℝ) ^ k / (8 * (2 : ℝ) ^ m) * (2 : ℝ) ^ zLen := by gcongr
        _ ≤ ((stM.2.1 : ℝ) / (D : ℝ) ^ m) * (2 : ℝ) ^ zLen := by gcongr
    set Z : ℕ := Nat.ceil (((stM.1 : ℝ) / (D : ℝ) ^ m) * (2 : ℝ) ^ zLen)
    have hZ_lo : stM.1 * 2 ^ zLen ≤ Z * D ^ m := by
      have h1 : ((stM.1 : ℝ) / (D : ℝ) ^ m) * (2 : ℝ) ^ zLen ≤ (Z : ℝ) := Nat.le_ceil _
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
      exact_mod_cast h1
    have hZ_hi : Z * D ^ m < (stM.1 + stM.2.1) * 2 ^ zLen := by
      have hceil_lt : (Z : ℝ) < ((stM.1 : ℝ) / (D : ℝ) ^ m) * (2 : ℝ) ^ zLen + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : (Z : ℝ) < ((stM.1 : ℝ) / (D : ℝ) ^ m) * (2 : ℝ) ^ zLen +
          ((stM.2.1 : ℝ) / (D : ℝ) ^ m) * (2 : ℝ) ^ zLen := by linarith
      have h3 : (Z : ℝ) * (D : ℝ) ^ m < ((stM.1 : ℝ) + (stM.2.1 : ℝ)) * (2 : ℝ) ^ zLen := by
        have hpos : (0 : ℝ) < (D : ℝ) ^ m := by positivity
        have hmul := mul_lt_mul_of_pos_right h2 hpos
        have hrhs : (((stM.1 : ℝ) / (D : ℝ) ^ m) * (2 : ℝ) ^ zLen +
            ((stM.2.1 : ℝ) / (D : ℝ) ^ m) * (2 : ℝ) ^ zLen) * (D : ℝ) ^ m =
            ((stM.1 : ℝ) + (stM.2.1 : ℝ)) * (2 : ℝ) ^ zLen := by field_simp
        linarith
      exact_mod_cast h3
    have hZ_lt : Z < 2 ^ zLen := by
      have h1 : stM.1 + stM.2.1 ≤ D ^ m := by
        have := hinv.1; rw [hinv.2] at this; exact this
      have h2 : Z * D ^ m < D ^ m * 2 ^ zLen :=
        hZ_hi.trans_le (Nat.mul_le_mul_right _ h1)
      rw [Nat.mul_comm (D ^ m)] at h2
      exact Nat.lt_of_mul_lt_mul_right h2
    -- Step 7: Assemble the compressed string `y` of length `ℓ = n - (k - 3) * g`.
    have hlog_ℓ : Nat.log 2 ℓ = g ∨ Nat.log 2 ℓ = g - 1 := by
      have hhi : Nat.log 2 ℓ ≤ g := Nat.log_mono_right hℓ_le
      have hlo : g - 1 ≤ Nat.log 2 ℓ := by
        apply Nat.le_log_of_pow_le (by decide)
        have h2 : 2 * 2 ^ (g - 1) = 2 ^ g := by
          conv_rhs => rw [show g = (g - 1) + 1 by omega]
          rw [pow_succ']
        omega
      omega
    let bFlag : Bool := decide (Nat.log 2 ℓ < g)
    have hlen_iW : (BitString.binaryWord (g + 1) iStar).length = g + 1 :=
      BitString.length_binaryWord (hiStar_lt.trans hn_lt_pow)
    have hlen_θW : (BitString.binaryWord (g + 1) θ).length = g + 1 :=
      BitString.length_binaryWord hθ_lt_pow
    have hlen_ZW : (BitString.binaryWord zLen Z).length = zLen :=
      BitString.length_binaryWord hZ_lt
    let core : List Bool :=
      [bFlag] ++ BitString.binaryWord (g + 1) iStar ++ BitString.binaryWord (g + 1) θ ++
        uStar ++ BitString.binaryWord zLen Z
    have hcore_len : core.length = 2 * g + 3 + (iStar + 1) + zLen := by
      simp only [core, List.length_append, List.length_singleton, hlen_iW, hlen_θW, hlen_ZW,
        uStar, List.length_take, hx, Nat.min_eq_left (by omega : iStar + 1 ≤ n)]
      omega
    have hcore_le : core.length ≤ ℓ := by
      rw [hcore_len]
      have hkg : (k - 3) * g + 3 * g = k * g := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 3 ≤ k)]
      omega
    let y : List Bool := core ++ List.replicate (ℓ - core.length) false
    have hy_len : y.length = ℓ := by
      simp [y, Nat.add_sub_of_le hcore_le]
    have hparse_g : parsedG y = g := by
      unfold parsedG
      rw [hy_len]
      have hhead : y.headD false = bFlag := by simp [y, core]
      rw [hhead]
      rcases hlog_ℓ with h | h
      · simp [bFlag, h]
      · have hlt : Nat.log 2 ℓ < g := by omega
        have hfl : bFlag = true := decide_eq_true hlt
        rw [hfl, h]
        simp only [↓reduceIte]
        omega
    have hparse_n : parsedN k y = n := by
      unfold parsedN
      rw [hy_len, hparse_g]
      have h1 : (k - 3) * g ≤ n := by omega
      exact Nat.sub_add_cancel h1
    have hparse_iStar :
        boundedBinaryToUnary (4 * y.length + 4) ((y.drop 1).take (g + 1)) = iStar := by
      have hy' : y = [bFlag] ++ (BitString.binaryWord (g + 1) iStar ++
          (BitString.binaryWord (g + 1) θ ++ (uStar ++ (BitString.binaryWord zLen Z ++
            List.replicate (ℓ - core.length) false)))) := by
        simp [y, core, List.append_assoc]
      have hslice : (y.drop 1).take (g + 1) = BitString.binaryWord (g + 1) iStar := by
        rw [hy', List.drop_left' (by simp : ([bFlag]).length = 1), List.take_left' hlen_iW]
      rw [hslice, boundedBinaryToUnary_eq]
      · exact BitString.binaryValue_binaryWord (g + 1) iStar
      · rw [BitString.binaryValue_binaryWord, hy_len]
        omega
    have hparse_θ : BitString.binaryValue ((y.drop (g + 2)).take (g + 1)) = θ := by
      have hlen1 : ([bFlag] ++ BitString.binaryWord (g + 1) iStar).length = g + 2 := by
        simp [hlen_iW]
      have hy' : y = ([bFlag] ++ BitString.binaryWord (g + 1) iStar) ++
          (BitString.binaryWord (g + 1) θ ++ (uStar ++ (BitString.binaryWord zLen Z ++
            List.replicate (ℓ - core.length) false))) := by
        simp [y, core, List.append_assoc]
      rw [hy', List.drop_left' hlen1, List.take_left' hlen_θW]
      exact BitString.binaryValue_binaryWord (g + 1) θ
    have hparse_uStar : (y.drop (2 * g + 3)).take (iStar + 1) = uStar := by
      have hlen1 : ([bFlag] ++ BitString.binaryWord (g + 1) iStar ++
          BitString.binaryWord (g + 1) θ).length = 2 * g + 3 := by
        simp [hlen_iW, hlen_θW]; omega
      have hu_len : uStar.length = iStar + 1 := by simp [uStar, hx]; omega
      have hy' : y = ([bFlag] ++ BitString.binaryWord (g + 1) iStar ++
          BitString.binaryWord (g + 1) θ) ++
          (uStar ++ (BitString.binaryWord zLen Z ++
            List.replicate (ℓ - core.length) false)) := by
        simp [y, core, List.append_assoc]
      rw [hy', List.drop_left' hlen1, List.take_left' hu_len]
    have hparse_Z : BitString.binaryValue ((y.drop (2 * g + 3 + (iStar + 1))).take zLen) = Z := by
      have hlen1 : ([bFlag] ++ BitString.binaryWord (g + 1) iStar ++
          BitString.binaryWord (g + 1) θ ++ uStar).length = 2 * g + 3 + (iStar + 1) := by
        simp [hlen_iW, hlen_θW, uStar, hx]; omega
      have hy' : y = ([bFlag] ++ BitString.binaryWord (g + 1) iStar ++
          BitString.binaryWord (g + 1) θ ++ uStar) ++
          (BitString.binaryWord zLen Z ++ List.replicate (ℓ - core.length) false) := by
        simp [y, core, List.append_assoc]
      rw [hy', List.drop_left' hlen1, List.take_left' hlen_ZW]
      exact BitString.binaryValue_binaryWord zLen Z
    -- Step 8: Deterministic correctness on the good coin event + Hoeffding union bound.
    let ε : ℝ := 1 / (4 * (n : ℝ) ^ k * (D : ℝ) * (S : ℝ))
    have hε_pos : 0 < ε := by positivity
    let Good : Set (List Bool) :=
      {coins | ∀ (j : Fin m) (b : Bool),
        |(countAcceptsForPrefix V n (r.eval n) N coins (pref j.1) b (2 * j.1 + b.toNat) : ℝ) /
          (N : ℝ) - prefixDensity V (r.eval n) n (pref j.1 ++ [b])| < ε}
    have hNpos : 0 < N := by
      unfold N paramN
      have : 0 < n ^ k := pow_pos (by omega) k
      have : 0 < D := by omega
      have : 0 < S := by simp [S, paramS]
      positivity
    have hDS : (4 : ℝ) ≤ (D : ℝ) * (S : ℝ) := by
      have h1 : 4 ≤ D * S := by
        have : 2 ≤ S := by simp [S, paramS]; omega
        nlinarith only [hD_ge, this]
      exact_mod_cast h1
    have h2ε_le : 2 * ε ≤ 1 / (n : ℝ) ^ k := by
      unfold ε
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hnk : (0 : ℝ) < (n : ℝ) ^ k := by positivity
      nlinarith only [hDS, hnk]
    have hgood_dec : ∀ coins ∈ Good, decodeWithCoins k r V y coins = x := by
      intro coins hcoins
      unfold decodeWithCoins
      dsimp only
      rw [hparse_g, hparse_n, hparse_iStar, hparse_θ, hparse_uStar, hparse_Z]
      exact decodeStep_foldl_good V k n (r.eval n) D S N θ iStar m zLen Z x coins qs bs ε
        hx rfl hiStar_lt (by omega) hD_ge (by simp [S, paramS]) hNpos hε_pos rfl h2ε_le
        hqs_len hbs_len hqs_bd
        (fun t ht => by simp [qs, pCond, pref])
        (fun t ht => by simp [bs])
        htail_gt
        (fun t ht z => by simpa only [pCond, pref] using hθ_sep ⟨t, ht⟩ z)
        hZ_lo hZ_hi
        (fun t ht b => by simpa only [pref] using hcoins ⟨t, ht⟩ b)
    -- Step 9: Conclude `2 / 3 ≤ Pr[compressorDecompressor k r V y = x]` by union bound.
    refine ⟨y, hy_len, ?_⟩
    set total := totalCoinsForN k r n
    have heval : ProbComp.eval (compressorDecompressor k r V y) =
        (BitString.uniformList total).map (decodeWithCoins k r V y) := by
      simp [compressorDecompressor, ProbComp.eval_map, BitString.eval_sampleList, hparse_n, total]
    rw [heval]
    have hprob_ge : ((BitString.uniformList total).toOuterMeasure Good).toReal ≤
        (((BitString.uniformList total).map (decodeWithCoins k r V y)) x).toReal := by
      refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
      rw [PMF.map_apply, PMF.toOuterMeasure_apply]
      refine tsum_le_tsum fun coins => ?_
      by_cases hg_c : coins ∈ Good
      · simp [Set.indicator, hg_c, hgood_dec coins hg_c]
      · simp [Set.indicator, hg_c]
    let BadPair (jb : Fin m × Bool) : Set (List Bool) :=
      {coins | ε ≤ |(countAcceptsForPrefix V n (r.eval n) N coins (pref jb.1.1) jb.2
          (2 * jb.1.1 + jb.2.toNat) : ℝ) / (N : ℝ) -
        prefixDensity V (r.eval n) n (pref jb.1.1 ++ [jb.2])|}
    have hcompl_sub : Goodᶜ ⊆ ⋃ jb : Fin m × Bool, BadPair jb := by
      intro coins hnot
      simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hnot
      obtain ⟨j, b, hjb⟩ := hnot
      exact Set.mem_iUnion.mpr ⟨(j, b), hjb⟩
    have hbad_le : ((BitString.uniformList total).toOuterMeasure Goodᶜ).toReal ≤ 1 / 3 := by
      have h1 : (BitString.uniformList total).toOuterMeasure Goodᶜ ≤
          ∑ jb : Fin m × Bool, (BitString.uniformList total).toOuterMeasure (BadPair jb) := by
        calc (BitString.uniformList total).toOuterMeasure Goodᶜ
            ≤ (BitString.uniformList total).toOuterMeasure (⋃ jb : Fin m × Bool, BadPair jb) :=
              (BitString.uniformList total).toOuterMeasure.mono hcompl_sub
          _ ≤ ∑' jb : Fin m × Bool, (BitString.uniformList total).toOuterMeasure (BadPair jb) :=
              MeasureTheory.measure_iUnion_le _
          _ = ∑ jb : Fin m × Bool, (BitString.uniformList total).toOuterMeasure (BadPair jb) :=
              tsum_fintype _
      have h2 : ((BitString.uniformList total).toOuterMeasure Goodᶜ).toReal ≤
          ∑ jb : Fin m × Bool,
            ((BitString.uniformList total).toOuterMeasure (BadPair jb)).toReal := by
        refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun jb _ =>
          PMF.toOuterMeasure_ne_top _ _) h1).trans_eq ?_
        exact ENNReal.toReal_sum fun jb _ => PMF.toOuterMeasure_ne_top _ _
      have hNε : -((N : ℝ) * ε ^ 2) / 2 = -12 * ((n : ℝ) + 1) := by
        have hN_eq : (N : ℝ) = 24 * ((n : ℝ) + 1) * (4 * (n : ℝ) ^ k * (D : ℝ) * (S : ℝ)) ^ 2 := by
          unfold N paramN
          push_cast
          ring
        have hε_eq : ε ^ 2 = (1 / (4 * (n : ℝ) ^ k * (D : ℝ) * (S : ℝ))) ^ 2 := by
          unfold ε; rfl
        have hpos : 4 * (n : ℝ) ^ k * (D : ℝ) * (S : ℝ) ≠ 0 := by positivity
        rw [hN_eq, hε_eq]
        field_simp [hpos]
        ring
      have h3 : ∀ jb : Fin m × Bool,
          ((BitString.uniformList total).toOuterMeasure (BadPair jb)).toReal ≤
            2 * Real.exp (-12 * ((n : ℝ) + 1)) := by
        intro ⟨j, b⟩
        have hblk : ((2 * j.1 + b.toNat) + 1) * N * (n + r.eval n) ≤ total := by
          unfold total totalCoinsForN
          have hjb : 2 * j.1 + b.toNat + 1 ≤ 2 * n := by cases b <;> simp <;> omega
          have hmul1 : (2 * j.1 + b.toNat + 1) * N ≤ (2 * n) * N := Nat.mul_le_mul_right N hjb
          exact Nat.mul_le_mul_right (n + r.eval n) hmul1
        have hhoeff := block_hoeffding_bound V n (r.eval n) N total (pref j.1) b
          (2 * j.1 + b.toNat) (by simp [pref, hx]; omega) hblk hε_pos.le
        exact hhoeff.trans_eq (by rw [hNε])
      calc ((BitString.uniformList total).toOuterMeasure Goodᶜ).toReal
          ≤ ∑ jb : Fin m × Bool,
              ((BitString.uniformList total).toOuterMeasure (BadPair jb)).toReal := h2
        _ ≤ ∑ _jb : Fin m × Bool, (2 * Real.exp (-12 * ((n : ℝ) + 1))) :=
            Finset.sum_le_sum fun jb _ => h3 jb
        _ = (2 * (m : ℝ)) * (2 * Real.exp (-12 * ((n : ℝ) + 1))) := by
            simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
        _ ≤ (2 * (n : ℝ)) * (2 * Real.exp (-12 * ((n : ℝ) + 1))) := by
            have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
            gcongr
        _ = 4 * (n : ℝ) * Real.exp (-12 * ((n : ℝ) + 1)) := by ring
        _ ≤ 1 / 3 := four_mul_exp_neg_twelve_le n
    have hcompl_eq : ((BitString.uniformList total).toOuterMeasure Good).toReal +
        ((BitString.uniformList total).toOuterMeasure Goodᶜ).toReal = 1 := by
      have hadd : (BitString.uniformList total).toOuterMeasure Good +
          (BitString.uniformList total).toOuterMeasure Goodᶜ = 1 := by
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
        have hpt : ∀ w : List Bool, Good.indicator (BitString.uniformList total) w +
            Goodᶜ.indicator (BitString.uniformList total) w = (BitString.uniformList total) w := by
          intro w
          by_cases hw : w ∈ Good <;> simp [Set.indicator, hw]
        simp_rw [hpt]
        exact (BitString.uniformList total).tsum_coe
      have htoReal := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _),
        ENNReal.toReal_one] at htoReal
      exact htoReal
    linarith only [hprob_ge, hbad_le, hcompl_eq]

end Papers.lipics_itcs_2026_97
