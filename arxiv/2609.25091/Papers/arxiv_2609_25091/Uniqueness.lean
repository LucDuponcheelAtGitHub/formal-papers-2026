module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Dyachenko, "Algebraic Proof of
   Completeness of a Positional Numeral System in the Normalized Mersenne Basis",
   arXiv:2609.25091 (v1), https://arxiv.org/abs/2609.25091. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25091.BasisAndForms

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniqueness and Lexicographic Structure of Canonical Representations

This module formalizes under standard Lean axioms Section 4 of E. Dyachenko, *Algebraic Proof
of Completeness of a Positional Numeral System in the Normalized Mersenne Basis*
(`arXiv:2609.25091v1`): the sharp upper bound on canonical prefix sums, absolute uniqueness of the
canonical representation across finite-sum, infinite-sequence, and `Finsupp` presentations, the
lexicographic prohibition characterization of canonical digit sequences, and the counterexample
documenting why the prefix bound at $k = K + 1$ cannot be omitted.

## Main declarations

* `Papers.arxiv_2609_25091.evalBasisSum_le_mersenneNorm_sub_one`,
  `Papers.arxiv_2609_25091.IsCanonicalForm.prefix_le_mersenneNorm_sub_one`,
  `Papers.arxiv_2609_25091.exists_isCanonicalSeq_evalBasisSum_eq_sub_one`,
  `Papers.arxiv_2609_25091.exists_isCanonicalForm_evalBasisSum_eq_sub_one`: sharp upper bound
  $\sum_{j=1}^{k-1} a_j M_j \le M_k - M_1 < M_k$ for canonical prefixes and exact attainment.
* `Papers.arxiv_2609_25091.digits_eq_of_evalBasisSum_eq`,
  `Papers.arxiv_2609_25091.eq_of_isCanonicalForm`,
  `Papers.arxiv_2609_25091.len_and_digits_eq_of_isCanonicalForm`,
  `Papers.arxiv_2609_25091.eq_of_isCanonicalSeq`,
  `Papers.arxiv_2609_25091.isCanonicalFinsupp_unique`,
  `Papers.arxiv_2609_25091.subsingleton_isCanonicalFinsupp`: uniqueness of canonical
  representations in bounded-sum, zero-padded sequence, and `Finsupp` forms.
* `Papers.arxiv_2609_25091.IsCanonicalForm.eq_zero_of_lt_of_eq_two`,
  `Papers.arxiv_2609_25091.IsCanonicalForm.eq_of_eq_two`,
  `Papers.arxiv_2609_25091.IsLexCanonical`,
  `Papers.arxiv_2609_25091.evalBasisSum_le_mersenneNorm_sub_one_of_isLexCanonical`,
  `Papers.arxiv_2609_25091.isCanonicalForm_iff_isLexCanonical`,
  `Papers.arxiv_2609_25091.isCanonicalFinsupp_iff_lexicographic`: lexicographic prohibition of
  nonzero digits below a digit equal to `2`, and full regular-language equivalence.
* `Papers.arxiv_2609_25091.truncatedWitnessA`, `Papers.arxiv_2609_25091.truncatedWitnessB`,
  `Papers.arxiv_2609_25091.errata_isTruncatedCanonicalForm_five_nonunique`: explicit
  non-uniqueness counterexample at $x = 5$ for the truncated condition `IsTruncatedCanonicalForm`.

## Source correspondence

* Section 4.1, Lemma 4.1 (`dyachenko_norm_mersenn_eng.tex:186-191`), Equations (16)–(18):
  `evalBasisSum_le_mersenneNorm_sub_one`, `mersenneNorm_sub_one_lt_mersenneNorm`,
  `IsCanonicalForm.prefix_le_mersenneNorm_sub_one`, `IsCanonicalForm.prefix_le_sub_one_and_lt`,
  `IsCanonicalSeq.prefix_le_mersenneNorm_sub_one`,
  `IsCanonicalFinsupp.prefix_le_mersenneNorm_sub_one`,
  `exists_isCanonicalSeq_evalBasisSum_eq_sub_one`,
  `exists_isCanonicalForm_evalBasisSum_eq_sub_one`.
* Section 4.2, Theorem 4.2 (`dyachenko_norm_mersenn_eng.tex:208-210`), Equations (19)–(25):
  `digits_eq_of_evalBasisSum_eq`, `digits_eq_of_isCanonicalForm_same_len`, `eq_of_isCanonicalForm`,
  `len_and_digits_eq_of_isCanonicalForm`, `eq_of_isCanonicalSeq`, `isCanonicalFinsupp_unique`,
  `subsingleton_isCanonicalFinsupp`.
* Section 4.3, Corollary 4.3 (Lexicographic Prohibition Theorem,
  `dyachenko_norm_mersenn_eng.tex:257-259`), Equation (26):
  `IsCanonicalForm.eq_zero_of_lt_of_eq_two`, `IsCanonicalSeq.eq_zero_of_lt_of_eq_two`,
  `IsCanonicalFinsupp.eq_zero_of_lt_of_eq_two`, `IsCanonicalForm.eq_of_eq_two`, `IsLexCanonical`,
  `evalBasisSum_le_mersenneNorm_sub_one_of_isLexCanonical`, `isCanonicalForm_iff_isLexCanonical`,
  `isCanonicalFinsupp_iff_lexicographic`.
-/

public section

namespace Papers.arxiv_2609_25091

/-! ### Supremum of the lower-order digits (Section 4.1) -/

/-- Any prefix sum `evalBasisSum (k - 1) a` strictly below `mersenneNorm k` (for `k ≥ 1`) is at
most `mersenneNorm k - mersenneNorm 1`, because multiplying by `3` compares two natural numbers. -/
theorem evalBasisSum_le_mersenneNorm_sub_one {a : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hcan : evalBasisSum (k - 1) a < mersenneNorm k) :
    evalBasisSum (k - 1) a ≤ mersenneNorm k - mersenneNorm 1 := by
  have hm_pos : 1 ≤ mersenne k := mersenne_pos.mpr hk
  have hlt : 3 * evalBasisSum (k - 1) a < 3 * mersenneNorm k := by linarith
  rw [three_mul_evalBasisSum_eq_natCast, three_mul_mersenneNorm_nat] at hlt
  have hnat : (∑ j ∈ Finset.Icc 1 (k - 1), a j * mersenne j) + 1 ≤ mersenne k :=
    Nat.cast_lt (α := ℚ).mp hlt
  have hq : ((∑ j ∈ Finset.Icc 1 (k - 1), a j * mersenne j : ℕ) : ℚ) + 1 ≤ (mersenne k : ℚ) := by
    exact_mod_cast hnat
  have hq' : ((∑ j ∈ Finset.Icc 1 (k - 1), a j * mersenne j : ℕ) : ℚ) ≤
      ((mersenne k - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub hm_pos, Nat.cast_one]; linarith
  rw [← three_mul_evalBasisSum_eq_natCast, Nat.cast_sub hm_pos, Nat.cast_one,
    ← three_mul_mersenneNorm_nat] at hq'
  rw [mersenneNorm_one]; linarith

/-- Subtracting the minimal positive quantum `mersenneNorm 1 = 1 / 3` gives a value strictly less
than `mersenneNorm k`. -/
theorem mersenneNorm_sub_one_lt_mersenneNorm (k : ℕ) :
    mersenneNorm k - mersenneNorm 1 < mersenneNorm k := by
  rw [mersenneNorm_one]; linarith

/-- Every canonical prefix of index `1 ≤ k ≤ K + 1` satisfies
`evalBasisSum (k - 1) a ≤ mersenneNorm k - mersenneNorm 1`. -/
theorem IsCanonicalForm.prefix_le_mersenneNorm_sub_one {x K : ℕ} {a : ℕ → ℕ}
    (h : IsCanonicalForm x K a) {k : ℕ} (hk : k ∈ Finset.Icc 1 (K + 1)) :
    evalBasisSum (k - 1) a ≤ mersenneNorm k - mersenneNorm 1 :=
  evalBasisSum_le_mersenneNorm_sub_one (Finset.mem_Icc.mp hk).1 (h.prefix_lt hk)

/-- Combined upper-bound chain `evalBasisSum (k - 1) a ≤ M_k - M_1 < M_k` for every prefix
`1 ≤ k ≤ K + 1` of a canonical form. -/
theorem IsCanonicalForm.prefix_le_sub_one_and_lt {x K : ℕ} {a : ℕ → ℕ}
    (h : IsCanonicalForm x K a) {k : ℕ} (hk : k ∈ Finset.Icc 1 (K + 1)) :
    evalBasisSum (k - 1) a ≤ mersenneNorm k - mersenneNorm 1 ∧
      mersenneNorm k - mersenneNorm 1 < mersenneNorm k :=
  ⟨h.prefix_le_mersenneNorm_sub_one hk, mersenneNorm_sub_one_lt_mersenneNorm k⟩

/-- Sharp prefix upper bound `evalBasisSum (k - 1) a ≤ M_k - M_1` for all `k ≥ 1` in a canonical
infinite sequence. -/
theorem IsCanonicalSeq.prefix_le_mersenneNorm_sub_one {a : ℕ → ℕ} (h : IsCanonicalSeq a)
    {k : ℕ} (hk : 1 ≤ k) : evalBasisSum (k - 1) a ≤ mersenneNorm k - mersenneNorm 1 :=
  evalBasisSum_le_mersenneNorm_sub_one hk ((isCanonicalSeq_iff.mp h).2.2.2 k hk)

/-- Sharp prefix upper bound `evalBasisSum (k - 1) a ≤ M_k - M_1` for all `k ≥ 1` in a canonical
`Finsupp` representation. -/
theorem IsCanonicalFinsupp.prefix_le_mersenneNorm_sub_one {x : ℕ} {a : ℕ →₀ ℕ}
    (h : IsCanonicalFinsupp x a) {k : ℕ} (hk : 1 ≤ k) :
    evalBasisSum (k - 1) a ≤ mersenneNorm k - mersenneNorm 1 :=
  evalBasisSum_le_mersenneNorm_sub_one hk ((isCanonicalFinsupp_iff.mp h).2.2.1 k hk)

/-- Exact attainment of the prefix bound `mersenneNorm k - mersenneNorm 1` among canonical digit
sequences for every `k ≥ 1`. -/
theorem exists_isCanonicalSeq_evalBasisSum_eq_sub_one {k : ℕ} (hk : 1 ≤ k) :
    ∃ a : ℕ → ℕ, IsCanonicalSeq a ∧ evalBasisSum (k - 1) a = mersenneNorm k - mersenneNorm 1 := by
  let a : ℕ → ℕ := fun j ↦ if 2 ≤ k ∧ j = k - 1 then 2 else 0
  refine ⟨a, isCanonicalSeq_iff.mpr ⟨?_, ⟨k, ?_⟩, ?_, ?_⟩, ?_⟩
  · dsimp [a]; split_ifs <;> omega
  · intro j hj; dsimp [a]; split_ifs <;> omega
  · intro j; dsimp [a]; split_ifs <;> omega
  · intro m hm
    by_cases hk2 : 2 ≤ k
    · have ha_eq : a = fun j ↦ if j = k - 1 then 2 else 0 := by
        ext j; dsimp [a]; simp [hk2]
      rw [ha_eq, evalBasisSum_single]
      split_ifs with hmem
      · have hkm : k ≤ m := by rw [Finset.mem_Icc] at hmem; omega
        have hsub := two_mul_mersenneNorm_sub_one hk
        have hlt := mersenneNorm_sub_one_lt_mersenneNorm k
        have hmono : mersenneNorm k ≤ mersenneNorm m := mersenneNorm_le_mersenneNorm_iff.mpr hkm
        push_cast; linarith
      · exact mersenneNorm_pos hm
    · have ha_eq : a = fun _ ↦ 0 := by
        ext j; dsimp [a]; simp [hk2]
      rw [ha_eq, evalBasisSum_eq_zero_iff.mpr (fun _ _ ↦ rfl)]
      exact mersenneNorm_pos hm
  · by_cases hk2 : 2 ≤ k
    · have ha_eq : a = fun j ↦ if j = k - 1 then 2 else 0 := by
        ext j; dsimp [a]; simp [hk2]
      rw [ha_eq, evalBasisSum_single]
      split_ifs with hmem
      · rw [← two_mul_mersenneNorm_sub_one hk]; push_cast; rfl
      · exfalso; apply hmem; exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    · obtain rfl : k = 1 := by omega
      simp

/-- Exact natural-number attainment of the prefix bound `mersenneNorm (2 * m + 1) - mersenneNorm 1`
at even length `2 * m` using `x = 2 * alternatingBitmask m`. -/
theorem exists_isCanonicalForm_evalBasisSum_eq_sub_one (m : ℕ) :
    ∃ x : ℕ, ∃ a : ℕ → ℕ, IsCanonicalForm x (2 * m) a ∧
      evalBasisSum (2 * m) a = mersenneNorm (2 * m + 1) - mersenneNorm 1 := by
  let a : ℕ → ℕ := fun j ↦ if 1 ≤ m ∧ j = 2 * m then 2 else 0
  have hcan : IsCanonicalForm (2 * alternatingBitmask m) (2 * m) a := by
    cases m with
    | zero =>
      simp only [Nat.mul_zero, alternatingBitmask_zero]
      exact isCanonicalForm_zero a
    | succ n =>
      have hm : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
      have ha_eq : a = fun j ↦ if j = 2 * (n + 1) then 2 else 0 := by
        ext j; dsimp [a]; simp [hm]
      refine isCanonicalForm_iff.mpr ⟨fun j _ ↦ ?_, fun k hk ↦ ?_, ?_⟩
      · dsimp [a]; split_ifs <;> omega
      · rw [ha_eq, evalBasisSum_single]
        split_ifs with hmem
        · rw [Finset.mem_Icc] at hmem
          have htwo := two_mul_mersenneNorm (2 * (n + 1))
          have hlt := mersenneNorm_sub_one_lt_mersenneNorm (2 * (n + 1) + 1)
          have hmono : mersenneNorm (2 * (n + 1) + 1) ≤ mersenneNorm k :=
            mersenneNorm_le_mersenneNorm_iff.mpr (by omega)
          push_cast; linarith
        · exact mersenneNorm_pos (Finset.mem_Icc.mp hk).1
      · rw [ha_eq, evalBasisSum_single]
        split_ifs with hmem
        · rw [mersenneNorm_two_mul]; push_cast; ring
        · exfalso; apply hmem; exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  refine ⟨2 * alternatingBitmask m, a, hcan, ?_⟩
  rw [← hcan.eval_eq, Nat.cast_mul, Nat.cast_ofNat, ← mersenneNorm_two_mul, two_mul_mersenneNorm]

/-! ### Uniqueness of canonical representation (Section 4.2) -/

private theorem evalBasisSum_eq_contradiction {N m : ℕ} {a a' : ℕ → ℕ}
    (hm : m ∈ Finset.Icc 1 N)
    (hmax : ∀ j, m < j → j ≤ N → a j = a' j)
    (hlt : a' m < a m)
    (hpre' : evalBasisSum (m - 1) a' < mersenneNorm m)
    (heval : evalBasisSum N a = evalBasisSum N a') : False := by
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
  have hcancel := evalBasisSum_eq_of_eq_above hmN hmax heval
  rw [evalBasisSum_split_last hm1 a, evalBasisSum_split_last hm1 a'] at hcancel
  have hdiff : (1 : ℚ) ≤ (a m : ℚ) - (a' m : ℚ) := by
    have hnat : a' m + 1 ≤ a m := hlt
    have hq : (a' m : ℚ) + 1 ≤ (a m : ℚ) := by exact_mod_cast hnat
    linarith
  have hLHS : mersenneNorm m ≤ ((a m : ℚ) - (a' m : ℚ)) * mersenneNorm m := by
    calc mersenneNorm m = 1 * mersenneNorm m := (one_mul _).symm
      _ ≤ ((a m : ℚ) - (a' m : ℚ)) * mersenneNorm m :=
          mul_le_mul_of_nonneg_right hdiff (mersenneNorm_nonneg m)
  have ha_nonneg := evalBasisSum_nonneg (m - 1) a
  linarith

/-- Core uniqueness engine: if two digit sequences satisfy the strict prefix bound
`evalBasisSum (k - 1) < mersenneNorm k` on `1 ≤ k ≤ N` and have equal `evalBasisSum N`, then
they agree at every index `1 ≤ j ≤ N`. -/
theorem digits_eq_of_evalBasisSum_eq {N : ℕ} {a a' : ℕ → ℕ}
    (hpre : ∀ k ∈ Finset.Icc 1 N, evalBasisSum (k - 1) a < mersenneNorm k)
    (hpre' : ∀ k ∈ Finset.Icc 1 N, evalBasisSum (k - 1) a' < mersenneNorm k)
    (heval : evalBasisSum N a = evalBasisSum N a')
    {j : ℕ} (hj : j ∈ Finset.Icc 1 N) : a j = a' j := by
  by_contra hne_j
  let S : Finset ℕ := (Finset.Icc 1 N).filter (fun i ↦ a i ≠ a' i)
  have hS : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, hne_j⟩⟩
  let m := S.max' hS
  have hmS : m ∈ S := Finset.max'_mem S hS
  have hm : m ∈ Finset.Icc 1 N := (Finset.mem_filter.mp hmS).1
  have hne : a m ≠ a' m := (Finset.mem_filter.mp hmS).2
  have hmax : ∀ i, m < i → i ≤ N → a i = a' i := by
    intro i hmi hiN
    by_contra hnei
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hiN⟩, hnei⟩
    have hle : i ≤ m := Finset.le_max' S i hiS
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact evalBasisSum_eq_contradiction hm (fun i hmi hiN ↦ (hmax i hmi hiN).symm)
      hlt (hpre m hm) heval.symm
  · exact evalBasisSum_eq_contradiction hm hmax hgt (hpre' m hm) heval

/-- Two canonical representations of `x` of the same length `K` have identical digits on
`1 ≤ j ≤ K`. -/
theorem digits_eq_of_isCanonicalForm_same_len {x K : ℕ} {a a' : ℕ → ℕ}
    (ha : IsCanonicalForm x K a) (ha' : IsCanonicalForm x K a')
    {j : ℕ} (hj : j ∈ Finset.Icc 1 K) : a j = a' j :=
  digits_eq_of_evalBasisSum_eq
    (fun _ hk ↦ ha.prefix_lt (Finset.Icc_subset_Icc_right (Nat.le_succ K) hk))
    (fun _ hk ↦ ha'.prefix_lt (Finset.Icc_subset_Icc_right (Nat.le_succ K) hk))
    (ha.eval_eq.symm.trans ha'.eval_eq) hj

/-- Any two canonical forms of `x` extended by zeros past their lengths agree at every `j ≥ 1`. -/
theorem eq_of_isCanonicalForm {x K K' : ℕ} {a a' : ℕ → ℕ}
    (ha : IsCanonicalForm x K a) (ha' : IsCanonicalForm x K' a')
    (hz : ∀ k > K, a k = 0) (hz' : ∀ k > K', a' k = 0)
    {j : ℕ} (hj : 1 ≤ j) : a j = a' j := by
  let N := max (max K K') j
  have haN := ha.pad_zeros (le_trans (le_max_left K K') (le_max_left _ j))
    (fun k hk _ ↦ hz k hk)
  have ha'N := ha'.pad_zeros (le_trans (le_max_right K K') (le_max_left _ j))
    (fun k hk _ ↦ hz' k hk)
  exact digits_eq_of_isCanonicalForm_same_len haN ha'N
    (Finset.mem_Icc.mpr ⟨hj, le_max_right _ j⟩)

private theorem len_le_of_isCanonicalForm {x K K' : ℕ} {a a' : ℕ → ℕ}
    (ha : IsCanonicalForm x K a) (ha' : IsCanonicalForm x K' a')
    (htop' : K' = 0 ∨ a' K' ≠ 0) : K' ≤ K := by
  by_contra hlt
  have hKK' : K < K' := by omega
  have hK'0 : K' ≠ 0 := by omega
  have ha'K' : a' K' ≠ 0 := htop'.resolve_left hK'0
  have hx_lt : (x : ℚ) < mersenneNorm (K + 1) := ha.lt_mersenneNorm_succ
  have hmono : mersenneNorm (K + 1) ≤ mersenneNorm K' :=
    mersenneNorm_le_mersenneNorm_iff.mpr hKK'
  have hx_ge : mersenneNorm K' ≤ (x : ℚ) := by
    rw [ha'.eval_eq, evalBasisSum_split_last (by omega : 1 ≤ K') a']
    have hlow := evalBasisSum_nonneg (K' - 1) a'
    have hdig : (1 : ℚ) ≤ (a' K' : ℚ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha'K'
    have hm_nonneg := mersenneNorm_nonneg K'
    have hterm : mersenneNorm K' ≤ (a' K' : ℚ) * mersenneNorm K' := by
      calc mersenneNorm K' = 1 * mersenneNorm K' := (one_mul _).symm
        _ ≤ (a' K' : ℚ) * mersenneNorm K' := mul_le_mul_of_nonneg_right hdig hm_nonneg
    linarith
  linarith

/-- Two canonical forms of `x` with nonzero top digits (or length `0`) have identical lengths and
identical digits on `1 ≤ j ≤ K`. -/
theorem len_and_digits_eq_of_isCanonicalForm {x K K' : ℕ} {a a' : ℕ → ℕ}
    (ha : IsCanonicalForm x K a) (ha' : IsCanonicalForm x K' a')
    (htop : K = 0 ∨ a K ≠ 0) (htop' : K' = 0 ∨ a' K' ≠ 0) :
    K = K' ∧ ∀ j ∈ Finset.Icc 1 K, a j = a' j := by
  have hK : K = K' :=
    le_antisymm (len_le_of_isCanonicalForm ha' ha htop) (len_le_of_isCanonicalForm ha ha' htop')
  subst hK
  exact ⟨rfl, fun _ hj ↦ digits_eq_of_isCanonicalForm_same_len ha ha' hj⟩

/-- Two canonical sequences whose evaluations coincide are identical functions `ℕ → ℕ`. -/
theorem eq_of_isCanonicalSeq {a a' : ℕ → ℕ} (ha : IsCanonicalSeq a) (ha' : IsCanonicalSeq a')
    {K K' : ℕ} (hz : ∀ k > K, a k = 0) (hz' : ∀ k > K', a' k = 0)
    (heval : evalBasisSum K a = evalBasisSum K' a') : a = a' := by
  ext j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact (isCanonicalSeq_iff.mp ha).1.trans (isCanonicalSeq_iff.mp ha').1.symm
  · let N := max (max K K') j
    have hevalN : evalBasisSum N a = evalBasisSum N a' := by
      rw [evalBasisSum_eq_of_forall_gt_zero (le_trans (le_max_left K K') (le_max_left _ j))
          (fun k hk _ ↦ hz k hk),
        evalBasisSum_eq_of_forall_gt_zero (le_trans (le_max_right K K') (le_max_left _ j))
          (fun k hk _ ↦ hz' k hk),
        heval]
    exact digits_eq_of_evalBasisSum_eq
      (fun k hk ↦ (isCanonicalSeq_iff.mp ha).2.2.2 k (Finset.mem_Icc.mp hk).1)
      (fun k hk ↦ (isCanonicalSeq_iff.mp ha').2.2.2 k (Finset.mem_Icc.mp hk).1)
      hevalN (Finset.mem_Icc.mpr ⟨hj, le_max_right _ j⟩)

/-- Every natural number `x` has at most one `IsCanonicalFinsupp x` representation. -/
theorem isCanonicalFinsupp_unique {x : ℕ} {a a' : ℕ →₀ ℕ}
    (ha : IsCanonicalFinsupp x a) (ha' : IsCanonicalFinsupp x a') : a = a' := by
  obtain ⟨hseq, hx⟩ := (isCanonicalFinsupp_iff_isCanonicalSeq x a).mp ha
  obtain ⟨hseq', hx'⟩ := (isCanonicalFinsupp_iff_isCanonicalSeq x a').mp ha'
  let K := a.support.sup id
  let K' := a'.support.sup id
  have hsupp : ∀ k ∈ a.support, k ≤ K := fun k hk ↦ Finset.le_sup (f := id) hk
  have hsupp' : ∀ k ∈ a'.support, k ≤ K' := fun k hk ↦ Finset.le_sup (f := id) hk
  have hz : ∀ k > K, a k = 0 := fun k hk ↦ by
    by_contra hne; exact absurd (hsupp k (Finsupp.mem_support_iff.mpr hne)) (by omega)
  have hz' : ∀ k > K', a' k = 0 := fun k hk ↦ by
    by_contra hne; exact absurd (hsupp' k (Finsupp.mem_support_iff.mpr hne)) (by omega)
  have heval : evalBasisSum K a = evalBasisSum K' a' := by
    rw [← evalFinsupp_eq_evalBasisSum hsupp, ← evalFinsupp_eq_evalBasisSum hsupp', ← hx, ← hx']
  exact DFunLike.coe_injective (eq_of_isCanonicalSeq hseq hseq' hz hz' heval)

/-- The subtype of canonical `Finsupp` representations of `x : ℕ` is a `Subsingleton`. -/
theorem subsingleton_isCanonicalFinsupp (x : ℕ) :
    Subsingleton {a : ℕ →₀ ℕ // IsCanonicalFinsupp x a} :=
  ⟨fun ⟨_, ha⟩ ⟨_, ha'⟩ ↦ Subtype.ext (isCanonicalFinsupp_unique ha ha')⟩

/-! ### Lexicographic prohibition theorem and regular-language equivalence (Section 4.3) -/

private theorem eq_zero_of_lt_of_eq_two_of_prefix_lt {a : ℕ → ℕ} {m j : ℕ}
    (hm : 1 ≤ m) (hpre : evalBasisSum m a < mersenneNorm (m + 1))
    (ham : a m = 2) (hj1 : 1 ≤ j) (hjm : j < m) : a j = 0 := by
  rw [evalBasisSum_split_last hm a, ham] at hpre
  have htwo := two_mul_mersenneNorm m
  have hlow_lt : evalBasisSum (m - 1) a < mersenneNorm 1 := by
    push_cast at hpre; linarith
  by_contra hne
  have hge := mersenneNorm_one_le_evalBasisSum_of_pos (K := m - 1)
    (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) (Nat.pos_of_ne_zero hne)
  linarith

/-- Lexicographic prohibition in a canonical form: whenever `a m = 2` for `1 ≤ m ≤ K`, every
lower digit `a j` with `1 ≤ j < m` vanishes. -/
theorem IsCanonicalForm.eq_zero_of_lt_of_eq_two {x K : ℕ} {a : ℕ → ℕ}
    (ha : IsCanonicalForm x K a) {m j : ℕ} (hm : m ∈ Finset.Icc 1 K)
    (ham : a m = 2) (hj1 : 1 ≤ j) (hjm : j < m) : a j = 0 := by
  have hmIcc := Finset.mem_Icc.mp hm
  exact eq_zero_of_lt_of_eq_two_of_prefix_lt hmIcc.1
    (ha.prefix_lt (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) ham hj1 hjm

/-- Lexicographic prohibition in a canonical sequence: whenever `a m = 2`, every lower digit
`a j` with `j < m` vanishes. -/
theorem IsCanonicalSeq.eq_zero_of_lt_of_eq_two {a : ℕ → ℕ} (ha : IsCanonicalSeq a)
    {m j : ℕ} (ham : a m = 2) (hjm : j < m) : a j = 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · exact (isCanonicalSeq_iff.mp ha).1
  · exact eq_zero_of_lt_of_eq_two_of_prefix_lt (by omega)
      ((isCanonicalSeq_iff.mp ha).2.2.2 (m + 1) (by omega)) ham hj1 hjm

/-- Lexicographic prohibition in a canonical `Finsupp` representation: whenever `a m = 2`, every
lower digit `a j` with `j < m` vanishes. -/
theorem IsCanonicalFinsupp.eq_zero_of_lt_of_eq_two {x : ℕ} {a : ℕ →₀ ℕ}
    (ha : IsCanonicalFinsupp x a) {m j : ℕ} (ham : a m = 2) (hjm : j < m) : a j = 0 :=
  ((isCanonicalFinsupp_iff_isCanonicalSeq x a).mp ha).1.eq_zero_of_lt_of_eq_two ham hjm

/-- A canonical form of length `K` can contain the digit `2` at most once on `1 ≤ m ≤ K`. -/
theorem IsCanonicalForm.eq_of_eq_two {x K : ℕ} {a : ℕ → ℕ} (ha : IsCanonicalForm x K a)
    {m m' : ℕ} (hm : m ∈ Finset.Icc 1 K) (hm' : m' ∈ Finset.Icc 1 K)
    (ham : a m = 2) (ham' : a m' = 2) : m = m' := by
  rcases lt_trichotomy m m' with hlt | rfl | hgt
  · have := ha.eq_zero_of_lt_of_eq_two hm' ham' (Finset.mem_Icc.mp hm).1 hlt
    omega
  · rfl
  · have := ha.eq_zero_of_lt_of_eq_two hm ham (Finset.mem_Icc.mp hm').1 hgt
    omega

/-- Syntactic regular-language condition on digits `1 ≤ k ≤ K`: every digit lies in `{0, 1, 2}`
and every occurrence of `2` is preceded solely by zeros on `1 ≤ j ≤ m - 1`. -/
def IsLexCanonical (K : ℕ) (a : ℕ → ℕ) : Prop :=
  (∀ k ∈ Finset.Icc 1 K, a k ≤ 2) ∧
    ∀ m ∈ Finset.Icc 1 K, a m = 2 → ∀ j ∈ Finset.Icc 1 (m - 1), a j = 0

/-- Definitional unfolding of `IsLexCanonical`. -/
theorem isLexCanonical_def (K : ℕ) (a : ℕ → ℕ) :
    IsLexCanonical K a = ((∀ k ∈ Finset.Icc 1 K, a k ≤ 2) ∧
      ∀ m ∈ Finset.Icc 1 K, a m = 2 → ∀ j ∈ Finset.Icc 1 (m - 1), a j = 0) := by rfl

/-- Logical equivalence unfolding `IsLexCanonical`. -/
@[simp, grind =] theorem isLexCanonical_iff {K : ℕ} {a : ℕ → ℕ} :
    IsLexCanonical K a ↔ (∀ k ∈ Finset.Icc 1 K, a k ≤ 2) ∧
      ∀ m ∈ Finset.Icc 1 K, a m = 2 → ∀ j ∈ Finset.Icc 1 (m - 1), a j = 0 := by rfl

/-- Every digit on `1 ≤ k ≤ K` of a lexicographically canonical sequence is at most `2`. -/
theorem IsLexCanonical.digit_le_two {K : ℕ} {a : ℕ → ℕ} (h : IsLexCanonical K a)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 K) : a k ≤ 2 := h.1 k hk

/-- In a lexicographically canonical sequence, `a m = 2` forces `a j = 0` for
`1 ≤ j ≤ m - 1`. -/
theorem IsLexCanonical.eq_zero_of_lt_of_eq_two {K : ℕ} {a : ℕ → ℕ} (h : IsLexCanonical K a)
    {m j : ℕ} (hm : m ∈ Finset.Icc 1 K) (ham : a m = 2) (hj : j ∈ Finset.Icc 1 (m - 1)) :
    a j = 0 := h.2 m hm ham j hj

private theorem evalBasisSum_eq_add_sum_Icc {m n : ℕ} (hm : m ≤ n) (a : ℕ → ℕ) :
    evalBasisSum n a = evalBasisSum m a +
      ∑ j ∈ Finset.Icc (m + 1) n, (a j : ℚ) * mersenneNorm j := by
  induction n, hm using Nat.le_induction with
  | base => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero]
  | succ k hk ih =>
    rw [evalBasisSum_succ, ih, Finset.sum_Icc_succ_top (by omega : m + 1 ≤ k + 1)]
    ring

/-- Converse to the lexicographic prohibition theorem: any `IsLexCanonical K a` sequence obeys the
sharp prefix capacity bound `evalBasisSum (k - 1) a ≤ mersenneNorm k - mersenneNorm 1` for every
`1 ≤ k ≤ K + 1`. -/
theorem evalBasisSum_le_mersenneNorm_sub_one_of_isLexCanonical {K : ℕ} {a : ℕ → ℕ}
    (h : IsLexCanonical K a) {k : ℕ} (hk : k ∈ Finset.Icc 1 (K + 1)) :
    evalBasisSum (k - 1) a ≤ mersenneNorm k - mersenneNorm 1 := by
  rw [Finset.mem_Icc] at hk
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hnK : n ≤ K := by omega
  simp only [Nat.add_sub_cancel]
  by_cases htwo : ∃ j ∈ Finset.Icc 1 n, a j = 2
  · obtain ⟨j, hj, haj⟩ := htwo
    have hjIcc := Finset.mem_Icc.mp hj
    have hjK : j ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hjIcc.1, le_trans hjIcc.2 hnK⟩
    have hlow : evalBasisSum (j - 1) a = 0 :=
      evalBasisSum_eq_zero_iff.mpr fun i hi ↦ h.eq_zero_of_lt_of_eq_two hjK haj hi
    have hle1 : ∀ i ∈ Finset.Icc (j + 1) n, a i ≤ 1 := by
      intro i hi
      have hiIcc := Finset.mem_Icc.mp hi
      have hiK : i ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, le_trans hiIcc.2 hnK⟩
      have hle2 := h.digit_le_two hiK
      have hne2 : a i ≠ 2 := fun hai ↦ by
        have hzero := h.eq_zero_of_lt_of_eq_two hiK hai (Finset.mem_Icc.mpr ⟨hjIcc.1, by omega⟩)
        omega
      omega
    have hupper : (∑ i ∈ Finset.Icc (j + 1) n, (a i : ℚ) * mersenneNorm i) ≤
        ∑ i ∈ Finset.Icc (j + 1) n, mersenneNorm i := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have h1 : (a i : ℚ) ≤ 1 := by exact_mod_cast hle1 i hi
      calc (a i : ℚ) * mersenneNorm i ≤ 1 * mersenneNorm i :=
            mul_le_mul_of_nonneg_right h1 (mersenneNorm_nonneg i)
        _ = mersenneNorm i := one_mul _
    have hsum := sum_mersenneNorm_Icc hjIcc.2
    have h1mul : mersenneNorm 1 ≤ ((n + 1 - j : ℕ) : ℚ) * mersenneNorm 1 := by
      have hge1 : (1 : ℚ) ≤ ((n + 1 - j : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ n + 1 - j)
      calc mersenneNorm 1 = 1 * mersenneNorm 1 := (one_mul _).symm
        _ ≤ ((n + 1 - j : ℕ) : ℚ) * mersenneNorm 1 :=
            mul_le_mul_of_nonneg_right hge1 (mersenneNorm_nonneg 1)
    rw [evalBasisSum_eq_add_sum_Icc hjIcc.2 a, evalBasisSum_split_last hjIcc.1 a, hlow, zero_add,
      haj]
    push_cast
    linarith
  · push Not at htwo
    have hle1 : ∀ i ∈ Finset.Icc 1 n, a i ≤ 1 := fun i hi ↦ by
      have hiIcc := Finset.mem_Icc.mp hi
      have hle2 := h.digit_le_two (Finset.mem_Icc.mpr ⟨hiIcc.1, le_trans hiIcc.2 hnK⟩)
      have hne2 := htwo i hi
      omega
    have hupper : evalBasisSum n a ≤ ∑ i ∈ Finset.Icc 1 n, mersenneNorm i := by
      rw [evalBasisSum_def]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have h1 : (a i : ℚ) ≤ 1 := by exact_mod_cast hle1 i hi
      calc (a i : ℚ) * mersenneNorm i ≤ 1 * mersenneNorm i :=
            mul_le_mul_of_nonneg_right h1 (mersenneNorm_nonneg i)
        _ = mersenneNorm i := one_mul _
    have hsum := sum_mersenneNorm_Icc_one n
    have h1mul : mersenneNorm 1 ≤ ((n + 1 : ℕ) : ℚ) * mersenneNorm 1 := by
      have hge1 : (1 : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
      calc mersenneNorm 1 = 1 * mersenneNorm 1 := (one_mul _).symm
        _ ≤ ((n + 1 : ℕ) : ℚ) * mersenneNorm 1 :=
            mul_le_mul_of_nonneg_right hge1 (mersenneNorm_nonneg 1)
    linarith

/-- Full equivalence between canonical forms `IsCanonicalForm x K a` and the regular-language
condition `IsLexCanonical K a` paired with evaluation `(x : ℚ) = evalBasisSum K a`. -/
theorem isCanonicalForm_iff_isLexCanonical {x K : ℕ} {a : ℕ → ℕ} :
    IsCanonicalForm x K a ↔ IsLexCanonical K a ∧ (x : ℚ) = evalBasisSum K a := by
  refine ⟨fun h ↦ ⟨⟨fun k hk ↦ h.digit_le_two hk, fun m hm ham j hj ↦ ?_⟩, h.eval_eq⟩,
    fun ⟨hlex, heval⟩ ↦ isCanonicalForm_iff.mpr ⟨hlex.1, fun k hk ↦ ?_, heval⟩⟩
  · rw [Finset.mem_Icc] at hj
    exact h.eq_zero_of_lt_of_eq_two hm ham hj.1 (by omega)
  · exact lt_of_le_of_lt (evalBasisSum_le_mersenneNorm_sub_one_of_isLexCanonical hlex hk)
      (mersenneNorm_sub_one_lt_mersenneNorm k)

/-- Full equivalence between `IsCanonicalFinsupp x a` and the syntactic lexicographic condition on
finitely supported digit sequences. -/
theorem isCanonicalFinsupp_iff_lexicographic {x : ℕ} {a : ℕ →₀ ℕ} :
    IsCanonicalFinsupp x a ↔ a 0 = 0 ∧ (∀ k, a k ≤ 2) ∧
      (∀ m, 1 ≤ m → a m = 2 → ∀ j, 1 ≤ j → j < m → a j = 0) ∧ (x : ℚ) = evalFinsupp a := by
  let K := a.support.sup id
  have hsupp : ∀ k ∈ a.support, k ≤ K := fun k hk ↦ Finset.le_sup (f := id) hk
  rw [isCanonicalFinsupp_iff_isCanonicalForm hsupp, isCanonicalForm_iff_isLexCanonical,
    evalFinsupp_eq_evalBasisSum hsupp]
  constructor
  · rintro ⟨ha0, hlex, heval⟩
    refine ⟨ha0, fun k ↦ ?_, fun m hm1 ham j hj1 hjm ↦ ?_, heval⟩
    · by_cases hk0 : k = 0
      · simp [hk0, ha0]
      · by_cases hkK : k ≤ K
        · exact hlex.digit_le_two (Finset.mem_Icc.mpr ⟨by omega, hkK⟩)
        · have hk_supp : k ∉ a.support := fun hs ↦ by have := hsupp k hs; omega
          simp [Finsupp.notMem_support_iff.mp hk_supp]
    · have hm_supp : m ∈ a.support := Finsupp.mem_support_iff.mpr (by omega)
      exact hlex.eq_zero_of_lt_of_eq_two (Finset.mem_Icc.mpr ⟨hm1, hsupp m hm_supp⟩) ham
        (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
  · rintro ⟨ha0, hdig, hproh, heval⟩
    exact ⟨ha0, ⟨fun k _ ↦ hdig k, fun m hm ham j hj ↦
      hproh m (Finset.mem_Icc.mp hm).1 ham j (Finset.mem_Icc.mp hj).1
        (by have := (Finset.mem_Icc.mp hm).1; have := (Finset.mem_Icc.mp hj).2; omega)⟩, heval⟩

/-! ### Non-uniqueness counterexample for truncated canonicity (`x = 5`) -/

/-- First decomposition witness for `x = 5`: `1 * M_4 = 5` (canonical of length `4`). -/
def truncatedWitnessA (k : ℕ) : ℕ := if k = 4 then 1 else 0
/-- Definitional unfolding of `truncatedWitnessA`. -/
theorem truncatedWitnessA_def : truncatedWitnessA = fun k ↦ if k = 4 then 1 else 0 := by rfl
/-- Pointwise evaluation of `truncatedWitnessA`. -/
@[simp, grind =] theorem truncatedWitnessA_apply (k : ℕ) :
    truncatedWitnessA k = if k = 4 then 1 else 0 := by rfl

/-- Second decomposition witness for `x = 5`: `1 * M_1 + 2 * M_3 = 5` (satisfies the truncated
prefix bound up to `K = 3`, but violates the bound at `K + 1 = 4`). -/
def truncatedWitnessB (k : ℕ) : ℕ := if k = 1 then 1 else if k = 3 then 2 else 0
/-- Definitional unfolding of `truncatedWitnessB`. -/
theorem truncatedWitnessB_def :
    truncatedWitnessB = fun k ↦ if k = 1 then 1 else if k = 3 then 2 else 0 := by rfl
/-- Pointwise evaluation of `truncatedWitnessB`. -/
@[simp, grind =] theorem truncatedWitnessB_apply (k : ℕ) :
    truncatedWitnessB k = if k = 1 then 1 else if k = 3 then 2 else 0 := by rfl

/-- `truncatedWitnessA` is a genuine canonical form of `x = 5` of length `4`. -/
theorem isCanonicalForm_truncatedWitnessA : IsCanonicalForm 5 4 truncatedWitnessA := by
  refine isCanonicalForm_iff.mpr ⟨fun k _ ↦ ?_, fun k hk ↦ ?_, ?_⟩
  · rw [truncatedWitnessA_apply]; split_ifs <;> omega
  · rw [Finset.mem_Icc] at hk
    by_cases hk4 : k ≤ 4
    · have h0 : evalBasisSum (k - 1) truncatedWitnessA = 0 :=
        evalBasisSum_eq_zero_iff.mpr fun j hj ↦ by
          rw [Finset.mem_Icc] at hj; simp [show j ≠ 4 by omega]
      rw [h0]; exact mersenneNorm_pos hk.1
    · obtain rfl : k = 5 := by omega
      have h3 : evalBasisSum 3 truncatedWitnessA = 0 :=
        evalBasisSum_eq_zero_iff.mpr fun j hj ↦ by
          rw [Finset.mem_Icc] at hj; simp [show j ≠ 4 by omega]
      rw [show 5 - 1 = 4 by omega, evalBasisSum_succ, h3, truncatedWitnessA_apply]
      simp [mersenneNorm_four, mersenneNorm_five]; norm_num
  · have h3 : evalBasisSum 3 truncatedWitnessA = 0 :=
      evalBasisSum_eq_zero_iff.mpr fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; simp [show j ≠ 4 by omega]
    rw [evalBasisSum_succ, h3, truncatedWitnessA_apply]
    simp [mersenneNorm_four]

/-- `truncatedWitnessB` satisfies the truncated prefix condition `IsTruncatedCanonicalForm 5 3`. -/
theorem isTruncatedCanonicalForm_truncatedWitnessB :
    IsTruncatedCanonicalForm 5 3 truncatedWitnessB := by
  have he0 : evalBasisSum 0 truncatedWitnessB = 0 := evalBasisSum_zero _
  have he1 : evalBasisSum 1 truncatedWitnessB = 1 / 3 := by
    rw [evalBasisSum_succ, he0, truncatedWitnessB_apply]; simp [mersenneNorm_one]
  have he2 : evalBasisSum 2 truncatedWitnessB = 1 / 3 := by
    rw [evalBasisSum_succ, he1, truncatedWitnessB_apply]; simp
  have he3 : evalBasisSum 3 truncatedWitnessB = 5 := by
    rw [evalBasisSum_succ, he2, truncatedWitnessB_apply]; simp [mersenneNorm_three]; norm_num
  refine isTruncatedCanonicalForm_iff.mpr ⟨fun k _ ↦ ?_, fun k hk ↦ ?_, ?_⟩
  · rw [truncatedWitnessB_apply]; split_ifs <;> omega
  · rw [Finset.mem_Icc] at hk
    rcases hk with ⟨hk1, hk3⟩
    interval_cases k
    · rw [show 1 - 1 = 0 by rfl, he0, mersenneNorm_one]; norm_num
    · rw [show 2 - 1 = 1 by rfl, he1, mersenneNorm_two]; norm_num
    · rw [show 3 - 1 = 2 by rfl, he2, mersenneNorm_three]; norm_num
  · rw [he3]; norm_num

/-- `truncatedWitnessB` fails `IsCanonicalForm 5 3` because `evalBasisSum 3 = 5 = M_4`. -/
theorem not_isCanonicalForm_truncatedWitnessB : ¬ IsCanonicalForm 5 3 truncatedWitnessB := by
  intro h
  have hlt := h.lt_mersenneNorm_succ
  rw [mersenneNorm_four] at hlt
  norm_num at hlt

/-- Explicit non-uniqueness and lexicographic failure at `x = 5` when the prefix bound at
`k = K + 1` is omitted: `(4, truncatedWitnessA)` and `(3, truncatedWitnessB)` both have nonzero
top digits and satisfy `IsTruncatedCanonicalForm 5 K a`, yet they differ at index `3`,
`truncatedWitnessB` has `a 3 = 2` with `a 1 = 1 ≠ 0`, and only `truncatedWitnessA` satisfies
`IsCanonicalForm`. -/
theorem errata_isTruncatedCanonicalForm_five_nonunique :
    IsTruncatedCanonicalForm 5 4 truncatedWitnessA ∧
      IsTruncatedCanonicalForm 5 3 truncatedWitnessB ∧
      truncatedWitnessA 4 = 1 ∧
      truncatedWitnessB 3 = 2 ∧
      truncatedWitnessB 1 = 1 ∧
      truncatedWitnessA 3 ≠ truncatedWitnessB 3 ∧
      IsCanonicalForm 5 4 truncatedWitnessA ∧
      ¬ IsCanonicalForm 5 3 truncatedWitnessB := by
  refine ⟨isCanonicalForm_truncatedWitnessA.to_isTruncatedCanonicalForm,
    isTruncatedCanonicalForm_truncatedWitnessB, by simp, by simp, by simp, by simp,
    isCanonicalForm_truncatedWitnessA, not_isCanonicalForm_truncatedWitnessB⟩

attribute [nolint defsWithUnderscore] IsLexCanonical truncatedWitnessA truncatedWitnessB

end Papers.arxiv_2609_25091
