module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zidong Gao, Miaomiao Ren, Mengya Yue, "The
   Interval $[\mathsf{V}(S_7),\mathsf{V}(B_2^1)]$ of Semiring Varieties Has the Cardinality of
   the Continuum", arXiv:2601.07116, https://arxiv.org/abs/2601.07116. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07116.Defs

/-!
# Word Combinatorics for $\mathbf{w}_n$ and $\mathbf{w}_n'$

Combinatorial properties of the test words $\mathbf{w}_n$ (`wWord`) and $\mathbf{w}_n'$
(`wWord'`) from Section 3 of Zidong Gao, Miaomiao Ren, and Mengya Yue, *The Interval
$[\mathsf{V}(S_7),\mathsf{V}(B_2^1)]$ of Semiring Varieties Has the Cardinality of the
Continuum* (`arXiv:2601.07116`, `GRY.tex`):

- explicit word lengths (`length_wWordList`, `length_wWordList'`, `length_wWord`,
  `length_wWord'`, `length_wWord_eq`) and distinctness (`wWord_ne_wWord'`);
- unique 2-letter contiguous subword occurrence in `wWord` and `wWord'`, yielding `IsWordFree`
  for distinct parameters (`wWord_isWordFree`, `wWord'_isWordFree`, `pairwiseWordFree_wWord`);
- satisfaction of $\mathbf{w}_m \approx \mathbf{w}_m'$ in `S7`
  (`s7_satisfies_wWord_eq_wWord'`, `s7_satisfies_semigroup_wWord_eq_wWord'`) and failure in
  `FlatWordSemiring {wWord m}` (`flatWordSemiring_not_satisfies_wWord_eq_wWord'`,
  `flatWordSemiring_not_satisfies_semigroup_wWord_eq_wWord'`).

All results are formalized unconditionally under standard Lean axioms.

## Main declarations

- `length_wWordList`, `length_wWordList'`, `length_wWord`, `length_wWord'`,
  `length_wWord_eq`, `wWord_ne_wWord'`.
- `wWord_isWordFree`, `wWord'_isWordFree`, `pairwiseWordFree_wWord`.
- `s7_satisfies_wWord_eq_wWord'`, `s7_satisfies_semigroup_wWord_eq_wWord'`,
  `flatWordSemiring_not_satisfies_wWord_eq_wWord'`,
  `flatWordSemiring_not_satisfies_semigroup_wWord_eq_wWord'`.

## Source correspondence

- `GRY.tex` (`arXiv:2601.07116`): Section 3 (Lemma 3.1, `S_7 \models \mathbf{w}_m \approx
  \mathbf{w}_m'`, and non-satisfaction in
  `S(\mathbf{w}_m)`).
-/

public section

namespace Papers.arxiv_2601_07116

universe u v

open FirstOrder FirstOrder.Language

private lemma freeMonoid_eq_of_toList_eq {α : Type*} {u v : FreeMonoid α}
    (h : u.toList = v.toList) : u = v := by
  rw [← FreeMonoid.ofList_toList u, ← FreeMonoid.ofList_toList v, h]

/-! ### Combinatorics of `wWord` and `wWord'` -/

section WWordCombinatorics

private lemma length_midBlocksList (k : ℕ) : (midBlocksList k).length = 3 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [midBlocksList_succ, midBlockList_def, ih]; omega

/-- Length of `wWordList n` (`3 * n + 8`). -/
theorem length_wWordList (n : ℕ+) : (wWordList n).length = 3 * n.1 + 8 := by
  simp [wWordList_def, length_midBlocksList]

/-- Length of `wWordList' n` (`3 * n + 8`). -/
theorem length_wWordList' (n : ℕ+) : (wWordList' n).length = 3 * n.1 + 8 := by
  simp [wWordList'_def, length_midBlocksList]

/-- Length of `wWord n` (`3 * n + 8`). -/
theorem length_wWord (n : ℕ+) : (wWord n).length = 3 * n.1 + 8 := by
  change (wWord n).toList.length = 3 * n.1 + 8
  rw [toList_wWord, length_wWordList]

/-- Length of `wWord' n` (`3 * n + 8`). -/
theorem length_wWord' (n : ℕ+) : (wWord' n).length = 3 * n.1 + 8 := by
  change (wWord' n).toList.length = 3 * n.1 + 8
  rw [toList_wWord', length_wWordList']

/-- `wWord n` and `wWord' n` have the same length for every `n : ℕ+`. -/
theorem length_wWord_eq (n : ℕ+) : (wWord n).length = (wWord' n).length := by
  rw [length_wWord, length_wWord']

/-- `wWord n` and `wWord' n` are distinct words for every `n : ℕ+`. -/
theorem wWord_ne_wWord' (n : ℕ+) : wWord n ≠ wWord' n := by
  intro h
  have hl : (wWord n).toList = (wWord' n).toList := congrArg FreeSemigroup.toList h
  simp only [toList_wWord, toList_wWord', wWordList_def, wWordList'_def] at hl
  have h1 := List.cons.inj (List.cons.inj hl).2
  have hx : xVar 1 = xVar 2 := h1.1
  simp at hx

private def wLetter (n : ℕ+) (i : ℕ) : ℕ :=
  if i = 0 then yVar 0
  else if i = 1 then xVar 1
  else if i = 2 then xVar 2
  else if i = 3 then yVar 0
  else if i < 3 * n.1 + 4 then
    if (i - 4) % 3 = 1 then xVar ((i - 4) / 3 + 3) else yVar ((i - 4) / 3 + 1)
  else if i = 3 * n.1 + 4 then yVar (n.1 + 1)
  else if i = 3 * n.1 + 5 then xVar (n.1 + 3)
  else if i = 3 * n.1 + 6 then xVar (n.1 + 4)
  else yVar (n.1 + 1)

private def wLetter' (n : ℕ+) (i : ℕ) : ℕ :=
  if i = 1 then xVar 2 else if i = 2 then xVar 1 else wLetter n i

private lemma getElem_midBlocksList (k i : ℕ) (hi : i < 3 * k) :
    (midBlocksList k)[i]'(by rw [length_midBlocksList]; exact hi) =
      if i % 3 = 1 then xVar (i / 3 + 3) else yVar (i / 3 + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [midBlocksList_succ]
    by_cases hlt : i < 3 * k
    · have hlen : i < (midBlocksList k).length := by rw [length_midBlocksList]; exact hlt
      rw [List.getElem_append_left hlen]
      exact ih hlt
    · have hlen : (midBlocksList k).length ≤ i := by rw [length_midBlocksList]; omega
      rw [List.getElem_append_right hlen]
      have hsub : i - (midBlocksList k).length = i - 3 * k := by rw [length_midBlocksList]
      simp only [hsub, midBlockList_def]
      have h012 : i = 3 * k ∨ i = 3 * k + 1 ∨ i = 3 * k + 2 := by omega
      rcases h012 with rfl | rfl | rfl <;> simp <;> omega

private lemma getElem_wWordList (n : ℕ+) (i : ℕ) (hi : i < 3 * n.1 + 8) :
    (wWordList n)[i]'(by rw [length_wWordList]; exact hi) = wLetter n i := by
  have hdef : wWordList n =
      ([yVar 0, xVar 1, xVar 2, yVar 0] ++ midBlocksList n.1) ++
        [yVar (n.1 + 1), xVar (n.1 + 3), xVar (n.1 + 4), yVar (n.1 + 1)] := by
    simp [wWordList_def]
  simp only [hdef]
  have hlen1 : ([yVar 0, xVar 1, xVar 2, yVar 0] ++ midBlocksList n.1).length = 3 * n.1 + 4 := by
    simp [length_midBlocksList]
  by_cases h4 : i < 4
  · rw [List.getElem_append_left (by omega)]
    rw [List.getElem_append_left (by simp; omega)]
    have h0123 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h0123 with rfl | rfl | rfl | rfl <;> simp [wLetter]
  · by_cases hmid : i < 3 * n.1 + 4
    · rw [List.getElem_append_left (by omega)]
      rw [List.getElem_append_right (by simp; omega)]
      have hsub : i - ([yVar 0, xVar 1, xVar 2, yVar 0] : List ℕ).length = i - 4 := rfl
      simp only [hsub, getElem_midBlocksList n.1 (i - 4) (by omega), wLetter]
      have hne0 : i ≠ 0 := by omega
      have hne1 : i ≠ 1 := by omega
      have hne2 : i ≠ 2 := by omega
      have hne3 : i ≠ 3 := by omega
      simp [hne0, hne1, hne2, hne3, hmid]
    · rw [List.getElem_append_right (by omega)]
      have hsub : i - ([yVar 0, xVar 1, xVar 2, yVar 0] ++ midBlocksList n.1).length =
          i - (3 * n.1 + 4) := by omega
      simp only [hsub, wLetter]
      have h0123 : i - (3 * n.1 + 4) = 0 ∨ i - (3 * n.1 + 4) = 1 ∨
          i - (3 * n.1 + 4) = 2 ∨ i - (3 * n.1 + 4) = 3 := by omega
      rcases h0123 with h0 | h1 | h2 | h3
      · simp [h0]; split_ifs <;> omega
      · simp [h1]; split_ifs <;> omega
      · simp [h2]; split_ifs <;> omega
      · simp [h3]; split_ifs <;> omega

private lemma getElem_wWordList' (n : ℕ+) (i : ℕ) (hi : i < 3 * n.1 + 8) :
    (wWordList' n)[i]'(by rw [length_wWordList']; exact hi) = wLetter' n i := by
  have hdef : wWordList' n =
      ([yVar 0, xVar 2, xVar 1, yVar 0] ++ midBlocksList n.1) ++
        [yVar (n.1 + 1), xVar (n.1 + 3), xVar (n.1 + 4), yVar (n.1 + 1)] := by
    simp [wWordList'_def]
  have hlen1 : ([yVar 0, xVar 2, xVar 1, yVar 0] ++ midBlocksList n.1).length = 3 * n.1 + 4 := by
    simp [length_midBlocksList]
  by_cases h1 : i = 1
  · subst h1; simp [hdef, wLetter']
  · by_cases h2 : i = 2
    · subst h2; simp [hdef, wLetter']
    · have h_eq : (wWordList' n)[i]'(by rw [length_wWordList']; exact hi) =
          (wWordList n)[i]'(by rw [length_wWordList]; exact hi) := by
        by_cases h0 : i = 0
        · subst h0; simp [hdef, wWordList_def]
        · by_cases h3 : i = 3
          · subst h3; simp [hdef, wWordList_def]
          · have hge4 : 4 ≤ i := by omega
            have hdef0 : wWordList n =
                ([yVar 0, xVar 1, xVar 2, yVar 0] ++ midBlocksList n.1) ++
                  [yVar (n.1 + 1), xVar (n.1 + 3), xVar (n.1 + 4), yVar (n.1 + 1)] := by
              simp [wWordList_def]
            have hlen0 : ([yVar 0, xVar 1, xVar 2, yVar 0] ++ midBlocksList n.1).length =
                3 * n.1 + 4 := by
              simp [length_midBlocksList]
            simp only [hdef, hdef0]
            by_cases hmid : i < 3 * n.1 + 4
            · have hpref1 : ([yVar 0, xVar 2, xVar 1, yVar 0] : List ℕ).length = 4 := rfl
              have hpref0 : ([yVar 0, xVar 1, xVar 2, yVar 0] : List ℕ).length = 4 := rfl
              have hlhs :
                  (([yVar 0, xVar 2, xVar 1, yVar 0] ++ midBlocksList n.1) ++
                    [yVar (n.1 + 1), xVar (n.1 + 3), xVar (n.1 + 4), yVar (n.1 + 1)])[i]'(by
                      rw [← hdef, length_wWordList']; exact hi) =
                  (midBlocksList n.1)[i - 4]'(by rw [length_midBlocksList]; omega) := by
                rw [List.getElem_append_left (by rw [hlen1]; exact hmid),
                  List.getElem_append_right (by rw [hpref1]; exact hge4)]
                simp only [hpref1]
              have hrhs :
                  (([yVar 0, xVar 1, xVar 2, yVar 0] ++ midBlocksList n.1) ++
                    [yVar (n.1 + 1), xVar (n.1 + 3), xVar (n.1 + 4), yVar (n.1 + 1)])[i]'(by
                      rw [← hdef0, length_wWordList]; exact hi) =
                  (midBlocksList n.1)[i - 4]'(by rw [length_midBlocksList]; omega) := by
                rw [List.getElem_append_left (by rw [hlen0]; exact hmid),
                  List.getElem_append_right (by rw [hpref0]; exact hge4)]
                simp only [hpref0]
              exact hlhs.trans hrhs.symm
            · rw [List.getElem_append_right (by rw [hlen1]; omega),
                List.getElem_append_right (by rw [hlen0]; omega)]
              simp only [hlen1, hlen0]
      rw [h_eq, getElem_wWordList n i hi]
      simp [wLetter', h1, h2]

private def yFirstPos (n : ℕ+) (s : ℕ) : ℕ :=
  if s = 0 then 0 else if s ≤ n.1 then 3 * s + 1 else 3 * n.1 + 4

private def ySecondPos (n : ℕ+) (s : ℕ) : ℕ :=
  if s = 0 then 3 else if s ≤ n.1 then 3 * s + 3 else 3 * n.1 + 7

private lemma yFirstPos_of_pos_le (n : ℕ+) {s : ℕ} (hs0 : s ≠ 0) (hsn : s ≤ n.1) :
    yFirstPos n s = 3 * s + 1 := by
  simp only [yFirstPos, hs0, hsn, ↓reduceIte]

private lemma yFirstPos_last (n : ℕ+) : yFirstPos n (n.1 + 1) = 3 * n.1 + 4 := by
  have h1 : n.1 + 1 ≠ 0 := Nat.succ_ne_zero _
  have h2 : ¬ n.1 + 1 ≤ n.1 := Nat.not_succ_le_self _
  simp only [yFirstPos, h1, h2, ↓reduceIte]

private lemma ySecondPos_of_pos_le (n : ℕ+) {s : ℕ} (hs0 : s ≠ 0) (hsn : s ≤ n.1) :
    ySecondPos n s = 3 * s + 3 := by
  simp only [ySecondPos, hs0, hsn, ↓reduceIte]

private lemma ySecondPos_last (n : ℕ+) : ySecondPos n (n.1 + 1) = 3 * n.1 + 7 := by
  have h1 : n.1 + 1 ≠ 0 := Nat.succ_ne_zero _
  have h2 : ¬ n.1 + 1 ≤ n.1 := Nat.not_succ_le_self _
  simp only [ySecondPos, h1, h2, ↓reduceIte]

private lemma yFirstPos_lt_length (n : ℕ+) (s : ℕ) :
    yFirstPos n s < 3 * n.1 + 8 := by
  simp only [yFirstPos]; split_ifs <;> omega

private lemma ySecondPos_lt_length (n : ℕ+) (s : ℕ) :
    ySecondPos n s < 3 * n.1 + 8 := by
  simp only [ySecondPos]; split_ifs <;> omega

private lemma wLetter_mid_zero (n : ℕ+) {r : ℕ} (hr : r < n.1) :
    wLetter n (3 * r + 4) = yVar (r + 1) := by
  have hlt : 3 * r + 4 < 3 * n.1 + 4 := by omega
  have hmod : (3 * r + 4 - 4) % 3 ≠ 1 := by omega
  have hdiv : (3 * r + 4 - 4) / 3 + 1 = r + 1 := by omega
  simp only [wLetter, show 3 * r + 4 ≠ 0 by omega, show 3 * r + 4 ≠ 1 by omega,
    show 3 * r + 4 ≠ 2 by omega, show 3 * r + 4 ≠ 3 by omega, hlt, ↓reduceIte, hmod, hdiv]

private lemma wLetter_mid_one (n : ℕ+) {r : ℕ} (hr : r < n.1) :
    wLetter n (3 * r + 5) = xVar (r + 3) := by
  have hlt : 3 * r + 5 < 3 * n.1 + 4 := by omega
  have hmod : (3 * r + 5 - 4) % 3 = 1 := by omega
  have hdiv : (3 * r + 5 - 4) / 3 + 3 = r + 3 := by omega
  simp only [wLetter, show 3 * r + 5 ≠ 0 by omega, show 3 * r + 5 ≠ 1 by omega,
    show 3 * r + 5 ≠ 2 by omega, show 3 * r + 5 ≠ 3 by omega, hlt, ↓reduceIte, hmod, hdiv]

private lemma wLetter_mid_two (n : ℕ+) {r : ℕ} (hr : r < n.1) :
    wLetter n (3 * r + 6) = yVar (r + 1) := by
  have hlt : 3 * r + 6 < 3 * n.1 + 4 := by omega
  have hmod : (3 * r + 6 - 4) % 3 ≠ 1 := by omega
  have hdiv : (3 * r + 6 - 4) / 3 + 1 = r + 1 := by omega
  simp only [wLetter, show 3 * r + 6 ≠ 0 by omega, show 3 * r + 6 ≠ 1 by omega,
    show 3 * r + 6 ≠ 2 by omega, show 3 * r + 6 ≠ 3 by omega, hlt, ↓reduceIte, hmod, hdiv]

private lemma wLetter_end_four (n : ℕ+) : wLetter n (3 * n.1 + 4) = yVar (n.1 + 1) := by
  have hlt : ¬ 3 * n.1 + 4 < 3 * n.1 + 4 := Nat.lt_irrefl _
  simp only [wLetter, show 3 * n.1 + 4 ≠ 0 by omega, show 3 * n.1 + 4 ≠ 1 by omega,
    show 3 * n.1 + 4 ≠ 2 by omega, show 3 * n.1 + 4 ≠ 3 by omega, hlt, ↓reduceIte]

private lemma wLetter_end_seven (n : ℕ+) : wLetter n (3 * n.1 + 7) = yVar (n.1 + 1) := by
  have hlt : ¬ 3 * n.1 + 7 < 3 * n.1 + 4 := by omega
  have hne4 : 3 * n.1 + 7 ≠ 3 * n.1 + 4 := by omega
  have hne5 : 3 * n.1 + 7 ≠ 3 * n.1 + 5 := by omega
  have hne6 : 3 * n.1 + 7 ≠ 3 * n.1 + 6 := by omega
  simp only [wLetter, show 3 * n.1 + 7 ≠ 0 by omega, show 3 * n.1 + 7 ≠ 1 by omega,
    show 3 * n.1 + 7 ≠ 2 by omega, show 3 * n.1 + 7 ≠ 3 by omega, hlt, hne4, hne5, hne6, ↓reduceIte]

private lemma wLetter_yFirstPos (n : ℕ+) {s : ℕ} (hs : s ≤ n.1 + 1) :
    wLetter n (yFirstPos n s) = yVar s := by
  by_cases hs0 : s = 0
  · subst hs0; simp [yFirstPos, wLetter]
  · by_cases hsn : s ≤ n.1
    · rw [yFirstPos_of_pos_le n hs0 hsn, show 3 * s + 1 = 3 * (s - 1) + 4 by omega,
        wLetter_mid_zero n (by omega)]
      congr 1; omega
    · have hseq : s = n.1 + 1 := by omega
      subst hseq
      rw [yFirstPos_last, wLetter_end_four]

private lemma wLetter_ySecondPos (n : ℕ+) {s : ℕ} (hs : s ≤ n.1 + 1) :
    wLetter n (ySecondPos n s) = yVar s := by
  by_cases hs0 : s = 0
  · subst hs0; simp [ySecondPos, wLetter]
  · by_cases hsn : s ≤ n.1
    · rw [ySecondPos_of_pos_le n hs0 hsn, show 3 * s + 3 = 3 * (s - 1) + 6 by omega,
        wLetter_mid_two n (by omega)]
      congr 1; omega
    · have hseq : s = n.1 + 1 := by omega
      subst hseq
      rw [ySecondPos_last, wLetter_end_seven]

private lemma wLetter'_yFirstPos (n : ℕ+) {s : ℕ} (hs : s ≤ n.1 + 1) :
    wLetter' n (yFirstPos n s) = yVar s := by
  have h1 : yFirstPos n s ≠ 1 := by simp only [yFirstPos]; split_ifs <;> omega
  have h2 : yFirstPos n s ≠ 2 := by simp only [yFirstPos]; split_ifs <;> omega
  simp [wLetter', h1, h2, wLetter_yFirstPos n hs]

private lemma wLetter'_ySecondPos (n : ℕ+) {s : ℕ} (hs : s ≤ n.1 + 1) :
    wLetter' n (ySecondPos n s) = yVar s := by
  have h1 : ySecondPos n s ≠ 1 := by simp only [ySecondPos]; split_ifs <;> omega
  have h2 : ySecondPos n s ≠ 2 := by simp only [ySecondPos]; split_ifs <;> omega
  simp [wLetter', h1, h2, wLetter_ySecondPos n hs]

private lemma wLetter_trichotomy (n : ℕ+) {i : ℕ} (hi : i < 3 * n.1 + 8) :
    (∃ s ≤ n.1 + 1, wLetter n i = yVar s ∧ (i = yFirstPos n s ∨ i = ySecondPos n s)) ∨
      (∃ r, wLetter n i = xVar r) := by
  simp only [wLetter]
  split_ifs with h0 h1 h2 h3 hmid hmod h4 h5 h6
  · exact Or.inl ⟨0, by omega, rfl, Or.inl (by simp [yFirstPos, h0])⟩
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inr ⟨2, rfl⟩
  · exact Or.inl ⟨0, by omega, rfl, Or.inr (by simp [ySecondPos, h3])⟩
  · exact Or.inr ⟨(i - 4) / 3 + 3, rfl⟩
  · left
    have hge4 : 4 ≤ i := by omega
    have hq_pos : (i - 4) / 3 + 1 ≠ 0 := Nat.succ_ne_zero _
    have hq_le : (i - 4) / 3 + 1 ≤ n.1 := by omega
    refine ⟨(i - 4) / 3 + 1, by omega, rfl, ?_⟩
    have hmod02 : (i - 4) % 3 = 0 ∨ (i - 4) % 3 = 2 := by omega
    rcases hmod02 with hm0 | hm2
    · left; rw [yFirstPos_of_pos_le n hq_pos hq_le]; omega
    · right; rw [ySecondPos_of_pos_le n hq_pos hq_le]; omega
  · exact Or.inl ⟨n.1 + 1, le_rfl, rfl, Or.inl (by rw [yFirstPos_last]; omega)⟩
  · exact Or.inr ⟨n.1 + 3, rfl⟩
  · exact Or.inr ⟨n.1 + 4, rfl⟩
  · exact Or.inl ⟨n.1 + 1, le_rfl, rfl, Or.inr (by rw [ySecondPos_last]; omega)⟩

private lemma wLetter_eq_yVar_iff (n : ℕ+) {i : ℕ} (hi : i < 3 * n.1 + 8) (s : ℕ) :
    wLetter n i = yVar s ↔ s ≤ n.1 + 1 ∧ (i = yFirstPos n s ∨ i = ySecondPos n s) := by
  constructor
  · intro h
    rcases wLetter_trichotomy n hi with ⟨s', hs', hw', hpos⟩ | ⟨r, hw'⟩
    · rw [hw', yVar_inj] at h
      subst h
      exact ⟨hs', hpos⟩
    · rw [hw'] at h
      exact absurd h (xVar_ne_yVar r s)
  · rintro ⟨hs, rfl | rfl⟩
    · exact wLetter_yFirstPos n hs
    · exact wLetter_ySecondPos n hs

private lemma wLetter_eq_xVar_inj (n : ℕ+) {i j r : ℕ}
    (hi : i < 3 * n.1 + 8) (hj : j < 3 * n.1 + 8)
    (hwi : wLetter n i = xVar r) (hwj : wLetter n j = xVar r) :
    i = j := by
  have step (k : ℕ) (hk : k < 3 * n.1 + 8) (hwk : wLetter n k = xVar r) :
      (k = 1 ∧ r = 1) ∨ (k = 2 ∧ r = 2) ∨
      (4 ≤ k ∧ k < 3 * n.1 + 4 ∧ (k - 4) % 3 = 1 ∧ r = (k - 4) / 3 + 3) ∨
      (k = 3 * n.1 + 5 ∧ r = n.1 + 3) ∨ (k = 3 * n.1 + 6 ∧ r = n.1 + 4) := by
    simp only [wLetter] at hwk
    split_ifs at hwk with h0 h1 h2 h3 hmid hmod h4 h5 h6 <;>
      simp only [xVar_inj, yVar_ne_xVar] at hwk
    · left; exact ⟨h1, hwk.symm⟩
    · right; left; exact ⟨h2, hwk.symm⟩
    · right; right; left; exact ⟨by omega, hmid, hmod, hwk.symm⟩
    · right; right; right; left; exact ⟨h5, hwk.symm⟩
    · right; right; right; right; exact ⟨h6, hwk.symm⟩
  rcases step i hi hwi with c1 | c2 | c3 | c4 | c5 <;>
    rcases step j hj hwj with d1 | d2 | d3 | d4 | d5 <;> omega

private lemma wLetter_two_inj (n : ℕ+) {i j : ℕ}
    (hi : i + 1 < 3 * n.1 + 8) (hj : j + 1 < 3 * n.1 + 8)
    (h0 : wLetter n i = wLetter n j) (h1 : wLetter n (i + 1) = wLetter n (j + 1)) :
    i = j := by
  have hn : 1 ≤ n.1 := n.2
  have step (k : ℕ) (hk : k + 1 < 3 * n.1 + 8) :
      (k = 0 ∧ wLetter n k = yVar 0 ∧ wLetter n (k + 1) = xVar 1) ∨
      (k = 1 ∧ wLetter n k = xVar 1 ∧ wLetter n (k + 1) = xVar 2) ∨
      (k = 2 ∧ wLetter n k = xVar 2 ∧ wLetter n (k + 1) = yVar 0) ∨
      (∃ r ≤ n.1, k = 3 * r + 3 ∧ wLetter n k = yVar r ∧ wLetter n (k + 1) = yVar (r + 1)) ∨
      (∃ r < n.1, k = 3 * r + 4 ∧ wLetter n k = yVar (r + 1) ∧
        wLetter n (k + 1) = xVar (r + 3)) ∨
      (∃ r < n.1, k = 3 * r + 5 ∧ wLetter n k = xVar (r + 3) ∧
        wLetter n (k + 1) = yVar (r + 1)) ∨
      (k = 3 * n.1 + 4 ∧ wLetter n k = yVar (n.1 + 1) ∧
        wLetter n (k + 1) = xVar (n.1 + 3)) ∨
      (k = 3 * n.1 + 5 ∧ wLetter n k = xVar (n.1 + 3) ∧
        wLetter n (k + 1) = xVar (n.1 + 4)) ∨
      (k = 3 * n.1 + 6 ∧ wLetter n k = xVar (n.1 + 4) ∧
        wLetter n (k + 1) = yVar (n.1 + 1)) := by
    by_cases hk0 : k = 0
    · left; refine ⟨hk0, ?_, ?_⟩ <;> simp [hk0, wLetter]
    by_cases hk1 : k = 1
    · right; left; refine ⟨hk1, ?_, ?_⟩ <;> simp [hk1, wLetter]
    by_cases hk2 : k = 2
    · right; right; left; refine ⟨hk2, ?_, ?_⟩ <;> simp [hk2, wLetter]
    by_cases hk3 : k = 3
    · right; right; right; left
      refine ⟨0, by omega, by omega, ?_, ?_⟩
      · simp [hk3, wLetter]
      · simp [hk3, wLetter]
    by_cases hk4 : k = 3 * n.1 + 4
    · right; right; right; right; right; right; left
      refine ⟨hk4, ?_, ?_⟩ <;> simp [hk4, wLetter]
    by_cases hk5 : k = 3 * n.1 + 5
    · right; right; right; right; right; right; right; left
      refine ⟨hk5, ?_, ?_⟩ <;> simp [hk5, wLetter]
    by_cases hk6 : k = 3 * n.1 + 6
    · right; right; right; right; right; right; right; right
      refine ⟨hk6, ?_, ?_⟩ <;> simp [hk6, wLetter]
    have hmid : 4 ≤ k ∧ k < 3 * n.1 + 4 := by omega
    have hmod : (k - 4) % 3 = 0 ∨ (k - 4) % 3 = 1 ∨ (k - 4) % 3 = 2 := by omega
    rcases hmod with hm0 | hm1 | hm2
    · right; right; right; right; left
      let r := (k - 4) / 3
      have hr : r < n.1 := by omega
      have hk_eq : k = 3 * r + 4 := by omega
      have hk1_eq : k + 1 = 3 * r + 5 := by omega
      exact ⟨r, hr, hk_eq, hk_eq ▸ wLetter_mid_zero n hr, hk1_eq ▸ wLetter_mid_one n hr⟩
    · right; right; right; right; right; left
      let r := (k - 4) / 3
      have hr : r < n.1 := by omega
      have hk_eq : k = 3 * r + 5 := by omega
      have hk1_eq : k + 1 = 3 * r + 6 := by omega
      exact ⟨r, hr, hk_eq, hk_eq ▸ wLetter_mid_one n hr, hk1_eq ▸ wLetter_mid_two n hr⟩
    · right; right; right; left
      let r := (k - 4) / 3
      have hr : r < n.1 := by omega
      have hk_eq : k = 3 * r + 6 := by omega
      have hk1_eq : k + 1 = 3 * (r + 1) + 4 := by omega
      refine ⟨r + 1, by omega, by omega, hk_eq ▸ wLetter_mid_two n hr, ?_⟩
      by_cases hr1 : r + 1 < n.1
      · exact hk1_eq ▸ wLetter_mid_zero n hr1
      · have hlast : k + 1 = 3 * n.1 + 4 := by omega
        have hr_eq : r + 1 + 1 = n.1 + 1 := by omega
        exact hlast ▸ hr_eq ▸ wLetter_end_four n
  rcases step i hi with
    ⟨rfl, hi0, hi1⟩ | ⟨rfl, hi0, hi1⟩ | ⟨rfl, hi0, hi1⟩ |
    ⟨r, hr, rfl, hi0, hi1⟩ | ⟨r, hr, rfl, hi0, hi1⟩ | ⟨r, hr, rfl, hi0, hi1⟩ |
    ⟨rfl, hi0, hi1⟩ | ⟨rfl, hi0, hi1⟩ | ⟨rfl, hi0, hi1⟩ <;>
  rcases step j hj with
    ⟨rfl, hj0, hj1⟩ | ⟨rfl, hj0, hj1⟩ | ⟨rfl, hj0, hj1⟩ |
    ⟨s, hs, rfl, hj0, hj1⟩ | ⟨s, hs, rfl, hj0, hj1⟩ | ⟨s, hs, rfl, hj0, hj1⟩ |
    ⟨rfl, hj0, hj1⟩ | ⟨rfl, hj0, hj1⟩ | ⟨rfl, hj0, hj1⟩ <;>
  simp only [hi0, hi1, hj0, hj1, xVar_inj, yVar_inj, xVar_ne_yVar, yVar_ne_xVar] at h0 h1 <;>
  omega

private lemma toList_lift_freeSemigroup {α β : Type*} (φ : α → FreeSemigroup β)
    (u : FreeSemigroup α) :
    (FreeSemigroup.lift φ u).toList = (u.toList.map fun a ↦ (φ a).toList).flatten := by
  have hu : u = FreeSemigroup.ofList u.toList u.toList_ne_nil :=
    (FreeSemigroup.ofList_toList u).symm
  rw [hu]
  generalize u.toList = l, u.toList_ne_nil = hl
  induction l with
  | nil => exact (hl rfl).elim
  | cons a t ih =>
    cases t with
    | nil =>
      change (FreeSemigroup.lift φ (FreeSemigroup.of a)).toList = (φ a).toList ++ []
      simp
    | cons b s =>
      have hmul : FreeSemigroup.ofList (a :: b :: s) hl =
          FreeSemigroup.of a * FreeSemigroup.ofList (b :: s) (List.cons_ne_nil b s) :=
        FreeSemigroup.toList_injective (by simp)
      rw [hmul, map_mul, FreeSemigroup.toList_mul, FreeSemigroup.lift_of,
        ih (List.cons_ne_nil b s)]
      simp

private def blockOffset {α β : Type*} (f : α → List β) (l : List α) (idx : ℕ) : ℕ :=
  ((l.take idx).map f).flatten.length

private lemma blockOffset_succ {α β : Type*} (f : α → List β) (l : List α) {idx : ℕ}
    (hidx : idx < l.length) :
    blockOffset f l (idx + 1) = blockOffset f l idx + (f l[idx]).length := by
  simp only [blockOffset, List.take_add_one, List.getElem?_eq_getElem hidx, Option.toList_some,
    List.map_append, List.flatten_append, List.length_append, List.map_singleton,
    List.flatten_singleton]

private lemma blockOffset_add_le {α β : Type*} (f : α → List β) (l : List α) {idx : ℕ}
    (hidx : idx < l.length) :
    blockOffset f l idx + (f l[idx]).length ≤ ((l.map f).flatten).length := by
  rw [← blockOffset_succ f l hidx]
  have htake : (l.take (idx + 1)) ++ l.drop (idx + 1) = l := List.take_append_drop _ _
  have hlen : ((l.take (idx + 1)).map f).flatten.length +
      ((l.drop (idx + 1)).map f).flatten.length = ((l.map f).flatten).length := by
    rw [← List.length_append, ← List.flatten_append, ← List.map_append, htake]
  simp only [blockOffset]
  omega

private lemma blockOffset_mono {α β : Type*} (f : α → List β) (l : List α) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ l.length) :
    blockOffset f l i ≤ blockOffset f l j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have hlt : i + k < l.length := by omega
    have hih : blockOffset f l i ≤ blockOffset f l (i + k) := ih (by omega) (by omega)
    have hstep : blockOffset f l (i + k) ≤ blockOffset f l (i + k + 1) := by
      rw [blockOffset_succ f l hlt]; omega
    exact le_trans hih hstep

private lemma list_split_at_getElem {α : Type*} (l : List α) {idx : ℕ} (hidx : idx < l.length) :
    l = l.take idx ++ l[idx] :: l.drop (idx + 1) := by
  induction idx generalizing l with
  | zero =>
    cases l with
    | nil => simp at hidx
    | cons a t => rfl
  | succ idx ih =>
    cases l with
    | nil => simp at hidx
    | cons a t =>
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, List.cons_append]
      have hidx' : idx < t.length := by simp at hidx; omega
      have hih : t = t.take idx ++ t[idx] :: t.drop (idx + 1) := ih t hidx'
      exact congrArg (a :: ·) hih

private lemma getElem_flatten_blockOffset {α β : Type*} (f : α → List β) (l : List α)
    {idx r : ℕ} (hidx : idx < l.length) (hr : r < (f l[idx]).length) :
    ((l.map f).flatten)[blockOffset f l idx + r]'(by
      have := blockOffset_add_le f l hidx; omega) = (f l[idx])[r] := by
  have hflat : (l.map f).flatten =
      ((l.take idx).map f).flatten ++ (f l[idx] ++ ((l.drop (idx + 1)).map f).flatten) := by
    conv_lhs => rw [list_split_at_getElem l hidx]
    simp only [List.map_append, List.flatten_append, List.map_cons, List.flatten_cons]
  simp only [hflat, blockOffset]
  rw [List.getElem_append_right (by omega)]
  have hsub : ((l.take idx).map f).flatten.length + r -
      ((l.take idx).map f).flatten.length = r := by omega
  simp only [hsub]
  exact List.getElem_append_left hr

private lemma len_yVar_eq_one_of_subword {m n : ℕ+} {φ : ℕ → FreeSemigroup ℕ}
    {l : List ℕ} (hlen : l.length = 3 * m.1 + 8)
    (hy1 : ∀ k ≤ m.1 + 1,
      l[yFirstPos m k]'(by rw [hlen]; exact yFirstPos_lt_length m k) = yVar k)
    (hy2 : ∀ k ≤ m.1 + 1,
      l[ySecondPos m k]'(by rw [hlen]; exact ySecondPos_lt_length m k) = yVar k)
    {p : ℕ} (hp_bound : p + ((l.map fun a ↦ (φ a).toList).flatten).length ≤ 3 * n.1 + 8)
    (hget_W : ∀ {t' : ℕ} (ht' : t' < ((l.map fun a ↦ (φ a).toList).flatten).length),
      ((l.map fun a ↦ (φ a).toList).flatten)[t'] = wLetter n (p + t'))
    (k : ℕ) (hk : k ≤ m.1 + 1) :
    (φ (yVar k)).toList.length = 1 := by
  let f : ℕ → List ℕ := fun a ↦ (φ a).toList
  change p + ((l.map f).flatten).length ≤ 3 * n.1 + 8 at hp_bound
  change ∀ {t' : ℕ} (ht' : t' < ((l.map f).flatten).length),
    ((l.map f).flatten)[t'] = wLetter n (p + t') at hget_W
  have hf_pos (a : ℕ) : 1 ≤ (f a).length := List.length_pos_of_ne_nil (φ a).toList_ne_nil
  by_contra hne
  change ¬ (f (yVar k)).length = 1 at hne
  have hge2 : 2 ≤ (f (yVar k)).length := by have := hf_pos (yVar k); omega
  let idx₁ := yFirstPos m k
  let idx₂ := ySecondPos m k
  have hidx₁_lt : idx₁ < l.length := by rw [hlen]; exact yFirstPos_lt_length m k
  have hidx₂_lt : idx₂ < l.length := by rw [hlen]; exact ySecondPos_lt_length m k
  have hl1 : l[idx₁] = yVar k := hy1 k hk
  have hl2 : l[idx₂] = yVar k := hy2 k hk
  have hf_eq : f l[idx₁] = f l[idx₂] := congrArg f (hl1.trans hl2.symm)
  have hf1_ge2 : 2 ≤ (f l[idx₁]).length := by simpa [hl1] using hge2
  have hf2_ge2 : 2 ≤ (f l[idx₂]).length := by simpa [hl2] using hge2
  have hgap : idx₁ + 2 ≤ idx₂ := by
    simp only [idx₁, idx₂, yFirstPos, ySecondPos]; split_ifs <;> omega
  have hq₁_lt_q₂ : p + blockOffset f l idx₁ < p + blockOffset f l idx₂ := by
    have hb1 := blockOffset_succ f l hidx₁_lt
    have hb2 := blockOffset_mono f l (by omega : idx₁ + 1 ≤ idx₂) (by omega)
    have := hf_pos l[idx₁]
    omega
  have hb₁_add : blockOffset f l idx₁ + (f l[idx₁]).length ≤ ((l.map f).flatten).length :=
    blockOffset_add_le f l hidx₁_lt
  have hb₂_add : blockOffset f l idx₂ + (f l[idx₂]).length ≤ ((l.map f).flatten).length :=
    blockOffset_add_le f l hidx₂_lt
  have hq₁_bound : (p + blockOffset f l idx₁) + 1 < 3 * n.1 + 8 := by omega
  have hq₂_bound : (p + blockOffset f l idx₂) + 1 < 3 * n.1 + 8 := by omega
  have e0 : wLetter n (p + blockOffset f l idx₁) = wLetter n (p + blockOffset f l idx₂) := by
    have g1 := getElem_flatten_blockOffset f l hidx₁_lt (r := 0) (by omega)
    have g2 := getElem_flatten_blockOffset f l hidx₂_lt (r := 0) (by omega)
    simp only [Nat.add_zero] at g1 g2
    rw [← hget_W (by omega), ← hget_W (by omega), g1, g2]
    simp only [hf_eq]
  have e1 : wLetter n ((p + blockOffset f l idx₁) + 1) =
      wLetter n ((p + blockOffset f l idx₂) + 1) := by
    have g1 := getElem_flatten_blockOffset f l hidx₁_lt (r := 1) (by omega)
    have g2 := getElem_flatten_blockOffset f l hidx₂_lt (r := 1) (by omega)
    have a1 : p + (blockOffset f l idx₁ + 1) = (p + blockOffset f l idx₁) + 1 := by omega
    have a2 : p + (blockOffset f l idx₂ + 1) = (p + blockOffset f l idx₂) + 1 := by omega
    rw [← a1, ← a2, ← hget_W (by omega), ← hget_W (by omega), g1, g2]
    simp only [hf_eq]
  have heq_idx := wLetter_two_inj n hq₁_bound hq₂_bound e0 e1
  omega

private lemma yVar_pos_of_subword {m n : ℕ+} {φ : ℕ → FreeSemigroup ℕ}
    {l : List ℕ} (hlen : l.length = 3 * m.1 + 8)
    (hy1 : ∀ k ≤ m.1 + 1,
      l[yFirstPos m k]'(by rw [hlen]; exact yFirstPos_lt_length m k) = yVar k)
    (hy2 : ∀ k ≤ m.1 + 1,
      l[ySecondPos m k]'(by rw [hlen]; exact ySecondPos_lt_length m k) = yVar k)
    {p : ℕ} (hp_bound : p + ((l.map fun a ↦ (φ a).toList).flatten).length ≤ 3 * n.1 + 8)
    (hget_W : ∀ {t' : ℕ} (ht' : t' < ((l.map fun a ↦ (φ a).toList).flatten).length),
      ((l.map fun a ↦ (φ a).toList).flatten)[t'] = wLetter n (p + t'))
    (k : ℕ) :
    ∃ s : ℕ, k ≤ m.1 + 1 →
      s ≤ n.1 + 1 ∧
      p + blockOffset (fun a ↦ (φ a).toList) l (yFirstPos m k) = yFirstPos n s ∧
      p + blockOffset (fun a ↦ (φ a).toList) l (ySecondPos m k) = ySecondPos n s := by
  by_cases hk : k ≤ m.1 + 1
  · let f : ℕ → List ℕ := fun a ↦ (φ a).toList
    change p + ((l.map f).flatten).length ≤ 3 * n.1 + 8 at hp_bound
    change ∀ {t' : ℕ} (ht' : t' < ((l.map f).flatten).length),
      ((l.map f).flatten)[t'] = wLetter n (p + t') at hget_W
    have hf_pos (a : ℕ) : 1 ≤ (f a).length := List.length_pos_of_ne_nil (φ a).toList_ne_nil
    let idx₁ := yFirstPos m k
    let idx₂ := ySecondPos m k
    have hidx₁_lt : idx₁ < l.length := by rw [hlen]; exact yFirstPos_lt_length m k
    have hidx₂_lt : idx₂ < l.length := by rw [hlen]; exact ySecondPos_lt_length m k
    have hl1 : l[idx₁] = yVar k := hy1 k hk
    have hl2 : l[idx₂] = yVar k := hy2 k hk
    have hf_eq : f l[idx₁] = f l[idx₂] := congrArg f (hl1.trans hl2.symm)
    have hf1_pos : 1 ≤ (f l[idx₁]).length := hf_pos l[idx₁]
    have hf2_pos : 1 ≤ (f l[idx₂]).length := hf_pos l[idx₂]
    have hq₁_lt_q₂ : p + blockOffset f l idx₁ < p + blockOffset f l idx₂ := by
      have hgap : idx₁ + 1 ≤ idx₂ := by
        simp only [idx₁, idx₂, yFirstPos, ySecondPos]; split_ifs <;> omega
      have hb1 := blockOffset_succ f l hidx₁_lt
      have hb2 := blockOffset_mono f l hgap (by omega)
      omega
    have hb₁_add : blockOffset f l idx₁ + (f l[idx₁]).length ≤ ((l.map f).flatten).length :=
      blockOffset_add_le f l hidx₁_lt
    have hb₂_add : blockOffset f l idx₂ + (f l[idx₂]).length ≤ ((l.map f).flatten).length :=
      blockOffset_add_le f l hidx₂_lt
    have hq₁_bound : p + blockOffset f l idx₁ < 3 * n.1 + 8 := by omega
    have hq₂_bound : p + blockOffset f l idx₂ < 3 * n.1 + 8 := by omega
    have h_same : wLetter n (p + blockOffset f l idx₁) =
        wLetter n (p + blockOffset f l idx₂) := by
      have g1 := getElem_flatten_blockOffset f l hidx₁_lt (r := 0) (by omega)
      have g2 := getElem_flatten_blockOffset f l hidx₂_lt (r := 0) (by omega)
      simp only [Nat.add_zero] at g1 g2
      rw [← hget_W (by omega), ← hget_W (by omega), g1, g2]
      simp only [hf_eq]
    rcases wLetter_trichotomy n hq₁_bound with ⟨s, hs, hw1, hpos1⟩ | ⟨r, hw1⟩
    · have hw2 : wLetter n (p + blockOffset f l idx₂) = yVar s := h_same.symm.trans hw1
      obtain ⟨_, hpos2⟩ := (wLetter_eq_yVar_iff n hq₂_bound s).mp hw2
      have hlt_s : yFirstPos n s < ySecondPos n s := by
        simp only [yFirstPos, ySecondPos]; split_ifs <;> omega
      rcases hpos1 with h1' | h1' <;> rcases hpos2 with h2' | h2'
      · omega
      · exact ⟨s, fun _ ↦ ⟨hs, h1', h2'⟩⟩
      · omega
      · omega
    · exfalso
      have hw2 : wLetter n (p + blockOffset f l idx₂) = xVar r := h_same.symm.trans hw1
      have heq_idx := wLetter_eq_xVar_inj n hq₁_bound hq₂_bound hw1 hw2
      omega
  · exact ⟨0, fun h ↦ (hk h).elim⟩

private lemma isWordFree_wWord_aux {m n : ℕ+} (hmn : m ≠ n) (u : FreeSemigroup ℕ)
    (hlen : u.toList.length = 3 * m.1 + 8)
    (hy1 : ∀ k ≤ m.1 + 1,
      u.toList[yFirstPos m k]'(by rw [hlen]; exact yFirstPos_lt_length m k) = yVar k)
    (hy2 : ∀ k ≤ m.1 + 1,
      u.toList[ySecondPos m k]'(by rw [hlen]; exact ySecondPos_lt_length m k) = yVar k) :
    IsWordFree u (wWord n) := by
  rw [isWordFree_iff]
  intro φ hsub
  rw [FreeSemigroup.isSubword_iff, toList_wWord, toList_lift_freeSemigroup] at hsub
  obtain ⟨s, t, hst⟩ := hsub
  let f : ℕ → List ℕ := fun a ↦ (φ a).toList
  let l := u.toList
  let p := s.length
  have hf_pos (a : ℕ) : 1 ≤ (f a).length := List.length_pos_of_ne_nil (φ a).toList_ne_nil
  have hp_bound : p + ((l.map f).flatten).length ≤ 3 * n.1 + 8 := by
    have hlenW := congrArg List.length hst
    simp only [List.length_append, length_wWordList] at hlenW
    change s.length + ((l.map f).flatten).length + t.length = 3 * n.1 + 8 at hlenW
    omega
  have hget_W {t' : ℕ} (ht' : t' < ((l.map f).flatten).length) :
      ((l.map f).flatten)[t'] = wLetter n (p + t') := by
    have hidx : p + t' < (wWordList n).length := by rw [length_wWordList]; omega
    have hst' : s ++ ((l.map f).flatten ++ t) = wWordList n := by
      rw [← List.append_assoc]; exact hst
    have heq : (s ++ ((l.map f).flatten ++ t))[p + t']'(by rw [hst']; exact hidx) =
        (wWordList n)[p + t']'hidx := by
      simp only [hst']
    rw [List.getElem_append_right (by omega)] at heq
    have hsub : p + t' - s.length = t' := by simp only [p, Nat.add_sub_cancel_left]
    simp only [hsub] at heq
    rw [List.getElem_append_left ht'] at heq
    exact heq.trans (getElem_wWordList n (p + t') (by omega))
  have h_len_y := len_yVar_eq_one_of_subword hlen hy1 hy2 hp_bound hget_W
  have h_pos_y := yVar_pos_of_subword hlen hy1 hy2 hp_bound hget_W
  choose sv hsv using h_pos_y
  have hs_step (k : ℕ) (hk : k < m.1 + 1) : sv (k + 1) = sv k + 1 := by
    have hadj : yFirstPos m (k + 1) = ySecondPos m k + 1 := by
      simp only [yFirstPos, ySecondPos]; split_ifs <;> omega
    have hidx_lt : ySecondPos m k < l.length := by
      rw [hlen]; exact ySecondPos_lt_length m (k)
    have hbo : blockOffset f l (yFirstPos m (k + 1)) = blockOffset f l (ySecondPos m k) + 1 := by
      rw [hadj, blockOffset_succ f l hidx_lt, hy2 k (by omega), h_len_y k (by omega)]
    have h1_pos : p + blockOffset f l (yFirstPos m (k + 1)) = yFirstPos n (sv (k + 1)) :=
      (hsv (k + 1) (by omega)).2.1
    have h2_pos : p + blockOffset f l (ySecondPos m k) = ySecondPos n (sv k) :=
      (hsv k (by omega)).2.2
    have heq : yFirstPos n (sv (k + 1)) = ySecondPos n (sv k) + 1 := by omega
    have hsk_le := (hsv k (by omega)).1
    have hsk1_le := (hsv (k + 1) (by omega)).1
    simp only [yFirstPos, ySecondPos] at heq
    split_ifs at heq <;> omega
  have hs_eq (k : ℕ) (hk : k ≤ m.1 + 1) : sv k = sv 0 + k := by
    induction k with
    | zero => simp
    | succ k ih => rw [hs_step k (by omega), ih (by omega)]; omega
  have hs0 : sv 0 = 0 := by
    have hdiff : 3 ≤ ySecondPos n (sv 0) - yFirstPos n (sv 0) := by
      have h0 : yFirstPos m 0 = 0 := rfl
      have h3 : ySecondPos m 0 = 3 := rfl
      have hb0 : blockOffset f l 0 = 0 := rfl
      have hb1 : blockOffset f l 1 = blockOffset f l 0 + (f l[0]).length :=
        blockOffset_succ f l (idx := 0) (by rw [hlen]; omega)
      have hb2 : blockOffset f l 2 = blockOffset f l 1 + (f l[1]).length :=
        blockOffset_succ f l (idx := 1) (by rw [hlen]; omega)
      have hb3 : blockOffset f l 3 = blockOffset f l 2 + (f l[2]).length :=
        blockOffset_succ f l (idx := 2) (by rw [hlen]; omega)
      have hf0 := hf_pos l[0]
      have hf1 := hf_pos l[1]
      have hf2 := hf_pos l[2]
      have hp1 : p + blockOffset f l 0 = yFirstPos n (sv 0) := by
        simpa [h0] using (hsv 0 (by omega)).2.1
      have hp2 : p + blockOffset f l 3 = ySecondPos n (sv 0) := by
        simpa [h3] using (hsv 0 (by omega)).2.2
      omega
    have hs1_le := (hsv 1 (by omega)).1
    have hs1_eq := hs_eq 1 (by omega)
    have hs0_le := (hsv 0 (by omega)).1
    simp only [yFirstPos, ySecondPos] at hdiff
    split_ifs at hdiff <;> omega
  have hsm1 : sv (m.1 + 1) = n.1 + 1 := by
    have hdiff : 3 ≤ ySecondPos n (sv (m.1 + 1)) - yFirstPos n (sv (m.1 + 1)) := by
      let i0 := yFirstPos m (m.1 + 1)
      have hi0 : i0 = 3 * m.1 + 4 := by dsimp [i0]; exact yFirstPos_last m
      have hi3 : ySecondPos m (m.1 + 1) = i0 + 3 := by rw [ySecondPos_last m, hi0]
      have hb1 : blockOffset f l (i0 + 1) = blockOffset f l i0 + (f l[i0]).length :=
        blockOffset_succ f l (idx := i0) (by rw [hlen, hi0]; omega)
      have hb2 : blockOffset f l (i0 + 2) = blockOffset f l (i0 + 1) + (f l[i0 + 1]).length :=
        blockOffset_succ f l (idx := i0 + 1) (by rw [hlen, hi0]; omega)
      have hb3 : blockOffset f l (i0 + 3) = blockOffset f l (i0 + 2) + (f l[i0 + 2]).length :=
        blockOffset_succ f l (idx := i0 + 2) (by rw [hlen, hi0]; omega)
      have hf0 := hf_pos l[i0]
      have hf1 := hf_pos l[i0 + 1]
      have hf2 := hf_pos l[i0 + 2]
      have hp1 : p + blockOffset f l i0 = yFirstPos n (sv (m.1 + 1)) :=
        (hsv (m.1 + 1) le_rfl).2.1
      have hp2 : p + blockOffset f l (i0 + 3) = ySecondPos n (sv (m.1 + 1)) := by
        simpa [hi3] using (hsv (m.1 + 1) le_rfl).2.2
      omega
    have hsm_le := (hsv (m.1 + 1) le_rfl).1
    have hsm_val := hs_eq (m.1 + 1) le_rfl
    simp only [yFirstPos, ySecondPos] at hdiff
    split_ifs at hdiff <;> omega
  have hval := hs_eq (m.1 + 1) le_rfl
  exact hmn (Subtype.ext (by omega))

/-- For distinct `m ≠ n`, `wWord n` is `wWord m`-free (Lemma 3.1). -/
theorem wWord_isWordFree {m n : ℕ+} (hmn : m ≠ n) : IsWordFree (wWord m) (wWord n) :=
  isWordFree_wWord_aux hmn (wWord m) (by rw [toList_wWord, length_wWordList])
    (fun k hk ↦ by
      simp only [toList_wWord, getElem_wWordList m (yFirstPos m k) (yFirstPos_lt_length m k)]
      exact wLetter_yFirstPos m hk)
    (fun k hk ↦ by
      simp only [toList_wWord, getElem_wWordList m (ySecondPos m k) (ySecondPos_lt_length m k)]
      exact wLetter_ySecondPos m hk)

/-- For distinct `m ≠ n`, `wWord n` is `wWord' m`-free (Lemma 3.2). -/
theorem wWord'_isWordFree {m n : ℕ+} (hmn : m ≠ n) : IsWordFree (wWord' m) (wWord n) :=
  isWordFree_wWord_aux hmn (wWord' m) (by rw [toList_wWord', length_wWordList'])
    (fun k hk ↦ by
      simp only [toList_wWord', getElem_wWordList' m (yFirstPos m k) (yFirstPos_lt_length m k)]
      exact wLetter'_yFirstPos m hk)
    (fun k hk ↦ by
      simp only [toList_wWord', getElem_wWordList' m (ySecondPos m k) (ySecondPos_lt_length m k)]
      exact wLetter'_ySecondPos m hk)

/-- The sequence `{wWord n}_{n : ℕ+}` is pairwise word-free. -/
theorem pairwiseWordFree_wWord : PairwiseWordFree wWord :=
  fun _ _ hij ↦ wWord_isWordFree hij.symm

private def wWordTail (m : ℕ+) : FreeSemigroup ℕ :=
  FreeSemigroup.ofList
    ([yVar 0] ++ midBlocksList m.1 ++
      [yVar (m.1 + 1), xVar (m.1 + 3), xVar (m.1 + 4), yVar (m.1 + 1)])
    (by simp)

private lemma wWord_eq_mul_tail (m : ℕ+) :
    wWord m = FreeSemigroup.of (yVar 0) * FreeSemigroup.of (xVar 1) *
      FreeSemigroup.of (xVar 2) * wWordTail m := by
  apply FreeSemigroup.toList_injective
  simp [wWordTail, wWordList_def]

private lemma wWord'_eq_mul_tail (m : ℕ+) :
    wWord' m = FreeSemigroup.of (yVar 0) * FreeSemigroup.of (xVar 2) *
      FreeSemigroup.of (xVar 1) * wWordTail m := by
  apply FreeSemigroup.toList_injective
  simp [wWordTail, wWordList'_def]

/-- `S7` satisfies the ai-semiring identity `wWord m ≈ wWord' m` for every `m : ℕ+`. -/
theorem s7_satisfies_wWord_eq_wWord' (m : ℕ+) :
    SatisfiesEquation S7 (wWord m).toTerm (wWord' m).toTerm := by
  intro v
  simp only [FreeSemigroup.realize_toTerm, wWord_eq_mul_tail, wWord'_eq_mul_tail, map_mul,
    FreeSemigroup.lift_of]
  rw [mul_assoc (v (yVar 0)) (v (xVar 1)) (v (xVar 2)),
    S7.mul_comm (v (xVar 1)) (v (xVar 2)),
    ← mul_assoc (v (yVar 0)) (v (xVar 2)) (v (xVar 1))]

/-- `S7` satisfies the semigroup identity `wWord m ≈ wWord' m` for every `m : ℕ+`. -/
theorem s7_satisfies_semigroup_wWord_eq_wWord' (m : ℕ+) :
    SatisfiesEquation S7 (semigroupWordTerm (wWord m)) (semigroupWordTerm (wWord' m)) := by
  intro v
  simp only [realize_semigroupWordTerm, wWord_eq_mul_tail, wWord'_eq_mul_tail, map_mul,
    FreeSemigroup.lift_of]
  rw [mul_assoc (v (yVar 0)) (v (xVar 1)) (v (xVar 2)),
    S7.mul_comm (v (xVar 1)) (v (xVar 2)),
    ← mul_assoc (v (yVar 0)) (v (xVar 2)) (v (xVar 1))]

private lemma lift_flatWordSemiring_letter_val {α : Type*} (W : Set (FreeSemigroup α))
    (u : FreeSemigroup α) :
    FreeSemigroup.lift
      (fun a ↦ @dite _ (FreeSemigroup.of a ∈ wordSubwords W) (Classical.propDecidable _)
        (fun ha ↦ FlatWordSemiring.word (FreeSemigroup.of a) ha) (fun _ ↦ 0)) u =
    @dite _ (u ∈ wordSubwords W) (Classical.propDecidable _)
      (fun hu ↦ FlatWordSemiring.word u hu) (fun _ ↦ 0) := by
  classical
  have hu : u = FreeSemigroup.ofList u.toList u.toList_ne_nil :=
    (FreeSemigroup.ofList_toList u).symm
  rw [hu]
  generalize u.toList = l, u.toList_ne_nil = hl
  induction l with
  | nil => exact (hl rfl).elim
  | cons a t ih =>
    cases t with
    | nil =>
      rw [← show FreeSemigroup.of a = FreeSemigroup.ofList [a] hl from rfl,
        FreeSemigroup.lift_of]
    | cons b s =>
      have hmul : FreeSemigroup.ofList (a :: b :: s) hl =
          FreeSemigroup.of a * FreeSemigroup.ofList (b :: s) (List.cons_ne_nil b s) :=
        FreeSemigroup.toList_injective (by simp)
      rw [hmul, map_mul, FreeSemigroup.lift_of, ih (List.cons_ne_nil b s)]
      by_cases ha : FreeSemigroup.of a ∈ wordSubwords W <;>
        by_cases ht : FreeSemigroup.ofList (b :: s) (List.cons_ne_nil b s) ∈ wordSubwords W
      · simp only [ha, ht, ↓reduceDIte]
        by_cases hat : FreeSemigroup.of a *
            FreeSemigroup.ofList (b :: s) (List.cons_ne_nil b s) ∈ wordSubwords W
        · simp only [hat, ↓reduceDIte]
          exact FlatWordSemiring.mul_word_word_of_mem ha ht hat
        · simp only [hat, ↓reduceDIte]
          exact FlatWordSemiring.mul_word_word_of_notMem ha ht hat
      · simp only [ha, ht, ↓reduceDIte, mul_zero]
        have hnot : FreeSemigroup.of a *
            FreeSemigroup.ofList (b :: s) (List.cons_ne_nil b s) ∉ wordSubwords W := by
          rintro ⟨w, hw, hsub⟩
          exact ht ⟨w, hw, (FreeSemigroup.IsSubword.right_of_mul _ _).trans hsub⟩
        simp [hnot]
      · simp only [ha, ht, ↓reduceDIte, zero_mul]
        have hnot : FreeSemigroup.of a *
            FreeSemigroup.ofList (b :: s) (List.cons_ne_nil b s) ∉ wordSubwords W := by
          rintro ⟨w, hw, hsub⟩
          exact ha ⟨w, hw, (FreeSemigroup.IsSubword.left_of_mul _ _).trans hsub⟩
        simp [hnot]
      · simp only [ha, ht, ↓reduceDIte, zero_mul]
        have hnot : FreeSemigroup.of a *
            FreeSemigroup.ofList (b :: s) (List.cons_ne_nil b s) ∉ wordSubwords W := by
          rintro ⟨w, hw, hsub⟩
          exact ha ⟨w, hw, (FreeSemigroup.IsSubword.left_of_mul _ _).trans hsub⟩
        simp [hnot]

private lemma lift_wWord_eq_wWord'_ne (m : ℕ+) :
    let W : Set (FreeSemigroup ℕ) := {wWord m}
    let v : ℕ → FlatWordSemiring W := fun a ↦
      @dite _ (FreeSemigroup.of a ∈ wordSubwords W) (Classical.propDecidable _)
        (fun ha ↦ FlatWordSemiring.word (FreeSemigroup.of a) ha) (fun _ ↦ 0)
    FreeSemigroup.lift v (wWord m) ≠ FreeSemigroup.lift v (wWord' m) := by
  classical
  intro W v heq
  rw [lift_flatWordSemiring_letter_val, lift_flatWordSemiring_letter_val] at heq
  have hm_mem : wWord m ∈ wordSubwords W := subset_wordSubwords W rfl
  have hm'_notMem : wWord' m ∉ wordSubwords W := by
    rintro ⟨w, rfl, hsub⟩
    rw [FreeSemigroup.isSubword_iff] at hsub
    have hlen : (wWord' m).toList.length = (wWord m).toList.length := by
      simp [length_wWordList, length_wWordList']
    have hlist := hsub.eq_of_length hlen
    exact wWord_ne_wWord' m (FreeSemigroup.toList_injective hlist).symm
  simp only [hm_mem, hm'_notMem, ↓reduceDIte] at heq
  exact FlatWordSemiring.word_ne_zero (wWord m) hm_mem heq

/-- `FlatWordSemiring {wWord m}` does not satisfy `wWord m ≈ wWord' m` (Lemma 3.2). -/
theorem flatWordSemiring_not_satisfies_wWord_eq_wWord' (m : ℕ+) :
    ¬ SatisfiesEquation (FlatWordSemiring ({wWord m} : Set (FreeSemigroup ℕ)))
      (wWord m).toTerm (wWord' m).toTerm := fun hsat ↦
  lift_wWord_eq_wWord'_ne m (by
    simpa only [FreeSemigroup.realize_toTerm] using hsat _)

/-- `FlatWordSemiring {wWord m}` does not satisfy the semigroup identity `wWord m ≈ wWord' m`. -/
theorem flatWordSemiring_not_satisfies_semigroup_wWord_eq_wWord' (m : ℕ+) :
    ¬ SatisfiesEquation (FlatWordSemiring ({wWord m} : Set (FreeSemigroup ℕ)))
      (semigroupWordTerm (wWord m)) (semigroupWordTerm (wWord' m)) := fun hsat ↦
  lift_wWord_eq_wWord'_ne m (by
    simpa only [realize_semigroupWordTerm] using hsat _)

end WWordCombinatorics

end Papers.arxiv_2601_07116
