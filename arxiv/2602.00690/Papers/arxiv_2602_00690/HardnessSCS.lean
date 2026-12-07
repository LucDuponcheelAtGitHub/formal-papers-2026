module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rosenke, Mark Scheibner,
   "Fanciful Figurines flip Free Flood-It -- Polynomial-Time Miniature Painting on Co-gem-free
   Graphs", arXiv:2602.00690 (v1), https://arxiv.org/abs/2602.00690. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2602_00690.HardnessSCSDefs

import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction

/-!
# `NP`-Hardness of 3-Symbol No-Repeat Shortest Common Supersequence (SCS)

This module proves unconditionally under standard Lean axioms that the unary-budgeted 3-symbol
no-repeat Shortest Common Supersequence problem (`NoRepeatThreeSCSLang`) is `NP`-hard by verifying
the exactness of the polynomial-time reduction `oneInThreeToSCS` from
`Cslib.Complexity.PositiveOneInExactThreeSAT` (`PositiveOneInExactThreeSAT_npComplete`).

## Main results

* `noRepeatThreeSCS_npHard`: `NoRepeatThreeSCSLang` is `NP`-hard under `encNoRepeatThreeSCS`.
-/

public section

namespace Papers.arxiv_2602_00690

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

section SCSHardness

private def blockWord (val : Bool) : List ℕ := if val then [0, 1] else [1, 0]

private def backboneRange (b : ℕ → Bool) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | start, 1 => blockWord (b start)
  | start, len + 2 => blockWord (b start) ++ [2] ++ backboneRange b (start + 1) (len + 1)

private theorem count2_scsAlt02 (t : ℕ) : (scsAlt02 t).count 2 = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [scsAlt02_succ]; simp [ih]

private theorem count0_scsAlt02 (t : ℕ) : (scsAlt02 t).count 0 = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [scsAlt02_succ]; simp [ih]

private theorem count2_scsAlt12 (t : ℕ) : (scsAlt12 t).count 2 = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [scsAlt12_succ]; simp [ih]

private theorem count1_scsAlt12 (t : ℕ) : (scsAlt12 t).count 1 = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [scsAlt12_succ]; simp [ih]

private theorem count2_scsAlt20 (t : ℕ) : (scsAlt20 t).count 2 = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [scsAlt20_succ]; simp [ih]

private theorem count2_scsMid2 (t : ℕ) (ht : 1 ≤ t) : (scsMid2 t).count 2 = t := by
  rw [scsMid2_eq_cons, List.count_cons_self, count2_scsAlt02]
  omega

private theorem mem_scsAlt02_lt3 (t : ℕ) : ∀ c ∈ scsAlt02 t, c < 3 := by
  induction t with
  | zero => intro c hc; simp at hc
  | succ t ih =>
    intro c hc
    rw [scsAlt02_succ] at hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · omega
    · rcases List.mem_cons.mp hc' with rfl | hc''
      · omega
      · exact ih c hc''

private theorem mem_scsAlt12_lt3 (t : ℕ) : ∀ c ∈ scsAlt12 t, c < 3 := by
  induction t with
  | zero => intro c hc; simp at hc
  | succ t ih =>
    intro c hc
    rw [scsAlt12_succ] at hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · omega
    · rcases List.mem_cons.mp hc' with rfl | hc''
      · omega
      · exact ih c hc''

private theorem mem_scsAlt20_lt3 (t : ℕ) : ∀ c ∈ scsAlt20 t, c < 3 := by
  induction t with
  | zero => intro c hc; simp at hc
  | succ t ih =>
    intro c hc
    rw [scsAlt20_succ] at hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · omega
    · rcases List.mem_cons.mp hc' with rfl | hc''
      · omega
      · exact ih c hc''

-- Non-dependent `NoAdjEq` characterization via `getLast?` and `head?`.
private def NoAdjEq (l : List ℕ) : Prop :=
  ∀ i (hi : i + 1 < l.length), l[i] ≠ l[i + 1]

private theorem noAdjEq_append {l₁ l₂ : List ℕ} (h₁ : NoAdjEq l₁) (h₂ : NoAdjEq l₂)
    (hmid : ∀ x y, l₁.getLast? = some x → l₂.head? = some y → x ≠ y) :
    NoAdjEq (l₁ ++ l₂) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i + 1 < l₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact h₁ i hlt
  · by_cases heq : i + 1 = l₁.length
    · have hi1 : i < l₁.length := by omega
      have h2pos : 0 < l₂.length := by omega
      rw [List.getElem_append_left hi1, List.getElem_append_right (by omega)]
      have hlast : l₁.getLast? = some (l₁[i]'hi1) := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        congr 1; congr 1; omega
      have hhead : l₂.head? = some (l₂[0]'h2pos) := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h2pos]
      have hsub : i + 1 - l₁.length = 0 := by omega
      have hget2 : l₂[i + 1 - l₁.length]'(by omega) = l₂[0]'h2pos := by simp [hsub]
      rw [hget2]
      exact hmid _ _ hlast hhead
    · have hge : l₁.length ≤ i := by omega
      rw [List.getElem_append_right hge, List.getElem_append_right (by omega)]
      have hsub : i + 1 - l₁.length = (i - l₁.length) + 1 := by omega
      simpa [hsub] using h₂ (i - l₁.length) (by omega)

private theorem noAdjEq_scsAlt02 (t : ℕ) : NoAdjEq (scsAlt02 t) := by
  induction t with
  | zero => intro i hi; simp at hi
  | succ t ih =>
    rw [scsAlt02_succ]
    intro i hi
    cases i with
    | zero => simp
    | succ i' =>
      cases i' with
      | zero =>
        cases t with
        | zero => simp at hi
        | succ t' =>
          have h := scsAlt02_succ t'
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          have h0 : (scsAlt02 (t' + 1))[0]'(by simpa using hi) = 0 := by simp [h]
          rw [h0]; decide
      | succ i'' => exact ih i'' (by simpa using hi)

private theorem noAdjEq_scsAlt12 (t : ℕ) : NoAdjEq (scsAlt12 t) := by
  induction t with
  | zero => intro i hi; simp at hi
  | succ t ih =>
    rw [scsAlt12_succ]
    intro i hi
    cases i with
    | zero => simp
    | succ i' =>
      cases i' with
      | zero =>
        cases t with
        | zero => simp at hi
        | succ t' =>
          have h := scsAlt12_succ t'
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          have h0 : (scsAlt12 (t' + 1))[0]'(by simpa using hi) = 1 := by simp [h]
          rw [h0]; decide
      | succ i'' => exact ih i'' (by simpa using hi)

private theorem noAdjEq_scsAlt20 (t : ℕ) : NoAdjEq (scsAlt20 t) := by
  induction t with
  | zero => intro i hi; simp at hi
  | succ t ih =>
    rw [scsAlt20_succ]
    intro i hi
    cases i with
    | zero => simp
    | succ i' =>
      cases i' with
      | zero =>
        cases t with
        | zero => simp at hi
        | succ t' =>
          have h := scsAlt20_succ t'
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          have h0 : (scsAlt20 (t' + 1))[0]'(by simpa using hi) = 2 := by simp [h]
          rw [h0]; decide
      | succ i'' => exact ih i'' (by simpa using hi)

private theorem getLast?_scsAlt02 (t : ℕ) :
    (scsAlt02 t).getLast? = if t = 0 then none else some 2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [scsAlt02_succ]
    cases t with
    | zero => rfl
    | succ t' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at ih ⊢
      simp [List.getLast?_cons, ih]

private theorem getLast?_scsAlt12 (t : ℕ) :
    (scsAlt12 t).getLast? = if t = 0 then none else some 2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [scsAlt12_succ]
    cases t with
    | zero => rfl
    | succ t' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at ih ⊢
      simp [List.getLast?_cons, ih]

private theorem head?_scsAlt02 (t : ℕ) :
    (scsAlt02 t).head? = if t = 0 then none else some 0 := by
  cases t with
  | zero => rfl
  | succ t' => simp [scsAlt02_succ]

private theorem head?_scsAlt20 (t : ℕ) :
    (scsAlt20 t).head? = if t = 0 then none else some 2 := by
  cases t with
  | zero => rfl
  | succ t' => simp [scsAlt20_succ]

private theorem noAdjEq_scsMid2 (t : ℕ) : NoAdjEq (scsMid2 t) := by
  rw [scsMid2_eq_cons]
  change NoAdjEq ([2] ++ scsAlt02 (t - 1))
  refine noAdjEq_append (by intro i hi; simp at hi) (noAdjEq_scsAlt02 (t - 1)) fun x y hx hy ↦ ?_
  rw [head?_scsAlt02] at hy
  simp only [List.getLast?_singleton, Option.some.injEq] at hx
  by_cases ht : t - 1 = 0
  · simp [ht] at hy
  · simp [ht] at hy; omega

private theorem getLast?_scsMid2 (t : ℕ) : (scsMid2 t).getLast? = some 2 := by
  rw [scsMid2_eq_cons]
  cases h : t - 1 with
  | zero => rfl
  | succ t' =>
    simp [List.getLast?_cons, getLast?_scsAlt02]

private theorem getLast?_append_of_some {l₁ l₂ : List ℕ} {x : ℕ} (h : l₂.getLast? = some x) :
    (l₁ ++ l₂).getLast? = some x := by
  rw [List.getLast?_append_of_ne_nil _ (by intro hnil; simp [hnil] at h), h]

private theorem isValid_u0 (N : ℕ) : IsValidNoRepeatThreeWord (scsAlt02 (N - 1) ++ [0]) := by
  rw [isValidNoRepeatThreeWord_iff]
  refine ⟨fun c hc ↦ ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hc with h | h
    · exact mem_scsAlt02_lt3 (N - 1) c h
    · simp at h; omega
  · refine noAdjEq_append (noAdjEq_scsAlt02 (N - 1)) (by intro i hi; simp at hi) fun x y hx hy ↦ ?_
    rw [getLast?_scsAlt02] at hx
    simp only [List.head?_cons, Option.some.injEq] at hy
    by_cases hN : N - 1 = 0
    · simp [hN] at hx
    · simp [hN] at hx; omega
  · intro hpos
    have hh : (scsAlt02 (N - 1) ++ [0]).head? = some 0 := by
      cases h : N - 1 with
      | zero => rfl
      | succ t => simp [scsAlt02_succ]
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos, Option.some.injEq] at hh
    omega

private theorem isValid_u1 (N : ℕ) : IsValidNoRepeatThreeWord (scsAlt12 (N - 1) ++ [1]) := by
  rw [isValidNoRepeatThreeWord_iff]
  refine ⟨fun c hc ↦ ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hc with h | h
    · exact mem_scsAlt12_lt3 (N - 1) c h
    · simp at h; omega
  · refine noAdjEq_append (noAdjEq_scsAlt12 (N - 1)) (by intro i hi; simp at hi) fun x y hx hy ↦ ?_
    rw [getLast?_scsAlt12] at hx
    simp only [List.head?_cons, Option.some.injEq] at hy
    by_cases hN : N - 1 = 0
    · simp [hN] at hx
    · simp [hN] at hx; omega
  · intro hpos
    have hh : (scsAlt12 (N - 1) ++ [1]).head? = some 1 := by
      cases h : N - 1 with
      | zero => rfl
      | succ t => simp [scsAlt12_succ]
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos, Option.some.injEq] at hh
    omega

private theorem isValid_scsPosClauseWord (N i j k : ℕ) :
    IsValidNoRepeatThreeWord (scsPosClauseWord N i j k) := by
  rw [isValidNoRepeatThreeWord_iff, scsPosClauseWord_eq_append]
  have h01_lt : ∀ c ∈ ([0, 1] : List ℕ), c < 3 := by decide
  have h01_ne : NoAdjEq [0, 1] := by
    intro r hr; have hr0 : r = 0 := by simp at hr; omega
    subst hr0; simp
  have hm_lt : ∀ t c, c ∈ scsMid2 t → c < 3 := fun t c hc ↦ by
    rw [scsMid2_eq_cons] at hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · omega
    · exact mem_scsAlt02_lt3 (t - 1) c hc'
  refine ⟨fun c hc ↦ ?_, ?_, ?_⟩
  · simp only [List.mem_append] at hc
    rcases hc with (((((h | h) | h) | h) | h) | h) | h
    · exact mem_scsAlt02_lt3 _ c h
    · exact h01_lt c h
    · exact hm_lt _ c h
    · exact h01_lt c h
    · exact hm_lt _ c h
    · exact h01_lt c h
    · exact mem_scsAlt20_lt3 _ c h
  · have h_a : NoAdjEq (scsAlt02 i ++ [0, 1]) :=
      noAdjEq_append (noAdjEq_scsAlt02 i) h01_ne fun x y hx hy ↦ by
        rw [getLast?_scsAlt02] at hx
        by_cases hi : i = 0
        · simp [hi] at hx
        · simp [hi] at hx hy; omega
    have h_b : NoAdjEq (scsAlt02 i ++ [0, 1] ++ scsMid2 (j - i - 1)) :=
      noAdjEq_append h_a (noAdjEq_scsMid2 _) fun x y hx hy ↦ by
        rw [getLast?_append_of_some (x := 1) rfl] at hx
        rw [head?_scsMid2] at hy; simp at hx hy; omega
    have h_c : NoAdjEq (scsAlt02 i ++ [0, 1] ++ scsMid2 (j - i - 1) ++ [0, 1]) :=
      noAdjEq_append h_b h01_ne fun x y hx hy ↦ by
        rw [getLast?_append_of_some (getLast?_scsMid2 _)] at hx; simp at hx hy; omega
    have h_d : NoAdjEq
        (scsAlt02 i ++ [0, 1] ++ scsMid2 (j - i - 1) ++ [0, 1] ++ scsMid2 (k - j - 1)) :=
      noAdjEq_append h_c (noAdjEq_scsMid2 _) fun x y hx hy ↦ by
        rw [getLast?_append_of_some (x := 1) rfl] at hx
        rw [head?_scsMid2] at hy; simp at hx hy; omega
    have h_e : NoAdjEq
        (scsAlt02 i ++ [0, 1] ++ scsMid2 (j - i - 1) ++ [0, 1] ++ scsMid2 (k - j - 1) ++
          [0, 1]) :=
      noAdjEq_append h_d h01_ne fun x y hx hy ↦ by
        rw [getLast?_append_of_some (getLast?_scsMid2 _)] at hx; simp at hx hy; omega
    exact noAdjEq_append h_e (noAdjEq_scsAlt20 _) fun x y hx hy ↦ by
      rw [getLast?_append_of_some (x := 1) rfl] at hx
      rw [head?_scsAlt20] at hy
      by_cases hnk : N - 1 - k = 0
      · simp [hnk] at hy
      · simp [hnk] at hx hy; omega
  · intro hpos
    have hh : (scsAlt02 i ++ [0, 1] ++ scsMid2 (j - i - 1) ++ [0, 1] ++ scsMid2 (k - j - 1) ++
        [0, 1] ++ scsAlt20 (N - 1 - k)).head? = some 0 := by
      cases i with
      | zero => simp
      | succ i' => simp [scsAlt02_succ]
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos, Option.some.injEq] at hh
    omega

private theorem isValid_scsNegClauseWord (N p q : ℕ) :
    IsValidNoRepeatThreeWord (scsNegClauseWord N p q) := by
  rw [isValidNoRepeatThreeWord_iff, scsNegClauseWord_eq_append]
  have h10_lt : ∀ c ∈ ([1, 0] : List ℕ), c < 3 := by decide
  have h10_ne : NoAdjEq [1, 0] := by
    intro r hr; have hr0 : r = 0 := by simp at hr; omega
    subst hr0; simp
  have hm_lt : ∀ t c, c ∈ scsMid2 t → c < 3 := fun t c hc ↦ by
    rw [scsMid2_eq_cons] at hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · omega
    · exact mem_scsAlt02_lt3 (t - 1) c hc'
  refine ⟨fun c hc ↦ ?_, ?_, ?_⟩
  · simp only [List.mem_append] at hc
    rcases hc with (((h | h) | h) | h) | h
    · exact mem_scsAlt02_lt3 _ c h
    · exact h10_lt c h
    · exact hm_lt _ c h
    · exact h10_lt c h
    · exact mem_scsAlt20_lt3 _ c h
  · have h_a : NoAdjEq (scsAlt02 p ++ [1, 0]) :=
      noAdjEq_append (noAdjEq_scsAlt02 p) h10_ne fun x y hx hy ↦ by
        rw [getLast?_scsAlt02] at hx
        by_cases hp : p = 0
        · simp [hp] at hx
        · simp [hp] at hx hy; omega
    have h_b : NoAdjEq (scsAlt02 p ++ [1, 0] ++ scsMid2 (q - p - 1)) :=
      noAdjEq_append h_a (noAdjEq_scsMid2 _) fun x y hx hy ↦ by
        rw [getLast?_append_of_some (x := 0) rfl] at hx
        rw [head?_scsMid2] at hy; simp at hx hy; omega
    have h_c : NoAdjEq (scsAlt02 p ++ [1, 0] ++ scsMid2 (q - p - 1) ++ [1, 0]) :=
      noAdjEq_append h_b h10_ne fun x y hx hy ↦ by
        rw [getLast?_append_of_some (getLast?_scsMid2 _)] at hx; simp at hx hy; omega
    exact noAdjEq_append h_c (noAdjEq_scsAlt20 _) fun x y hx hy ↦ by
      rw [getLast?_append_of_some (x := 0) rfl] at hx
      rw [head?_scsAlt20] at hy
      by_cases hnq : N - 1 - q = 0
      · simp [hnq] at hy
      · simp [hnq] at hx hy; omega
  · intro hpos
    have hh : (scsAlt02 p ++ [1, 0] ++ scsMid2 (q - p - 1) ++ [1, 0] ++
        scsAlt20 (N - 1 - q)).head? = some (if p = 0 then 1 else 0) := by
      cases p with
      | zero => simp
      | succ p' => simp [scsAlt02_succ]
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos, Option.some.injEq] at hh
    split_ifs at hh <;> omega

-- Backbone structural lemmas.

private theorem length_backboneRange (b : ℕ → Bool) (s : ℕ) :
    ∀ len, 1 ≤ len → (backboneRange b s len).length = 3 * len - 1 := by
  intro len hlen
  induction len generalizing s with
  | zero => omega
  | succ len ih =>
    cases len with
    | zero => simp [backboneRange, blockWord]; split_ifs <;> rfl
    | succ len' =>
      simp only [backboneRange, List.length_append, List.length_singleton]
      have hbw : (blockWord (b s)).length = 2 := by unfold blockWord; split_ifs <;> rfl
      have hrec := ih (s + 1) (Nat.succ_pos _)
      omega

private theorem mem_backboneRange_lt3 (b : ℕ → Bool) (s : ℕ) :
    ∀ len c, c ∈ backboneRange b s len → c < 3 := by
  intro len
  induction len generalizing s with
  | zero => intro c hc; simp [backboneRange] at hc
  | succ len ih =>
    cases len with
    | zero =>
      intro c hc; simp only [backboneRange, blockWord] at hc
      split_ifs at hc <;> simp at hc <;> omega
    | succ len' =>
      intro c hc
      simp only [backboneRange, List.mem_append, List.mem_singleton] at hc
      rcases hc with (h | rfl) | h
      · unfold blockWord at h; split_ifs at h <;> simp at h <;> omega
      · omega
      · exact ih (s + 1) c h

private theorem count2_backboneRange (b : ℕ → Bool) (s : ℕ) :
    ∀ len, 1 ≤ len → (backboneRange b s len).count 2 = len - 1 := by
  intro len hlen
  induction len generalizing s with
  | zero => omega
  | succ len ih =>
    cases len with
    | zero => unfold backboneRange blockWord; split_ifs <;> rfl
    | succ len' =>
      simp only [backboneRange, List.count_append]
      have hbw : (blockWord (b s)).count 2 = 0 := by unfold blockWord; split_ifs <;> rfl
      have hrec := ih (s + 1) (Nat.succ_pos _)
      simp only [hbw, List.count_singleton_self, hrec]; omega

private theorem backboneRange_split (b : ℕ → Bool) (s : ℕ) :
    ∀ r t, 1 ≤ r → 1 ≤ t →
      backboneRange b s (r + t) =
        backboneRange b s r ++ [2] ++ backboneRange b (s + r) t := by
  intro r
  induction r generalizing s with
  | zero => intro _ hr; omega
  | succ r ih =>
    intro t _ ht
    cases r with
    | zero =>
      cases t with
      | zero => omega
      | succ t' =>
        rw [show 0 + 1 + (t' + 1) = t' + 2 by omega]
        simp [backboneRange]
    | succ r' =>
      cases t with
      | zero => omega
      | succ t' =>
        have hlhs : backboneRange b s (r' + 2 + (t' + 1)) =
            blockWord (b s) ++ [2] ++ backboneRange b (s + 1) (r' + 1 + (t' + 1)) := by
          rw [show r' + 2 + (t' + 1) = (r' + 1 + t') + 2 by omega]
          simp only [backboneRange]
          congr 2
        rw [hlhs, ih (s + 1) (t' + 1) (Nat.succ_pos _) (Nat.succ_pos _)]
        simp only [backboneRange, List.append_assoc]
        congr 2; congr 2; congr 1; omega

private theorem sublist_scsAlt02_backbone (b : ℕ → Bool) (s : ℕ) :
    ∀ r, (scsAlt02 r).Sublist (backboneRange b s r ++ if r = 0 then [] else [2]) := by
  intro r
  induction r generalizing s with
  | zero => simp [backboneRange]
  | succ r ih =>
    have h0 : [0].Sublist (blockWord (b s)) := by
      unfold blockWord; cases b s <;> decide
    cases r with
    | zero =>
      rw [scsAlt02_succ, scsAlt02_zero]
      simp only [backboneRange, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact h0.append (List.Sublist.refl [2])
    | succ r' =>
      have hrec := ih (s + 1)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hrec ⊢
      rw [scsAlt02_succ]
      change ([0] ++ [2] ++ scsAlt02 (r' + 1)).Sublist _
      simp only [backboneRange, List.append_assoc]
      exact h0.append ((List.Sublist.refl [2]).append hrec)

private theorem sublist_scsAlt20_backbone (b : ℕ → Bool) (s : ℕ) :
    ∀ r, (scsAlt20 r).Sublist ((if r = 0 then [] else [2]) ++ backboneRange b s r) := by
  intro r
  induction r generalizing s with
  | zero => simp [backboneRange]
  | succ r ih =>
    have h0 : [0].Sublist (blockWord (b s)) := by
      unfold blockWord; cases b s <;> decide
    cases r with
    | zero =>
      rw [scsAlt20_succ, scsAlt20_zero]
      simp only [backboneRange, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact (List.Sublist.refl [2]).append h0
    | succ r' =>
      have hrec := ih (s + 1)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hrec ⊢
      rw [scsAlt20_succ]
      change ([2] ++ [0] ++ scsAlt20 (r' + 1)).Sublist _
      simp only [backboneRange, List.append_assoc]
      exact (List.Sublist.refl [2]).append (h0.append hrec)

private theorem sublist_u0_backbone (b : ℕ → Bool) (s : ℕ) :
    ∀ N, 1 ≤ N → (scsAlt02 (N - 1) ++ [0]).Sublist (backboneRange b s N) := by
  intro N hN
  cases N with
  | zero => omega
  | succ N' =>
    cases N' with
    | zero =>
      simp only [Nat.add_sub_cancel, scsAlt02_zero, List.nil_append, backboneRange]
      unfold blockWord; cases b s <;> decide
    | succ N'' =>
      have h0 : [0].Sublist (blockWord (b (s + (N'' + 1)))) := by
        unfold blockWord; cases b (s + (N'' + 1)) <;> decide
      have hsp := backboneRange_split b s (N'' + 1) 1 (Nat.succ_pos _) le_rfl
      have hadd : N'' + 1 + 1 = N'' + 2 := by omega
      rw [hadd] at hsp
      rw [hsp]
      have hpre := sublist_scsAlt02_backbone b s (N'' + 1)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hpre
      simpa [backboneRange] using hpre.append h0

private theorem sublist_u1_backbone (b : ℕ → Bool) (s : ℕ) :
    ∀ N, 1 ≤ N → (scsAlt12 (N - 1) ++ [1]).Sublist (backboneRange b s N) := by
  intro N hN
  induction N generalizing s with
  | zero => omega
  | succ N ih =>
    cases N with
    | zero =>
      simp only [Nat.add_sub_cancel, scsAlt12_zero, List.nil_append, backboneRange]
      unfold blockWord; cases b s <;> decide
    | succ N' =>
      have h1 : [1].Sublist (blockWord (b s)) := by
        unfold blockWord; cases b s <;> decide
      have hrec := ih (s + 1) (Nat.succ_pos _)
      simp only [Nat.add_sub_cancel] at hrec ⊢
      rw [scsAlt12_succ]
      change ([1] ++ [2] ++ (scsAlt12 N' ++ [1])).Sublist _
      simp only [backboneRange, List.append_assoc]
      exact h1.append ((List.Sublist.refl [2]).append hrec)

private theorem sublist_append_split {α : Type*} {w l₁ l₂ : List α} (h : w.Sublist (l₁ ++ l₂)) :
    ∃ w₁ w₂, w = w₁ ++ w₂ ∧ w₁.Sublist l₁ ∧ w₂.Sublist l₂ := by
  induction l₁ generalizing w with
  | nil => exact ⟨[], w, rfl, List.Sublist.slnil, h⟩
  | cons a as ih =>
    cases h with
    | cons _ h' =>
      obtain ⟨w₁, w₂, rfl, h1, h2⟩ := ih h'
      exact ⟨w₁, w₂, rfl, List.Sublist.cons a h1, h2⟩
    | cons_cons _ h' =>
      obtain ⟨w₁, w₂, rfl, h1, h2⟩ := ih h'
      exact ⟨a :: w₁, w₂, rfl, List.Sublist.cons_cons a h1, h2⟩

private theorem append_sublist_split {α : Type*} {u v l : List α} (h : (u ++ v).Sublist l) :
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ u.Sublist l₁ ∧ v.Sublist l₂ := by
  induction u generalizing l with
  | nil => exact ⟨[], l, rfl, List.Sublist.slnil, h⟩
  | cons a us ih =>
    induction l with
    | nil => cases h
    | cons x xs ihl =>
      cases h with
      | cons _ h' =>
        obtain ⟨l₁, l₂, hEq, h1, h2⟩ := ihl h'
        exact ⟨x :: l₁, l₂, by simp [hEq], List.Sublist.cons x h1, h2⟩
      | cons_cons _ h' =>
        obtain ⟨l₁, l₂, hEq, h1, h2⟩ := ih h'
        exact ⟨a :: l₁, l₂, by simp [hEq], List.Sublist.cons_cons a h1, h2⟩

/-- Any supersequence of `U_0` and `U_1` over `{0, 1, 2}` of length `≤ 3N - 1` is a backbone. -/
private theorem backbone_of_sublist_u0_u1 :
    ∀ (N : ℕ), 1 ≤ N → ∀ (seq : List ℕ),
      seq.length ≤ 3 * N - 1 →
      (∀ c ∈ seq, c < 3) →
      (scsAlt02 (N - 1) ++ [0]).Sublist seq →
      (scsAlt12 (N - 1) ++ [1]).Sublist seq →
      ∃ b : ℕ → Bool, seq = backboneRange b 0 N := by
  intro N hN seq hlen hlt3 hu0 hu1
  have hcount_sum : ∀ (l : List ℕ), (∀ c ∈ l, c < 3) →
      l.count 0 + l.count 1 + l.count 2 = l.length := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have hx : x < 3 := hl x List.mem_cons_self
      have hrec := ih fun c hc ↦ hl c (List.mem_cons_of_mem x hc)
      interval_cases x <;> simp <;> omega
  have hc0_ge : N ≤ seq.count 0 := by
    have := hu0.count_le 0
    simp only [List.count_append, count0_scsAlt02, List.count_singleton_self] at this
    omega
  have hc1_ge : N ≤ seq.count 1 := by
    have := hu1.count_le 1
    simp only [List.count_append, count1_scsAlt12, List.count_singleton_self] at this
    omega
  have hc2_ge : N - 1 ≤ seq.count 2 := by
    have := hu0.count_le 2
    simp only [List.count_append, count2_scsAlt02] at this
    have h20 : ([0] : List ℕ).count 2 = 0 := rfl
    omega
  have hsum := hcount_sum seq hlt3
  have hc0 : seq.count 0 = N := by omega
  have hc1 : seq.count 1 = N := by omega
  have hc2 : seq.count 2 = N - 1 := by omega
  have hgen : ∀ (k : ℕ), 1 ≤ k → ∀ (s : List ℕ),
      (∀ c ∈ s, c < 3) → s.count 0 = k → s.count 1 = k → s.count 2 = k - 1 →
      (scsAlt02 (k - 1) ++ [0]).Sublist s → (scsAlt12 (k - 1) ++ [1]).Sublist s →
      ∃ b : ℕ → Bool, s = backboneRange b 0 k := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ s hs h0 h1 h2 hs0 hs1
      cases k with
      | zero =>
        have hlen2 : s.length = 2 := by have := hcount_sum s hs; omega
        rcases s with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩
        · simp at hlen2
        · simp at hlen2
        · have hx : x < 3 := hs x List.mem_cons_self
          have hy : y < 3 := hs y (List.mem_cons_of_mem _ List.mem_cons_self)
          interval_cases x <;> interval_cases y <;> simp at h0 h1 h2
          · exact ⟨fun _ ↦ true, rfl⟩
          · exact ⟨fun _ ↦ false, rfl⟩
        · simp at hlen2
      | succ k' =>
        have h2mem : 2 ∈ s := List.count_pos_iff.mp (by omega)
        have hsplit2 : ∀ (l : List ℕ), 2 ∈ l → ∃ pre suf, l = pre ++ [2] ++ suf ∧ 2 ∉ pre := by
          intro l hl
          induction l with
          | nil => simp at hl
          | cons a as ihl =>
            by_cases ha : a = 2
            · subst ha; exact ⟨[], as, rfl, by simp⟩
            · obtain ⟨pre, suf, rfl, hnot⟩ := ihl (by
                rcases List.mem_cons.mp hl with rfl | h
                · exact (ha rfl).elim
                · exact h)
              exact ⟨a :: pre, suf, rfl, by simp [Ne.symm ha, hnot]⟩
        obtain ⟨pre, suf, rfl, h2not⟩ := hsplit2 s h2mem
        have hpre_c2 : pre.count 2 = 0 := List.count_eq_zero.mpr h2not
        have hsuf_c2 : suf.count 2 = k' := by
          simp only [List.count_append, List.count_singleton_self, hpre_c2] at h2; omega
        have hstrip : ∀ (a : ℕ) (tail : List ℕ), a ≠ 2 → tail.count 2 = k' →
            (a :: 2 :: tail).Sublist (pre ++ [2] ++ suf) →
            a ∈ pre ∧ tail.Sublist suf := by
          intro a tail ha htc hsub
          rw [List.append_assoc] at hsub
          obtain ⟨w₁, w₂, hEq, hw1, hw2⟩ := sublist_append_split hsub
          cases w₁ with
          | nil =>
            simp only [List.nil_append] at hEq
            rw [← hEq] at hw2
            cases hw2 with
            | cons _ hrest =>
              have hc := hrest.count_le 2
              simp only [List.append_eq, List.nil_append, List.count_cons, beq_iff_eq,
                ↓reduceIte, htc, hsuf_c2] at hc
              omega
            | cons_cons _ _ => exact (ha rfl).elim
          | cons x xs =>
            have hxa : x = a := (List.cons.inj hEq).1.symm
            subst hxa
            have hrest : 2 :: tail = xs ++ w₂ := (List.cons.inj hEq).2
            have ha_pre : x ∈ pre := hw1.subset List.mem_cons_self
            cases xs with
            | nil =>
              simp only [List.nil_append] at hrest
              rw [← hrest] at hw2
              cases hw2 with
              | cons _ hbad =>
                have hc := hbad.count_le 2
                simp only [List.append_eq, List.nil_append, List.count_cons_self,
                  htc, hsuf_c2] at hc
                omega
              | cons_cons _ ht_sub => exact ⟨ha_pre, ht_sub⟩
            | cons y ys =>
              have hy2 : y = 2 := (List.cons.inj hrest).1.symm
              subst hy2
              exact (h2not (hw1.subset (List.mem_cons_of_mem _ List.mem_cons_self))).elim
        have h0_split : 0 ∈ pre ∧ (scsAlt02 k' ++ [0]).Sublist suf := by
          have hs0' : (0 :: 2 :: (scsAlt02 k' ++ [0])).Sublist (pre ++ [2] ++ suf) := by
            simpa [scsAlt02_succ] using hs0
          exact hstrip 0 (scsAlt02 k' ++ [0]) (by decide) (by simp [count2_scsAlt02]) hs0'
        have h1_split : 1 ∈ pre ∧ (scsAlt12 k' ++ [1]).Sublist suf := by
          have hs1' : (1 :: 2 :: (scsAlt12 k' ++ [1])).Sublist (pre ++ [2] ++ suf) := by
            simpa [scsAlt12_succ] using hs1
          exact hstrip 1 (scsAlt12 k' ++ [1]) (by decide) (by simp [count2_scsAlt12]) hs1'
        have hpre_c0_ge : 1 ≤ pre.count 0 := List.count_pos_iff.mpr h0_split.1
        have hpre_c1_ge : 1 ≤ pre.count 1 := List.count_pos_iff.mpr h1_split.1
        have hsuf_c0_ge : k' + 1 ≤ suf.count 0 := by
          have := h0_split.2.count_le 0; simp [count0_scsAlt02] at this; omega
        have hsuf_c1_ge : k' + 1 ≤ suf.count 1 := by
          have := h1_split.2.count_le 1; simp [count1_scsAlt12] at this; omega
        simp only [List.count_append] at h0 h1
        have h2c0 : ([2] : List ℕ).count 0 = 0 := rfl
        have h2c1 : ([2] : List ℕ).count 1 = 0 := rfl
        have hpre_c0 : pre.count 0 = 1 := by omega
        have hpre_c1 : pre.count 1 = 1 := by omega
        have hsuf_c0 : suf.count 0 = k' + 1 := by omega
        have hsuf_c1 : suf.count 1 = k' + 1 := by omega
        have hpre_lt : ∀ c ∈ pre, c < 3 := fun c hc ↦
          hs c (List.mem_append_left _ (List.mem_append_left _ hc))
        have hsuf_lt : ∀ c ∈ suf, c < 3 := fun c hc ↦ hs c (List.mem_append_right _ hc)
        have hpre_len : pre.length = 2 := by have := hcount_sum pre hpre_lt; omega
        have hpre_bw : pre = [0, 1] ∨ pre = [1, 0] := by
          rcases pre with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩
          · simp at hpre_len
          · simp at hpre_len
          · have hx := hpre_lt x List.mem_cons_self
            have hy := hpre_lt y (List.mem_cons_of_mem _ List.mem_cons_self)
            interval_cases x <;> interval_cases y <;> simp at hpre_c0 hpre_c1 hpre_c2
            · exact Or.inl rfl
            · exact Or.inr rfl
          · simp at hpre_len
        obtain ⟨b', hb'⟩ := ih (Nat.succ_pos _) suf hsuf_lt hsuf_c0 hsuf_c1 (by omega)
          (by simpa using h0_split.2) (by simpa using h1_split.2)
        let b : ℕ → Bool := fun r ↦ match r with | 0 => decide (pre = [0, 1]) | r' + 1 => b' r'
        refine ⟨b, ?_⟩
        have hshift : ∀ len s, backboneRange (fun r ↦ b (r + 1)) s len =
            backboneRange b (s + 1) len := by
          intro len
          induction len with
          | zero => intro _; rfl
          | succ len ihl =>
            intro s
            cases len with
            | zero => rfl
            | succ len'' =>
              simp only [backboneRange]
              rw [ihl (s + 1)]
        have hbw0 : pre = blockWord (b 0) := by
          rcases hpre_bw with rfl | rfl <;> rfl
        have hsuf_eq : suf = backboneRange b 1 (k' + 1) := by
          rw [hb']
          exact hshift (k' + 1) 0
        simp only [backboneRange, ← hbw0, ← hsuf_eq]
  exact hgen N hN seq hlt3 hc0 hc1 hc2 hu0 hu1

private theorem sublist_tail_of_count2 (b : ℕ → Bool) :
    ∀ (r s len : ℕ) (u v : List ℕ), 1 ≤ len → r ≤ u.count 2 →
      (u ++ v).Sublist (backboneRange b s len) →
      r ≤ len - 1 ∧ v.Sublist (backboneRange b (s + r) (len - r)) := by
  intro r
  induction r with
  | zero =>
    intro s len u v _ _ hsub
    exact ⟨Nat.zero_le _, by simpa using (List.sublist_append_right u v).trans hsub⟩
  | succ r ih =>
    intro s len u v hlen hcnt hsub
    obtain ⟨l₁, l₂, hEq, hu, hv⟩ := append_sublist_split hsub
    have hl1_c2 : r + 1 ≤ l₁.count 2 := hcnt.trans (hu.count_le 2)
    cases len with
    | zero => omega
    | succ len' =>
      cases len' with
      | zero =>
        have hbb := count2_backboneRange b s 1 le_rfl
        have := congrArg (List.count 2) hEq
        simp only [List.count_append, hbb] at this
        omega
      | succ len'' =>
        have hbw_c2 : (blockWord (b s)).count 2 = 0 := by unfold blockWord; split_ifs <;> rfl
        have hlen_l1_ge : (blockWord (b s) ++ [2]).length ≤ l₁.length := by
          by_contra hlt
          push Not at hlt
          have hpre : l₁.Sublist (blockWord (b s)) := by
            have htake : l₁ = (l₁ ++ l₂).take l₁.length := by simp
            rw [← hEq] at htake
            simp only [backboneRange, List.append_assoc] at htake
            have hle : l₁.length ≤ (blockWord (b s)).length := by
              simp only [List.length_append, List.length_singleton] at hlt; omega
            rw [List.take_append_of_le_length hle] at htake
            rw [htake]
            exact List.take_sublist _ _
          have := hpre.count_le 2
          omega
        have htail : ∃ l₁', l₁ = blockWord (b s) ++ [2] ++ l₁' ∧
            backboneRange b (s + 1) (len'' + 1) = l₁' ++ l₂ := by
          have hEq' : (blockWord (b s) ++ [2]) ++ backboneRange b (s + 1) (len'' + 1) = l₁ ++ l₂ :=
            hEq
          have hdrop := congrArg (List.drop (blockWord (b s) ++ [2]).length) hEq'
          simp only [List.drop_left, List.drop_append_of_le_length hlen_l1_ge] at hdrop
          refine ⟨l₁.drop (blockWord (b s) ++ [2]).length, ?_, hdrop⟩
          have htake := congrArg (List.take (blockWord (b s) ++ [2]).length) hEq'
          simp only [List.take_left, List.take_append_of_le_length hlen_l1_ge] at htake
          conv_lhs => rw [← List.take_append_drop (blockWord (b s) ++ [2]).length l₁]
          rw [← htake]
        obtain ⟨l₁', hl1_eq, hrest_eq⟩ := htail
        have hl1'_c2 : r ≤ l₁'.count 2 := by
          have := congrArg (List.count 2) hl1_eq
          simp only [List.count_append, List.count_singleton_self, hbw_c2] at this
          omega
        have hsub' : (l₁' ++ v).Sublist (backboneRange b (s + 1) (len'' + 1)) := by
          rw [hrest_eq]
          exact (List.Sublist.refl l₁').append hv
        obtain ⟨hr_le, hv_sub⟩ := ih (s + 1) (len'' + 1) l₁' v (Nat.succ_pos _) hl1'_c2 hsub'
        refine ⟨by omega, ?_⟩
        have hs_eq : s + 1 + r = s + (r + 1) := by omega
        have hl_eq : len'' + 1 - r = len'' + 2 - (r + 1) := by omega
        rw [hs_eq, hl_eq] at hv_sub
        exact hv_sub

private theorem sublist_tail_of_mismatch (b : ℕ → Bool) (s len : ℕ) (w v : List ℕ)
    (hlen : 1 ≤ len) (hw : w = blockWord (!b s))
    (hsub : (w ++ v).Sublist (backboneRange b s len)) :
    2 ≤ len ∧ v.Sublist (backboneRange b (s + 1) (len - 1)) := by
  subst hw
  obtain ⟨l₁, l₂, hEq, hu, hv⟩ := append_sublist_split hsub
  have hl1_c2 : 1 ≤ l₁.count 2 := by
    by_contra h0
    have hc2 : l₁.count 2 = 0 := by omega
    have hpre : l₁.Sublist (blockWord (b s)) := by
      cases len with
      | zero => omega
      | succ len' =>
        cases len' with
        | zero =>
          simp only [backboneRange] at hEq
          rw [hEq]; exact List.sublist_append_left l₁ l₂
        | succ len'' =>
          simp only [backboneRange, List.append_assoc] at hEq
          by_cases hle : l₁.length ≤ (blockWord (b s)).length
          · have htake : l₁ = (l₁ ++ l₂).take l₁.length := by simp
            rw [← hEq, List.take_append_of_le_length hle] at htake
            rw [htake]; exact List.take_sublist _ _
          · exfalso
            have hge : (blockWord (b s)).length < l₁.length := by omega
            have hget : (l₁ ++ l₂).getD (blockWord (b s)).length 0 = 2 := by
              rw [← hEq, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
                Nat.sub_self]; rfl
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hge,
              List.getElem?_eq_getElem hge, Option.getD_some] at hget
            have h2mem : 2 ∈ l₁ := hget ▸ List.getElem_mem hge
            exact absurd (List.count_pos_iff.mpr h2mem) (by omega)
    have hbad : (blockWord (!b s)).Sublist (blockWord (b s)) := hu.trans hpre
    cases hb : b s
    · simp only [hb, Bool.not_false, blockWord, ↓reduceIte, Bool.false_eq_true] at hbad
      exact absurd hbad (by decide)
    · simp only [hb, Bool.not_true, blockWord, ↓reduceIte, Bool.false_eq_true] at hbad
      exact absurd hbad (by decide)
  have hsub' : (l₁ ++ v).Sublist (backboneRange b s len) := by
    rw [hEq]; exact (List.Sublist.refl l₁).append hv
  obtain ⟨h1, hv'⟩ := sublist_tail_of_count2 b 1 s len l₁ v hlen hl1_c2 hsub'
  exact ⟨by omega, hv'⟩

private theorem scsPosClauseWord_sublist_backbone (b : ℕ → Bool) (N i j k : ℕ)
    (hij : i + 2 ≤ j) (hjk : j + 2 ≤ k) (hk : k < N)
    (hsat : b i = true ∨ b j = true ∨ b k = true) :
    (scsPosClauseWord N i j k).Sublist (backboneRange b 0 N) := by
  rw [scsPosClauseWord_eq_append]
  have hcross01 : ∀ x y : Bool, ([0, 1] : List ℕ).Sublist (blockWord x ++ [2] ++ blockWord y) := by
    intro x y; cases x <;> cases y <;> decide
  have hself01 : ([0, 1] : List ℕ).Sublist (blockWord true) := List.Sublist.refl _
  have hpre : ∀ (r : ℕ) (hr : r < N),
      ∃ R, backboneRange b 0 N = R ++ backboneRange b r (N - r) ∧ (scsAlt02 r).Sublist R := by
    intro r hr
    cases r with
    | zero => exact ⟨[], by simp, List.Sublist.slnil⟩
    | succ r' =>
      have hsp := backboneRange_split b 0 (r' + 1) (N - (r' + 1)) (Nat.succ_pos _) (by omega)
      have hadd : r' + 1 + (N - (r' + 1)) = N := by omega
      rw [hadd, Nat.zero_add] at hsp
      refine ⟨backboneRange b 0 (r' + 1) ++ [2], hsp, ?_⟩
      have h := sublist_scsAlt02_backbone b 0 (r' + 1)
      simpa using h
  have hmid_exact : ∀ (s t len : ℕ) (v : List ℕ), 1 ≤ t → t ≤ len →
      v.Sublist (backboneRange b (s + (t - 1)) (len - (t - 1))) →
      (scsMid2 t ++ v).Sublist ([2] ++ backboneRange b s len) := by
    intro s t len v ht hle hv
    cases ht1 : t - 1 with
    | zero =>
      rw [ht1, Nat.add_zero, Nat.sub_zero] at hv
      rw [scsMid2_eq_cons, ht1, scsAlt02_zero]
      exact List.Sublist.cons_cons 2 hv
    | succ t' =>
      rw [ht1] at hv
      have hsp := backboneRange_split b s (t' + 1) (len - (t' + 1)) (Nat.succ_pos _) (by omega)
      have hadd : t' + 1 + (len - (t' + 1)) = len := by omega
      rw [hadd] at hsp; rw [hsp]
      have ha := sublist_scsAlt02_backbone b s (t' + 1)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at ha
      rw [scsMid2_eq_cons, ht1]
      change ([2] ++ scsAlt02 (t' + 1) ++ v).Sublist
        ([2] ++ (backboneRange b s (t' + 1) ++ [2]) ++
          backboneRange b (s + (t' + 1)) (len - (t' + 1)))
      exact ((List.Sublist.refl [2]).append ha).append hv
  have hpair_step : ∀ (s len : ℕ) (v : List ℕ), 2 ≤ len →
      v.Sublist ((if len = 2 then [] else [2]) ++ backboneRange b (s + 2) (len - 2)) →
      ([0, 1] ++ v).Sublist (backboneRange b s len) := by
    intro s len v hlen hv
    by_cases h2 : len = 2
    · subst h2
      simp only [↓reduceIte, Nat.sub_self, backboneRange, List.append_nil] at hv
      have hvnil : v = [] := List.eq_nil_of_sublist_nil hv
      subst hvnil
      simpa [backboneRange] using hcross01 (b s) (b (s + 1))
    · have hsp := backboneRange_split b s 2 (len - 2) (by decide) (by omega)
      have hadd : 2 + (len - 2) = len := by omega
      rw [hadd] at hsp; rw [hsp, List.append_assoc]
      simp only [h2, ↓reduceIte] at hv
      exact (hcross01 (b s) (b (s + 1))).append hv
  have hsingle_step : ∀ (s len : ℕ) (v : List ℕ), 1 ≤ len → b s = true →
      v.Sublist ((if len = 1 then [] else [2]) ++ backboneRange b (s + 1) (len - 1)) →
      ([0, 1] ++ v).Sublist (backboneRange b s len) := by
    intro s len v hlen hbs hv
    by_cases h1 : len = 1
    · subst h1
      simp only [↓reduceIte, Nat.sub_self, backboneRange, List.append_nil] at hv
      have hvnil : v = [] := List.eq_nil_of_sublist_nil hv
      subst hvnil
      simp [backboneRange, hbs, hself01]
    · have hsp := backboneRange_split b s 1 (len - 1) le_rfl (by omega)
      have hadd : 1 + (len - 1) = len := by omega
      rw [hadd] at hsp; rw [hsp, List.append_assoc]
      simp only [h1, ↓reduceIte] at hv
      have hbw : ([0, 1] : List ℕ).Sublist (backboneRange b s 1) := by
        simpa [backboneRange, hbs] using hself01
      exact hbw.append hv
  obtain ⟨R, hR_eq, hR_sub⟩ := hpre i (by omega)
  rw [hR_eq]
  simp only [List.append_assoc]
  refine hR_sub.append ?_
  rcases hsat with hbi | hbj | hbk
  · refine hsingle_step i (N - i) _ (by omega) hbi ?_
    simp only [show N - i ≠ 1 by omega, ↓reduceIte]
    refine hmid_exact (i + 1) (j - i - 1) (N - i - 1) _ (by omega) (by omega) ?_
    rw [show i + 1 + (j - i - 1 - 1) = j - 1 by omega,
        show N - i - 1 - (j - i - 1 - 1) = N - (j - 1) by omega]
    refine hpair_step (j - 1) (N - (j - 1)) _ (by omega) ?_
    simp only [show N - (j - 1) ≠ 2 by omega, ↓reduceIte,
      show j - 1 + 2 = j + 1 by omega, show N - (j - 1) - 2 = N - j - 1 by omega]
    refine hmid_exact (j + 1) (k - j - 1) (N - j - 1) _ (by omega) (by omega) ?_
    rw [show j + 1 + (k - j - 1 - 1) = k - 1 by omega,
        show N - j - 1 - (k - j - 1 - 1) = N - (k - 1) by omega]
    refine hpair_step (k - 1) (N - (k - 1)) _ (by omega) ?_
    rw [show k - 1 + 2 = k + 1 by omega, show N - (k - 1) - 2 = N - 1 - k by omega]
    have htail := sublist_scsAlt20_backbone b (k + 1) (N - 1 - k)
    have hiff : (N - (k - 1) = 2) ↔ (N - 1 - k = 0) := by omega
    simpa [hiff] using htail
  · refine hpair_step i (N - i) _ (by omega) ?_
    simp only [show N - i ≠ 2 by omega, ↓reduceIte]
    refine hmid_exact (i + 2) (j - i - 1) (N - i - 2) _ (by omega) (by omega) ?_
    rw [show i + 2 + (j - i - 1 - 1) = j by omega,
        show N - i - 2 - (j - i - 1 - 1) = N - j by omega]
    refine hsingle_step j (N - j) _ (by omega) hbj ?_
    simp only [show N - j ≠ 1 by omega, ↓reduceIte]
    refine hmid_exact (j + 1) (k - j - 1) (N - j - 1) _ (by omega) (by omega) ?_
    rw [show j + 1 + (k - j - 1 - 1) = k - 1 by omega,
        show N - j - 1 - (k - j - 1 - 1) = N - (k - 1) by omega]
    refine hpair_step (k - 1) (N - (k - 1)) _ (by omega) ?_
    rw [show k - 1 + 2 = k + 1 by omega, show N - (k - 1) - 2 = N - 1 - k by omega]
    have htail := sublist_scsAlt20_backbone b (k + 1) (N - 1 - k)
    have hiff : (N - (k - 1) = 2) ↔ (N - 1 - k = 0) := by omega
    simpa [hiff] using htail
  · refine hpair_step i (N - i) _ (by omega) ?_
    simp only [show N - i ≠ 2 by omega, ↓reduceIte]
    refine hmid_exact (i + 2) (j - i - 1) (N - i - 2) _ (by omega) (by omega) ?_
    rw [show i + 2 + (j - i - 1 - 1) = j by omega,
        show N - i - 2 - (j - i - 1 - 1) = N - j by omega]
    refine hpair_step j (N - j) _ (by omega) ?_
    simp only [show N - j ≠ 2 by omega, ↓reduceIte]
    refine hmid_exact (j + 2) (k - j - 1) (N - j - 2) _ (by omega) (by omega) ?_
    rw [show j + 2 + (k - j - 1 - 1) = k by omega,
        show N - j - 2 - (k - j - 1 - 1) = N - k by omega]
    refine hsingle_step k (N - k) _ (by omega) hbk ?_
    rw [show N - k - 1 = N - 1 - k by omega]
    have htail := sublist_scsAlt20_backbone b (k + 1) (N - 1 - k)
    have hiff : (N - k = 1) ↔ (N - 1 - k = 0) := by omega
    simpa [hiff] using htail

private theorem scsNegClauseWord_sublist_backbone (b : ℕ → Bool) (N p q : ℕ)
    (hpq : p + 2 ≤ q) (hq : q < N) (hsat : b p = false ∨ b q = false) :
    (scsNegClauseWord N p q).Sublist (backboneRange b 0 N) := by
  rw [scsNegClauseWord_eq_append]
  have hcross10 : ∀ x y : Bool, ([1, 0] : List ℕ).Sublist (blockWord x ++ [2] ++ blockWord y) := by
    intro x y; cases x <;> cases y <;> decide
  have hself10 : ([1, 0] : List ℕ).Sublist (blockWord false) := List.Sublist.refl _
  have hpre : ∀ (r : ℕ) (hr : r < N),
      ∃ R, backboneRange b 0 N = R ++ backboneRange b r (N - r) ∧ (scsAlt02 r).Sublist R := by
    intro r hr
    cases r with
    | zero => exact ⟨[], by simp, List.Sublist.slnil⟩
    | succ r' =>
      have hsp := backboneRange_split b 0 (r' + 1) (N - (r' + 1)) (Nat.succ_pos _) (by omega)
      have hadd : r' + 1 + (N - (r' + 1)) = N := by omega
      rw [hadd, Nat.zero_add] at hsp
      refine ⟨backboneRange b 0 (r' + 1) ++ [2], hsp, ?_⟩
      have h := sublist_scsAlt02_backbone b 0 (r' + 1)
      simpa using h
  have hmid_exact : ∀ (s t len : ℕ) (v : List ℕ), 1 ≤ t → t ≤ len →
      v.Sublist (backboneRange b (s + (t - 1)) (len - (t - 1))) →
      (scsMid2 t ++ v).Sublist ([2] ++ backboneRange b s len) := by
    intro s t len v ht hle hv
    cases ht1 : t - 1 with
    | zero =>
      rw [ht1, Nat.add_zero, Nat.sub_zero] at hv
      rw [scsMid2_eq_cons, ht1, scsAlt02_zero]
      exact List.Sublist.cons_cons 2 hv
    | succ t' =>
      rw [ht1] at hv
      have hsp := backboneRange_split b s (t' + 1) (len - (t' + 1)) (Nat.succ_pos _) (by omega)
      have hadd : t' + 1 + (len - (t' + 1)) = len := by omega
      rw [hadd] at hsp; rw [hsp]
      have ha := sublist_scsAlt02_backbone b s (t' + 1)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at ha
      rw [scsMid2_eq_cons, ht1]
      change ([2] ++ scsAlt02 (t' + 1) ++ v).Sublist
        ([2] ++ (backboneRange b s (t' + 1) ++ [2]) ++
          backboneRange b (s + (t' + 1)) (len - (t' + 1)))
      exact ((List.Sublist.refl [2]).append ha).append hv
  have hpair_step : ∀ (s len : ℕ) (v : List ℕ), 2 ≤ len →
      v.Sublist ((if len = 2 then [] else [2]) ++ backboneRange b (s + 2) (len - 2)) →
      ([1, 0] ++ v).Sublist (backboneRange b s len) := by
    intro s len v hlen hv
    by_cases h2 : len = 2
    · subst h2
      simp only [↓reduceIte, Nat.sub_self, backboneRange, List.append_nil] at hv
      have hvnil : v = [] := List.eq_nil_of_sublist_nil hv
      subst hvnil
      simpa [backboneRange] using hcross10 (b s) (b (s + 1))
    · have hsp := backboneRange_split b s 2 (len - 2) (by decide) (by omega)
      have hadd : 2 + (len - 2) = len := by omega
      rw [hadd] at hsp; rw [hsp, List.append_assoc]
      simp only [h2, ↓reduceIte] at hv
      exact (hcross10 (b s) (b (s + 1))).append hv
  have hsingle_step : ∀ (s len : ℕ) (v : List ℕ), 1 ≤ len → b s = false →
      v.Sublist ((if len = 1 then [] else [2]) ++ backboneRange b (s + 1) (len - 1)) →
      ([1, 0] ++ v).Sublist (backboneRange b s len) := by
    intro s len v hlen hbs hv
    by_cases h1 : len = 1
    · subst h1
      simp only [↓reduceIte, Nat.sub_self, backboneRange, List.append_nil] at hv
      have hvnil : v = [] := List.eq_nil_of_sublist_nil hv
      subst hvnil
      simp [backboneRange, hbs, hself10]
    · have hsp := backboneRange_split b s 1 (len - 1) le_rfl (by omega)
      have hadd : 1 + (len - 1) = len := by omega
      rw [hadd] at hsp; rw [hsp, List.append_assoc]
      simp only [h1, ↓reduceIte] at hv
      have hbw : ([1, 0] : List ℕ).Sublist (backboneRange b s 1) := by
        simpa [backboneRange, hbs] using hself10
      exact hbw.append hv
  obtain ⟨R, hR_eq, hR_sub⟩ := hpre p (by omega)
  rw [hR_eq]
  simp only [List.append_assoc]
  refine hR_sub.append ?_
  rcases hsat with hbp | hbq
  · refine hsingle_step p (N - p) _ (by omega) hbp ?_
    simp only [show N - p ≠ 1 by omega, ↓reduceIte]
    refine hmid_exact (p + 1) (q - p - 1) (N - p - 1) _ (by omega) (by omega) ?_
    rw [show p + 1 + (q - p - 1 - 1) = q - 1 by omega,
        show N - p - 1 - (q - p - 1 - 1) = N - (q - 1) by omega]
    refine hpair_step (q - 1) (N - (q - 1)) _ (by omega) ?_
    rw [show q - 1 + 2 = q + 1 by omega, show N - (q - 1) - 2 = N - 1 - q by omega]
    have htail := sublist_scsAlt20_backbone b (q + 1) (N - 1 - q)
    have hiff : (N - (q - 1) = 2) ↔ (N - 1 - q = 0) := by omega
    simpa [hiff] using htail
  · refine hpair_step p (N - p) _ (by omega) ?_
    simp only [show N - p ≠ 2 by omega, ↓reduceIte]
    refine hmid_exact (p + 2) (q - p - 1) (N - p - 2) _ (by omega) (by omega) ?_
    rw [show p + 2 + (q - p - 1 - 1) = q by omega,
        show N - p - 2 - (q - p - 1 - 1) = N - q by omega]
    refine hsingle_step q (N - q) _ (by omega) hbq ?_
    rw [show N - q - 1 = N - 1 - q by omega]
    have htail := sublist_scsAlt20_backbone b (q + 1) (N - 1 - q)
    have hiff : (N - q = 1) ↔ (N - 1 - q = 0) := by omega
    simpa [hiff] using htail

private theorem scsPosClauseWord_sound (b : ℕ → Bool) (N i j k : ℕ)
    (hij : i + 2 ≤ j) (hjk : j + 2 ≤ k) (hk : k < N)
    (hsub : (scsPosClauseWord N i j k).Sublist (backboneRange b 0 N)) :
    b i = true ∨ b j = true ∨ b k = true := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hbi, hbj, hbk⟩ := hnot
  have hbi' : b i = false := Bool.eq_false_iff.mpr hbi
  have hbj' : b j = false := Bool.eq_false_iff.mpr hbj
  have hbk' : b k = false := Bool.eq_false_iff.mpr hbk
  rw [scsPosClauseWord_eq_append] at hsub
  simp only [List.append_assoc] at hsub
  obtain ⟨_, h1⟩ := sublist_tail_of_count2 b i 0 N (scsAlt02 i) _ (by omega)
    (by rw [count2_scsAlt02]) hsub
  rw [Nat.zero_add] at h1
  obtain ⟨_, h2⟩ := sublist_tail_of_mismatch b i (N - i) [0, 1] _ (by omega)
    (by simp [hbi', blockWord]) h1
  obtain ⟨_, h3⟩ := sublist_tail_of_count2 b (j - i - 1) (i + 1) (N - i - 1)
    (scsMid2 (j - i - 1)) _ (by omega) (by rw [count2_scsMid2 _ (by omega)]) h2
  rw [show i + 1 + (j - i - 1) = j by omega,
      show N - i - 1 - (j - i - 1) = N - j by omega] at h3
  obtain ⟨_, h4⟩ := sublist_tail_of_mismatch b j (N - j) [0, 1] _ (by omega)
    (by simp [hbj', blockWord]) h3
  obtain ⟨_, h5⟩ := sublist_tail_of_count2 b (k - j - 1) (j + 1) (N - j - 1)
    (scsMid2 (k - j - 1)) _ (by omega) (by rw [count2_scsMid2 _ (by omega)]) h4
  rw [show j + 1 + (k - j - 1) = k by omega,
      show N - j - 1 - (k - j - 1) = N - k by omega] at h5
  obtain ⟨h2le, h6⟩ := sublist_tail_of_mismatch b k (N - k) [0, 1] _ (by omega)
    (by simp [hbk', blockWord]) h5
  have hc := h6.count_le 2
  rw [count2_scsAlt20, count2_backboneRange b (k + 1) (N - k - 1) (by omega)] at hc
  omega

private theorem scsNegClauseWord_sound (b : ℕ → Bool) (N p q : ℕ)
    (hpq : p + 2 ≤ q) (hq : q < N)
    (hsub : (scsNegClauseWord N p q).Sublist (backboneRange b 0 N)) :
    b p = false ∨ b q = false := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hbp, hbq⟩ := hnot
  have hbp' : b p = true := Bool.eq_true_of_not_eq_false hbp
  have hbq' : b q = true := Bool.eq_true_of_not_eq_false hbq
  rw [scsNegClauseWord_eq_append] at hsub
  simp only [List.append_assoc] at hsub
  obtain ⟨_, h1⟩ := sublist_tail_of_count2 b p 0 N (scsAlt02 p) _ (by omega)
    (by rw [count2_scsAlt02]) hsub
  rw [Nat.zero_add] at h1
  obtain ⟨_, h2⟩ := sublist_tail_of_mismatch b p (N - p) [1, 0] _ (by omega)
    (by simp [hbp', blockWord]) h1
  obtain ⟨_, h3⟩ := sublist_tail_of_count2 b (q - p - 1) (p + 1) (N - p - 1)
    (scsMid2 (q - p - 1)) _ (by omega) (by rw [count2_scsMid2 _ (by omega)]) h2
  rw [show p + 1 + (q - p - 1) = q by omega,
      show N - p - 1 - (q - p - 1) = N - q by omega] at h3
  obtain ⟨h2le, h4⟩ := sublist_tail_of_mismatch b q (N - q) [1, 0] _ (by omega)
    (by simp [hbq', blockWord]) h3
  have hc := h4.count_le 2
  rw [count2_scsAlt20, count2_backboneRange b (q + 1) (N - q - 1) (by omega)] at hc
  omega

private theorem mem_noRepeatThreeSCS_oneInThreeToSCS_iff (φ : CNF ℕ) :
    oneInThreeToSCS φ ∈ NoRepeatThreeSCSLang ↔ φ ∈ PositiveOneInExactThreeSAT := by
  by_cases hsyn : PositiveOneInExactThreeSAT.syntaxCheck φ = true
  · obtain ⟨hexact, hpos⟩ := (PositiveOneInExactThreeSAT.syntaxCheck_iff φ).mp hsyn
    by_cases hemp : φ.isEmpty = true
    · rw [oneInThreeToSCS_of_isEmpty hsyn hemp]
      have hnil : φ = [] := List.isEmpty_iff.mp hemp
      subst hnil
      rw [mem_noRepeatThreeSCSLang_iff]
      constructor
      · intro _
        refine ⟨by simp, by simp [OneSAT.positiveCheck], fun _ ↦ false, by simp [CNF.evalOne]⟩
      · intro _
        refine ⟨fun w hw ↦ ?_, [0], le_rfl, fun c hc ↦ by simp at hc; omega, fun w hw ↦ ?_⟩
        · simp only [List.mem_singleton] at hw; subst hw
          rw [isValidNoRepeatThreeWord_iff]
          exact ⟨fun c hc ↦ by simp at hc; omega, fun i hi ↦ by simp at hi, fun _ ↦ by simp⟩
        · simp only [List.mem_singleton] at hw; subst hw; exact List.Sublist.refl _
    · have hemp_f : φ.isEmpty = false := Bool.eq_false_iff.mpr hemp
      rw [oneInThreeToSCS_of_nonempty hsyn hemp_f]
      have hne_nil : φ ≠ [] := List.isEmpty_eq_false_iff.mp hemp_f
      set V := φ.distinctVars
      set n := V.length
      set N := 2 * n - 1
      have hn_ge3 : 3 ≤ n := by
        obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil φ hne_nil
        obtain ⟨hclen, hcnd⟩ := hexact c hc
        have hsub : (c.map Prod.fst).toFinset ⊆ V.toFinset := by
          intro v hv
          rw [List.mem_toFinset] at hv ⊢
          rw [CNF.mem_distinctVars, CNF.mem_vars]
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
          exact ⟨c, hc, l.2, hl⟩
        have hle := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hcnd, List.length_map, hclen,
          List.toFinset_card_of_nodup (CNF.nodup_distinctVars φ)] at hle
        exact hle
      have hN_ge : 5 ≤ N := by omega
      have hvalid : ∀ w ∈ (buildOneInThreeSCS φ).words, IsValidNoRepeatThreeWord w := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw1
        · exact isValid_u0 N
        · rcases List.mem_cons.mp hw1 with rfl | hw2
          · exact isValid_u1 N
          · obtain ⟨c, _, hwc⟩ := List.mem_flatMap.mp hw2
            rw [scsClauseToWords_eq_list] at hwc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hwc
            rcases hwc with rfl | rfl | rfl | rfl
            · exact isValid_scsPosClauseWord _ _ _ _
            · exact isValid_scsNegClauseWord _ _ _
            · exact isValid_scsNegClauseWord _ _ _
            · exact isValid_scsNegClauseWord _ _ _
      have hcl_extract : ∀ c ∈ φ,
          ∃ a b d : Literal ℕ, c = [a, b, d] ∧ a.2 = true ∧ b.2 = true ∧ d.2 = true ∧
            a.1 ≠ b.1 ∧ a.1 ≠ d.1 ∧ b.1 ≠ d.1 ∧
            V.idxOf a.1 < n ∧ V.idxOf b.1 < n ∧ V.idxOf d.1 < n ∧
            V.idxOf a.1 ≠ V.idxOf b.1 ∧ V.idxOf a.1 ≠ V.idxOf d.1 ∧
            V.idxOf b.1 ≠ V.idxOf d.1 := by
        intro c hc
        obtain ⟨hclen, hcnd⟩ := hexact c hc
        rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩
        · simp at hclen
        · simp at hclen
        · simp at hclen
        · have hp := (OneSAT.positiveCheck_iff φ).mp hpos _ hc
          have ha2 : a.2 = true := hp a List.mem_cons_self
          have hb2 : b.2 = true := hp b (List.mem_cons_of_mem _ List.mem_cons_self)
          have hd2 : d.2 = true :=
            hp d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_or] at hcnd
          obtain ⟨⟨hab, had⟩, hbd, _⟩ := hcnd
          have ha_mem : a.1 ∈ V :=
            CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨[a, b, d], hc, a.2, List.mem_cons_self⟩)
          have hb_mem : b.1 ∈ V := CNF.mem_distinctVars.mpr
            (CNF.mem_vars.mpr ⟨[a, b, d], hc, b.2, List.mem_cons_of_mem _ List.mem_cons_self⟩)
          have hd_mem : d.1 ∈ V := CNF.mem_distinctVars.mpr
            (CNF.mem_vars.mpr ⟨[a, b, d], hc, d.2,
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
          have hia : V.idxOf a.1 < n := List.idxOf_lt_length_iff.mpr ha_mem
          have hib : V.idxOf b.1 < n := List.idxOf_lt_length_iff.mpr hb_mem
          have hid : V.idxOf d.1 < n := List.idxOf_lt_length_iff.mpr hd_mem
          have hinj : ∀ u v, u ∈ V → v ∈ V → V.idxOf u = V.idxOf v → u = v := by
            intro u v hu hv hEq
            have hu' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hu)
            have hv' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)
            rw [← hu', ← hv']; simp [hEq]
          exact ⟨a, b, d, rfl, ha2, hb2, hd2, hab, had, hbd, hia, hib, hid,
            fun h ↦ hab (hinj _ _ ha_mem hb_mem h),
            fun h ↦ had (hinj _ _ ha_mem hd_mem h),
            fun h ↦ hbd (hinj _ _ hb_mem hd_mem h)⟩
        · simp at hclen
      rw [mem_noRepeatThreeSCSLang_iff]
      constructor
      · rintro ⟨_, seq, hseq_len, hseq_lt3, hseq_sub⟩
        have hu0_sub : (scsAlt02 (N - 1) ++ [0]).Sublist seq := hseq_sub _ List.mem_cons_self
        have hu1_sub : (scsAlt12 (N - 1) ++ [1]).Sublist seq :=
          hseq_sub _ (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨b, rfl⟩ := backbone_of_sublist_u0_u1 N (by omega) seq hseq_len hseq_lt3
          hu0_sub hu1_sub
        refine ⟨hexact, hpos, fun v ↦ b (2 * V.idxOf v), ?_⟩
        rw [CNF.evalOne_eq_true_iff]
        intro c hc
        obtain ⟨l₁, l₂, l₃, rfl, hl1, hl2, hl3, _, _, _, hi1, hi2, hi3, h12, h13, h23⟩ :=
          hcl_extract c hc
        set x1 := V.idxOf l₁.1; set x2 := V.idxOf l₂.1; set x3 := V.idxOf l₃.1
        set s := scsSort3 x1 x2 x3
        obtain ⟨hs12, hs23, hset⟩ :
            s.1 < s.2.1 ∧ s.2.1 < s.2.2 ∧ ({s.1, s.2.1, s.2.2} : Finset ℕ) = {x1, x2, x3} :=
          scsSort3_spec h12 h13 h23
        have hs_lt : s.2.2 < n := by
          have : s.2.2 ∈ ({x1, x2, x3} : Finset ℕ) := by rw [← hset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h <;> omega
        have hcw_in : ∀ w ∈ scsClauseToWords V N [l₁, l₂, l₃],
            w.Sublist (backboneRange b 0 N) :=
          fun w hw ↦ hseq_sub w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_flatMap.mpr ⟨[l₁, l₂, l₃], hc, hw⟩)))
        have hpos_sub : (scsPosClauseWord N (2 * s.1) (2 * s.2.1) (2 * s.2.2)).Sublist
            (backboneRange b 0 N) :=
          hcw_in _ (by rw [scsClauseToWords_eq_list]; simp [s, x1, x2, x3])
        have hneg12 : (scsNegClauseWord N (2 * s.1) (2 * s.2.1)).Sublist
            (backboneRange b 0 N) :=
          hcw_in _ (by rw [scsClauseToWords_eq_list]; simp [s, x1, x2, x3])
        have hneg13 : (scsNegClauseWord N (2 * s.1) (2 * s.2.2)).Sublist
            (backboneRange b 0 N) :=
          hcw_in _ (by rw [scsClauseToWords_eq_list]; simp [s, x1, x2, x3])
        have hneg23 : (scsNegClauseWord N (2 * s.2.1) (2 * s.2.2)).Sublist
            (backboneRange b 0 N) :=
          hcw_in _ (by rw [scsClauseToWords_eq_list]; simp [s, x1, x2, x3])
        have hor := scsPosClauseWord_sound b N (2 * s.1) (2 * s.2.1) (2 * s.2.2)
          (by omega) (by omega) (by omega) hpos_sub
        have hn12 := scsNegClauseWord_sound b N (2 * s.1) (2 * s.2.1) (by omega) (by omega) hneg12
        have hn13 := scsNegClauseWord_sound b N (2 * s.1) (2 * s.2.2) (by omega) (by omega) hneg13
        have hn23 :=
          scsNegClauseWord_sound b N (2 * s.2.1) (2 * s.2.2) (by omega) (by omega) hneg23
        have hex1_s :
            (if b (2 * s.1) then 1 else 0) + (if b (2 * s.2.1) then 1 else 0) +
              (if b (2 * s.2.2) then 1 else 0) = 1 := by
          cases h1 : b (2 * s.1) <;> cases h2 : b (2 * s.2.1) <;> cases h3 : b (2 * s.2.2) <;>
            simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, or_self, or_false,
              or_true, Bool.true_eq_false] at hor hn12 hn13 hn23 ⊢
        have hsum_eq :
            (if b (2 * x1) then 1 else 0) + (if b (2 * x2) then 1 else 0) +
              (if b (2 * x3) then 1 else 0) =
            (if b (2 * s.1) then 1 else 0) + (if b (2 * s.2.1) then 1 else 0) +
              (if b (2 * s.2.2) then 1 else 0) := by
          have hcard1 : ({x1, x2, x3} : Finset ℕ).sum (fun u ↦ if b (2 * u) then 1 else 0) =
              (if b (2 * x1) then 1 else 0) + (if b (2 * x2) then 1 else 0) +
                (if b (2 * x3) then 1 else 0) := by
            rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; omega
          have hcard2 : ({s.1, s.2.1, s.2.2} : Finset ℕ).sum
              (fun u ↦ if b (2 * u) then 1 else 0) =
              (if b (2 * s.1) then 1 else 0) + (if b (2 * s.2.1) then 1 else 0) +
                (if b (2 * s.2.2) then 1 else 0) := by
            rw [Finset.sum_insert
                (by simp [show s.1 ≠ s.2.1 by omega, show s.1 ≠ s.2.2 by omega]),
              Finset.sum_pair (by omega)]; omega
          rw [← hcard1, ← hcard2, hset]
        rw [Clause.evalOne_eq_true_iff]
        simp only [List.countP_cons, List.countP_nil, Literal.eval, hl1, hl2, hl3, beq_true,
          Nat.zero_add]
        change (if b (2 * x3) = true then 1 else 0) +
            (if b (2 * x2) = true then 1 else 0) +
            (if b (2 * x1) = true then 1 else 0) = 1
        omega
      · rintro ⟨_, _, σ, hσ⟩
        rw [CNF.evalOne_eq_true_iff] at hσ
        let b : ℕ → Bool := fun r ↦ if r % 2 = 0 then σ (V.getD (r / 2) 0) else true
        refine ⟨hvalid, backboneRange b 0 N, le_of_eq (length_backboneRange b 0 N (by omega)),
          mem_backboneRange_lt3 b 0 N, ?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw1
        · exact sublist_u0_backbone b 0 N (by omega)
        · rcases List.mem_cons.mp hw1 with rfl | hw2
          · exact sublist_u1_backbone b 0 N (by omega)
          · obtain ⟨c, hc, hwc⟩ := List.mem_flatMap.mp hw2
            obtain ⟨l₁, l₂, l₃, rfl, hl1, hl2, hl3, _, _, _, hi1, hi2, hi3, h12, h13, h23⟩ :=
              hcl_extract c hc
            set x1 := V.idxOf l₁.1; set x2 := V.idxOf l₂.1; set x3 := V.idxOf l₃.1
            set s := scsSort3 x1 x2 x3
            obtain ⟨hs12, hs23, hset⟩ :
                s.1 < s.2.1 ∧ s.2.1 < s.2.2 ∧ ({s.1, s.2.1, s.2.2} : Finset ℕ) = {x1, x2, x3} :=
              scsSort3_spec h12 h13 h23
            have hs_lt : s.2.2 < n := by
              have : s.2.2 ∈ ({x1, x2, x3} : Finset ℕ) := by rw [← hset]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with h | h | h <;> omega
            have hcl_eval := (Clause.evalOne_eq_true_iff σ [l₁, l₂, l₃]).mp (hσ _ hc)
            simp only [List.countP_cons, List.countP_nil, Literal.eval, hl1, hl2, hl3,
              beq_true] at hcl_eval
            have hb_val : ∀ (l : Literal ℕ), V.idxOf l.1 < n → b (2 * V.idxOf l.1) = σ l.1 := by
              intro l hl
              simp only [b, Nat.mul_mod_right, ↓reduceIte,
                Nat.mul_div_right _ (by decide : 0 < 2)]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some,
                List.getElem_idxOf hl]
            have hsum_s :
                (if b (2 * s.1) then 1 else 0) + (if b (2 * s.2.1) then 1 else 0) +
                  (if b (2 * s.2.2) then 1 else 0) = 1 := by
              have hcard1 : ({x1, x2, x3} : Finset ℕ).sum (fun u ↦ if b (2 * u) then 1 else 0) =
                  (if b (2 * x1) then 1 else 0) + (if b (2 * x2) then 1 else 0) +
                    (if b (2 * x3) then 1 else 0) := by
                rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; omega
              have hcard2 : ({s.1, s.2.1, s.2.2} : Finset ℕ).sum
                  (fun u ↦ if b (2 * u) then 1 else 0) =
                  (if b (2 * s.1) then 1 else 0) + (if b (2 * s.2.1) then 1 else 0) +
                    (if b (2 * s.2.2) then 1 else 0) := by
                rw [Finset.sum_insert
                    (by simp [show s.1 ≠ s.2.1 by omega, show s.1 ≠ s.2.2 by omega]),
                  Finset.sum_pair (by omega)]; omega
              rw [← hcard2, hset, hcard1, hb_val l₁ hi1, hb_val l₂ hi2, hb_val l₃ hi3]
              omega
            rw [scsClauseToWords_eq_list] at hwc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hwc
            rcases hwc with rfl | rfl | rfl | rfl
            · refine scsPosClauseWord_sublist_backbone b N (2 * s.1) (2 * s.2.1) (2 * s.2.2)
                (by omega) (by omega) (by omega) ?_
              cases h1 : b (2 * s.1) <;> cases h2 : b (2 * s.2.1) <;>
                cases h3 : b (2 * s.2.2) <;>
                simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hsum_s ⊢ <;>
                first | omega | decide
            · refine scsNegClauseWord_sublist_backbone b N (2 * s.1) (2 * s.2.1)
                (by omega) (by omega) ?_
              cases h1 : b (2 * s.1) <;> cases h2 : b (2 * s.2.1) <;>
                cases h3 : b (2 * s.2.2) <;>
                simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hsum_s ⊢ <;>
                first | omega | decide
            · refine scsNegClauseWord_sublist_backbone b N (2 * s.1) (2 * s.2.2)
                (by omega) (by omega) ?_
              cases h1 : b (2 * s.1) <;> cases h2 : b (2 * s.2.1) <;>
                cases h3 : b (2 * s.2.2) <;>
                simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hsum_s ⊢ <;>
                first | omega | decide
            · refine scsNegClauseWord_sublist_backbone b N (2 * s.2.1) (2 * s.2.2)
                (by omega) (by omega) ?_
              cases h1 : b (2 * s.1) <;> cases h2 : b (2 * s.2.1) <;>
                cases h3 : b (2 * s.2.2) <;>
                simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hsum_s ⊢ <;>
                first | omega | decide
  · have hsyn_f : PositiveOneInExactThreeSAT.syntaxCheck φ = false := Bool.eq_false_iff.mpr hsyn
    rw [oneInThreeToSCS_of_syntaxCheck_false hsyn_f]
    rw [mem_noRepeatThreeSCSLang_iff]
    constructor
    · rintro ⟨_, seq, hlen, _, hsub⟩
      have h2 := (hsub [0, 1] List.mem_cons_self).length_le
      change seq.length ≤ 1 at hlen
      simp at h2; omega
    · intro hmem
      have hchk : PositiveOneInExactThreeSAT.syntaxCheck φ = true :=
        (PositiveOneInExactThreeSAT.syntaxCheck_iff φ).mpr ⟨hmem.1, hmem.2.1⟩
      rw [hchk] at hsyn_f; cases hsyn_f

/-- 3-symbol no-repeat Shortest Common Supersequence is `NP`-hard under `encNoRepeatThreeSCS`. -/
theorem noRepeatThreeSCS_npHard : NPHard encNoRepeatThreeSCS NoRepeatThreeSCSLang :=
  Cslib.Complexity.PositiveOneInExactThreeSAT_npComplete.2.trans
    ⟨oneInThreeToSCS, computableInPolyTime_oneInThreeToSCS,
      fun φ ↦ (mem_noRepeatThreeSCS_oneInThreeToSCS_iff φ).symm⟩

end SCSHardness

end Papers.arxiv_2602_00690
