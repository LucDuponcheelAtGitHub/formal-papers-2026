module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sheshadri, "Contested Cluster
   Selectors: Local Ambiguity, Normal Forms, and Backtracking Cost in Random Constraint
   Satisfaction", arXiv:2606.16063, https://arxiv.org/abs/2606.16063. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.Defs

/-!
# Canonical Binary Encodings and Polynomial-Time Selector Enumeration Helpers

Shared canonical encodings (`encodeOptBits`, `encodeUnaryBool`, `encodeSelectorSet`,
`encodeSelectorAssign`) and bounded-power-of-two enumeration helpers (`cappedPow2`,
`nthSelectorAssign`) used for polynomial-time `SearchSCE` preprocessing, decoding, and
`O(log n)` selector enumeration (`main.tex:385-389`).
-/

public section

namespace Papers.arxiv_2606_16063

open _root_.Computability

section CanonicalEncodings

/-- Encode an optional Boolean list as a bit string (`none ↦ [false]`, `some xs ↦ true :: xs`). -/
@[expose]
def encodeOptBits : Option (List Bool) → List Bool
  | none => [false]
  | some xs => true :: xs

@[simp]
theorem encodeOptBits_none : encodeOptBits none = [false] := rfl

@[simp]
theorem encodeOptBits_some (xs : List Bool) : encodeOptBits (some xs) = true :: xs := rfl

/-- `encodeOptBits` is injective. -/
theorem encodeOptBits_injective : Function.Injective encodeOptBits := by
  rintro (_ | xs) (_ | ys) h
  · rfl
  · simp [encodeOptBits] at h
  · simp [encodeOptBits] at h
  · simpa [encodeOptBits] using h

/-- Encode a natural number in unary over `Bool` (`1^n 0`). -/
@[expose]
def encodeUnaryBool (n : ℕ) : List Bool :=
  List.replicate n true ++ [false]

@[simp]
theorem length_encodeUnaryBool (n : ℕ) : (encodeUnaryBool n).length = n + 1 := by
  simp [encodeUnaryBool]

theorem encodeUnaryBool_append_inj {n₁ n₂ : ℕ} {r₁ r₂ : List Bool}
    (h : encodeUnaryBool n₁ ++ r₁ = encodeUnaryBool n₂ ++ r₂) :
    n₁ = n₂ ∧ r₁ = r₂ := by
  induction n₁ generalizing n₂ with
  | zero =>
    cases n₂ with
    | zero => simpa [encodeUnaryBool] using h
    | succ k => simp [encodeUnaryBool, List.replicate_succ] at h
  | succ k ih =>
    cases n₂ with
    | zero => simp [encodeUnaryBool, List.replicate_succ] at h
    | succ m =>
      simp only [encodeUnaryBool, List.replicate_succ, List.cons_append, List.cons.injEq,
        true_and] at h
      obtain ⟨rfl, hr⟩ := ih h
      exact ⟨rfl, hr⟩

theorem getD_encodeUnaryBool_lt {n j : ℕ} (hj : j < n) :
    (encodeUnaryBool n).getD j false = true := by
  rw [encodeUnaryBool, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [hj]),
    List.getElem?_eq_getElem (by simp [hj]), Option.getD_some, List.getElem_replicate]

theorem getD_encodeUnaryBool_eq (n : ℕ) :
    (encodeUnaryBool n).getD n false = false := by
  rw [encodeUnaryBool, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp

/-- Bitmask encoding of a finite subset `S ⊆ Fin n` as a `Bool` list of length `n`. -/
@[expose]
def encodeSelectorSet {n : ℕ} (S : Finset (Fin n)) : List Bool :=
  (List.finRange n).map fun i ↦ decide (i ∈ S)

@[simp]
theorem length_encodeSelectorSet {n : ℕ} (S : Finset (Fin n)) :
    (encodeSelectorSet S).length = n := by
  simp [encodeSelectorSet]

theorem getD_encodeSelectorSet {n : ℕ} (S : Finset (Fin n)) {i : ℕ} (hi : i < n) :
    (encodeSelectorSet S).getD i false = decide (⟨i, hi⟩ ∈ S) := by
  rw [encodeSelectorSet, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [hi]), Option.getD_some,
    List.getElem_map, List.getElem_finRange]
  rfl

theorem encodeSelectorSet_eq_map_range {n : ℕ} (S : Finset (Fin n)) (P : ℕ → Bool)
    (hP : ∀ c (hc : c < n), P c = decide (⟨c, hc⟩ ∈ S)) :
    (List.range n).map P = encodeSelectorSet S := by
  apply List.ext_getElem (by simp [encodeSelectorSet])
  intro c hc1 hc2
  simp only [List.length_map, List.length_range] at hc1
  simp only [encodeSelectorSet, List.getElem_map, List.getElem_range, List.getElem_finRange]
  exact hP c hc1

/-- Canonical `List Bool` encoding of a selector assignment `τ : S → Bool` padded by `false`
outside `S`. -/
@[expose]
def encodeSelectorAssign {n : ℕ} (S : Finset (Fin n)) (τ : S → Bool) : List Bool :=
  (List.finRange n).map fun i ↦ if h : i ∈ S then τ ⟨i, h⟩ else false

@[simp]
theorem length_encodeSelectorAssign {n : ℕ} (S : Finset (Fin n)) (τ : S → Bool) :
    (encodeSelectorAssign S τ).length = n := by
  simp [encodeSelectorAssign]

theorem getD_encodeSelectorAssign {n : ℕ} (S : Finset (Fin n)) (τ : S → Bool)
    {i : ℕ} (hi : i < n) :
    (encodeSelectorAssign S τ).getD i false =
      if h : ⟨i, hi⟩ ∈ S then τ ⟨⟨i, hi⟩, h⟩ else false := by
  rw [encodeSelectorAssign, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [hi]), Option.getD_some,
    List.getElem_map, List.getElem_finRange]
  rfl

end CanonicalEncodings

section EnumHelpers

private abbrev CU {α αΓ : Type} (ea : α → List αΓ) (f : α → ℕ) :=
  ComputableInPolyTime ea unaryUnit f
private abbrev CB {α αΓ : Type} (ea : α → List αΓ) (f : α → Bool) :=
  ComputableInPolyTime ea encodeBool f
private abbrev CL {α αΓ : Type} (ea : α → List αΓ) (f : α → List Bool) :=
  ComputableInPolyTime ea (id : List Bool → List Bool) f

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pfstU {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} :
    ComputableInPolyTime (encodeProdList ea unaryUnit) ea Prod.fst :=
  computableInPolyTime_fst ea unaryUnit
private lemma psndU {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} :
    CU (encodeProdList ea unaryUnit) Prod.snd :=
  computableInPolyTime_snd ea unaryUnit
private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma pdiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : CU ea f) (hg : CU ea g) : CU ea (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : CU ea f) (hg : CU ea g) : CU ea (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : CU ea f) (hg : CU ea g) : CB ea (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : CU ea f) (hg : CU ea g) : CB ea (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : CL ea f) (hg : CU ea g) : CB ea (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private def cappedPow2Step (cap : ℕ) (st : List Bool) : List Bool :=
  if st.length ≤ cap then st ++ st else st

private lemma cappedPow2Step_length (cap : ℕ) (st : List Bool) :
    (cappedPow2Step cap st).length =
      if st.length ≤ cap then st.length + st.length else st.length := by
  unfold cappedPow2Step
  split_ifs <;> simp

/-- Capped power of two `min (2 ^ r) ...` computed via bounded unary iteration so intermediate list
lengths are unconditionally bounded by `2 * cap + 1`. -/
def cappedPow2 (r cap : ℕ) : ℕ :=
  (iterUnary (fun p : (ℕ × ℕ) × List Bool ↦ cappedPow2Step p.1.1 p.2) (fun _ ↦ [true]) cap r).length

theorem cappedPow2_eq_pow {r cap : ℕ} (h : 2 ^ r ≤ cap) : cappedPow2 r cap = 2 ^ r := by
  have haux : ∀ k ≤ r,
      (iterUnary (fun p : (ℕ × ℕ) × List Bool ↦ cappedPow2Step p.1.1 p.2)
        (fun _ ↦ [true]) cap k).length = 2 ^ k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : 2 ^ k ≤ cap := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) h
      have ih' := ih (Nat.le_of_lt hk)
      rw [iterUnary_succ, cappedPow2Step_length]
      split_ifs with hle
      · rw [ih', pow_succ, Nat.mul_two]
      · exact absurd (ih' ▸ hk_le) hle
  exact haux r le_rfl

theorem cappedPow2_le (r cap : ℕ) : cappedPow2 r cap ≤ 2 * cap + 1 := by
  have haux : ∀ k,
      (iterUnary (fun p : (ℕ × ℕ) × List Bool ↦ cappedPow2Step p.1.1 p.2)
        (fun _ ↦ [true]) cap k).length ≤ 2 * cap + 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterUnary_succ, cappedPow2Step_length]
      dsimp only
      split_ifs <;> omega
  exact haux r

private lemma length_iterUnary_cappedPow2 {α : Type} (fcap : α → ℕ) (x : α) (k : ℕ) :
    (iterUnary (fun p : (α × ℕ) × List Bool ↦ cappedPow2Step (fcap p.1.1) p.2)
      (fun _ ↦ [true]) x k).length =
      (iterUnary (fun p : (ℕ × ℕ) × List Bool ↦ cappedPow2Step p.1.1 p.2)
        (fun _ ↦ [true]) (fcap x) k).length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterUnary_succ, iterUnary_succ, cappedPow2Step_length, cappedPow2Step_length, ih]

theorem computableInPolyTime_cappedPow2 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fr : α → ℕ} (hfr : ComputableInPolyTime ea unaryUnit fr) (q : Polynomial ℕ) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ cappedPow2 (fr x) (q.eval (ea x).length)) := by
  let fcap : α → ℕ := fun x ↦ q.eval (ea x).length
  have hfcap : ComputableInPolyTime ea unaryUnit fcap :=
    computableInPolyTime_evalPoly_unary ea q
  have hinit : ComputableInPolyTime ea (id : List Bool → List Bool) (fun _ ↦ [true]) :=
    computableInPolyTime_const ea _ [true]
  let enc0 := encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
  have hstep : ComputableInPolyTime enc0 (id : List Bool → List Bool)
      (fun p : (α × ℕ) × List Bool ↦ cappedPow2Step (fcap p.1.1) p.2) := by
    have hst : ComputableInPolyTime enc0 (id : List Bool → List Bool) (fun p ↦ p.2) :=
      computableInPolyTime_snd _ _
    have hlen : ComputableInPolyTime enc0 unaryUnit (fun p ↦ p.2.length) :=
      hst.comp (computableInPolyTime_length (id : List Bool → List Bool))
    have hcap : ComputableInPolyTime enc0 unaryUnit (fun p ↦ fcap p.1.1) :=
      ((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)).comp hfcap
    exact (ComputableInPolyTime.ite ((hlen.prodMk hcap).comp computableInPolyTime_le_unary)
      ((hst.prodMk hst).comp computableInPolyTime_list_append) hst).of_eq fun p ↦ by
      simp [cappedPow2Step]
  have hiter := hfr.iterate_unary hinit hstep (Polynomial.C 2 * q + Polynomial.C 1)
    fun x j _ ↦ by
      rw [length_iterUnary_cappedPow2 fcap x j]
      have hle := cappedPow2_le j (fcap x)
      simp only [cappedPow2] at hle
      simpa [fcap] using hle
  refine (hiter.comp (computableInPolyTime_length (id : List Bool → List Bool))).of_eq fun x ↦ ?_
  dsimp only [Function.comp_def, id_eq]
  rw [length_iterUnary_cappedPow2 fcap x (fr x)]
  rfl

/-- Decode the `j`-th selector assignment over bitmask `mask` of length `n` into a padded
`List Bool` of length `n`. -/
def nthSelectorAssign (mask : List Bool) (j : ℕ) : List Bool :=
  (List.range mask.length).map fun i ↦
    mask.getD i false &&
      decide ((j / 2 ^ ((List.range i).filter fun u ↦ mask.getD u false).length) % 2 = 1)

@[simp]
theorem length_nthSelectorAssign (mask : List Bool) (j : ℕ) :
    (nthSelectorAssign mask j).length = mask.length := by
  simp [nthSelectorAssign]

private lemma rank_filter_eq_card {n : ℕ} (S : Finset (Fin n)) :
    ∀ i ≤ n, ((List.range i).filter fun u ↦ (encodeSelectorSet S).getD u false).length =
      (S.filter fun w : Fin n ↦ w.1 < i).card
  | 0, _ => by simp
  | i + 1, hi => by
    rw [List.range_succ, List.filter_append, List.length_append,
      rank_filter_eq_card S i (by omega)]
    have hi_lt : i < n := by omega
    rw [List.filter_singleton, getD_encodeSelectorSet S hi_lt]
    by_cases hmem : (⟨i, hi_lt⟩ : Fin n) ∈ S
    · have hfilt : (S.filter fun w : Fin n ↦ w.1 < i + 1) =
          insert ⟨i, hi_lt⟩ (S.filter fun w : Fin n ↦ w.1 < i) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
        constructor
        · rintro ⟨hw, hlt⟩
          by_cases heq : w.1 = i
          · exact Or.inl heq
          · exact Or.inr ⟨hw, by omega⟩
        · rintro (heq | ⟨hw, hlt⟩)
          · refine ⟨?_, by omega⟩
            convert hmem using 1; exact Fin.ext heq
          · exact ⟨hw, by omega⟩
      rw [decide_eq_true hmem, Bool.cond_true, List.length_singleton, hfilt,
        Finset.card_insert_of_notMem]
      simp
    · have hfilt : (S.filter fun w : Fin n ↦ w.1 < i + 1) =
          S.filter fun w : Fin n ↦ w.1 < i := by
        ext w
        simp only [Finset.mem_filter, and_congr_right_iff]
        intro hw
        constructor
        · intro hlt
          by_cases heq : w.1 = i
          · exact absurd (by convert hw using 1; exact Fin.ext heq.symm) hmem
          · omega
        · omega
      rw [decide_eq_false hmem, Bool.cond_false, List.length_nil, Nat.add_zero, hfilt]

theorem encodeSelectorSet_empty (n : ℕ) :
    encodeSelectorSet (∅ : Finset (Fin n)) = List.replicate n false := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp [encodeSelectorSet]

theorem count_encodeSelectorSet {n : ℕ} (S : Finset (Fin n)) :
    ((List.range (encodeSelectorSet S).length).filter
      fun u ↦ (encodeSelectorSet S).getD u false).length = S.card := by
  rw [length_encodeSelectorSet, rank_filter_eq_card S n le_rfl]
  simp

private lemma sum_pow2_lt (k : ℕ) (f : Fin k → Bool) :
    (∑ r : Fin k, if f r then 2 ^ r.1 else 0) < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hlo := ih (fun r ↦ f r.castSucc)
    have hhi : (if f (Fin.last k) then 2 ^ (Fin.last k).1 else 0) ≤ 2 ^ k := by
      split_ifs <;> simp
    simp only [Fin.val_castSucc, Fin.val_last] at hlo hhi ⊢
    rw [pow_succ, Nat.mul_two]
    omega

private lemma sum_pow2_div_mod (k : ℕ) (f : Fin k → Bool) (r₀ : Fin k) :
    ((∑ r : Fin k, if f r then 2 ^ r.1 else 0) / 2 ^ r₀.1) % 2 = if f r₀ then 1 else 0 := by
  let S_lo : Finset (Fin k) := Finset.univ.filter fun r ↦ r.1 < r₀.1
  let S_hi : Finset (Fin k) := Finset.univ.filter fun r ↦ r₀.1 < r.1
  have hpart : (Finset.univ : Finset (Fin k)) = insert r₀ (S_lo ∪ S_hi) := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
      true_and, Fin.ext_iff, true_iff, S_lo, S_hi]
    omega
  have hnot : r₀ ∉ S_lo ∪ S_hi := by simp [S_lo, S_hi]
  have hdisj : Disjoint S_lo S_hi := by
    rw [Finset.disjoint_left]; intro r hr1 hr2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_lo, S_hi] at hr1 hr2
    omega
  rw [hpart, Finset.sum_insert hnot, Finset.sum_union hdisj]
  have hlo_lt : (∑ r ∈ S_lo, if f r then 2 ^ r.1 else 0) < 2 ^ r₀.1 := by
    have hmap : (∑ r ∈ S_lo, if f r then 2 ^ r.1 else 0) =
        ∑ j : Fin r₀.1, if f ⟨j.1, lt_trans j.2 r₀.2⟩ then 2 ^ j.1 else 0 := by
      refine Finset.sum_bij (fun r hr ↦ ⟨r.1, (Finset.mem_filter.mp hr).2⟩) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_univ _
      · intro r₁ _ r₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j _
        exact ⟨⟨j.1, lt_trans j.2 r₀.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
      · intro r _; rfl
    rw [hmap]
    exact sum_pow2_lt r₀.1 _
  have hhi_dvd : 2 * 2 ^ r₀.1 ∣ ∑ r ∈ S_hi, if f r then 2 ^ r.1 else 0 := by
    refine Finset.dvd_sum fun r hr ↦ ?_
    have hgt : r₀.1 + 1 ≤ r.1 := (Finset.mem_filter.mp hr).2
    split_ifs
    · rw [← pow_succ']
      exact Nat.pow_dvd_pow 2 hgt
    · exact dvd_zero _
  rcases hhi_dvd with ⟨q, hq⟩
  rw [hq]
  have hpow_pos : 0 < 2 ^ r₀.1 := pow_pos (by omega) _
  have hmid : (if f r₀ then 2 ^ r₀.1 else 0) = (if f r₀ then 1 else 0) * 2 ^ r₀.1 := by
    cases f r₀ <;> simp
  have hcomb : (if f r₀ then 2 ^ r₀.1 else 0) +
      ((∑ r ∈ S_lo, if f r then 2 ^ r.1 else 0) + 2 * 2 ^ r₀.1 * q) =
      ((if f r₀ then 1 else 0) + 2 * q) * 2 ^ r₀.1 +
        (∑ r ∈ S_lo, if f r then 2 ^ r.1 else 0) := by
    rw [hmid]; ring
  rw [hcomb, Nat.add_comm _ (∑ r ∈ S_lo, _), Nat.add_mul_div_right _ _ hpow_pos,
    Nat.div_eq_of_lt hlo_lt, Nat.zero_add, Nat.add_mul_mod_self_left]
  cases f r₀ <;> simp

theorem nthSelectorAssign_eq_encodeSelectorAssign {n : ℕ} (S : Finset (Fin n)) (τ : S → Bool) :
    ∃ j < 2 ^ S.card,
      nthSelectorAssign (encodeSelectorSet S) j = encodeSelectorAssign S τ := by
  classical
  let rankFn : S → Fin S.card := fun v ↦
    ⟨(S.filter fun w : Fin n ↦ w.1 < v.1.1).card,
      Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h ↦ by
        have hv := h v.2; simp at hv⟩⟩
  have hrank_mono : StrictMono (fun v : S ↦ (rankFn v).1) := by
    intro v₁ v₂ hlt
    have hv₁_mem : v₁.1 ∈ S.filter fun w : Fin n ↦ w.1 < v₂.1.1 :=
      Finset.mem_filter.mpr ⟨v₁.2, hlt⟩
    have hv₁_not : v₁.1 ∉ S.filter fun w : Fin n ↦ w.1 < v₁.1.1 := by simp
    refine Finset.card_lt_card ⟨fun w hw ↦ ?_, fun h ↦ hv₁_not (h hv₁_mem)⟩
    simp only [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, lt_trans hw.2 hlt⟩
  have hrank_bij : Function.Bijective rankFn :=
    (Fintype.bijective_iff_injective_and_card rankFn).mpr
      ⟨fun a b h ↦ by
        by_contra hne
        rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with hlt | hgt
        · exact absurd (congrArg Fin.val h) (ne_of_lt (hrank_mono hlt))
        · exact absurd (congrArg Fin.val h) (ne_of_gt (hrank_mono hgt)),
        by simp⟩
  let e : S ≃ Fin S.card := Equiv.ofBijective rankFn hrank_bij
  let f : Fin S.card → Bool := fun r ↦ τ (e.symm r)
  let j : ℕ := ∑ r : Fin S.card, if f r then 2 ^ r.1 else 0
  refine ⟨j, sum_pow2_lt S.card f, ?_⟩
  apply List.ext_getElem (by simp [nthSelectorAssign])
  intro i hi1 hi2
  simp only [nthSelectorAssign, encodeSelectorSet, encodeSelectorAssign, List.length_map,
    List.length_finRange, List.length_range] at hi1 hi2
  simp only [nthSelectorAssign, List.getElem_map, List.getElem_range, encodeSelectorAssign,
    List.getElem_finRange]
  rw [getD_encodeSelectorSet S hi1]
  by_cases hmem : (⟨i, hi1⟩ : Fin n) ∈ S
  · rw [decide_eq_true hmem, Bool.true_and]
    split_ifs with h'
    · have hrank_eq : ((List.range i).filter fun u ↦ (encodeSelectorSet S).getD u false).length =
          (e ⟨⟨i, hi1⟩, hmem⟩).1 :=
        rank_filter_eq_card S i (Nat.le_of_lt hi1)
      rw [hrank_eq, sum_pow2_div_mod S.card f (e ⟨⟨i, hi1⟩, hmem⟩)]
      have hf_eq : f (e ⟨⟨i, hi1⟩, hmem⟩) = τ ⟨⟨i, hi1⟩, hmem⟩ := by simp [f]
      rw [hf_eq]
      trans τ ⟨⟨i, hi1⟩, hmem⟩
      · cases τ ⟨⟨i, hi1⟩, hmem⟩ <;> rfl
      · exact congrArg τ (Subtype.ext (Fin.ext rfl))
    · exact absurd hmem h'
  · rw [decide_eq_false hmem, Bool.false_and]
    split_ifs with h'
    · exact absurd h' hmem
    · rfl

theorem nthSelectorAssign_eq_encodeSelectorAssign_self {n : ℕ} (S : Finset (Fin n)) (j : ℕ) :
    nthSelectorAssign (encodeSelectorSet S) j =
      encodeSelectorAssign S (fun v ↦ (nthSelectorAssign (encodeSelectorSet S) j).getD v.1.1 false)
      := by
  apply List.ext_getElem (by simp [nthSelectorAssign, encodeSelectorAssign])
  intro i hi1 hi2
  simp only [nthSelectorAssign, encodeSelectorSet, encodeSelectorAssign, List.length_map,
    List.length_finRange, List.length_range] at hi1 hi2
  simp only [nthSelectorAssign, List.getElem_map, List.getElem_range, encodeSelectorAssign,
    List.getElem_finRange, Fin.val_cast]
  rw [getD_encodeSelectorSet S hi1]
  by_cases hmem : (⟨i, hi1⟩ : Fin n) ∈ S
  · rw [decide_eq_true hmem, Bool.true_and]
    split_ifs with h'
    · rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [length_encodeSelectorSet, hi1]), Option.getD_some,
        List.getElem_map, List.getElem_range, getD_encodeSelectorSet S hi1,
        decide_eq_true hmem, Bool.true_and]
    · exact absurd hmem h'
  · rw [decide_eq_false hmem, Bool.false_and]
    split_ifs with h'
    · exact absurd h' hmem
    · rfl

theorem map_cappedPow2_eq_nthSelectorAssign {n : ℕ} (S : Finset (Fin n)) (M : ℕ)
    (hM : 2 ^ S.card ≤ M) (j : ℕ) :
    ((List.range (encodeSelectorSet S).length).map fun i ↦
      (encodeSelectorSet S).getD i false &&
        decide ((j / cappedPow2 ((List.range i).filter fun u ↦
          (encodeSelectorSet S).getD u false).length M) % 2 = 1)) =
      nthSelectorAssign (encodeSelectorSet S) j := by
  have hcard : ((List.range (encodeSelectorSet S).length).filter fun u ↦
      (encodeSelectorSet S).getD u false).length = S.card :=
    count_encodeSelectorSet S
  apply List.ext_getElem (by simp [nthSelectorAssign])
  intro i hi1 hi2
  simp only [List.length_map, List.length_range, length_encodeSelectorSet] at hi1
  simp only [nthSelectorAssign, List.getElem_map, List.getElem_range]
  have hr_le : ((List.range i).filter fun u ↦
      (encodeSelectorSet S).getD u false).length ≤ S.card := by
    rw [← hcard]
    exact List.Sublist.length_le
      ((List.range_sublist.mpr (by simpa using Nat.le_of_lt hi1)).filter _)
  have hpow_le : 2 ^ ((List.range i).filter fun u ↦
      (encodeSelectorSet S).getD u false).length ≤ M :=
    le_trans (Nat.pow_le_pow_right (by omega) hr_le) hM
  rw [cappedPow2_eq_pow hpow_le]

/-- Computing `nthSelectorAssign (mask x) j` in polynomial time whenever `j` is bounded via unary
and `mask x` is computable in polynomial time. -/
theorem computableInPolyTime_nthSelectorAssign {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fmask : α → List Bool} (hfmask : ComputableInPolyTime ea (id : List Bool → List Bool) fmask)
    (q : Polynomial ℕ) :
    ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
      (fun p : α × ℕ ↦
        (List.range (fmask p.1).length).map fun i ↦
          (fmask p.1).getD i false &&
            decide ((p.2 / cappedPow2 ((List.range i).filter fun u ↦
              (fmask p.1).getD u false).length (q.eval (ea p.1).length)) % 2 = 1)) := by
  let enc := encodeProdList ea unaryUnit
  have hmask : CL enc (fun p : α × ℕ ↦ fmask p.1) := pfstU.comp hfmask
  have hlen : CU enc (fun p : α × ℕ ↦ (fmask p.1).length) :=
    hmask.comp (computableInPolyTime_length (id : List Bool → List Bool))
  let encI := encodeProdList enc unaryUnit
  have hmaskI : CL encI (fun r : (α × ℕ) × ℕ ↦ fmask r.1.1) := pfstU.comp hmask
  have hi : CU encI (fun r : (α × ℕ) × ℕ ↦ r.2) := psndU
  have hj : CU encI (fun r : (α × ℕ) × ℕ ↦ r.1.2) := pfstU.comp psndU
  have hrank : CU encI (fun r : (α × ℕ) × ℕ ↦
      ((List.range r.2).filter fun u ↦ (fmask r.1.1).getD u false).length) :=
    hi.count_lt (pgetD (pfstU.comp hmaskI) psndU)
  have hpow : CU encI (fun r : (α × ℕ) × ℕ ↦
      cappedPow2 ((List.range r.2).filter fun u ↦ (fmask r.1.1).getD u false).length
        (q.eval (ea r.1.1).length)) := by
    have hq_ea : ComputableInPolyTime encI unaryUnit (fun r' : (α × ℕ) × ℕ ↦
        q.eval (ea r'.1.1).length) :=
      (pfstU.comp pfstU).comp (computableInPolyTime_evalPoly_unary ea q)
    let fcap : (α × ℕ) × ℕ → ℕ := fun r' ↦ q.eval (ea r'.1.1).length
    have hinit : ComputableInPolyTime encI (id : List Bool → List Bool) (fun _ ↦ [true]) :=
      pconst [true]
    let enc0 := encodeProdList (encodeProdList encI unaryUnit) (id : List Bool → List Bool)
    have hstep : CL enc0 (fun p : (((α × ℕ) × ℕ) × ℕ) × List Bool ↦
        cappedPow2Step (fcap p.1.1) p.2) := by
      have hst : CL enc0 (fun p ↦ p.2) := psnd
      have hstlen : CU enc0 (fun p ↦ p.2.length) :=
        hst.comp (computableInPolyTime_length (id : List Bool → List Bool))
      have hcap0 : CU enc0 (fun p ↦ fcap p.1.1) := (pfst.comp pfstU).comp hq_ea
      exact (ComputableInPolyTime.ite (ple hstlen hcap0)
        ((hst.prodMk hst).comp computableInPolyTime_list_append) hst).of_eq fun p ↦ by
        simp [cappedPow2Step]
    rcases hq_ea.exists_output_length_poly with ⟨Bcap, hBcap⟩
    have hiter := hrank.iterate_unary hinit hstep (Polynomial.C 2 * Bcap + Polynomial.C 1)
      fun r' j _ ↦ by
        rw [length_iterUnary_cappedPow2 fcap r' j]
        have hle := cappedPow2_le j (fcap r')
        simp only [cappedPow2] at hle
        have hcap_le : fcap r' ≤ Bcap.eval (encI r').length := by
          simpa [length_unaryUnit] using hBcap r'
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        omega
    refine (hiter.comp (computableInPolyTime_length (id : List Bool → List Bool))).of_eq fun r' ↦ ?_
    dsimp only [Function.comp_def, id_eq]
    rw [length_iterUnary_cappedPow2 fcap r']
    rfl
  exact hlen.build_bool_list
    ((pgetD hmaskI hi).and (peq (pmod (pdiv hj hpow) (pconst 2)) (pconst 1)))

end EnumHelpers

end Papers.arxiv_2606_16063
