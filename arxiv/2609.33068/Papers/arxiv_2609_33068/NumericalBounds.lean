module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alistair Folster, "Counting Reachable
   Positions in a Simplified Model of Connect Four", arXiv:2609.33068 (v1),
   https://arxiv.org/abs/2609.33068, DOI: https://doi.org/10.61091/jcmcc131-04. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33068.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_33068.GrowthRate

/-!
# Unconditional Lower Bounds on `λ_2` and `λ_4`

Unconditional Lean proofs (under standard Lean axioms) of the decimal lower bounds on `λ_2` and
`λ_4` stated in Subsection 4.1 of Alistair Folster, *Counting Reachable Positions in a Simplified
Model of Connect Four* (`arXiv:2609.33068v1`):
- `lt_growthRate_two`: `1.73322 < λ_2`, proved via a finite-window greedy stream sub-eigenvector
  witness (`n = 2, D = 4, L = 2`, 2-step growth factor `301 / 100 > 1.734^2`).
- `lt_growthRate_four`: `1.84504 < λ_4`, proved via a finite-window greedy stream sub-eigenvector
  witness (`n = 4, D = 2, L = 1`, 2-step growth factor `341 / 100 > 1.846^2`).
-/

public section

namespace Papers.arxiv_2609_33068

open Filter

private lemma F_mul_le_pow (n k B : ℕ) : F n (B * k) ≤ (F n k) ^ B := by
  induction B with
  | zero =>
    rw [F_def]
    simp only [Nat.zero_mul, pow_zero]
    simpa using Nat.card_le_card_of_injective
      (fun _ : {P : Position n // size P = 0 ∧ Reachable P} ↦ ())
      (fun x y _ ↦
        Subtype.ext ((size_eq_zero_iff.mp x.2.1).trans (size_eq_zero_iff.mp y.2.1).symm))
  | succ B ih =>
    rw [Nat.succ_mul, Nat.add_comm, pow_succ']
    exact (F_mul_le n k (B * k)).trans (Nat.mul_le_mul_left (F n k) ih)

/-! ### Finite-window transfer-matrix lower-bound engine -/

private inductive BST : Type
  | empty : BST
  | branch (k v : ℕ) (l r : BST) : BST

private def BST.findD (k : ℕ) : BST → ℕ
  | .empty => 0
  | .branch k₀ v₀ l r =>
    if k < k₀ then l.findD k else if k₀ < k then r.findD k else v₀

private def BST.forallPairs (P : ℕ → ℕ → Bool) : BST → Bool
  | .empty => true
  | .branch k v l r => P k v && l.forallPairs P && r.forallPairs P

private def BST.ofSortedFuel : ℕ → List (ℕ × ℕ) → ℕ → BST × List (ℕ × ℕ)
  | 0, xs, _ => (.empty, xs)
  | _, xs, 0 => (.empty, xs)
  | fuel + 1, xs, n + 1 =>
    let half := n / 2
    let (l, rem) := BST.ofSortedFuel fuel xs half
    match rem with
    | [] => (l, [])
    | (k, v) :: rest =>
      let (r, tail) := BST.ofSortedFuel fuel rest (n - half)
      (.branch k v l r, tail)

private def BST.ofListN (xs : List (ℕ × ℕ)) (n : ℕ) : BST :=
  (BST.ofSortedFuel 15 xs n).1

private def BST.maxVal : BST → ℕ
  | .empty => 0
  | .branch _ v l r => max v (max l.maxVal r.maxVal)

private lemma BST.findD_le_maxVal (t : BST) (k : ℕ) : t.findD k ≤ t.maxVal := by
  induction t with
  | empty => simp [BST.findD, BST.maxVal]
  | branch k₀ v₀ l r ihl ihr =>
    simp only [BST.findD, BST.maxVal]
    split_ifs
    · exact ihl.trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact ihr.trans (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact le_max_left _ _

private lemma BST.forall_le (c d : ℕ) (f : ℕ → ℕ) (t : BST)
    (h : t.forallPairs (fun k v ↦ decide (c * v ≤ d * f k)) = true) :
    ∀ k, c * t.findD k ≤ d * f k := by
  induction t with
  | empty => intro k; simp [BST.findD]
  | branch k₀ v₀ l r ihl ihr =>
    simp only [BST.forallPairs, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨h0, hl⟩, hr⟩
    intro k
    simp only [BST.findD]
    split_ifs with hlt hgt
    · exact ihl hl k
    · exact ihr hr k
    · have heq : k = k₀ := by omega
      subst heq
      exact h0

private def tokNat : TokenColor → ℕ
  | .red => 0
  | .yellow => 1

private def natTok (x : ℕ) : TokenColor :=
  if x = 0 then .red else .yellow

private def encNatList (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + b * encNatList b xs

private def decNatList (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m + 1, k => (k % b) :: decNatList b m (k / b)

private lemma encNatList_lt_pow {b : ℕ} (hb : 0 < b) :
    ∀ xs : List ℕ, (∀ x ∈ xs, x < b) → encNatList b xs < b ^ xs.length
  | [], _ => by simp [encNatList]
  | x :: xs, hx => by
    have hx0 : x < b := hx x List.mem_cons_self
    have hxs : encNatList b xs < b ^ xs.length :=
      encNatList_lt_pow hb xs (fun y hy ↦ hx y (List.mem_cons_of_mem x hy))
    simp only [encNatList, List.length_cons, pow_succ']
    calc
      x + b * encNatList b xs < b + b * encNatList b xs := Nat.add_lt_add_right hx0 _
      _ = b * (encNatList b xs + 1) := by ring
      _ ≤ b * b ^ xs.length := Nat.mul_le_mul_left b hxs

private lemma encNatList_inj {b : ℕ} :
    ∀ {xs ys : List ℕ}, xs.length = ys.length →
      (∀ x ∈ xs, x < b) → (∀ y ∈ ys, y < b) → encNatList b xs = encNatList b ys → xs = ys
  | [], [], _, _, _, _ => rfl
  | x :: xs, y :: ys, hlen, hx, hy, heq => by
    simp only [encNatList] at heq
    have hx0 : x < b := hx x List.mem_cons_self
    have hy0 : y < b := hy y List.mem_cons_self
    have hmod : (x + b * encNatList b xs) % b = (y + b * encNatList b ys) % b :=
      congrArg (· % b) heq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hx0, Nat.mod_eq_of_lt hy0] at hmod
    have hmul : b * encNatList b xs = b * encNatList b ys := by omega
    have hb0 : 0 < b := lt_of_le_of_lt (Nat.zero_le _) hx0
    have htail := Nat.mul_left_cancel hb0 hmul
    have hlen' : xs.length = ys.length := by simpa using hlen
    rw [hmod, encNatList_inj hlen' (fun z hz ↦ hx z (List.mem_cons_of_mem _ hz))
      (fun z hz ↦ hy z (List.mem_cons_of_mem _ hz)) htail]

private def encState (n D L : ℕ) (hs : Fin n → ℕ) (bufs : Fin n → Fin L → TokenColor) : ℕ :=
  encNatList (2 ^ L) (List.ofFn fun j ↦ encNatList 2 (List.ofFn fun r ↦ tokNat (bufs j r))) +
    2 ^ (n * L) * encNatList (D + 1) (List.ofFn hs)

private def decState (n D L : ℕ) (k : ℕ) : (Fin n → ℕ) × (Fin n → Fin L → TokenColor) :=
  let eb := decNatList (2 ^ L) n k
  let rem := k / (2 ^ L) ^ n
  let hsL := decNatList (D + 1) n rem
  (fun j ↦ hsL.getD j.1 0,
   fun j r ↦ natTok ((decNatList 2 L (eb.getD j.1 0)).getD r.1 0))

private lemma tokNat_lt_two (c : TokenColor) : tokNat c < 2 := by
  cases c <;> decide

private lemma tokNat_injective : Function.Injective tokNat := by
  intro a b h
  cases a <;> cases b <;> simp [tokNat] at h ⊢

private lemma encNatList_tok_lt_two_pow (L : ℕ) (f : Fin L → TokenColor) :
    encNatList 2 (List.ofFn fun r ↦ tokNat (f r)) < 2 ^ L := by
  have h := encNatList_lt_pow (b := 2) (by decide) (List.ofFn fun r ↦ tokNat (f r))
    (fun y hy ↦ by
      rw [List.mem_ofFn] at hy
      rcases hy with ⟨r, rfl⟩
      exact tokNat_lt_two _)
  simpa using h

private lemma encState_inj {n D L : ℕ} {hs₁ hs₂ : Fin n → ℕ}
    {bufs₁ bufs₂ : Fin n → Fin L → TokenColor}
    (h1 : ∀ j, hs₁ j ≤ D) (h2 : ∀ j, hs₂ j ≤ D)
    (heq : encState n D L hs₁ bufs₁ = encState n D L hs₂ bufs₂) :
    hs₁ = hs₂ ∧ bufs₁ = bufs₂ := by
  have hb : ∀ (bufs : Fin n → Fin L → TokenColor),
      encNatList (2 ^ L) (List.ofFn fun j ↦ encNatList 2 (List.ofFn fun r ↦ tokNat (bufs j r))) <
        2 ^ (n * L) := by
    intro bufs
    have hlt := encNatList_lt_pow (b := 2 ^ L) (pow_pos (by decide) L)
      (List.ofFn fun j ↦ encNatList 2 (List.ofFn fun r ↦ tokNat (bufs j r))) (fun x hx ↦ by
        rw [List.mem_ofFn] at hx
        rcases hx with ⟨j, rfl⟩
        exact encNatList_tok_lt_two_pow L (bufs j))
    rw [List.length_ofFn, ← pow_mul, mul_comm] at hlt
    exact hlt
  have hmod : encNatList (2 ^ L)
      (List.ofFn fun j ↦ encNatList 2 (List.ofFn fun r ↦ tokNat (bufs₁ j r))) =
      encNatList (2 ^ L)
        (List.ofFn fun j ↦ encNatList 2 (List.ofFn fun r ↦ tokNat (bufs₂ j r))) := by
    have hm := congrArg (· % 2 ^ (n * L)) heq
    unfold encState at hm
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hb bufs₁), Nat.mod_eq_of_lt (hb bufs₂)] at hm
    exact hm
  have hhs_enc : encNatList (D + 1) (List.ofFn hs₁) = encNatList (D + 1) (List.ofFn hs₂) := by
    unfold encState at heq
    have hmul : 2 ^ (n * L) * encNatList (D + 1) (List.ofFn hs₁) =
        2 ^ (n * L) * encNatList (D + 1) (List.ofFn hs₂) := by omega
    exact Nat.mul_left_cancel (pow_pos (by decide) _) hmul
  have hhs_list : List.ofFn hs₁ = List.ofFn hs₂ :=
    encNatList_inj (by simp)
      (fun x hx ↦ by
        rw [List.mem_ofFn] at hx; rcases hx with ⟨j, rfl⟩; exact Nat.lt_succ_of_le (h1 j))
      (fun x hx ↦ by
        rw [List.mem_ofFn] at hx; rcases hx with ⟨j, rfl⟩; exact Nat.lt_succ_of_le (h2 j))
      hhs_enc
  have hhs : hs₁ = hs₂ := funext fun j ↦ by
    have := congrArg (fun xs ↦ xs[j.1]?) hhs_list
    simpa using this
  have hbuf_list :
      (List.ofFn fun j ↦ encNatList 2 (List.ofFn fun r ↦ tokNat (bufs₁ j r))) =
      (List.ofFn fun j ↦ encNatList 2 (List.ofFn fun r ↦ tokNat (bufs₂ j r))) :=
    encNatList_inj (by simp)
      (fun x hx ↦ by
        rw [List.mem_ofFn] at hx; rcases hx with ⟨j, rfl⟩
        exact encNatList_tok_lt_two_pow L (bufs₁ j))
      (fun x hx ↦ by
        rw [List.mem_ofFn] at hx; rcases hx with ⟨j, rfl⟩
        exact encNatList_tok_lt_two_pow L (bufs₂ j))
      hmod
  have hbufs : bufs₁ = bufs₂ := by
    funext j r
    have hj := congrArg (fun xs ↦ xs[j.1]?) hbuf_list
    simp only [List.getElem?_ofFn, j.2, ↓reduceDIte, Option.some.injEq] at hj
    have hr_list : (List.ofFn fun r ↦ tokNat (bufs₁ j r)) =
        (List.ofFn fun r ↦ tokNat (bufs₂ j r)) :=
      encNatList_inj (by simp)
        (fun y hy ↦ by rw [List.mem_ofFn] at hy; rcases hy with ⟨r', rfl⟩; exact tokNat_lt_two _)
        (fun y hy ↦ by rw [List.mem_ofFn] at hy; rcases hy with ⟨r', rfl⟩; exact tokNat_lt_two _)
        hj
    have hr := congrArg (fun xs ↦ xs[r.1]?) hr_list
    simp only [List.getElem?_ofFn, r.2, ↓reduceDIte, Option.some.injEq] at hr
    exact tokNat_injective hr
  exact ⟨hhs, hbufs⟩

private def minFin {n : ℕ} (hn : 0 < n) (f : Fin n → ℕ) : ℕ :=
  (List.finRange n).foldl (fun acc j ↦ min acc (f j)) (f ⟨0, hn⟩)

private lemma minFin_le {n : ℕ} (hn : 0 < n) (f : Fin n → ℕ) (j : Fin n) :
    minFin hn f ≤ f j := by
  have hgen : ∀ (l : List (Fin n)) (a : ℕ),
      List.foldl (fun acc x ↦ min acc (f x)) a l ≤ a ∧
        ∀ x ∈ l, List.foldl (fun acc x ↦ min acc (f x)) a l ≤ f x := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a
      obtain ⟨h1, h2⟩ := ih (min a (f x))
      refine ⟨h1.trans (min_le_left _ _), fun y hy ↦ ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact h1.trans (min_le_right _ _)
      · exact h2 y hy'
  exact (hgen (List.finRange n) (f ⟨0, hn⟩)).2 j (List.mem_finRange j)

private lemma le_minFin {n : ℕ} (hn : 0 < n) (f : Fin n → ℕ) (b : ℕ)
    (hb : ∀ j : Fin n, b ≤ f j) : b ≤ minFin hn f := by
  have hgen : ∀ (l : List (Fin n)) (a : ℕ),
      b ≤ a → (∀ x ∈ l, b ≤ f x) → b ≤ List.foldl (fun acc x ↦ min acc (f x)) a l := by
    intro l
    induction l with
    | nil => intro a ha _; exact ha
    | cons x xs ih =>
      intro a ha hl
      exact ih (min a (f x)) (le_min ha (hl x List.mem_cons_self))
        (fun y hy ↦ hl y (List.mem_cons_of_mem x hy))
  exact hgen (List.finRange n) (f ⟨0, hn⟩) (hb ⟨0, hn⟩) (fun j _ ↦ hb j)

private def stepHeights {n : ℕ} (hn : 0 < n) (hs : Fin n → ℕ) (j : Fin n) : Fin n → ℕ :=
  let hs1 := Function.update hs j (hs j + 1)
  let m := minFin hn hs1
  fun l ↦ hs1 l - m

private def stepBufs {n L : ℕ} (bufs : Fin n → Fin L → TokenColor) (j : Fin n)
    (nc : TokenColor) : Fin n → Fin L → TokenColor :=
  Function.update bufs j fun r ↦ if h : r.1 + 1 < L then bufs j ⟨r.1 + 1, h⟩ else nc

private def stepSumVal (n D L : ℕ)
    (pick : Bool → (Fin n → ℕ) → (Fin n → Fin L → TokenColor) → Option (Fin n))
    (hn : 0 < n) (need : Bool) (w : BST) (hs : Fin n → ℕ)
    (bufs : Fin n → Fin L → TokenColor) : ℕ :=
  match pick need hs bufs with
  | none => 0
  | some j =>
    w.findD (encState n D L (stepHeights hn hs j) (stepBufs bufs j .red)) +
      w.findD (encState n D L (stepHeights hn hs j) (stepBufs bufs j .yellow))

private lemma stepSumVal_eq_of_some {n D L : ℕ}
    {pick : Bool → (Fin n → ℕ) → (Fin n → Fin L → TokenColor) → Option (Fin n)}
    {hn : 0 < n} {need : Bool} {w : BST} {hs : Fin n → ℕ}
    {bufs : Fin n → Fin L → TokenColor} {j : Fin n} (h : pick need hs bufs = some j) :
    stepSumVal n D L pick hn need w hs bufs =
      w.findD (encState n D L (stepHeights hn hs j) (stepBufs bufs j .red)) +
        w.findD (encState n D L (stepHeights hn hs j) (stepBufs bufs j .yellow)) := by
  simp [stepSumVal, h]

private lemma check_bst_step (n D L : ℕ) (hn : 0 < n)
    (pick : Bool → (Fin n → ℕ) → (Fin n → Fin L → TokenColor) → Option (Fin n))
    (need : Bool) (w₀ w₁ : BST) (c d : ℕ)
    (hcheck : w₀.forallPairs (fun k v ↦
      let p := decState n D L k
      (List.finRange n).all (fun j ↦ decide (p.1 j ≤ D)) &&
        decide (encState n D L p.1 p.2 = k) &&
        decide (c * v ≤ d * stepSumVal n D L pick hn need w₁ p.1 p.2)) = true) :
    ∀ hs bufs, (∀ j, hs j ≤ D) →
      c * w₀.findD (encState n D L hs bufs) ≤ d * stepSumVal n D L pick hn need w₁ hs bufs := by
  let f (k : ℕ) : ℕ :=
    let p := decState n D L k
    if (∀ j : Fin n, p.1 j ≤ D) ∧ encState n D L p.1 p.2 = k then
      stepSumVal n D L pick hn need w₁ p.1 p.2
    else 0
  have hf : w₀.forallPairs (fun k v ↦ decide (c * v ≤ d * f k)) = true := by
    have himp : ∀ k v,
        ((let p := decState n D L k
          (List.finRange n).all (fun j ↦ decide (p.1 j ≤ D)) &&
            decide (encState n D L p.1 p.2 = k) &&
            decide (c * v ≤ d * stepSumVal n D L pick hn need w₁ p.1 p.2)) = true) →
        decide (c * v ≤ d * f k) = true := by
      intro k v h
      dsimp only at h
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
        decide_eq_true_eq] at h
      rcases h with ⟨⟨h1, h2⟩, h3⟩
      dsimp only [f]
      rw [decide_eq_true_eq]
      split_ifs with hc
      · exact h3
      · exact absurd ⟨h1, h2⟩ hc
    have hgen : ∀ (t : BST) (P Q : ℕ → ℕ → Bool),
        (∀ k v, P k v = true → Q k v = true) →
        t.forallPairs P = true → t.forallPairs Q = true := by
      intro t P Q hpq
      induction t with
      | empty => intro h; exact h
      | branch k v l r ihl ihr =>
        simp only [BST.forallPairs, Bool.and_eq_true]
        intro ⟨⟨h0, hl⟩, hr⟩
        exact ⟨⟨hpq k v h0, ihl hl⟩, ihr hr⟩
    exact hgen w₀ _ _ himp hcheck
  have hle := BST.forall_le c d f w₀ hf
  intro hs bufs hhs
  have h1 := hle (encState n D L hs bufs)
  dsimp only [f] at h1
  split_ifs at h1 with hdec
  · obtain ⟨hhs_eq, hbufs_eq⟩ := encState_inj hdec.1 hhs hdec.2
    rw [hhs_eq, hbufs_eq] at h1
    exact h1
  · exact h1.trans (Nat.zero_le _)

private def readBufs (n L : ℕ) (i : Fin n → ℕ) (S : Fin n → List TokenColor) :
    Option (Fin n → Fin L → TokenColor) :=
  if h : ∀ j : Fin n, i j + L ≤ (S j).length then
    some fun j r ↦ (S j)[i j + r.1]'(by have := h j; omega)
  else none

private lemma readBufs_prefix {n L : ℕ} {i₀ : Fin n → ℕ} {S S' : Fin n → List TokenColor}
    {bufs : Fin n → Fin L → TokenColor} (hpre : ∀ l, S l <+: S' l)
    (hr : readBufs n L i₀ S = some bufs) : readBufs n L i₀ S' = some bufs := by
  dsimp only [readBufs] at hr ⊢
  split_ifs at hr with hlen
  · split_ifs with hlen'
    · have h1 : (fun l r ↦ (S l)[i₀ l + r.1]'(by have := hlen l; omega)) = bufs :=
        Option.some.inj hr
      congr 1
      rw [← h1]
      funext l r
      exact ((hpre l).getElem (by have := hlen l; omega)).symm
    · exact absurd (fun l ↦ (hlen l).trans (hpre l).length_le) hlen'

private def simMoves (n L : ℕ) (hn : 0 < n)
    (pick : Bool → (Fin n → ℕ) → (Fin n → Fin L → TokenColor) → Option (Fin n))
    (tCur : ℕ) : ℕ → (Fin n → ℕ) → (Fin n → List TokenColor) →
    Option (List (Fin n) × (Fin n → ℕ))
  | 0, i, _ => some ([], i)
  | tRem + 1, i, S =>
    let m := minFin hn i
    let hs : Fin n → ℕ := fun j ↦ i j - m
    match readBufs n L i S with
    | none => none
    | some bufs =>
      match pick (decide (Even tCur)) hs bufs with
      | none => none
      | some j =>
        match simMoves n L hn pick (tCur + 1) tRem (Function.update i j (i j + 1)) S with
        | none => none
        | some (ms, iEnd) => some (j :: ms, iEnd)

private lemma simMoves_length {n L : ℕ} {hn : 0 < n}
    {pick : Bool → (Fin n → ℕ) → (Fin n → Fin L → TokenColor) → Option (Fin n)} :
    ∀ {tCur tRem i₀ S ms iEnd},
      simMoves n L hn pick tCur tRem i₀ S = some (ms, iEnd) →
      ms.length = tRem ∧ ∀ l : Fin n, iEnd l = i₀ l + ms.count l
  | _, 0, i₀, _, ms, iEnd, h => by
    simp only [simMoves, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | tCur, tRem + 1, i₀, S, ms, iEnd, h => by
    simp only [simMoves] at h
    cases hr : readBufs n L i₀ S with
    | none => simp [hr] at h
    | some bufs =>
      simp only [hr] at h
      cases hp : pick (decide (Even tCur)) (fun j ↦ i₀ j - minFin hn i₀) bufs with
      | none => simp [hp] at h
      | some j =>
        simp only [hp] at h
        cases hs : simMoves n L hn pick (tCur + 1) tRem (Function.update i₀ j (i₀ j + 1)) S with
        | none => simp [hs] at h
        | some p =>
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨hlen, hcnt⟩ := simMoves_length hs
          refine ⟨by simp [hlen], fun l ↦ ?_⟩
          rw [hcnt l, List.count_cons]
          by_cases hlj : l = j
          · subst hlj; simp [Function.update_self]; omega
          · simp [Function.update_of_ne hlj, beq_false_of_ne (Ne.symm hlj)]

private lemma simMoves_prefix {n L : ℕ} {hn : 0 < n}
    {pick : Bool → (Fin n → ℕ) → (Fin n → Fin L → TokenColor) → Option (Fin n)} :
    ∀ {tCur tRem i₀ S S' ms iEnd},
      (∀ l : Fin n, S l <+: S' l) →
      simMoves n L hn pick tCur tRem i₀ S = some (ms, iEnd) →
      simMoves n L hn pick tCur tRem i₀ S' = some (ms, iEnd)
  | _, 0, _, _, _, _, _, _, h => h
  | tCur, tRem + 1, i₀, S, S', ms, iEnd, hpre, h => by
    simp only [simMoves] at h ⊢
    cases hr : readBufs n L i₀ S with
    | none => simp [hr] at h
    | some bufs =>
      have hr' : readBufs n L i₀ S' = some bufs := readBufs_prefix hpre hr
      rw [hr']
      simp only [hr] at h
      cases hp : pick (decide (Even tCur)) (fun j ↦ i₀ j - minFin hn i₀) bufs with
      | none => simp [hp] at h
      | some j =>
        simp only [hp] at h ⊢
        cases hs : simMoves n L hn pick (tCur + 1) tRem (Function.update i₀ j (i₀ j + 1)) S with
        | none => simp [hs] at h
        | some p =>
          rw [simMoves_prefix hpre hs]
          simp only [hs] at h
          exact h

private lemma simMoves_snoc {n L : ℕ} {hn : 0 < n}
    {pick : Bool → (Fin n → ℕ) → (Fin n → Fin L → TokenColor) → Option (Fin n)} :
    ∀ {tCur tRem i₀ S ms₀ iE₀ bufsEnd j},
      simMoves n L hn pick tCur tRem i₀ S = some (ms₀, iE₀) →
      readBufs n L iE₀ S = some bufsEnd →
      pick (decide (Even (tCur + tRem))) (fun l ↦ iE₀ l - minFin hn iE₀) bufsEnd = some j →
      simMoves n L hn pick tCur (tRem + 1) i₀ S =
        some (ms₀ ++ [j], Function.update iE₀ j (iE₀ j + 1))
  | tCur, 0, i₀, S, ms₀, iE₀, bufsEnd, j, hsim, hrb, hp => by
    simp only [simMoves, Option.some.injEq, Prod.mk.injEq] at hsim
    rcases hsim with ⟨rfl, rfl⟩
    simp only [Nat.add_zero] at hp
    simp only [simMoves, hrb, hp, List.nil_append]
  | tCur, tRem + 1, i₀, S, ms₀, iE₀, bufsEnd, j, hsim, hrb, hp => by
    rw [simMoves] at hsim
    rw [simMoves]
    cases hr : readBufs n L i₀ S with
    | none => simp [hr] at hsim
    | some bufs =>
      simp only [hr] at hsim ⊢
      cases hp0 : pick (decide (Even tCur)) (fun l ↦ i₀ l - minFin hn i₀) bufs with
      | none => simp [hp0] at hsim
      | some j₀ =>
        simp only [hp0] at hsim ⊢
        cases hs0 : simMoves n L hn pick (tCur + 1) tRem
            (Function.update i₀ j₀ (i₀ j₀ + 1)) S with
        | none => simp [hs0] at hsim
        | some p =>
          simp only [hs0, Option.some.injEq, Prod.mk.injEq] at hsim
          rcases hsim with ⟨rfl, rfl⟩
          have hp' : pick (decide (Even ((tCur + 1) + tRem)))
              (fun l ↦ p.2 l - minFin hn p.2) bufsEnd = some j := by
            simpa [Nat.add_assoc, Nat.add_comm 1 tRem] using hp
          rw [simMoves_snoc hs0 hrb hp']
          simp

private lemma simMoves_hs_le {n D L : ℕ} {hn : 0 < n}
    {pick : Bool → (Fin n → ℕ) → (Fin n → Fin L → TokenColor) → Option (Fin n)}
    (hpick : ∀ need hs bufs j, pick need hs bufs = some j → hs j < D) :
    ∀ {tCur tRem i₀ S ms iEnd},
      (∀ l : Fin n, i₀ l - minFin hn i₀ ≤ D) →
      simMoves n L hn pick tCur tRem i₀ S = some (ms, iEnd) →
      ∀ l : Fin n, iEnd l - minFin hn iEnd ≤ D
  | _, 0, i₀, _, _, _, hle, h => by
    simp only [simMoves, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    exact hle
  | tCur, tRem + 1, i₀, S, ms, iEnd, hle, h => by
    simp only [simMoves] at h
    cases hr : readBufs n L i₀ S with
    | none => simp [hr] at h
    | some bufs =>
      simp only [hr] at h
      cases hp : pick (decide (Even tCur)) (fun j ↦ i₀ j - minFin hn i₀) bufs with
      | none => simp [hp] at h
      | some j =>
        simp only [hp] at h
        have hjlt := hpick _ _ _ _ hp
        have hm_le : minFin hn i₀ ≤ minFin hn (Function.update i₀ j (i₀ j + 1)) := by
          refine le_minFin hn _ _ fun l ↦ ?_
          by_cases hlj : l = j
          · subst hlj
            simp only [Function.update_self]
            exact (minFin_le hn i₀ l).trans (Nat.le_succ _)
          · simp [Function.update_of_ne hlj, minFin_le hn i₀ l]
        have hle' : ∀ l : Fin n, Function.update i₀ j (i₀ j + 1) l -
            minFin hn (Function.update i₀ j (i₀ j + 1)) ≤ D := by
          intro l
          by_cases hlj : l = j
          · subst hlj; simp only [Function.update_self]; omega
          · simp only [Function.update_of_ne hlj]; have := hle l; omega
        cases hs : simMoves n L hn pick (tCur + 1) tRem (Function.update i₀ j (i₀ j + 1)) S with
        | none => simp [hs] at h
        | some p =>
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          exact simMoves_hs_le hpick hle' hs

private lemma applyMovesAux_cons' (n t : ℕ) (j : Fin n) (js : List (Fin n)) :
    applyMovesAux n t (j :: js) =
      Pi.mulSingle j (FreeMonoid.of (moveColor t)) * applyMovesAux n (t + 1) js :=
  rfl

private lemma simMoves_drop {n L : ℕ} {hn : 0 < n} {hL : 0 < L}
    {pick : Bool → (Fin n → ℕ) → (Fin n → Fin L → TokenColor) → Option (Fin n)}
    (hpick : ∀ need hs bufs j, pick need hs bufs = some j →
      bufs j ⟨0, hL⟩ = if need then .red else .yellow) :
    ∀ {tCur tRem i₀ S ms iEnd},
      simMoves n L hn pick tCur tRem i₀ S = some (ms, iEnd) →
      ∀ l : Fin n, (S l).drop (i₀ l) = (applyMovesAux n tCur ms l).toList ++ (S l).drop (iEnd l)
  | _, 0, i₀, S, ms, iEnd, h => by
    simp only [simMoves, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    intro l
    simp [applyMovesAux]
  | tCur, tRem + 1, i₀, S, ms, iEnd, h => by
    simp only [simMoves] at h
    cases hr : readBufs n L i₀ S with
    | none => simp [hr] at h
    | some bufs =>
      simp only [hr] at h
      cases hp : pick (decide (Even tCur)) (fun j ↦ i₀ j - minFin hn i₀) bufs with
      | none => simp [hp] at h
      | some j =>
        simp only [hp] at h
        cases hs : simMoves n L hn pick (tCur + 1) tRem (Function.update i₀ j (i₀ j + 1)) S with
        | none => simp [hs] at h
        | some p =>
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have ih := simMoves_drop hpick hs
          intro l
          have hcol := ih l
          by_cases hlj : l = j
          · subst hlj
            rw [Function.update_self] at hcol
            have hlen_i : i₀ l + L ≤ (S l).length := by
              dsimp only [readBufs] at hr
              split_ifs at hr with hlen
              · exact hlen l
            have hbuf : bufs l ⟨0, hL⟩ = (S l)[i₀ l]'(by omega) := by
              dsimp only [readBufs] at hr
              split_ifs at hr with hlen
              · have hr_fun := Option.some.inj hr
                exact (congrFun (congrFun hr_fun l) ⟨0, hL⟩).symm
            have htok := hpick (decide (Even tCur)) _ bufs l hp
            have hmc : (if decide (Even tCur) then TokenColor.red else .yellow) =
                moveColor tCur := by
              by_cases ht : Even tCur
              · simp [ht, moveColor_even ht]
              · simp [ht, moveColor_odd (Nat.not_even_iff_odd.mp ht)]
            rw [hmc] at htok
            have hget : (S l)[i₀ l]'(by omega) = moveColor tCur := hbuf.symm.trans htok
            rw [applyMovesAux_cons', Pi.mul_apply, Pi.mulSingle_eq_same, FreeMonoid.toList_mul,
              FreeMonoid.toList_of, List.singleton_append, List.cons_append, ← hcol, ← hget,
              ← List.drop_eq_getElem_cons (by omega)]
          · rw [Function.update_of_ne hlj] at hcol
            simp [applyMovesAux_cons', Pi.mulSingle_eq_of_ne hlj, hcol]

private structure GoodStream (n L : ℕ) (hn : 0 < n)
    (pick : Bool → (Fin n → ℕ) → (Fin n → Fin L → TokenColor) → Option (Fin n)) (t : ℕ) where
  cols : Fin n → List TokenColor
  len_sum : ∑ j : Fin n, (cols j).length = t + n * L
  sim_ex : ∃ ms iEnd, simMoves n L hn pick 0 t (fun _ ↦ 0) cols = some (ms, iEnd) ∧
    ∀ j : Fin n, iEnd j + L ≤ (cols j).length

private lemma goodStream_ext {n L : ℕ} {hn : 0 < n}
    {pick : Bool → (Fin n → ℕ) → (Fin n → Fin L → TokenColor) → Option (Fin n)} {t : ℕ}
    {S₁ S₂ : GoodStream n L hn pick t} (h : S₁.cols = S₂.cols) : S₁ = S₂ := by
  cases S₁; cases S₂; simp only at h; subst h; rfl

private instance instFiniteGoodStream (n L : ℕ) (hn : 0 < n)
    (pick : Bool → (Fin n → ℕ) → (Fin n → Fin L → TokenColor) → Option (Fin n)) (t : ℕ) :
    Finite (GoodStream n L hn pick t) := by
  let enc : GoodStream n L hn pick t → Fin n → Fin (t + n * L + 1) → Option TokenColor :=
    fun S j idx ↦ (S.cols j)[idx.1]?
  refine Finite.of_injective enc fun S₁ S₂ h ↦ goodStream_ext (funext fun j ↦ ?_)
  have hlen1 : (S₁.cols j).length ≤ t + n * L := by
    have h1 := Finset.single_le_sum (f := fun l : Fin n ↦ (S₁.cols l).length)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    linarith [S₁.len_sum]
  have hlen2 : (S₂.cols j).length ≤ t + n * L := by
    have h2 := Finset.single_le_sum (f := fun l : Fin n ↦ (S₂.cols l).length)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    linarith [S₂.len_sum]
  refine List.ext_getElem? fun idx ↦ ?_
  by_cases hlt : idx < t + n * L + 1
  · exact congrFun (congrFun h j) ⟨idx, hlt⟩
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private noncomputable instance instFintypeGoodStream (n L : ℕ) (hn : 0 < n)
    (pick : Bool → (Fin n → ℕ) → (Fin n → Fin L → TokenColor) → Option (Fin n)) (t : ℕ) :
    Fintype (GoodStream n L hn pick t) :=
  Fintype.ofFinite _

private noncomputable def goodStreamState {n L : ℕ} {hn : 0 < n}
    {pick : Bool → (Fin n → ℕ) → (Fin n → Fin L → TokenColor) → Option (Fin n)} {t : ℕ}
    (S : GoodStream n L hn pick t) : (Fin n → ℕ) × (Fin n → Fin L → TokenColor) :=
  let iEnd := Classical.choose (Classical.choose_spec S.sim_ex)
  let m := minFin hn iEnd
  (fun j ↦ iEnd j - m,
   fun j r ↦ (S.cols j)[iEnd j + r.1]'(by
     have h2 : iEnd j + L ≤ (S.cols j).length :=
       (Classical.choose_spec (Classical.choose_spec S.sim_ex)).2 j
     exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.2 _) h2))

private lemma sum_count_fin (n : ℕ) (ms : List (Fin n)) :
    ∑ l : Fin n, ms.count l = ms.length := by
  induction ms with
  | nil => simp
  | cons a as ih =>
    simp only [List.count_cons, Finset.sum_add_distrib, ih, List.length_cons]
    have h1 : ∑ l : Fin n, (if a == l then 1 else 0) = 1 := by
      have : (fun l : Fin n ↦ if a == l then 1 else 0) = fun l ↦ if l = a then 1 else 0 := by
        funext l
        by_cases hl : l = a
        · subst hl; simp
        · simp [hl, Ne.symm hl]
      rw [this]
      simp
    omega

private lemma goodStream_len_eq {n L : ℕ} {hn : 0 < n}
    {pick : Bool → (Fin n → ℕ) → (Fin n → Fin L → TokenColor) → Option (Fin n)} {t : ℕ}
    (S : GoodStream n L hn pick t) (l : Fin n) :
    (S.cols l).length = Classical.choose (Classical.choose_spec S.sim_ex) l + L := by
  set ms := Classical.choose S.sim_ex
  set iEnd := Classical.choose (Classical.choose_spec S.sim_ex)
  have hspec := Classical.choose_spec (Classical.choose_spec S.sim_ex)
  have hcnt : ∀ l' : Fin n, iEnd l' = 0 + ms.count l' := (simMoves_length hspec.1).2
  have hlen1 : ms.length = t := (simMoves_length hspec.1).1
  have hsum1 : ∑ l' : Fin n, (iEnd l' + L) = ∑ l' : Fin n, (S.cols l').length := by
    rw [S.len_sum, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    simp_rw [hcnt, zero_add]
    rw [sum_count_fin n ms, hlen1]
  have hiff := Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin n)))
    (f := fun l' ↦ iEnd l' + L) (g := fun l' ↦ (S.cols l').length) (fun l' _ ↦ hspec.2 l')
  exact (hiff.mp hsum1 l (Finset.mem_univ l)).symm

private lemma goodStreamState_hs_le {n D L : ℕ} {hn : 0 < n}
    {pick : Bool → (Fin n → ℕ) → (Fin n → Fin L → TokenColor) → Option (Fin n)}
    (hpick : ∀ need hs bufs j, pick need hs bufs = some j → hs j < D)
    {t : ℕ} (S : GoodStream n L hn pick t) (j : Fin n) :
    (goodStreamState S).1 j ≤ D := by
  have hsim := (Classical.choose_spec (Classical.choose_spec S.sim_ex)).1
  exact simMoves_hs_le hpick (fun _ ↦ by simp) hsim j

private instance instFiniteReachablePos (n t : ℕ) :
    Finite {P : Position n // size P = t ∧ Reachable P} :=
  Finite.of_injective
    (fun x : {P : Position n // size P = t ∧ Reachable P} ↦
      (⟨x.1, x.2.1⟩ : {P : Position n // size P = t}))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun z : {P : Position n // size P = t} ↦ z.1) h))

private lemma goodStream_card_le_F {n L : ℕ} {hn : 0 < n} {hL : 0 < L}
    {pick : Bool → (Fin n → ℕ) → (Fin n → Fin L → TokenColor) → Option (Fin n)}
    (hpick : ∀ need hs bufs j, pick need hs bufs = some j →
      bufs j ⟨0, hL⟩ = if need then .red else .yellow)
    (t : ℕ) :
    Nat.card (GoodStream n L hn pick t) ≤ F n t * 2 ^ (n * L) := by
  let enc : GoodStream n L hn pick t →
      {P : Position n // size P = t ∧ Reachable P} × (Fin n → Fin L → TokenColor) := fun S ↦
    let ms := Classical.choose S.sim_ex
    let iEnd := Classical.choose (Classical.choose_spec S.sim_ex)
    have hspec := Classical.choose_spec (Classical.choose_spec S.sim_ex)
    have hlen : ms.length = t := (simMoves_length hspec.1).1
    (⟨applyMoves n ms, by rw [size_applyMoves, hlen], ⟨ms, rfl⟩⟩,
     fun j r ↦ (S.cols j)[iEnd j + r.1]'(by
       have := hspec.2 j
       have hi : iEnd j = Classical.choose (Classical.choose_spec S.sim_ex) j := rfl
       omega))
  have hinj : Function.Injective enc := by
    intro S₁ S₂ h
    apply goodStream_ext
    funext j
    have hP : applyMoves n (Classical.choose S₁.sim_ex) =
        applyMoves n (Classical.choose S₂.sim_ex) :=
      congrArg (fun p ↦ p.1.1) h
    have htail : (fun l (r : Fin L) ↦ (S₁.cols l)[Classical.choose
        (Classical.choose_spec S₁.sim_ex) l + r.1]'_) =
        (fun l (r : Fin L) ↦ (S₂.cols l)[Classical.choose
        (Classical.choose_spec S₂.sim_ex) l + r.1]'_) :=
      congrArg Prod.snd h
    have hspec1 := Classical.choose_spec (Classical.choose_spec S₁.sim_ex)
    have hspec2 := Classical.choose_spec (Classical.choose_spec S₂.sim_ex)
    have hlen_end1 : ∀ l : Fin n, (S₁.cols l).length =
        Classical.choose (Classical.choose_spec S₁.sim_ex) l + L := goodStream_len_eq S₁
    have hlen_end2 : ∀ l : Fin n, (S₂.cols l).length =
        Classical.choose (Classical.choose_spec S₂.sim_ex) l + L := goodStream_len_eq S₂
    have hd1 := simMoves_drop hpick hspec1.1 j
    have hd2 := simMoves_drop hpick hspec2.1 j
    change (S₁.cols j).drop 0 = (applyMoves n (Classical.choose S₁.sim_ex) j).toList ++
      (S₁.cols j).drop (Classical.choose (Classical.choose_spec S₁.sim_ex) j) at hd1
    change (S₂.cols j).drop 0 = (applyMoves n (Classical.choose S₂.sim_ex) j).toList ++
      (S₂.cols j).drop (Classical.choose (Classical.choose_spec S₂.sim_ex) j) at hd2
    simp only [List.drop_zero] at hd1 hd2
    have hdrop_eq : (S₁.cols j).drop (Classical.choose (Classical.choose_spec S₁.sim_ex) j) =
        (S₂.cols j).drop (Classical.choose (Classical.choose_spec S₂.sim_ex) j) := by
      refine List.ext_getElem (by simp [hlen_end1 j, hlen_end2 j]) fun r hr1 hr2 ↦ ?_
      have hrL : r < L := by rw [List.length_drop, hlen_end1 j] at hr1; omega
      simpa [List.getElem_drop] using congrFun (congrFun htail j) ⟨r, hrL⟩
    rw [hd1, hd2, hP, hdrop_eq]
  have hcard : Nat.card
      ({P : Position n // size P = t ∧ Reachable P} × (Fin n → Fin L → TokenColor)) =
      F n t * 2 ^ (n * L) := by
    rw [Nat.card_prod, F_def, Nat.card_fun, Nat.card_fun,
      Nat.card_eq_fintype_card (α := TokenColor), TokenColor.card_eq_two,
      Nat.card_eq_fintype_card (α := Fin L), Fintype.card_fin,
      Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin, ← pow_mul, mul_comm L n]
  rw [← hcard]
  exact Nat.card_le_card_of_injective enc hinj

private lemma stepHeights_of_update {n : ℕ} (hn : 0 < n) (iEnd : Fin n → ℕ) (j : Fin n) :
    (fun l ↦ Function.update iEnd j (iEnd j + 1) l -
        minFin hn (Function.update iEnd j (iEnd j + 1))) =
      stepHeights hn (fun l ↦ iEnd l - minFin hn iEnd) j := by
  let iEnd' := Function.update iEnd j (iEnd j + 1)
  let m₀ := minFin hn iEnd
  let hs1 := Function.update (fun l ↦ iEnd l - m₀) j ((iEnd j - m₀) + 1)
  have hhs1 : ∀ l, hs1 l = iEnd' l - m₀ := fun l ↦ by
    by_cases hlj : l = j
    · subst hlj; have hm := minFin_le hn iEnd l; simp only [hs1, iEnd', Function.update_self]; omega
    · simp only [hs1, iEnd', Function.update_of_ne hlj]
  have hm_eq : minFin hn iEnd' = m₀ + minFin hn hs1 := by
    apply le_antisymm
    · have hm1 : minFin hn iEnd' - m₀ ≤ minFin hn hs1 :=
        le_minFin hn hs1 _ fun l ↦ by have h1 := minFin_le hn iEnd' l; rw [hhs1 l]; omega
      have hm0 : m₀ ≤ minFin hn iEnd' := le_minFin hn iEnd' m₀ fun l ↦ by
        have h1 := minFin_le hn iEnd l
        by_cases hlj : l = j
        · subst hlj; simp only [iEnd', Function.update_self]; omega
        · simp only [iEnd', Function.update_of_ne hlj]; exact h1
      omega
    · refine le_minFin hn iEnd' _ fun l ↦ ?_
      have h1 := minFin_le hn hs1 l; have hm0 := minFin_le hn iEnd l
      have hi_le : iEnd l ≤ iEnd' l := by
        by_cases hlj : l = j
        · subst hlj; simp [iEnd', Function.update_self]
        · simp [iEnd', Function.update_of_ne hlj]
      rw [hhs1 l] at h1; omega
  funext l; simp only [stepHeights]
  change iEnd' l - minFin hn iEnd' = hs1 l - minFin hn hs1; rw [hm_eq, hhs1 l]; omega

private noncomputable def extendGoodStream {n L : ℕ} {hn : 0 < n}
    {pick : Bool → (Fin n → ℕ) → (Fin n → Fin L → TokenColor) → Option (Fin n)} {t : ℕ}
    (S : GoodStream n L hn pick t) (j : Fin n)
    (hj : pick (decide (Even t)) (goodStreamState S).1 (goodStreamState S).2 = some j)
    (nc : TokenColor) : GoodStream n L hn pick (t + 1) where
  cols := Function.update S.cols j (S.cols j ++ [nc])
  len_sum := by
    have hsum := S.len_sum
    have hsplit : ∑ l : Fin n, (Function.update S.cols j (S.cols j ++ [nc]) l).length =
        ∑ l : Fin n, ((S.cols l).length + if l = j then 1 else 0) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hlj : l = j
      · subst hlj; simp [Function.update_self]
      · simp [hlj]
    rw [hsplit, Finset.sum_add_distrib, hsum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    omega
  sim_ex := by
    set ms := Classical.choose S.sim_ex
    set iEnd := Classical.choose (Classical.choose_spec S.sim_ex)
    have hspec := Classical.choose_spec (Classical.choose_spec S.sim_ex)
    let cols' := Function.update S.cols j (S.cols j ++ [nc])
    have hpre : ∀ l : Fin n, S.cols l <+: cols' l := fun l ↦ by
      by_cases hlj : l = j
      · subst hlj; simp [cols', Function.update_self]
      · simp [cols', Function.update_of_ne hlj]
    have hrb_orig : readBufs n L iEnd S.cols = some (goodStreamState S).2 := by
      dsimp only [readBufs]; split_ifs with hlen <;> [rfl; exact absurd hspec.2 hlen]
    have hrb : readBufs n L iEnd cols' = some (goodStreamState S).2 := readBufs_prefix hpre hrb_orig
    have hp : pick (decide (Even (0 + t))) (fun l ↦ iEnd l - minFin hn iEnd)
        (goodStreamState S).2 = some j := by simpa [goodStreamState] using hj
    refine ⟨ms ++ [j], Function.update iEnd j (iEnd j + 1),
      simMoves_snoc (simMoves_prefix hpre hspec.1) hrb hp, fun l ↦ ?_⟩
    have hl_spec : iEnd l + L ≤ (S.cols l).length := hspec.2 l
    by_cases hlj : l = j
    · subst hlj; simp only [Function.update_self, List.length_append, List.length_singleton]; omega
    · simp only [Function.update_of_ne hlj]; exact hl_spec

private lemma extendGoodStream_state {n L : ℕ} {hn : 0 < n}
    {pick : Bool → (Fin n → ℕ) → (Fin n → Fin L → TokenColor) → Option (Fin n)} {t : ℕ}
    (S : GoodStream n L hn pick t) (j : Fin n)
    (hj : pick (decide (Even t)) (goodStreamState S).1 (goodStreamState S).2 = some j)
    (nc : TokenColor) :
    goodStreamState (extendGoodStream S j hj nc) =
      (stepHeights hn (goodStreamState S).1 j, stepBufs (goodStreamState S).2 j nc) := by
  let S' := extendGoodStream S j hj nc
  set ms := Classical.choose S.sim_ex
  set iEnd := Classical.choose (Classical.choose_spec S.sim_ex)
  have hspec := Classical.choose_spec (Classical.choose_spec S.sim_ex)
  have hpre : ∀ l : Fin n, S.cols l <+: S'.cols l := fun l ↦ by
    by_cases hlj : l = j
    · subst hlj; simp [S', extendGoodStream, Function.update_self]
    · simp [S', extendGoodStream, Function.update_of_ne hlj]
  have hrb_orig : readBufs n L iEnd S.cols = some (goodStreamState S).2 := by
    dsimp only [readBufs]; split_ifs with hlen <;> [rfl; exact absurd hspec.2 hlen]
  have hrb : readBufs n L iEnd S'.cols = some (goodStreamState S).2 :=
    readBufs_prefix hpre hrb_orig
  have hp : pick (decide (Even (0 + t))) (fun l ↦ iEnd l - minFin hn iEnd)
      (goodStreamState S).2 = some j := by simpa [goodStreamState] using hj
  have hsim_eq : simMoves n L hn pick 0 (t + 1) (fun _ ↦ 0) S'.cols =
      some (ms ++ [j], Function.update iEnd j (iEnd j + 1)) :=
    simMoves_snoc (simMoves_prefix hpre hspec.1) hrb hp
  have hspec' := Classical.choose_spec (Classical.choose_spec S'.sim_ex)
  have hpair : (Classical.choose S'.sim_ex, Classical.choose (Classical.choose_spec S'.sim_ex)) =
      (ms ++ [j], Function.update iEnd j (iEnd j + 1)) := by
    simpa only [Option.some.injEq] using hspec'.1.symm.trans hsim_eq
  have hiEnd' : Classical.choose (Classical.choose_spec S'.sim_ex) =
      Function.update iEnd j (iEnd j + 1) := congrArg Prod.snd hpair
  ext1
  · dsimp only [goodStreamState]; rw [hiEnd']; exact stepHeights_of_update hn iEnd j
  · dsimp only [goodStreamState]; funext l r
    have hi_l : Classical.choose (Classical.choose_spec S'.sim_ex) l =
        Function.update iEnd j (iEnd j + 1) l := congrFun hiEnd' l
    have hlt_orig : Classical.choose (Classical.choose_spec S'.sim_ex) l + r.1 <
        (S'.cols l).length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.2 _) (hspec'.2 l)
    have hlt_upd : Function.update iEnd j (iEnd j + 1) l + r.1 < (S'.cols l).length :=
      hi_l ▸ hlt_orig
    have hidx_get :
        (S'.cols l)[Classical.choose (Classical.choose_spec S'.sim_ex) l + r.1]'hlt_orig =
          (S'.cols l)[Function.update iEnd j (iEnd j + 1) l + r.1]'hlt_upd :=
      Option.some.inj (by
        rw [← List.getElem?_eq_getElem hlt_orig, ← List.getElem?_eq_getElem hlt_upd, hi_l])
    refine hidx_get.trans ?_
    by_cases hlj : l = j
    · subst hlj; simp only [S', extendGoodStream, Function.update_self, stepBufs]
      have hlen_j : (S.cols l).length = iEnd l + L := goodStream_len_eq S l
      by_cases hr : r.1 + 1 < L
      · simp only [hr, ↓reduceDIte]
        have hlt : iEnd l + 1 + r.1 < (S.cols l).length := by omega
        rw [List.getElem_append_left hlt]
        have hidx : iEnd l + 1 + r.1 = iEnd l + (r.1 + 1) := by omega
        simp_rw [hidx]; rfl
      · simp only [hr, ↓reduceDIte]
        have heq : iEnd l + 1 + r.1 = (S.cols l).length := by omega
        simp only [heq, List.getElem_concat_length]
    · simp only [S', extendGoodStream, Function.update_of_ne hlj, stepBufs]; rfl

private lemma extendGoodStream_inj_pair {n L : ℕ} {hn : 0 < n}
    {pick : Bool → (Fin n → ℕ) → (Fin n → Fin L → TokenColor) → Option (Fin n)} {t : ℕ}
    {S₁ S₂ : GoodStream n L hn pick t} {j₁ j₂ : Fin n}
    {hj₁ : pick (decide (Even t)) (goodStreamState S₁).1 (goodStreamState S₁).2 = some j₁}
    {hj₂ : pick (decide (Even t)) (goodStreamState S₂).1 (goodStreamState S₂).2 = some j₂}
    {nc₁ nc₂ : TokenColor}
    (h : extendGoodStream S₁ j₁ hj₁ nc₁ = extendGoodStream S₂ j₂ hj₂ nc₂) :
    S₁ = S₂ ∧ nc₁ = nc₂ := by
  have hcols : (extendGoodStream S₁ j₁ hj₁ nc₁).cols =
      (extendGoodStream S₂ j₂ hj₂ nc₂).cols := congrArg GoodStream.cols h
  set ms₁ := Classical.choose S₁.sim_ex
  set iEnd₁ := Classical.choose (Classical.choose_spec S₁.sim_ex)
  have hspec₁ := Classical.choose_spec (Classical.choose_spec S₁.sim_ex)
  set ms₂ := Classical.choose S₂.sim_ex
  set iEnd₂ := Classical.choose (Classical.choose_spec S₂.sim_ex)
  have hspec₂ := Classical.choose_spec (Classical.choose_spec S₂.sim_ex)
  have hpre₁ : ∀ l : Fin n, S₁.cols l <+: (extendGoodStream S₁ j₁ hj₁ nc₁).cols l :=
    fun l ↦ by
      by_cases hlj : l = j₁
      · subst hlj; simp [extendGoodStream, Function.update_self]
      · simp [extendGoodStream, Function.update_of_ne hlj]
  have hpre₂ : ∀ l : Fin n, S₂.cols l <+: (extendGoodStream S₂ j₂ hj₂ nc₂).cols l :=
    fun l ↦ by
      by_cases hlj : l = j₂
      · subst hlj; simp [extendGoodStream, Function.update_self]
      · simp [extendGoodStream, Function.update_of_ne hlj]
  have hsim₁ := simMoves_prefix hpre₁ hspec₁.1
  have hsim₂ := simMoves_prefix hpre₂ hspec₂.1
  rw [← hcols] at hsim₂
  have hpair : (ms₁, iEnd₁) = (ms₂, iEnd₂) := by
    simpa only [Option.some.injEq] using hsim₁.symm.trans hsim₂
  have hiEnd_eq : iEnd₁ = iEnd₂ := congrArg Prod.snd hpair
  have hstate_eq : goodStreamState S₁ = goodStreamState S₂ := by
    ext1
    · change (fun j ↦ iEnd₁ j - minFin hn iEnd₁) = fun j ↦ iEnd₂ j - minFin hn iEnd₂
      rw [hiEnd_eq]
    · dsimp only [goodStreamState]; funext l r
      have hl₁ : iEnd₁ l + L ≤ (S₁.cols l).length := hspec₁.2 l
      have hl₂ : iEnd₂ l + L ≤ (S₂.cols l).length := hspec₂.2 l
      have hlt₁ : iEnd₁ l + r.1 < (S₁.cols l).length := by omega
      have hlt₂ : iEnd₂ l + r.1 < (S₂.cols l).length := by omega
      have hget_pre : ∀ {xs ys : List TokenColor} {idx : ℕ} (hi : idx < xs.length)
          (hp : xs <+: ys), some (xs[idx]'hi) = ys[idx]? := fun hi hp ↦ by
        rw [List.getElem?_eq_getElem (hi.trans_le hp.length_le), hp.getElem hi]
      apply Option.some.inj
      change some ((S₁.cols l)[iEnd₁ l + r.1]'hlt₁) = some ((S₂.cols l)[iEnd₂ l + r.1]'hlt₂)
      rw [hget_pre hlt₁ (hpre₁ l), hget_pre hlt₂ (hpre₂ l), hcols]
      congr 1; exact congrArg (· + r.1) (congrFun hiEnd_eq l)
  have hj_eq : j₁ = j₂ := by
    have hopt : some j₁ = some j₂ := by
      rw [← hj₁, ← hj₂, hstate_eq]
    exact Option.some.inj hopt
  have hS_eq : S₁ = S₂ := by
    apply goodStream_ext
    funext l
    by_cases hlj : l = j₁
    · subst hlj
      have hcol := congrFun hcols l
      simp only [extendGoodStream, ← hj_eq, Function.update_self] at hcol
      have hlen12 : (S₁.cols l).length = (S₂.cols l).length := by
        rw [goodStream_len_eq S₁ l, goodStream_len_eq S₂ l]
        exact congrArg (· + L) (congrFun hiEnd_eq l)
      exact (List.append_inj hcol hlen12).1
    · have hcol := congrFun hcols l
      have hlj2 : l ≠ j₂ := hj_eq ▸ hlj
      simpa [extendGoodStream, Function.update_of_ne hlj, Function.update_of_ne hlj2] using hcol
  have hnc_eq : nc₁ = nc₂ := by
    have hcol := congrFun hcols j₁
    simp only [extendGoodStream, ← hj_eq, Function.update_self] at hcol
    have hlen12 : (S₁.cols j₁).length = (S₂.cols j₁).length := by
      rw [goodStream_len_eq S₁ j₁, goodStream_len_eq S₂ j₁]
      exact congrArg (· + L) (congrFun hiEnd_eq j₁)
    have hsing := (List.append_inj hcol hlen12).2
    simpa using hsing
  exact ⟨hS_eq, hnc_eq⟩

private lemma goodStream_step_sum {n D L : ℕ} {hn : 0 < n}
    {pick : Bool → (Fin n → ℕ) → (Fin n → Fin L → TokenColor) → Option (Fin n)}
    (hpick : ∀ need hs bufs j, pick need hs bufs = some j → hs j < D)
    (t : ℕ) (w₀ w₁ : BST) (c d : ℕ)
    (hstep : ∀ hs bufs, (∀ j, hs j ≤ D) →
      c * w₀.findD (encState n D L hs bufs) ≤
        d * stepSumVal n D L pick hn (decide (Even t)) w₁ hs bufs) :
    c * ∑ S : GoodStream n L hn pick t,
        w₀.findD (encState n D L (goodStreamState S).1 (goodStreamState S).2) ≤
      d * ∑ S' : GoodStream n L hn pick (t + 1),
        w₁.findD (encState n D L (goodStreamState S').1 (goodStreamState S').2) := by
  classical
  let f (S : GoodStream n L hn pick t) : ℕ :=
    w₀.findD (encState n D L (goodStreamState S).1 (goodStreamState S).2)
  let g (S' : GoodStream n L hn pick (t + 1)) : ℕ :=
    w₁.findD (encState n D L (goodStreamState S').1 (goodStreamState S').2)
  have hstepS : ∀ S : GoodStream n L hn pick t,
      c * f S ≤ d * stepSumVal n D L pick hn (decide (Even t)) w₁
        (goodStreamState S).1 (goodStreamState S).2 := fun S ↦
    hstep (goodStreamState S).1 (goodStreamState S).2 (goodStreamState_hs_le hpick S)
  have hsum1 : c * ∑ S : GoodStream n L hn pick t, f S ≤
      d * ∑ S : GoodStream n L hn pick t,
        stepSumVal n D L pick hn (decide (Even t)) w₁
          (goodStreamState S).1 (goodStreamState S).2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun S _ ↦ hstepS S
  let Fset : Finset (GoodStream n L hn pick t) :=
    Finset.univ.filter fun S ↦
      (pick (decide (Even t)) (goodStreamState S).1 (goodStreamState S).2).isSome = true
  have hsum_filter : ∑ S : GoodStream n L hn pick t,
        stepSumVal n D L pick hn (decide (Even t)) w₁
          (goodStreamState S).1 (goodStreamState S).2 =
      ∑ S ∈ Fset,
        stepSumVal n D L pick hn (decide (Even t)) w₁
          (goodStreamState S).1 (goodStreamState S).2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ Fset) fun S _ hS ↦ ?_
    have hnone : pick (decide (Even t)) (goodStreamState S).1 (goodStreamState S).2 = none := by
      simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      cases hp : pick (decide (Even t)) (goodStreamState S).1 (goodStreamState S).2
      · rfl
      · simp [hp] at hS
    simp [stepSumVal, hnone]
  let ext (S : {x // x ∈ Fset}) (nc : TokenColor) : GoodStream n L hn pick (t + 1) :=
    extendGoodStream S.1 (Option.get _ (Finset.mem_filter.mp S.2).2) (Option.some_get _).symm nc
  have hsum_attach : ∑ S ∈ Fset,
        stepSumVal n D L pick hn (decide (Even t)) w₁
          (goodStreamState S).1 (goodStreamState S).2 =
      ∑ S ∈ Fset.attach, (g (ext S .red) + g (ext S .yellow)) := by
    rw [← Finset.sum_attach Fset]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    dsimp only [g, ext]
    rw [stepSumVal_eq_of_some (Option.some_get (Finset.mem_filter.mp S.2).2).symm]
    simp only [extendGoodStream_state]
  have hinjRed : ∀ S₁ ∈ Fset.attach, ∀ S₂ ∈ Fset.attach,
      ext S₁ .red = ext S₂ .red → S₁ = S₂ := fun S₁ _ S₂ _ h ↦
    Subtype.ext (extendGoodStream_inj_pair h).1
  have hinjYel : ∀ S₁ ∈ Fset.attach, ∀ S₂ ∈ Fset.attach,
      ext S₁ .yellow = ext S₂ .yellow → S₁ = S₂ := fun S₁ _ S₂ _ h ↦
    Subtype.ext (extendGoodStream_inj_pair h).1
  let imRed := Fset.attach.image fun S ↦ ext S .red
  let imYel := Fset.attach.image fun S ↦ ext S .yellow
  have hdisj : Disjoint imRed imYel := by
    rw [Finset.disjoint_left]
    intro S' h1 h2
    rcases Finset.mem_image.mp h1 with ⟨S₁, _, hS₁⟩
    rcases Finset.mem_image.mp h2 with ⟨S₂, _, hS₂⟩
    have hnc := (extendGoodStream_inj_pair (hS₁.trans hS₂.symm)).2
    cases hnc
  have hsum_split : ∑ S ∈ Fset.attach, (g (ext S .red) + g (ext S .yellow)) ≤
      ∑ S' : GoodStream n L hn pick (t + 1), g S' := by
    rw [Finset.sum_add_distrib, ← Finset.sum_image hinjRed, ← Finset.sum_image hinjYel,
      ← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  exact hsum1.trans (Nat.mul_le_mul_left d ((hsum_filter.trans hsum_attach).symm ▸ hsum_split))

private lemma goodStream_zero_sum_pos {n D L : ℕ} {hn : 0 < n}
    (pick : Bool → (Fin n → ℕ) → (Fin n → Fin L → TokenColor) → Option (Fin n))
    (w₀ : BST) (bufs₀ : Fin n → Fin L → TokenColor)
    (hinit : 0 < w₀.findD (encState n D L (fun _ ↦ 0) bufs₀)) :
    0 < ∑ S : GoodStream n L hn pick 0,
      w₀.findD (encState n D L (goodStreamState S).1 (goodStreamState S).2) := by
  let cols₀ : Fin n → List TokenColor := fun j ↦ List.ofFn (bufs₀ j)
  have hlen₀ : ∑ j : Fin n, (cols₀ j).length = 0 + n * L := by
    simp [cols₀]
  have hsim₀ : ∃ ms iEnd, simMoves n L hn pick 0 0 (fun _ ↦ 0) cols₀ = some (ms, iEnd) ∧
      ∀ j : Fin n, iEnd j + L ≤ (cols₀ j).length :=
    ⟨[], fun _ ↦ 0, rfl, fun j ↦ by simp [cols₀]⟩
  let S₀ : GoodStream n L hn pick 0 := ⟨cols₀, hlen₀, hsim₀⟩
  have hstate₀ : goodStreamState S₀ = (fun _ ↦ 0, bufs₀) := by
    have hspec := Classical.choose_spec (Classical.choose_spec S₀.sim_ex)
    have hsim_eq : (Classical.choose S₀.sim_ex,
        Classical.choose (Classical.choose_spec S₀.sim_ex)) = ([], fun _ ↦ 0) := by
      have : simMoves n L hn pick 0 0 (fun _ ↦ 0) cols₀ = some ([], fun _ ↦ 0) := rfl
      simpa [Option.some.injEq] using hspec.1.symm.trans this
    have hiEnd : Classical.choose (Classical.choose_spec S₀.sim_ex) = fun _ ↦ 0 :=
      congrArg Prod.snd hsim_eq
    have hmin : minFin hn (fun _ : Fin n ↦ 0) = 0 :=
      Nat.eq_zero_of_le_zero (minFin_le hn (fun _ ↦ 0) ⟨0, hn⟩)
    ext1
    · dsimp only [goodStreamState]; rw [hiEnd, hmin]; funext j; rfl
    · dsimp only [goodStreamState]; funext j r
      have hj0 : Classical.choose (Classical.choose_spec S₀.sim_ex) j = 0 := congrFun hiEnd j
      simp only [hj0, zero_add]
      change (List.ofFn (bufs₀ j))[r.1]'(by simp) = bufs₀ j r
      rw [List.getElem_ofFn]
  have hle : w₀.findD (encState n D L (goodStreamState S₀).1 (goodStreamState S₀).2) ≤
      ∑ S : GoodStream n L hn pick 0,
        w₀.findD (encState n D L (goodStreamState S).1 (goodStreamState S).2) :=
    Finset.single_le_sum (f := fun S : GoodStream n L hn pick 0 ↦
      w₀.findD (encState n D L (goodStreamState S).1 (goodStreamState S).2))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ S₀)
  rw [hstate₀] at hle
  exact lt_of_lt_of_le hinit hle

private lemma growthRate_ge_of_witness {n D L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (pick : Bool → (Fin n → ℕ) → (Fin n → Fin L → TokenColor) → Option (Fin n))
    (hpick : ∀ need hs bufs j, pick need hs bufs = some j →
      bufs j ⟨0, hL⟩ = (if need then .red else .yellow) ∧ hs j < D)
    (w₀ w₁ : BST) (c d : ℕ) (hd : 0 < d)
    (hstep0 : ∀ hs bufs, (∀ j, hs j ≤ D) →
      w₀.findD (encState n D L hs bufs) ≤ stepSumVal n D L pick hn true w₁ hs bufs)
    (hstep1 : ∀ hs bufs, (∀ j, hs j ≤ D) →
      c * w₁.findD (encState n D L hs bufs) ≤ d * stepSumVal n D L pick hn false w₀ hs bufs)
    (bufs₀ : Fin n → Fin L → TokenColor)
    (hinit : 0 < w₀.findD (encState n D L (fun _ ↦ 0) bufs₀))
    (q : ℝ) (hq0 : 0 < q) (hq_sq : q ^ 2 * (d : ℝ) < (c : ℝ)) :
    q ≤ growthRate n := by
  let sum0 (t : ℕ) : ℕ := ∑ S : GoodStream n L hn pick t,
    w₀.findD (encState n D L (goodStreamState S).1 (goodStreamState S).2)
  let sum1 (t : ℕ) : ℕ := ∑ S : GoodStream n L hn pick t,
    w₁.findD (encState n D L (goodStreamState S).1 (goodStreamState S).2)
  have hpick_lt : ∀ need hs bufs j, pick need hs bufs = some j → hs j < D :=
    fun need hs bufs j h ↦ (hpick need hs bufs j h).2
  have hpick_tok : ∀ need hs bufs j, pick need hs bufs = some j →
      bufs j ⟨0, hL⟩ = if need then .red else .yellow :=
    fun need hs bufs j h ↦ (hpick need hs bufs j h).1
  have h2step : ∀ k : ℕ, c * sum0 (2 * k) ≤ d * sum0 (2 * (k + 1)) := by
    intro k
    have hev : decide (Even (2 * k)) = true := by simp
    have hodd : decide (Even (2 * k + 1)) = false := by simp [Nat.not_even_bit1]
    have ha : sum0 (2 * k) ≤ sum1 (2 * k + 1) := by
      simpa [sum0, sum1] using goodStream_step_sum hpick_lt (2 * k) w₀ w₁ 1 1 (by
        simpa [hev] using hstep0)
    have hb : c * sum1 (2 * k + 1) ≤ d * sum0 (2 * k + 2) := by
      simpa [sum0, sum1] using goodStream_step_sum hpick_lt (2 * k + 1) w₁ w₀ c d (by
        simpa [hodd] using hstep1)
    have hmul : c * sum0 (2 * k) ≤ c * sum1 (2 * k + 1) := Nat.mul_le_mul_left c ha
    exact hmul.trans (by simpa [Nat.mul_add] using hb)
  have hpow : ∀ k : ℕ, c ^ k * sum0 0 ≤ d ^ k * sum0 (2 * k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        c ^ (k + 1) * sum0 0 = c * (c ^ k * sum0 0) := by ring
        _ ≤ c * (d ^ k * sum0 (2 * k)) := Nat.mul_le_mul_left c ih
        _ = d ^ k * (c * sum0 (2 * k)) := by ring
        _ ≤ d ^ k * (d * sum0 (2 * (k + 1))) := Nat.mul_le_mul_left (d ^ k) (h2step k)
        _ = d ^ (k + 1) * sum0 (2 * (k + 1)) := by ring
  have hsum_ub : ∀ t : ℕ, sum0 t ≤ F n t * 2 ^ (n * L) * w₀.maxVal := by
    intro t
    have hcard_sum : sum0 t ≤
        (Finset.univ : Finset (GoodStream n L hn pick t)).card * w₀.maxVal := by
      rw [← smul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun S _ ↦ BST.findD_le_maxVal w₀ _
    rw [Finset.card_univ, Fintype.card_eq_nat_card] at hcard_sum
    exact hcard_sum.trans (Nat.mul_le_mul_right _ (goodStream_card_le_F hpick_tok t))
  have hs0_pos : (0 : ℝ) < sum0 0 := Nat.cast_pos.mpr (goodStream_zero_sum_pos pick w₀ bufs₀ hinit)
  refine le_ciInf fun m ↦ ?_
  have hm_pos : 0 < m.1 := m.2
  have hm_real : (0 : ℝ) < m.1 := Nat.cast_pos.mpr hm_pos
  have hqm : q ^ m.1 ≤ (F n m.1 : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hdq_pos : (0 : ℝ) < (d : ℝ) * q ^ 2 := by positivity
    have hratio : 1 < ((c : ℝ) / ((d : ℝ) * q ^ 2)) ^ m.1 :=
      one_lt_pow₀ ((one_lt_div hdq_pos).mpr (by linarith [hq_sq])) hm_pos.ne'
    have hlim : Tendsto (fun t : ℕ ↦ (((c : ℝ) / ((d : ℝ) * q ^ 2)) ^ m.1) ^ t) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hratio
    let C : ℝ := ((2 ^ (n * L) * w₀.maxVal : ℕ) : ℝ)
    rcases eventually_atTop.mp (hlim.eventually_gt_atTop (C / (sum0 0 : ℝ))) with ⟨T, hT⟩
    have hT0 := hT T le_rfl
    have hnat : c ^ (m.1 * T) * sum0 0 ≤
        d ^ (m.1 * T) * ((F n m.1) ^ (2 * T) * (2 ^ (n * L) * w₀.maxVal)) := by
      have h1 := (hpow (m.1 * T)).trans (Nat.mul_le_mul_left _ (hsum_ub (2 * (m.1 * T))))
      have h2 : F n (2 * (m.1 * T)) ≤ (F n m.1) ^ (2 * T) := by
        rw [show 2 * (m.1 * T) = (2 * T) * m.1 by ring]
        exact F_mul_le_pow n m.1 (2 * T)
      have h3 : F n (2 * (m.1 * T)) * 2 ^ (n * L) * w₀.maxVal ≤
          (F n m.1) ^ (2 * T) * (2 ^ (n * L) * w₀.maxVal) := by
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (2 ^ (n * L) * w₀.maxVal) h2
      exact h1.trans (Nat.mul_le_mul_left _ h3)
    have hreal : (c : ℝ) ^ (m.1 * T) * (sum0 0 : ℝ) ≤
        ((d : ℝ) * q ^ 2) ^ (m.1 * T) * C := by
      have hcast : ((c ^ (m.1 * T) * sum0 0 : ℕ) : ℝ) ≤
          ((d ^ (m.1 * T) * ((F n m.1) ^ (2 * T) * (2 ^ (n * L) * w₀.maxVal)) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      push_cast at hcast
      have hFpow : (F n m.1 : ℝ) ^ (2 * T) ≤ (q ^ m.1) ^ (2 * T) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hlt.le _
      have hqeq : (q ^ m.1) ^ (2 * T) = (q ^ 2) ^ (m.1 * T) := by
        rw [← pow_mul, ← pow_mul, show m.1 * (2 * T) = 2 * (m.1 * T) by ring]
      calc
        (c : ℝ) ^ (m.1 * T) * (sum0 0 : ℝ)
          ≤ (d : ℝ) ^ (m.1 * T) * ((F n m.1 : ℝ) ^ (2 * T) * C) := by
            simpa [C] using hcast
        _ ≤ (d : ℝ) ^ (m.1 * T) * ((q ^ m.1) ^ (2 * T) * C) := by
            gcongr
        _ = ((d : ℝ) * q ^ 2) ^ (m.1 * T) * C := by
            rw [hqeq, mul_pow, mul_assoc]
    have hden_pos : (0 : ℝ) < ((d : ℝ) * q ^ 2) ^ (m.1 * T) * (sum0 0 : ℝ) := by positivity
    have hcontra : (((c : ℝ) / ((d : ℝ) * q ^ 2)) ^ m.1) ^ T ≤ C / (sum0 0 : ℝ) := by
      rw [← pow_mul, div_pow, div_le_div_iff₀ (by positivity) hs0_pos]
      simpa [mul_comm] using hreal
    exact (not_le_of_gt hT0) hcontra
  calc
    q = (q ^ m.1) ^ ((m.1 : ℝ)⁻¹) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, mul_inv_cancel₀ hm_real.ne',
        Real.rpow_one]
    _ ≤ (F n m.1 : ℝ) ^ ((m.1 : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by positivity) hqm (by positivity)

/-! ### Instantiation for `n = 2` (`1.73322 < λ_2`) and `n = 4` (`1.84504 < λ_4`) -/

private def pick2 (need : Bool) (hs : Fin 2 → ℕ) (bufs : Fin 2 → Fin 2 → TokenColor) :
    Option (Fin 2) :=
  let needC : TokenColor := if need then .red else .yellow
  let ok0 : Bool := hs 0 < 4 && bufs 0 0 == needC
  let ok1 : Bool := hs 1 < 4 && bufs 1 0 == needC
  if ok0 && ok1 then
    if bufs 0 1 != needC && bufs 1 1 == needC then some 0
    else if bufs 1 1 != needC && bufs 0 1 == needC then some 1
    else if hs 0 ≤ hs 1 then some 0 else some 1
  else if ok0 then some 0
  else if ok1 then some 1
  else none

private lemma hpick2 (need : Bool) (hs : Fin 2 → ℕ) (bufs : Fin 2 → Fin 2 → TokenColor)
    (j : Fin 2) (h : pick2 need hs bufs = some j) :
    bufs j ⟨0, by decide⟩ = (if need then .red else .yellow) ∧ hs j < 4 := by
  dsimp only [pick2] at h
  split_ifs at h <;> simp_all

private def w2Pairs0 : List (ℕ × ℕ) :=
  [(1, 75), (2, 66), (3, 98), (4, 75), (6, 98), (8, 66), (9, 98), (10, 98), (11, 26), (12, 98),
   (14, 26), (17, 71), (18, 46), (19, 99), (20, 71), (22, 99), (24, 71), (25, 94), (26, 99),
   (27, 38), (28, 94), (30, 22), (33, 69), (34, 39), (35, 95), (36, 69), (38, 95), (40, 78),
   (41, 83), (42, 95), (43, 41), (44, 80), (49, 54), (51, 86), (52, 54), (54, 86), (56, 77),
   (57, 76), (58, 88), (59, 45), (60, 68), (65, 49), (67, 70), (72, 74), (73, 50), (74, 75),
   (75, 44), (81, 71), (82, 71), (83, 94), (84, 71), (86, 94), (88, 46), (89, 99), (90, 99),
   (91, 22), (92, 99), (94, 38), (161, 69), (162, 78), (163, 80), (164, 69), (166, 83), (168, 39),
   (169, 95), (170, 95), (172, 95), (174, 41), (241, 54), (242, 77), (243, 68), (244, 54),
   (246, 76), (249, 86), (250, 88), (252, 86), (254, 45), (322, 74), (324, 49), (326, 50),
   (330, 75), (332, 70), (334, 44)]

private def w2Pairs1 : List (ℕ × ℕ) :=
  [(1, 15), (3, 56), (4, 15), (5, 56), (6, 56), (7, 38), (9, 56), (11, 43), (12, 56), (13, 38),
   (14, 43), (17, 12), (19, 54), (20, 21), (21, 57), (22, 54), (23, 41), (25, 57), (27, 41),
   (28, 57), (29, 26), (30, 41), (35, 46), (36, 23), (37, 54), (38, 48), (39, 45), (41, 54),
   (43, 40), (44, 54), (45, 22), (46, 40), (51, 39), (52, 25), (53, 50), (54, 44), (55, 45),
   (57, 49), (59, 31), (60, 49), (62, 31), (68, 25), (69, 43), (70, 29), (71, 43), (76, 40),
   (78, 28), (81, 21), (83, 57), (84, 12), (85, 57), (86, 57), (87, 26), (89, 54), (91, 41),
   (92, 54), (93, 41), (94, 41), (161, 23), (163, 54), (165, 54), (166, 54), (167, 22), (169, 48),
   (171, 40), (172, 46), (173, 45), (174, 40), (241, 25), (243, 49), (245, 50), (246, 49),
   (249, 44), (251, 31), (252, 39), (253, 45), (254, 31), (321, 25), (323, 40), (325, 43),
   (329, 29), (331, 28), (333, 43)]

private lemma w2_check0 :
    (BST.ofListN w2Pairs0 83).forallPairs (fun k v ↦
      let p := decState 2 4 2 k
      (List.finRange 2).all (fun j ↦ decide (p.1 j ≤ 4)) &&
        decide (encState 2 4 2 p.1 p.2 = k) &&
        decide (1 * v ≤ 1 * stepSumVal 2 4 2 pick2 (by decide) true
          (BST.ofListN w2Pairs1 83) p.1 p.2)) = true := by
  decide

private lemma w2_check1 :
    (BST.ofListN w2Pairs1 83).forallPairs (fun k v ↦
      let p := decState 2 4 2 k
      (List.finRange 2).all (fun j ↦ decide (p.1 j ≤ 4)) &&
        decide (encState 2 4 2 p.1 p.2 = k) &&
        decide (301 * v ≤ 100 * stepSumVal 2 4 2 pick2 (by decide) false
          (BST.ofListN w2Pairs0 83) p.1 p.2)) = true := by
  decide

private lemma w2_init_pos :
    0 < (BST.ofListN w2Pairs0 83).findD
      (encState 2 4 2 (fun _ ↦ 0) (fun _ r ↦ if r.1 = 0 then .red else .yellow)) := by
  decide

/-- Unconditional lower bound `1.73322 < λ_2`. -/
theorem lt_growthRate_two : 1.73322 < growthRate 2 := by
  have hq : (1.734 : ℝ) ≤ growthRate 2 := by
    refine growthRate_ge_of_witness (n := 2) (D := 4) (L := 2) (by decide) (by decide) pick2
      hpick2 (BST.ofListN w2Pairs0 83) (BST.ofListN w2Pairs1 83) 301 100 (by decide) ?_ ?_
      (fun _ r ↦ if r.1 = 0 then .red else .yellow) w2_init_pos 1.734 (by norm_num) (by norm_num)
    · simpa only [one_mul] using check_bst_step 2 4 2 (by decide) pick2 true
        (BST.ofListN w2Pairs0 83) (BST.ofListN w2Pairs1 83) 1 1 w2_check0
    · exact check_bst_step 2 4 2 (by decide) pick2 false
        (BST.ofListN w2Pairs1 83) (BST.ofListN w2Pairs0 83) 301 100 w2_check1
  linarith

private def pick4 (need : Bool) (hs : Fin 4 → ℕ) (bufs : Fin 4 → Fin 1 → TokenColor) :
    Option (Fin 4) :=
  let needC : TokenColor := if need then .red else .yellow
  (List.finRange 4).foldl (fun acc j ↦
    if hs j < 2 && bufs j 0 == needC then
      match acc with
      | none => some j
      | some j₀ => if hs j < hs j₀ then some j else some j₀
    else acc) none

private lemma hpick4 (need : Bool) (hs : Fin 4 → ℕ) (bufs : Fin 4 → Fin 1 → TokenColor)
    (j : Fin 4) (h : pick4 need hs bufs = some j) :
    bufs j ⟨0, by decide⟩ = (if need then .red else .yellow) ∧ hs j < 2 := by
  dsimp only [pick4] at h
  have hgen : ∀ (l : List (Fin 4)) (acc : Option (Fin 4)),
      (∀ x, acc = some x → hs x < 2 ∧ bufs x 0 = if need then .red else .yellow) →
      l.foldl (fun acc j ↦
        if hs j < 2 && bufs j 0 == if need then .red else .yellow then
          match acc with | none => some j | some j₀ => if hs j < hs j₀ then some j else some j₀
        else acc) acc = some j →
      bufs j ⟨0, by decide⟩ = (if need then .red else .yellow) ∧ hs j < 2 := by
    intro l
    induction l with
    | nil =>
      intro acc hacc hf
      have := hacc j hf
      exact ⟨this.2, this.1⟩
    | cons x xs ih =>
      intro acc hacc hf
      apply ih _ (fun y hy ↦ ?_) hf
      dsimp only at hy
      by_cases hok : (hs x < 2 && bufs x 0 == if need then .red else .yellow) = true
      · simp only [hok, ↓reduceIte] at hy
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
        cases acc with
        | none => simp only [Option.some.injEq] at hy; subst hy; exact hok
        | some j₀ =>
          dsimp only at hy
          by_cases hlt : hs x < hs j₀
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at hy; subst hy; exact hok
          · simp only [hlt, ↓reduceIte] at hy; exact hacc y hy
      · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hy
        exact hacc y hy
  exact hgen (List.finRange 4) none (fun _ h0 ↦ by simp at h0) h

private def w4Pairs0 : List (ℕ × ℕ) :=
  [(0, 13), (1, 73), (2, 73), (3, 84), (4, 73), (5, 84), (6, 84), (7, 45), (8, 73), (9, 84),
   (10, 84), (11, 45), (12, 84), (13, 45), (14, 45), (32, 21), (33, 24), (34, 73), (35, 80),
   (36, 73), (37, 80), (38, 67), (39, 53), (40, 73), (41, 80), (42, 67), (43, 53), (44, 67),
   (45, 53), (64, 25), (65, 71), (66, 71), (67, 83), (68, 71), (69, 83), (70, 83), (71, 50),
   (72, 71), (73, 83), (74, 83), (75, 50), (76, 83), (77, 37), (78, 37), (96, 21), (97, 73),
   (98, 24), (99, 80), (100, 73), (101, 67), (102, 80), (103, 53), (104, 73), (105, 67),
   (106, 80), (107, 53), (108, 67), (110, 53), (128, 28), (129, 45), (130, 45), (131, 39),
   (132, 73), (133, 80), (134, 80), (135, 53), (136, 73), (137, 80), (138, 80), (139, 53),
   (160, 25), (161, 71), (162, 71), (163, 83), (164, 71), (165, 83), (166, 83), (167, 50),
   (168, 71), (169, 83), (170, 83), (171, 37), (172, 83), (173, 50), (174, 37), (192, 25),
   (193, 71), (194, 71), (195, 83), (196, 71), (197, 83), (198, 83), (199, 50), (200, 71),
   (201, 83), (202, 83), (203, 37), (204, 83), (205, 37), (206, 50), (224, 28), (225, 58),
   (226, 73), (227, 84), (228, 73), (229, 84), (230, 80), (231, 49), (232, 73), (233, 84),
   (234, 80), (235, 49), (236, 80), (237, 49), (256, 28), (257, 73), (258, 58), (259, 84),
   (260, 73), (261, 80), (262, 84), (263, 49), (264, 73), (265, 80), (266, 84), (267, 49),
   (268, 80), (270, 49), (288, 21), (289, 73), (290, 73), (291, 67), (292, 24), (293, 80),
   (294, 80), (295, 53), (296, 73), (297, 67), (298, 67), (300, 80), (301, 53), (302, 53),
   (320, 28), (321, 45), (322, 73), (323, 80), (324, 45), (325, 39), (326, 80), (327, 53),
   (328, 73), (329, 80), (332, 80), (333, 53), (352, 28), (353, 73), (354, 73), (355, 80),
   (356, 58), (357, 84), (358, 84), (359, 49), (360, 73), (361, 80), (362, 80), (364, 84),
   (365, 49), (366, 49), (384, 28), (385, 73), (386, 45), (387, 80), (388, 45), (389, 80),
   (390, 39), (391, 53), (392, 73), (394, 80), (396, 80), (398, 53), (416, 25), (417, 71),
   (418, 71), (419, 83), (420, 71), (421, 83), (422, 83), (423, 50), (448, 25), (449, 71),
   (450, 71), (451, 83), (452, 71), (453, 83), (454, 83), (455, 37), (456, 71), (457, 83),
   (458, 83), (459, 50), (460, 83), (461, 50), (462, 37), (480, 25), (481, 71), (482, 71),
   (483, 83), (484, 71), (485, 83), (486, 83), (487, 37), (488, 71), (489, 83), (490, 83),
   (491, 50), (492, 83), (493, 37), (494, 50), (512, 28), (513, 58), (514, 73), (515, 84),
   (516, 73), (517, 84), (518, 80), (519, 49), (520, 73), (521, 84), (522, 80), (523, 49),
   (524, 80), (525, 49), (544, 28), (545, 73), (546, 58), (547, 84), (548, 73), (549, 80),
   (550, 84), (551, 49), (552, 73), (553, 80), (554, 84), (555, 49), (556, 80), (558, 49),
   (576, 25), (577, 71), (578, 71), (579, 83), (580, 71), (581, 83), (582, 83), (583, 37),
   (584, 71), (585, 83), (586, 83), (587, 37), (588, 83), (589, 50), (590, 50), (608, 28),
   (609, 58), (610, 73), (611, 84), (612, 73), (613, 84), (614, 80), (615, 49), (616, 73),
   (617, 84), (618, 80), (619, 49), (620, 80), (621, 49), (672, 28), (673, 73), (674, 58),
   (675, 84), (676, 73), (677, 80), (678, 84), (679, 49), (680, 73), (681, 80), (682, 84),
   (683, 49), (684, 80), (686, 49), (736, 28), (737, 73), (738, 73), (739, 80), (740, 58),
   (741, 84), (742, 84), (743, 49), (744, 73), (745, 80), (746, 80), (748, 84), (749, 49),
   (750, 49), (768, 28), (769, 73), (770, 73), (771, 80), (772, 58), (773, 84), (774, 84),
   (775, 49), (776, 73), (777, 80), (778, 80), (780, 84), (781, 49), (782, 49), (864, 21),
   (865, 73), (866, 73), (867, 67), (868, 73), (869, 67), (870, 67), (872, 24), (873, 80),
   (874, 80), (875, 53), (876, 80), (877, 53), (878, 53), (896, 28), (897, 45), (898, 73),
   (899, 80), (900, 73), (901, 80), (904, 45), (905, 39), (906, 80), (907, 53), (908, 80),
   (909, 53), (928, 28), (929, 73), (930, 73), (931, 80), (932, 73), (933, 80), (934, 80),
   (936, 58), (937, 84), (938, 84), (939, 49), (940, 84), (941, 49), (942, 49), (960, 28),
   (961, 73), (962, 45), (963, 80), (964, 73), (966, 80), (968, 45), (969, 80), (970, 39),
   (971, 53), (972, 80), (974, 53), (992, 25), (993, 71), (994, 71), (995, 83), (1000, 71),
   (1001, 83), (1002, 83), (1003, 50), (1024, 28), (1025, 73), (1026, 73), (1027, 80), (1028, 73),
   (1029, 80), (1030, 80), (1032, 58), (1033, 84), (1034, 84), (1035, 49), (1036, 84), (1037, 49),
   (1038, 49), (1056, 28), (1057, 73), (1058, 73), (1059, 80), (1060, 73), (1061, 80), (1062, 80),
   (1064, 58), (1065, 84), (1066, 84), (1067, 49), (1068, 84), (1069, 49), (1070, 49), (1152, 28),
   (1153, 73), (1154, 73), (1156, 45), (1157, 80), (1158, 80), (1160, 45), (1161, 80), (1162, 80),
   (1164, 39), (1165, 53), (1166, 53), (1184, 25), (1185, 71), (1188, 71), (1189, 83), (1192, 71),
   (1193, 83), (1196, 83), (1197, 50), (1248, 25), (1250, 71), (1252, 71), (1254, 83), (1256, 71),
   (1258, 83), (1260, 83), (1262, 50)]

private def w4Pairs1 : List (ℕ × ℕ) :=
  [(17, 13), (18, 28), (19, 45), (20, 28), (21, 45), (22, 45), (23, 39), (24, 28), (25, 45),
   (26, 45), (27, 39), (28, 45), (29, 39), (30, 35), (31, 10), (49, 28), (50, 13), (51, 45),
   (52, 28), (53, 45), (54, 45), (55, 39), (56, 28), (57, 45), (58, 45), (59, 39), (60, 45),
   (61, 35), (62, 39), (63, 10), (82, 21), (83, 24), (84, 29), (85, 41), (86, 44), (87, 39),
   (88, 29), (89, 41), (90, 44), (91, 39), (92, 44), (93, 39), (94, 23), (95, 14), (113, 21),
   (115, 24), (116, 29), (117, 44), (118, 41), (119, 39), (120, 29), (121, 44), (122, 41),
   (123, 39), (124, 44), (125, 23), (126, 39), (127, 14), (145, 28), (146, 28), (147, 45),
   (148, 13), (149, 45), (150, 45), (151, 39), (152, 28), (153, 45), (154, 45), (155, 35),
   (156, 45), (157, 39), (158, 39), (159, 10), (178, 29), (179, 41), (180, 21), (181, 24),
   (182, 44), (183, 39), (184, 29), (185, 41), (186, 44), (187, 39), (188, 44), (189, 39),
   (190, 23), (191, 14), (209, 25), (210, 25), (211, 46), (212, 25), (213, 46), (214, 46),
   (215, 37), (216, 25), (217, 46), (218, 46), (219, 37), (220, 46), (221, 37), (222, 37),
   (223, 13), (241, 29), (243, 41), (244, 21), (245, 44), (246, 24), (247, 39), (248, 29),
   (249, 44), (250, 41), (251, 39), (252, 44), (253, 23), (254, 39), (255, 14), (276, 28),
   (277, 45), (278, 45), (279, 39), (280, 28), (281, 45), (282, 45), (283, 39), (284, 45),
   (285, 35), (286, 35), (287, 14), (305, 21), (306, 29), (307, 44), (309, 24), (310, 41),
   (311, 39), (312, 29), (313, 44), (314, 44), (315, 23), (316, 41), (317, 39), (318, 39),
   (319, 14), (337, 29), (338, 21), (339, 44), (341, 41), (342, 24), (343, 39), (344, 29),
   (345, 44), (346, 44), (347, 23), (348, 41), (349, 39), (350, 39), (351, 14), (370, 28),
   (371, 45), (374, 45), (375, 39), (376, 28), (377, 45), (378, 45), (379, 35), (380, 45),
   (381, 39), (382, 35), (383, 14), (401, 28), (403, 45), (405, 45), (407, 39), (408, 28),
   (409, 45), (410, 45), (411, 35), (412, 45), (413, 35), (414, 39), (415, 14), (433, 28),
   (434, 28), (435, 45), (436, 28), (437, 45), (438, 45), (439, 35), (440, 13), (441, 45),
   (442, 45), (443, 39), (444, 45), (445, 39), (446, 39), (447, 10), (466, 29), (467, 41),
   (468, 29), (469, 41), (470, 44), (471, 39), (472, 21), (473, 24), (474, 44), (475, 39),
   (476, 44), (477, 39), (478, 23), (479, 14), (497, 25), (498, 25), (499, 46), (500, 25),
   (501, 46), (502, 46), (503, 37), (504, 25), (505, 46), (506, 46), (507, 37), (508, 46),
   (509, 37), (510, 37), (511, 13), (529, 29), (531, 41), (532, 29), (533, 44), (534, 41),
   (535, 39), (536, 21), (537, 44), (538, 24), (539, 39), (540, 44), (541, 23), (542, 39),
   (543, 14), (564, 28), (565, 45), (566, 45), (567, 39), (568, 28), (569, 45), (570, 45),
   (571, 39), (572, 45), (573, 35), (574, 35), (575, 14), (593, 25), (594, 25), (595, 46),
   (596, 25), (597, 46), (598, 46), (599, 37), (600, 25), (601, 46), (602, 46), (603, 37),
   (604, 46), (605, 37), (606, 37), (607, 13), (625, 25), (626, 25), (627, 46), (628, 25),
   (629, 46), (630, 46), (631, 37), (632, 25), (633, 46), (634, 46), (635, 37), (636, 46),
   (637, 37), (638, 37), (639, 13), (721, 29), (722, 29), (723, 44), (725, 41), (726, 41),
   (727, 39), (728, 21), (729, 44), (730, 44), (731, 23), (732, 24), (733, 39), (734, 39),
   (735, 14), (754, 28), (755, 45), (758, 45), (759, 39), (760, 28), (761, 45), (762, 45),
   (763, 35), (764, 45), (765, 39), (766, 35), (767, 14), (817, 28), (819, 45), (821, 45),
   (823, 39), (824, 28), (825, 45), (826, 45), (827, 35), (828, 45), (829, 35), (830, 39),
   (831, 14), (881, 21), (882, 29), (883, 44), (884, 29), (885, 44), (886, 44), (887, 23),
   (889, 24), (890, 41), (891, 39), (892, 41), (893, 39), (894, 39), (895, 14), (913, 29),
   (914, 21), (915, 44), (916, 29), (917, 44), (918, 44), (919, 23), (921, 41), (922, 24),
   (923, 39), (924, 41), (925, 39), (926, 39), (927, 14), (946, 28), (947, 45), (948, 28),
   (949, 45), (950, 45), (951, 35), (954, 45), (955, 39), (956, 45), (957, 39), (958, 35),
   (959, 14), (977, 28), (979, 45), (980, 28), (981, 45), (982, 45), (983, 35), (985, 45),
   (987, 39), (988, 45), (989, 35), (990, 39), (991, 14), (1009, 29), (1010, 29), (1011, 44),
   (1012, 21), (1013, 44), (1014, 44), (1015, 23), (1017, 41), (1018, 41), (1019, 39), (1020, 24),
   (1021, 39), (1022, 39), (1023, 14), (1042, 28), (1043, 45), (1044, 28), (1045, 45), (1046, 45),
   (1047, 35), (1050, 45), (1051, 39), (1052, 45), (1053, 39), (1054, 35), (1055, 14), (1105, 28),
   (1107, 45), (1108, 28), (1109, 45), (1110, 45), (1111, 35), (1113, 45), (1115, 39), (1116, 45),
   (1117, 35), (1118, 39), (1119, 14), (1169, 28), (1170, 28), (1171, 45), (1173, 45), (1174, 45),
   (1175, 35), (1177, 45), (1178, 45), (1179, 35), (1181, 39), (1182, 39), (1183, 14), (1201, 28),
   (1202, 28), (1203, 45), (1205, 45), (1206, 45), (1207, 35), (1209, 45), (1210, 45), (1211, 35),
   (1213, 39), (1214, 39), (1215, 14)]

private lemma w4_check0 :
    (BST.ofListN w4Pairs0 433).forallPairs (fun k v ↦
      let p := decState 4 2 1 k
      (List.finRange 4).all (fun j ↦ decide (p.1 j ≤ 2)) &&
        decide (encState 4 2 1 p.1 p.2 = k) &&
        decide (1 * v ≤ 1 * stepSumVal 4 2 1 pick4 (by decide) true
          (BST.ofListN w4Pairs1 432) p.1 p.2)) = true := by
  decide

private lemma w4_check1 :
    (BST.ofListN w4Pairs1 432).forallPairs (fun k v ↦
      let p := decState 4 2 1 k
      (List.finRange 4).all (fun j ↦ decide (p.1 j ≤ 2)) &&
        decide (encState 4 2 1 p.1 p.2 = k) &&
        decide (341 * v ≤ 100 * stepSumVal 4 2 1 pick4 (by decide) false
          (BST.ofListN w4Pairs0 433) p.1 p.2)) = true := by
  decide

private lemma w4_init_pos :
    0 < (BST.ofListN w4Pairs0 433).findD
      (encState 4 2 1 (fun _ ↦ 0) (fun _ _ ↦ .red)) := by
  decide

/-- Unconditional lower bound `1.84504 < λ_4`. -/
theorem lt_growthRate_four : 1.84504 < growthRate 4 := by
  have hq : (1.846 : ℝ) ≤ growthRate 4 := by
    refine growthRate_ge_of_witness (n := 4) (D := 2) (L := 1) (by decide) (by decide) pick4
      hpick4 (BST.ofListN w4Pairs0 433) (BST.ofListN w4Pairs1 432) 341 100 (by decide) ?_ ?_
      (fun _ _ ↦ .red) w4_init_pos 1.846 (by norm_num) (by norm_num)
    · simpa only [one_mul] using check_bst_step 4 2 1 (by decide) pick4 true
        (BST.ofListN w4Pairs0 433) (BST.ofListN w4Pairs1 432) 1 1 w4_check0
    · exact check_bst_step 4 2 1 (by decide) pick4 false
        (BST.ofListN w4Pairs1 432) (BST.ofListN w4Pairs0 433) 341 100 w4_check1
  linarith

end Papers.arxiv_2609_33068
