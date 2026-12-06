module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Milovanov, "Limit on the
   computational power of $\mathrm{C}$-random strings", arXiv:2605.16261v1,
   https://arxiv.org/abs/2605.16261v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16261.OracleMachines
import Mathlib.Computability.Primrec.List

/-!
# The Finite Local Game, Determinacy, and Strategy Stealing (`arXiv:2605.16261`, §2.5, §3.1)

This module formalizes the finite perfect-information Local Game played between Alice (the
constructed function `G`) and Bob (the base decompressor `V`) over a finite list of mutable
complexity slots, represented by their remaining unlock costs `rem : List ℕ` and player budgets
`bA, bB : ℕ`.

## Main definitions

* `Papers.«arxiv-2605.16261».AliceWins`: well-founded winning predicate for Alice under goal
  predicate `goalEval target flip` (`flip = false` for `out ≠ target`; `flip = true` for the
  strategy-stealing goal `out = target`).
* `Papers.«arxiv-2605.16261».decideWins`, `winningMove`: primitive recursive exact minimax
  winner decider and winning-move extractor.

## Main results

* `Papers.«arxiv-2605.16261».not_aliceWins_iff_flip`: determinacy and exact role-swap symmetry
  `¬ AliceWins eval target flip rem bA bB ↔ AliceWins eval target (!flip) rem bB bA`.
* `Papers.«arxiv-2605.16261».strategy_stealing`: with equal budgets `(R, R)`, either Alice wins
  the normal game (`out ≠ target`) or Alice wins the flipped game (`out = target`).
* `Papers.«arxiv-2605.16261».aliceWins_mono_bob_step`: monotonicity under arbitrary partial or
  full increments by Bob within his remaining budget.
* `Papers.«arxiv-2605.16261».decideWins_eq_true_iff`, `winningMove_spec`: exact soundness and
  completeness of the primitive recursive minimax solver.
-/

public section

namespace Papers.arxiv_2605_16261

/-! ### Vector order, cost, and finite enumeration of sub-vectors -/

/-- Componentwise order on equal-length natural-number vectors. -/
@[expose] def vecLe (a b : List ℕ) : Prop :=
  a.length = b.length ∧ ∀ i : ℕ, a[i]?.getD 0 ≤ b[i]?.getD 0

/-- Decidable primitive recursive test for `vecLe`. -/
def vecLeB (a b : List ℕ) : Bool :=
  decide (a.length = b.length) &&
    ((List.range a.length).foldr (fun i acc ↦ decide (a[i]?.getD 0 ≤ b[i]?.getD 0) && acc) true)

/-- Total budget cost `∑_i (a[i] - b[i])` to move from `a` down to `b`. -/
@[expose] def vecCost (a b : List ℕ) : ℕ :=
  ((List.range a.length).map fun i ↦ a[i]?.getD 0 - b[i]?.getD 0).sum

/-- Equation lemma for `vecCost`. -/
theorem vecCost_eq (a b : List ℕ) :
    vecCost a b = ((List.range a.length).map fun i ↦ a[i]?.getD 0 - b[i]?.getD 0).sum := by rfl

/-- Boolean vector indicating which slots are unlocked (`rem[i] = 0`). -/
@[expose] def unlocked (rem : List ℕ) : List Bool :=
  rem.map fun r ↦ decide (r = 0)

/-- Equation lemma for `unlocked`. -/
theorem unlocked_eq (rem : List ℕ) : unlocked rem = rem.map fun r ↦ decide (r = 0) := by rfl

/-- Finite list of all `b : List ℕ` satisfying `vecLe b a`. -/
def allVectorsLe (a : List ℕ) : List (List ℕ) :=
  a.foldr (fun r acc ↦ (List.range (r + 1)).flatMap fun v ↦ acc.map (v :: ·)) [[]]

/-- Finite list of all boolean vectors of length `k`. -/
def allBoolLists : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBoolLists k).map (false :: ·) ++ (allBoolLists k).map (true :: ·)

private theorem foldr_and_eq_true_iff {α : Type*} (L : List α) (p : α → Bool) :
    L.foldr (fun x acc ↦ p x && acc) true = true ↔ ∀ x ∈ L, p x = true := by
  induction L with
  | nil => simp
  | cons hd tl ih => simp [ih]

private theorem foldr_or_eq_true_iff {α : Type*} (L : List α) (p : α → Bool) :
    L.foldr (fun x acc ↦ p x || acc) false = true ↔ ∃ x ∈ L, p x = true := by
  induction L with
  | nil => simp
  | cons hd tl ih => simp [ih]

/-- `vecLeB a b = true ↔ vecLe a b`. -/
theorem vecLeB_eq_true_iff {a b : List ℕ} : vecLeB a b = true ↔ vecLe a b := by
  simp only [vecLeB, Bool.and_eq_true, decide_eq_true_eq, foldr_and_eq_true_iff, List.mem_range,
    vecLe]
  constructor
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun i ↦ ?_⟩
    by_cases hi : i < a.length
    · exact hall i hi
    · have hi' : ¬ i < b.length := by omega
      simp [List.getElem?_eq_none (not_lt.mp hi), List.getElem?_eq_none (not_lt.mp hi')]
  · rintro ⟨hlen, hall⟩
    exact ⟨hlen, fun i _ ↦ hall i⟩

/-- `vecLe` is reflexive. -/
theorem vecLe_refl (a : List ℕ) : vecLe a a := ⟨rfl, fun _ ↦ le_rfl⟩

/-- `vecLe` is transitive. -/
theorem vecLe_trans {a b c : List ℕ} (h1 : vecLe a b) (h2 : vecLe b c) : vecLe a c :=
  ⟨h1.1.trans h2.1, fun i ↦ (h1.2 i).trans (h2.2 i)⟩

/-- `vecLe b a` and `vecCost a b = 0` imply `b = a`. -/
theorem eq_of_vecLe_of_vecCost_eq_zero {a b : List ℕ} (hle : vecLe b a)
    (h0 : vecCost a b = 0) : b = a := by
  apply List.ext_getElem hle.1
  intro i hib hia
  have hsum := List.sum_eq_zero_iff.mp h0
  have hmem : a[i]?.getD 0 - b[i]?.getD 0 ∈
      (List.range a.length).map fun j ↦ a[j]?.getD 0 - b[j]?.getD 0 :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hia, rfl⟩
  have hdiff : a[i]?.getD 0 - b[i]?.getD 0 = 0 := hsum _ hmem
  have hle_i := hle.2 i
  simp only [List.getElem?_eq_getElem hia, List.getElem?_eq_getElem hib,
    Option.getD_some] at hdiff hle_i
  omega

/-- Additivity of `vecCost` along a descending chain `c ≤ᵥ b ≤ᵥ a`. -/
theorem vecCost_add {a b c : List ℕ} (hcb : vecLe c b) (hba : vecLe b a) :
    vecCost a c = vecCost a b + vecCost b c := by
  have hlen : a.length = b.length := hba.1.symm
  unfold vecCost
  rw [← hlen]
  have hsum : ∀ n ≤ a.length,
      ((List.range n).map fun i ↦ a[i]?.getD 0 - c[i]?.getD 0).sum =
        ((List.range n).map fun i ↦ a[i]?.getD 0 - b[i]?.getD 0).sum +
        ((List.range n).map fun i ↦ b[i]?.getD 0 - c[i]?.getD 0).sum := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.map_append,
        List.sum_append, List.sum_append, List.sum_append, ih (by omega)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have h1 := hba.2 n
      have h2 := hcb.2 n
      omega
  exact hsum a.length le_rfl

/-- `b ∈ allVectorsLe a ↔ vecLe b a`. -/
theorem mem_allVectorsLe_iff {a b : List ℕ} : b ∈ allVectorsLe a ↔ vecLe b a := by
  induction a generalizing b with
  | nil =>
    simp only [allVectorsLe, List.foldr_nil, List.mem_singleton, vecLe, List.length_nil]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ ↦ le_rfl⟩
    · rintro ⟨hlen, -⟩; exact List.eq_nil_of_length_eq_zero hlen
  | cons r rs ih =>
    simp only [allVectorsLe, List.foldr_cons, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨v, hv, tl, htl, rfl⟩
      have ⟨hlen, hall⟩ := ih.mp htl
      refine ⟨by simp [hlen], fun i ↦ ?_⟩
      cases i with
      | zero => simpa using Nat.lt_succ_iff.mp hv
      | succ i => simpa using hall i
    · rintro ⟨hlen, hall⟩
      cases b with
      | nil => simp at hlen
      | cons v tl =>
        have hv : v < r + 1 := Nat.lt_succ_of_le (by simpa using hall 0)
        have htl : vecLe tl rs := ⟨by simpa using hlen, fun i ↦ by simpa using hall (i + 1)⟩
        exact ⟨v, hv, tl, ih.mpr htl, rfl⟩

/-- `u ∈ allBoolLists k ↔ u.length = k`. -/
theorem mem_allBoolLists_iff {k : ℕ} {u : List Bool} : u ∈ allBoolLists k ↔ u.length = k := by
  induction k generalizing u with
  | zero =>
    simp only [allBoolLists, List.mem_singleton]
    exact ⟨fun h ↦ by subst h; rfl, List.eq_nil_of_length_eq_zero⟩
  | succ k ih =>
    simp only [allBoolLists, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨tl, htl, rfl⟩ | ⟨tl, htl, rfl⟩) <;> simp [ih.mp htl]
    · intro hlen
      cases u with
      | nil => simp at hlen
      | cons b tl =>
        have htl : tl ∈ allBoolLists k := ih.mpr (by simpa using hlen)
        cases b
        · exact Or.inl ⟨tl, htl, rfl⟩
        · exact Or.inr ⟨tl, htl, rfl⟩

/-- `(allBoolLists k).Nodup` and `(allBoolLists k).length = 2 ^ k`. -/
theorem nodup_and_length_allBoolLists (k : ℕ) :
    (allBoolLists k).Nodup ∧ (allBoolLists k).length = 2 ^ k := by
  induction k with
  | zero => simp [allBoolLists]
  | succ k ih =>
    obtain ⟨hnd, hlen⟩ := ih
    rw [allBoolLists]
    refine ⟨List.nodup_append.mpr ⟨hnd.map List.cons_injective,
      hnd.map List.cons_injective, fun a ha b hb h ↦ ?_⟩, ?_⟩
    · simp only [List.mem_map] at ha hb
      obtain ⟨_, _, rfl⟩ := ha
      obtain ⟨_, _, rfl⟩ := hb
      cases h
    · simp [hlen, pow_succ, mul_two]

/-- `vecLeB` is primitive recursive. -/
theorem primrec₂_vecLeB : Primrec₂ vecLeB := by
  have hstep : Primrec₂ fun (ab : List ℕ × List ℕ) (iAcc : ℕ × Bool) ↦
      decide (ab.1[iAcc.1]?.getD 0 ≤ ab.2[iAcc.1]?.getD 0) && iAcc.2 :=
    Primrec₂.mk <| Primrec.and.comp
      (primrec_decide_of_pred (Primrec.nat_le.comp
        (Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
          (Primrec.const 0))
        (Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
          (Primrec.const 0))))
      (Primrec.snd.comp Primrec.snd)
  have hfold : Primrec fun ab : List ℕ × List ℕ ↦
      (List.range ab.1.length).foldr
        (fun i acc ↦ decide (ab.1[i]?.getD 0 ≤ ab.2[i]?.getD 0) && acc) true :=
    Primrec.list_foldr (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
      (Primrec.const true) hstep
  exact Primrec₂.mk <| Primrec.and.comp
    (primrec_decide_of_pred (Primrec.eq.comp
      (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)))
    hfold

/-- `vecCost` is primitive recursive. -/
theorem primrec₂_vecCost : Primrec₂ vecCost := by
  have hmap : Primrec fun ab : List ℕ × List ℕ ↦
      (List.range ab.1.length).map fun i ↦ ab.1[i]?.getD 0 - ab.2[i]?.getD 0 :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
      (Primrec₂.mk <| Primrec.nat_sub.comp
        (Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
          (Primrec.const 0))
        (Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
          (Primrec.const 0)))
  have hadd : Primrec₂ fun (_ : List ℕ) (bs : ℕ × ℕ) ↦ bs.1 + bs.2 :=
    Primrec₂.mk <| Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)
  have hsum : Primrec (List.sum : List ℕ → ℕ) :=
    (Primrec.list_foldr Primrec.id (Primrec.const 0) hadd).of_eq fun L ↦ by
      induction L with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.foldr_cons, List.sum_cons, id_eq] at ih ⊢
        rw [ih]
  exact Primrec₂.mk <| hsum.comp hmap

/-- `unlocked` is primitive recursive. -/
theorem primrec_unlocked : Primrec unlocked :=
  Primrec.list_map Primrec.id
    (Primrec₂.mk <| primrec_decide_of_pred (Primrec.eq.comp Primrec.snd (Primrec.const 0)))

/-- `allVectorsLe` is primitive recursive. -/
theorem primrec_allVectorsLe : Primrec allVectorsLe := by
  have hstep : Primrec₂ fun (_ : List ℕ) (rAcc : ℕ × List (List ℕ)) ↦
      (List.range (rAcc.1 + 1)).flatMap fun v ↦ rAcc.2.map (v :: ·) :=
    Primrec₂.mk <| Primrec.list_flatMap
      (Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec₂.mk <| Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec₂.mk <| Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  exact (Primrec.list_foldr Primrec.id (Primrec.const [[]]) hstep).of_eq fun _ ↦ rfl

/-- `allBoolLists` is primitive recursive. -/
theorem primrec_allBoolLists : Primrec allBoolLists := by
  have hstep : Primrec₂ fun (_ : Unit) (kAcc : ℕ × List (List Bool)) ↦
      kAcc.2.map (false :: ·) ++ kAcc.2.map (true :: ·) :=
    Primrec₂.mk <| Primrec.list_append.comp
      (Primrec.list_map (Primrec.snd.comp Primrec.snd)
        (Primrec₂.mk <| Primrec.list_cons.comp (Primrec.const false) Primrec.snd))
      (Primrec.list_map (Primrec.snd.comp Primrec.snd)
        (Primrec₂.mk <| Primrec.list_cons.comp (Primrec.const true) Primrec.snd))
  exact ((Primrec.nat_rec (Primrec.const ([[]] : List (List Bool))) hstep).comp
    (Primrec.const ()) Primrec.id).of_eq fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [id_eq] at ih
      change List.map (false :: ·) _ ++ List.map (true :: ·) _ = allBoolLists (k + 1)
      rw [ih, allBoolLists]

/-! ### Abstract Local Game, Determinacy, Strategy Stealing, and Monotonicity -/

/-- Alice's satisfaction predicate:
* `flip = false` (normal game): satisfied iff `out ≠ target`.
* `flip = true` (strategy-stealing game): satisfied iff `out = target`. -/
@[expose] def goalEval (target : ℕ) (flip : Bool) (out : ℕ) : Bool :=
  if flip then decide (out = target) else decide (out ≠ target)

/-- Equation lemma for `goalEval`. -/
theorem goalEval_eq (target : ℕ) (flip : Bool) (out : ℕ) :
    goalEval target flip out =
      if flip then decide (out = target) else decide (out ≠ target) := by rfl

/-- Negating `flip` negates `goalEval`. -/
theorem goalEval_not (target : ℕ) (flip : Bool) (out : ℕ) :
    goalEval target (!flip) out = !(goalEval target flip out) := by
  cases flip <;> by_cases h : out = target <;> simp [goalEval, h]

/-- `goalEval` is primitive recursive in `((target, flip), out)`. -/
theorem primrec_goalEval : Primrec fun arg : (ℕ × Bool) × ℕ ↦
    goalEval arg.1.1 arg.1.2 arg.2 :=
  (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const true))
    (primrec_decide_of_pred (Primrec.eq.comp Primrec.snd (Primrec.fst.comp Primrec.fst)))
    (Primrec.not.comp (primrec_decide_of_pred
      (Primrec.eq.comp Primrec.snd (Primrec.fst.comp Primrec.fst))))).of_eq fun arg ↦ by
    cases arg.1.2 <;> by_cases h : arg.2 = arg.1.1 <;> simp [goalEval, h]

/-- Exact winning predicate for Alice in the finite Local Game (`arXiv:2605.16261`, §2.5.1):
at position `(rem, bA, bB)`, if Alice is currently unsatisfied (`goalEval = false`) she must move
to some `rem' ≤ᵥ rem` with `0 < vecCost rem rem' ≤ bA` making `goalEval = true` and winning from
`(rem', bA - cost, bB)`; if Alice is satisfied (`goalEval = true`) she wins iff every legal move
by Bob (`rem' ≤ᵥ rem`, `0 < vecCost rem rem' ≤ bB`, `goalEval = false`) leads to a winning
position `(rem', bA, bB - cost)`. -/
def AliceWins (eval : List Bool → ℕ) (target : ℕ) (flip : Bool)
    (rem : List ℕ) (bA bB : ℕ) : Prop :=
  if goalEval target flip (eval (unlocked rem)) = false then
    ∃ rem' : List ℕ, ∃ (_ : vecLe rem' rem) (_ : 0 < vecCost rem rem')
      (_ : vecCost rem rem' ≤ bA),
      goalEval target flip (eval (unlocked rem')) = true ∧
      AliceWins eval target flip rem' (bA - vecCost rem rem') bB
  else
    ∀ rem' : List ℕ, vecLe rem' rem → 0 < vecCost rem rem' → vecCost rem rem' ≤ bB →
      goalEval target flip (eval (unlocked rem')) = false →
      AliceWins eval target flip rem' bA (bB - vecCost rem rem')
termination_by bA + bB
decreasing_by all_goals omega

/-- Unfolding equation for `AliceWins` when Alice is unsatisfied (`goalEval = false`). -/
theorem aliceWins_of_false {eval : List Bool → ℕ} {target : ℕ} {flip : Bool}
    {rem : List ℕ} {bA bB : ℕ}
    (h : goalEval target flip (eval (unlocked rem)) = false) :
    AliceWins eval target flip rem bA bB ↔
      ∃ rem' : List ℕ, vecLe rem' rem ∧ 0 < vecCost rem rem' ∧ vecCost rem rem' ≤ bA ∧
        goalEval target flip (eval (unlocked rem')) = true ∧
        AliceWins eval target flip rem' (bA - vecCost rem rem') bB := by
  rw [AliceWins]
  simp only [h, ↓reduceIte]
  exact ⟨fun ⟨r, h1, h2, h3, h4, h5⟩ ↦ ⟨r, h1, h2, h3, h4, h5⟩,
    fun ⟨r, h1, h2, h3, h4, h5⟩ ↦ ⟨r, h1, h2, h3, h4, h5⟩⟩

/-- Unfolding equation for `AliceWins` when Alice is satisfied (`goalEval = true`). -/
theorem aliceWins_of_true {eval : List Bool → ℕ} {target : ℕ} {flip : Bool}
    {rem : List ℕ} {bA bB : ℕ}
    (h : goalEval target flip (eval (unlocked rem)) = true) :
    AliceWins eval target flip rem bA bB ↔
      ∀ rem' : List ℕ, vecLe rem' rem → 0 < vecCost rem rem' → vecCost rem rem' ≤ bB →
        goalEval target flip (eval (unlocked rem')) = false →
        AliceWins eval target flip rem' bA (bB - vecCost rem rem') := by
  rw [AliceWins]
  simp only [h, Bool.true_eq_false, ↓reduceIte]

/-- **Determinacy and Role-Swap Symmetry of the Local Game** (`arXiv:2605.16261`, §2.5 & §3.1):
Alice loses from `(rem, bA, bB)` under `flip` if and only if Alice wins from `(rem, bB, bA)` under
`!flip`. -/
theorem not_aliceWins_iff_flip (eval : List Bool → ℕ) (target : ℕ) :
    ∀ (s : ℕ) (flip : Bool) (rem : List ℕ) (bA bB : ℕ), bA + bB = s →
      (¬ AliceWins eval target flip rem bA bB ↔ AliceWins eval target (!flip) rem bB bA) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro flip rem bA bB hs
    cases hg : goalEval target flip (eval (unlocked rem)) with
    | false =>
      have hg' : goalEval target (!flip) (eval (unlocked rem)) = true := by
        rw [goalEval_not, hg]; rfl
      rw [aliceWins_of_false hg, aliceWins_of_true hg']
      push Not
      refine ⟨fun h rem' hle hpos hcost hgf ↦ ?_, fun h rem' hle hpos hcost hgt ↦ ?_⟩
      · have hgt : goalEval target flip (eval (unlocked rem')) = true := by
          rw [goalEval_not, Bool.not_eq_false'] at hgf
          exact hgf
        exact (ih (bA - vecCost rem rem' + bB) (by omega) flip rem' (bA - vecCost rem rem') bB
          rfl).mp (h rem' hle hpos hcost hgt)
      · have hgf : goalEval target (!flip) (eval (unlocked rem')) = false := by
          rw [goalEval_not, hgt]; rfl
        exact (ih (bA - vecCost rem rem' + bB) (by omega) flip rem' (bA - vecCost rem rem') bB
          rfl).mpr (h rem' hle hpos hcost hgf)
    | true =>
      have hg' : goalEval target (!flip) (eval (unlocked rem)) = false := by
        rw [goalEval_not, hg]; rfl
      rw [aliceWins_of_true hg, aliceWins_of_false hg']
      push Not
      refine ⟨?_, ?_⟩
      · rintro ⟨rem', hle, hpos, hcost, hgf, hnw⟩
        have hgt : goalEval target (!flip) (eval (unlocked rem')) = true := by
          rw [goalEval_not, hgf]; rfl
        exact ⟨rem', hle, hpos, hcost, hgt,
          (ih (bA + (bB - vecCost rem rem')) (by omega) flip rem' bA (bB - vecCost rem rem')
            rfl).mp hnw⟩
      · rintro ⟨rem', hle, hpos, hcost, hgt, hw⟩
        have hgf : goalEval target flip (eval (unlocked rem')) = false := by
          rw [goalEval_not, Bool.not_eq_true'] at hgt
          exact hgt
        exact ⟨rem', hle, hpos, hcost, hgf,
          (ih (bA + (bB - vecCost rem rem')) (by omega) flip rem' bA (bB - vecCost rem rem')
            rfl).mpr hw⟩

/-- **Strategy Stealing Corollary** (`arXiv:2605.16261`, §2.5.2 & §3.1):
with equal budgets `(R, R)`, either Alice wins the normal game (`out ≠ target`) or Alice wins the
flipped game (`out = target`). -/
theorem strategy_stealing (eval : List Bool → ℕ) (target : ℕ) (rem : List ℕ) (R : ℕ) :
    AliceWins eval target false rem R R ∨ AliceWins eval target true rem R R := by
  by_cases h : AliceWins eval target false rem R R
  · exact Or.inl h
  · exact Or.inr ((not_aliceWins_iff_flip eval target (R + R) false rem R R rfl).mp h)

/-- **Monotonicity under Bob's partial or full increments**:
if Alice is currently satisfied (`goalEval = true`) and winning from `(rem, bA, bB)`, then after
Bob applies ANY decrement `rem' ≤ᵥ rem` of total cost `c = vecCost rem rem' ≤ bB` (whether or not
`rem'` flips `goalEval`), Alice is STILL winning from `(rem', bA, bB - c)`. -/
theorem aliceWins_mono_bob_step {eval : List Bool → ℕ} {target : ℕ} {flip : Bool}
    {rem rem' : List ℕ} {bA bB : ℕ}
    (hw : AliceWins eval target flip rem bA bB)
    (hsat : goalEval target flip (eval (unlocked rem)) = true)
    (hle : vecLe rem' rem) (hcost : vecCost rem rem' ≤ bB) :
    AliceWins eval target flip rem' bA (bB - vecCost rem rem') := by
  cases hg' : goalEval target flip (eval (unlocked rem')) with
  | false =>
    have hpos : 0 < vecCost rem rem' := by
      by_contra h0
      have heq := eq_of_vecLe_of_vecCost_eq_zero hle (by omega)
      subst heq
      rw [hsat] at hg'; cases hg'
    exact (aliceWins_of_true hsat).mp hw rem' hle hpos hcost hg'
  | true =>
    rw [aliceWins_of_true hg']
    intro rem'' hle'' hpos'' hcost'' hgf''
    have hle_tot : vecLe rem'' rem := vecLe_trans hle'' hle
    have hadd : vecCost rem rem'' = vecCost rem rem' + vecCost rem' rem'' :=
      vecCost_add hle'' hle
    have hsub : bB - vecCost rem rem' - vecCost rem' rem'' = bB - vecCost rem rem'' := by omega
    rw [hsub]
    exact (aliceWins_of_true hsat).mp hw rem'' hle_tot (by omega) (by omega) hgf''

/-- Budget monotonicity: increasing Alice's budget or decreasing Bob's budget preserves
`AliceWins`. -/
theorem aliceWins_mono_budgets {eval : List Bool → ℕ} {target : ℕ} :
    ∀ (s : ℕ) {flip : Bool} {rem : List ℕ} {bA bA' bB bB' : ℕ}, bA + bB = s →
      bA ≤ bA' → bB' ≤ bB →
      AliceWins eval target flip rem bA bB → AliceWins eval target flip rem bA' bB' := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro flip rem bA bA' bB bB' hs hA hB hw
    cases hg : goalEval target flip (eval (unlocked rem)) with
    | false =>
      rw [aliceWins_of_false hg] at hw ⊢
      obtain ⟨rem', hle, hpos, hcost, hgt, hw'⟩ := hw
      exact ⟨rem', hle, hpos, hcost.trans hA, hgt,
        ih (bA - vecCost rem rem' + bB) (by omega) rfl (by omega) hB hw'⟩
    | true =>
      rw [aliceWins_of_true hg] at hw ⊢
      intro rem' hle hpos hcost hgf
      exact ih (bA + (bB - vecCost rem rem')) (by omega) rfl hA (by omega)
        (hw rem' hle hpos (hcost.trans hB) hgf)

/-! ### Primitive recursive minimax (`winsTable`, `winsUpTo`, `decideWins`, `winningMove`) -/

/-- Lookup evaluation value from a precomputed table `evalTbl : List (List Bool × ℕ)`. -/
def evalFromTbl (evalTbl : List (List Bool × ℕ)) (u : List Bool) : ℕ :=
  evalTbl.foldr (fun kv acc ↦ if kv.1 = u then kv.2 else acc) 0

/-- `evalFromTbl` is primitive recursive. -/
theorem primrec₂_evalFromTbl : Primrec₂ evalFromTbl := by
  have hstep : Primrec₂ fun (tu : List (List Bool × ℕ) × List Bool)
      (kvAcc : (List Bool × ℕ) × ℕ) ↦
      if kvAcc.1.1 = tu.2 then kvAcc.1.2 else kvAcc.2 :=
    Primrec₂.mk <| Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec₂.mk <| Primrec.list_foldr Primrec.fst (Primrec.const 0) hstep

/-- Build the finite evaluation table `List (List Bool × ℕ)` of length `2^K` for `eval`. -/
def buildEvalTbl (K : ℕ) (eval : List Bool → ℕ) : List (List Bool × ℕ) :=
  (allBoolLists K).map fun u ↦ (u, eval u)

/-- Defining equation for `buildEvalTbl`. -/
theorem buildEvalTbl_eq (K : ℕ) (eval : List Bool → ℕ) :
    buildEvalTbl K eval = (allBoolLists K).map fun u ↦ (u, eval u) := by
  rfl

/-- `evalFromTbl (buildEvalTbl K eval) u = eval u` whenever `u.length = K`. -/
theorem evalFromTbl_buildEvalTbl {K : ℕ} {eval : List Bool → ℕ} {u : List Bool}
    (hu : u.length = K) : evalFromTbl (buildEvalTbl K eval) u = eval u := by
  have hmem : u ∈ allBoolLists K := mem_allBoolLists_iff.mpr hu
  have hfold : ∀ L : List (List Bool), u ∈ L →
      evalFromTbl (L.map fun v ↦ (v, eval v)) u = eval u := by
    intro L
    induction L with
    | nil => intro h; cases h
    | cons hd tl ih =>
      intro h
      simp only [evalFromTbl, List.map_cons, List.foldr_cons]
      by_cases heq : hd = u
      · subst heq; simp
      · simp only [heq, ↓reduceIte]
        rcases List.mem_cons.mp h with rfl | htl
        · exact absurd rfl heq
        · exact ih htl
  exact hfold (allBoolLists K) hmem

/-- Compact tuple bundling the fixed game table `(evalTbl, (target, flip))`. -/
abbrev GameCfg := List (List Bool × ℕ) × (ℕ × Bool)

/-- Compact tuple `(rem, (bA, bB))` representing a game state. -/
abbrev GamePos := List ℕ × (ℕ × ℕ)

private def evalGoal (cfg : GameCfg) (rem : List ℕ) : Bool :=
  goalEval cfg.2.1 cfg.2.2 (evalFromTbl cfg.1 (unlocked rem))

private theorem primrec₂_evalGoal : Primrec₂ evalGoal :=
  Primrec₂.mk <| primrec_goalEval.comp (Primrec.pair (Primrec.snd.comp Primrec.fst)
    (primrec₂_evalFromTbl.comp (Primrec.fst.comp Primrec.fst)
      (primrec_unlocked.comp Primrec.snd)))

private def aliceCanWin (cfg : GameCfg) (vecs : List (List ℕ)) (prev : List GamePos)
    (pos : GamePos) : Bool :=
  vecs.foldr (fun rem' acc ↦
    (vecLeB rem' pos.1 && decide (0 < vecCost pos.1 rem') &&
      decide (vecCost pos.1 rem' ≤ pos.2.1) &&
      evalGoal cfg rem' &&
      decide ((rem', (pos.2.1 - vecCost pos.1 rem', pos.2.2)) ∈ prev)) || acc) false

private def bobAllLose (cfg : GameCfg) (vecs : List (List ℕ)) (prev : List GamePos)
    (pos : GamePos) : Bool :=
  vecs.foldr (fun rem' acc ↦
    (!(vecLeB rem' pos.1 && decide (0 < vecCost pos.1 rem') &&
      decide (vecCost pos.1 rem' ≤ pos.2.2) && !(evalGoal cfg rem')) ||
      decide ((rem', (pos.2.1, pos.2.2 - vecCost pos.1 rem')) ∈ prev)) && acc) true

private def winsAtPos (cfg : GameCfg) (vecs : List (List ℕ)) (prev : List GamePos)
    (pos : GamePos) : Bool :=
  if evalGoal cfg pos.1 = false then aliceCanWin cfg vecs prev pos
  else bobAllLose cfg vecs prev pos

/-- One layer of bottom-up dynamic programming for `AliceWins`: computes all winning triples
`(rem, bA, bB)` with `rem ∈ vecs` and `bA + bB = s` given `prev` covering all sums `< s`. -/
def winsLayerStep (cfg : GameCfg) (vecs : List (List ℕ)) (s : ℕ)
    (prev : List GamePos) : List GamePos :=
  let newLayer := vecs.flatMap fun rem ↦
    (List.range (s + 1)).flatMap fun bA ↦
      if winsAtPos cfg vecs prev (rem, (bA, s - bA)) = true then [(rem, (bA, s - bA))] else []
  prev ++ newLayer

/-- Bottom-up minimax table collecting all winning `(rem, bA, bB)` with `rem ≤ᵥ rem₀` and
`bA + bB < k`. -/
def winsTable (cfg : GameCfg) (rem₀ : List ℕ) : ℕ → List GamePos
  | 0 => []
  | k + 1 => winsLayerStep cfg (allVectorsLe rem₀) k (winsTable cfg rem₀ k)

/-- Bottom-up minimax table collecting all winning `(rem, bA, bB)` with `rem ≤ᵥ rem₀` and
`bA + bB ≤ maxSum`. -/
def winsUpTo (evalTbl : List (List Bool × ℕ)) (target : ℕ) (flip : Bool)
    (rem₀ : List ℕ) (maxSum : ℕ) : List GamePos :=
  winsTable (evalTbl, (target, flip)) rem₀ (maxSum + 1)

/-- Primitive recursive winner decider for the Local Game (`arXiv:2605.16261`, §3.1). -/
def decideWins (evalTbl : List (List Bool × ℕ)) (target : ℕ) (flip : Bool)
    (rem₀ : List ℕ) (bA bB : ℕ) : Bool :=
  decide ((rem₀, (bA, bB)) ∈ winsUpTo evalTbl target flip rem₀ (bA + bB))

/-- Primitive recursive winning-move extractor for Alice from `(rem, bA, bB)` within a game
initialized at `rem₀`. -/
def winningMove (evalTbl : List (List Bool × ℕ)) (target : ℕ) (flip : Bool)
    (rem₀ rem : List ℕ) (bA bB : ℕ) : Option (List ℕ) :=
  let cfg : GameCfg := (evalTbl, (target, flip))
  let tbl := winsUpTo evalTbl target flip rem₀ (bA + bB)
  (allVectorsLe rem).foldr (fun rem' acc ↦
    if (decide (0 < vecCost rem rem') && decide (vecCost rem rem' ≤ bA) &&
        evalGoal cfg rem' && decide ((rem', (bA - vecCost rem rem', bB)) ∈ tbl)) = true
    then some rem' else acc) none

/-- Exact characterization of `winsTable` membership. -/
theorem mem_winsTable_iff (cfg : GameCfg) (rem₀ : List ℕ) :
    ∀ (k : ℕ) (rem : List ℕ) (bA bB : ℕ),
      (rem, (bA, bB)) ∈ winsTable cfg rem₀ k ↔
        vecLe rem rem₀ ∧ bA + bB < k ∧
        AliceWins (evalFromTbl cfg.1) cfg.2.1 cfg.2.2 rem bA bB := by
  intro k
  induction k with
  | zero => simp [winsTable]
  | succ k ih =>
    intro rem bA bB
    rw [winsTable, winsLayerStep]
    simp only [List.mem_append, List.mem_flatMap, List.mem_range]
    constructor
    · rintro (hprev | ⟨rem₁, hrem₁, bA₁, hbA₁, hmem⟩)
      · obtain ⟨hle, hlt, hw⟩ := (ih rem bA bB).mp hprev
        exact ⟨hle, Nat.lt_succ_of_lt hlt, hw⟩
      · by_cases hwpos : winsAtPos cfg (allVectorsLe rem₀) (winsTable cfg rem₀ k)
            (rem₁, (bA₁, k - bA₁)) = true
        · simp only [hwpos, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hmem
          obtain ⟨rfl, rfl, rfl⟩ := hmem
          have hle₀ : vecLe rem rem₀ := mem_allVectorsLe_iff.mp hrem₁
          refine ⟨hle₀, by omega, ?_⟩
          rw [winsAtPos] at hwpos
          cases hok : evalGoal cfg rem with
          | false =>
            simp only [hok, ↓reduceIte, aliceCanWin, foldr_or_eq_true_iff] at hwpos
            obtain ⟨rem', _, hstep⟩ := hwpos
            simp only [Bool.and_eq_true, vecLeB_eq_true_iff, decide_eq_true_eq] at hstep
            obtain ⟨⟨⟨⟨hle', hpos⟩, hcost⟩, hgt⟩, hin⟩ := hstep
            have hw' := ((ih rem' (bA - vecCost rem rem') (k - bA)).mp hin).2.2
            exact (aliceWins_of_false hok).mpr ⟨rem', hle', hpos, hcost, hgt, hw'⟩
          | true =>
            simp only [hok, Bool.true_eq_false, ↓reduceIte, bobAllLose,
              foldr_and_eq_true_iff] at hwpos
            rw [aliceWins_of_true hok]
            intro rem' hle' hpos hcost hgf
            have hstep := hwpos rem' (mem_allVectorsLe_iff.mpr (vecLe_trans hle' hle₀))
            simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
              Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, not_lt,
              not_le] at hstep
            have hin : (rem', (bA, k - bA - vecCost rem rem')) ∈ winsTable cfg rem₀ k := by
              rcases hstep with hbad | hok_in
              · exfalso
                rcases hbad with ((h1 | h2) | h3) | h4
                · exact absurd (vecLeB_eq_true_iff.mpr hle') (by simp [h1])
                · omega
                · omega
                · rw [evalGoal, hgf] at h4; cases h4
              · exact hok_in
            exact ((ih rem' bA (k - bA - vecCost rem rem')).mp hin).2.2
        · simp [hwpos] at hmem
    · rintro ⟨hle₀, hlt, hw⟩
      by_cases hprev_lt : bA + bB < k
      · exact Or.inl ((ih rem bA bB).mpr ⟨hle₀, hprev_lt, hw⟩)
      · have hsum : bA + bB = k := by omega
        have hbB : bB = k - bA := by omega
        refine Or.inr ⟨rem, mem_allVectorsLe_iff.mpr hle₀, bA, by omega, ?_⟩
        have hwpos : winsAtPos cfg (allVectorsLe rem₀) (winsTable cfg rem₀ k)
            (rem, (bA, k - bA)) = true := by
          rw [winsAtPos]
          cases hok : evalGoal cfg rem with
          | false =>
            simp only [↓reduceIte, aliceCanWin, foldr_or_eq_true_iff]
            obtain ⟨rem', hle', hpos, hcost, hgt, hw'⟩ := (aliceWins_of_false hok).mp hw
            refine ⟨rem', mem_allVectorsLe_iff.mpr (vecLe_trans hle' hle₀), ?_⟩
            have hin : (rem', (bA - vecCost rem rem', k - bA)) ∈ winsTable cfg rem₀ k :=
              (ih rem' (bA - vecCost rem rem') (k - bA)).mpr
                ⟨vecLe_trans hle' hle₀, by omega, hbB ▸ hw'⟩
            simp [evalGoal, vecLeB_eq_true_iff.mpr hle', hpos, hcost, hgt, hin]
          | true =>
            simp only [Bool.true_eq_false, ↓reduceIte, bobAllLose, foldr_and_eq_true_iff]
            intro rem' hrem'
            by_cases hmov : vecLe rem' rem ∧ 0 < vecCost rem rem' ∧
                vecCost rem rem' ≤ k - bA ∧ evalGoal cfg rem' = false
            · obtain ⟨hle', hpos, hcost, hgf⟩ := hmov
              have hw' := (aliceWins_of_true hok).mp hw rem' hle' hpos (by omega) hgf
              have hin : (rem', (bA, k - bA - vecCost rem rem')) ∈ winsTable cfg rem₀ k :=
                (ih rem' bA (k - bA - vecCost rem rem')).mpr
                  ⟨vecLe_trans hle' hle₀, by omega, hbB ▸ hw'⟩
              simp [hin]
            · simp only [Bool.or_eq_true, Bool.not_eq_true']
              refine Or.inl ?_
              by_contra htr
              have htr' : (vecLeB rem' rem && decide (0 < vecCost rem rem') &&
                  decide (vecCost rem rem' ≤ k - bA) && !(evalGoal cfg rem')) = true := by
                cases h : (vecLeB rem' rem && decide (0 < vecCost rem rem') &&
                  decide (vecCost rem rem' ≤ k - bA) && !(evalGoal cfg rem'))
                · exact absurd h htr
                · rfl
              simp only [Bool.and_eq_true, vecLeB_eq_true_iff, decide_eq_true_eq,
                Bool.not_eq_true'] at htr'
              exact hmov ⟨htr'.1.1.1, htr'.1.1.2, htr'.1.2, htr'.2⟩
        simp [hwpos, hbB]

/-- Exact soundness and completeness of `decideWins`. -/
theorem decideWins_eq_true_iff (evalTbl : List (List Bool × ℕ)) (target : ℕ) (flip : Bool)
    (rem₀ : List ℕ) (bA bB : ℕ) :
    decideWins evalTbl target flip rem₀ bA bB = true ↔
      AliceWins (evalFromTbl evalTbl) target flip rem₀ bA bB := by
  rw [decideWins, decide_eq_true_eq, winsUpTo, mem_winsTable_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨vecLe_refl rem₀, Nat.lt_succ_self _, h⟩⟩

/-- Exact specification of `winningMove`: whenever Alice is unsatisfied (`goalEval = false`) and
winning from `(rem, bA, bB)` (with `rem ≤ᵥ rem₀`), `winningMove` returns `some rem'` satisfying
all legal move and winning-continuation invariants. -/
theorem winningMove_spec {evalTbl : List (List Bool × ℕ)} {target : ℕ} {flip : Bool}
    {rem₀ rem : List ℕ} {bA bB : ℕ}
    (hle₀ : vecLe rem rem₀)
    (hunsat : goalEval target flip (evalFromTbl evalTbl (unlocked rem)) = false)
    (hw : AliceWins (evalFromTbl evalTbl) target flip rem bA bB) :
    ∃ rem' : List ℕ,
      winningMove evalTbl target flip rem₀ rem bA bB = some rem' ∧
      vecLe rem' rem ∧ 0 < vecCost rem rem' ∧ vecCost rem rem' ≤ bA ∧
      goalEval target flip (evalFromTbl evalTbl (unlocked rem')) = true ∧
      AliceWins (evalFromTbl evalTbl) target flip rem' (bA - vecCost rem rem') bB := by
  let cfg : GameCfg := (evalTbl, (target, flip))
  set tbl := winsUpTo evalTbl target flip rem₀ (bA + bB)
  let pred : List ℕ → Bool := fun rem' ↦
    decide (0 < vecCost rem rem') && decide (vecCost rem rem' ≤ bA) &&
      evalGoal cfg rem' && decide ((rem', (bA - vecCost rem rem', bB)) ∈ tbl)
  have hfold_spec : ∀ L : List (List ℕ), (∃ x ∈ L, pred x = true) →
      ∃ x ∈ L, L.foldr (fun y acc ↦ if pred y = true then some y else acc) none = some x ∧
        pred x = true := by
    intro L
    induction L with
    | nil => rintro ⟨_, h, _⟩; cases h
    | cons hd tl ih =>
      intro hex
      rw [List.foldr_cons]
      by_cases hhd : pred hd = true
      · exact ⟨hd, List.mem_cons_self, by simp [hhd], hhd⟩
      · simp only [hhd]
        obtain ⟨x, hx, hpx⟩ := hex
        rcases List.mem_cons.mp hx with rfl | htl
        · exact absurd hpx hhd
        · obtain ⟨y, hy, hres, hpy⟩ := ih ⟨x, htl, hpx⟩
          exact ⟨y, List.mem_cons_of_mem hd hy, hres, hpy⟩
  obtain ⟨rem₁, hle₁, hpos₁, hcost₁, hgt₁, hw₁⟩ := (aliceWins_of_false hunsat).mp hw
  have hin₁ : (rem₁, (bA - vecCost rem rem₁, bB)) ∈ tbl :=
    (mem_winsTable_iff cfg rem₀ (bA + bB + 1) _ _ _).mpr
      ⟨vecLe_trans hle₁ hle₀, by omega, hw₁⟩
  have hex : ∃ x ∈ allVectorsLe rem, pred x = true :=
    ⟨rem₁, mem_allVectorsLe_iff.mpr hle₁, by simp [pred, evalGoal, cfg, hpos₁, hcost₁, hgt₁, hin₁]⟩
  obtain ⟨rem', hmem', hres, hpred'⟩ := hfold_spec (allVectorsLe rem) hex
  simp only [pred, Bool.and_eq_true, decide_eq_true_eq] at hpred'
  obtain ⟨⟨⟨hpos', hcost'⟩, hgt'⟩, hin'⟩ := hpred'
  have hw' := ((mem_winsTable_iff cfg rem₀ (bA + bB + 1) _ _ _).mp hin').2.2
  exact ⟨rem', hres, mem_allVectorsLe_iff.mp hmem', hpos', hcost', hgt', hw'⟩

/-! ### Factored primitive recursiveness of the minimax solver -/

private theorem primrec_aliceCanWin :
    Primrec fun arg : (GameCfg × List (List ℕ)) × (List GamePos × GamePos) ↦
      aliceCanWin arg.1.1 arg.1.2 arg.2.1 arg.2.2 := by
  let A := (GameCfg × List (List ℕ)) × (List GamePos × GamePos)
  have hcfg : Primrec fun a : A ↦ a.1.1 := Primrec.fst.comp Primrec.fst
  have hvecs : Primrec fun a : A ↦ a.1.2 := Primrec.snd.comp Primrec.fst
  have hprev : Primrec fun a : A ↦ a.2.1 := Primrec.fst.comp Primrec.snd
  have hrem : Primrec fun a : A ↦ a.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hbA : Primrec fun a : A ↦ a.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hbB : Primrec fun a : A ↦ a.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hcost : Primrec fun z : A × (List ℕ × Bool) ↦ vecCost z.1.2.2.1 z.2.1 :=
    primrec₂_vecCost.comp (hrem.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have hstep : Primrec₂ fun (a : A) (ra : List ℕ × Bool) ↦
      (vecLeB ra.1 a.2.2.1 && decide (0 < vecCost a.2.2.1 ra.1) &&
        decide (vecCost a.2.2.1 ra.1 ≤ a.2.2.2.1) &&
        evalGoal a.1.1 ra.1 &&
        decide ((ra.1, (a.2.2.2.1 - vecCost a.2.2.1 ra.1, a.2.2.2.2)) ∈ a.2.1)) || ra.2 :=
    Primrec₂.mk <| Primrec.or.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (Primrec.and.comp
            (Primrec.and.comp
              (primrec₂_vecLeB.comp (Primrec.fst.comp Primrec.snd) (hrem.comp Primrec.fst))
              (primrec_decide_of_pred (Primrec.nat_lt.comp (Primrec.const 0) hcost)))
            (primrec_decide_of_pred (Primrec.nat_le.comp hcost (hbA.comp Primrec.fst))))
          (primrec₂_evalGoal.comp (hcfg.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))
        (primrec_decide_of_pred (primrecRel_list_mem.comp
          (Primrec.pair (Primrec.fst.comp Primrec.snd)
            (Primrec.pair (Primrec.nat_sub.comp (hbA.comp Primrec.fst) hcost)
              (hbB.comp Primrec.fst)))
          (hprev.comp Primrec.fst))))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr hvecs (Primrec.const false) hstep

private theorem primrec_bobAllLose :
    Primrec fun arg : (GameCfg × List (List ℕ)) × (List GamePos × GamePos) ↦
      bobAllLose arg.1.1 arg.1.2 arg.2.1 arg.2.2 := by
  let A := (GameCfg × List (List ℕ)) × (List GamePos × GamePos)
  have hcfg : Primrec fun a : A ↦ a.1.1 := Primrec.fst.comp Primrec.fst
  have hvecs : Primrec fun a : A ↦ a.1.2 := Primrec.snd.comp Primrec.fst
  have hprev : Primrec fun a : A ↦ a.2.1 := Primrec.fst.comp Primrec.snd
  have hrem : Primrec fun a : A ↦ a.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hbA : Primrec fun a : A ↦ a.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hbB : Primrec fun a : A ↦ a.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hcost : Primrec fun z : A × (List ℕ × Bool) ↦ vecCost z.1.2.2.1 z.2.1 :=
    primrec₂_vecCost.comp (hrem.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have hstep : Primrec₂ fun (a : A) (ra : List ℕ × Bool) ↦
      (!(vecLeB ra.1 a.2.2.1 && decide (0 < vecCost a.2.2.1 ra.1) &&
        decide (vecCost a.2.2.1 ra.1 ≤ a.2.2.2.2) && !(evalGoal a.1.1 ra.1)) ||
        decide ((ra.1, (a.2.2.2.1, a.2.2.2.2 - vecCost a.2.2.1 ra.1)) ∈ a.2.1)) && ra.2 :=
    Primrec₂.mk <| Primrec.and.comp
      (Primrec.or.comp
        (Primrec.not.comp (Primrec.and.comp
          (Primrec.and.comp
            (Primrec.and.comp
              (primrec₂_vecLeB.comp (Primrec.fst.comp Primrec.snd) (hrem.comp Primrec.fst))
              (primrec_decide_of_pred (Primrec.nat_lt.comp (Primrec.const 0) hcost)))
            (primrec_decide_of_pred (Primrec.nat_le.comp hcost (hbB.comp Primrec.fst))))
          (Primrec.not.comp
            (primrec₂_evalGoal.comp (hcfg.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))))
        (primrec_decide_of_pred (primrecRel_list_mem.comp
          (Primrec.pair (Primrec.fst.comp Primrec.snd)
            (Primrec.pair (hbA.comp Primrec.fst)
              (Primrec.nat_sub.comp (hbB.comp Primrec.fst) hcost)))
          (hprev.comp Primrec.fst))))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr hvecs (Primrec.const true) hstep

private theorem primrec_winsAtPos :
    Primrec fun arg : (GameCfg × List (List ℕ)) × (List GamePos × GamePos) ↦
      winsAtPos arg.1.1 arg.1.2 arg.2.1 arg.2.2 :=
  Primrec.ite
    (Primrec.eq.comp
      (primrec₂_evalGoal.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.const false))
    primrec_aliceCanWin primrec_bobAllLose

private theorem primrec_winsLayerStep :
    Primrec fun arg : (GameCfg × List (List ℕ)) × (ℕ × List GamePos) ↦
      winsLayerStep arg.1.1 arg.1.2 arg.2.1 arg.2.2 := by
  let B := (GameCfg × List (List ℕ)) × (ℕ × List GamePos)
  have hinner : Primrec fun q : (B × List ℕ) × ℕ ↦
      if winsAtPos q.1.1.1.1 q.1.1.1.2 q.1.1.2.2 (q.1.2, (q.2, q.1.1.2.1 - q.2)) = true
      then [(q.1.2, (q.2, q.1.1.2.1 - q.2))] else [] := by
    have hpos : Primrec fun q : (B × List ℕ) × ℕ ↦ (q.1.2, (q.2, q.1.1.2.1 - q.2)) :=
      Primrec.pair (Primrec.snd.comp Primrec.fst)
        (Primrec.pair Primrec.snd
          (Primrec.nat_sub.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
            Primrec.snd))
    have hcond : Primrec fun q : (B × List ℕ) × ℕ ↦
        winsAtPos q.1.1.1.1 q.1.1.1.2 q.1.1.2.2 (q.1.2, (q.2, q.1.1.2.1 - q.2)) :=
      primrec_winsAtPos.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) hpos))
    exact Primrec.ite (Primrec.eq.comp hcond (Primrec.const true))
      (Primrec.list_cons.comp hpos (Primrec.const [])) (Primrec.const [])
  have hmid : Primrec₂ fun (b : B) (rem : List ℕ) ↦
      (List.range (b.2.1 + 1)).flatMap fun bA ↦
        if winsAtPos b.1.1 b.1.2 b.2.2 (rem, (bA, b.2.1 - bA)) = true
        then [(rem, (bA, b.2.1 - bA))] else [] :=
    Primrec₂.mk <| Primrec.list_flatMap
      (Primrec.list_range.comp (Primrec.succ.comp
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec₂.mk hinner)
  exact Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
    (Primrec.list_flatMap (Primrec.snd.comp Primrec.fst) hmid)

/-- `winsTable` is primitive recursive. -/
theorem primrec_winsTable :
    Primrec fun arg : (GameCfg × List ℕ) × ℕ ↦ winsTable arg.1.1 arg.1.2 arg.2 := by
  have hstep : Primrec₂ fun (p : GameCfg × List ℕ) (sp : ℕ × List GamePos) ↦
      winsLayerStep p.1 (allVectorsLe p.2) sp.1 sp.2 :=
    Primrec₂.mk <| primrec_winsLayerStep.comp
      (Primrec.pair
        (Primrec.pair (Primrec.fst.comp Primrec.fst)
          (primrec_allVectorsLe.comp (Primrec.snd.comp Primrec.fst)))
        Primrec.snd)
  exact ((Primrec.nat_rec (Primrec.const ([] : List GamePos)) hstep).comp
    Primrec.fst Primrec.snd).of_eq fun arg ↦ by
    rcases arg with ⟨⟨cfg, rem₀⟩, k⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      change winsLayerStep cfg (allVectorsLe rem₀) k _ = winsTable cfg rem₀ (k + 1)
      rw [ih, winsTable]

/-- `winsUpTo` is primitive recursive in its parameters. -/
theorem primrec_winsUpTo :
    Primrec fun arg : (GameCfg × List ℕ) × ℕ ↦
      winsUpTo arg.1.1.1 arg.1.1.2.1 arg.1.1.2.2 arg.1.2 arg.2 :=
  (primrec_winsTable.comp (Primrec.pair Primrec.fst (Primrec.succ.comp Primrec.snd))).of_eq
    fun _ ↦ rfl

/-- `decideWins` is primitive recursive. -/
theorem primrec_decideWins :
    Primrec fun arg : (GameCfg × List ℕ) × (ℕ × ℕ) ↦
      decideWins arg.1.1.1 arg.1.1.2.1 arg.1.1.2.2 arg.1.2 arg.2.1 arg.2.2 := by
  have htbl : Primrec fun arg : (GameCfg × List ℕ) × (ℕ × ℕ) ↦
      winsUpTo arg.1.1.1 arg.1.1.2.1 arg.1.1.2.2 arg.1.2 (arg.2.1 + arg.2.2) :=
    primrec_winsUpTo.comp (Primrec.pair Primrec.fst
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
  exact primrec_decide_of_pred (primrecRel_list_mem.comp
    (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd) htbl)

/-- `winningMove` is primitive recursive. -/
theorem primrec_winningMove :
    Primrec fun arg : (GameCfg × (List ℕ × List ℕ)) × (ℕ × ℕ) ↦
      winningMove arg.1.1.1 arg.1.1.2.1 arg.1.1.2.2 arg.1.2.1 arg.1.2.2 arg.2.1 arg.2.2 := by
  let A := (GameCfg × (List ℕ × List ℕ)) × (ℕ × ℕ)
  have hcfg : Primrec fun a : A ↦ a.1.1 := Primrec.fst.comp Primrec.fst
  have hrem₀ : Primrec fun a : A ↦ a.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hrem : Primrec fun a : A ↦ a.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hbA : Primrec fun a : A ↦ a.2.1 := Primrec.fst.comp Primrec.snd
  have hbB : Primrec fun a : A ↦ a.2.2 := Primrec.snd.comp Primrec.snd
  have htbl : Primrec fun a : A ↦
      winsUpTo a.1.1.1 a.1.1.2.1 a.1.1.2.2 a.1.2.1 (a.2.1 + a.2.2) :=
    primrec_winsUpTo.comp (Primrec.pair (Primrec.pair hcfg hrem₀) (Primrec.nat_add.comp hbA hbB))
  have hcost : Primrec fun z : A × (List ℕ × Option (List ℕ)) ↦ vecCost z.1.1.2.2 z.2.1 :=
    primrec₂_vecCost.comp (hrem.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have hcond : Primrec fun z : A × (List ℕ × Option (List ℕ)) ↦
      decide (0 < vecCost z.1.1.2.2 z.2.1) && decide (vecCost z.1.1.2.2 z.2.1 ≤ z.1.2.1) &&
        evalGoal z.1.1.1 z.2.1 &&
        decide ((z.2.1, (z.1.2.1 - vecCost z.1.1.2.2 z.2.1, z.1.2.2)) ∈
          winsUpTo z.1.1.1.1 z.1.1.1.2.1 z.1.1.1.2.2 z.1.1.2.1 (z.1.2.1 + z.1.2.2)) :=
    Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (primrec_decide_of_pred (Primrec.nat_lt.comp (Primrec.const 0) hcost))
          (primrec_decide_of_pred (Primrec.nat_le.comp hcost (hbA.comp Primrec.fst))))
        (primrec₂_evalGoal.comp (hcfg.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))
      (primrec_decide_of_pred (primrecRel_list_mem.comp
        (Primrec.pair (Primrec.fst.comp Primrec.snd)
          (Primrec.pair (Primrec.nat_sub.comp (hbA.comp Primrec.fst) hcost)
            (hbB.comp Primrec.fst)))
        (htbl.comp Primrec.fst)))
  have hstep : Primrec₂ fun (a : A) (ra : List ℕ × Option (List ℕ)) ↦
      if (decide (0 < vecCost a.1.2.2 ra.1) && decide (vecCost a.1.2.2 ra.1 ≤ a.2.1) &&
          evalGoal a.1.1 ra.1 &&
          decide ((ra.1, (a.2.1 - vecCost a.1.2.2 ra.1, a.2.2)) ∈
            winsUpTo a.1.1.1 a.1.1.2.1 a.1.1.2.2 a.1.2.1 (a.2.1 + a.2.2))) = true
      then some ra.1 else ra.2 :=
    Primrec₂.mk <| Primrec.ite (Primrec.eq.comp hcond (Primrec.const true))
      (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr (primrec_allVectorsLe.comp hrem) (Primrec.const none) hstep

end Papers.arxiv_2605_16261
