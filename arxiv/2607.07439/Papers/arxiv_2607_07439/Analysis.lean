module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Konrad, Kheeran K. Naidu, Archie
   Walton, Eric Wang, "On the Assadi Liu Tarjan Auction Algorithm for Bipartite Matching:
   Simplification, Alternative Analysis, and Hard Instance", arXiv:2607.07439,
   https://arxiv.org/abs/2607.07439. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07439.Algorithm

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Augmenting-Path Analysis of the Simplified ALT Algorithm

This module formalizes Section 3 (`sec:analysis`, `main.tex:166-252`) of Konrad, Naidu, Walton,
and Wang (`arXiv:2607.07439`).

## Main definitions

* `IsSymmDiffAugPath`: an `M`-augmenting path in `M ⊕ OPT`, represented as a `CslibFrontier`
  `IsAugmentingPath G M p` whose non-matching edges lie in `OPT`.
* `augPathStarts`: the finite set of starting `A_OPT`-vertices of augmenting paths in `M ⊕ OPT`.

## Main results

* `isSymmDiffAugPath_unique` / `isSymmDiffAugPath_disjoint_left`: uniqueness and left-vertex
  disjointness of augmenting paths in `M ⊕ OPT`.
* `card_matching_add_card_augPathStarts_eq`: `|M| + |𝒜| = |OPT|` when `OPT` is maximum.
* `cMin_le_of_isSymmDiffAugPath` and `card_augPathStarts_ge_le` / `card_augPathStarts_ge_le_real`:
  Lemma 1 (`lem:aug-path-length`, `main.tex:186-203`).
* `approx_of_card_low_cMin_le` (and `approx_of_card_low_cMin_unmatched_le`): Corollary 2
  (`cor:approx`, `main.tex:217-225`), formulated directly over `augPathStarts G M_r OPT` (`S_r`)
  and specialized to `matchedLeft OPT \ matchedLeft M_r`.
* `alt_approx_theorem` (and `alt_approx_theorem_ceil`, `alt_approx_theorem_floor`): Theorem 3
  (`main.tex:228-252`), showing Algorithm 1 outputs a `(1 - ε)`-approximation in `49 / ε^2`
  rounds (in fact any `R ≥ 12 / ε^2` rounds suffices).
* `counterexample_k21_large_matching_rounds`: explicit `K_{2,1}` witness illustrating why the
  unrestricted v1 intermediate bound on `|N_r|` and `A_OPT \ A(M_r)` (`main.tex:237` in the staged
  v1 draft) fails without restricting to `S_r` and `\hat{N}_r` (Theorem 3 holds unconditionally).
-/

public section

namespace Papers.arxiv_2607_07439

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Online.BipartiteMatching

section SymmDiffAugPaths

variable {A B : Type*}

/-- An `M`-augmenting path in `M ⊕ OPT`, encoded by its list of `OPT`-edges
`[(a₀, b₁), (a₁, b₂), ..., (aₖ, b_{k+1})]` of length `k + 1` (corresponding to `2k + 1` edges in
`M ⊕ OPT`). -/
@[expose]
def IsSymmDiffAugPath [DecidableEq A] [DecidableEq B] (G : A × B → Bool)
    (M OPT : Finset (A × B)) (p : List (A × B)) : Prop :=
  IsAugmentingPath G M p ∧ ∀ e ∈ p, e ∈ OPT

/-- The set of starting vertices `a₀ ∈ A_OPT \ A(M)` of augmenting paths in `M ⊕ OPT`. -/
noncomputable def augPathStarts [DecidableEq A] [DecidableEq B] (G : A × B → Bool)
    (M OPT : Finset (A × B)) : Finset A := by
  classical
  exact (matchedLeft OPT \ matchedLeft M).filter fun a₀ ↦
    ∃ p, IsSymmDiffAugPath G M OPT p ∧ ∃ e ∈ p.head?, e.1 = a₀

/-- Membership characterization for `augPathStarts`. -/
theorem mem_augPathStarts_iff [DecidableEq A] [DecidableEq B] {G : A × B → Bool}
    {M OPT : Finset (A × B)} {a₀ : A} :
    a₀ ∈ augPathStarts G M OPT ↔
      a₀ ∈ matchedLeft OPT ∧ a₀ ∉ matchedLeft M ∧
        ∃ p, IsSymmDiffAugPath G M OPT p ∧ ∃ e ∈ p.head?, e.1 = a₀ := by
  classical
  simp [augPathStarts, and_assoc]

/-! ### Deterministic Alternating-Walk Chasing in `M ⊕ OPT` -/

private noncomputable def leftMate (M : Finset (A × B)) (a : A) : Option B := by
  classical
  exact if h : ∃ b, (a, b) ∈ M then some h.choose else none

private noncomputable def rightMate (M : Finset (A × B)) (b : B) : Option A := by
  classical
  exact if h : ∃ a, (a, b) ∈ M then some h.choose else none

private theorem leftMate_eq_some_iff {G : A × B → Bool} {M : Finset (A × B)}
    (hM : IsMatching G M) {a : A} {b : B} :
    leftMate M a = some b ↔ (a, b) ∈ M := by
  classical
  unfold leftMate
  split_ifs with h
  · constructor
    · intro heq
      have hch := h.choose_spec
      cases Option.some.inj heq
      exact hch
    · intro hab
      exact congrArg some (hM.2.1 a _ b h.choose_spec hab)
  · simp only [false_iff]
    exact fun hab ↦ h ⟨b, hab⟩

private theorem leftMate_eq_none_iff [DecidableEq A] {M : Finset (A × B)} {a : A} :
    leftMate M a = none ↔ a ∉ matchedLeft M := by
  classical
  unfold leftMate
  split_ifs with h
  · simp only [false_iff, not_not]
    exact mem_matchedLeft.mpr h
  · simp only [true_iff]
    exact fun hm ↦ h (mem_matchedLeft.mp hm)

private theorem rightMate_eq_some_iff {G : A × B → Bool} {M : Finset (A × B)}
    (hM : IsMatching G M) {b : B} {a : A} :
    rightMate M b = some a ↔ (a, b) ∈ M := by
  classical
  unfold rightMate
  split_ifs with h
  · constructor
    · intro heq
      have hch := h.choose_spec
      cases Option.some.inj heq
      exact hch
    · intro hab
      exact congrArg some (hM.2.2 _ a b h.choose_spec hab)
  · simp only [false_iff]
    exact fun hab ↦ h ⟨a, hab⟩

private noncomputable def stepFwd (M OPT : Finset (A × B)) (a : A) : Option A :=
  (leftMate OPT a).bind (rightMate M)

private noncomputable def iterFwd (M OPT : Finset (A × B)) : ℕ → A → Option A
  | 0, a => some a
  | n + 1, a => (iterFwd M OPT n a).bind (stepFwd M OPT)

private theorem stepFwd_eq_some_iff {G : A × B → Bool} {M OPT : Finset (A × B)}
    (hM : IsMatching G M) (hOPT : IsMatching G OPT) {a a' : A} :
    stepFwd M OPT a = some a' ↔ ∃ b, (a, b) ∈ OPT ∧ (a', b) ∈ M := by
  classical
  unfold stepFwd
  cases h1 : leftMate OPT a with
  | none =>
    simp only [Option.bind_none, reduceCtorEq, false_iff, not_exists, not_and]
    intro b hab _
    exact (leftMate_eq_none_iff.mp h1) (mem_matchedLeft.mpr ⟨b, hab⟩)
  | some b =>
    simp only [Option.bind_some]
    rw [rightMate_eq_some_iff hM]
    have hab : (a, b) ∈ OPT := (leftMate_eq_some_iff hOPT).mp h1
    constructor
    · intro ha'b
      exact ⟨b, hab, ha'b⟩
    · rintro ⟨b', hab', ha'b'⟩
      have hbb' : b = b' := hOPT.2.1 a b b' hab hab'
      exact hbb' ▸ ha'b'

private theorem stepFwd_inj {G : A × B → Bool} {M OPT : Finset (A × B)}
    (hM : IsMatching G M) (hOPT : IsMatching G OPT) {a₁ a₂ a' : A}
    (h₁ : stepFwd M OPT a₁ = some a') (h₂ : stepFwd M OPT a₂ = some a') :
    a₁ = a₂ := by
  obtain ⟨b₁, h1OPT, h1M⟩ := (stepFwd_eq_some_iff hM hOPT).mp h₁
  obtain ⟨b₂, h2OPT, h2M⟩ := (stepFwd_eq_some_iff hM hOPT).mp h₂
  have hb : b₁ = b₂ := hM.2.1 a' b₁ b₂ h1M h2M
  exact hOPT.2.2 a₁ a₂ b₁ h1OPT (hb ▸ h2OPT)

private theorem stepFwd_ne_of_not_mem_matchedLeft [DecidableEq A] {G : A × B → Bool}
    {M OPT : Finset (A × B)} (hM : IsMatching G M) (hOPT : IsMatching G OPT) {a₀ x : A}
    (ha₀ : a₀ ∉ matchedLeft M) : stepFwd M OPT x ≠ some a₀ := by
  intro h
  obtain ⟨b, _, ha₀b⟩ := (stepFwd_eq_some_iff hM hOPT).mp h
  exact ha₀ (mem_matchedLeft.mpr ⟨b, ha₀b⟩)

private theorem iterFwd_eq_some_inj [DecidableEq A] {G : A × B → Bool} {M OPT : Finset (A × B)}
    (hM : IsMatching G M) (hOPT : IsMatching G OPT) {a₁ a₂ : A}
    (ha₁ : a₁ ∉ matchedLeft M) (ha₂ : a₂ ∉ matchedLeft M) :
    ∀ {i j : ℕ} {y : A}, iterFwd M OPT i a₁ = some y → iterFwd M OPT j a₂ = some y →
      i = j ∧ a₁ = a₂ := by
  intro i
  induction i with
  | zero =>
    intro j y hi hj
    have hy : a₁ = y := Option.some.inj hi
    subst hy
    cases j with
    | zero =>
      exact ⟨rfl, (Option.some.inj hj).symm⟩
    | succ j' =>
      cases hprev : iterFwd M OPT j' a₂ with
      | none =>
        simp [iterFwd, hprev] at hj
      | some z =>
        simp only [iterFwd, hprev, Option.bind_some] at hj
        exact absurd hj (stepFwd_ne_of_not_mem_matchedLeft hM hOPT ha₁)
  | succ i' ih =>
    intro j y hi hj
    cases hpi : iterFwd M OPT i' a₁ with
    | none => simp [iterFwd, hpi] at hi
    | some z₁ =>
      simp only [iterFwd, hpi, Option.bind_some] at hi
      cases j with
      | zero =>
        have hy : a₂ = y := Option.some.inj hj
        subst hy
        exact absurd hi (stepFwd_ne_of_not_mem_matchedLeft hM hOPT ha₂)
      | succ j' =>
        cases hpj : iterFwd M OPT j' a₂ with
        | none => simp [iterFwd, hpj] at hj
        | some z₂ =>
          simp only [iterFwd, hpj, Option.bind_some] at hj
          have hz : z₁ = z₂ := stepFwd_inj hM hOPT hi hj
          subst hz
          obtain ⟨hij, ha⟩ := ih hpi hpj
          exact ⟨congrArg Nat.succ hij, ha⟩

private theorem iterFwd_add (M OPT : Finset (A × B)) (m n : ℕ) (a : A) :
    iterFwd M OPT (m + n) a = (iterFwd M OPT m a).bind (iterFwd M OPT n) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero]
    cases iterFwd M OPT m a <;> rfl
  | succ n ih =>
    rw [← Nat.add_assoc]
    simp only [iterFwd, ih]
    cases iterFwd M OPT m a with
    | none => rfl
    | some x => rfl

private theorem iterFwd_succ_left (M OPT : Finset (A × B)) (n : ℕ) (a : A) :
    iterFwd M OPT (n + 1) a = (stepFwd M OPT a).bind (iterFwd M OPT n) := by
  rw [Nat.add_comm, iterFwd_add]
  rfl

private theorem iterFwd_terminates [DecidableEq A] {G : A × B → Bool} {M OPT : Finset (A × B)}
    (hM : IsMatching G M) (hOPT : IsMatching G OPT) {a₀ : A}
    (ha₀ : a₀ ∉ matchedLeft M) :
    ∃ k ≤ (matchedLeft OPT).card,
      ∃ aEnd, iterFwd M OPT k a₀ = some aEnd ∧ stepFwd M OPT aEnd = none := by
  by_contra h
  push Not at h
  have hall : ∀ n ≤ (matchedLeft OPT).card + 1, (iterFwd M OPT n a₀).isSome := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [iterFwd]
    | succ n ih =>
      intro hn
      have hsome := ih (Nat.le_of_succ_le hn)
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
      have hne : stepFwd M OPT x ≠ none := h n (Nat.le_of_succ_le_succ hn) x hx
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
      simp [iterFwd, hx, hy]
  let f : Fin ((matchedLeft OPT).card + 1) → A := fun i ↦
    (iterFwd M OPT i.1 a₀).get (hall i.1 (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.2)))
  have hf_mem : ∀ i : Fin ((matchedLeft OPT).card + 1), f i ∈ matchedLeft OPT := by
    intro i
    have hsome := hall (i.1 + 1) (Nat.succ_le_of_lt i.2)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
    have hfi : iterFwd M OPT i.1 a₀ = some (f i) := (Option.some_get _).symm
    simp only [iterFwd, hfi, Option.bind_some] at hy
    obtain ⟨b, hbOPT, _⟩ := (stepFwd_eq_some_iff hM hOPT).mp hy
    exact mem_matchedLeft.mpr ⟨b, hbOPT⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hi : iterFwd M OPT i.1 a₀ = some (f i) := (Option.some_get _).symm
    have hj : iterFwd M OPT j.1 a₀ = some (f j) := (Option.some_get _).symm
    rw [hij] at hi
    exact Fin.ext (iterFwd_eq_some_inj hM hOPT ha₀ ha₀ hi hj).1
  let img := Finset.univ.image f
  have hsub : img ⊆ matchedLeft OPT := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hf_mem i
  have hcard : img.card = (matchedLeft OPT).card + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hle := Finset.card_le_card hsub
  omega

private theorem mem_list_getElem_of_isSymmDiffAugPath [DecidableEq A] [DecidableEq B]
    {G : A × B → Bool} {M OPT : Finset (A × B)}
    (hM : IsMatching G M) (hOPT : IsMatching G OPT) {p : List (A × B)}
    (hp : IsSymmDiffAugPath G M OPT p) {e₀ : A × B} (he₀ : e₀ ∈ p.head?) :
    ∀ (i : ℕ) (hi : i < p.length),
      iterFwd M OPT i e₀.1 = some p[i].1 ∧ (p[i].1, p[i].2) ∈ OPT := by
  intro i
  induction i with
  | zero =>
    intro hi
    have hhd : p[0] = e₀ := by
      cases p with
      | nil => simp at hi
      | cons x xs =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he₀
        simp [he₀]
    refine ⟨?_, ?_⟩
    · simp [iterFwd, hhd]
    · exact hp.2 p[0] (List.getElem_mem hi)
  | succ i ih =>
    intro hi
    have hi' : i < p.length := Nat.lt_of_succ_lt hi
    obtain ⟨hiter, hOPT_i⟩ := ih hi'
    have hchain : (p[i + 1].1, p[i].2) ∈ M :=
      List.isChain_iff_getElem.mp hp.1.chain i hi
    have hstep : stepFwd M OPT p[i].1 = some p[i + 1].1 :=
      (stepFwd_eq_some_iff hM hOPT).mpr ⟨p[i].2, hOPT_i, hchain⟩
    refine ⟨?_, hp.2 p[i + 1] (List.getElem_mem hi)⟩
    simp [iterFwd, hiter, hstep]

private theorem isSymmDiffAugPath_end_stepFwd_none [DecidableEq A] [DecidableEq B]
    {G : A × B → Bool} {M OPT : Finset (A × B)}
    (hM : IsMatching G M) (hOPT : IsMatching G OPT) {p : List (A × B)}
    (hp : IsSymmDiffAugPath G M OPT p) {e₀ : A × B} (he₀ : e₀ ∈ p.head?) :
    ∃ aEnd bEnd,
      iterFwd M OPT (p.length - 1) e₀.1 = some aEnd ∧
      (aEnd, bEnd) ∈ OPT ∧ bEnd ∉ matchedRight M ∧ stepFwd M OPT aEnd = none := by
  have hpos : 0 < p.length := List.length_pos_of_ne_nil hp.1.ne_nil
  have hlast_lt : p.length - 1 < p.length := Nat.sub_lt hpos Nat.one_pos
  obtain ⟨hiter, hOPT_last⟩ :=
    mem_list_getElem_of_isSymmDiffAugPath hM hOPT hp he₀ (p.length - 1) hlast_lt
  have hmem_last : p[p.length - 1] ∈ p.getLast? := by
    rw [List.getLast?_eq_getElem?]
    simp [hlast_lt]
  have hfree : p[p.length - 1].2 ∉ matchedRight M := hp.1.last_free _ hmem_last
  refine ⟨p[p.length - 1].1, p[p.length - 1].2, hiter, hOPT_last, hfree, ?_⟩
  cases hsf : stepFwd M OPT p[p.length - 1].1 with
  | none => rfl
  | some a' =>
    obtain ⟨b', hb'OPT, ha'b'⟩ := (stepFwd_eq_some_iff hM hOPT).mp hsf
    have hbb' : p[p.length - 1].2 = b' := hOPT.2.1 _ _ _ hOPT_last hb'OPT
    exact absurd (mem_matchedRight.mpr ⟨a', hbb' ▸ ha'b'⟩) hfree

/-- Uniqueness of augmenting paths in `M ⊕ OPT`: two augmenting paths in `M ⊕ OPT` with the same
starting `A`-vertex are identical. -/
theorem isSymmDiffAugPath_unique [DecidableEq A] [DecidableEq B]
    {G : A × B → Bool} {M OPT : Finset (A × B)}
    (hM : IsMatching G M) (hOPT : IsMatching G OPT) {p₁ p₂ : List (A × B)}
    (hp₁ : IsSymmDiffAugPath G M OPT p₁) (hp₂ : IsSymmDiffAugPath G M OPT p₂)
    {e₁ e₂ : A × B} (he₁ : e₁ ∈ p₁.head?) (he₂ : e₂ ∈ p₂.head?) (hstart : e₁.1 = e₂.1) :
    p₁ = p₂ := by
  have hpos₁ : 0 < p₁.length := List.length_pos_of_ne_nil hp₁.1.ne_nil
  have hpos₂ : 0 < p₂.length := List.length_pos_of_ne_nil hp₂.1.ne_nil
  obtain ⟨a₁, _, hiter₁, _, _, hnone₁⟩ :=
    isSymmDiffAugPath_end_stepFwd_none hM hOPT hp₁ he₁
  obtain ⟨a₂, _, hiter₂, _, _, hnone₂⟩ :=
    isSymmDiffAugPath_end_stepFwd_none hM hOPT hp₂ he₂
  have hlen : p₁.length = p₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsucc_lt : (p₁.length - 1) + 1 < p₂.length := by omega
      have hsome :=
        (mem_list_getElem_of_isSymmDiffAugPath hM hOPT hp₂ he₂ _ hsucc_lt).1
      rw [← hstart] at hsome
      simp only [iterFwd, hiter₁, Option.bind_some, hnone₁] at hsome
      simp at hsome
    · have hsucc_lt : (p₂.length - 1) + 1 < p₁.length := by omega
      have hsome :=
        (mem_list_getElem_of_isSymmDiffAugPath hM hOPT hp₁ he₁ _ hsucc_lt).1
      rw [hstart] at hsome
      simp only [iterFwd, hiter₂, Option.bind_some, hnone₂] at hsome
      simp at hsome
  apply List.ext_getElem hlen
  intro i hi₁ hi₂
  obtain ⟨h1, hOPT1⟩ := mem_list_getElem_of_isSymmDiffAugPath hM hOPT hp₁ he₁ i hi₁
  obtain ⟨h2, hOPT2⟩ := mem_list_getElem_of_isSymmDiffAugPath hM hOPT hp₂ he₂ i hi₂
  rw [hstart] at h1
  have hfst : p₁[i].1 = p₂[i].1 := Option.some.inj (h1.symm.trans h2)
  have hsnd : p₁[i].2 = p₂[i].2 := hOPT.2.1 _ _ _ (hfst ▸ hOPT1) hOPT2
  exact Prod.ext hfst hsnd

/-- Distinct augmenting paths in `M ⊕ OPT` (starting at distinct `A`-vertices) have disjoint
`A`-vertex sets. -/
theorem isSymmDiffAugPath_disjoint_left [DecidableEq A] [DecidableEq B]
    {G : A × B → Bool} {M OPT : Finset (A × B)}
    (hM : IsMatching G M) (hOPT : IsMatching G OPT) {p₁ p₂ : List (A × B)}
    (hp₁ : IsSymmDiffAugPath G M OPT p₁) (hp₂ : IsSymmDiffAugPath G M OPT p₂)
    {e₁ e₂ : A × B} (he₁ : e₁ ∈ p₁.head?) (he₂ : e₂ ∈ p₂.head?) (hne : e₁.1 ≠ e₂.1) :
    Disjoint (p₁.map Prod.fst).toFinset (p₂.map Prod.fst).toFinset := by
  rw [Finset.disjoint_left]
  intro a ha₁ ha₂
  rw [List.mem_toFinset, List.mem_map] at ha₁ ha₂
  obtain ⟨x₁, hx₁, rfl⟩ := ha₁
  obtain ⟨x₂, hx₂, hx_eq⟩ := ha₂
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx₂
  have h1 := (mem_list_getElem_of_isSymmDiffAugPath hM hOPT hp₁ he₁ i hi).1
  have h2 := (mem_list_getElem_of_isSymmDiffAugPath hM hOPT hp₂ he₂ j hj).1
  rw [hx_eq] at h2
  have ha₁free := hp₁.1.head_free e₁ he₁
  have ha₂free := hp₂.1.head_free e₂ he₂
  exact hne (iterFwd_eq_some_inj hM hOPT ha₁free ha₂free h1 h2).2

private noncomputable def buildAugPath (M OPT : Finset (A × B)) : ℕ → A → List (A × B)
  | 0, a =>
    match leftMate OPT a with
    | some b => [(a, b)]
    | none => []
  | k + 1, a =>
    match leftMate OPT a with
    | some b =>
      match rightMate M b with
      | some a' => (a, b) :: buildAugPath M OPT k a'
      | none => [(a, b)]
    | none => []

private theorem buildAugPath_spec [DecidableEq B] {G : A × B → Bool} {M OPT : Finset (A × B)}
    (hM : IsMatching G M) (hOPT : IsMatching G OPT) :
    ∀ (k : ℕ) {a₀ aEnd : A} {bEnd : B},
      iterFwd M OPT k a₀ = some aEnd →
      (aEnd, bEnd) ∈ OPT → bEnd ∉ matchedRight M →
      let p := buildAugPath M OPT k a₀
      p.length = k + 1 ∧
        (∀ e ∈ p, e ∈ OPT) ∧
        (∀ i (hi : i < p.length), iterFwd M OPT i a₀ = some p[i].1) ∧
        p.IsChain (fun x y ↦ (y.1, x.2) ∈ M) ∧
        (∃ e ∈ p.head?, e.1 = a₀) ∧
        (∀ e ∈ p.getLast?, e.2 = bEnd) := by
  intro k
  induction k with
  | zero =>
    intro a₀ aEnd bEnd hiter hOPT_end _
    have ha : a₀ = aEnd := Option.some.inj hiter
    subst ha
    have hlm : leftMate OPT a₀ = some bEnd := (leftMate_eq_some_iff hOPT).mpr hOPT_end
    simp only [buildAugPath, hlm]
    refine ⟨rfl, ?_, ?_, List.isChain_singleton _, ⟨(a₀, bEnd), by simp, rfl⟩, ?_⟩
    · intro e he
      simp only [List.mem_singleton] at he
      exact he ▸ hOPT_end
    · intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp [iterFwd]
    · intro e he
      simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at he
      exact he ▸ rfl
  | succ k ih =>
    intro a₀ aEnd bEnd hiter hOPT_end hbEnd_free
    have hiter' : (stepFwd M OPT a₀).bind (iterFwd M OPT k) = some aEnd := by
      rw [← iterFwd_succ_left]
      exact hiter
    cases hsf : stepFwd M OPT a₀ with
    | none => simp [hsf] at hiter'
    | some a₁ =>
      simp only [hsf, Option.bind_some] at hiter'
      obtain ⟨b₁, ha₀b₁, ha₁b₁⟩ := (stepFwd_eq_some_iff hM hOPT).mp hsf
      have hlm : leftMate OPT a₀ = some b₁ := (leftMate_eq_some_iff hOPT).mpr ha₀b₁
      have hrm : rightMate M b₁ = some a₁ := (rightMate_eq_some_iff hM).mpr ha₁b₁
      obtain ⟨hlen, hmem, hget, hchain, ⟨e₁, he₁, he₁_fst⟩, hlast⟩ :=
        ih hiter' hOPT_end hbEnd_free
      have hdef : buildAugPath M OPT (k + 1) a₀ = (a₀, b₁) :: buildAugPath M OPT k a₁ := by
        simp [buildAugPath, hlm, hrm]
      rw [hdef]
      refine ⟨by simp [hlen], ?_, ?_, ?_, ⟨(a₀, b₁), by simp, rfl⟩, ?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact ha₀b₁
        · exact hmem e he'
      · intro i hi
        cases i with
        | zero => simp [iterFwd]
        | succ i' =>
          have hi' : i' < (buildAugPath M OPT k a₁).length := by
            simp only [List.length_cons] at hi; omega
          rw [iterFwd_succ_left, hsf, Option.bind_some]
          exact hget i' hi'
      · cases hrest : buildAugPath M OPT k a₁ with
        | nil => simp [hrest] at hlen
        | cons y ys =>
          rw [hrest] at he₁ hchain
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he₁
          subst he₁
          exact List.IsChain.cons_cons (he₁_fst.symm ▸ ha₁b₁) hchain
      · intro e he
        cases hrest : buildAugPath M OPT k a₁ with
        | nil => simp [hrest] at hlen
        | cons y ys =>
          rw [hrest] at he hlast
          exact hlast e (by simpa using he)

private theorem isSymmDiffAugPath_of_end_free [DecidableEq A] [DecidableEq B]
    {G : A × B → Bool} {M OPT : Finset (A × B)}
    (hM : IsMatching G M) (hOPT : IsMatching G OPT) {a₀ aEnd : A} {bEnd : B} {k : ℕ}
    (ha₀ : a₀ ∉ matchedLeft M)
    (hiter : iterFwd M OPT k a₀ = some aEnd)
    (hOPT_end : (aEnd, bEnd) ∈ OPT) (hbEnd_free : bEnd ∉ matchedRight M) :
    ∃ p, IsSymmDiffAugPath G M OPT p ∧ ∃ e ∈ p.head?, e.1 = a₀ := by
  let p := buildAugPath M OPT k a₀
  obtain ⟨hlen, hmem, hget, hchain, ⟨e₀, he₀, he₀_fst⟩, hlast⟩ :=
    buildAugPath_spec hM hOPT k hiter hOPT_end hbEnd_free
  refine ⟨p, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hchain⟩, hmem⟩, e₀, he₀, he₀_fst⟩
  · exact List.ne_nil_of_length_pos (by have hp_len : p.length = k + 1 := hlen; omega)
  · intro e he
    exact hOPT.1 e (hmem e he)
  · rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at hij
    have h1 := hget i hi
    have h2 := hget j hj
    rw [hij] at h1
    exact Fin.ext (iterFwd_eq_some_inj hM hOPT ha₀ ha₀ h1 h2).1
  · rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at hij
    have h1 := hmem p[i] (List.getElem_mem hi)
    have h2 := hmem p[j] (List.getElem_mem hj)
    have hfst : p[i].1 = p[j].1 := hOPT.2.2 _ _ _ h1 (hij ▸ h2)
    have hg1 := hget i hi
    have hg2 := hget j hj
    rw [hfst] at hg1
    exact Fin.ext (iterFwd_eq_some_inj hM hOPT ha₀ ha₀ hg1 hg2).1
  · intro e he
    have : e = e₀ := Option.some.inj (he.symm.trans he₀)
    exact this ▸ he₀_fst.symm ▸ ha₀
  · intro e he
    exact (hlast e he).symm ▸ hbEnd_free

/-- For any two matchings `M` and `OPT` in `G`, `|OPT| ≤ |M| + |augPathStarts G M OPT|`. -/
theorem card_le_card_add_card_augPathStarts [DecidableEq A] [DecidableEq B]
    {G : A × B → Bool} {M OPT : Finset (A × B)}
    (hM : IsMatching G M) (hOPT : IsMatching G OPT) :
    OPT.card ≤ M.card + (augPathStarts G M OPT).card := by
  classical
  let nonAug := (matchedLeft OPT \ matchedLeft M) \ augPathStarts G M OPT
  have hterm : ∀ a₀ ∈ nonAug,
      ∃ aEnd ∈ matchedLeft M \ matchedLeft OPT,
        ∃ k, iterFwd M OPT k a₀ = some aEnd ∧ stepFwd M OPT aEnd = none := by
    intro a₀ ha₀
    have ha₀_diff : a₀ ∈ matchedLeft OPT \ matchedLeft M := (Finset.mem_sdiff.mp ha₀).1
    have ha₀_not : a₀ ∉ augPathStarts G M OPT := (Finset.mem_sdiff.mp ha₀).2
    have ha₀_OPT : a₀ ∈ matchedLeft OPT := (Finset.mem_sdiff.mp ha₀_diff).1
    have ha₀_notM : a₀ ∉ matchedLeft M := (Finset.mem_sdiff.mp ha₀_diff).2
    obtain ⟨k, _, aEnd, hiter, hnone⟩ := iterFwd_terminates hM hOPT ha₀_notM
    have haEnd_notOPT : aEnd ∉ matchedLeft OPT := by
      intro hmem
      obtain ⟨bEnd, hbEnd⟩ := mem_matchedLeft.mp hmem
      have hbEnd_free : bEnd ∉ matchedRight M := by
        intro hbM
        obtain ⟨a', ha'⟩ := mem_matchedRight.mp hbM
        have hsf : stepFwd M OPT aEnd = some a' :=
          (stepFwd_eq_some_iff hM hOPT).mpr ⟨bEnd, hbEnd, ha'⟩
        rw [hnone] at hsf
        simp at hsf
      obtain ⟨p, hp, he⟩ := isSymmDiffAugPath_of_end_free hM hOPT ha₀_notM hiter hbEnd hbEnd_free
      exact ha₀_not (mem_augPathStarts_iff.mpr ⟨ha₀_OPT, ha₀_notM, p, hp, he⟩)
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      have heq : a₀ = aEnd := Option.some.inj hiter
      exact haEnd_notOPT (heq ▸ ha₀_OPT)
    have haEnd_M : aEnd ∈ matchedLeft M := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos)
      cases hp : iterFwd M OPT k' a₀ with
      | none => simp [iterFwd, hp] at hiter
      | some z =>
        simp only [iterFwd, hp, Option.bind_some] at hiter
        obtain ⟨b, _, hab⟩ := (stepFwd_eq_some_iff hM hOPT).mp hiter
        exact mem_matchedLeft.mpr ⟨b, hab⟩
    exact ⟨aEnd, Finset.mem_sdiff.mpr ⟨haEnd_M, haEnd_notOPT⟩, k, hiter, hnone⟩
  have hcard_nonAug : nonAug.card ≤ (matchedLeft M \ matchedLeft OPT).card := by
    let g : A → A := fun a₀ ↦ if h : a₀ ∈ nonAug then (hterm a₀ h).choose else a₀
    have hmaps : Set.MapsTo g (nonAug : Set A)
        ((matchedLeft M \ matchedLeft OPT : Finset A) : Set A) := by
      intro a₀ ha₀
      simp only [Finset.mem_coe] at ha₀ ⊢
      have hg : g a₀ = (hterm a₀ ha₀).choose := by simp [g, ha₀]
      rw [hg]
      exact (hterm a₀ ha₀).choose_spec.1
    have hinj : Set.InjOn g (nonAug : Set A) := by
      intro a₁ ha₁ a₂ ha₂ hEq
      simp only [Finset.mem_coe] at ha₁ ha₂
      have hg₁ : g a₁ = (hterm a₁ ha₁).choose := by simp [g, ha₁]
      have hg₂ : g a₂ = (hterm a₂ ha₂).choose := by simp [g, ha₂]
      rw [hg₁, hg₂] at hEq
      obtain ⟨_, k₁, h1, _⟩ := (hterm a₁ ha₁).choose_spec
      obtain ⟨_, k₂, h2, _⟩ := (hterm a₂ ha₂).choose_spec
      rw [hEq] at h1
      have ha₁_notM : a₁ ∉ matchedLeft M :=
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha₁).1).2
      have ha₂_notM : a₂ ∉ matchedLeft M :=
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha₂).1).2
      exact (iterFwd_eq_some_inj hM hOPT ha₁_notM ha₂_notM h1 h2).2
    exact Finset.card_le_card_of_injOn g hmaps hinj
  have hsub_aug : augPathStarts G M OPT ⊆ matchedLeft OPT \ matchedLeft M := by
    intro a ha
    have h := mem_augPathStarts_iff.mp ha
    exact Finset.mem_sdiff.mpr ⟨h.1, h.2.1⟩
  have hcard_sdiff : (matchedLeft OPT \ matchedLeft M).card =
      nonAug.card + (augPathStarts G M OPT).card :=
    (Finset.card_sdiff_add_card_eq_card hsub_aug).symm
  have h1 : (matchedLeft OPT \ matchedLeft M).card + (matchedLeft OPT ∩ matchedLeft M).card =
      (matchedLeft OPT).card := Finset.card_sdiff_add_card_inter _ _
  have h2 : (matchedLeft M \ matchedLeft OPT).card + (matchedLeft M ∩ matchedLeft OPT).card =
      (matchedLeft M).card := Finset.card_sdiff_add_card_inter _ _
  rw [Finset.inter_comm] at h2
  rw [card_matchedLeft hOPT] at h1
  rw [card_matchedLeft hM] at h2
  omega

/-- Exact symmetric-difference augmenting-path identity (`main.tex:224`): when `OPT` is a maximum
matching in `G`, `|M| + |augPathStarts G M OPT| = |OPT|`. -/
theorem card_matching_add_card_augPathStarts_eq [DecidableEq A] [DecidableEq B]
    {G : A × B → Bool} {M OPT : Finset (A × B)}
    (hM : IsMatching G M) (hOPT : IsMaxMatching G OPT) :
    M.card + (augPathStarts G M OPT).card = OPT.card := by
  have hle₁ := card_le_card_add_card_augPathStarts hM hOPT.1
  have h_all_aug_le : M.card + (augPathStarts G M OPT).card ≤ OPT.card := by
    classical
    let nonAug := (matchedLeft OPT \ matchedLeft M) \ augPathStarts G M OPT
    have hcard_rev : (matchedLeft M \ matchedLeft OPT).card ≤ nonAug.card := by
      have hterm : ∀ b₀ ∈ matchedLeft M \ matchedLeft OPT,
          ∃ a₀ ∈ nonAug, ∃ k, iterFwd OPT M k b₀ = some a₀ ∧ stepFwd OPT M a₀ = none := by
        intro b₀ hb₀
        have hb₀_M : b₀ ∈ matchedLeft M := (Finset.mem_sdiff.mp hb₀).1
        have hb₀_notOPT : b₀ ∉ matchedLeft OPT := (Finset.mem_sdiff.mp hb₀).2
        obtain ⟨k, _, a₀, hiter, hnone⟩ := iterFwd_terminates hOPT.1 hM hb₀_notOPT
        have ha₀_notM : a₀ ∉ matchedLeft M := by
          intro hmem
          obtain ⟨v, hv⟩ := mem_matchedLeft.mp hmem
          have hv_free : v ∉ matchedRight OPT := by
            intro hvOPT
            obtain ⟨a', ha'⟩ := mem_matchedRight.mp hvOPT
            have hsf : stepFwd OPT M a₀ = some a' :=
              (stepFwd_eq_some_iff hOPT.1 hM).mpr ⟨v, hv, ha'⟩
            rw [hnone] at hsf
            simp at hsf
          obtain ⟨p, hp, _⟩ :=
            isSymmDiffAugPath_of_end_free hOPT.1 hM hb₀_notOPT hiter hv hv_free
          exact hOPT.not_isAugmentingPath hp.1
        have hk_pos : 0 < k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          subst hk0
          have heq : b₀ = a₀ := Option.some.inj hiter
          exact ha₀_notM (heq ▸ hb₀_M)
        have ha₀_OPT : a₀ ∈ matchedLeft OPT := by
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos)
          cases hp : iterFwd OPT M k' b₀ with
          | none => simp [iterFwd, hp] at hiter
          | some z =>
            simp only [iterFwd, hp, Option.bind_some] at hiter
            obtain ⟨v, _, hav⟩ := (stepFwd_eq_some_iff hOPT.1 hM).mp hiter
            exact mem_matchedLeft.mpr ⟨v, hav⟩
        have hfwd : iterFwd M OPT k a₀ = some b₀ := by
          have hrev : ∀ n x y, iterFwd OPT M n x = some y → iterFwd M OPT n y = some x := by
            intro n
            induction n with
            | zero =>
              intro x y h
              simp only [iterFwd, Option.some.injEq] at h ⊢
              exact h.symm
            | succ n ih =>
              intro x y h
              cases hp : iterFwd OPT M n x with
              | none => simp [iterFwd, hp] at h
              | some z =>
                simp only [iterFwd, hp, Option.bind_some] at h
                obtain ⟨v, hzv, hyv⟩ := (stepFwd_eq_some_iff hOPT.1 hM).mp h
                have hstep : stepFwd M OPT y = some z :=
                  (stepFwd_eq_some_iff hM hOPT.1).mpr ⟨v, hyv, hzv⟩
                rw [iterFwd_succ_left, hstep, Option.bind_some]
                exact ih x z hp
          exact hrev k b₀ a₀ hiter
        have ha₀_notAug : a₀ ∉ augPathStarts G M OPT := by
          intro haug
          obtain ⟨_, _, p, hp, e₀, he₀, he₀_fst⟩ := mem_augPathStarts_iff.mp haug
          obtain ⟨aEnd, bEnd, hiter_p, hOPT_end, _, hnone_p⟩ :=
            isSymmDiffAugPath_end_stepFwd_none hM hOPT.1 hp he₀
          rw [he₀_fst] at hiter_p
          have hnot_lt : ¬ k < p.length - 1 := by
            intro hlt
            have hsucc : k + 1 < p.length := by omega
            have hsome :=
              (mem_list_getElem_of_isSymmDiffAugPath hM hOPT.1 hp he₀ (k + 1) hsucc).1
            rw [he₀_fst] at hsome
            simp only [iterFwd, hfwd, Option.bind_some] at hsome
            obtain ⟨v, hbv, _⟩ := (stepFwd_eq_some_iff hM hOPT.1).mp hsome
            exact hb₀_notOPT (mem_matchedLeft.mpr ⟨v, hbv⟩)
          have hnot_gt : ¬ p.length - 1 < k := by
            intro hgt
            have hsplit : k = (p.length - 1) + (k - (p.length - 1)) := by omega
            have hpos_d : 0 < k - (p.length - 1) := by omega
            obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos_d)
            rw [hsplit, iterFwd_add, hiter_p, Option.bind_some, hd, iterFwd_succ_left,
              hnone_p] at hfwd
            simp at hfwd
          have hk_eq : k = p.length - 1 := by omega
          subst hk_eq
          have hbEnd : b₀ = aEnd := Option.some.inj (hfwd.symm.trans hiter_p)
          exact hb₀_notOPT (hbEnd ▸ mem_matchedLeft.mpr ⟨bEnd, hOPT_end⟩)
        exact ⟨a₀, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨ha₀_OPT, ha₀_notM⟩, ha₀_notAug⟩,
          k, hiter, hnone⟩
      let g : A → A := fun b₀ ↦
        if h : b₀ ∈ matchedLeft M \ matchedLeft OPT then (hterm b₀ h).choose else b₀
      have hmaps : Set.MapsTo g ((matchedLeft M \ matchedLeft OPT : Finset A) : Set A)
          (nonAug : Set A) := by
        intro b₀ hb₀
        simp only [Finset.mem_coe] at hb₀ ⊢
        have hg : g b₀ = (hterm b₀ hb₀).choose := by
          dsimp only [g]
          rw [dite_eq_left_of_eq_true (eq_true hb₀)]
        rw [hg]
        exact (hterm b₀ hb₀).choose_spec.1
      have hinj : Set.InjOn g ((matchedLeft M \ matchedLeft OPT : Finset A) : Set A) := by
        intro b₁ hb₁ b₂ hb₂ hEq
        simp only [Finset.mem_coe] at hb₁ hb₂
        have hg₁ : g b₁ = (hterm b₁ hb₁).choose := by
          dsimp only [g]
          rw [dite_eq_left_of_eq_true (eq_true hb₁)]
        have hg₂ : g b₂ = (hterm b₂ hb₂).choose := by
          dsimp only [g]
          rw [dite_eq_left_of_eq_true (eq_true hb₂)]
        rw [hg₁, hg₂] at hEq
        obtain ⟨_, k₁, h1, _⟩ := (hterm b₁ hb₁).choose_spec
        obtain ⟨_, k₂, h2, _⟩ := (hterm b₂ hb₂).choose_spec
        rw [hEq] at h1
        have hb₁_notOPT : b₁ ∉ matchedLeft OPT := (Finset.mem_sdiff.mp hb₁).2
        have hb₂_notOPT : b₂ ∉ matchedLeft OPT := (Finset.mem_sdiff.mp hb₂).2
        exact (iterFwd_eq_some_inj hOPT.1 hM hb₁_notOPT hb₂_notOPT h1 h2).2
      exact Finset.card_le_card_of_injOn g hmaps hinj
    have hsub_aug : augPathStarts G M OPT ⊆ matchedLeft OPT \ matchedLeft M := by
      intro a ha
      have h := mem_augPathStarts_iff.mp ha
      exact Finset.mem_sdiff.mpr ⟨h.1, h.2.1⟩
    have hcard_sdiff : (matchedLeft OPT \ matchedLeft M).card =
        nonAug.card + (augPathStarts G M OPT).card :=
      (Finset.card_sdiff_add_card_eq_card hsub_aug).symm
    have h1 : (matchedLeft OPT \ matchedLeft M).card + (matchedLeft OPT ∩ matchedLeft M).card =
        (matchedLeft OPT).card := Finset.card_sdiff_add_card_inter _ _
    have h2 : (matchedLeft M \ matchedLeft OPT).card + (matchedLeft M ∩ matchedLeft OPT).card =
        (matchedLeft M).card := Finset.card_sdiff_add_card_inter _ _
    rw [Finset.inter_comm] at h2
    rw [card_matchedLeft hOPT.1] at h1
    rw [card_matchedLeft hM] at h2
    omega
  omega

end SymmDiffAugPaths

section LemmaAndCorollary

variable {A B : Type*} [Fintype B] [DecidableEq B]
variable {G : A × B → Bool}

private theorem cMin_le_length_pred_of_chain
    {M : Finset (A × B)} {c : B → ℕ}
    (hM_cost : ∀ a b, (a, b) ∈ M → ((c b : WithTop ℕ) ≤ cMin G c a + 1))
    (hB_zero : ∀ b, b ∉ matchedRight M → c b = 0)
    {p : List (A × B)} (hne : p ≠ [])
    (hedge : ∀ e ∈ p, G e = true)
    (hlast : ∀ e ∈ p.getLast?, e.2 ∉ matchedRight M)
    (hchain : p.IsChain fun a b ↦ (b.1, a.2) ∈ M) :
    ∀ e₀ ∈ p.head?, cMin G c e₀.1 ≤ ((p.length - 1 : ℕ) : WithTop ℕ) := by
  induction p with
  | nil => exact absurd rfl hne
  | cons e₀ rest ih =>
    intro e he
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he
    subst he
    cases rest with
    | nil =>
      have hG : G e₀ = true := hedge e₀ List.mem_cons_self
      have hfree : e₀.2 ∉ matchedRight M := hlast e₀ (by simp)
      have hz : c e₀.2 = 0 := hB_zero e₀.2 hfree
      have hle := cMin_le_cost (c := c) hG
      rw [hz] at hle
      simpa using hle
    | cons e₁ tail =>
      have hG₀ : G e₀ = true := hedge e₀ List.mem_cons_self
      have hstep_le : cMin G c e₀.1 ≤ (c e₀.2 : WithTop ℕ) := cMin_le_cost hG₀
      have hM_edge : (e₁.1, e₀.2) ∈ M := (List.isChain_cons_cons.mp hchain).1
      have hcost_le : (c e₀.2 : WithTop ℕ) ≤ cMin G c e₁.1 + 1 := hM_cost e₁.1 e₀.2 hM_edge
      have hrest_le : cMin G c e₁.1 ≤ (((e₁ :: tail).length - 1 : ℕ) : WithTop ℕ) :=
        ih (List.cons_ne_nil _ _)
          (fun e he ↦ hedge e (List.mem_cons_of_mem _ he))
          (fun e he ↦ hlast e (by simpa using he))
          (List.isChain_cons_cons.mp hchain).2
          e₁ (by simp)
      calc cMin G c e₀.1
          ≤ (c e₀.2 : WithTop ℕ) := hstep_le
        _ ≤ cMin G c e₁.1 + 1 := hcost_le
        _ ≤ (((e₁ :: tail).length - 1 : ℕ) : WithTop ℕ) + 1 := add_le_add_left hrest_le 1
        _ = (((e₀ :: e₁ :: tail).length - 1 : ℕ) : WithTop ℕ) := by
            simp [Nat.cast_add]

variable [DecidableEq A] {states : ℕ → ALTState A B}
variable {matchings : ℕ → Finset (A × B)} {R : ℕ}

/-- Augmenting-path length bound for any `M`-augmenting path (`main.tex:186-188`, `main.tex:257`):
if `p` is an `M`-augmenting path of length `2k + 1` (i.e., `p.length = k + 1`) starting at `e₀.1`,
then `c_min(e₀.1) ≤ k`. -/
theorem cMin_le_of_isAugmentingPath
    (hrun : ALTRun G states matchings R) {r : ℕ} (hr : r ≤ R)
    {k : ℕ} {p : List (A × B)} (hp : IsAugmentingPath G (states r).matching p)
    (hlen : p.length = k + 1) {e₀ : A × B} (he₀ : e₀ ∈ p.head?) :
    cMin G (states r).cost e₀.1 ≤ (k : WithTop ℕ) := by
  have h := cMin_le_length_pred_of_chain
    (hrun.cost_le_cMin_add_one r hr)
    (hrun.cost_eq_zero_of_not_mem_matchedRight r hr)
    hp.ne_nil hp.edge hp.last_free hp.chain e₀ he₀
  simpa [hlen] using h

/-- **Lemma 1, Part 1** (`lem:aug-path-length`, `main.tex:186-188`): at the beginning of any round
`r ≤ R`, if `p` is an augmenting path of length `2k + 1` (i.e., `k + 1` `OPT`-edges) in
`M_r ⊕ OPT` starting at `a₀ = e₀.1 ∈ A_OPT`, then `c_min(a₀) ≤ k`. -/
theorem cMin_le_of_isSymmDiffAugPath
    (hrun : ALTRun G states matchings R) {r : ℕ} (hr : r ≤ R)
    {OPT : Finset (A × B)} {k : ℕ} {p : List (A × B)}
    (hp : IsSymmDiffAugPath G (states r).matching OPT p)
    (hlen : p.length = k + 1) {e₀ : A × B} (he₀ : e₀ ∈ p.head?) :
    cMin G (states r).cost e₀.1 ≤ (k : WithTop ℕ) :=
  cMin_le_of_isAugmentingPath hrun hr hp.1 hlen he₀

/-- **Lemma 1, Part 2** (`lem:aug-path-length`, `main.tex:189`), natural-number form: at any round
`r ≤ R`, `(k + 1)` times the number of augmenting paths in `M_r ⊕ OPT` starting at `A_OPT`-vertices
with `c_min(a) ≥ k` is at most `|OPT|`. -/
theorem card_augPathStarts_ge_le
    (hrun : ALTRun G states matchings R) {r : ℕ} (hr : r ≤ R)
    {OPT : Finset (A × B)} (hOPT : IsMatching G OPT) (k : ℕ) :
    (k + 1) * ((augPathStarts G (states r).matching OPT).filter
      fun a ↦ (k : WithTop ℕ) ≤ cMin G (states r).cost a).card ≤ OPT.card := by
  classical
  let M := (states r).matching
  let c := (states r).cost
  have hM : IsMatching G M := hrun.isMatching r hr
  let S := (augPathStarts G M OPT).filter fun a ↦ (k : WithTop ℕ) ≤ cMin G c a
  have hex : ∀ a ∈ S, ∃ p, IsSymmDiffAugPath G M OPT p ∧ ∃ e ∈ p.head?, e.1 = a := by
    intro a ha
    exact (mem_augPathStarts_iff.mp (Finset.mem_filter.mp ha).1).2.2
  let pathOf : A → List (A × B) := fun a ↦ if h : a ∈ S then (hex a h).choose else []
  let leftSet : A → Finset A := fun a ↦ ((pathOf a).map Prod.fst).toFinset
  have hpathOf : ∀ a (ha : a ∈ S), pathOf a = (hex a ha).choose := by
    intro a ha; simp [pathOf, ha]
  have hdisj : Set.PairwiseDisjoint (S : Set A) leftSet := by
    intro a₁ ha₁ a₂ ha₂ hne
    simp only [Finset.mem_coe] at ha₁ ha₂
    simp only [Function.onFun, leftSet, hpathOf a₁ ha₁, hpathOf a₂ ha₂]
    obtain ⟨hp₁, e₁, he₁, he₁_eq⟩ := (hex a₁ ha₁).choose_spec
    obtain ⟨hp₂, e₂, he₂, he₂_eq⟩ := (hex a₂ ha₂).choose_spec
    exact isSymmDiffAugPath_disjoint_left hM hOPT hp₁ hp₂ he₁ he₂
      (by rw [he₁_eq, he₂_eq]; exact hne)
  have hsub : S.biUnion leftSet ⊆ matchedLeft OPT := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hx
    simp only [leftSet, hpathOf a ha, List.mem_toFinset, List.mem_map] at hxa
    obtain ⟨e, he, rfl⟩ := hxa
    have hp := (hex a ha).choose_spec.1
    exact mem_matchedLeft.mpr ⟨e.2, hp.2 e he⟩
  have hcard_each : ∀ a ∈ S, k + 1 ≤ (leftSet a).card := by
    intro a ha
    simp only [leftSet, hpathOf a ha]
    obtain ⟨hp, e₀, he₀, he₀_eq⟩ := (hex a ha).choose_spec
    have hcmin_ge : (k : WithTop ℕ) ≤ cMin G c a := (Finset.mem_filter.mp ha).2
    have hpos : 0 < (hex a ha).choose.length := List.length_pos_of_ne_nil hp.1.ne_nil
    have hcmin_le : cMin G c e₀.1 ≤ (((hex a ha).choose.length - 1 : ℕ) : WithTop ℕ) :=
      cMin_le_of_isSymmDiffAugPath hrun hr hp (by omega) he₀
    rw [he₀_eq] at hcmin_le
    have hkle : k ≤ (hex a ha).choose.length - 1 :=
      Nat.cast_le.mp (le_trans hcmin_ge hcmin_le)
    rw [List.toFinset_card_of_nodup hp.1.nodup_left, List.length_map]
    omega
  calc (k + 1) * S.card
      = ∑ _a ∈ S, (k + 1) := by simp [Nat.mul_comm]
    _ ≤ ∑ a ∈ S, (leftSet a).card := Finset.sum_le_sum hcard_each
    _ = (S.biUnion leftSet).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (matchedLeft OPT).card := Finset.card_le_card hsub
    _ = OPT.card := card_matchedLeft hOPT

/-- **Lemma 1, Part 2** (`lem:aug-path-length`, `main.tex:189`), real form: at any round `r ≤ R`,
`M_r ⊕ OPT` contains at most `(1 / (k + 1)) * |OPT|` augmenting paths starting at `A_OPT`-vertices
`a` with `c_min(a) ≥ k`. -/
theorem card_augPathStarts_ge_le_real
    (hrun : ALTRun G states matchings R) {r : ℕ} (hr : r ≤ R)
    {OPT : Finset (A × B)} (hOPT : IsMatching G OPT) (k : ℕ) :
    (((augPathStarts G (states r).matching OPT).filter
      fun a ↦ (k : WithTop ℕ) ≤ cMin G (states r).cost a).card : ℝ) ≤
      (1 / ((k : ℝ) + 1)) * (OPT.card : ℝ) := by
  have hnat : ((k + 1 : ℕ) : ℝ) * (((augPathStarts G (states r).matching OPT).filter
      fun a ↦ (k : WithTop ℕ) ≤ cMin G (states r).cost a).card : ℝ) ≤ (OPT.card : ℝ) := by
    exact_mod_cast card_augPathStarts_ge_le hrun hr hOPT k
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [one_div_mul_eq_div, le_div_iff₀ hkpos]
  push_cast at hnat
  linarith

/-- **Corollary 2** (`cor:approx`, `main.tex:217-225`): if at round `r ≤ R` the number of
augmenting-path starting vertices `a ∈ augPathStarts G (states r).matching OPT` (`S_r`) with
`c_min(a) < 2 / ε` is at most `(ε / 2) * |OPT|`, then the current matching `(states r).matching`
is a `(1 - ε)`-approximation to `OPT`.

Since `augPathStarts G M OPT ⊆ matchedLeft OPT \ matchedLeft M`, this strictly strengthens the
unmatched-`A_OPT` formulation (`approx_of_card_low_cMin_unmatched_le`). -/
theorem approx_of_card_low_cMin_le
    (hrun : ALTRun G states matchings R) {r : ℕ} (hr : r ≤ R)
    {OPT : Finset (A × B)} (hOPT : IsMaxMatching G OPT)
    {ε : ℝ} (hε : 0 < ε)
    (hlow : (((augPathStarts G (states r).matching OPT).filter
      fun a ↦ cMinReal G (states r).cost a < ((2 / ε : ℝ) : WithTop ℝ)).card : ℝ) ≤
      (ε / 2) * (OPT.card : ℝ)) :
    (1 - ε) * (OPT.card : ℝ) ≤ ((states r).matching.card : ℝ) := by
  classical
  let M := (states r).matching
  let c := (states r).cost
  let A' := augPathStarts G M OPT
  let k := Nat.ceil (2 / ε)
  let Aplus := A'.filter fun a ↦ (k : WithTop ℕ) ≤ cMin G c a
  let Aminus := A'.filter fun a ↦ cMinReal G c a < ((2 / ε : ℝ) : WithTop ℝ)
  have hsub_union : A' ⊆ Aplus ∪ Aminus := by
    intro a ha
    rw [Finset.mem_union]
    by_cases hlt : cMinReal G c a < ((2 / ε : ℝ) : WithTop ℝ)
    · exact Or.inr (Finset.mem_filter.mpr ⟨ha, hlt⟩)
    · refine Or.inl (Finset.mem_filter.mpr ⟨ha, ?_⟩)
      rw [cMinReal_lt_iff_cMin_lt_ceil] at hlt
      exact le_of_not_gt hlt
  have hcard_union : A'.card ≤ Aplus.card + Aminus.card :=
    le_trans (Finset.card_le_card hsub_union) (Finset.card_union_le Aplus Aminus)
  have hAplus_le : (Aplus.card : ℝ) ≤ (ε / 2) * (OPT.card : ℝ) := by
    have h1 := card_augPathStarts_ge_le_real hrun hr hOPT.1 k
    have hk_ge : 2 / ε ≤ (k : ℝ) := Nat.le_ceil (2 / ε)
    have hdenom : 2 / ε ≤ (k : ℝ) + 1 := by linarith
    have hinv : 1 / ((k : ℝ) + 1) ≤ ε / 2 := by
      rw [one_div_le (by positivity) (by positivity)]
      simpa [one_div, inv_div] using hdenom
    have hopt_nonneg : (0 : ℝ) ≤ (OPT.card : ℝ) := Nat.cast_nonneg _
    calc (Aplus.card : ℝ)
        ≤ (1 / ((k : ℝ) + 1)) * (OPT.card : ℝ) := h1
      _ ≤ (ε / 2) * (OPT.card : ℝ) := mul_le_mul_of_nonneg_right hinv hopt_nonneg
  have hAminus_le : (Aminus.card : ℝ) ≤ (ε / 2) * (OPT.card : ℝ) := hlow
  have hA'_le : (A'.card : ℝ) ≤ ε * (OPT.card : ℝ) := by
    have hcast : (A'.card : ℝ) ≤ (Aplus.card : ℝ) + (Aminus.card : ℝ) := by
      exact_mod_cast hcard_union
    linarith
  have heq : (M.card : ℝ) + (A'.card : ℝ) = (OPT.card : ℝ) := by
    exact_mod_cast card_matching_add_card_augPathStarts_eq (hrun.isMatching r hr) hOPT
  linarith

/-- Unmatched-`A_OPT` specialization of Corollary 2 (`main.tex:218`): since
`augPathStarts G M OPT ⊆ matchedLeft OPT \ matchedLeft M`, bounding low-cost vertices in
`matchedLeft OPT \ matchedLeft (states r).matching` by `(ε / 2) * |OPT|` implies the same
`(1 - ε)`-approximation guarantee. -/
theorem approx_of_card_low_cMin_unmatched_le
    (hrun : ALTRun G states matchings R) {r : ℕ} (hr : r ≤ R)
    {OPT : Finset (A × B)} (hOPT : IsMaxMatching G OPT)
    {ε : ℝ} (hε : 0 < ε)
    (hlow : (((matchedLeft OPT \ matchedLeft (states r).matching).filter
      fun a ↦ cMinReal G (states r).cost a < ((2 / ε : ℝ) : WithTop ℝ)).card : ℝ) ≤
      (ε / 2) * (OPT.card : ℝ)) :
    (1 - ε) * (OPT.card : ℝ) ≤ ((states r).matching.card : ℝ) := by
  refine approx_of_card_low_cMin_le hrun hr hOPT hε (le_trans (Nat.cast_le.mpr ?_) hlow)
  refine Finset.card_le_card fun a ha ↦ ?_
  obtain ⟨ha', hlt⟩ := Finset.mem_filter.mp ha
  have hmem := mem_augPathStarts_iff.mp ha'
  exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hmem.1, hmem.2.1⟩, hlt⟩

end LemmaAndCorollary

section MainTheorem

variable {A B : Type*} [Fintype B] [DecidableEq A] [DecidableEq B]
variable {G : A × B → Bool} {states : ℕ → ALTState A B}
variable {matchings : ℕ → Finset (A × B)} {R : ℕ}

/-- General progress theorem: any execution of the simplified ALT algorithm of length `R` with
`12 / ε^2 ≤ R` (or `1 ≤ ε`) outputs a `(1 - ε)`-approximation to `OPT`.

The proof partitions, in each round `r < R`, the low-cost unmatched `A_OPT`-vertices
`U_r = { a ∈ A_OPT \ A(M_r) : c_min(a) < 2 / ε }` directly into those matched in `N_r` (whose
matched `B`-partners lie in `B(M_R)` and have `c^r(b) = c_min^r(a) < ⌈2 / ε⌉`) and those left
unmatched (whose `c_min(a)` increases by `1` by Property **P3**). -/
theorem alt_approx_of_rounds_ge
    (hrun : ALTRun G states matchings R)
    {OPT : Finset (A × B)} (hOPT : IsMaxMatching G OPT)
    {ε : ℝ} (hε : 0 < ε) (hR : 1 ≤ ε ∨ 12 / ε ^ 2 ≤ (R : ℝ)) :
    IsMatching G (states R).matching ∧
      (1 - ε) * (OPT.card : ℝ) ≤ ((states R).matching.card : ℝ) := by
  classical
  refine ⟨hrun.isMatching R (le_refl R), ?_⟩
  by_cases hε1 : 1 ≤ ε
  · have hnonpos : (1 - ε) * (OPT.card : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    exact le_trans hnonpos (Nat.cast_nonneg _)
  have hεlt : ε < 1 := lt_of_not_ge hε1
  have hR_bound : 12 / ε ^ 2 ≤ (R : ℝ) := hR.resolve_left hε1
  by_contra hnot
  have hlt_out : ((states R).matching.card : ℝ) < (1 - ε) * (OPT.card : ℝ) := lt_of_not_ge hnot
  have hOPT_pos : 0 < OPT.card := by
    by_contra h0
    have hOPT0 : OPT.card = 0 := by omega
    rw [hOPT0] at hlt_out
    simp only [Nat.cast_zero, mul_zero] at hlt_out
    have hnonneg : (0 : ℝ) ≤ ((states R).matching.card : ℝ) := Nat.cast_nonneg _
    linarith
  let K : ℕ := Nat.ceil (2 / ε)
  let U : ℕ → Finset A := fun r ↦
    (matchedLeft OPT \ matchedLeft (states r).matching).filter
      fun a ↦ cMin G (states r).cost a < (K : WithTop ℕ)
  -- Step 1: Lower bound `|U r| > (ε / 2) * |OPT|` in every round `r < R` via Corollary 2.
  have hU_gt : ∀ r < R, (ε / 2) * (OPT.card : ℝ) < ((U r).card : ℝ) := by
    intro r hr
    by_contra hle
    push Not at hle
    have hlow : (((matchedLeft OPT \ matchedLeft (states r).matching).filter
        fun a ↦ cMinReal G (states r).cost a < ((2 / ε : ℝ) : WithTop ℝ)).card : ℝ) ≤
        (ε / 2) * (OPT.card : ℝ) := by
      have heq_set :
          ((matchedLeft OPT \ matchedLeft (states r).matching).filter
            fun a ↦ cMinReal G (states r).cost a < ((2 / ε : ℝ) : WithTop ℝ)) = U r := by
        ext a
        simp only [U, Finset.mem_filter, cMinReal_lt_iff_cMin_lt_ceil, K]
      simpa only [heq_set] using hle
    have happrox := approx_of_card_low_cMin_unmatched_le hrun (Nat.le_of_lt hr) hOPT hε hlow
    have hmono : ((states r).matching.card : ℝ) ≤ ((states R).matching.card : ℝ) :=
      Nat.cast_le.mpr (hrun.card_matching_mono (Nat.le_of_lt hr) (le_refl R))
    linarith
  -- Step 2: Partition `U r` into vertices matched in `matchings r` and vertices left unmatched.
  let U1 : ℕ → Finset A := fun r ↦ (U r).filter fun a ↦ a ∈ matchedLeft (matchings r)
  let U2 : ℕ → Finset A := fun r ↦ (U r).filter fun a ↦ a ∉ matchedLeft (matchings r)
  have hU_split : ∀ r, (U r).card = (U1 r).card + (U2 r).card := by
    intro r
    exact (Finset.card_filter_add_card_filter_not
      (s := U r) (p := fun a ↦ a ∈ matchedLeft (matchings r))).symm
  -- Step 3: Bound `∑ r < R, (U1 r).card ≤ K * OPT.card` by charging `B(M_R)`.
  let Bstep : ℕ → Finset B := fun r ↦
    (matchedRight (states R).matching).filter
      fun b ↦ b ∈ matchedRight (matchings r) ∧ (states r).cost b < K
  have hU1_le_Bstep : ∀ r < R, (U1 r).card ≤ (Bstep r).card := by
    intro r hr
    have hstep := hrun.step r hr
    have hN : IsMatching G (matchings r) := isMatching_of_demandGraph hstep.isMaximal.1
    let E1 := (matchings r).filter fun e ↦ e.1 ∈ U1 r
    have hfst_img : E1.image Prod.fst = U1 r := by
      ext a
      simp only [Finset.mem_image, E1, Finset.mem_filter, Prod.exists]
      constructor
      · rintro ⟨a', b, ⟨_, ha'⟩, rfl⟩
        exact ha'
      · intro ha
        have haN : a ∈ matchedLeft (matchings r) := (Finset.mem_filter.mp ha).2
        obtain ⟨b, hab⟩ := mem_matchedLeft.mp haN
        exact ⟨a, b, ⟨hab, ha⟩, rfl⟩
    have hfst_inj : Set.InjOn Prod.fst (E1 : Set (A × B)) := by
      intro e₁ he₁ e₂ he₂ heq
      simp only [Finset.mem_coe, E1, Finset.mem_filter] at he₁ he₂
      exact Prod.ext heq (hN.2.1 e₁.1 e₁.2 e₂.2 he₁.1 (heq ▸ he₂.1))
    have hsnd_sub : E1.image Prod.snd ⊆ Bstep r := by
      intro b hb
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨heN, heU1⟩ := Finset.mem_filter.mp he
      have heU : e.1 ∈ U r := (Finset.mem_filter.mp heU1).1
      have hcmin_lt : cMin G (states r).cost e.1 < (K : WithTop ℕ) :=
        (Finset.mem_filter.mp heU).2
      have hdem := demandGraph_eq_true_iff.mp (hstep.isMaximal.1.1 e heN)
      have hbN : e.2 ∈ matchedRight (matchings r) := mem_matchedRight.mpr ⟨e.1, heN⟩
      have hbR : e.2 ∈ matchedRight (states R).matching :=
        hrun.matchedRight_mono (Nat.succ_le_of_lt hr) (le_refl R)
          (hrun.matchedRight_step_matching_subset hr hbN)
      have hcb_lt : (states r).cost e.2 < K := by
        have hlt : ((states r).cost e.2 : WithTop ℕ) < (K : WithTop ℕ) :=
          hdem.2.2.symm ▸ hcmin_lt
        exact Nat.cast_lt.mp hlt
      exact Finset.mem_filter.mpr ⟨hbR, hbN, hcb_lt⟩
    have hsnd_inj : Set.InjOn Prod.snd (E1 : Set (A × B)) := by
      intro e₁ he₁ e₂ he₂ heq
      simp only [Finset.mem_coe, E1, Finset.mem_filter] at he₁ he₂
      exact Prod.ext (hN.2.2 e₁.1 e₂.1 e₁.2 he₁.1 (heq ▸ he₂.1)) heq
    calc (U1 r).card
        = (E1.image Prod.fst).card := by rw [hfst_img]
      _ = E1.card := Finset.card_image_of_injOn hfst_inj
      _ = (E1.image Prod.snd).card := (Finset.card_image_of_injOn hsnd_inj).symm
      _ ≤ (Bstep r).card := Finset.card_le_card hsnd_sub
  have hsum_U1 : ∑ r ∈ Finset.range R, (U1 r).card ≤ K * OPT.card := by
    have h1 : ∑ r ∈ Finset.range R, (U1 r).card ≤ ∑ r ∈ Finset.range R, (Bstep r).card :=
      Finset.sum_le_sum fun r hr ↦ hU1_le_Bstep r (Finset.mem_range.mp hr)
    have hswap : ∑ r ∈ Finset.range R, (Bstep r).card =
        ∑ b ∈ matchedRight (states R).matching,
          ((Finset.range R).filter
            fun r ↦ b ∈ matchedRight (matchings r) ∧ (states r).cost b < K).card := by
      simp_rw [Bstep, Finset.card_filter]
      exact Finset.sum_comm
    have hperB : ∀ b ∈ matchedRight (states R).matching,
        ((Finset.range R).filter
          fun r ↦ b ∈ matchedRight (matchings r) ∧ (states r).cost b < K).card ≤ K := by
      intro b _
      let Sb := (Finset.range R).filter
        fun r ↦ b ∈ matchedRight (matchings r) ∧ (states r).cost b < K
      have hmaps : Set.MapsTo (fun r ↦ (states r).cost b) (Sb : Set ℕ)
          ((Finset.range K : Finset ℕ) : Set ℕ) := by
        intro r hr
        simp only [Finset.mem_coe, Sb, Finset.mem_filter, Finset.mem_range] at hr ⊢
        exact hr.2.2
      have hinj : Set.InjOn (fun r ↦ (states r).cost b) (Sb : Set ℕ) := by
        intro r₁ hr₁ r₂ hr₂ heq
        simp only [Finset.mem_coe, Sb, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
        dsimp only at heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hinc : (states (r₁ + 1)).cost b = (states r₁).cost b + 1 := by
            rw [(hrun.step r₁ hr₁.1).cost_eq, updateCost_of_mem hr₁.2.1]
          have hmono := hrun.cost_mono (Nat.add_one_le_iff.mpr hlt) (Nat.le_of_lt hr₂.1) b
          omega
        · have hinc : (states (r₂ + 1)).cost b = (states r₂).cost b + 1 := by
            rw [(hrun.step r₂ hr₂.1).cost_eq, updateCost_of_mem hr₂.2.1]
          have hmono := hrun.cost_mono (Nat.add_one_le_iff.mpr hgt) (Nat.le_of_lt hr₁.1) b
          omega
      simpa only [Finset.card_range] using Finset.card_le_card_of_injOn _ hmaps hinj
    have hMR_le : (matchedRight (states R).matching).card ≤ OPT.card := by
      rw [card_matchedRight (hrun.isMatching R (le_refl R))]
      exact hOPT.2 _ (hrun.isMatching R (le_refl R))
    calc ∑ r ∈ Finset.range R, (U1 r).card
        ≤ ∑ r ∈ Finset.range R, (Bstep r).card := h1
      _ = ∑ b ∈ matchedRight (states R).matching,
            ((Finset.range R).filter
              fun r ↦ b ∈ matchedRight (matchings r) ∧ (states r).cost b < K).card := hswap
      _ ≤ ∑ _b ∈ matchedRight (states R).matching, K := Finset.sum_le_sum hperB
      _ = (matchedRight (states R).matching).card * K := by simp
      _ ≤ OPT.card * K := Nat.mul_le_mul_right K hMR_le
      _ = K * OPT.card := Nat.mul_comm _ _
  -- Step 4: Bound `∑ r < R, (U2 r).card ≤ K * OPT.card` by charging `A_OPT` via Property P3.
  have hsum_U2 : ∑ r ∈ Finset.range R, (U2 r).card ≤ K * OPT.card := by
    have hswap : ∑ r ∈ Finset.range R, (U2 r).card =
        ∑ a ∈ matchedLeft OPT, ((Finset.range R).filter fun r ↦ a ∈ U2 r).card := by
      have hcard_eq : ∀ r, (U2 r).card =
          ((matchedLeft OPT).filter fun a ↦ a ∈ U2 r).card := by
        intro r
        congr 1
        ext a
        constructor
        · intro ha
          exact Finset.mem_filter.mpr
            ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1, ha⟩
        · intro ha
          exact (Finset.mem_filter.mp ha).2
      simp_rw [hcard_eq, Finset.card_filter]
      exact Finset.sum_comm
    have hperA : ∀ a ∈ matchedLeft OPT,
        ((Finset.range R).filter fun r ↦ a ∈ U2 r).card ≤ K := by
      intro a haOPT
      obtain ⟨bOPT, hbOPT⟩ := mem_matchedLeft.mp haOPT
      have hne : ∃ b, G (a, b) = true := ⟨bOPT, hOPT.1.1 (a, bOPT) hbOPT⟩
      let Ta := (Finset.range R).filter fun r ↦ a ∈ U2 r
      let val : ℕ → ℕ := fun r ↦ (cMin G (states r).cost a).untopD K
      have hval_eq : ∀ r, cMin G (states r).cost a = (val r : WithTop ℕ) := by
        intro r
        obtain ⟨b₀, _, hcb₀⟩ := exists_adj_cost_eq_cMin (c := (states r).cost) hne
        have : val r = (states r).cost b₀ := by
          dsimp only [val]
          rw [← hcb₀]
          rfl
        rw [this, hcb₀]
      have hmaps : Set.MapsTo val (Ta : Set ℕ) ((Finset.range K : Finset ℕ) : Set ℕ) := by
        intro r hr
        simp only [Finset.mem_coe, Ta, Finset.mem_filter, Finset.mem_range] at hr ⊢
        have hcmin_lt : cMin G (states r).cost a < (K : WithTop ℕ) :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hr.2).1).2
        rw [hval_eq r] at hcmin_lt
        exact Nat.cast_lt.mp hcmin_lt
      have hinj : Set.InjOn val (Ta : Set ℕ) := by
        intro r₁ hr₁ r₂ hr₂ heq
        simp only [Finset.mem_coe, Ta, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
        by_contra hne_r
        have hstep_inc : ∀ r < R, a ∈ U2 r → val (r + 1) = val r + 1 := by
          intro r hr haU2
          have haU : a ∈ U r := (Finset.mem_filter.mp haU2).1
          have haNotN : a ∉ matchedLeft (matchings r) := (Finset.mem_filter.mp haU2).2
          have haBefore : a ∉ matchedLeft (states r).matching :=
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp haU).1).2
          have haAfter : a ∉ matchedLeft (states (r + 1)).matching := by
            rw [(hrun.step r hr).matching_eq,
              mem_matchedLeft_updateMatching_iff_of_not_mem haBefore]
            exact haNotN
          have hp3 := hrun.cMin_succ_of_unmatched hr haBefore haAfter hne
          rw [hval_eq (r + 1), hval_eq r] at hp3
          have hp3' : (val (r + 1) : WithTop ℕ) = ((val r + 1 : ℕ) : WithTop ℕ) := by
            simpa [Nat.cast_add] using hp3
          exact Nat.cast_injective hp3'
        rcases lt_or_gt_of_ne hne_r with hlt | hgt
        · have hinc := hstep_inc r₁ hr₁.1 hr₁.2
          have hmono_wt := hrun.cMin_mono (Nat.add_one_le_iff.mpr hlt) (Nat.le_of_lt hr₂.1) a
          rw [hval_eq (r₁ + 1), hval_eq r₂] at hmono_wt
          have hmono : val (r₁ + 1) ≤ val r₂ := Nat.cast_le.mp hmono_wt
          omega
        · have hinc := hstep_inc r₂ hr₂.1 hr₂.2
          have hmono_wt := hrun.cMin_mono (Nat.add_one_le_iff.mpr hgt) (Nat.le_of_lt hr₁.1) a
          rw [hval_eq (r₂ + 1), hval_eq r₁] at hmono_wt
          have hmono : val (r₂ + 1) ≤ val r₁ := Nat.cast_le.mp hmono_wt
          omega
      simpa only [Finset.card_range] using Finset.card_le_card_of_injOn val hmaps hinj
    calc ∑ r ∈ Finset.range R, (U2 r).card
        = ∑ a ∈ matchedLeft OPT, ((Finset.range R).filter fun r ↦ a ∈ U2 r).card := hswap
      _ ≤ ∑ _a ∈ matchedLeft OPT, K := Finset.sum_le_sum hperA
      _ = (matchedLeft OPT).card * K := by simp
      _ = K * OPT.card := by rw [card_matchedLeft hOPT.1, Nat.mul_comm]
  -- Step 5: Combine lower and upper bounds on `∑ r < R, |U r|` to obtain a contradiction.
  have hsum_upper : (∑ r ∈ Finset.range R, ((U r).card : ℝ)) ≤ 2 * (K : ℝ) * (OPT.card : ℝ) := by
    have hnat : ∑ r ∈ Finset.range R, (U r).card ≤ 2 * K * OPT.card := by
      calc ∑ r ∈ Finset.range R, (U r).card
          = ∑ r ∈ Finset.range R, ((U1 r).card + (U2 r).card) :=
              Finset.sum_congr rfl fun r _ ↦ hU_split r
        _ = (∑ r ∈ Finset.range R, (U1 r).card) + ∑ r ∈ Finset.range R, (U2 r).card :=
              Finset.sum_add_distrib
        _ ≤ K * OPT.card + K * OPT.card := Nat.add_le_add hsum_U1 hsum_U2
        _ = 2 * K * OPT.card := by ring
    have hcast : ((∑ r ∈ Finset.range R, (U r).card : ℕ) : ℝ) ≤ ((2 * K * OPT.card : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at hcast
    exact hcast
  have hR_pos : 0 < R := by
    have hpos : (0 : ℝ) < 12 / ε ^ 2 := by positivity
    have : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le hpos hR_bound
    exact Nat.cast_pos.mp this
  have hsum_lower : (R : ℝ) * ((ε / 2) * (OPT.card : ℝ)) <
      ∑ r ∈ Finset.range R, ((U r).card : ℝ) := by
    have hstrict := Finset.sum_lt_sum_of_nonempty
      (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hR_pos))
      (fun r hr ↦ hU_gt r (Finset.mem_range.mp hr))
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hstrict
  have hK_lt : (K : ℝ) < 3 / ε := by
    have hceil_lt : (K : ℝ) < 2 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1_lt : (1 : ℝ) < 1 / ε := (one_lt_div hε).mpr hεlt
    linarith [show 2 / ε + 1 / ε = 3 / ε by ring]
  have hOPT_pos_real : (0 : ℝ) < (OPT.card : ℝ) := Nat.cast_pos.mpr hOPT_pos
  have hcomb : (R : ℝ) * (ε / 2) < 2 * (K : ℝ) := by
    have h1 : (R : ℝ) * ((ε / 2) * (OPT.card : ℝ)) < 2 * (K : ℝ) * (OPT.card : ℝ) :=
      lt_of_lt_of_le hsum_lower hsum_upper
    nlinarith
  have hR_lt : (R : ℝ) < 12 / ε ^ 2 := by
    have h2 : (R : ℝ) * (ε / 2) < 6 / ε := by
      linarith [show 2 * (3 / ε) = 6 / ε by ring]
    have hε2_pos : (0 : ℝ) < ε ^ 2 := by positivity
    rw [lt_div_iff₀ hε2_pos]
    have hmul : (R : ℝ) * (ε / 2) * (2 * ε) < (6 / ε) * (2 * ε) :=
      mul_lt_mul_of_pos_right h2 (by positivity)
    have hlhs : (R : ℝ) * (ε / 2) * (2 * ε) = (R : ℝ) * ε ^ 2 := by ring
    have hrhs : (6 / ε) * (2 * ε) = 12 := by field_simp; ring
    linarith
  linarith

/-- **Theorem 3** (`main.tex:228-252`): Our simplified version of the ALT algorithm (Algorithm 1)
executed for `R ≥ 49 / ε^2` rounds outputs a `(1 - ε)`-approximation to a maximum matching on
any finite bipartite graph. -/
theorem alt_approx_theorem
    (hrun : ALTRun G states matchings R)
    {OPT : Finset (A × B)} (hOPT : IsMaxMatching G OPT)
    {ε : ℝ} (hε : 0 < ε) (hR : 49 / ε ^ 2 ≤ (R : ℝ)) :
    IsMatching G (states R).matching ∧
      (1 - ε) * (OPT.card : ℝ) ≤ ((states R).matching.card : ℝ) := by
  refine alt_approx_of_rounds_ge hrun hOPT hε (Or.inr ?_)
  have hpos : (0 : ℝ) < 1 / ε ^ 2 := by positivity
  linarith [show 12 / ε ^ 2 = 12 * (1 / ε ^ 2) by ring,
    show 49 / ε ^ 2 = 49 * (1 / ε ^ 2) by ring]

/-- **Theorem 3** (`main.tex:228-252`), ceiling specialization `R = ⌈49 / ε^2⌉`. -/
theorem alt_approx_theorem_ceil
    {ε : ℝ} (hε : 0 < ε)
    (hrun : ALTRun G states matchings (Nat.ceil (49 / ε ^ 2)))
    {OPT : Finset (A × B)} (hOPT : IsMaxMatching G OPT) :
    IsMatching G (states (Nat.ceil (49 / ε ^ 2))).matching ∧
      (1 - ε) * (OPT.card : ℝ) ≤ ((states (Nat.ceil (49 / ε ^ 2))).matching.card : ℝ) :=
  alt_approx_theorem hrun hOPT hε (Nat.le_ceil _)

/-- **Theorem 3** (`main.tex:228-252`), floor specialization `R = ⌊49 / ε^2⌋`. -/
theorem alt_approx_theorem_floor
    {ε : ℝ} (hε : 0 < ε)
    (hrun : ALTRun G states matchings (Nat.floor (49 / ε ^ 2)))
    {OPT : Finset (A × B)} (hOPT : IsMaxMatching G OPT) :
    IsMatching G (states (Nat.floor (49 / ε ^ 2))).matching ∧
      (1 - ε) * (OPT.card : ℝ) ≤ ((states (Nat.floor (49 / ε ^ 2))).matching.card : ℝ) := by
  refine alt_approx_of_rounds_ge hrun hOPT hε ?_
  by_cases hε1 : 1 ≤ ε
  · exact Or.inl hε1
  · right
    have hεlt : ε < 1 := lt_of_not_ge hε1
    have hfl : 49 / ε ^ 2 - 1 < (Nat.floor (49 / ε ^ 2) : ℝ) := by
      have h := Nat.lt_floor_add_one (49 / ε ^ 2)
      linarith
    have hε2_lt : ε ^ 2 < 1 := by nlinarith
    have h1_lt : (1 : ℝ) < 1 / ε ^ 2 := (one_lt_div (by positivity)).mpr hε2_lt
    linarith [show 49 / ε ^ 2 - 12 / ε ^ 2 = 37 * (1 / ε ^ 2) by ring]

end MainTheorem

section Witnesses

/-- Counterexample witness for the unrestricted v1 intermediate progress claims (`main.tex:237` in
the staged v1 draft of `arXiv:2607.07439`): on the complete bipartite graph `K_{2,1}` with
`ε = 1 / 2`, `|OPT| = 1`, and `R = 196 = 49 / ε^2`, there is a valid execution of Algorithm 1 in
which:
1. every single round `r < 196` computes a matching `N_r` of size `1 ≥ (ε / 3) * |OPT|`, so the
   count `X = 196` of such rounds exceeds `36 / ε^2 = 144`;
2. at round `r = 13`, the set `S = {0}` of unmatched saturated `A_OPT`-vertices has size `1 >
   (ε / 6) * |OPT| = 1 / 12`.

This illustrates why the revised analysis restricts to augmenting-path starts `S_r = augPathStarts`
and `\hat{N}_r` rather than all of `N_r` and `A_OPT \ A(M_r)`; Theorem 3 itself remains
unconditionally true (proved in `alt_approx_theorem` via `alt_approx_of_rounds_ge`). -/
theorem counterexample_k21_large_matching_rounds :
    let G : Fin 2 × Fin 1 → Bool := fun _ ↦ true
    let OPT : Finset (Fin 2 × Fin 1) := {(0, 0)}
    let ε : ℝ := 1 / 2
    let R : ℕ := 196
    IsMaxMatching G OPT ∧ 0 < ε ∧ (49 / ε ^ 2 : ℝ) = (R : ℝ) ∧
      ∃ (states : ℕ → ALTState (Fin 2) (Fin 1)) (matchings : ℕ → Finset (Fin 2 × Fin 1)),
        ALTRun G states matchings R ∧
        (36 / ε ^ 2 : ℝ) < (((Finset.range R).filter
          fun r ↦ (ε / 3) * (OPT.card : ℝ) ≤ ((matchings r).card : ℝ)).card : ℝ) ∧
        ∃ S : Finset (Fin 2),
          S ⊆ matchedLeft OPT \ matchedLeft (states 13).matching ∧
          (∀ a ∈ S, IsSaturated G ε (states 13).cost a) ∧
          (ε / 6) * (OPT.card : ℝ) < (S.card : ℝ) := by
  intro G OPT ε R
  have hOPT : IsMaxMatching G OPT := by
    refine ⟨⟨by simp [G, OPT], ?_, ?_⟩, ?_⟩
    · intro _ v₁ v₂ _ _
      exact Subsingleton.elim v₁ v₂
    · intro u₁ u₂ _ h₁ h₂
      simp only [OPT, Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
      exact h₁.1.trans h₂.1.symm
    · intro M hM
      calc M.card
          ≤ Fintype.card (Fin 1) := hM.card_le_card_right
        _ = OPT.card := by simp [OPT]
  refine ⟨hOPT, by norm_num [ε], by norm_num [ε, R], ?_⟩
  let states : ℕ → ALTState (Fin 2) (Fin 1) := fun r ↦
    if r = 0 then initState (Fin 2) (Fin 1)
    else if r % 2 = 1 then ⟨{(1, 0)}, fun _ ↦ r⟩
    else ⟨{(0, 0)}, fun _ ↦ r⟩
  let matchings : ℕ → Finset (Fin 2 × Fin 1) := fun r ↦
    if r % 2 = 0 then {(1, 0)} else {(0, 0)}
  have hrun : ALTRun G states matchings R := by
    refine ⟨by simp [states], ?_⟩
    intro r _
    have hcMin_eq : ∀ c : Fin 1 → ℕ, ∀ a : Fin 2, cMin G c a = (c 0 : WithTop ℕ) := by
      intro c a
      rw [cMin_eq_coe_iff]
      exact ⟨⟨0, rfl, rfl⟩, fun b _ ↦ by rw [Subsingleton.elim b 0]⟩
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
      · intro e he
        have he' : e = (1, 0) := by simpa [matchings] using he
        subst he'
        simp [demandGraph_eq_true_iff, states, G, hcMin_eq]
      · intro _ v₁ v₂ _ _; exact Subsingleton.elim v₁ v₂
      · intro u₁ u₂ v h₁ h₂
        have h1' : u₁ = 1 := (by simpa [matchings] using h₁ : u₁ = 1 ∧ v = 0).1
        have h2' : u₂ = 1 := (by simpa [matchings] using h₂ : u₂ = 1 ∧ v = 0).1
        exact h1'.trans h2'.symm
      · intro _ b _
        refine Or.inr ⟨1, ?_⟩
        rw [Subsingleton.elim b 0]
        simp [matchings]
      · ext ⟨a, b⟩
        simp [states, matchings, mem_updateMatching]
      · funext b
        rw [Subsingleton.elim b 0]
        have h0 : (0 : Fin 1) ∈ matchedRight (matchings 0) :=
          mem_matchedRight.mpr ⟨1, by simp [matchings]⟩
        rw [updateCost_of_mem h0]
        simp [states]
    · by_cases hpar : r % 2 = 0
      · have hnext : (r + 1) % 2 = 1 := by omega
        have h0 : (0 : Fin 1) ∈ matchedRight (matchings r) :=
          mem_matchedRight.mpr ⟨1, by simp [matchings, hpar]⟩
        refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
        · intro e he
          have he' : e = (1, 0) := by simpa [matchings, hpar] using he
          subst he'
          simp [demandGraph_eq_true_iff, states, hr0, hpar, G, hcMin_eq, mem_matchedLeft]
        · intro _ v₁ v₂ _ _; exact Subsingleton.elim v₁ v₂
        · intro u₁ u₂ v h₁ h₂
          have h1' : u₁ = 1 := (by simpa [matchings, hpar] using h₁ : u₁ = 1 ∧ v = 0).1
          have h2' : u₂ = 1 := (by simpa [matchings, hpar] using h₂ : u₂ = 1 ∧ v = 0).1
          exact h1'.trans h2'.symm
        · intro _ b _
          refine Or.inr ⟨1, ?_⟩
          rw [Subsingleton.elim b 0]
          simp [matchings, hpar]
        · ext ⟨a, b⟩
          rw [mem_updateMatching]
          have hb : b = 0 := Subsingleton.elim b 0
          subst hb
          simp [states, matchings, hr0, hpar, hnext]
        · funext b
          rw [Subsingleton.elim b 0, updateCost_of_mem h0]
          simp [states, hr0, hpar, hnext]
      · have hpar1 : r % 2 = 1 := by omega
        have hnext : (r + 1) % 2 = 0 := by omega
        have h0 : (0 : Fin 1) ∈ matchedRight (matchings r) :=
          mem_matchedRight.mpr ⟨0, by simp [matchings, hpar]⟩
        refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
        · intro e he
          have he' : e = (0, 0) := by simpa [matchings, hpar] using he
          subst he'
          simp [demandGraph_eq_true_iff, states, hr0, hpar1, G, hcMin_eq, mem_matchedLeft]
        · intro _ v₁ v₂ _ _; exact Subsingleton.elim v₁ v₂
        · intro u₁ u₂ v h₁ h₂
          have h1' : u₁ = 0 := (by simpa [matchings, hpar] using h₁ : u₁ = 0 ∧ v = 0).1
          have h2' : u₂ = 0 := (by simpa [matchings, hpar] using h₂ : u₂ = 0 ∧ v = 0).1
          exact h1'.trans h2'.symm
        · intro _ b _
          refine Or.inr ⟨0, ?_⟩
          rw [Subsingleton.elim b 0]
          simp [matchings, hpar]
        · ext ⟨a, b⟩
          rw [mem_updateMatching]
          have hb : b = 0 := Subsingleton.elim b 0
          subst hb
          simp [states, matchings, hr0, hpar1, hnext]
        · funext b
          rw [Subsingleton.elim b 0, updateCost_of_mem h0]
          simp [states, hr0, hpar1, hnext]
  refine ⟨states, matchings, hrun, ?_, {0}, ?_, ?_, ?_⟩
  · have hfilt : ((Finset.range R).filter
        fun r ↦ (ε / 3) * (OPT.card : ℝ) ≤ ((matchings r).card : ℝ)) = Finset.range R := by
      rw [Finset.filter_eq_self]
      intro r _
      have hcard : (matchings r).card = 1 := by
        unfold matchings
        split_ifs <;> simp
      rw [hcard]
      norm_num [ε, OPT]
    rw [hfilt, Finset.card_range]
    norm_num [ε, R]
  · intro a ha
    have ha0 : a = 0 := Finset.mem_singleton.mp ha
    subst ha0
    rw [Finset.mem_sdiff]
    refine ⟨mem_matchedLeft.mpr ⟨0, by simp [OPT]⟩, ?_⟩
    simp [states, mem_matchedLeft]
  · intro a ha
    have ha0 : a = 0 := Finset.mem_singleton.mp ha
    subst ha0
    rw [isSaturated_iff, le_cMinReal_iff]
    intro b _
    simp only [states]
    norm_num [ε]
  · norm_num [ε, OPT]

/-- Joint non-vacuity witness on a non-degenerate `4`-vertex bipartite path `P_4` (`A = Fin 2`,
`B = Fin 2`, `|OPT| = 2`, `ε = 1 / 2`) verifying that the hypotheses of Lemma 1, Corollary 2, and
Theorem 3 are jointly inhabited. -/
theorem analysis_nonvacuity_witness :
    let G : Fin 2 × Fin 2 → Bool := fun e ↦ decide (e.2.1 = e.1.1 ∨ e.2.1 = e.1.1 + 1)
    let OPT : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
    let ε : ℝ := 1 / 2
    let R : ℕ := 196
    IsMaxMatching G OPT ∧ OPT.card = 2 ∧ 0 < ε ∧ 49 / ε ^ 2 ≤ (R : ℝ) ∧
      ∃ (states : ℕ → ALTState (Fin 2) (Fin 2)) (matchings : ℕ → Finset (Fin 2 × Fin 2)),
        ALTRun G states matchings R ∧
        (1 - ε) * (OPT.card : ℝ) ≤ ((states R).matching.card : ℝ) := by
  intro G OPT ε R
  have hOPT : IsMaxMatching G OPT := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro e he
      simp only [OPT, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> decide
    · intro u v₁ v₂ h₁ h₂
      simp only [OPT, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp at h ⊢
    · intro u₁ u₂ v h₁ h₂
      simp only [OPT, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h ⊢
    · intro M hM
      calc M.card
          ≤ Fintype.card (Fin 2) := hM.card_le_card_left
        _ = OPT.card := by decide
  obtain ⟨states, matchings, hrun⟩ := exists_altRun G R
  refine ⟨hOPT, by decide, by norm_num [ε], by norm_num [ε, R],
    states, matchings, hrun, (alt_approx_theorem hrun hOPT (by norm_num [ε])
      (by norm_num [ε, R])).2⟩

end Witnesses

attribute [nolint defsWithUnderscore] IsSymmDiffAugPath augPathStarts

end Papers.arxiv_2607_07439

end
