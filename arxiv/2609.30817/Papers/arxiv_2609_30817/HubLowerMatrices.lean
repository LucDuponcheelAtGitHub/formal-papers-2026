module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Chandelkar, Samrath Singh Chadha,
   "Quadratic bounds for uncompletable words and matrix mortality", arXiv:2609.30817 (v2),
   https://arxiv.org/abs/2609.30817. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30817.HubLowerWitness
public import Papers.arxiv_2609_30817.HubPaths

/-!
# Section 5 Lower-Bound Matrix Family (`arXiv:2609.30817v2`)

Realizes the `(2k - 1)`-state partial deterministic lower-bound automaton (`HubLowerMachine`) as
a concrete binary-entry matrix family `matrices k : Bool → Matrix (State k) (State k) ℕ`. Proves
strong connectivity, finiteness of the generated matrix monoid, explicit hub height ranking
`hubHeight` / `isHubRank`, and exact quadratic shortest-zero-product length `k^2 + k - 1`
(`sharp_binary_family`) independently of the upper-bound modules.

## Main declarations

* `Papers.arxiv_2609_30817.HubLower.State`,
  `Papers.arxiv_2609_30817.HubLower.State_def`
* `Papers.arxiv_2609_30817.HubLower.stateEquiv`,
  `Papers.arxiv_2609_30817.HubLower.stateEquiv_def`,
  `Papers.arxiv_2609_30817.HubLower.card_states`
* `Papers.arxiv_2609_30817.HubLower.step_bounded`,
  `Papers.arxiv_2609_30817.HubLower.matrices`,
  `Papers.arxiv_2609_30817.HubLower.matrices_def`,
  `Papers.arxiv_2609_30817.HubLower.matrices_apply`,
  `Papers.arxiv_2609_30817.HubLower.matrix_run`,
  `Papers.arxiv_2609_30817.HubLower.run_bounded`,
  `Papers.arxiv_2609_30817.HubLower.matrix_zero_iff`,
  `Papers.arxiv_2609_30817.HubLower.matrix_binary`,
  `Papers.arxiv_2609_30817.HubLower.finite_monoid`
* `Papers.arxiv_2609_30817.HubLower.root`,
  `Papers.arxiv_2609_30817.HubLower.root_def`,
  `Papers.arxiv_2609_30817.HubLower.root_val`,
  `Papers.arxiv_2609_30817.HubLower.matching_zeros`,
  `Papers.arxiv_2609_30817.HubLower.to_root`,
  `Papers.arxiv_2609_30817.HubLower.from_root`,
  `Papers.arxiv_2609_30817.HubLower.stronglyConnected`
* `Papers.arxiv_2609_30817.HubLower.remaining`,
  `Papers.arxiv_2609_30817.HubLower.remaining_def`,
  `Papers.arxiv_2609_30817.HubLower.hubHeight`,
  `Papers.arxiv_2609_30817.HubLower.hubHeight_def`,
  `Papers.arxiv_2609_30817.HubLower.isHubRank`,
  `Papers.arxiv_2609_30817.HubLower.sharp_binary_family`

## Source correspondence

* `code-bounds-proof.tex` (Section 5, , matrix
  realization of the `(2k - 1)`-state partial deterministic automaton).
* `anc/proof/Proof/HubLowerMatrices.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817.HubLower

open scoped BigOperators
open Counter PrefixExtraction Hub

/-- Bounded state space of the `(2k - 1)`-state lower-bound automaton. -/
abbrev State (k : ℕ) := {s : Counter // Bounded k s}

/-- Definitional unfolding of `State`. -/
theorem State_def (k : ℕ) : State k = {s : Counter // Bounded k s} := rfl

/-- Equivalence identifying `Fin k ⊕ Fin (k - 1)` with `State k`. -/
def stateEquiv (k : ℕ) : (Fin k ⊕ Fin (k - 1)) ≃ State k where
  toFun
    | Sum.inl r => ⟨free r.val, (bounded_free_iff k r.val).mpr r.isLt⟩
    | Sum.inr m =>
      ⟨matching m.val, (bounded_matching_iff k m.val).mpr (by have := m.isLt; omega)⟩
  invFun s := match s with
    | ⟨free r, hr⟩ => Sum.inl ⟨r, (bounded_free_iff k r).mp hr⟩
    | ⟨matching m, hm⟩ =>
      Sum.inr ⟨m, by have hlt := (bounded_matching_iff k m).mp hm; omega⟩
  left_inv := by
    intro s
    cases s <;> rfl
  right_inv := by
    rintro ⟨s, hs⟩
    cases s <;> rfl

/-- Definitional unfolding of `stateEquiv`. -/
theorem stateEquiv_def (k : ℕ) :
    stateEquiv k =
      { toFun := fun x ↦ match x with
          | Sum.inl r => ⟨free r.val, (bounded_free_iff k r.val).mpr r.isLt⟩
          | Sum.inr m =>
            ⟨matching m.val, (bounded_matching_iff k m.val).mpr (by have := m.isLt; omega)⟩
        invFun := fun s ↦ match s with
          | ⟨free r, hr⟩ => Sum.inl ⟨r, (bounded_free_iff k r).mp hr⟩
          | ⟨matching m, hm⟩ =>
            Sum.inr ⟨m, by have hlt := (bounded_matching_iff k m).mp hm; omega⟩
        left_inv := (stateEquiv k).left_inv
        right_inv := (stateEquiv k).right_inv } := rfl

/-- `Fintype` instance on `State k` transported from `Fin k ⊕ Fin (k - 1)`. -/
instance instFintypeState (k : ℕ) : Fintype (State k) := Fintype.ofEquiv _ (stateEquiv k)

/-- Exact state count `2 * k - 1` of `State k` for `1 ≤ k`. -/
theorem card_states (k : ℕ) (hk : 1 ≤ k) : Fintype.card (State k) = 2 * k - 1 := by
  have h := Fintype.card_congr (stateEquiv k)
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  omega

/-- Every defined single-letter step from a bounded state stays bounded for `2 ≤ k`. -/
theorem step_bounded (k : ℕ) (hk : 2 ≤ k) (s : Counter) (hs : Bounded k s)
    (a : Bool) (t : Counter) (ht : step k s a = some t) : Bounded k t := by
  rw [step_def] at ht
  cases s with
  | free r =>
    have hr := (bounded_free_iff k r).mp hs
    cases r with
    | zero =>
      cases a <;> simp at ht <;> subst t <;> simp [bounded_free_iff, bounded_matching_iff] <;> omega
    | succ r =>
      cases a <;> simp at ht <;> subst t <;> simp [bounded_free_iff] <;> omega
  | matching m =>
    have hm := (bounded_matching_iff k m).mp hs
    cases m with
    | zero =>
      cases a
      · simp only [Option.some.injEq] at ht
        subst t
        exact (bounded_free_iff k 0).mpr (by omega)
      · cases ht
    | succ m =>
      cases a <;> simp at ht <;> subst t <;>
        simp [bounded_free_iff, bounded_matching_iff] <;> omega

/-- Transition matrices of the `(2k - 1)`-state partial deterministic lower-bound automaton. -/
def matrices (k : ℕ) (a : Bool) : Matrix (State k) (State k) ℕ :=
  fun p q ↦ if step k p.val a = some q.val then 1 else 0

/-- Definitional unfolding of `matrices`. -/
theorem matrices_def (k : ℕ) (a : Bool) :
    matrices k a = fun p q ↦ if step k p.val a = some q.val then 1 else 0 := rfl

/-- Entrywise evaluation of `matrices k a`. -/
@[simp] theorem matrices_apply (k : ℕ) (a : Bool) (p q : State k) :
    matrices k a p q = if step k p.val a = some q.val then 1 else 0 := rfl

/-- Word products of `matrices k` track the indicator of `run k p.val w = some q.val`. -/
theorem matrix_run (k : ℕ) (hk : 2 ≤ k) (w : List Bool) (p q : State k) :
    wordMatrix (matrices k) w p q = if run k p.val w = some q.val then 1 else 0 := by
  classical
  induction w generalizing p with
  | nil => simp [wordMatrix_nil, run_nil, Matrix.one_apply, Subtype.ext_iff]
  | cons a w ih =>
    simp only [wordMatrix_cons, Matrix.mul_apply]
    cases he : step k p.val a with
    | none => simp [matrices_apply, he, run_cons]
    | some t =>
      let s : State k := ⟨t, step_bounded k hk p.val p.property a t he⟩
      have hsingle : (∑ j, matrices k a p j * wordMatrix (matrices k) w j q) =
          wordMatrix (matrices k) w s q := by
        rw [Finset.sum_eq_single s]
        · simp [matrices_apply, he, s]
        · intro b _ hbs
          have hbt : t ≠ b.val := fun h ↦ hbs (Subtype.ext h.symm)
          simp [matrices_apply, he, hbt]
        · simp
      rw [hsingle, ih]
      simp [run_cons, he, s]

/-- Multi-step execution preserves `Bounded k`. -/
theorem run_bounded (k : ℕ) (hk : 2 ≤ k) (w : List Bool) :
    ∀ s, Bounded k s → ∀ t, run k s w = some t → Bounded k t := by
  induction w with
  | nil =>
    intro s hs t ht
    rw [run_nil] at ht
    have he : s = t := Option.some.inj ht
    exact he ▸ hs
  | cons a w ih =>
    intro s hs t ht
    rw [run_cons] at ht
    cases he : step k s a with
    | none => simp [he] at ht
    | some u =>
      apply ih u (step_bounded k hk s hs a u he) t
      simpa [he] using ht

/-- `wordMatrix (matrices k) w = 0` holds iff `w` kills every bounded state. -/
theorem matrix_zero_iff (k : ℕ) (hk : 2 ≤ k) (w : List Bool) :
    wordMatrix (matrices k) w = 0 ↔ ∀ s, Bounded k s → run k s w = none := by
  constructor
  · intro h s hs
    cases he : run k s w with
    | none => rfl
    | some t =>
      let p : State k := ⟨s, hs⟩
      let q : State k := ⟨t, run_bounded k hk w s hs t he⟩
      have hh := congrFun (congrFun h p) q
      rw [matrix_run k hk] at hh
      simp [p, q, he] at hh
  · intro h
    ext p q
    simp [matrix_run k hk, h p.val p.property]

/-- Every word product of `matrices k` is entrywise binary (`≤ 1`). -/
theorem matrix_binary (k : ℕ) (hk : 2 ≤ k) (w : List Bool) (p q : State k) :
    wordMatrix (matrices k) w p q ≤ 1 := by
  rw [matrix_run k hk]
  split_ifs <;> omega

/-- The generated matrix monoid of `matrices k` is finite. -/
theorem finite_monoid (k : ℕ) (hk : 2 ≤ k) :
    (Set.range (wordMatrix (matrices k))).Finite := by
  classical
  let S : Finset (Matrix (State k) (State k) ℕ) :=
    Finset.univ.image (fun A : State k → State k → Fin 2 ↦ fun p q ↦ (A p q).val)
  apply Set.Finite.subset S.finite_toSet
  rintro A ⟨w, rfl⟩
  exact Finset.mem_image.mpr ⟨fun p q ↦ ⟨wordMatrix (matrices k) w p q,
    by have := matrix_binary k hk w p q; omega⟩, Finset.mem_univ _, rfl⟩

/-- The hub state `free 0` (`q₀`) in `State k`. -/
def root (k : ℕ) (hk : 2 ≤ k) : State k :=
  ⟨free 0, (bounded_free_iff k 0).mpr (by omega)⟩

/-- Definitional unfolding of `root`. -/
theorem root_def (k : ℕ) (hk : 2 ≤ k) :
    root k hk = ⟨free 0, (bounded_free_iff k 0).mpr (by omega)⟩ := rfl

/-- Underlying counter of `root k hk` is `free 0`. -/
@[simp] theorem root_val (k : ℕ) (hk : 2 ≤ k) : (root k hk).1 = free 0 := rfl

/-- Reading `t ≤ m` consecutive `a` (`false`) letters from `matching m` reaches
`matching (m - t)`. -/
theorem matching_zeros (k m t : ℕ) (ht : t ≤ m) :
    run k (matching m) (List.replicate t false) = some (matching (m - t)) := by
  induction t generalizing m with
  | zero => simp [run_nil]
  | succ t ih =>
    cases m with
    | zero => omega
    | succ m =>
      simpa [List.replicate_succ, run_cons, step_def] using ih m (by omega)

/-- Every bounded state can reach the hub `free 0`. -/
theorem to_root (k : ℕ) (_hk : 2 ≤ k) (s : State k) :
    ∃ w, run k s.val w = some (free 0) := by
  obtain ⟨s, hs⟩ := s
  cases s with
  | free r => exact ⟨List.replicate r false, by simp [free_prefix]⟩
  | matching m =>
    refine ⟨List.replicate (m + 1) false, ?_⟩
    rw [matching_block k m _ (by simp)]
    have hne : List.replicate (m + 1) false ≠ List.replicate m false ++ [true] := by
      intro he
      have hm : true ∈ List.replicate (m + 1) false := by rw [he]; simp
      simp at hm
    simp [hne]

/-- The hub `free 0` can reach every bounded state. -/
theorem from_root (k : ℕ) (_hk : 2 ≤ k) (s : State k) :
    ∃ w, run k (free 0) w = some s.val := by
  obtain ⟨s, hs⟩ := s
  cases s with
  | free r =>
    have hr : r < k := (bounded_free_iff k r).mp hs
    refine ⟨true :: List.replicate (k - 1 - r) false, ?_⟩
    simp only [run_cons, step_def, Option.bind_some]
    rw [free_prefix k (k - 1) _ (by simp)]
    simp only [List.length_replicate]
    congr 2
    omega
  | matching m =>
    have hm : m + 1 < k := (bounded_matching_iff k m).mp hs
    refine ⟨false :: List.replicate (k - 2 - m) false, ?_⟩
    simp only [run_cons, step_def, Option.bind_some]
    rw [matching_zeros k (k - 2) (k - 2 - m) (Nat.sub_le _ _)]
    congr 2
    omega

/-- The lower-bound matrix system `matrices k` is strongly connected for `2 ≤ k`. -/
theorem stronglyConnected (k : ℕ) (hk : 2 ≤ k) :
    ∀ p q : State k, ∃ w, 0 < wordMatrix (matrices k) w p q := by
  intro p q
  obtain ⟨u, hu⟩ := to_root k hk p
  obtain ⟨v, hv⟩ := from_root k hk q
  refine ⟨u ++ v, ?_⟩
  simp [matrix_run k hk, run_append, hu, hv]

/-- Remaining steps along a block from a counter state to the hub `free 0`. -/
def remaining : Counter → ℕ
  | free r => r
  | matching m => m + 1

/-- Definitional unfolding of `remaining`. -/
theorem remaining_def (s : Counter) :
    remaining s =
      match s with
      | free r => r
      | matching m => m + 1 := by
  cases s <;> rfl

/-- `remaining` on `free r`. -/
@[simp] theorem remaining_free (r : ℕ) : remaining (free r) = r := rfl

/-- `remaining` on `matching m`. -/
@[simp] theorem remaining_matching (m : ℕ) : remaining (matching m) = m + 1 := rfl

/-- Acyclic height function on `State k` after deleting the hub `root k hk`. -/
def hubHeight (k : ℕ) : State k → ℕ :=
  fun s ↦ k - 1 - remaining s.val

/-- Definitional unfolding of `hubHeight`. -/
theorem hubHeight_def (k : ℕ) (s : State k) :
    hubHeight k s = k - 1 - remaining s.val := rfl

/-- `hubHeight k` satisfies the acyclic hub rank predicate `IsHubRank` at `root k hk`. -/
theorem isHubRank (k : ℕ) (hk : 2 ≤ k) :
    IsHubRank (matrices k) (root k hk) (hubHeight k) where
  bound p hp := by
    classical
    rw [card_states k (by omega)]
    have hr : remaining p.val < k := by
      cases he : p.val with
      | free r =>
        have hlt : r < k := (bounded_free_iff k r).mp (he ▸ p.property)
        simpa [remaining] using hlt
      | matching m =>
        have hlt : m + 1 < k := (bounded_matching_iff k m).mp (he ▸ p.property)
        simpa [remaining] using hlt
    have hn : 0 < remaining p.val := by
      obtain ⟨p, hp'⟩ := p
      cases p with
      | free r =>
        change 0 < r
        by_contra h
        have he : r = 0 := by omega
        exact hp (Subtype.ext (by simp [he, root_val]))
      | matching m => simp [remaining]
    rw [hubHeight_def]
    omega
  increases a p s hp hs hedge := by
    classical
    have ht : step k p.val a = some s.val := by
      by_contra h
      simp [matrices_apply, h] at hedge
    obtain ⟨p, hp'⟩ := p
    obtain ⟨s, hs'⟩ := s
    have hpn : p ≠ free 0 := fun he ↦ hp (Subtype.ext he)
    have hsn : s ≠ free 0 := fun he ↦ hs (Subtype.ext he)
    have hrem : remaining s + 1 = remaining p := by
      rw [step_def] at ht
      cases p with
      | free r =>
        cases r with
        | zero => exact (hpn rfl).elim
        | succ r => cases a <;> simp at ht <;> subst s <;> rfl
      | matching m =>
        cases m with
        | zero =>
          cases a <;> simp at ht
          exact (hsn ht.symm).elim
        | succ m => cases a <;> simp at ht <;> subst s <;> simp [remaining]
    have hbd : remaining p < k := by
      cases p with
      | free r => exact (bounded_free_iff k r).mp hp'
      | matching m => exact (bounded_matching_iff k m).mp hp'
    simp only [hubHeight_def]
    omega

/-- Sharpness witness for quadratic matrix mortality: `matrices k` has `2k - 1` states, a finite
monoid, strong connectivity, an acyclic hub rank, and shortest zero product length `k^2 + k - 1`.
-/
theorem sharp_binary_family (k : ℕ) (hk : 2 ≤ k) :
    Fintype.card (State k) = 2 * k - 1 ∧
    (Set.range (wordMatrix (matrices k))).Finite ∧
    (∀ p q : State k, ∃ w, 0 < wordMatrix (matrices k) w p q) ∧
    IsHubRank (matrices k) (root k hk) (hubHeight k) ∧
    wordMatrix (matrices k) (witness k) = 0 ∧
    (witness k).length = k ^ 2 + k - 1 ∧
    ∀ w, wordMatrix (matrices k) w = 0 → k ^ 2 + k - 1 ≤ w.length := by
  refine ⟨card_states k (by omega), finite_monoid k hk, stronglyConnected k hk,
    isHubRank k hk, (matrix_zero_iff k hk _).mpr (witness_kills k hk),
    witness_length k hk, ?_⟩
  intro w hw
  exact (exact_shortest_counter k hk).2.2 w ((matrix_zero_iff k hk w).mp hw)

end Papers.arxiv_2609_30817.HubLower
