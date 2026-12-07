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

public import Papers.arxiv_2609_30817.HubCode
public import Papers.arxiv_2609_30817.MatrixGrowth
import Papers.arxiv_2609_30817.QuadraticBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Strongly Connected Component Assembly (`arXiv:2609.30817v2`)

Superadditivity of the quadratic bound `4n^2 - 3n`, restriction of nonnegative matrix systems to
topologically ordered strongly connected components, block-triangular killing-word assembly
(`assemble_killers`), data/predicate separation (`OrderedHubDecomp` and `IsOrderedHubs`), and the
local-unambiguity and finite-monoid quadratic mortality theorems (`quadratic_of_ordered_hubs`,
`finite_monoid_quadratic`).

## Main declarations

* `Papers.arxiv_2609_30817.Hub.quadratic`,
  `Papers.arxiv_2609_30817.Hub.quadratic_def`,
  `Papers.arxiv_2609_30817.Hub.quadratic_identity`,
  `Papers.arxiv_2609_30817.Hub.quadratic_superadditive`,
  `Papers.arxiv_2609_30817.Hub.one_le_quadratic`,
  `Papers.arxiv_2609_30817.Hub.sum_quadratic`
* `Papers.arxiv_2609_30817.Hub.positive_split`,
  `Papers.arxiv_2609_30817.Hub.Forward`,
  `Papers.arxiv_2609_30817.Hub.Forward_def`,
  `Papers.arxiv_2609_30817.Hub.word_forward`,
  `Papers.arxiv_2609_30817.Hub.restrict`,
  `Papers.arxiv_2609_30817.Hub.restrict_def`,
  `Papers.arxiv_2609_30817.Hub.restrict_apply`,
  `Papers.arxiv_2609_30817.Hub.restricted_word`
* `Papers.arxiv_2609_30817.Hub.OrderedHubDecomp`,
  `Papers.arxiv_2609_30817.Hub.IsOrderedHubs`,
  `Papers.arxiv_2609_30817.Hub.IsOrderedHubs_def`,
  `Papers.arxiv_2609_30817.Hub.IsOrderedHubs.connected_fintype`,
  `Papers.arxiv_2609_30817.Hub.IsOrderedHubs.rank_fintype`
* `Papers.arxiv_2609_30817.Hub.survives_blocks`,
  `Papers.arxiv_2609_30817.Hub.assemble_killers`,
  `Papers.arxiv_2609_30817.Hub.component_quadratic`,
  `Papers.arxiv_2609_30817.Hub.quadratic_of_ordered_hubs`,
  `Papers.arxiv_2609_30817.Hub.finite_monoid_quadratic`

## Source correspondence

* `code-bounds-proof.tex` (Section 4, topological component
  decomposition and block assembly in the proof of ).
* `anc/proof/Proof/HubAssembly.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817.Hub

open scoped BigOperators
open PrefixExtraction Target

section QuadraticArithmetic

/-- The quadratic upper bound function `4 * n^2 - 3 * n`. -/
def quadratic (n : ℕ) : ℕ := 4 * n ^ 2 - 3 * n

/-- Definitional unfolding of `quadratic`. -/
theorem quadratic_def (n : ℕ) : quadratic n = 4 * n ^ 2 - 3 * n := rfl

/-- Exact subtraction cancellation identity `quadratic n + 3 * n = 4 * n^2`. -/
theorem quadratic_identity (n : ℕ) : quadratic n + 3 * n = 4 * n ^ 2 := by
  have h : 3 * n ≤ 4 * n ^ 2 := by
    cases n with
    | zero => simp
    | succ n => nlinarith [Nat.zero_le (n * n)]
  rw [quadratic_def]
  exact Nat.sub_add_cancel h

/-- Superadditivity `quadratic m + quadratic n ≤ quadratic (m + n)`. -/
theorem quadratic_superadditive (m n : ℕ) : quadratic m + quadratic n ≤ quadratic (m + n) := by
  have hm := quadratic_identity m
  have hn := quadratic_identity n
  have hmn := quadratic_identity (m + n)
  nlinarith

/-- Positivity bound `1 ≤ quadratic n` for `0 < n`. -/
theorem one_le_quadratic {n : ℕ} (hn : 0 < n) : 1 ≤ quadratic n := by
  have h := quadratic_identity n
  nlinarith [Nat.mul_self_le_mul_self hn]

/-- Iterated superadditivity of `quadratic` over finite lists of component sizes. -/
theorem sum_quadratic (ns : List ℕ) : (ns.map quadratic).sum ≤ quadratic ns.sum := by
  induction ns with
  | nil => simp [quadratic]
  | cons n ns ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (Nat.add_le_add_left ih _).trans (quadratic_superadditive _ _)

end QuadraticArithmetic

section ComponentRestriction

/-- Monotone forward labeling condition: every positive transition edge increases or preserves
the component label `c`. -/
def Forward {α Q : Type*} (B : α → Matrix Q Q ℕ) (c : Q → ℕ) : Prop :=
  ∀ a p q, 0 < B a p q → c p ≤ c q

/-- Definitional unfolding of `Forward`. -/
theorem Forward_def {α Q : Type*} (B : α → Matrix Q Q ℕ) (c : Q → ℕ) :
    Forward B c = ∀ a p q, 0 < B a p q → c p ≤ c q := rfl

/-- Restriction of the matrix family `B` to the `i`-th fiber `{q // c q = i}`. -/
def restrict {α Q : Type*} (B : α → Matrix Q Q ℕ) {s : ℕ} (c : Q → Fin s) (i : Fin s) :
    α → Matrix {q // c q = i} {q // c q = i} ℕ :=
  fun a p q ↦ B a p.val q.val

/-- Definitional unfolding of `restrict`. -/
theorem restrict_def {α Q : Type*} (B : α → Matrix Q Q ℕ) {s : ℕ} (c : Q → Fin s) (i : Fin s) :
    restrict B c i = fun a p q ↦ B a p.val q.val := rfl

/-- Entrywise evaluation of `restrict`. -/
@[simp] theorem restrict_apply {α Q : Type*} (B : α → Matrix Q Q ℕ) {s : ℕ} (c : Q → Fin s)
    (i : Fin s) (a : α) (p q : {q // c q = i}) :
    restrict B c i a p q = B a p.val q.val := rfl

variable {α Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Every positive entry of a concatenation product splits across an intermediate state. -/
theorem positive_split (B : α → Matrix Q Q ℕ) (u v : List α) (p q : Q)
    (h : 0 < wordMatrix B (u ++ v) p q) :
    ∃ s, 0 < wordMatrix B u p s ∧ 0 < wordMatrix B v s q := by
  classical
  rw [word_append, Matrix.mul_apply] at h
  by_contra hn
  push Not at hn
  have hz : (∑ s, wordMatrix B u p s * wordMatrix B v s q) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : 0 < wordMatrix B u p s
    · simp [Nat.eq_zero_of_le_zero (hn s hs)]
    · simp [Nat.eq_zero_of_not_pos hs]
  omega

/-- Forward labeling is preserved along arbitrary word products. -/
theorem word_forward (B : α → Matrix Q Q ℕ) (c : Q → ℕ) (hc : Forward B c)
    (w : List α) (p q : Q) (h : 0 < wordMatrix B w p q) : c p ≤ c q := by
  induction w generalizing p with
  | nil =>
    have hp : p = q := by
      by_contra hn
      simp [wordMatrix_nil, hn] at h
    simp [hp]
  | cons a w ih =>
    obtain ⟨s, hs, ht⟩ := positive_split B [a] w p q h
    exact (hc a p s (by simpa [wordMatrix_cons, wordMatrix_nil] using hs)).trans (ih s ht)

/-- Under a forward component labeling, word products on a restricted fiber agree entrywise with
the global word product. -/
theorem restricted_word (B : α → Matrix Q Q ℕ) {s : ℕ} (c : Q → Fin s)
    (hc : Forward B (fun p ↦ (c p).val)) (i : Fin s) (w : List α)
    (p q : {q // c q = i}) :
    wordMatrix (restrict B c i) w p q = wordMatrix B w p.val q.val := by
  induction w generalizing p with
  | nil => simp [wordMatrix_nil, Matrix.one_apply, Subtype.ext_iff]
  | cons a w ih =>
    simp only [wordMatrix_cons, Matrix.mul_apply, restrict_apply]
    simp_rw [ih]
    have hz : (∑ t : {t // ¬ c t = i}, B a p.val t.val * wordMatrix B w t.val q.val) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      by_contra hn
      have hp : 0 < B a p.val t.val := Nat.pos_of_mul_pos_right (Nat.pos_of_ne_zero hn)
      have hq : 0 < wordMatrix B w t.val q.val := Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero hn)
      have h₁ := hc a p.val t.val hp
      have h₂ := word_forward B (fun p ↦ (c p).val) hc w t.val q.val hq
      dsimp only at h₁ h₂
      rw [p.property] at h₁
      rw [q.property] at h₂
      exact t.property (Fin.ext (Nat.le_antisymm h₂ h₁))
    have he := Fintype.sum_subtype_add_sum_subtype (fun t ↦ c t = i)
      (fun t ↦ B a p.val t * wordMatrix B w t q.val)
    simpa only [hz, Nat.add_zero] using he

end ComponentRestriction

section OrderedHubsData

/-- Topological component decomposition and per-component cycle hubs with explicit acyclic height
functions (data-only record without propositional fields). -/
structure OrderedHubDecomp (Q : Type*) where
  /-- Number of strongly connected components in the topological ordering. -/
  count : ℕ
  /-- Topological component index assigned to each vertex. -/
  component : Q → Fin count
  /-- Chosen cycle hub vertex in each component fiber. -/
  hub : (i : Fin count) → {q // component q = i}
  /-- Acyclic vertex height function on each component fiber away from its hub. -/
  height : (i : Fin count) → {q // component q = i} → ℕ

/-- Graph validity predicate for an `OrderedHubDecomp Q` with respect to matrix family `B`:
forward topological ordering, strong connectivity of each fiber, and acyclic hub ranking. -/
structure IsOrderedHubs {α Q : Type*} [Finite Q]
    (B : α → Matrix Q Q ℕ) (D : OrderedHubDecomp Q) : Prop where
  /-- Edges never decrease component index under `D.component`. -/
  forward : Forward B (fun p ↦ (D.component p).val)
  /-- Each component fiber is strongly connected under restricted transitions. -/
  connected : ∀ i,
    let _ : Fintype {q // D.component q = i} := Fintype.ofFinite _
    let _ : DecidableEq {q // D.component q = i} := Classical.decEq _
    StronglyConnected (restrict B D.component i)
  /-- Each component fiber admits an acyclic hub rank centered at `D.hub i`. -/
  rank : ∀ i,
    let _ : Fintype {q // D.component q = i} := Fintype.ofFinite _
    IsHubRank (restrict B D.component i) (D.hub i) (D.height i)

/-- Definitional unfolding of `IsOrderedHubs`. -/
theorem IsOrderedHubs_def {α Q : Type*} [Finite Q]
    (B : α → Matrix Q Q ℕ) (D : OrderedHubDecomp Q) :
    IsOrderedHubs B D ↔
      Forward B (fun p ↦ (D.component p).val) ∧
      (∀ i,
        let _ : Fintype {q // D.component q = i} := Fintype.ofFinite _
        let _ : DecidableEq {q // D.component q = i} := Classical.decEq _
        StronglyConnected (restrict B D.component i)) ∧
      (∀ i,
        let _ : Fintype {q // D.component q = i} := Fintype.ofFinite _
        IsHubRank (restrict B D.component i) (D.hub i) (D.height i)) :=
  ⟨fun h ↦ ⟨h.forward, h.connected, h.rank⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Strong connectivity of fiber `i` under any explicit `[Fintype Q] [DecidableEq Q]` instances. -/
theorem IsOrderedHubs.connected_fintype {α Q : Type*} [Fintype Q] [DecidableEq Q]
    {B : α → Matrix Q Q ℕ} {D : OrderedHubDecomp Q} (hD : IsOrderedHubs B D)
    (i : Fin D.count) : StronglyConnected (restrict B D.component i) := by
  have hc := hD.connected i
  dsimp only at hc
  rwa [Subsingleton.elim (Fintype.ofFinite {q // D.component q = i}) inferInstance,
    Subsingleton.elim (Classical.decEq {q // D.component q = i}) inferInstance] at hc

/-- Acyclic hub ranking on fiber `i` under any explicit `[Fintype Q]` instance. -/
theorem IsOrderedHubs.rank_fintype {α Q : Type*} [Fintype Q]
    {B : α → Matrix Q Q ℕ} {D : OrderedHubDecomp Q} (hD : IsOrderedHubs B D)
    (i : Fin D.count) : IsHubRank (restrict B D.component i) (D.hub i) (D.height i) := by
  have hr := hD.rank i
  dsimp only at hr
  rwa [Subsingleton.elim (Fintype.ofFinite {q // D.component q = i}) inferInstance] at hr

end OrderedHubsData

section AssemblyProofs

variable {α Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Any path surviving `ws.length` consecutive component-killing blocks starting from component
`offset` or above must end in component `offset + ws.length` or above. -/
theorem survives_blocks (B : α → Matrix Q Q ℕ) (c : Q → ℕ) (hc : Forward B c)
    (ws : List (List α)) (offset : ℕ)
    (hkill : ∀ j : Fin ws.length, ∀ p q, c p = offset + j.val → c q = offset + j.val →
      wordMatrix B (ws.get j) p q = 0)
    (p q : Q) (hp : offset ≤ c p) (hw : 0 < wordMatrix B ws.flatten p q) :
    offset + ws.length ≤ c q := by
  induction ws generalizing offset p with
  | nil => simpa using (word_forward B c hc [] p q hw).trans' hp
  | cons w ws ih =>
    obtain ⟨t, ht, hq⟩ := positive_split B w ws.flatten p q hw
    have hpt := word_forward B c hc w p t ht
    have hstart : offset + 1 ≤ c t := by
      by_contra h
      have hpe : c p = offset := by omega
      have hte : c t = offset := by omega
      have hz := hkill ⟨0, by simp⟩ p t (by simpa using hpe) (by simpa using hte)
      change wordMatrix B w p t = 0 at hz
      omega
    have hk : ∀ j : Fin ws.length, ∀ p q,
        c p = (offset + 1) + j.val → c q = (offset + 1) + j.val →
        wordMatrix B (ws.get j) p q = 0 := by
      intro j p q hpe hqe
      simpa using hkill ⟨j.val + 1, by simp⟩ p q
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hpe)
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hqe)
    have hi := ih (offset + 1) hk t hstart hq
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi

/-- Concatenating killing words across all topologically ordered fibers produces a global zero
product. -/
theorem assemble_killers (B : α → Matrix Q Q ℕ) {s : ℕ} (c : Q → Fin s)
    (hc : Forward B (fun p ↦ (c p).val)) (ws : Fin s → List α)
    (hkill : ∀ i, wordMatrix (restrict B c i) (ws i) = 0) :
    wordMatrix B (List.ofFn ws).flatten = 0 := by
  ext p q
  by_contra h
  have hh := survives_blocks B (fun p ↦ (c p).val) hc (List.ofFn ws) 0
    (by
      intro j p q hp hq
      let i : Fin s := ⟨j.val, by simpa using j.isLt⟩
      have hpi : c p = i := Fin.ext (by simpa [i] using hp)
      have hqi : c q = i := Fin.ext (by simpa [i] using hq)
      have hz := congrFun (congrFun (hkill i) ⟨p, hpi⟩) ⟨q, hqi⟩
      rw [restricted_word B c hc] at hz
      simpa [i] using hz)
    p q (Nat.zero_le _) (Nat.pos_of_ne_zero h)
  simp only [List.length_ofFn, Nat.zero_add] at hh
  exact Nat.not_lt_of_ge hh (c q).isLt

/-- Quadratic killing-word bound for a single strongly connected binary component with a cycle
hub (handling both cyclic and acyclic singleton components). -/
theorem component_quadratic [Finite α] [Nonempty α] (B : α → Matrix Q Q ℕ) (q : Q)
    (height : Q → ℕ) (hR : IsHubRank B q height)
    (hconn : StronglyConnected B) (hbinary : ∀ w p s, wordMatrix B w p s ≤ 1)
    (hmortal : ∃ z, wordMatrix B z = 0) :
    ∃ w, w.length ≤ quadratic (Fintype.card Q) ∧ wordMatrix B w = 0 := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  by_cases hne : (returnCode B q).Nonempty
  · have hk : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨q⟩
    obtain ⟨z, hz⟩ := hmortal
    obtain ⟨w, hw, hn⟩ := CodeAutomaton.quadratic_bound (returnCode B q) (Fintype.card Q) hk
      hne (returnCode_lengths B q height hR) (returnCode_isCode B q height hR hbinary)
      ⟨z, (returnCode_zero_iff B q height hR hconn z).mp hz⟩
    exact ⟨w, hw, (returnCode_zero_iff B q height hR hconn w).mpr hn⟩
  · let a : α := Classical.choice inferInstance
    have he : returnCode B q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    refine ⟨[a], one_le_quadratic (Fintype.card_pos_iff.mpr ⟨q⟩), ?_⟩
    apply (returnCode_zero_iff B q height hR hconn [a]).mpr
    rw [completable_def]
    rintro ⟨cs, hcs, hw⟩
    have hnil : cs = [] := by
      cases cs with
      | nil => rfl
      | cons c cs => exact absurd (hcs c (by simp)) (by simp [he])
    simp [hnil] at hw

private lemma sum_ofFn_eq : ∀ {n : ℕ} (f : Fin n → ℕ), (List.ofFn f).sum = ∑ i, f i
  | 0, f => by simp
  | n + 1, f => by
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, sum_ofFn_eq]

/-- Quadratic mortality bound under local diagonal binary unambiguity (`wordMatrix B w p p ≤ 1`)
given a valid ordered hub decomposition. -/
theorem quadratic_of_ordered_hubs [Finite α] [Nonempty α] (B : α → Matrix Q Q ℕ)
    (D : OrderedHubDecomp Q) (hD : IsOrderedHubs B D)
    (hdiag : ∀ w p, wordMatrix B w p p ≤ 1)
    (hmortal : ∃ z, wordMatrix B z = 0) :
    ∃ w, w.length ≤ quadratic (Fintype.card Q) ∧ wordMatrix B w = 0 := by
  classical
  have hlocal : ∀ i : Fin D.count, ∃ w,
      w.length ≤ quadratic (Fintype.card {p // D.component p = i}) ∧
        wordMatrix (restrict B D.component i) w = 0 := by
    intro i
    apply component_quadratic _ (D.hub i) (D.height i) (hD.rank_fintype i)
      (hD.connected_fintype i)
    · intro w p q
      rw [restricted_word B D.component hD.forward]
      obtain ⟨v, hv⟩ := hD.connected_fintype i q p
      rw [restricted_word B D.component hD.forward] at hv
      exact binary_of_return_path B hdiag p.val q.val v hv w
    · obtain ⟨z, hz⟩ := hmortal
      refine ⟨z, ?_⟩
      ext p q
      rw [restricted_word B D.component hD.forward, hz]
      rfl
  choose ws hlen hz using hlocal
  refine ⟨(List.ofFn ws).flatten, ?_, assemble_killers B D.component hD.forward ws hz⟩
  have hcard : (List.ofFn (fun i : Fin D.count ↦
      Fintype.card {p // D.component p = i})).sum = Fintype.card Q := by
    rw [sum_ofFn_eq, ← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv D.component)
  calc
    (List.ofFn ws).flatten.length = ∑ i, (ws i).length := by
      simp [List.length_flatten, List.map_ofFn, sum_ofFn_eq]
    _ ≤ ∑ i, quadratic (Fintype.card {p // D.component p = i}) :=
      Finset.sum_le_sum (fun i _ ↦ hlen i)
    _ ≤ quadratic (Fintype.card Q) := by
      have hh := sum_quadratic (List.ofFn (fun i : Fin D.count ↦
        Fintype.card {p // D.component p = i}))
      simpa [List.map_ofFn, sum_ofFn_eq, hcard] using hh

/-- Quadratic mortality bound for mortal matrix families with a finite generated monoid and a
valid ordered hub decomposition. -/
theorem finite_monoid_quadratic [Finite α] [Nonempty α] (B : α → Matrix Q Q ℕ)
    (D : OrderedHubDecomp Q) (hD : IsOrderedHubs B D)
    (hfinite : (Set.range (wordMatrix B)).Finite) (hmortal : ∃ z, wordMatrix B z = 0) :
    ∃ w, w.length ≤ 4 * (Fintype.card Q) ^ 2 - 3 * Fintype.card Q ∧ wordMatrix B w = 0 :=
  quadratic_of_ordered_hubs B D hD
    (bounded_diagonal_binary B (finite_products_bounded B hfinite)) hmortal

end AssemblyProofs

end Papers.arxiv_2609_30817.Hub
