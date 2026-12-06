module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Hisatsuga, Griffin Johnston, Rafael
   Miyazaki, "A base-$8$ upper bound for planar peeling sequences", arXiv:2609.13122,
   https://arxiv.org/abs/2609.13122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.WeightedTreeKraft
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Defended-Prefix Trees and Weighted Kraft Leaf Bounds

This module formalizes the defended-prefix tree construction, red/blue edge weighting, weighted
Kraft leaf inequality, and stopping-time prefix extraction over `Fin 3`, proved under standard
Lean axioms.

## Source correspondence

Corresponds to Section 3 of the source paper:
- Letter frequency `x_i(w)`: `letterFreq`, `sum_letterFreq`.
- Defended-prefix tree `T(n, a, L)` and leaf set `ℒ(n, a, L)`: `prefixRoot`,
  `IsDefendedPrefixWord`, `defendedPrefixWordsOf`, `isTree_defendedPrefixGraph`,
  `defendedPrefixLeavesOf`, `mem_defendedPrefixWordsOf_iff`, `mem_defendedPrefixLeavesOf_iff`.
- Red/blue counts, leaf weights `ρ(ℓ)`, and `\eqref{eqn:weighting}`: `redCount`, `blueCount`,
  `edgeLetterWeight`, `leafWeight`, `redCount_add_blueCount`, `blueCount_le_sum_letterFreq_ne`,
  `sum_defendedPrefixLeavesOf_leafWeight_le_one`.
- Stopping-time prefix extraction and witness `\label{fig:T713}`: `exists_stopping_prefix`,
  `stopping_prefix_unique`, `exists_unique_stopping_prefix`, `witness_defendedPrefixTree_7_1_3`.
-/

public section

namespace Papers.arxiv_2609_13122

/-! ### Letter Frequency Function -/

/-- Number of occurrences of the letter `i : Fin 3` in a word `w : List (Fin 3)`. -/
def letterFreq (i : Fin 3) (w : List (Fin 3)) : ℕ := w.count i
theorem letterFreq_def (i : Fin 3) (w : List (Fin 3)) : letterFreq i w = w.count i := by rfl
@[simp] theorem letterFreq_nil (i : Fin 3) : letterFreq i [] = 0 := by rfl
@[simp] theorem letterFreq_cons (i c : Fin 3) (w : List (Fin 3)) :
    letterFreq i (c :: w) = letterFreq i w + if c = i then 1 else 0 := by
  by_cases h : c = i <;> simp [letterFreq_def, h]
@[simp] theorem letterFreq_append (i : Fin 3) (u v : List (Fin 3)) :
    letterFreq i (u ++ v) = letterFreq i u + letterFreq i v := by
  simp [letterFreq_def, List.count_append]
@[simp] theorem letterFreq_replicate (i c : Fin 3) (a : ℕ) :
    letterFreq i (List.replicate a c) = if c = i then a else 0 := by
  induction a with
  | zero => simp
  | succ a ih => rw [List.replicate_succ, letterFreq_cons, ih]; split_ifs <;> omega
theorem letterFreq_mono_of_prefix {u w : List (Fin 3)} (h : u <+: w) (i : Fin 3) :
    letterFreq i u ≤ letterFreq i w := by rcases h with ⟨t, rfl⟩; simp

/-- Summing the frequencies of all three alphabet letters recovers the word length. -/
theorem sum_letterFreq (w : List (Fin 3)) : ∑ i : Fin 3, letterFreq i w = w.length := by
  induction w with
  | nil => simp
  | cons _ _ ih => simp [Finset.sum_add_distrib, ih]

/-! ### General Three-Ray Defended-Prefix Tree -/

/-- Root word consisting of `a` copies of the initially truncated block letter `start`. -/
def prefixRoot (start : Fin 3) (a : ℕ) : List (Fin 3) := List.replicate a start
theorem prefixRoot_def (start : Fin 3) (a : ℕ) :
    prefixRoot start a = List.replicate a start := by rfl
@[simp] theorem length_prefixRoot (start : Fin 3) (a : ℕ) :
    (prefixRoot start a).length = a := by simp [prefixRoot_def]
@[simp] theorem letterFreq_prefixRoot (i start : Fin 3) (a : ℕ) :
    letterFreq i (prefixRoot start a) = if start = i then a else 0 := by simp [prefixRoot_def]

/-- Predicate characterizing words in the defended-prefix tree with capacities `cap`, initial
block `start`, leading ray `L`, and initial truncation length `a`. -/
def IsDefendedPrefixWord (cap : Fin 3 → ℕ) (start L : Fin 3) (a : ℕ) (w : List (Fin 3)) : Prop :=
  w = prefixRoot start a ∨ (prefixRoot start a <+: w ∧ letterFreq L w ≤ cap L ∧
    (∀ i : Fin 3, i ≠ L → letterFreq i w < cap i) ∧
    (∀ u : List (Fin 3), prefixRoot start a <+: u → u <+: w → u ≠ w → letterFreq L u < cap L))

theorem isDefendedPrefixWord_iff (cap : Fin 3 → ℕ) (start L : Fin 3) (a : ℕ) (w : List (Fin 3)) :
    IsDefendedPrefixWord cap start L a w ↔
      w = prefixRoot start a ∨ (prefixRoot start a <+: w ∧ letterFreq L w ≤ cap L ∧
        (∀ i : Fin 3, i ≠ L → letterFreq i w < cap i) ∧
        (∀ u : List (Fin 3), prefixRoot start a <+: u → u <+: w → u ≠ w →
          letterFreq L u < cap L)) := by rfl

private theorem prefix_eq_take {α : Type*} {u w : List α} (h : u <+: w) :
    w.take u.length = u := by rcases h with ⟨t, rfl⟩; simp

private theorem strict_prefix_length_lt {α : Type*} {u w : List α} (h : u <+: w) (hne : u ≠ w) :
    u.length < w.length := by
  rcases h with ⟨_ | ⟨_, _⟩, rfl⟩
  · exact absurd (by simp) hne
  · simp

private theorem prefix_of_prefix_append_singleton {α : Type*} {u w : List α} {c : α}
    (h : u <+: w ++ [c]) (hlen : u.length ≤ w.length) : u <+: w := by
  have htake : (w ++ [c]).take u.length = u := prefix_eq_take h
  rw [List.take_append_of_le_length hlen] at htake
  exact htake ▸ List.take_prefix u.length w

private theorem strict_prefix_forall_iff_range (cap : Fin 3 → ℕ) (start L : Fin 3) (a : ℕ)
    (w : List (Fin 3)) :
    (∀ u : List (Fin 3), prefixRoot start a <+: u → u <+: w → u ≠ w → letterFreq L u < cap L) ↔
      ∀ k ∈ Finset.range w.length,
        prefixRoot start a <+: w.take k → letterFreq L (w.take k) < cap L := by
  refine ⟨fun h k hk hroot ↦ ?_, fun h u hroot hu hne ↦ ?_⟩
  · rw [Finset.mem_range] at hk
    refine h (w.take k) hroot (List.take_prefix k w) fun heq ↦ ?_
    have hlen := congrArg List.length heq; rw [List.length_take_of_le hk.le] at hlen; omega
  · have hlt : u.length < w.length := strict_prefix_length_lt hu hne
    have htake : w.take u.length = u := prefix_eq_take hu
    exact htake ▸ h u.length (Finset.mem_range.mpr hlt) (htake.symm ▸ hroot)

instance instDecidablePredIsDefendedPrefixWord (cap : Fin 3 → ℕ) (start L : Fin 3) (a : ℕ) :
    DecidablePred (IsDefendedPrefixWord cap start L a) := fun w ↦
  decidable_of_iff (w = prefixRoot start a ∨ (prefixRoot start a <+: w ∧ letterFreq L w ≤ cap L ∧
    (∀ i : Fin 3, i ≠ L → letterFreq i w < cap i) ∧ (∀ k ∈ Finset.range w.length,
      prefixRoot start a <+: w.take k → letterFreq L (w.take k) < cap L))) <| by
    rw [isDefendedPrefixWord_iff, strict_prefix_forall_iff_range]

/-- Every word satisfying `IsDefendedPrefixWord cap start L a` has length bounded by
`max a (∑ i : Fin 3, cap i)`. -/
theorem length_le_of_isDefendedPrefixWord {cap : Fin 3 → ℕ} {start L : Fin 3} {a : ℕ}
    {w : List (Fin 3)} (hw : IsDefendedPrefixWord cap start L a w) :
    w.length ≤ max a (∑ i : Fin 3, cap i) := by
  rw [isDefendedPrefixWord_iff] at hw
  rcases hw with rfl | ⟨_, hL, hne, _⟩
  · simp
  · refine le_trans ?_ (le_max_right a (∑ i : Fin 3, cap i))
    rw [← sum_letterFreq]
    exact Finset.sum_le_sum fun i _ ↦ if hi : i = L then hi ▸ hL else (hne i hi).le

private def wordsOfLength : ℕ → Finset (List (Fin 3))
  | 0 => {[]}
  | k + 1 => (Finset.univ : Finset (Fin 3)).biUnion fun c ↦ (wordsOfLength k).image (c :: ·)

private theorem mem_wordsOfLength_iff {k : ℕ} {w : List (Fin 3)} :
    w ∈ wordsOfLength k ↔ w.length = k := by
  induction k generalizing w with
  | zero => simp [wordsOfLength]
  | succ k ih =>
    simp only [wordsOfLength, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun ⟨c, u, hu, hcu⟩ ↦ by subst hcu; simp [ih.mp hu], fun hlen ↦ ?_⟩
    rcases w with _ | ⟨c, u⟩
    · simp at hlen
    · exact ⟨c, u, ih.mpr (by simpa using hlen), rfl⟩

private def wordsOfLengthLe (m : ℕ) : Finset (List (Fin 3)) :=
  (Finset.range (m + 1)).biUnion wordsOfLength

private theorem mem_wordsOfLengthLe_iff {m : ℕ} {w : List (Fin 3)} :
    w ∈ wordsOfLengthLe m ↔ w.length ≤ m := by simp [wordsOfLengthLe, mem_wordsOfLength_iff]

/-- Finite set of words forming the vertices of the defended-prefix tree for capacities `cap`,
initial block `start`, leading ray `L`, and initial truncation length `a`. -/
def defendedPrefixWordsOf (cap : Fin 3 → ℕ) (start L : Fin 3) (a : ℕ) : Finset (List (Fin 3)) :=
  (wordsOfLengthLe (max a (∑ i : Fin 3, cap i))).filter (IsDefendedPrefixWord cap start L a)

theorem mem_defendedPrefixWordsOf_iff_isDefendedPrefixWord
    (cap : Fin 3 → ℕ) (start L : Fin 3) (a : ℕ) (w : List (Fin 3)) :
    w ∈ defendedPrefixWordsOf cap start L a ↔ IsDefendedPrefixWord cap start L a w := by
  simp only [defendedPrefixWordsOf, Finset.mem_filter, mem_wordsOfLengthLe_iff]
  exact ⟨And.right, fun hw ↦ ⟨length_le_of_isDefendedPrefixWord hw, hw⟩⟩

@[simp] theorem root_mem_defendedPrefixWordsOf (cap : Fin 3 → ℕ) (start L : Fin 3) (a : ℕ) :
    prefixRoot start a ∈ defendedPrefixWordsOf cap start L a :=
  (mem_defendedPrefixWordsOf_iff_isDefendedPrefixWord cap start L a _).mpr
    ((isDefendedPrefixWord_iff cap start L a _).mpr (Or.inl rfl))

theorem prefixRoot_prefix_of_mem_defendedPrefixWordsOf {cap : Fin 3 → ℕ} {start L : Fin 3}
    {a : ℕ} {w : List (Fin 3)} (hw : w ∈ defendedPrefixWordsOf cap start L a) :
    prefixRoot start a <+: w := by
  rw [mem_defendedPrefixWordsOf_iff_isDefendedPrefixWord, isDefendedPrefixWord_iff] at hw
  exact hw.elim (fun h ↦ h ▸ List.prefix_rfl) And.left

theorem drop_mem_defendedPrefixWordsOf {cap : Fin 3 → ℕ} {start L : Fin 3} {a : ℕ}
    (w : List (Fin 3)) (c : Fin 3) (hw : w ++ [c] ∈ defendedPrefixWordsOf cap start L a)
    (hlen : (prefixRoot start a).length ≤ w.length) :
    w ∈ defendedPrefixWordsOf cap start L a := by
  rw [mem_defendedPrefixWordsOf_iff_isDefendedPrefixWord, isDefendedPrefixWord_iff] at hw ⊢
  rcases hw with heq | ⟨hroot_wc, _, hne_wc, hstrict_wc⟩
  · have hlen_eq := congrArg List.length heq
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen_eq; omega
  · have hroot_w : prefixRoot start a <+: w := prefix_of_prefix_append_singleton hroot_wc hlen
    have hw_ne : w ≠ w ++ [c] := fun h ↦ by simpa using congrArg List.length h
    have hL_w : letterFreq L w < cap L := hstrict_wc w hroot_w ⟨[c], rfl⟩ hw_ne
    refine Or.inr ⟨hroot_w, hL_w.le, fun i hi ↦ ?_, fun u hu_root hu_w hu_ne ↦ ?_⟩
    · exact lt_of_le_of_lt (letterFreq_mono_of_prefix ⟨[c], rfl⟩ i) (hne_wc i hi)
    · have hu_lt : u.length < w.length := strict_prefix_length_lt hu_w hu_ne
      refine hstrict_wc u hu_root (hu_w.trans ⟨[c], rfl⟩) fun h ↦ ?_
      have h1 := congrArg List.length h
      simp only [List.length_append, List.length_cons, List.length_nil] at h1; omega

/-- The prefix adjacency graph on `defendedPrefixWordsOf cap start L a` is a tree. -/
theorem isTree_defendedPrefixGraph (cap : Fin 3 → ℕ) (start L : Fin 3) (a : ℕ) :
    (SimpleGraph.prefixTreeGraph (defendedPrefixWordsOf cap start L a)).IsTree :=
  SimpleGraph.isTree_prefixTreeGraph (defendedPrefixWordsOf cap start L a) (prefixRoot start a)
    (root_mem_defendedPrefixWordsOf cap start L a)
    (fun _ hw ↦ prefixRoot_prefix_of_mem_defendedPrefixWordsOf hw)
    (fun w c hw hlen ↦ drop_mem_defendedPrefixWordsOf w c hw hlen)

/-- Finite set of leaf words of the defended-prefix tree rooted at `prefixRoot start a`. -/
noncomputable def defendedPrefixLeavesOf (cap : Fin 3 → ℕ) (start L : Fin 3) (a : ℕ) :
    Finset (List (Fin 3)) :=
  ((isTree_defendedPrefixGraph cap start L a).leavesFinset
    ⟨prefixRoot start a, root_mem_defendedPrefixWordsOf cap start L a⟩).map
    ⟨Subtype.val, Subtype.val_injective⟩

theorem defendedPrefixLeavesOf_def (cap : Fin 3 → ℕ) (start L : Fin 3) (a : ℕ) :
    defendedPrefixLeavesOf cap start L a =
      ((isTree_defendedPrefixGraph cap start L a).leavesFinset
        ⟨prefixRoot start a, root_mem_defendedPrefixWordsOf cap start L a⟩).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by rfl

theorem defendedPrefixLeavesOf_nonempty (cap : Fin 3 → ℕ) (start L : Fin 3) (a : ℕ) :
    (defendedPrefixLeavesOf cap start L a).Nonempty := by
  rw [defendedPrefixLeavesOf_def]
  exact ((isTree_defendedPrefixGraph cap start L a).leavesFinset_nonempty
    ⟨prefixRoot start a, root_mem_defendedPrefixWordsOf cap start L a⟩).map

/-- Unconditional leaf characterization: a word lies in `defendedPrefixLeavesOf` if and only if
it lies in `defendedPrefixWordsOf` and has no one-letter extension in `defendedPrefixWordsOf`. -/
theorem mem_defendedPrefixLeavesOf_iff_forall_append_notMem {cap : Fin 3 → ℕ} {start L : Fin 3}
    {a : ℕ} {w : List (Fin 3)} :
    w ∈ defendedPrefixLeavesOf cap start L a ↔
      w ∈ defendedPrefixWordsOf cap start L a ∧
        ∀ c : Fin 3, w ++ [c] ∉ defendedPrefixWordsOf cap start L a := by
  have hleaf_iff := SimpleGraph.isLeaf_prefixTreeGraph_iff
    (defendedPrefixWordsOf cap start L a) (prefixRoot start a)
    (root_mem_defendedPrefixWordsOf cap start L a)
    (fun _ hw ↦ prefixRoot_prefix_of_mem_defendedPrefixWordsOf hw)
    (fun w' c hw' hlen ↦ drop_mem_defendedPrefixWordsOf w' c hw' hlen)
  rw [defendedPrefixLeavesOf_def, Finset.mem_map]
  refine ⟨fun ⟨u, hu, hval⟩ ↦ ?_, fun ⟨hw, hno⟩ ↦ ⟨⟨w, hw⟩, ?_, rfl⟩⟩
  · subst hval; rw [SimpleGraph.IsTree.mem_leavesFinset_iff] at hu
    exact ⟨u.2, (hleaf_iff u).mp hu⟩
  · rw [SimpleGraph.IsTree.mem_leavesFinset_iff]; exact (hleaf_iff ⟨w, hw⟩).mpr hno

/-- Under positive capacities and `a < cap start`, `defendedPrefixWordsOf` consists precisely of
extensions of `prefixRoot start a` where non-leading rays stay strictly below capacity and the
leading ray stays strictly below capacity on all proper prefixes above the root. -/
theorem mem_defendedPrefixWordsOf_iff {cap : Fin 3 → ℕ} {start L : Fin 3} {a : ℕ}
    (hcap : ∀ i : Fin 3, 0 < cap i) (ha : a < cap start) {w : List (Fin 3)} :
    w ∈ defendedPrefixWordsOf cap start L a ↔
      prefixRoot start a <+: w ∧ letterFreq L w ≤ cap L ∧
        (∀ i : Fin 3, i ≠ L → letterFreq i w < cap i) ∧
        (∀ u : List (Fin 3), prefixRoot start a <+: u → u <+: w → u ≠ w →
          letterFreq L u < cap L) := by
  rw [mem_defendedPrefixWordsOf_iff_isDefendedPrefixWord, isDefendedPrefixWord_iff]
  refine ⟨fun h ↦ ?_, Or.inr⟩
  rcases h with rfl | h
  · refine ⟨List.prefix_rfl, ?_, fun i hi ↦ ?_, fun u hru hur hne ↦ ?_⟩
    · simp only [letterFreq_prefixRoot]; split_ifs with hL; exacts [hL ▸ ha.le, Nat.zero_le _]
    · simp only [letterFreq_prefixRoot]; split_ifs with hs; exacts [hs ▸ ha, hcap i]
    · have h1 := hru.length_le; have h2 := strict_prefix_length_lt hur hne; omega
  · exact h

/-- Exact leaf characterization under positive capacities and `a < cap start`: a word in
`defendedPrefixWordsOf` is a leaf if and only if its leading-ray frequency equals `cap L`. -/
theorem mem_defendedPrefixLeavesOf_iff {cap : Fin 3 → ℕ} {start L : Fin 3} {a : ℕ}
    (hcap : ∀ i : Fin 3, 0 < cap i) (ha : a < cap start) {w : List (Fin 3)} :
    w ∈ defendedPrefixLeavesOf cap start L a ↔
      w ∈ defendedPrefixWordsOf cap start L a ∧ letterFreq L w = cap L := by
  rw [mem_defendedPrefixLeavesOf_iff_forall_append_notMem]
  refine ⟨fun ⟨hw, hno⟩ ↦ ⟨hw, ?_⟩, fun ⟨hw, hL_eq⟩ ↦ ⟨hw, fun c hwc ↦ ?_⟩⟩
  · obtain ⟨hroot, hL_le, hne, hstrict⟩ := (mem_defendedPrefixWordsOf_iff hcap ha).mp hw
    by_contra hL_ne
    have hL_lt : letterFreq L w < cap L := lt_of_le_of_ne hL_le hL_ne
    refine hno L ((mem_defendedPrefixWordsOf_iff hcap ha).mpr
      ⟨hroot.trans ⟨[L], rfl⟩, ?_, fun i hi ↦ by simpa [hi.symm] using hne i hi,
        fun u hu_root hu_wL hu_ne ↦ ?_⟩)
    · simp only [letterFreq_append, letterFreq_cons, letterFreq_nil, ↓reduceIte, zero_add]; omega
    · have hu_lt : u.length < (w ++ [L]).length := strict_prefix_length_lt hu_wL hu_ne
      simp only [List.length_append, List.length_cons, List.length_nil] at hu_lt
      have hu_w : u <+: w := prefix_of_prefix_append_singleton hu_wL (by omega)
      exact if hu_eq : u = w then hu_eq ▸ hL_lt else hstrict u hu_root hu_w hu_eq
  · obtain ⟨_, _, _, hstrict⟩ := (mem_defendedPrefixWordsOf_iff hcap ha).mp hwc
    have hw_root : prefixRoot start a <+: w := prefixRoot_prefix_of_mem_defendedPrefixWordsOf hw
    have hw_ne : w ≠ w ++ [c] := fun h ↦ by simpa using congrArg List.length h
    have hlt : letterFreq L w < cap L := hstrict w hw_root ⟨[c], rfl⟩ hw_ne
    omega

theorem mem_defendedPrefixWordsOf_of_mem_leaves {cap : Fin 3 → ℕ} {start L : Fin 3} {a : ℕ}
    {ℓ : List (Fin 3)} (hℓ : ℓ ∈ defendedPrefixLeavesOf cap start L a) :
    ℓ ∈ defendedPrefixWordsOf cap start L a :=
  (mem_defendedPrefixLeavesOf_iff_forall_append_notMem.mp hℓ).1

theorem prefixRoot_prefix_of_mem_defendedPrefixLeavesOf {cap : Fin 3 → ℕ} {start L : Fin 3}
    {a : ℕ} {ℓ : List (Fin 3)} (hℓ : ℓ ∈ defendedPrefixLeavesOf cap start L a) :
    prefixRoot start a <+: ℓ :=
  prefixRoot_prefix_of_mem_defendedPrefixWordsOf (mem_defendedPrefixWordsOf_of_mem_leaves hℓ)

theorem le_length_of_mem_defendedPrefixLeavesOf {cap : Fin 3 → ℕ} {start L : Fin 3} {a : ℕ}
    {ℓ : List (Fin 3)} (hℓ : ℓ ∈ defendedPrefixLeavesOf cap start L a) : a ≤ ℓ.length := by
  simpa using (prefixRoot_prefix_of_mem_defendedPrefixLeavesOf hℓ).length_le

theorem letterFreq_leading_of_mem_defendedPrefixLeavesOf {cap : Fin 3 → ℕ} {start L : Fin 3}
    {a : ℕ} (hcap : ∀ i : Fin 3, 0 < cap i) (ha : a < cap start) {ℓ : List (Fin 3)}
    (hℓ : ℓ ∈ defendedPrefixLeavesOf cap start L a) : letterFreq L ℓ = cap L :=
  ((mem_defendedPrefixLeavesOf_iff hcap ha).mp hℓ).2

theorem letterFreq_lt_of_mem_defendedPrefixLeavesOf {cap : Fin 3 → ℕ} {start L : Fin 3} {a : ℕ}
    (hcap : ∀ i : Fin 3, 0 < cap i) (ha : a < cap start) {ℓ : List (Fin 3)}
    (hℓ : ℓ ∈ defendedPrefixLeavesOf cap start L a) {i : Fin 3} (hi : i ≠ L) :
    letterFreq i ℓ < cap i :=
  ((mem_defendedPrefixWordsOf_iff hcap ha).mp
    ((mem_defendedPrefixLeavesOf_iff hcap ha).mp hℓ).1).2.2.1 i hi

theorem length_lt_sum_cap_of_mem_defendedPrefixLeavesOf {cap : Fin 3 → ℕ} {start L : Fin 3}
    {a : ℕ} (hcap : ∀ i : Fin 3, 0 < cap i) (ha : a < cap start) {ℓ : List (Fin 3)}
    (hℓ : ℓ ∈ defendedPrefixLeavesOf cap start L a) : ℓ.length < ∑ i : Fin 3, cap i := by
  rw [← sum_letterFreq]
  refine Finset.sum_lt_sum (fun i _ ↦ if hi : i = L
      then hi ▸ (letterFreq_leading_of_mem_defendedPrefixLeavesOf hcap ha hℓ).le
      else (letterFreq_lt_of_mem_defendedPrefixLeavesOf hcap ha hℓ hi).le)
    ⟨L + 1, Finset.mem_univ _,
      letterFreq_lt_of_mem_defendedPrefixLeavesOf hcap ha hℓ (by fin_cases L <;> decide)⟩

theorem length_le_sum_cap_of_mem_defendedPrefixLeavesOf {cap : Fin 3 → ℕ} {start L : Fin 3}
    {a : ℕ} (hcap : ∀ i : Fin 3, 0 < cap i) (ha : a < cap start) {ℓ : List (Fin 3)}
    (hℓ : ℓ ∈ defendedPrefixLeavesOf cap start L a) : ℓ.length ≤ ∑ i : Fin 3, cap i :=
  (length_lt_sum_cap_of_mem_defendedPrefixLeavesOf hcap ha hℓ).le

theorem letterFreq_lt_of_strict_prefix_of_mem_defendedPrefixLeavesOf {cap : Fin 3 → ℕ}
    {start L : Fin 3} {a : ℕ} (hcap : ∀ i : Fin 3, 0 < cap i) (ha : a < cap start)
    {ℓ : List (Fin 3)} (hℓ : ℓ ∈ defendedPrefixLeavesOf cap start L a) {u : List (Fin 3)}
    (hroot : prefixRoot start a <+: u) (hpref : u <+: ℓ) (hne : u ≠ ℓ) (i : Fin 3) :
    letterFreq i u < cap i := by
  obtain ⟨_, _, hne_L, hstrict⟩ := (mem_defendedPrefixWordsOf_iff hcap ha).mp
    ((mem_defendedPrefixLeavesOf_iff hcap ha).mp hℓ).1
  exact if hi : i = L then hi ▸ hstrict u hroot hpref hne
    else lt_of_le_of_lt (letterFreq_mono_of_prefix hpref i) (hne_L i hi)

/-! ### Red/Blue Edge Counts, Leaf Weights, and Weighted Kraft Bound -/

/-- Number of red edges (deletions from the leading ray `L`) along the path after position `a`. -/
def redCount (a : ℕ) (L : Fin 3) (w : List (Fin 3)) : ℕ := (w.drop a).count L
theorem redCount_def (a : ℕ) (L : Fin 3) (w : List (Fin 3)) :
    redCount a L w = (w.drop a).count L := by rfl

/-- Number of blue edges (deletions from non-leading rays) along the path after position `a`. -/
def blueCount (a : ℕ) (L : Fin 3) (w : List (Fin 3)) : ℕ := ((w.drop a).filter (· ≠ L)).length
theorem blueCount_def (a : ℕ) (L : Fin 3) (w : List (Fin 3)) :
    blueCount a L w = ((w.drop a).filter (· ≠ L)).length := by rfl

/-- Step weight assigning `1 / 2` to the leading ray `L` and `1 / 4` to non-leading rays. -/
noncomputable def edgeLetterWeight (L c : Fin 3) : ℝ := if c = L then 1 / 2 else 1 / 4
theorem edgeLetterWeight_def (L c : Fin 3) :
    edgeLetterWeight L c = if c = L then 1 / 2 else 1 / 4 := by rfl
theorem edgeLetterWeight_self (L : Fin 3) : edgeLetterWeight L L = 1 / 2 := by
  simp [edgeLetterWeight_def]
theorem edgeLetterWeight_of_ne {L c : Fin 3} (h : c ≠ L) : edgeLetterWeight L c = 1 / 4 := by
  simp [edgeLetterWeight_def, h]
theorem edgeLetterWeight_pos (L c : Fin 3) : 0 < edgeLetterWeight L c := by
  rw [edgeLetterWeight_def]; split_ifs <;> norm_num
theorem edgeLetterWeight_nonneg (L c : Fin 3) : 0 ≤ edgeLetterWeight L c :=
  (edgeLetterWeight_pos L c).le

/-- Outgoing edge weights across the three-letter alphabet sum to `1`. -/
theorem sum_edgeLetterWeight (L : Fin 3) : ∑ c : Fin 3, edgeLetterWeight L c = 1 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  fin_cases L <;> norm_num [edgeLetterWeight_def]

/-- Path weight `2^{-R(w)} 4^{-B(w)}` assigned to `w` relative to `a` and leading ray `L`. -/
noncomputable def leafWeight (a : ℕ) (L : Fin 3) (w : List (Fin 3)) : ℝ :=
  (2 : ℝ)⁻¹ ^ redCount a L w * (4 : ℝ)⁻¹ ^ blueCount a L w
theorem leafWeight_def (a : ℕ) (L : Fin 3) (w : List (Fin 3)) :
    leafWeight a L w = (2 : ℝ)⁻¹ ^ redCount a L w * (4 : ℝ)⁻¹ ^ blueCount a L w := by rfl
theorem leafWeight_pos (a : ℕ) (L : Fin 3) (w : List (Fin 3)) : 0 < leafWeight a L w := by
  rw [leafWeight_def]; positivity
theorem leafWeight_nonneg (a : ℕ) (L : Fin 3) (w : List (Fin 3)) : 0 ≤ leafWeight a L w :=
  (leafWeight_pos a L w).le

private theorem count_add_length_filter_ne (L : Fin 3) (l : List (Fin 3)) :
    l.count L + (l.filter (· ≠ L)).length = l.length := by
  induction l with
  | nil => simp
  | cons c tail ih =>
    by_cases h : c = L
    · subst h
      have hf : ((c :: tail).filter (· ≠ c)).length = (tail.filter (· ≠ c)).length := by simp
      have hc : (c :: tail).count c = tail.count c + 1 := by simp
      rw [hc, hf, List.length_cons]; omega
    · have hf : ((c :: tail).filter (· ≠ L)).length = (tail.filter (· ≠ L)).length + 1 := by
        simp [h]
      have hc : (c :: tail).count L = tail.count L := by simp [h]
      rw [hc, hf, List.length_cons]; omega

/-- For any word of length at least `a`, the red and blue edge counts sum to `w.length - a`. -/
theorem redCount_add_blueCount {a : ℕ} {L : Fin 3} {w : List (Fin 3)} (haw : a ≤ w.length) :
    redCount a L w + blueCount a L w = w.length - a := by
  rw [redCount_def, blueCount_def, count_add_length_filter_ne]
  have hsplit : (w.take a).length + (w.drop a).length = w.length := by
    rw [← List.length_append, List.take_append_drop]
  rw [List.length_take_of_le haw] at hsplit; omega

theorem leafWeight_eq_inv_two_pow (a : ℕ) (L : Fin 3) (w : List (Fin 3)) :
    leafWeight a L w = (2 : ℝ)⁻¹ ^ (redCount a L w + 2 * blueCount a L w) := by
  have h4 : (4 : ℝ)⁻¹ = (2 : ℝ)⁻¹ ^ 2 := by norm_num
  rw [leafWeight_def, h4, ← pow_mul, ← pow_add]

theorem leafWeight_eq_inv_two_pow_length {a : ℕ} {L : Fin 3} {w : List (Fin 3)}
    (haw : a ≤ w.length) :
    leafWeight a L w = (2 : ℝ)⁻¹ ^ (w.length - a + blueCount a L w) := by
  have hrb := redCount_add_blueCount (L := L) haw; rw [leafWeight_eq_inv_two_pow]; congr 1; omega

/-- The blue edge count after position `a` is bounded by the total frequency of non-leading
letters in `w`. -/
theorem blueCount_le_sum_letterFreq_ne (a : ℕ) (L : Fin 3) (w : List (Fin 3)) :
    blueCount a L w ≤ ∑ i ∈ Finset.univ.erase L, letterFreq i w := by
  have hdrop_eq : blueCount a L w = ∑ i ∈ Finset.univ.erase L, letterFreq i (w.drop a) := by
    have h1 := count_add_length_filter_ne L (w.drop a); have h2 := sum_letterFreq (w.drop a)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ L)] at h2
    rw [blueCount_def]; rw [← letterFreq_def] at h1; omega
  rw [hdrop_eq]; refine Finset.sum_le_sum fun i _ ↦ ?_
  conv_rhs => rw [← List.take_append_drop a w, letterFreq_append]
  omega

/-- Product of `edgeLetterWeight L` along `w.drop a` equals `leafWeight a L w`. -/
theorem prod_map_edgeLetterWeight (a : ℕ) (L : Fin 3) (w : List (Fin 3)) :
    ((w.drop a).map (edgeLetterWeight L)).prod = leafWeight a L w := by
  rw [leafWeight_def, redCount_def, blueCount_def]; generalize w.drop a = l
  induction l with
  | nil => simp
  | cons c tail ih =>
    by_cases h : c = L
    · subst h
      have hf : ((c :: tail).filter (· ≠ c)).length = (tail.filter (· ≠ c)).length := by simp
      have hc : (c :: tail).count c = tail.count c + 1 := by simp
      rw [List.map_cons, List.prod_cons, edgeLetterWeight_self, ih, hf, hc, pow_succ]
      norm_num; ring
    · have hf : ((c :: tail).filter (· ≠ L)).length = (tail.filter (· ≠ L)).length + 1 := by
        simp [h]
      have hc : (c :: tail).count L = tail.count L := by simp [h]
      rw [List.map_cons, List.prod_cons, edgeLetterWeight_of_ne h, ih, hf, hc, pow_succ]
      norm_num; ring

/-- Weighted Kraft inequality on the leaves of the defended-prefix tree: the sum of
`leafWeight a L ℓ` over `ℓ ∈ defendedPrefixLeavesOf cap start L a` is at most `1`. -/
theorem sum_defendedPrefixLeavesOf_leafWeight_le_one
    (cap : Fin 3 → ℕ) (start L : Fin 3) (a : ℕ) :
    ∑ ℓ ∈ defendedPrefixLeavesOf cap start L a, leafWeight a L ℓ ≤ 1 := by
  rw [defendedPrefixLeavesOf_def, Finset.sum_map]; dsimp only [Function.Embedding.coeFn_mk]
  have hterm : ∀ u ∈ (isTree_defendedPrefixGraph cap start L a).leavesFinset
      ⟨prefixRoot start a, root_mem_defendedPrefixWordsOf cap start L a⟩,
      leafWeight a L u.1 = ((u.1.drop (prefixRoot start a).length).map (edgeLetterWeight L)).prod :=
    fun u _ ↦ by rw [length_prefixRoot, prod_map_edgeLetterWeight]
  rw [Finset.sum_congr rfl hterm]
  exact SimpleGraph.sum_leavesFinset_prefixTreeGraph_letter_le_one
    (defendedPrefixWordsOf cap start L a) (prefixRoot start a)
    (root_mem_defendedPrefixWordsOf cap start L a)
    (fun _ hw ↦ prefixRoot_prefix_of_mem_defendedPrefixWordsOf hw)
    (fun w c hw hlen ↦ drop_mem_defendedPrefixWordsOf w c hw hlen)
    (edgeLetterWeight L) (edgeLetterWeight_nonneg L) (sum_edgeLetterWeight L).le

/-! ### Stopping-Time Prefix Extraction for Full Words -/

private theorem not_lt_stopping_length {cap : Fin 3 → ℕ} {start L₁ L₂ : Fin 3} {a : ℕ}
    (hcap : ∀ i : Fin 3, 0 < cap i) (ha : a < cap start) {w ℓ₁ ℓ₂ : List (Fin 3)}
    (hℓ₁ : ℓ₁ ∈ defendedPrefixLeavesOf cap start L₁ a) (hp₁ : ℓ₁ <+: w)
    (hℓ₂ : ℓ₂ ∈ defendedPrefixLeavesOf cap start L₂ a) (hp₂ : ℓ₂ <+: w)
    (hlt : ℓ₁.length < ℓ₂.length) : False := by
  have h12 : ℓ₁ <+: ℓ₂ := by
    rw [← prefix_eq_take hp₁, ← prefix_eq_take hp₂, ← Nat.min_eq_left hlt.le, ← List.take_take]
    exact List.take_prefix _ _
  have hlt_cap := letterFreq_lt_of_strict_prefix_of_mem_defendedPrefixLeavesOf hcap ha hℓ₂
    (prefixRoot_prefix_of_mem_defendedPrefixLeavesOf hℓ₁) h12
    (fun h ↦ hlt.ne (congrArg List.length h)) L₁
  have heq_cap := letterFreq_leading_of_mem_defendedPrefixLeavesOf hcap ha hℓ₁
  omega

/-- Uniqueness of the stopping-time leading ray and leaf prefix for any word `w`. -/
theorem stopping_prefix_unique {cap : Fin 3 → ℕ} {start L₁ L₂ : Fin 3} {a : ℕ}
    (hcap : ∀ i : Fin 3, 0 < cap i) (ha : a < cap start) {w ℓ₁ ℓ₂ : List (Fin 3)}
    (hℓ₁ : ℓ₁ ∈ defendedPrefixLeavesOf cap start L₁ a) (hp₁ : ℓ₁ <+: w)
    (hℓ₂ : ℓ₂ ∈ defendedPrefixLeavesOf cap start L₂ a) (hp₂ : ℓ₂ <+: w) :
    L₁ = L₂ ∧ ℓ₁ = ℓ₂ := by
  have hlen_eq : ℓ₁.length = ℓ₂.length := by
    rcases lt_trichotomy ℓ₁.length ℓ₂.length with hlt | heq | hgt
    · exact absurd hlt (not_lt_stopping_length hcap ha hℓ₁ hp₁ hℓ₂ hp₂)
    · exact heq
    · exact absurd hgt (not_lt_stopping_length hcap ha hℓ₂ hp₂ hℓ₁ hp₁)
  have hℓ_eq : ℓ₁ = ℓ₂ := by rw [← prefix_eq_take hp₁, ← prefix_eq_take hp₂, hlen_eq]
  refine ⟨?_, hℓ_eq⟩
  by_contra hL_ne; rw [hℓ_eq] at hℓ₁
  have heq_cap := letterFreq_leading_of_mem_defendedPrefixLeavesOf hcap ha hℓ₁
  have hlt_cap := letterFreq_lt_of_mem_defendedPrefixLeavesOf hcap ha hℓ₂ hL_ne
  omega

/-- Every full simplified word `w` starting with `prefixRoot start a` and containing `cap i`
occurrences of each letter `i` admits a stopping-time ray `L` and leaf prefix
`ℓ ∈ defendedPrefixLeavesOf cap start L a` with `ℓ <+: w`. -/
theorem exists_stopping_prefix {cap : Fin 3 → ℕ} {start : Fin 3} {a : ℕ}
    (hcap : ∀ i : Fin 3, 0 < cap i) (ha : a < cap start) {w : List (Fin 3)}
    (hroot : prefixRoot start a <+: w) (hfull : ∀ i : Fin 3, letterFreq i w = cap i) :
    ∃ L : Fin 3, ∃ ℓ ∈ defendedPrefixLeavesOf cap start L a, ℓ <+: w := by
  classical
  have hex : ∃ k : ℕ, ∃ i : Fin 3, cap i ≤ letterFreq i (w.take k) :=
    ⟨w.length, 0, by simp [hfull 0]⟩
  let k₀ : ℕ := Nat.find hex
  have hk₀_spec : ∃ i : Fin 3, cap i ≤ letterFreq i (w.take k₀) := Nat.find_spec hex
  have hk₀_le : k₀ ≤ w.length := Nat.find_min' hex ⟨0, by simp [hfull 0]⟩
  have hk₀_min : ∀ m < k₀, ∀ i : Fin 3, letterFreq i (w.take m) < cap i := fun m hm i ↦ by
    by_contra hnot; exact Nat.find_min hex hm ⟨i, Nat.le_of_not_lt hnot⟩
  have htake_a : w.take a = prefixRoot start a := by
    simpa [length_prefixRoot] using prefix_eq_take hroot
  have ha_lt_k₀ : a < k₀ := by
    by_contra hle; obtain ⟨i, hi⟩ := hk₀_spec
    have hpref_ka : w.take k₀ <+: prefixRoot start a := by
      rw [← htake_a, ← Nat.min_eq_left (Nat.le_of_not_lt hle), ← List.take_take]
      exact List.take_prefix _ _
    have hle_root := letterFreq_mono_of_prefix hpref_ka i
    rw [letterFreq_prefixRoot] at hle_root; split_ifs at hle_root with hs
    · subst hs; omega
    · have := hcap i; omega
  have hk₀_pos : 0 < k₀ := Nat.lt_of_le_of_lt (Nat.zero_le a) ha_lt_k₀
  have hpred_lt_len : k₀ - 1 < w.length := by omega
  let L : Fin 3 := w[k₀ - 1]
  have htake_step : w.take k₀ = w.take (k₀ - 1) ++ [L] := by
    rw [(Nat.sub_add_cancel hk₀_pos).symm, List.take_add_one,
      List.getElem?_eq_getElem hpred_lt_len]; rfl
  have hpred_lt_cap : ∀ i : Fin 3, letterFreq i (w.take (k₀ - 1)) < cap i :=
    hk₀_min (k₀ - 1) (by omega)
  have hne_L : ∀ i : Fin 3, i ≠ L → letterFreq i (w.take k₀) < cap i := fun i hi ↦ by
    simpa [htake_step, hi.symm] using hpred_lt_cap i
  have hL_eq : letterFreq L (w.take k₀) = cap L := by
    obtain ⟨i, hi⟩ := hk₀_spec
    by_cases hiL : i = L
    · subst hiL; have hlt := hpred_lt_cap L
      simp only [htake_step, letterFreq_append, letterFreq_cons, letterFreq_nil, ↓reduceIte,
        zero_add] at hi ⊢; omega
    · exact absurd hi (not_le_of_gt (hne_L i hiL))
  refine ⟨L, w.take k₀, (mem_defendedPrefixLeavesOf_iff hcap ha).mpr
    ⟨(mem_defendedPrefixWordsOf_iff hcap ha).mpr ⟨?_, hL_eq.le, hne_L, ?_⟩, hL_eq⟩,
    List.take_prefix k₀ w⟩
  · rw [← htake_a, ← Nat.min_eq_left ha_lt_k₀.le, ← List.take_take]; exact List.take_prefix _ _
  · intro u _ hu_pref hu_ne
    have hu_len_lt : u.length < (w.take k₀).length := strict_prefix_length_lt hu_pref hu_ne
    rw [List.length_take_of_le hk₀_le] at hu_len_lt
    have h1 : (w.take k₀).take u.length = u := prefix_eq_take hu_pref
    rw [List.take_take, Nat.min_eq_left hu_len_lt.le] at h1
    exact h1 ▸ hk₀_min u.length hu_len_lt L

/-- Existence and uniqueness of the stopping-time pair `(L, ℓ)` for any full word `w` starting
with `prefixRoot start a`. -/
theorem exists_unique_stopping_prefix {cap : Fin 3 → ℕ} {start : Fin 3} {a : ℕ}
    (hcap : ∀ i : Fin 3, 0 < cap i) (ha : a < cap start) {w : List (Fin 3)}
    (hroot : prefixRoot start a <+: w) (hfull : ∀ i : Fin 3, letterFreq i w = cap i) :
    ∃! p : Fin 3 × List (Fin 3),
      p.2 ∈ defendedPrefixLeavesOf cap start p.1 a ∧ p.2 <+: w := by
  obtain ⟨L, ℓ, hℓ, hp⟩ := exists_stopping_prefix hcap ha hroot hfull
  exact ⟨(L, ℓ), ⟨hℓ, hp⟩, fun ⟨L', ℓ'⟩ ⟨hℓ', hp'⟩ ↦
    Prod.ext (stopping_prefix_unique hcap ha hℓ' hp' hℓ hp).1
      (stopping_prefix_unique hcap ha hℓ' hp' hℓ hp).2⟩

/-! ### Concrete Intended-Domain Witness -/

/-- Concrete witness on capacities `![3, 2, 2]`, initial block `0`, truncation count `1`, and
leading ray `2`: the word `[0, 2, 2]` is a leaf of weight `1 / 4`, the leaf set is nonempty,
and the total leaf weight lies in `(0, 1]`. -/
theorem witness_defendedPrefixTree_7_1_3 :
    let cap : Fin 3 → ℕ := ![3, 2, 2]
    ([0, 2, 2] : List (Fin 3)) ∈ defendedPrefixLeavesOf cap 0 2 1 ∧
      leafWeight 1 2 [0, 2, 2] = 1 / 4 ∧
      (defendedPrefixLeavesOf cap 0 2 1).Nonempty ∧
      0 < ∑ ℓ ∈ defendedPrefixLeavesOf cap 0 2 1, leafWeight 1 2 ℓ ∧
      ∑ ℓ ∈ defendedPrefixLeavesOf cap 0 2 1, leafWeight 1 2 ℓ ≤ 1 := by
  intro cap
  have hcap : ∀ i : Fin 3, 0 < cap i := fun i ↦ by fin_cases i <;> decide
  have ha : 1 < cap 0 := by decide
  have hmem : ([0, 2, 2] : List (Fin 3)) ∈ defendedPrefixLeavesOf cap 0 2 1 := by
    rw [mem_defendedPrefixLeavesOf_iff hcap ha, mem_defendedPrefixWordsOf_iff hcap ha]
    refine ⟨⟨⟨[2, 2], rfl⟩, by decide, fun i hi ↦ ?_, ?_⟩, by decide⟩
    · fin_cases i <;> first | decide | exact absurd rfl hi
    · rw [strict_prefix_forall_iff_range]; decide
  have hw : leafWeight 1 2 [0, 2, 2] = 1 / 4 := by
    have hr : redCount 1 2 [0, 2, 2] = 2 := by decide
    have hb : blueCount 1 2 [0, 2, 2] = 0 := by decide
    rw [leafWeight_def, hr, hb]; norm_num
  have hpos : 0 < ∑ ℓ ∈ defendedPrefixLeavesOf cap 0 2 1, leafWeight 1 2 ℓ :=
    Finset.sum_pos (fun ℓ _ ↦ leafWeight_pos 1 2 ℓ) ⟨[0, 2, 2], hmem⟩
  exact ⟨hmem, hw, ⟨[0, 2, 2], hmem⟩, hpos, sum_defendedPrefixLeavesOf_leafWeight_le_one cap 0 2 1⟩

end Papers.arxiv_2609_13122
