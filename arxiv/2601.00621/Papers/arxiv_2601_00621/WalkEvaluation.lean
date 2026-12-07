module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenqian Zhang, "Some lemmas on spectral
   radius of graphs: including an application", arXiv:2601.00621 (v3),
   https://arxiv.org/abs/2601.00621. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2601_00621.Defs
import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Path Walk-Shift Identities and Crossing Walk Generating Series Bounds

This module formalizes the combinatorial walk-shift identities, binomial partial-sum estimates,
infinite-path reflection inequalities on `SimpleGraph.hasse ℤ`, and generating series upper bounds
for two-vertex crossing walk counts on finite paths from Section 3 of Wenqian Zhang's
*Some lemmas on spectral radius of graphs: including an application* (`arXiv:2601.00621v3`).

## Main declarations

- `Papers.«arxiv-2601.00621».walkCount_pathGraph_sum_eq_add_crossing`,
  `Papers.«arxiv-2601.00621».walkCount_pathGraph_sum_sub`: exact walk-count difference between
  $P_{n_1} \cup P_{n_2}$ and $P_{n_1 - 1} \cup P_{n_2 + 1}$ in terms of two-vertex crossing walks.
- `Papers.«arxiv-2601.00621».crossingWalkCount_pathGraph_zero_anti`,
  `Papers.«arxiv-2601.00621».crossingWalkCount_pathGraph_mono`,
  `Papers.«arxiv-2601.00621».dist_pathGraph`,
  `Papers.«arxiv-2601.00621».crossingWalkCount_pathGraph_self_length_eq_two`,
  `Papers.«arxiv-2601.00621».two_le_crossingWalkCount_pathGraph_succ`,
  `Papers.«arxiv-2601.00621».walkCount_pathGraph_le`: monotonicity, distance, degree bound, and
  minimal-length evaluations for `crossingWalkCount` on `SimpleGraph.pathGraph`.
- `Papers.«arxiv-2601.00621».sum_choose_le_five_div_four`: upper bound
  $\sum_{k=0}^{\ell} \binom{n}{k} \le \frac{5}{4} \frac{n^\ell}{\ell!}$ for $n \ge 4\ell$.
- `Papers.«arxiv-2601.00621».startCrossingWalkCount_hasse_int_between_le`: comparison of interior
  starting crossing walk counts on `SimpleGraph.hasse ℤ` against exterior reflected starts.
- `Papers.«arxiv-2601.00621».summable_crossingWalkCount_pathGraph`,
  `Papers.«arxiv-2601.00621».crossingWalkCount_series_pathGraph_le`,
  `Papers.«arxiv-2601.00621».crossingWalkCount_series_pathGraph_zero_le`,
  `Papers.«arxiv-2601.00621».summable_crossingWalkCount_of_iso_pathGraph`,
  `Papers.«arxiv-2601.00621».crossingWalkCount_series_le_of_iso_pathGraph`: summability and upper
  bounds on $\sum_{s \ge 1} W^s_{u,v}(G) / x^s$ for vertices at distance $\ell \ge 2$ in paths.

## Source correspondence

Corresponds to Section 3 (lines 178–294) of
`Lemmas_on_spectral_radius.tex` (`arXiv:2601.00621v3`):
- Lines 182–196 (`\label{w-difference}`): `walkCount_pathGraph_sum_eq_add_crossing` and
  `walkCount_pathGraph_sum_sub`, proved for all `n₂ + 2 ≤ n₁` (including `n₂ = 0`).
- Lines 203–204 (Fact 1): `sum_choose_le_five_div_four`.
- Lines 224–237 (Claim 1): `startCrossingWalkCount_hasse_int_between_le`.
- Lines 206–293 (`\label{w-evaluation}`): `crossingWalkCount_series_pathGraph_le`,
  `crossingWalkCount_series_pathGraph_zero_le`, `summable_crossingWalkCount_of_iso_pathGraph`,
  and `crossingWalkCount_series_le_of_iso_pathGraph`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_00621

open SimpleGraph Finset

/-! ### 1. Sign-List Model of Walks on `hasse ℤ` and `pathGraph n` -/

section WalkEncoding

private lemma walk_support_head? {V : Type*} {G : SimpleGraph V} {y z : V} (Q : G.Walk y z) :
    Q.support.head? = some y := by cases Q <;> rfl

private lemma walk_ext_support {V : Type*} {G : SimpleGraph V} :
    ∀ {y z : V} {Q₁ Q₂ : G.Walk y z}, Q₁.support = Q₂.support → Q₁ = Q₂
  | _, _, .nil, .nil, _ => rfl
  | _, _, .nil, .cons _ Q₂, h => by cases Q₂ <;> simp [Walk.support_cons] at h
  | _, _, .cons _ Q₁, .nil, h => by cases Q₁ <;> simp [Walk.support_cons] at h
  | _, _, .cons (v := u₁) _ Q₁, .cons (v := u₂) _ Q₂, h => by
    simp only [Walk.support_cons, List.cons.injEq] at h
    have hu : u₁ = u₂ := Option.some.inj (by
      rw [← walk_support_head? Q₁, ← walk_support_head? Q₂, h.2])
    subst hu; exact congrArg (Walk.cons _) (walk_ext_support h.2)

private lemma sigma_walk_ext {V : Type*} {G : SimpleGraph V} {y z₁ z₂ : V}
    {Q₁ : G.Walk y z₁} {Q₂ : G.Walk y z₂} (hz : z₁ = z₂) (hs : Q₁.support = Q₂.support) :
    (⟨z₁, Q₁⟩ : Σ z : V, G.Walk y z) = ⟨z₂, Q₂⟩ := by
  subst hz
  exact congrArg (fun q : G.Walk y z₁ ↦ (⟨z₁, q⟩ : Σ z : V, G.Walk y z)) (walk_ext_support hs)

private def stepInt (b : Bool) : ℤ := if b then 1 else -1
private lemma stepInt_not (b : Bool) : stepInt (!b) = -stepInt b := by cases b <;> rfl
private lemma adj_hasse_stepInt (y : ℤ) (b : Bool) : (hasse ℤ).Adj y (y + stepInt b) := by
  rw [adj_hasse_int_iff]; cases b <;> [right; left] <;> simp [stepInt]

private def endPos (y : ℤ) : List Bool → ℤ
  | [] => y
  | b :: s => endPos (y + stepInt b) s

private def traj (y : ℤ) : List Bool → List ℤ
  | [] => [y]
  | b :: s => y :: traj (y + stepInt b) s

private lemma start_mem_traj (y : ℤ) (s : List Bool) : y ∈ traj y s := by cases s <;> simp [traj]
private lemma traj_head? (y : ℤ) (s : List Bool) : (traj y s).head? = some y := by cases s <;> rfl
private lemma traj_length (y : ℤ) : ∀ s : List Bool, (traj y s).length = s.length + 1
  | [] => rfl
  | _ :: s => by simp [traj, traj_length _ s]

private lemma traj_injective (y : ℤ) : Function.Injective (traj y) := by
  intro s₁; induction s₁ generalizing y with
  | nil =>
    intro s₂ h; cases s₂ with
    | nil => rfl
    | cons _ t => have := congrArg List.length h; simp [traj, traj_length] at this
  | cons b₁ t₁ ih =>
    intro s₂ h; cases s₂ with
    | nil => have := congrArg List.length h; simp [traj, traj_length] at this
    | cons b₂ t₂ =>
      simp only [traj, List.cons.injEq, true_and] at h
      have hhd : y + stepInt b₁ = y + stepInt b₂ := Option.some.inj (by
        have h1 := traj_head? (y + stepInt b₁) t₁; have h2 := traj_head? (y + stepInt b₂) t₂
        rw [h] at h1; exact h1.symm.trans h2)
      have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> first | rfl | simp [stepInt] at hhd
      subst hb; exact congrArg (b₁ :: ·) (ih _ h)

private def toHasseWalk (y : ℤ) : (s : List Bool) → (hasse ℤ).Walk y (endPos y s)
  | [] => .nil
  | b :: s => .cons (adj_hasse_stepInt y b) (toHasseWalk (y + stepInt b) s)

private lemma toHasseWalk_length (y : ℤ) : ∀ s : List Bool, (toHasseWalk y s).length = s.length
  | [] => rfl
  | b :: s => by
    change (toHasseWalk (y + stepInt b) s).length + 1 = s.length + 1
    rw [toHasseWalk_length (y + stepInt b) s]

private lemma toHasseWalk_support (y : ℤ) : ∀ s : List Bool, (toHasseWalk y s).support = traj y s
  | [] => rfl
  | b :: s => by
    change y :: (toHasseWalk (y + stepInt b) s).support = y :: traj (y + stepInt b) s
    rw [toHasseWalk_support (y + stepInt b) s]

private def ofHasseWalk : ∀ {y z : ℤ}, (hasse ℤ).Walk y z → List Bool
  | _, _, .nil => []
  | y, _, .cons (v := w) _ Q => decide (w = y + 1) :: ofHasseWalk Q

private lemma ofHasseWalk_length : ∀ {y z : ℤ} (Q : (hasse ℤ).Walk y z),
    (ofHasseWalk Q).length = Q.length
  | _, _, .nil => rfl
  | _, _, .cons _ Q => by simp [ofHasseWalk, ofHasseWalk_length Q]

private lemma ofHasseWalk_step {y w : ℤ} (hadj : (hasse ℤ).Adj y w) :
    y + stepInt (decide (w = y + 1)) = w := by
  rcases adj_hasse_int_iff.mp hadj with h | h <;>
    by_cases h1 : w = y + 1 <;> simp [stepInt, h1] at h ⊢ <;> omega

private lemma ofHasseWalk_endPos : ∀ {y z : ℤ} (Q : (hasse ℤ).Walk y z),
    endPos y (ofHasseWalk Q) = z
  | _, _, .nil => rfl
  | _, _, .cons hadj Q => by simp [ofHasseWalk, endPos, ofHasseWalk_step hadj, ofHasseWalk_endPos Q]

private lemma ofHasseWalk_traj : ∀ {y z : ℤ} (Q : (hasse ℤ).Walk y z),
    traj y (ofHasseWalk Q) = Q.support
  | _, _, .nil => rfl
  | _, _, .cons hadj Q => by
    simp [ofHasseWalk, traj, ofHasseWalk_step hadj, ofHasseWalk_traj Q, Walk.support_cons]

private lemma ofHasseWalk_toHasseWalk (y : ℤ) :
    ∀ s : List Bool, ofHasseWalk (toHasseWalk y s) = s
  | [] => rfl
  | b :: s => by
    change decide (y + stepInt b = y + 1) :: ofHasseWalk (toHasseWalk (y + stepInt b) s) = b :: s
    rw [ofHasseWalk_toHasseWalk (y + stepInt b) s]; cases b <;> simp [stepInt]

private def consEmb (b : Bool) : List Bool ↪ List Bool :=
  ⟨fun s ↦ b :: s, fun _ _ h ↦ (List.cons.inj h).2⟩
private lemma consEmb_apply (b : Bool) (s : List Bool) : consEmb b s = b :: s := rfl
private def boolLists : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (boolLists n).map (consEmb true) ∪ (boolLists n).map (consEmb false)
private lemma mem_boolLists : ∀ {n : ℕ} {s : List Bool}, s ∈ boolLists n ↔ s.length = n
  | 0, s => by simp [boolLists]
  | n + 1, [] => by simp [boolLists, consEmb_apply]
  | n + 1, b :: s => by cases b <;> simp [boolLists, consEmb_apply, mem_boolLists]
private lemma disjoint_consEmb (N : ℕ) :
    Disjoint ((boolLists N).map (consEmb true)) ((boolLists N).map (consEmb false)) := by
  rw [Finset.disjoint_left]; intro s h1 h2; simp only [Finset.mem_map, consEmb_apply] at h1 h2
  rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
private lemma card_boolLists (N : ℕ) : (boolLists N).card = 2 ^ N := by
  induction N with | zero => simp [boolLists] | succ N ih =>
    rw [boolLists, Finset.card_union_of_disjoint (disjoint_consEmb N),
      Finset.card_map, Finset.card_map, ih]; ring

private lemma card_boolLists_count_false : ∀ (N m : ℕ),
    ((boolLists N).filter fun s ↦ s.count false = m).card = N.choose m
  | 0, 0 => by decide
  | 0, m + 1 => by simp [boolLists]
  | N + 1, m => by
    rw [boolLists, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (disjoint_consEmb N)),
      Finset.filter_map, Finset.filter_map, Finset.card_map, Finset.card_map]
    rcases m with _ | k
    · rw [show (boolLists N).filter ((fun s ↦ s.count false = 0) ∘ consEmb true) =
          (boolLists N).filter (fun s ↦ s.count false = 0) by ext; simp [consEmb_apply],
        show (boolLists N).filter ((fun s ↦ s.count false = 0) ∘ consEmb false) = ∅ by
          ext; simp [consEmb_apply],
        card_boolLists_count_false N 0, Finset.card_empty, add_zero,
        Nat.choose_zero_right, Nat.choose_zero_right]
    · rw [show (boolLists N).filter ((fun s ↦ s.count false = k + 1) ∘ consEmb true) =
          (boolLists N).filter (fun s ↦ s.count false = k + 1) by ext; simp [consEmb_apply],
        show (boolLists N).filter ((fun s ↦ s.count false = k + 1) ∘ consEmb false) =
          (boolLists N).filter (fun s ↦ s.count false = k) by ext; simp [consEmb_apply],
        card_boolLists_count_false N (k + 1), card_boolLists_count_false N k,
        Nat.choose_succ_succ, add_comm]

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] : (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  classical
  have hdisj : Disjoint (s.filter p) (s.filter fun x ↦ ¬ p x) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hun : s.filter p ∪ s.filter (fun x ↦ ¬ p x) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [← Finset.card_union_of_disjoint hdisj, hun]

private lemma traj_shift (c : ℤ) : ∀ (y : ℤ) (s : List Bool),
    traj (y + c) s = (traj y s).map (· + c)
  | _, [] => rfl
  | y, b :: s => by
    change (y + c) :: traj (y + c + stepInt b) s = (y + c) :: (traj (y + stepInt b) s).map (· + c)
    rw [show y + c + stepInt b = (y + stepInt b) + c by ring, traj_shift c (y + stepInt b) s]
private lemma endPos_mem_traj : ∀ (y : ℤ) (s : List Bool), endPos y s ∈ traj y s
  | _, [] => by simp [endPos, traj]
  | y, _ :: s => List.mem_cons_of_mem _ (endPos_mem_traj _ s)

private lemma mem_traj_of_exists_le_of_exists_ge : ∀ {y : ℤ} {s : List Bool} {z : ℤ},
    (∃ a ∈ traj y s, a ≤ z) → (∃ b ∈ traj y s, z ≤ b) → z ∈ traj y s
  | _, [], _, ⟨_, ha, _⟩, ⟨_, hb, _⟩ => by simp only [traj, List.mem_singleton] at ha hb ⊢; omega
  | y, c :: s, z, ⟨a, ha, haz⟩, ⟨b, hb, hzb⟩ => by
    by_cases hy : z = y
    · simp [traj, hy]
    · have ha' : ∃ a' ∈ traj (y + stepInt c) s, a' ≤ z := by
        rcases List.mem_cons.mp ha with hay | ha
        · exact ⟨y + stepInt c, start_mem_traj _ s, by cases c <;> simp [stepInt] at * <;> omega⟩
        · exact ⟨a, ha, haz⟩
      have hb' : ∃ b' ∈ traj (y + stepInt c) s, z ≤ b' := by
        rcases List.mem_cons.mp hb with hby | hb
        · exact ⟨y + stepInt c, start_mem_traj _ s, by cases c <;> simp [stepInt] at * <;> omega⟩
        · exact ⟨b, hb, hzb⟩
      exact List.mem_cons_of_mem _ (mem_traj_of_exists_le_of_exists_ge ha' hb')
private lemma mem_traj_of_le_of_exists_ge {y : ℤ} {s : List Bool} {z : ℤ}
    (hyz : y ≤ z) (hge : ∃ w ∈ traj y s, z ≤ w) : z ∈ traj y s :=
  mem_traj_of_exists_le_of_exists_ge ⟨y, start_mem_traj y s, hyz⟩ hge

private lemma abs_sub_traj_le_length : ∀ {y z : ℤ} {s : List Bool},
    z ∈ traj y s → |y - z| ≤ (s.length : ℤ)
  | _, _, [], hz => by simp only [traj, List.mem_singleton] at hz; subst hz; simp
  | y, z, b :: s, hz => by
    simp only [traj, List.mem_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at hz ⊢
    rcases hz with rfl | hz
    · simp; omega
    · have := abs_sub_traj_le_length hz
      have : |y - (y + stepInt b)| = 1 := by cases b <;> simp [stepInt]
      have := abs_sub_le y (y + stepInt b) z; linarith
private lemma abs_sub_endPos_le_length (y : ℤ) (s : List Bool) :
    |y - endPos y s| ≤ (s.length : ℤ) := abs_sub_traj_le_length (endPos_mem_traj y s)

private lemma one_visit_length_traj : ∀ {y : ℤ} {s : List Bool} {a : ℤ},
    a ∈ traj y s → |y - a| + |a - endPos y s| ≤ (s.length : ℤ)
  | _, [], a, ha => by simp only [traj, List.mem_singleton] at ha; subst ha; simp [endPos]
  | y, b :: s, a, ha => by
    have : |y - (y + stepInt b)| = 1 := by cases b <;> simp [stepInt]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, endPos]
    rcases List.mem_cons.mp ha with rfl | ha
    · have := abs_sub_endPos_le_length (a + stepInt b) s
      have := abs_sub_le a (a + stepInt b) (endPos (a + stepInt b) s)
      simp only [sub_self, abs_zero, zero_add]; linarith
    · have := one_visit_length_traj ha; have := abs_sub_le y (y + stepInt b) a; linarith

private lemma two_visit_length_traj : ∀ {y : ℤ} {s : List Bool} {a b : ℤ},
    a ∈ traj y s → b ∈ traj y s →
    (|y - a| + |a - b| + |b - endPos y s| ≤ (s.length : ℤ)) ∨
      (|y - b| + |b - a| + |a - endPos y s| ≤ (s.length : ℤ))
  | _, [], a, b, ha, hb => by
    simp only [traj, List.mem_singleton] at ha hb; subst ha; subst hb; simp [endPos]
  | y, c :: s, a, b, ha, hb => by
    have : |y - (y + stepInt c)| = 1 := by cases c <;> simp [stepInt]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, endPos]
    rcases List.mem_cons.mp ha with rfl | ha
    · rcases List.mem_cons.mp hb with rfl | hb
      · left; have := abs_sub_endPos_le_length (b + stepInt c) s
        have := abs_sub_le b (b + stepInt c) (endPos (b + stepInt c) s)
        simp only [sub_self, abs_zero, add_zero, zero_add]; linarith
      · left; have := one_visit_length_traj hb; have := abs_sub_le a (a + stepInt c) b
        simp only [sub_self, abs_zero, zero_add]; linarith
    · rcases List.mem_cons.mp hb with rfl | hb
      · right; have := one_visit_length_traj ha; have := abs_sub_le b (b + stepInt c) a
        simp only [sub_self, abs_zero, zero_add]; linarith
      · rcases two_visit_length_traj ha hb with ih | ih
        · left; have := abs_sub_le y (y + stepInt c) a; linarith
        · right; have := abs_sub_le y (y + stepInt c) b; linarith

private def pathToHasseHom (n : ℕ) : pathGraph n →g hasse ℤ where
  toFun := fun x ↦ (x.val : ℤ)
  map_rel' := fun {a b} h ↦ by
    rcases pathGraph_adj.mp h with h | h <;> rw [adj_hasse_int_iff] <;> [left; right] <;> omega
private def ofPathWalk {n : ℕ} {y z : Fin n} (Q : (pathGraph n).Walk y z) : List Bool :=
  ofHasseWalk (Q.map (pathToHasseHom n))
private lemma ofPathWalk_length {n : ℕ} {y z : Fin n} (Q : (pathGraph n).Walk y z) :
    (ofPathWalk Q).length = Q.length := by simp [ofPathWalk, ofHasseWalk_length]
private lemma ofPathWalk_traj {n : ℕ} {y z : Fin n} (Q : (pathGraph n).Walk y z) :
    traj (y.val : ℤ) (ofPathWalk Q) = Q.support.map (fun x : Fin n ↦ (x.val : ℤ)) := by
  simpa [ofPathWalk, Walk.support_map, pathToHasseHom] using
    ofHasseWalk_traj (Q.map (pathToHasseHom n))
private lemma ofPathWalk_endPos {n : ℕ} {y z : Fin n} (Q : (pathGraph n).Walk y z) :
    endPos (y.val : ℤ) (ofPathWalk Q) = (z.val : ℤ) := by
  simpa [ofPathWalk, pathToHasseHom] using ofHasseWalk_endPos (Q.map (pathToHasseHom n))

private def toPathWalk {n : ℕ} :
    ∀ (y : Fin n) (s : List Bool) (hs : ∀ w ∈ traj (y.val : ℤ) s, 0 ≤ w ∧ w < (n : ℤ)),
      (pathGraph n).Walk y ⟨(endPos (y.val : ℤ) s).toNat, by
        have h := hs _ (endPos_mem_traj _ s); omega⟩
  | _, [], _ => .nil
  | y, b :: s, hs =>
    have hw : 0 ≤ (y.val : ℤ) + stepInt b ∧ (y.val : ℤ) + stepInt b < (n : ℤ) :=
      hs _ (List.mem_cons_of_mem _ (start_mem_traj _ s))
    have hadj : (pathGraph n).Adj y ⟨((y.val : ℤ) + stepInt b).toNat, by omega⟩ := by
      rw [pathGraph_adj]; cases b
      · simp only [stepInt, Bool.false_eq_true, ↓reduceIte] at hw ⊢; omega
      · simp only [stepInt, ↓reduceIte] at hw ⊢; omega
    have hs' : ∀ x ∈ traj ((⟨((y.val : ℤ) + stepInt b).toNat, by omega⟩ : Fin n).val : ℤ) s,
        0 ≤ x ∧ x < (n : ℤ) := by
      rw [Fin.val_mk, Int.toNat_of_nonneg hw.1]; exact fun x hx ↦ hs x (List.mem_cons_of_mem _ hx)
    (Walk.cons hadj (toPathWalk _ s hs')).copy rfl
      (Fin.ext (by simp [endPos]; congr 2; omega))

private lemma toPathWalk_support {n : ℕ} :
    ∀ (y : Fin n) (s : List Bool) (hs : ∀ w ∈ traj (y.val : ℤ) s, 0 ≤ w ∧ w < (n : ℤ)),
      (toPathWalk y s hs).support.map (fun x : Fin n ↦ (x.val : ℤ)) = traj (y.val : ℤ) s
  | _, [], _ => rfl
  | y, b :: s, hs => by
    have hw : 0 ≤ (y.val : ℤ) + stepInt b ∧ (y.val : ℤ) + stepInt b < (n : ℤ) :=
      hs _ (List.mem_cons_of_mem _ (start_mem_traj _ s))
    rw [toPathWalk, Walk.support_copy, Walk.support_cons, List.map_cons, toPathWalk_support]
    simp only [traj, Int.toNat_of_nonneg hw.1]

private lemma toPathWalk_length {n : ℕ} (y : Fin n) (s : List Bool)
    (hs : ∀ w ∈ traj (y.val : ℤ) s, 0 ≤ w ∧ w < (n : ℤ)) :
    (toPathWalk y s hs).length = s.length := by
  have h := congrArg List.length (toPathWalk_support y s hs)
  rw [List.length_map, Walk.length_support, traj_length] at h; omega

private lemma startCrossingWalkCount_hasse_int_eq_card (u v : ℤ) (N : ℕ) (y : ℤ) :
    startCrossingWalkCount (hasse ℤ) u v N y =
      ((boolLists N).filter fun s ↦ u ∈ traj y s ∧ v ∈ traj y s).card := by
  let S := (boolLists N).filter fun s ↦ u ∈ traj y s ∧ v ∈ traj y s
  rw [startCrossingWalkCount_def, ← Fintype.card_coe S, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun ⟨⟨_, Q⟩, hlen, hu, hv⟩ ↦ ⟨ofHasseWalk Q, by
        rw [Finset.mem_filter, mem_boolLists, ofHasseWalk_length]
        exact ⟨hlen, (ofHasseWalk_traj Q).symm ▸ hu, (ofHasseWalk_traj Q).symm ▸ hv⟩⟩
      invFun := fun ⟨s, hs⟩ ↦ ⟨⟨endPos y s, toHasseWalk y s⟩, by
        rw [Finset.mem_filter, mem_boolLists] at hs
        exact ⟨(toHasseWalk_length y s).trans hs.1,
          (toHasseWalk_support y s).symm ▸ hs.2.1, (toHasseWalk_support y s).symm ▸ hs.2.2⟩⟩
      left_inv := fun ⟨⟨_, Q⟩, _, _, _⟩ ↦ Subtype.ext (sigma_walk_ext (ofHasseWalk_endPos Q)
        (by rw [toHasseWalk_support, ofHasseWalk_traj]))
      right_inv := fun ⟨s, _⟩ ↦ Subtype.ext (ofHasseWalk_toHasseWalk y s) }

private def pathWalks (n ℓ : ℕ) : Finset (Fin n × List Bool) :=
  (Finset.univ ×ˢ boolLists ℓ).filter fun p ↦ ∀ w ∈ traj (p.1.val : ℤ) p.2, 0 ≤ w ∧ w < (n : ℤ)

private lemma card_pathWalk_filter (n ℓ : ℕ) (y : Fin n) (P : List ℤ → Prop) [DecidablePred P] :
    (∑ z : Fin n, ((pathGraph n).finsetWalkLength ℓ y z |>.filter fun Q ↦
        P (Q.support.map fun x : Fin n ↦ (x.val : ℤ))).card) =
      ((boolLists ℓ).filter fun s ↦
        (∀ w ∈ traj (y.val : ℤ) s, 0 ≤ w ∧ w < (n : ℤ)) ∧ P (traj (y.val : ℤ) s)).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ ofPathWalk p.2) ?_ ?_ ?_
  · intro ⟨z, Q⟩ hp; rw [Finset.mem_sigma, Finset.mem_filter, mem_finsetWalkLength_iff] at hp
    rw [Finset.mem_filter, mem_boolLists, ofPathWalk_length, ofPathWalk_traj]
    exact ⟨hp.2.1, fun w hw ↦ by rcases List.mem_map.mp hw with ⟨x, _, rfl⟩; omega, hp.2.2⟩
  · intro ⟨z₁, Q₁⟩ _ ⟨z₂, Q₂⟩ _ h; dsimp only at h
    have h1 := ofPathWalk_endPos Q₁; have h2 := ofPathWalk_endPos Q₂; rw [h] at h1
    have hz : z₁ = z₂ := Fin.ext (Int.ofNat.inj (h1.symm.trans h2))
    have hsupp : Q₁.support = Q₂.support := by
      have ht1 := ofPathWalk_traj Q₁; have ht2 := ofPathWalk_traj Q₂; rw [h] at ht1
      exact List.map_injective_iff.mpr (fun _ _ hab ↦ Fin.ext (Int.ofNat.inj hab))
        (ht1.symm.trans ht2)
    exact sigma_walk_ext hz hsupp
  · intro s hs; rw [Finset.mem_filter, mem_boolLists] at hs
    let Q := toPathWalk y s hs.2.1; have hsupp := toPathWalk_support y s hs.2.1
    refine ⟨⟨_, Q⟩, ?_, traj_injective (y.val : ℤ) (by rw [ofPathWalk_traj, hsupp])⟩
    rw [Finset.mem_sigma, Finset.mem_filter, mem_finsetWalkLength_iff]
    exact ⟨Finset.mem_univ _, (toPathWalk_length y s hs.2.1).trans hs.1, hsupp.symm ▸ hs.2.2⟩

private lemma startWalkCount_pathGraph_eq_card (n ℓ : ℕ) (y : Fin n) :
    startWalkCount (pathGraph n) ℓ y =
      ((boolLists ℓ).filter fun s ↦ ∀ w ∈ traj (y.val : ℤ) s, 0 ≤ w ∧ w < (n : ℤ)).card := by
  rw [startWalkCount_def]; simpa using card_pathWalk_filter n ℓ y (fun _ ↦ True)

private lemma walkCount_pathGraph_eq_card (n ℓ : ℕ) :
    walkCount (pathGraph n) ℓ = (pathWalks n ℓ).card := by
  rw [walkCount_def, pathWalks, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [startWalkCount_pathGraph_eq_card, Finset.card_filter]

private lemma startCrossingWalkCount_pathGraph_eq_card (n ℓ : ℕ) (u v y : Fin n) :
    startCrossingWalkCount (pathGraph n) u v ℓ y =
      ((boolLists ℓ).filter fun s ↦
        (∀ w ∈ traj (y.val : ℤ) s, 0 ≤ w ∧ w < (n : ℤ)) ∧
          (u.val : ℤ) ∈ traj (y.val : ℤ) s ∧ (v.val : ℤ) ∈ traj (y.val : ℤ) s).card := by
  rw [startCrossingWalkCount_eq_sum_filter]
  have hinj : Function.Injective (fun x : Fin n ↦ (x.val : ℤ)) :=
    fun _ _ h ↦ Fin.ext (Int.ofNat.inj h)
  simpa [hinj.mem_finset_image, List.mem_map, hinj.eq_iff] using
    card_pathWalk_filter n ℓ y (fun l ↦ (u.val : ℤ) ∈ l ∧ (v.val : ℤ) ∈ l)

private lemma crossingWalkCount_pathGraph_eq_card (n ℓ : ℕ) (u v : Fin n) :
    crossingWalkCount (pathGraph n) u v ℓ =
      ((pathWalks n ℓ).filter fun p ↦
        (u.val : ℤ) ∈ traj (p.1.val : ℤ) p.2 ∧ (v.val : ℤ) ∈ traj (p.1.val : ℤ) p.2).card := by
  rw [crossingWalkCount_def, pathWalks, Finset.filter_filter, Finset.card_filter,
    Finset.sum_product]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [startCrossingWalkCount_pathGraph_eq_card, Finset.card_filter]

end WalkEncoding

/-! ### 2. Path Walk-Count Shift Identity and Path Crossing Properties -/

section PathWalkShiftAndProperties

private lemma card_pathWalks_avoid_zero_succ (m ℓ : ℕ) :
    ((pathWalks (m + 1) ℓ).filter fun p ↦ (0 : ℤ) ∉ traj (p.1.val : ℤ) p.2).card =
      walkCount (pathGraph m) ℓ := by
  rw [walkCount_pathGraph_eq_card]; symm
  refine Finset.card_bij (fun p _ ↦ (p.1.succ, p.2)) ?_
    (fun _ _ _ _ h ↦ Prod.ext (Fin.succ_injective m (Prod.ext_iff.mp h).1)
      (Prod.ext_iff.mp h).2) ?_
  · intro ⟨y, s⟩ hp; rw [pathWalks, Finset.mem_filter, Finset.mem_product] at hp
    rw [Finset.mem_filter, pathWalks, Finset.mem_filter, Finset.mem_product]
    have htr : traj ((y.succ).val : ℤ) s = (traj (y.val : ℤ) s).map (· + 1) := by
      simpa [Fin.val_succ] using traj_shift 1 (y.val : ℤ) s
    refine ⟨⟨⟨Finset.mem_univ _, hp.1.2⟩, fun w hw ↦ ?_⟩, ?_⟩
    · rw [htr] at hw; rcases List.mem_map.mp hw with ⟨x, hx, rfl⟩; have := hp.2 x hx; omega
    · rw [htr]; rintro h0; rcases List.mem_map.mp h0 with ⟨x, hx, _⟩; have := hp.2 x hx; omega
  · intro ⟨y, s⟩ hp; rw [Finset.mem_filter, pathWalks, Finset.mem_filter, Finset.mem_product] at hp
    have hy0 : y ≠ ⟨0, Nat.succ_pos m⟩ := fun h ↦ hp.2 (by subst h; exact start_mem_traj 0 s)
    refine ⟨(y.pred hy0, s), ?_, Prod.ext (Fin.succ_pred y hy0) rfl⟩
    rw [pathWalks, Finset.mem_filter, Finset.mem_product]
    have htr : traj (y.val : ℤ) s = (traj ((y.pred hy0).val : ℤ) s).map (· + 1) := by
      have hval := congrArg Fin.val (Fin.succ_pred y hy0); rw [Fin.val_succ] at hval
      rw [show (y.val : ℤ) = ((y.pred hy0).val : ℤ) + 1 by omega, traj_shift]
    refine ⟨⟨Finset.mem_univ _, hp.1.1.2⟩, fun w hw ↦ ?_⟩
    have hw1 : w + 1 ∈ traj (y.val : ℤ) s := by rw [htr]; exact List.mem_map_of_mem hw
    have hb := hp.1.2 (w + 1) hw1
    have hne : w + 1 ≠ 0 := fun h ↦ hp.2 (h ▸ hw1)
    omega

private lemma walkCount_pathGraph_eq_visit_zero_add {m ℓ : ℕ} (hm : 1 ≤ m) :
    walkCount (pathGraph m) ℓ =
      ((pathWalks m ℓ).filter fun p ↦ (0 : ℤ) ∈ traj (p.1.val : ℤ) p.2).card +
        walkCount (pathGraph (m - 1)) ℓ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [walkCount_pathGraph_eq_card (k + 1) ℓ, Nat.succ_sub_one, ← card_pathWalks_avoid_zero_succ k ℓ]
  exact (card_filter_add_card_filter_not _ _).symm

private lemma card_visit_zero_avoid_target_eq {n₁ n₂ ℓ : ℕ} (hn : n₂ + 2 ≤ n₁) (hℓ : 1 ≤ ℓ) :
    ((pathWalks n₁ ℓ).filter fun p ↦
        (0 : ℤ) ∈ traj (p.1.val : ℤ) p.2 ∧ ((n₂ + 1 : ℕ) : ℤ) ∉ traj (p.1.val : ℤ) p.2).card =
      ((pathWalks (n₂ + 1) ℓ).filter fun p ↦ (0 : ℤ) ∈ traj (p.1.val : ℤ) p.2).card := by
  rcases Nat.eq_zero_or_pos n₂ with rfl | hn₂
  · have hY : ((pathWalks 1 ℓ).filter fun p ↦ (0 : ℤ) ∈ traj (p.1.val : ℤ) p.2).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨y, s⟩ hp _; rw [pathWalks, Finset.mem_filter, Finset.mem_product, mem_boolLists] at hp
      cases s with
      | nil => simp at hp; omega
      | cons b t =>
        have := hp.2 ((y.val : ℤ) + stepInt b) (List.mem_cons_of_mem _ (start_mem_traj _ t))
        cases b <;> simp [stepInt] at this
    rw [hY, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨y, s⟩ hp ⟨h0, hnot1⟩
    rw [pathWalks, Finset.mem_filter, Finset.mem_product, mem_boolLists] at hp
    cases s with
    | nil => simp at hp; omega
    | cons b t =>
      have hw1 : ∃ w ∈ traj (y.val : ℤ) (b :: t), (1 : ℤ) ≤ w := by
        have hstep := hp.2 ((y.val : ℤ) + stepInt b) (List.mem_cons_of_mem _ (start_mem_traj _ t))
        cases b
        · exact ⟨(y.val : ℤ), start_mem_traj _ _, by simp [stepInt] at hstep; omega⟩
        · exact ⟨(y.val : ℤ) + 1, List.mem_cons_of_mem _ (by
            simpa [stepInt] using start_mem_traj ((y.val : ℤ) + 1) t), by omega⟩
      exact hnot1 (by simpa using mem_traj_of_exists_le_of_exists_ge ⟨0, h0, by omega⟩ hw1)
  · have hle : n₂ + 1 ≤ n₁ := by omega
    symm; refine Finset.card_bij (fun p _ ↦ (Fin.castLE hle p.1, p.2)) ?_
      (fun _ _ _ _ h ↦ Prod.ext (Fin.castLE_injective hle (Prod.ext_iff.mp h).1)
        (Prod.ext_iff.mp h).2) ?_
    · intro ⟨y, s⟩ hp
      rw [Finset.mem_filter, pathWalks, Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.mem_filter, pathWalks, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨⟨Finset.mem_univ _, hp.1.1.2⟩, fun w hw ↦ by have := hp.1.2 w hw; omega⟩, hp.2,
        fun hbad ↦ by have := hp.1.2 _ hbad; omega⟩
    · intro ⟨y, s⟩ hp
      rw [Finset.mem_filter, pathWalks, Finset.mem_filter, Finset.mem_product] at hp
      have hlt : ∀ w ∈ traj (y.val : ℤ) s, w < ((n₂ + 1 : ℕ) : ℤ) := fun w hw ↦ by
        by_contra! hge
        exact hp.2.2 (mem_traj_of_exists_le_of_exists_ge ⟨0, hp.2.1, by omega⟩ ⟨w, hw, hge⟩)
      have hy : y.val < n₂ + 1 := by have := hlt (y.val : ℤ) (start_mem_traj _ s); omega
      refine ⟨(⟨y.val, hy⟩, s), ?_, Prod.ext (Fin.ext rfl) rfl⟩
      rw [Finset.mem_filter, pathWalks, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨Finset.mem_univ _, hp.1.1.2⟩, fun w hw ↦ ⟨(hp.1.2 w hw).1, hlt w hw⟩⟩, hp.2.1⟩

/-- Additive walk-count shift identity for disjoint unions of path graphs: whenever
`n₂ + 2 ≤ n₁` and `1 ≤ ℓ`, shifting one vertex from $P_{n_1}$ to $P_{n_2}$ decreases total
`ℓ`-walk count by the crossing walk count $W^\ell_{u_1, u_{n_2+2}}(P_{n_1})$. -/
theorem walkCount_pathGraph_sum_eq_add_crossing {n₁ n₂ ℓ : ℕ} (hn : n₂ + 2 ≤ n₁) (hℓ : 1 ≤ ℓ) :
    walkCount (pathGraph n₁ ⊕g pathGraph n₂) ℓ =
      walkCount (pathGraph (n₁ - 1) ⊕g pathGraph (n₂ + 1)) ℓ +
        crossingWalkCount (pathGraph n₁) ⟨0, by omega⟩ ⟨n₂ + 1, by omega⟩ ℓ := by
  rw [walkCount_sum, walkCount_sum]
  have h1 := walkCount_pathGraph_eq_visit_zero_add (m := n₁) (ℓ := ℓ) (by omega)
  have h2 := walkCount_pathGraph_eq_visit_zero_add (m := n₂ + 1) (ℓ := ℓ) (by omega)
  rw [Nat.add_sub_cancel] at h2
  let X := (pathWalks n₁ ℓ).filter fun p ↦ (0 : ℤ) ∈ traj (p.1.val : ℤ) p.2
  have hXsplit := (card_filter_add_card_filter_not X
    fun p ↦ ((n₂ + 1 : ℕ) : ℤ) ∈ traj (p.1.val : ℤ) p.2).symm
  have hX1 : (X.filter fun p ↦ ((n₂ + 1 : ℕ) : ℤ) ∈ traj (p.1.val : ℤ) p.2).card =
      crossingWalkCount (pathGraph n₁) ⟨0, by omega⟩ ⟨n₂ + 1, by omega⟩ ℓ := by
    rw [crossingWalkCount_pathGraph_eq_card]; simp [X, Finset.filter_filter]
  have hX2 : (X.filter fun p ↦ ((n₂ + 1 : ℕ) : ℤ) ∉ traj (p.1.val : ℤ) p.2).card =
      ((pathWalks (n₂ + 1) ℓ).filter fun p ↦ (0 : ℤ) ∈ traj (p.1.val : ℤ) p.2).card := by
    simpa [X, Finset.filter_filter] using card_visit_zero_avoid_target_eq hn hℓ
  change walkCount (pathGraph n₁) ℓ = X.card + walkCount (pathGraph (n₁ - 1)) ℓ at h1; omega

/-- Subtracted walk-count shift identity $W^\ell(P_{n_1} \cup P_{n_2}) -
W^\ell(P_{n_1-1} \cup P_{n_2+1}) = W^\ell_{u_1, u_{n_2+2}}(P_{n_1})$ for `n₂ + 2 ≤ n₁` and
`1 ≤ ℓ`. -/
theorem walkCount_pathGraph_sum_sub {n₁ n₂ ℓ : ℕ} (hn : n₂ + 2 ≤ n₁) (hℓ : 1 ≤ ℓ) :
    walkCount (pathGraph n₁ ⊕g pathGraph n₂) ℓ -
      walkCount (pathGraph (n₁ - 1) ⊕g pathGraph (n₂ + 1)) ℓ =
        crossingWalkCount (pathGraph n₁) ⟨0, by omega⟩ ⟨n₂ + 1, by omega⟩ ℓ := by
  have := walkCount_pathGraph_sum_eq_add_crossing hn hℓ; omega

/-- Antitonicity of `crossingWalkCount (pathGraph n)` in the second endpoint starting from `0`:
if `a ≤ b < n`, every walk visiting `0` and `b` also visits `a`. -/
theorem crossingWalkCount_pathGraph_zero_anti {n a b ℓ : ℕ} (hab : a ≤ b) (hb : b < n) :
    crossingWalkCount (pathGraph n) ⟨0, by omega⟩ ⟨b, hb⟩ ℓ ≤
      crossingWalkCount (pathGraph n) ⟨0, by omega⟩ ⟨a, by omega⟩ ℓ := by
  rw [crossingWalkCount_pathGraph_eq_card, crossingWalkCount_pathGraph_eq_card]
  refine Finset.card_le_card fun ⟨y, s⟩ hp ↦ ?_; rw [Finset.mem_filter] at hp ⊢
  refine ⟨hp.1, hp.2.1, ?_⟩; change (a : ℤ) ∈ traj (y.val : ℤ) s
  exact mem_traj_of_exists_le_of_exists_ge ⟨0, hp.2.1, by omega⟩ ⟨(b : ℤ), hp.2.2, by omega⟩

/-- Monotonicity of `crossingWalkCount (pathGraph m)` with respect to the path length `m ≤ n`. -/
theorem crossingWalkCount_pathGraph_mono {m n b ℓ : ℕ} (hb : b < m) (hmn : m ≤ n) :
    crossingWalkCount (pathGraph m) ⟨0, by omega⟩ ⟨b, hb⟩ ℓ ≤
      crossingWalkCount (pathGraph n) ⟨0, by omega⟩ ⟨b, by omega⟩ ℓ := by
  rw [crossingWalkCount_pathGraph_eq_card, crossingWalkCount_pathGraph_eq_card]
  refine Finset.card_le_card_of_injOn (fun p ↦ (Fin.castLE hmn p.1, p.2)) ?_
    (fun _ _ _ _ h ↦ Prod.ext (Fin.castLE_injective hmn (Prod.ext_iff.mp h).1)
      (Prod.ext_iff.mp h).2)
  intro ⟨y, s⟩ hp
  rw [Finset.mem_coe, Finset.mem_filter, pathWalks, Finset.mem_filter, Finset.mem_product] at hp ⊢
  exact ⟨⟨⟨Finset.mem_univ _, hp.1.1.2⟩, fun w hw ↦ by have := hp.1.2 w hw; omega⟩, hp.2⟩

private lemma mem_traj_replicate_true : ∀ (k : ℕ) (y w : ℤ),
    w ∈ traj y (List.replicate k true) ↔ y ≤ w ∧ w ≤ y + k
  | 0, y, w => by simp [traj]; omega
  | k + 1, y, w => by
    simp only [List.replicate_succ, traj, List.mem_cons, mem_traj_replicate_true k, stepInt,
      ↓reduceIte]; omega

private lemma mem_traj_replicate_false : ∀ (k : ℕ) (y w : ℤ),
    w ∈ traj y (List.replicate k false) ↔ y - k ≤ w ∧ w ≤ y
  | 0, y, w => by simp [traj]; omega
  | k + 1, y, w => by
    simp only [List.replicate_succ, traj, List.mem_cons, mem_traj_replicate_false k, stepInt,
      Bool.false_eq_true, ↓reduceIte]; omega

private lemma count_false_replicate (k : ℕ) (b : Bool) :
    (List.replicate k b).count false = if b then 0 else k := by
  induction k with
  | zero => cases b <;> rfl
  | succ k ih => cases b <;> simp [List.replicate_succ, ih]

private lemma endPos_eq_add_length_sub_two_count_false : ∀ (y : ℤ) (s : List Bool),
    endPos y s = y + (s.length : ℤ) - 2 * (s.count false : ℤ)
  | _, [] => by simp [endPos]
  | y, true :: s => by
    have hcnt : (true :: s).count false = s.count false := by simp
    simp only [endPos, stepInt, ↓reduceIte, List.length_cons, hcnt,
      endPos_eq_add_length_sub_two_count_false (y + 1) s]; push_cast; ring
  | y, false :: s => by
    have hcnt : (false :: s).count false = s.count false + 1 := by simp
    simp only [endPos, stepInt, Bool.false_eq_true, ↓reduceIte, List.length_cons, hcnt,
      endPos_eq_add_length_sub_two_count_false (y + -1) s]; push_cast; ring

/-- Graph distance in `pathGraph n` equals `max (a.val - b.val) (b.val - a.val)`. -/
theorem dist_pathGraph {n : ℕ} (a b : Fin n) :
    (pathGraph n).dist a b = max (a.val - b.val) (b.val - a.val) := by
  have hex : ∃ Q : (pathGraph n).Walk a b, Q.length = max (a.val - b.val) (b.val - a.val) := by
    rcases le_total a.val b.val with hab | hba
    · let s := List.replicate (b.val - a.val) true
      have hs : ∀ w ∈ traj (a.val : ℤ) s, 0 ≤ w ∧ w < (n : ℤ) := fun w hw ↦ by
        rw [mem_traj_replicate_true] at hw; omega
      have hcnt : s.count false = 0 := count_false_replicate _ true
      refine ⟨(toPathWalk a s hs).copy rfl (Fin.ext (by
        simp only [endPos_eq_add_length_sub_two_count_false, hcnt, Nat.cast_zero, mul_zero,
          sub_zero]; simp only [s, List.length_replicate]; omega)), ?_⟩
      rw [Walk.length_copy, toPathWalk_length]; simp [s]; omega
    · let s := List.replicate (a.val - b.val) false
      have hs : ∀ w ∈ traj (a.val : ℤ) s, 0 ≤ w ∧ w < (n : ℤ) := fun w hw ↦ by
        rw [mem_traj_replicate_false] at hw; omega
      have hcnt : s.count false = a.val - b.val := count_false_replicate _ false
      refine ⟨(toPathWalk a s hs).copy rfl (Fin.ext (by
        simp only [endPos_eq_add_length_sub_two_count_false, hcnt]
        simp only [s, List.length_replicate]; omega)), ?_⟩
      rw [Walk.length_copy, toPathWalk_length]; simp [s]; omega
  rcases hex with ⟨Q, hQ⟩
  have hle : (pathGraph n).dist a b ≤ max (a.val - b.val) (b.val - a.val) := hQ ▸ dist_le Q
  obtain ⟨P, hP⟩ := Q.reachable.exists_walk_length_eq_dist
  have habs := abs_sub_endPos_le_length (a.val : ℤ) (ofPathWalk P)
  rw [ofPathWalk_endPos, ofPathWalk_length, hP] at habs
  have h1 : (a.val : ℤ) - b.val ≤ |(a.val : ℤ) - b.val| := le_abs_self _
  have h2 : (b.val : ℤ) - a.val ≤ |(a.val : ℤ) - b.val| := by rw [abs_sub_comm]; exact le_abs_self _
  omega

private lemma eq_replicate_of_count_false_eq_zero : ∀ {s : List Bool},
    s.count false = 0 → s = List.replicate s.length true
  | [], _ => rfl
  | true :: s, h => by
    simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
    exact eq_replicate_of_count_false_eq_zero (by simpa using h)
  | false :: _, h => by simp at h

private lemma eq_replicate_of_count_false_eq_length : ∀ {s : List Bool},
    s.count false = s.length → s = List.replicate s.length false
  | [], _ => rfl
  | false :: s, h => by
    simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
    exact eq_replicate_of_count_false_eq_length (by simpa using h)
  | true :: s, h => by have : s.count false ≤ s.length := List.count_le_length; simp at h; omega

/-- Exact count of minimal-length walks crossing `0` and `k` in `pathGraph n`: for `1 ≤ k < n`,
`crossingWalkCount (pathGraph n) ⟨0, _⟩ ⟨k, _⟩ k = 2`. -/
theorem crossingWalkCount_pathGraph_self_length_eq_two {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    crossingWalkCount (pathGraph n) ⟨0, by omega⟩ ⟨k, hkn⟩ k = 2 := by
  rw [crossingWalkCount_pathGraph_eq_card]
  let p₁ : Fin n × List Bool := (⟨0, by omega⟩, List.replicate k true)
  let p₂ : Fin n × List Bool := (⟨k, hkn⟩, List.replicate k false)
  have hne : p₁ ≠ p₂ := fun h ↦ by
    have := congrArg (fun p : Fin n × List Bool ↦ p.1.val) h; simp [p₁, p₂] at this; omega
  have hset : ((pathWalks n k).filter fun p ↦
      ((⟨0, by omega⟩ : Fin n).val : ℤ) ∈ traj (p.1.val : ℤ) p.2 ∧
        ((⟨k, hkn⟩ : Fin n).val : ℤ) ∈ traj (p.1.val : ℤ) p.2) = {p₁, p₂} := by
    ext ⟨y, s⟩
    simp only [Finset.mem_filter, pathWalks, Finset.mem_product, Finset.mem_univ, true_and,
      mem_boolLists, Finset.mem_insert, Finset.mem_singleton, Nat.cast_zero]
    constructor
    · rintro ⟨⟨hlen, _⟩, h0, hk⟩
      have hend := endPos_eq_add_length_sub_two_count_false (y.val : ℤ) s
      rcases two_visit_length_traj h0 hk with h | h <;> rw [hlen] at h
      · have h1 : |(0 : ℤ) - k| = k := by simp [abs_of_nonpos]
        have h2 := abs_nonneg ((k : ℤ) - endPos (y.val : ℤ) s)
        have h2' := abs_nonneg ((y.val : ℤ) - 0)
        have h3 := abs_nonpos_iff.mp (by linarith : |(y.val : ℤ) - 0| ≤ 0)
        have h4 := abs_nonpos_iff.mp (by linarith : |(k : ℤ) - endPos (y.val : ℤ) s| ≤ 0)
        have hy0 : y.val = 0 := by omega
        have heq : endPos (y.val : ℤ) s = k := by omega
        have hcf : s.count false = 0 := by omega
        left; exact Prod.ext (Fin.ext hy0) (by rw [eq_replicate_of_count_false_eq_zero hcf, hlen])
      · have h1 : |(k : ℤ) - 0| = k := by simp
        have h2 := abs_nonneg ((0 : ℤ) - endPos (y.val : ℤ) s)
        have h2' := abs_nonneg ((y.val : ℤ) - k)
        have h3 := abs_nonpos_iff.mp (by linarith : |(y.val : ℤ) - k| ≤ 0)
        have h4 := abs_nonpos_iff.mp (by linarith : |(0 : ℤ) - endPos (y.val : ℤ) s| ≤ 0)
        have hyk : y.val = k := by omega
        have heq : endPos (y.val : ℤ) s = 0 := by omega
        have hcf : s.count false = s.length := by omega
        right
        exact Prod.ext (Fin.ext hyk) (by rw [eq_replicate_of_count_false_eq_length hcf, hlen])
    · rintro (h | h) <;> rcases Prod.ext_iff.mp h with ⟨hy, hs⟩ <;> dsimp only at hy hs
      · have hy' : y.val = 0 := congrArg Fin.val hy; rw [hy', hs]
        exact ⟨⟨List.length_replicate, fun w hw ↦ by
            rw [mem_traj_replicate_true] at hw; omega⟩,
          (mem_traj_replicate_true k 0 0).mpr (by omega),
          (mem_traj_replicate_true k 0 k).mpr (by omega)⟩
      · have hy' : y.val = k := congrArg Fin.val hy; rw [hy', hs]
        exact ⟨⟨List.length_replicate, fun w hw ↦ by
            rw [mem_traj_replicate_false] at hw; omega⟩,
          (mem_traj_replicate_false k k 0).mpr (by omega),
          (mem_traj_replicate_false k k k).mpr (by omega)⟩
  rw [hset, Finset.card_pair hne]

/-- At walk length `k + 1`, there are at least `2` walks in `pathGraph n` crossing both `0` and
`k` whenever `1 ≤ k < n`. -/
theorem two_le_crossingWalkCount_pathGraph_succ {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    2 ≤ crossingWalkCount (pathGraph n) ⟨0, by omega⟩ ⟨k, hkn⟩ (k + 1) := by
  rw [crossingWalkCount_pathGraph_eq_card]
  let p₁ : Fin n × List Bool := (⟨1, by omega⟩, false :: List.replicate k true)
  let p₂ : Fin n × List Bool := (⟨k - 1, by omega⟩, true :: List.replicate k false)
  have hne : p₁ ≠ p₂ := fun h ↦ by
    have := congrArg (fun p : Fin n × List Bool ↦ p.2.head?) h; simp [p₁, p₂] at this
  have hsub : ({p₁, p₂} : Finset _) ⊆ (pathWalks n (k + 1)).filter fun p ↦
      (0 : ℤ) ∈ traj (p.1.val : ℤ) p.2 ∧ (k : ℤ) ∈ traj (p.1.val : ℤ) p.2 := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [Finset.mem_filter, pathWalks, Finset.mem_product, Finset.mem_univ, true_and,
      mem_boolLists]
    rcases hp with rfl | rfl
    · refine ⟨⟨by simp [p₁], fun w hw ↦ ?_⟩, ?_, ?_⟩
      · simp only [p₁, traj, stepInt, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          mem_traj_replicate_true] at hw; rcases hw with rfl | hw <;> omega
      · simp only [p₁, traj, stepInt, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          mem_traj_replicate_true]; right; omega
      · simp only [p₁, traj, stepInt, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          mem_traj_replicate_true]; right; omega
    · refine ⟨⟨by simp [p₂], fun w hw ↦ ?_⟩, ?_, ?_⟩
      · simp only [p₂, traj, stepInt, ↓reduceIte, List.mem_cons,
          mem_traj_replicate_false] at hw; rcases hw with rfl | hw <;> omega
      · simp only [p₂, traj, stepInt, ↓reduceIte, List.mem_cons,
          mem_traj_replicate_false]; right; omega
      · simp only [p₂, traj, stepInt, ↓reduceIte, List.mem_cons,
          mem_traj_replicate_false]; right; omega
  have hcard := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hcard; exact hcard

/-- Total walk count of length `s` in `pathGraph n` is at most `n * 2 ^ s`, since every vertex in
`pathGraph n` has degree at most `2`. -/
theorem walkCount_pathGraph_le {n s : ℕ} : walkCount (pathGraph n) s ≤ n * 2 ^ s := by
  rw [walkCount_pathGraph_eq_card, pathWalks]
  calc ((Finset.univ ×ˢ boolLists s).filter _).card
      ≤ (Finset.univ ×ˢ boolLists s).card := Finset.card_filter_le _ _
    _ = n * 2 ^ s := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, card_boolLists]

end PathWalkShiftAndProperties

/-! ### 3. Binomial Coefficient Partial-Sum Estimate -/

section BinomialPartialSum

private lemma choose_mul_factorial_le_pow (n : ℕ) :
    ∀ k : ℕ, n.choose k * k.factorial ≤ n ^ k
  | 0 => by simp
  | k + 1 => by
    calc n.choose (k + 1) * (k + 1).factorial
        = (n.choose (k + 1) * (k + 1)) * k.factorial := by rw [Nat.factorial_succ]; ring
      _ = (n.choose k * k.factorial) * (n - k) := by rw [Nat.choose_succ_right_eq]; ring
      _ ≤ n ^ k * n := Nat.mul_le_mul (choose_mul_factorial_le_pow n k) (Nat.sub_le n k)
      _ = n ^ (k + 1) := by ring

private lemma choose_cast_le_pow_div_factorial (n k : ℕ) :
    (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))]
  exact_mod_cast choose_mul_factorial_le_pow n k

/-- For all `n` and `ℓ` satisfying `4 * ℓ ≤ n`, the binomial partial sum up to `ℓ` satisfies
$\sum_{k=0}^\ell \binom{n}{k} \le \frac{5}{4} \frac{n^\ell}{\ell!}$. -/
theorem sum_choose_le_five_div_four {n ℓ : ℕ} (hn : 4 * ℓ ≤ n) :
    (∑ k ∈ Finset.range (ℓ + 1), (n.choose k : ℝ)) ≤
      (5 / 4 : ℝ) * (n : ℝ) ^ ℓ / (ℓ.factorial : ℝ) := by
  induction ℓ with
  | zero => simp; norm_num
  | succ m ih =>
    rcases m with _ | m
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, pow_one, Nat.factorial_one,
        div_one]
      have hn' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    · have ih' := ih (by omega); rw [Finset.sum_range_succ _ (m + 2)]
      have hfac_pos : (0 : ℝ) < ((m + 2).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos (m + 2))
      have hnat : n.choose (m + 2) * (m + 2).factorial ≤ n ^ (m + 1) * (n - (m + 1)) := by
        calc n.choose (m + 2) * (m + 2).factorial
            = (n.choose (m + 1) * (m + 1).factorial) * (n - (m + 1)) := by
              rw [Nat.factorial_succ, ← mul_assoc, Nat.choose_succ_right_eq]; ring
          _ ≤ n ^ (m + 1) * (n - (m + 1)) :=
              Nat.mul_le_mul_right _ (choose_mul_factorial_le_pow n (m + 1))
      have hterm : (n.choose (m + 2) : ℝ) ≤
          (n : ℝ) ^ (m + 1) * ((n : ℝ) - ((m : ℝ) + 1)) / ((m + 2).factorial : ℝ) := by
        rw [le_div_iff₀ hfac_pos]
        have hcast : ((n.choose (m + 2) * (m + 2).factorial : ℕ) : ℝ) ≤
            ((n ^ (m + 1) * (n - (m + 1)) : ℕ) : ℝ) := by exact_mod_cast hnat
        have hsub : ((n - (m + 1) : ℕ) : ℝ) = (n : ℝ) - ((m : ℝ) + 1) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        simpa [Nat.cast_mul, Nat.cast_pow, hsub] using hcast
      have hih_rw : (5 / 4 : ℝ) * (n : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) =
          (5 / 4 : ℝ) * ((m : ℝ) + 2) * (n : ℝ) ^ (m + 1) / ((m + 2).factorial : ℝ) := by
        have h1 : ((m + 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
        have h2 : ((m + 2).factorial : ℝ) = ((m : ℝ) + 2) * ((m + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
        have h3 : ((m : ℝ) + 2) ≠ 0 := by positivity
        rw [h2]; field_simp
      have hn_real : 4 * ((m : ℝ) + 2) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlin : (5 / 4 : ℝ) * ((m : ℝ) + 2) + ((n : ℝ) - ((m : ℝ) + 1)) ≤
          (5 / 4 : ℝ) * (n : ℝ) := by linarith
      calc (∑ k ∈ Finset.range (m + 2), (n.choose k : ℝ)) + (n.choose (m + 2) : ℝ)
          ≤ (5 / 4 : ℝ) * ((m : ℝ) + 2) * (n : ℝ) ^ (m + 1) / ((m + 2).factorial : ℝ) +
              (n : ℝ) ^ (m + 1) * ((n : ℝ) - ((m : ℝ) + 1)) / ((m + 2).factorial : ℝ) := by
            rw [← hih_rw]; exact add_le_add ih' hterm
        _ = ((5 / 4 : ℝ) * ((m : ℝ) + 2) + ((n : ℝ) - ((m : ℝ) + 1))) *
              (n : ℝ) ^ (m + 1) / ((m + 2).factorial : ℝ) := by ring
        _ ≤ ((5 / 4 : ℝ) * (n : ℝ)) * (n : ℝ) ^ (m + 1) / ((m + 2).factorial : ℝ) := by gcongr
        _ = (5 / 4 : ℝ) * (n : ℝ) ^ (m + 2) / ((m + 2).factorial : ℝ) := by ring

end BinomialPartialSum

/-! ### 4. Reflection Principle and Interior-Start Bound on `SimpleGraph.hasse ℤ` -/

section HasseIntReflection

private def negSigns (s : List Bool) : List Bool := s.map (!·)
private lemma negSigns_involutive (s : List Bool) : negSigns (negSigns s) = s := by
  induction s with
  | nil => rfl
  | cons _ _ ih =>
    simp only [negSigns, List.map_cons, Bool.not_not, List.cons.injEq, true_and]; exact ih
private lemma negSigns_length (s : List Bool) : (negSigns s).length = s.length := by simp [negSigns]

private lemma endPos_sub_negSigns (c : ℤ) : ∀ (y : ℤ) (s : List Bool),
    endPos (c - y) (negSigns s) = c - endPos y s
  | _, [] => rfl
  | y, b :: s => by
    change endPos (c - y + stepInt (!b)) (negSigns s) = c - endPos (y + stepInt b) s
    rw [stepInt_not, show c - y + -stepInt b = c - (y + stepInt b) by ring]
    exact endPos_sub_negSigns c (y + stepInt b) s

private lemma traj_sub_negSigns (c : ℤ) : ∀ (y : ℤ) (s : List Bool),
    traj (c - y) (negSigns s) = (traj y s).map (c - ·)
  | _, [] => rfl
  | y, b :: s => by
    change (c - y) :: traj (c - y + stepInt (!b)) (negSigns s) =
      (c - y) :: (traj (y + stepInt b) s).map (c - ·)
    rw [stepInt_not, show c - y + -stepInt b = c - (y + stepInt b) by ring,
      traj_sub_negSigns c (y + stepInt b) s]

private lemma startCrossingWalkCount_hasse_int_reflect (ℓ y : ℤ) (N : ℕ) :
    startCrossingWalkCount (hasse ℤ) 0 ℓ N (ℓ - y) =
      startCrossingWalkCount (hasse ℤ) 0 ℓ N y := by
  rw [startCrossingWalkCount_hasse_int_eq_card, startCrossingWalkCount_hasse_int_eq_card]
  refine Finset.card_bij (fun s _ ↦ negSigns s) ?_
    (fun s₁ _ s₂ _ h ↦ by rw [← negSigns_involutive s₁, ← negSigns_involutive s₂, h]) ?_
  · intro s hs; rw [Finset.mem_filter, mem_boolLists] at hs ⊢
    have htr := traj_sub_negSigns ℓ (ℓ - y) s
    rw [show ℓ - (ℓ - y) = y by ring] at htr; rw [negSigns_length, htr]
    exact ⟨hs.1, List.mem_map.mpr ⟨ℓ, hs.2.2, by ring⟩, List.mem_map.mpr ⟨0, hs.2.1, by ring⟩⟩
  · intro s hs; rw [Finset.mem_filter, mem_boolLists] at hs
    refine ⟨negSigns s, ?_, negSigns_involutive s⟩
    rw [Finset.mem_filter, mem_boolLists, negSigns_length, traj_sub_negSigns]
    exact ⟨hs.1, List.mem_map.mpr ⟨ℓ, hs.2.2, by ring⟩, List.mem_map.mpr ⟨0, hs.2.1, by ring⟩⟩

private def hitsZeroBefore (ℓ : ℤ) : List ℤ → Bool
  | [] => false
  | x :: xs => if x = 0 then true else if x = ℓ then false else hitsZeroBefore ℓ xs
private def flipUntilZero (y : ℤ) : List Bool → List Bool
  | [] => []
  | b :: s => if y = 0 then b :: s else (!b) :: flipUntilZero (y + stepInt b) s
private lemma flipUntilZero_length :
    ∀ (y : ℤ) (s : List Bool), (flipUntilZero y s).length = s.length
  | _, [] => rfl
  | y, b :: s => by by_cases hy : y = 0 <;> simp [flipUntilZero, hy, flipUntilZero_length]

private lemma flipUntilZero_neg_involutive : ∀ (y : ℤ) (s : List Bool),
    flipUntilZero (-y) (flipUntilZero y s) = s
  | _, [] => rfl
  | y, b :: s => by
    by_cases hy : y = 0
    · subst hy; simp [flipUntilZero]
    · have hny : -y ≠ 0 := neg_ne_zero.mpr hy
      simp only [flipUntilZero, hy, hny, ↓reduceIte, stepInt_not, Bool.not_not, List.cons.injEq,
        true_and]
      rw [show -y + -stepInt b = -(y + stepInt b) by ring]
      exact flipUntilZero_neg_involutive (y + stepInt b) s

private lemma flipUntilZero_visits_zero_and_target {ℓ : ℤ} :
    ∀ {y : ℤ} {s : List Bool},
      0 ∈ traj y s → ℓ ∈ traj y s → hitsZeroBefore ℓ (traj y s) = true →
      0 ∈ traj (-y) (flipUntilZero y s) ∧ ℓ ∈ traj (-y) (flipUntilZero y s)
  | _, [], h0, hℓ, _ => by
    simp only [traj, List.mem_singleton] at h0 hℓ; subst h0; simp [flipUntilZero, traj, hℓ]
  | y, b :: s, h0, hℓ, hhit => by
    by_cases hy0 : y = 0
    · subst hy0; simpa [flipUntilZero] using And.intro h0 hℓ
    · have hyℓ : y ≠ ℓ := fun heq ↦ by
        rw [heq] at hy0 hhit; simp [traj, hitsZeroBefore, hy0] at hhit
      have ih := flipUntilZero_visits_zero_and_target
        ((List.mem_cons.mp h0).resolve_left (Ne.symm hy0))
        ((List.mem_cons.mp hℓ).resolve_left (Ne.symm hyℓ))
        (by simpa [traj, hitsZeroBefore, hy0, hyℓ] using hhit)
      simp only [flipUntilZero, hy0, ↓reduceIte, traj, stepInt_not, List.mem_cons]
      rw [show -y + -stepInt b = -(y + stepInt b) by ring]; exact ⟨Or.inr ih.1, Or.inr ih.2⟩

private lemma hitsZeroBefore_map_sub {ℓ : ℤ} (hℓ0 : ℓ ≠ 0) :
    ∀ {xs : List ℤ}, 0 ∈ xs → ℓ ∈ xs → hitsZeroBefore ℓ xs = false →
      hitsZeroBefore ℓ (xs.map (ℓ - ·)) = true
  | [], h0, _, _ => by simp at h0
  | x :: xs, h0, hℓ, hfalse => by
    by_cases hx0 : x = 0
    · simp [hitsZeroBefore, hx0] at hfalse
    · by_cases hxℓ : x = ℓ
      · subst hxℓ; simp [hitsZeroBefore]
      · simp only [hitsZeroBefore, hx0, hxℓ, ↓reduceIte] at hfalse
        have hsub0 : ℓ - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxℓ)
        have hsubℓ : ℓ - x ≠ ℓ := fun h ↦ hx0 (by linarith)
        simp only [List.map_cons, hitsZeroBefore, hsub0, hsubℓ, ↓reduceIte]
        exact hitsZeroBefore_map_sub hℓ0 ((List.mem_cons.mp h0).resolve_left (Ne.symm hx0))
          ((List.mem_cons.mp hℓ).resolve_left (Ne.symm hxℓ)) hfalse

private lemma card_hitsZeroBefore_le (ℓ i a : ℕ) :
    ((boolLists a).filter fun s ↦
        0 ∈ traj (i : ℤ) s ∧ (ℓ : ℤ) ∈ traj (i : ℤ) s ∧
          hitsZeroBefore (ℓ : ℤ) (traj (i : ℤ) s) = true).card ≤
      startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) a (-(i : ℤ)) := by
  rw [startCrossingWalkCount_hasse_int_eq_card]
  refine Finset.card_le_card_of_injOn (fun s ↦ flipUntilZero (i : ℤ) s) ?_
    (fun s₁ _ s₂ _ h ↦ by
      have hinv := congrArg (flipUntilZero (-(i : ℤ))) h
      rwa [flipUntilZero_neg_involutive, flipUntilZero_neg_involutive] at hinv)
  intro s hs; rw [Finset.mem_coe, Finset.mem_filter, mem_boolLists] at hs ⊢
  rw [flipUntilZero_length]
  exact ⟨hs.1, flipUntilZero_visits_zero_and_target hs.2.1 hs.2.2.1 hs.2.2.2⟩

/-- On the infinite path `SimpleGraph.hasse ℤ`, for `2 ≤ ℓ`, `1 ≤ i ≤ ℓ - 1`, and `1 ≤ a`,
walks of length `a` starting at `i` that cross both `0` and `ℓ` are bounded in number by the sum
of crossing walks starting at `-i` and at `2 * ℓ - i`. -/
theorem startCrossingWalkCount_hasse_int_between_le {ℓ i a : ℕ} (hℓ : 2 ≤ ℓ) (hi1 : 1 ≤ i)
    (hi2 : i ≤ ℓ - 1) (ha : 1 ≤ a) :
    startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) a (i : ℤ) ≤
      startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) a (-(i : ℤ)) +
        startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) a (2 * (ℓ : ℤ) - (i : ℤ)) := by
  by_cases haℓ : a < ℓ
  · have hzero : startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) a (i : ℤ) = 0 := by
      rw [startCrossingWalkCount_hasse_int_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s hs ⟨h0, hℓmem⟩; rw [mem_boolLists] at hs
      rcases two_visit_length_traj h0 hℓmem with h | h <;> rw [hs] at h
      · have : |(i : ℤ) - 0| = i := by simp
        have : |(0 : ℤ) - ℓ| = ℓ := by simp [abs_of_nonpos]
        have := abs_nonneg ((ℓ : ℤ) - endPos (i : ℤ) s); omega
      · have : |(i : ℤ) - ℓ| = (ℓ : ℤ) - i := by rw [abs_sub_comm, abs_of_nonneg (by omega)]
        have : |(ℓ : ℤ) - 0| = ℓ := by simp
        have := abs_nonneg ((0 : ℤ) - endPos (i : ℤ) s); omega
    rw [hzero]; exact Nat.zero_le _
  · have hℓ0 : (ℓ : ℤ) ≠ 0 := by omega
    have hpos : 1 ≤ a := ha.trans (by omega : a ≤ a)
    rw [startCrossingWalkCount_hasse_int_eq_card 0 (ℓ : ℤ) a (i : ℤ)]
    let S := (boolLists a).filter fun s ↦ 0 ∈ traj (i : ℤ) s ∧ (ℓ : ℤ) ∈ traj (i : ℤ) s
    have hsplit := (card_filter_add_card_filter_not S
      fun s ↦ hitsZeroBefore (ℓ : ℤ) (traj (i : ℤ) s) = true).symm
    have h1 : (S.filter fun s ↦ hitsZeroBefore (ℓ : ℤ) (traj (i : ℤ) s) = true).card ≤
        startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) a (-(i : ℤ)) := by
      simpa [S, Finset.filter_filter, and_assoc] using card_hitsZeroBefore_le ℓ i a
    have h2_map : (S.filter fun s ↦ ¬ (hitsZeroBefore (ℓ : ℤ) (traj (i : ℤ) s) = true)).card ≤
        ((boolLists a).filter fun s ↦
          0 ∈ traj ((ℓ - i : ℕ) : ℤ) s ∧ (ℓ : ℤ) ∈ traj ((ℓ - i : ℕ) : ℤ) s ∧
            hitsZeroBefore (ℓ : ℤ) (traj ((ℓ - i : ℕ) : ℤ) s) = true).card := by
      have hcast : ((ℓ - i : ℕ) : ℤ) = (ℓ : ℤ) - (i : ℤ) := by omega
      refine Finset.card_le_card_of_injOn negSigns ?_
        (fun s₁ _ s₂ _ h ↦ by rw [← negSigns_involutive s₁, ← negSigns_involutive s₂, h])
      intro s hs; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, mem_boolLists] at hs
      rcases hs with ⟨⟨hlen, h0, hℓmem⟩, hnot⟩
      rw [Finset.mem_coe, Finset.mem_filter, mem_boolLists, negSigns_length, hcast,
        traj_sub_negSigns]
      exact ⟨hlen, List.mem_map.mpr ⟨(ℓ : ℤ), hℓmem, by ring⟩,
        List.mem_map.mpr ⟨0, h0, by ring⟩,
        hitsZeroBefore_map_sub hℓ0 h0 hℓmem (Bool.eq_false_iff.mpr hnot)⟩
    have h2 : (S.filter fun s ↦ ¬ (hitsZeroBefore (ℓ : ℤ) (traj (i : ℤ) s) = true)).card ≤
        startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) a (2 * (ℓ : ℤ) - (i : ℤ)) := by
      calc (S.filter fun s ↦ ¬ (hitsZeroBefore (ℓ : ℤ) (traj (i : ℤ) s) = true)).card
          ≤ startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) a (-((ℓ - i : ℕ) : ℤ)) :=
            h2_map.trans (card_hitsZeroBefore_le ℓ (ℓ - i) a)
        _ = startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) a (2 * (ℓ : ℤ) - (i : ℤ)) := by
            have href := startCrossingWalkCount_hasse_int_reflect (ℓ : ℤ) (-((ℓ - i : ℕ) : ℤ)) a
            rw [← href, show (ℓ : ℤ) - -((ℓ - i : ℕ) : ℤ) = 2 * (ℓ : ℤ) - (i : ℤ) by omega]
    change S.card ≤ _; have := hpos; omega

private lemma startCrossingWalkCount_hasse_int_eq_zero_of_outside {ℓ s : ℕ} (hs : s ≤ 2 * ℓ)
    {w : ℤ} (hw : w < -(ℓ : ℤ) ∨ 2 * (ℓ : ℤ) < w) :
    startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) s w = 0 := by
  rw [startCrossingWalkCount_hasse_int_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht ⟨h0, hℓ⟩; rw [mem_boolLists] at ht
  rcases hw with hw | hw
  · have := abs_sub_traj_le_length hℓ
    have : (ℓ : ℤ) - w ≤ |w - (ℓ : ℤ)| := by rw [abs_sub_comm]; exact le_abs_self _
    rw [ht] at *; omega
  · have := abs_sub_traj_le_length h0; have : w - 0 ≤ |w - 0| := le_abs_self _; rw [ht] at *; omega
private lemma sum_union_le_nat {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f); omega

private lemma crossingWalkCount_pathGraph_le_four_mul_sum {n ℓ s : ℕ} (hℓ : 2 ≤ ℓ)
    (hs1 : 1 ≤ s) (hs2 : s ≤ 2 * ℓ) {u v : Fin n} (hdist : (pathGraph n).dist u v = ℓ) :
    crossingWalkCount (pathGraph n) u v s ≤
      4 * ∑ i ∈ Finset.range (ℓ + 1),
        startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) s (-(i : ℤ)) := by
  rw [dist_pathGraph] at hdist
  have hpoint : ∃ f : Fin n → ℤ, Function.Injective f ∧ ∀ y : Fin n,
      startCrossingWalkCount (pathGraph n) u v s y ≤
        startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) s (f y) := by
    rcases le_total u.val v.val with huv | hvu
    · refine ⟨fun x ↦ (x.val : ℤ) - u.val,
        fun _ _ h ↦ Fin.ext (by dsimp only at h; omega), fun y ↦ ?_⟩
      rw [startCrossingWalkCount_pathGraph_eq_card, startCrossingWalkCount_hasse_int_eq_card]
      refine Finset.card_le_card fun t ht ↦ ?_; rw [Finset.mem_filter] at ht ⊢
      have htr : traj ((y.val : ℤ) - u.val) t = (traj (y.val : ℤ) t).map (· + -(u.val : ℤ)) := by
        simpa [sub_eq_add_neg] using traj_shift (-(u.val : ℤ)) (y.val : ℤ) t
      rw [htr]; exact ⟨ht.1, List.mem_map.mpr ⟨(u.val : ℤ), ht.2.2.1, by omega⟩,
        List.mem_map.mpr ⟨(v.val : ℤ), ht.2.2.2, by omega⟩⟩
    · refine ⟨fun x ↦ (u.val : ℤ) - x.val,
        fun _ _ h ↦ Fin.ext (by dsimp only at h; omega), fun y ↦ ?_⟩
      rw [startCrossingWalkCount_pathGraph_eq_card, startCrossingWalkCount_hasse_int_eq_card]
      refine Finset.card_le_card_of_injOn negSigns ?_
        (fun s₁ _ s₂ _ h ↦ by rw [← negSigns_involutive s₁, ← negSigns_involutive s₂, h])
      intro t ht; rw [Finset.mem_coe, Finset.mem_filter, mem_boolLists] at ht ⊢
      rw [negSigns_length, traj_sub_negSigns]
      exact ⟨ht.1, List.mem_map.mpr ⟨(u.val : ℤ), ht.2.2.1, by omega⟩,
        List.mem_map.mpr ⟨(v.val : ℤ), ht.2.2.2, by omega⟩⟩
  rcases hpoint with ⟨f, hf_inj, hle_f⟩
  let W : Finset ℤ := Finset.Icc (-(ℓ : ℤ)) (2 * (ℓ : ℤ))
  have hsum_le_W : crossingWalkCount (pathGraph n) u v s ≤
      ∑ w ∈ W, startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) s w := by
    rw [crossingWalkCount_def]
    calc ∑ y : Fin n, startCrossingWalkCount (pathGraph n) u v s y
        ≤ ∑ y : Fin n, startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) s (f y) :=
          Finset.sum_le_sum fun y _ ↦ hle_f y
      _ = ∑ w ∈ Finset.univ.image f, startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) s w :=
          (Finset.sum_image fun _ _ _ _ h ↦ hf_inj h).symm
      _ ≤ ∑ w ∈ Finset.univ.image f ∪ W, startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) s w :=
          Finset.sum_le_sum_of_subset Finset.subset_union_left
      _ = ∑ w ∈ W, startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) s w := by
          symm; refine Finset.sum_subset Finset.subset_union_right fun w _ hwW ↦ ?_
          rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hwW
          exact startCrossingWalkCount_hasse_int_eq_zero_of_outside hs2 hwW
  let W₁ : Finset ℤ := (Finset.range (ℓ + 1)).image fun i : ℕ ↦ -(i : ℤ)
  let W₂ : Finset ℤ := (Finset.Ico 1 ℓ).image fun i : ℕ ↦ (i : ℤ)
  let W₃ : Finset ℤ := (Finset.range (ℓ + 1)).image fun i : ℕ ↦ (ℓ : ℤ) + (i : ℤ)
  have hW_sub : W ⊆ W₁ ∪ (W₂ ∪ W₃) := fun w hw ↦ by
    rw [Finset.mem_Icc] at hw
    simp only [W₁, W₂, W₃, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
    by_cases hw0 : w ≤ 0
    · left; exact ⟨(-w).toNat, by omega, by omega⟩
    · right; by_cases hwℓ : w < (ℓ : ℤ)
      · left; exact ⟨w.toNat, by omega, by omega⟩
      · right; exact ⟨(w - (ℓ : ℤ)).toNat, by omega, by omega⟩
  let A := ∑ i ∈ Finset.range (ℓ + 1), startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) s (-(i : ℤ))
  have hW1 : ∑ w ∈ W₁, startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) s w = A :=
    Finset.sum_image fun _ _ _ _ h ↦ by omega
  have hW3 : ∑ w ∈ W₃, startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) s w = A := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ by omega]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simpa [sub_neg_eq_add] using startCrossingWalkCount_hasse_int_reflect (ℓ : ℤ) (-(i : ℤ)) s
  have hW2 : ∑ w ∈ W₂, startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) s w ≤ 2 * A := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ by omega]
    calc ∑ i ∈ Finset.Ico 1 ℓ, startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) s (i : ℤ)
        ≤ ∑ i ∈ Finset.Ico 1 ℓ,
            (startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) s (-(i : ℤ)) +
              startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) s (2 * (ℓ : ℤ) - (i : ℤ))) :=
          Finset.sum_le_sum fun i hi ↦ by
            rw [Finset.mem_Ico] at hi
            exact startCrossingWalkCount_hasse_int_between_le hℓ hi.1 (by omega) hs1
      _ = (∑ i ∈ Finset.Ico 1 ℓ, startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) s (-(i : ℤ))) +
            ∑ i ∈ Finset.Ico 1 ℓ,
              startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) s (2 * (ℓ : ℤ) - (i : ℤ)) :=
          Finset.sum_add_distrib
      _ ≤ A + A := by
          refine Nat.add_le_add (Finset.sum_le_sum_of_subset fun i hi ↦ by
              rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega) ?_
          have hbij : ∑ i ∈ Finset.Ico 1 ℓ,
                startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) s (2 * (ℓ : ℤ) - (i : ℤ)) =
              ∑ j ∈ Finset.Ico 1 ℓ,
                startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) s (-(j : ℤ)) := by
            refine Finset.sum_bij (fun i _ ↦ ℓ - i)
              (fun i hi ↦ by rw [Finset.mem_Ico] at hi ⊢; omega)
              (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Ico] at hi₁ hi₂; omega)
              (fun j hj ↦ by
                rw [Finset.mem_Ico] at hj; exact ⟨ℓ - j, by rw [Finset.mem_Ico]; omega, by omega⟩)
              (fun i hi ↦ by
                rw [Finset.mem_Ico] at hi
                have href := startCrossingWalkCount_hasse_int_reflect (ℓ : ℤ) (-((ℓ - i : ℕ) : ℤ)) s
                rw [← href, show (ℓ : ℤ) - -((ℓ - i : ℕ) : ℤ) = 2 * (ℓ : ℤ) - (i : ℤ) by omega])
          rw [hbij]; exact Finset.sum_le_sum_of_subset fun j hj ↦ by
            rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
      _ = 2 * A := by ring
  calc crossingWalkCount (pathGraph n) u v s
      ≤ ∑ w ∈ W, startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) s w := hsum_le_W
    _ ≤ ∑ w ∈ W₁ ∪ (W₂ ∪ W₃), startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) s w :=
        Finset.sum_le_sum_of_subset hW_sub
    _ ≤ (∑ w ∈ W₁, startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) s w) +
          ((∑ w ∈ W₂, startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) s w) +
            ∑ w ∈ W₃, startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) s w) :=
        (sum_union_le_nat _ _ _).trans (Nat.add_le_add_left (sum_union_le_nat _ _ _) _)
    _ ≤ A + (2 * A + A) := by omega
    _ = 4 * A := by ring

private def flipAfter (M y : ℤ) : List Bool → List Bool
  | [] => []
  | b :: s => if y = M then (!b) :: negSigns s else b :: flipAfter M (y + stepInt b) s
private lemma flipAfter_length (M : ℤ) :
    ∀ (y : ℤ) (s : List Bool), (flipAfter M y s).length = s.length
  | _, [] => rfl
  | y, b :: s => by by_cases hy : y = M <;> simp [flipAfter, hy, negSigns_length, flipAfter_length]
private lemma flipAfter_involutive (M : ℤ) : ∀ (y : ℤ) (s : List Bool),
    flipAfter M y (flipAfter M y s) = s
  | _, [] => rfl
  | y, b :: s => by
    by_cases hy : y = M <;> simp [flipAfter, hy, negSigns_involutive, flipAfter_involutive]

private lemma endPos_flipAfter {M : ℤ} : ∀ {y : ℤ} {s : List Bool},
    M ∈ traj y s → endPos y (flipAfter M y s) = 2 * M - endPos y s
  | _, [], hM => by
    simp only [traj, List.mem_singleton] at hM; subst hM; simp [flipAfter, endPos]; ring
  | y, b :: s, hM => by
    by_cases hy : y = M
    · subst hy; have hsub := endPos_sub_negSigns (2 * y) y (b :: s)
      rw [show 2 * y - y = y by ring] at hsub; simpa [flipAfter, negSigns] using hsub
    · simp only [flipAfter, hy, ↓reduceIte, endPos]
      exact endPos_flipAfter ((List.mem_cons.mp hM).resolve_left (Ne.symm hy))

private lemma mem_traj_flipAfter {M : ℤ} : ∀ {y : ℤ} {s : List Bool},
    M ∈ traj y s → M ∈ traj y (flipAfter M y s)
  | _, [], hM => hM
  | y, b :: s, hM => by
    by_cases hy : y = M
    · subst hy; simp [flipAfter, traj]
    · simp only [flipAfter, hy, ↓reduceIte, traj, List.mem_cons]
      exact Or.inr (mem_traj_flipAfter ((List.mem_cons.mp hM).resolve_left (Ne.symm hy)))

private lemma card_reach_target_eq {M y : ℤ} (hyM : y ≤ M) (N : ℕ) :
    ((boolLists N).filter fun s ↦ M ∈ traj y s).card =
      ((boolLists N).filter fun s ↦ M ≤ endPos y s).card +
        ((boolLists N).filter fun s ↦ M + 1 ≤ endPos y s).card := by
  let S := (boolLists N).filter fun s ↦ M ∈ traj y s
  have hsplit := (card_filter_add_card_filter_not S fun s ↦ M ≤ endPos y s).symm
  have h1 : S.filter (fun s ↦ M ≤ endPos y s) = (boolLists N).filter (fun s ↦ M ≤ endPos y s) := by
    ext s; simp only [S, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
      fun h ↦ ⟨⟨h.1, mem_traj_of_le_of_exists_ge hyM ⟨endPos y s, endPos_mem_traj y s, h.2⟩⟩, h.2⟩⟩
  have h2 : (S.filter fun s ↦ ¬ M ≤ endPos y s).card =
      ((boolLists N).filter fun s ↦ M + 1 ≤ endPos y s).card := by
    refine Finset.card_bij (fun s _ ↦ flipAfter M y s) ?_
      (fun s₁ _ s₂ _ h ↦ by rw [← flipAfter_involutive M y s₁, ← flipAfter_involutive M y s₂, h]) ?_
    · intro s hs; rw [Finset.mem_filter, Finset.mem_filter, mem_boolLists] at hs
      rw [Finset.mem_filter, mem_boolLists, flipAfter_length, endPos_flipAfter hs.1.2]
      exact ⟨hs.1.1, by omega⟩
    · intro t ht; rw [Finset.mem_filter, mem_boolLists] at ht
      have hMt : M ∈ traj y t :=
        mem_traj_of_le_of_exists_ge hyM ⟨endPos y t, endPos_mem_traj y t, by omega⟩
      refine ⟨flipAfter M y t, ?_, flipAfter_involutive M y t⟩
      rw [Finset.mem_filter, Finset.mem_filter, mem_boolLists, flipAfter_length,
        endPos_flipAfter hMt]
      exact ⟨⟨ht.1, mem_traj_flipAfter hMt⟩, by omega⟩
  rw [hsplit, h1, h2]

private lemma card_endPos_ge_eq_sum_choose (ℓ a i c : ℕ) :
    ((boolLists (ℓ + a)).filter fun s ↦
        (ℓ : ℤ) + (c : ℤ) ≤ endPos (-(i : ℤ)) s).card =
      ∑ m ∈ Finset.range (a / 2 + 1), if 2 * m + i + c ≤ a then (ℓ + a).choose m else 0 := by
  let T := (boolLists (ℓ + a)).filter fun s ↦ (ℓ : ℤ) + (c : ℤ) ≤ endPos (-(i : ℤ)) s
  have hiff : ∀ s ∈ boolLists (ℓ + a),
      (ℓ : ℤ) + (c : ℤ) ≤ endPos (-(i : ℤ)) s ↔ 2 * s.count false + i + c ≤ a := fun s hs ↦ by
    rw [mem_boolLists] at hs; rw [endPos_eq_add_length_sub_two_count_false, hs]; omega
  have hpart : T.card = ∑ m ∈ Finset.range (a / 2 + 1), (T.filter fun s ↦ s.count false = m).card :=
    Finset.card_eq_sum_card_fiberwise fun s hs ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hs
      have := (hiff s hs.1).mp hs.2; rw [Finset.mem_coe, Finset.mem_range]; omega
  rw [hpart]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hcond : 2 * m + i + c ≤ a
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim]
    have hfilt : T.filter (fun s ↦ s.count false = m) =
        (boolLists (ℓ + a)).filter (fun s ↦ s.count false = m) := by
      ext s; simp only [T, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hs, hm⟩ ↦ ⟨⟨hs, (hiff s hs).mpr (by omega)⟩, hm⟩⟩
    rw [hfilt, card_boolLists_count_false]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro s hs hmeq; rw [Finset.mem_filter] at hs; have := (hiff s hs.1).mp hs.2; omega

private lemma sum_startCrossingWalkCount_neg_eq {ℓ a : ℕ} (ha : a ≤ ℓ) :
    ∑ i ∈ Finset.range (ℓ + 1),
        startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) (ℓ + a) (-(i : ℤ)) =
      ∑ m ∈ Finset.range (a / 2 + 1), (2 * (a - 2 * m) + 1) * (ℓ + a).choose m := by
  have hpoint : ∀ i : ℕ,
      startCrossingWalkCount (hasse ℤ) 0 (ℓ : ℤ) (ℓ + a) (-(i : ℤ)) =
        (∑ m ∈ Finset.range (a / 2 + 1), if 2 * m + i ≤ a then (ℓ + a).choose m else 0) +
          ∑ m ∈ Finset.range (a / 2 + 1), if 2 * m + i + 1 ≤ a then (ℓ + a).choose m else 0 := by
    intro i; rw [startCrossingWalkCount_hasse_int_eq_card]
    have hfilt : ((boolLists (ℓ + a)).filter fun s ↦
          0 ∈ traj (-(i : ℤ)) s ∧ (ℓ : ℤ) ∈ traj (-(i : ℤ)) s) =
        ((boolLists (ℓ + a)).filter fun s ↦ (ℓ : ℤ) ∈ traj (-(i : ℤ)) s) := by
      ext s; simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun ⟨hs, hℓmem⟩ ↦
        ⟨hs, mem_traj_of_le_of_exists_ge (by omega) ⟨(ℓ : ℤ), hℓmem, by omega⟩, hℓmem⟩⟩
    rw [hfilt, card_reach_target_eq (by omega) (ℓ + a)]
    simpa using congrArg₂ (· + ·)
      (card_endPos_ge_eq_sum_choose ℓ a i 0) (card_endPos_ge_eq_sum_choose ℓ a i 1)
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_comm,
    Finset.sum_comm (s := Finset.range (ℓ + 1)) (t := Finset.range (a / 2 + 1)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [Finset.mem_range] at hm
  have hc0 : (∑ i ∈ Finset.range (ℓ + 1), if 2 * m + i ≤ a then (ℓ + a).choose m else 0) =
      (a - 2 * m + 1) * (ℓ + a).choose m := by
    rw [← Finset.sum_filter, show (Finset.range (ℓ + 1)).filter (fun i ↦ 2 * m + i ≤ a) =
        Finset.range (a - 2 * m + 1) by ext; simp only [Finset.mem_filter, Finset.mem_range]; omega,
      Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hc1 : (∑ i ∈ Finset.range (ℓ + 1), if 2 * m + i + 1 ≤ a then (ℓ + a).choose m else 0) =
      (a - 2 * m) * (ℓ + a).choose m := by
    rw [← Finset.sum_filter, show (Finset.range (ℓ + 1)).filter (fun i ↦ 2 * m + i + 1 ≤ a) =
        Finset.range (a - 2 * m) by ext; simp only [Finset.mem_filter, Finset.mem_range]; omega,
      Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hc0, hc1]; ring

end HasseIntReflection

/-! ### 5. Generating Series Upper Bound for Path Crossing Walk Counts -/

section CrossingWalkSeriesBound

private lemma sum_two_mul_add_one_div_pow_le {x : ℝ} (hx : 1 < x) (K : ℕ) :
    (∑ r ∈ Finset.range K, (2 * (r : ℝ) + 1) / x ^ r) ≤ x * (x + 1) / (x - 1) ^ 2 := by
  let F : ℕ → ℝ := fun r ↦ (2 * (r : ℝ) * (x - 1) + (x + 1)) * x / ((x - 1) ^ 2 * x ^ r)
  have hx0 : 0 < x := by linarith
  have hx1 : x - 1 ≠ 0 := by linarith
  have hstep : ∀ r : ℕ, F r - F (r + 1) = (2 * (r : ℝ) + 1) / x ^ r := fun r ↦ by
    dsimp only [F]; rw [pow_succ]; push_cast; field_simp; ring
  have htele : ∀ k : ℕ, (∑ r ∈ Finset.range k, (2 * (r : ℝ) + 1) / x ^ r) = F 0 - F k := fun k ↦ by
    induction k with
    | zero => simp [F]
    | succ k ih => rw [Finset.sum_range_succ, ih, ← hstep k]; ring
  have hFK : 0 ≤ F K := by dsimp only [F]; positivity
  have hF0 : F 0 = x * (x + 1) / (x - 1) ^ 2 := by dsimp only [F]; simp; ring
  rw [htele K, ← hF0]; linarith

private lemma crossingWalkCount_pathGraph_eq_zero_of_lt_dist {n ℓ k : ℕ} {u v : Fin n}
    (hdist : (pathGraph n).dist u v = ℓ) (hk : k < ℓ) :
    crossingWalkCount (pathGraph n) u v k = 0 := by
  rw [crossingWalkCount_pathGraph_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ⟨y, s⟩ hp ⟨hu, hv⟩
  rw [pathWalks, Finset.mem_filter, Finset.mem_product, mem_boolLists] at hp
  rw [dist_pathGraph] at hdist
  have habs : |(u.val : ℤ) - v.val| = (ℓ : ℤ) := by
    rcases le_total u.val v.val with huv | hvu
    · rw [abs_sub_comm, abs_of_nonneg (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  have hk' : (k : ℤ) < (ℓ : ℤ) := by exact_mod_cast hk
  rcases two_visit_length_traj hu hv with h | h <;> [skip; rw [abs_sub_comm (v.val : ℤ) u.val] at h]
  all_goals
    rw [hp.1.2, habs] at h
    have := abs_nonneg ((y.val : ℤ) - u.val)
    have := abs_nonneg ((v.val : ℤ) - endPos (y.val : ℤ) s)
    have := abs_nonneg ((y.val : ℤ) - v.val)
    have := abs_nonneg ((u.val : ℤ) - endPos (y.val : ℤ) s)
    linarith

private lemma sum_crossingWalkCount_window_le {n ℓ : ℕ} (hℓ : 2 ≤ ℓ) {u v : Fin n}
    (hdist : (pathGraph n).dist u v = ℓ) {x : ℝ} (hx : 5 ≤ x) :
    (∑ s ∈ Finset.range (2 * ℓ),
        (crossingWalkCount (pathGraph n) u v (s + 1) : ℝ) / x ^ (s + 1)) ≤
      1 / x ^ ℓ * (10 * x / (x - 1) * Real.exp (2 * (ℓ : ℝ) / x ^ 2)) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hwindow_eq :
      (∑ s ∈ Finset.range (2 * ℓ),
          (crossingWalkCount (pathGraph n) u v (s + 1) : ℝ) / x ^ (s + 1)) =
        ∑ a ∈ Finset.range (ℓ + 1),
          (crossingWalkCount (pathGraph n) u v (ℓ + a) : ℝ) / x ^ (ℓ + a) := by
    rw [show 2 * ℓ = (ℓ - 1) + (ℓ + 1) by omega, Finset.sum_range_add]
    have hzero : (∑ s ∈ Finset.range (ℓ - 1),
        (crossingWalkCount (pathGraph n) u v (s + 1) : ℝ) / x ^ (s + 1)) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        rw [Finset.mem_range] at hs
        rw [crossingWalkCount_pathGraph_eq_zero_of_lt_dist hdist (by omega)]; simp
    rw [hzero, zero_add]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [show ℓ - 1 + a + 1 = ℓ + a by omega]
  rw [hwindow_eq]; let B : ℕ → ℝ := fun m ↦ (2 * (ℓ : ℝ)) ^ m / (m.factorial : ℝ)
  have hterm_le : ∀ a ∈ Finset.range (ℓ + 1),
      (crossingWalkCount (pathGraph n) u v (ℓ + a) : ℝ) / x ^ (ℓ + a) ≤
        4 / x ^ ℓ * ∑ m ∈ Finset.range (ℓ / 2 + 1),
          if 2 * m ≤ a then (2 * ((a - 2 * m : ℕ) : ℝ) + 1) / x ^ a * B m else 0 := by
    intro a ha; rw [Finset.mem_range] at ha
    have hnat : crossingWalkCount (pathGraph n) u v (ℓ + a) ≤
        4 * ∑ m ∈ Finset.range (a / 2 + 1), (2 * (a - 2 * m) + 1) * (ℓ + a).choose m := by
      rw [← sum_startCrossingWalkCount_neg_eq (by omega)]
      exact crossingWalkCount_pathGraph_le_four_mul_sum hℓ (by omega) (by omega) hdist
    have hreal1 : (crossingWalkCount (pathGraph n) u v (ℓ + a) : ℝ) ≤
        4 * ∑ m ∈ Finset.range (a / 2 + 1), (2 * ((a - 2 * m : ℕ) : ℝ) + 1) * B m := by
      calc (crossingWalkCount (pathGraph n) u v (ℓ + a) : ℝ)
          ≤ ((4 * ∑ m ∈ Finset.range (a / 2 + 1),
              (2 * (a - 2 * m) + 1) * (ℓ + a).choose m : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = 4 * ∑ m ∈ Finset.range (a / 2 + 1),
              (2 * ((a - 2 * m : ℕ) : ℝ) + 1) * ((ℓ + a).choose m : ℝ) := by push_cast; rfl
        _ ≤ 4 * ∑ m ∈ Finset.range (a / 2 + 1), (2 * ((a - 2 * m : ℕ) : ℝ) + 1) * B m := by
            gcongr with m _
            calc ((ℓ + a).choose m : ℝ)
                ≤ ((ℓ + a : ℕ) : ℝ) ^ m / (m.factorial : ℝ) := choose_cast_le_pow_div_factorial _ m
              _ ≤ (2 * (ℓ : ℝ)) ^ m / (m.factorial : ℝ) := by
                  gcongr; exact_mod_cast (by omega : ℓ + a ≤ 2 * ℓ)
    calc (crossingWalkCount (pathGraph n) u v (ℓ + a) : ℝ) / x ^ (ℓ + a)
        ≤ (4 * ∑ m ∈ Finset.range (a / 2 + 1),
            (2 * ((a - 2 * m : ℕ) : ℝ) + 1) * B m) / (x ^ ℓ * x ^ a) := by rw [← pow_add]; gcongr
      _ = 4 / x ^ ℓ * ∑ m ∈ Finset.range (a / 2 + 1),
            (2 * ((a - 2 * m : ℕ) : ℝ) + 1) / x ^ a * B m := by
          rw [mul_div_mul_comm, Finset.sum_div]
          congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
      _ = 4 / x ^ ℓ * ∑ m ∈ Finset.range (ℓ / 2 + 1),
            if 2 * m ≤ a then (2 * ((a - 2 * m : ℕ) : ℝ) + 1) / x ^ a * B m else 0 := by
          congr 1; rw [← Finset.sum_filter,
            show (Finset.range (ℓ / 2 + 1)).filter (fun m ↦ 2 * m ≤ a) = Finset.range (a / 2 + 1) by
              ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega]
  calc (∑ a ∈ Finset.range (ℓ + 1),
          (crossingWalkCount (pathGraph n) u v (ℓ + a) : ℝ) / x ^ (ℓ + a))
      ≤ ∑ a ∈ Finset.range (ℓ + 1), 4 / x ^ ℓ * ∑ m ∈ Finset.range (ℓ / 2 + 1),
          if 2 * m ≤ a then (2 * ((a - 2 * m : ℕ) : ℝ) + 1) / x ^ a * B m else 0 :=
        Finset.sum_le_sum hterm_le
    _ = 4 / x ^ ℓ * ∑ m ∈ Finset.range (ℓ / 2 + 1), ∑ a ∈ Finset.range (ℓ + 1),
          if 2 * m ≤ a then (2 * ((a - 2 * m : ℕ) : ℝ) + 1) / x ^ a * B m else 0 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 4 / x ^ ℓ * ∑ m ∈ Finset.range (ℓ / 2 + 1),
          ((2 * (ℓ : ℝ) / x ^ 2) ^ m / (m.factorial : ℝ)) * (x * (x + 1) / (x - 1) ^ 2) := by
        gcongr with m hm; rw [Finset.mem_range] at hm; rw [← Finset.sum_filter,
          show (Finset.range (ℓ + 1)).filter (fun a ↦ 2 * m ≤ a) = Finset.Ico (2 * m) (ℓ + 1) by
            ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega,
          Finset.sum_Ico_eq_sum_range]
        have hinner : (∑ r ∈ Finset.range (ℓ + 1 - 2 * m),
            (2 * ((2 * m + r - 2 * m : ℕ) : ℝ) + 1) / x ^ (2 * m + r) * B m) =
          ((2 * (ℓ : ℝ) / x ^ 2) ^ m / (m.factorial : ℝ)) *
            ∑ r ∈ Finset.range (ℓ + 1 - 2 * m), (2 * (r : ℝ) + 1) / x ^ r := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Nat.add_sub_cancel_left]; dsimp only [B]; rw [div_pow, ← pow_mul, pow_add]; field_simp
        rw [hinner]; gcongr; exact sum_two_mul_add_one_div_pow_le hx1 (ℓ + 1 - 2 * m)
    _ = 4 / x ^ ℓ * (x * (x + 1) / (x - 1) ^ 2) *
          ∑ m ∈ Finset.range (ℓ / 2 + 1), (2 * (ℓ : ℝ) / x ^ 2) ^ m / (m.factorial : ℝ) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ 1 / x ^ ℓ * (10 * x / (x - 1)) * Real.exp (2 * (ℓ : ℝ) / x ^ 2) := by
        have hexp := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * (ℓ : ℝ) / x ^ 2) (ℓ / 2 + 1)
        have hsum_nn : 0 ≤ ∑ m ∈ Finset.range (ℓ / 2 + 1),
            (2 * (ℓ : ℝ) / x ^ 2) ^ m / (m.factorial : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        have hrat : 4 / x ^ ℓ * (x * (x + 1) / (x - 1) ^ 2) ≤ 1 / x ^ ℓ * (10 * x / (x - 1)) := by
          have hsub_pos : 0 < x - 1 := by linarith
          have h4_10 : 4 * (x + 1) / (x - 1) ≤ 10 := by rw [div_le_iff₀ hsub_pos]; linarith
          calc 4 / x ^ ℓ * (x * (x + 1) / (x - 1) ^ 2)
              = (1 / x ^ ℓ) * (x / (x - 1)) * (4 * (x + 1) / (x - 1)) := by
                have hne : x - 1 ≠ 0 := ne_of_gt hsub_pos; field_simp
            _ ≤ (1 / x ^ ℓ) * (x / (x - 1)) * 10 := by gcongr
            _ = 1 / x ^ ℓ * (10 * x / (x - 1)) := by ring
        exact mul_le_mul hrat hexp hsum_nn (by positivity)
    _ = 1 / x ^ ℓ * (10 * x / (x - 1) * Real.exp (2 * (ℓ : ℝ) / x ^ 2)) := by ring

/-- Summability of the crossing-walk generating series
$\sum_{s=0}^\infty W^{s+1}_{u,v}(P_n) / x^{s+1}$ on `pathGraph n` whenever `2 < x`. -/
theorem summable_crossingWalkCount_pathGraph {n : ℕ} (u v : Fin n) {x : ℝ} (hx : 2 < x) :
    Summable fun s : ℕ ↦ (crossingWalkCount (pathGraph n) u v (s + 1) : ℝ) / x ^ (s + 1) := by
  have hx0 : 0 < x := by linarith
  have hgeom : Summable fun s : ℕ ↦ (n : ℝ) * (2 / x) * (2 / x) ^ s :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hx0).mpr hx)).mul_left _
  refine Summable.of_nonneg_of_le (fun s ↦ by positivity) (fun s ↦ ?_) hgeom
  have hle := (crossingWalkCount_le_walkCount (pathGraph n) u v (s + 1)).trans
    (walkCount_pathGraph_le (n := n) (s := s + 1))
  calc (crossingWalkCount (pathGraph n) u v (s + 1) : ℝ) / x ^ (s + 1)
      ≤ ((n * 2 ^ (s + 1) : ℕ) : ℝ) / x ^ (s + 1) := by gcongr
    _ = (n : ℝ) * (2 / x) * (2 / x) ^ s := by
        push_cast; rw [div_pow, pow_succ', pow_succ']; field_simp

private lemma tsum_crossingWalkCount_tail_le {n ℓ : ℕ} (hℓ : 2 ≤ ℓ) (u v : Fin n) {x : ℝ}
    (hx : max (Real.sqrt (n : ℝ)) 5 ≤ x) :
    (∑' j : ℕ,
        (crossingWalkCount (pathGraph n) u v (j + 2 * ℓ + 1) : ℝ) / x ^ (j + 2 * ℓ + 1)) ≤
      1 / x ^ ℓ * (32 / (x - 4)) := by
  have hx_sqrt : Real.sqrt (n : ℝ) ≤ x := le_of_max_le_left hx
  have hx5 : 5 ≤ x := le_of_max_le_right hx
  have hx0 : 0 < x := by linarith
  have hn_sq : (n : ℝ) ≤ x ^ 2 := by
    calc (n : ℝ) = Real.sqrt (n : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
      _ ≤ x ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx_sqrt 2
  have hsum_lhs : Summable fun j : ℕ ↦
      (crossingWalkCount (pathGraph n) u v (j + 2 * ℓ + 1) : ℝ) / x ^ (j + 2 * ℓ + 1) :=
    (summable_crossingWalkCount_pathGraph u v (by linarith : 2 < x)).comp_injective
      (add_left_injective (2 * ℓ))
  have h4x_lt : 4 / x < 1 := (div_lt_one hx0).mpr (by linarith)
  have hsum_rhs : Summable fun j : ℕ ↦ (32 / (x ^ ℓ * x)) * (4 / x) ^ j :=
    (summable_geometric_of_lt_one (by positivity) h4x_lt).mul_left _
  have hterm : ∀ j : ℕ,
      (crossingWalkCount (pathGraph n) u v (j + 2 * ℓ + 1) : ℝ) / x ^ (j + 2 * ℓ + 1) ≤
        (32 / (x ^ ℓ * x)) * (4 / x) ^ j := fun j ↦ by
    have hnat : crossingWalkCount (pathGraph n) u v (j + 2 * ℓ + 1) ≤ n * 2 ^ (j + 2 * ℓ + 1) :=
      (crossingWalkCount_le_walkCount _ u v _).trans walkCount_pathGraph_le
    have hexp_num : j + 2 * ℓ + 1 = 3 + 2 * (ℓ - 1) + j := by omega
    have hexp_den : j + 2 * ℓ + 1 = 2 + ℓ + (ℓ - 1 + j) := by omega
    have h2_le_4 : (2 : ℝ) ^ j ≤ (4 : ℝ) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
    have hpow_num : ((n * 2 ^ (j + 2 * ℓ + 1) : ℕ) : ℝ) ≤ x ^ 2 * 8 * (4 : ℝ) ^ (ℓ - 1 + j) := by
      push_cast; rw [hexp_num, pow_add, pow_add, pow_mul]; norm_num
      calc (n : ℝ) * (8 * (4 : ℝ) ^ (ℓ - 1) * (2 : ℝ) ^ j)
          ≤ x ^ 2 * (8 * (4 : ℝ) ^ (ℓ - 1) * (4 : ℝ) ^ j) := by gcongr
        _ = x ^ 2 * 8 * (4 : ℝ) ^ (ℓ - 1 + j) := by rw [pow_add]; ring
    have hpow_le : (4 / x) ^ (ℓ - 1 + j) ≤ (4 / x) ^ (j + 1) :=
      pow_le_pow_of_le_one (by positivity) (le_of_lt h4x_lt) (by omega)
    calc (crossingWalkCount (pathGraph n) u v (j + 2 * ℓ + 1) : ℝ) / x ^ (j + 2 * ℓ + 1)
        ≤ ((n * 2 ^ (j + 2 * ℓ + 1) : ℕ) : ℝ) / x ^ (j + 2 * ℓ + 1) := by gcongr
      _ ≤ (x ^ 2 * 8 * (4 : ℝ) ^ (ℓ - 1 + j)) / x ^ (j + 2 * ℓ + 1) := by gcongr
      _ = (8 / x ^ ℓ) * (4 / x) ^ (ℓ - 1 + j) := by
          rw [hexp_den, pow_add, pow_add, div_pow]; field_simp; rw [pow_add, pow_add]; ring
      _ ≤ (8 / x ^ ℓ) * (4 / x) ^ (j + 1) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (32 / (x ^ ℓ * x)) * (4 / x) ^ j := by rw [pow_succ]; field_simp; ring
  calc (∑' j : ℕ,
          (crossingWalkCount (pathGraph n) u v (j + 2 * ℓ + 1) : ℝ) / x ^ (j + 2 * ℓ + 1))
      ≤ ∑' j : ℕ, (32 / (x ^ ℓ * x)) * (4 / x) ^ j := hsum_lhs.tsum_le_tsum hterm hsum_rhs
    _ = (32 / (x ^ ℓ * x)) * (1 - 4 / x)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) h4x_lt]
    _ = 1 / x ^ ℓ * (32 / (x - 4)) := by
        have hx4 : x - 4 ≠ 0 := by linarith
        field_simp

/-- Upper bound on the infinite crossing-walk series $\sum_{s=1}^\infty W^s_{u,v}(P_n) / x^s$ for
two vertices `u, v` at distance `ℓ ≥ 2` in `pathGraph n` whenever `max (√n) 5 ≤ x`. -/
theorem crossingWalkCount_series_pathGraph_le {n ℓ : ℕ} {u v : Fin n}
    (hdist : (pathGraph n).dist u v = ℓ) (hℓ : 2 ≤ ℓ) {x : ℝ}
    (hx : max (Real.sqrt (n : ℝ)) 5 ≤ x) :
    (∑' s : ℕ, (crossingWalkCount (pathGraph n) u v (s + 1) : ℝ) / x ^ (s + 1)) ≤
      1 / x ^ ℓ * (10 * x / (x - 1) * Real.exp (2 * (ℓ : ℝ) / x ^ 2) + 32 / (x - 4)) := by
  have hx5 : 5 ≤ x := le_of_max_le_right hx
  have hsum := summable_crossingWalkCount_pathGraph u v (by linarith : 2 < x)
  rw [← hsum.sum_add_tsum_nat_add (2 * ℓ)]
  have hwin := sum_crossingWalkCount_window_le hℓ hdist hx5
  have htail := tsum_crossingWalkCount_tail_le hℓ u v hx
  calc (∑ s ∈ Finset.range (2 * ℓ),
          (crossingWalkCount (pathGraph n) u v (s + 1) : ℝ) / x ^ (s + 1)) +
        ∑' j : ℕ,
          (crossingWalkCount (pathGraph n) u v (j + 2 * ℓ + 1) : ℝ) / x ^ (j + 2 * ℓ + 1)
      ≤ 1 / x ^ ℓ * (10 * x / (x - 1) * Real.exp (2 * (ℓ : ℝ) / x ^ 2)) +
          1 / x ^ ℓ * (32 / (x - 4)) := add_le_add hwin htail
    _ = 1 / x ^ ℓ * (10 * x / (x - 1) * Real.exp (2 * (ℓ : ℝ) / x ^ 2) + 32 / (x - 4)) := by ring

/-- Specialization of `crossingWalkCount_series_pathGraph_le` to vertices `0` and `ℓ` in
`pathGraph n` for `3 ≤ n` and `2 ≤ ℓ ≤ n - 1`. -/
theorem crossingWalkCount_series_pathGraph_zero_le {n ℓ : ℕ} (hn : 3 ≤ n) (hℓ1 : 2 ≤ ℓ)
    (hℓ2 : ℓ ≤ n - 1) {x : ℝ} (hx : max (Real.sqrt (n : ℝ)) 5 ≤ x) :
    (∑' s : ℕ, (crossingWalkCount (pathGraph n) ⟨0, by omega⟩ ⟨ℓ, by omega⟩ (s + 1) : ℝ) /
        x ^ (s + 1)) ≤
      1 / x ^ ℓ * (10 * x / (x - 1) * Real.exp (2 * (ℓ : ℝ) / x ^ 2) + 32 / (x - 4)) := by
  refine crossingWalkCount_series_pathGraph_le ?_ hℓ1 hx
  rw [dist_pathGraph]; change max (0 - ℓ) (ℓ - 0) = ℓ; omega

private lemma iso_dist_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) : H.dist (e u) (e v) = G.dist u v := by
  by_cases hr : G.Reachable u v
  · have hr' : H.Reachable (e u) (e v) := by rcases hr with ⟨p⟩; exact ⟨p.map e.toHom⟩
    apply le_antisymm (e.toHom.dist_le hr)
    have hsymm := e.symm.toHom.dist_le hr'
    rwa [show e.symm.toHom (e u) = u from e.symm_apply_apply u,
      show e.symm.toHom (e v) = v from e.symm_apply_apply v] at hsymm
  · have hr' : ¬ H.Reachable (e u) (e v) := fun ⟨q⟩ ↦
      hr ⟨(q.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)⟩
    rw [dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr hr),
      dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr hr')]

/-- Summability of the crossing-walk generating series $\sum_{s=0}^\infty W^{s+1}_{u,v}(G) /
x^{s+1}$ for any finite graph `G` isomorphic to `pathGraph n` and any `x > 2`. -/
theorem summable_crossingWalkCount_of_iso_pathGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} (hiso : Nonempty (G ≃g pathGraph n)) (u v : V) {x : ℝ} (hx : 2 < x) :
    Summable fun s : ℕ ↦ (crossingWalkCount G u v (s + 1) : ℝ) / x ^ (s + 1) := by
  rcases hiso with ⟨e⟩
  have hfun : (fun s : ℕ ↦ (crossingWalkCount G u v (s + 1) : ℝ) / x ^ (s + 1)) =
      fun s : ℕ ↦ (crossingWalkCount (pathGraph n) (e u) (e v) (s + 1) : ℝ) / x ^ (s + 1) := by
    ext s; rw [crossingWalkCount_map_iso]
  rw [hfun]; exact summable_crossingWalkCount_pathGraph (e u) (e v) hx

/-- For any finite graph `G` isomorphic to `pathGraph n`, two vertices `u, v` at distance `ℓ ≥ 2`
in `G`, and `max (√n) 5 ≤ x`, the infinite crossing-walk generating series satisfies
$\sum_{s=1}^\infty W^s_{u,v}(G) / x^s \le \frac{1}{x^\ell} \bigl(\frac{10x}{x-1}
e^{2\ell / x^2} + \frac{32}{x - 4}\bigr)$. -/
theorem crossingWalkCount_series_le_of_iso_pathGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n ℓ : ℕ} (hiso : Nonempty (G ≃g pathGraph n)) {u v : V} (hdist : G.dist u v = ℓ)
    (hℓ : 2 ≤ ℓ) {x : ℝ} (hx : max (Real.sqrt (n : ℝ)) 5 ≤ x) :
    (∑' s : ℕ, (crossingWalkCount G u v (s + 1) : ℝ) / x ^ (s + 1)) ≤
      1 / x ^ ℓ * (10 * x / (x - 1) * Real.exp (2 * (ℓ : ℝ) / x ^ 2) + 32 / (x - 4)) := by
  rcases hiso with ⟨e⟩
  have hfun : (fun s : ℕ ↦ (crossingWalkCount G u v (s + 1) : ℝ) / x ^ (s + 1)) =
      fun s : ℕ ↦ (crossingWalkCount (pathGraph n) (e u) (e v) (s + 1) : ℝ) / x ^ (s + 1) := by
    ext s; rw [crossingWalkCount_map_iso]
  rw [hfun]; exact crossingWalkCount_series_pathGraph_le (by rw [iso_dist_eq, hdist]) hℓ hx

end CrossingWalkSeriesBound

end Papers.arxiv_2601_00621
