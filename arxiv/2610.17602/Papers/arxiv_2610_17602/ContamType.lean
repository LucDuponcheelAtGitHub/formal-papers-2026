module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Colby Sherwood, Brian Wilmarth,
   "Clean handshake sequences", arXiv:2610.17602 (v2), https://arxiv.org/abs/2610.17602.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2610_17602.CrossMatching

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card

/-!
# Contamination Types and Subgraph Handshake Bounds

This module formalizes the contamination-type classification of handshakes, pre-step contamination
states `contamBefore`, subgraph preservation of cleanliness, and the double-counting bounds on
high-touch vertices and single-gloved handshakes from Byrne, Sherwood, and Wilmarth (*Clean
handshake sequences*, `arXiv:2610.17602v2`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.17602».ContamType`, `Papers.«arxiv-2610.17602».ContamType.IsStable`,
  `Papers.«arxiv-2610.17602».pairContamType`, `Papers.«arxiv-2610.17602».handshakeContamType`.
- `Papers.«arxiv-2610.17602».contamBefore`, `Papers.«arxiv-2610.17602».subseq_isClean_of_subgraph`,
  `Papers.«arxiv-2610.17602».ncard_highTouchVerts_mul_le_two_mul_cost`,
  `Papers.«arxiv-2610.17602».ncard_singleGloved_edges_le_cost`.

## Source correspondence

- `revised.tex` (`arXiv:2610.17602v2`, lines 315–350): contamination types (318–334),
  `\label{Cleanness preserved by subgraphs}` (336–344), and high-degree / single-gloved bounds.
-/

public section

namespace Papers.arxiv_2610_17602

open SimpleGraph

/-! ### Contamination types of handshakes -/

/-- Classification of handshakes by outside-contaminant cardinalities and equality before the
handshake. -/
inductive ContamType : Type
  | emptyEmpty | sameSingle | bothMulti
  | emptySingle | emptyMulti | diffSingle | singleMulti | singleGloved
  deriving DecidableEq, Repr

namespace ContamType

/-- A contamination type is *stable* when it is `(-, -)`, `(α, α)`, or `(αβ, αβ)`. -/
def IsStable : ContamType → Prop
  | .emptyEmpty | .sameSingle | .bothMulti => True
  | .emptySingle | .emptyMulti | .diffSingle | .singleMulti | .singleGloved => False

@[simp] theorem isStable_emptyEmpty : IsStable .emptyEmpty := True.intro
@[simp] theorem isStable_sameSingle : IsStable .sameSingle := True.intro
@[simp] theorem isStable_bothMulti : IsStable .bothMulti := True.intro
@[simp] theorem not_isStable_emptySingle : ¬ IsStable .emptySingle := not_false
@[simp] theorem not_isStable_emptyMulti : ¬ IsStable .emptyMulti := not_false
@[simp] theorem not_isStable_diffSingle : ¬ IsStable .diffSingle := not_false
@[simp] theorem not_isStable_singleMulti : ¬ IsStable .singleMulti := not_false
@[simp] theorem not_isStable_singleGloved : ¬ IsStable .singleGloved := not_false

instance instDecidablePredIsStable : DecidablePred IsStable
  | .emptyEmpty => isTrue isStable_emptyEmpty
  | .sameSingle => isTrue isStable_sameSingle
  | .bothMulti => isTrue isStable_bothMulti
  | .emptySingle => isFalse not_isStable_emptySingle
  | .emptyMulti => isFalse not_isStable_emptyMulti
  | .diffSingle => isFalse not_isStable_diffSingle
  | .singleMulti => isFalse not_isStable_singleMulti
  | .singleGloved => isFalse not_isStable_singleGloved

end ContamType

/-- Contamination type associated with an outside-contaminant state pair `(S, T)` of a
double-gloved handshake. -/
noncomputable def pairContamType {V : Type*} (S T : Set V) : ContamType :=
  if S.encard = 0 then
    if T.encard = 0 then .emptyEmpty else if T.encard = 1 then .emptySingle else .emptyMulti
  else if S.encard = 1 then
    if T.encard = 0 then .emptySingle
    else if T.encard = 1 then (if (S ∪ T).encard = 1 then .sameSingle else .diffSingle)
    else .singleMulti
  else
    if T.encard = 0 then .emptyMulti else if T.encard = 1 then .singleMulti else .bothMulti

private lemma encard_union_eq_one_iff_eq {V : Type*} {S T : Set V}
    (hS : S.encard = 1) (hT : T.encard = 1) : (S ∪ T).encard = 1 ↔ S = T := by
  obtain ⟨x, rfl⟩ := Set.encard_eq_one.mp hS
  obtain ⟨y, rfl⟩ := Set.encard_eq_one.mp hT
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Set.union_self, Set.encard_singleton]⟩
  obtain ⟨z, hz⟩ := Set.encard_eq_one.mp h
  have hxz : x = z := Set.mem_singleton_iff.mp (hz ▸ Set.mem_union_left _ (Set.mem_singleton x))
  have hyz : y = z := Set.mem_singleton_iff.mp (hz ▸ Set.mem_union_right _ (Set.mem_singleton y))
  rw [hxz, hyz]

theorem pairContamType_comm {V : Type*} (S T : Set V) :
    pairContamType T S = pairContamType S T := by
  dsimp only [pairContamType]; rw [Set.union_comm T S]; split_ifs <;> rfl

@[simp] theorem pairContamType_ne_singleGloved {V : Type*} (S T : Set V) :
    pairContamType S T ≠ .singleGloved := by
  dsimp only [pairContamType]; split_ifs <;> decide

@[simp] theorem pairContamType_eq_emptyEmpty_iff {V : Type*} {S T : Set V} :
    pairContamType S T = .emptyEmpty ↔ S = ∅ ∧ T = ∅ := by
  dsimp only [pairContamType]; rw [← Set.encard_eq_zero (s := S), ← Set.encard_eq_zero (s := T)]
  split_ifs <;> simp_all

@[simp] theorem pairContamType_eq_sameSingle_iff {V : Type*} {S T : Set V} :
    pairContamType S T = .sameSingle ↔ S.ncard = 1 ∧ S = T := by
  dsimp only [pairContamType]
  refine ⟨fun h ↦ ?_, fun ⟨hS1n, hST⟩ ↦ ?_⟩
  · split_ifs at h with hS0 _ _ hS1 hT0 hT1 hu
    exact ⟨Set.ncard_eq_one.mpr (Set.encard_eq_one.mp hS1),
      (encard_union_eq_one_iff_eq hS1 hT1).mp hu⟩
  · subst hST
    have hS1 : S.encard = 1 := Set.encard_eq_one.mpr (Set.ncard_eq_one.mp hS1n)
    simp [hS1]

theorem pairContamType_eq_bothMulti_iff {V : Type*} {S T : Set V}
    (hS : S.Finite) (hT : T.Finite) :
    pairContamType S T = .bothMulti ↔ 2 ≤ S.ncard ∧ 2 ≤ T.ncard := by
  have hS0 : S.encard = 0 ↔ S.ncard = 0 := by rw [hS.encard_eq_coe]; norm_cast
  have hS1 : S.encard = 1 ↔ S.ncard = 1 := by rw [hS.encard_eq_coe]; norm_cast
  have hT0 : T.encard = 0 ↔ T.ncard = 0 := by rw [hT.encard_eq_coe]; norm_cast
  have hT1 : T.encard = 1 ↔ T.ncard = 1 := by rw [hT.encard_eq_coe]; norm_cast
  simp only [pairContamType, hS0, hS1, hT0, hT1]
  refine ⟨fun h ↦ ?_, fun ⟨hS2, hT2⟩ ↦ ?_⟩
  · split_ifs at h with hs0 ht0 ht1 hs1 ht0' ht1' hu1 ht0'' ht1''
    exact ⟨by omega, by omega⟩
  · simp [show S.ncard ≠ 0 by omega, show S.ncard ≠ 1 by omega,
      show T.ncard ≠ 0 by omega, show T.ncard ≠ 1 by omega]

/-- Every unstable double-gloved contamination pair strictly increases `min |S| 2` or
`min |T| 2` upon taking the union `S ∪ T`. -/
theorem unstable_pair_increases_min {V : Type*} {S T : Set V}
    (hS : S.Finite) (hT : T.Finite) (hu : ¬ (pairContamType S T).IsStable) :
    min S.ncard 2 + 1 ≤ min (S ∪ T).ncard 2 ∨ min T.ncard 2 + 1 ≤ min (S ∪ T).ncard 2 := by
  have hleS := Set.ncard_le_ncard Set.subset_union_left (hS.union hT)
  have hleT := Set.ncard_le_ncard Set.subset_union_right (hS.union hT)
  have hS0 : S.encard = 0 ↔ S.ncard = 0 := by rw [hS.encard_eq_coe]; norm_cast
  have hS1 : S.encard = 1 ↔ S.ncard = 1 := by rw [hS.encard_eq_coe]; norm_cast
  have hT0 : T.encard = 0 ↔ T.ncard = 0 := by rw [hT.encard_eq_coe]; norm_cast
  have hT1 : T.encard = 1 ↔ T.ncard = 1 := by rw [hT.encard_eq_coe]; norm_cast
  have hU1 : (S ∪ T).encard = 1 ↔ (S ∪ T).ncard = 1 := by
    rw [(hS.union hT).encard_eq_coe]; norm_cast
  simp only [pairContamType, hS0, hS1, hT0, hT1, hU1] at hu
  split_ifs at hu with hs0 ht0 ht1 hs1 ht0' ht1' hu1 ht0'' ht1''
  · exact (hu ContamType.isStable_emptyEmpty).elim
  · left; omega
  · left; omega
  · right; omega
  · exact (hu ContamType.isStable_sameSingle).elim
  · right; omega
  · left; omega
  · right; omega
  · right; omega
  · exact (hu ContamType.isStable_bothMulti).elim

/-- A stable double-gloved contamination pair other than `(α, α)` is either `(-, -)` or
`(αβ, αβ)`. -/
theorem stable_double_dichotomy {V : Type*} {S T : Set V}
    (hS : S.Finite) (hT : T.Finite) (hst : (pairContamType S T).IsStable)
    (hne : pairContamType S T ≠ .sameSingle) :
    (S = ∅ ∧ T = ∅) ∨ (2 ≤ S.ncard ∧ 2 ≤ T.ncard) := by
  by_cases hee : pairContamType S T = .emptyEmpty
  · exact Or.inl (pairContamType_eq_emptyEmpty_iff.mp hee)
  · refine Or.inr ((pairContamType_eq_bothMulti_iff hS hT).mp ?_)
    rcases hct : pairContamType S T <;> simp_all

/-- Contamination type of handshake `h` at pre-handshake contamination state `t`. -/
noncomputable def handshakeContamType {V G : Type*} (t : ContamState V G) :
    Handshake V G → ContamType
  | .single _ _ _ => .singleGloved
  | .double _ a b _ _ => pairContamType (t a.flip) (t b.flip)

@[simp] theorem handshakeContamType_single {V G : Type*} (t : ContamState V G)
    (x : V) (a : GloveSide G) (y : V) :
    handshakeContamType t (.single x a y) = .singleGloved := by rfl

@[simp] theorem handshakeContamType_double {V G : Type*} (t : ContamState V G)
    (x : V) (a b : GloveSide G) (hab : a.glove ≠ b.glove) (y : V) :
    handshakeContamType t (.double x a b hab y) = pairContamType (t a.flip) (t b.flip) := by rfl

@[simp] theorem handshakeContamType_flip {V G : Type*} (t : ContamState V G) (h : Handshake V G) :
    handshakeContamType t h.flip = handshakeContamType t h := by
  cases h <;> simp [pairContamType_comm]

/-- Contamination state immediately before 0-indexed step `i` of handshake list `l` (starting from
empty contamination). -/
def contamBefore {V G : Type*} (l : List (Handshake V G)) (i : ℕ) : ContamState V G :=
  contamAfter (fun _ ↦ ∅) (l.take i)

theorem contamBefore_def {V G : Type*} (l : List (Handshake V G)) (i : ℕ) :
    contamBefore l i = contamAfter (fun _ ↦ ∅) (l.take i) := by rfl

@[simp] theorem contamBefore_zero {V G : Type*} (l : List (Handshake V G)) :
    contamBefore l 0 = fun _ ↦ ∅ := by rfl

theorem contamBefore_succ {V G : Type*} {l : List (Handshake V G)} {i : ℕ} (hi : i < l.length) :
    contamBefore l (i + 1) = stepContam (contamBefore l i) l[i] := by
  rw [contamBefore_def, contamBefore_def, List.take_add_one, List.getElem?_eq_getElem hi,
    Option.toList_some, contamAfter_append, contamAfter_cons, contamAfter_nil]

theorem contamBefore_mono {V G : Type*} (l : List (Handshake V G)) {i j : ℕ} (hij : i ≤ j)
    (c : GloveSide G) : contamBefore l i c ⊆ contamBefore l j c := by
  induction hij with
  | refl => exact Set.Subset.rfl
  | @step m _ ih =>
    by_cases hm : m < l.length
    · rw [contamBefore_succ hm]; exact ih.trans (subset_stepContam _ _ c)
    · simpa [contamBefore_def, List.take_of_length_le (Nat.not_lt.mp hm),
        List.take_of_length_le ((Nat.not_lt.mp hm).trans (Nat.le_succ m))] using ih

/-- Every pre-step contamination set `contamBefore l i c` is finite. -/
theorem contamBefore_finite {V G : Type*} (l : List (Handshake V G)) (i : ℕ)
    (c : GloveSide G) : (contamBefore l i c).Finite := by
  suffices ∀ (k : List (Handshake V G)) (t : ContamState V G),
      (∀ d, (t d).Finite) → ∀ d, (contamAfter t k d).Finite from
    this (l.take i) (fun _ ↦ ∅) (fun _ ↦ Set.finite_empty) c
  intro k; induction k with
  | nil => exact fun _ ht d ↦ ht d
  | cons h _ ih =>
    refine fun t ht ↦ ih (stepContam t h) fun d ↦ ?_
    cases h with
    | single x a y =>
      refine ((ht d).union (by simp : ({x, y} : Set V).Finite)).subset fun v hv ↦ ?_
      by_cases h1 : d = a
      · subst h1; rw [stepContam_single_left] at hv
        exact hv.imp_right fun h ↦ Or.inl (Set.mem_singleton_iff.mp h)
      · by_cases h2 : d = a.flip
        · subst h2; rw [stepContam_single_right] at hv
          exact hv.imp_right fun h ↦ Or.inr (Set.mem_singleton_iff.mp h)
        · rw [stepContam_single_other _ _ _ _ h1 h2] at hv; exact Or.inl hv
    | double x a b hab y =>
      refine (((ht d).union ((ht a.flip).union (ht b.flip))).union
          (by simp : ({x, y} : Set V).Finite)).subset fun v hv ↦ ?_
      by_cases h1 : d = a
      · subst h1; rw [stepContam_double_left] at hv
        exact hv.elim (Or.inl ∘ Or.inl) (fun h ↦ Or.inr (Or.inl (Set.mem_singleton_iff.mp h)))
      · by_cases h2 : d = b
        · subst h2; rw [stepContam_double_right] at hv
          exact hv.elim (Or.inl ∘ Or.inl) (fun h ↦ Or.inr (Or.inr (Set.mem_singleton_iff.mp h)))
        · by_cases h3 : d = a.flip
          · subst h3; rw [stepContam_double_mid_left] at hv; exact Or.inl (Or.inr hv)
          · by_cases h4 : d = b.flip
            · subst h4; rw [stepContam_double_mid_right] at hv; exact Or.inl (Or.inr hv)
            · rw [stepContam_double_other _ _ _ _ _ _ h1 h2 h3 h4] at hv
              exact Or.inl (Or.inl hv)

/-- Index-wise characterization of `IsClean l` via `contamBefore l i`. -/
theorem isClean_iff_forall_getElem {V G : Type*} (l : List (Handshake V G)) :
    IsClean l ↔ ∀ (i : ℕ) (hi : i < l.length), stepIsClean (contamBefore l i) l[i] := by
  suffices ∀ t₀ : ContamState V G, IsCleanFrom t₀ l ↔
      ∀ (i : ℕ) (hi : i < l.length), stepIsClean (contamAfter t₀ (l.take i)) l[i] by
    rw [isClean_def]; exact this _
  induction l with
  | nil => intro _; simp
  | cons _ _ ih =>
    intro t₀; rw [isCleanFrom_cons, ih]
    exact ⟨fun ⟨h0, hrest⟩ i hi ↦ by
        cases i with
        | zero => simpa using h0
        | succ i => simpa [List.take_succ_cons] using hrest i (Nat.lt_of_succ_lt_succ hi),
      fun hall ↦ ⟨by simpa using hall 0 (Nat.zero_lt_succ _), fun i hi ↦ by
        simpa [List.take_succ_cons] using hall (i + 1) (Nat.succ_lt_succ hi)⟩⟩

private lemma ncard_le_of_inj {α β : Type*} {S : Set α} {T : Set β} (hT : T.Finite)
    (f : S → β) (hf_mem : ∀ x, f x ∈ T) (hf_inj : Function.Injective f) :
    S.ncard ≤ T.ncard := by
  rw [← Nat.card_coe_set_eq S, ← Set.ncard_range_of_injective hf_inj]
  exact Set.ncard_le_ncard (Set.range_subset_iff.mpr hf_mem) hT

/-! ### Subgraph cleanliness, high-degree vertices, and single-gloved handshakes -/

/-- Filtering a clean handshake sequence `s` for `G` to any subgraph `H ≤ G` yields a clean
handshake subsequence `s'` for `H` of cost at most `cost s` in which every vertex touches a subset
of the gloves it touched in `s`. -/
theorem subseq_isClean_of_subgraph {V G : Type*} [Finite V] {H K : SimpleGraph V}
    (hle : H ≤ K) {s : List (Handshake V G)} (hs : IsHandshakeSeq K s) (hc : IsClean s) :
    ∃ s' : List (Handshake V G),
      s'.Sublist s ∧ IsHandshakeSeq H s' ∧ IsClean s' ∧ cost s' ≤ cost s ∧
      ∀ v : V, {g : G | ∃ h ∈ s', h.TouchesGlove v g} ⊆
        {g : G | ∃ h ∈ s, h.TouchesGlove v g} := by
  obtain ⟨s', hsub, hs'⟩ := hs.filter_subgraph hle
  exact ⟨s', hsub, hs', hc.sublist hsub, cost_sublist hsub,
    fun _ _ ⟨h, hh, htg⟩ ↦ ⟨h, hsub.mem hh, htg⟩⟩

/-- Double-counting bound on vertices touching at least `C` distinct gloves in a clean sequence:
`V₁.ncard * C ≤ 2 * cost s`. -/
theorem ncard_highTouchVerts_mul_le_two_mul_cost {V G : Type*} [Finite V]
    {s : List (Handshake V G)} (hc : IsClean s) (C : ℕ) :
    {v : V | C ≤ {g : G | ∃ h ∈ s, h.TouchesGlove v g}.ncard}.ncard * C ≤ 2 * cost s := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let U : Finset G := (usedGloves_finite s).toFinset
  have hU_card : U.card = cost s := by
    rw [cost_def, ← Set.ncard_eq_toFinset_card _ (usedGloves_finite s)]
  let R : V → G → Prop := fun v g ↦ ∃ h ∈ s, h.TouchesGlove v g
  let V₁ : Set V := {v : V | C ≤ {g : G | R v g}.ncard}
  have hV₁_fin : V₁.Finite := Set.toFinite V₁
  have hv_card : ∀ v : V, {g : G | R v g}.ncard = (U.filter (R v)).card := fun v ↦ by
    have hsub : {g : G | R v g} ⊆ usedGloves s := fun g ⟨h, hh, htg⟩ ↦
      mem_usedGloves.mpr ⟨h, hh, Handshake.touchesGlove_mem_usedGloves htg⟩
    rw [Set.ncard_eq_toFinset_card _ ((usedGloves_finite s).subset hsub)]
    congr 1; ext g; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred, Finset.mem_filter, U]
    exact ⟨fun hg ↦ ⟨hsub hg, hg⟩, fun hg ↦ hg.2⟩
  have hg_card : ∀ g : G, (Finset.univ.filter (fun v : V ↦ R v g)).card ≤ 2 := fun g ↦ by
    have heq : (Finset.univ.filter (fun v : V ↦ R v g)).card = {v : V | R v g}.ncard := by
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]; congr 1; ext v; simp
    exact heq.trans_le (hc.ncard_touchedByGlove_le_two g)
  calc V₁.ncard * C
      = ∑ _v ∈ hV₁_fin.toFinset, C := by
          rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card _ hV₁_fin]
    _ ≤ ∑ v ∈ hV₁_fin.toFinset, (U.filter (R v)).card :=
          Finset.sum_le_sum fun v hv ↦ hv_card v ▸ (Set.Finite.mem_toFinset hV₁_fin).mp hv
    _ ≤ ∑ v ∈ (Finset.univ : Finset V), (U.filter (R v)).card :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = ∑ g ∈ U, (Finset.univ.filter (fun v : V ↦ R v g)).card := by
          simp only [Finset.card_filter]; exact Finset.sum_comm
    _ ≤ ∑ _g ∈ U, 2 := Finset.sum_le_sum fun g _ ↦ hg_card g
    _ = 2 * cost s := by rw [Finset.sum_const, smul_eq_mul, mul_comm, hU_card]

/-- In a clean handshake sequence `s`, no two distinct single-gloved handshakes use the same
physical glove, so the number of edges covered by single-gloved handshakes is at most `cost s`. -/
theorem ncard_singleGloved_edges_le_cost {V G : Type*}
    {s : List (Handshake V G)} (hc : IsClean s) :
    {e : Sym2 V | ∃ h ∈ s, ¬ h.IsDouble ∧ h.edge = e}.ncard ≤ cost s := by
  classical
  let E_s : Set (Sym2 V) := {e : Sym2 V | ∃ h ∈ s, ¬ h.IsDouble ∧ h.edge = e}
  let pickGlove : E_s → G := fun e ↦
    match e.2.choose with | .single _ a _ | .double _ a _ _ _ => a.glove
  refine cost_def s ▸
    ncard_le_of_inj (usedGloves_finite s) pickGlove (fun e ↦ ?_) (fun e₁ e₂ hg ↦ ?_)
  · rcases hh : e.2.choose with ⟨x, a, y⟩ | ⟨x, a, b, hab, y⟩
    · exact mem_usedGloves.mpr ⟨_, e.2.choose_spec.1, by simp [hh, pickGlove]⟩
    · exact (e.2.choose_spec.2.1 (by simp [hh])).elim
  · have hs₁ := e₁.2.choose_spec; have hs₂ := e₂.2.choose_spec
    rcases hh₁ : e₁.2.choose with ⟨x₁, a₁, y₁⟩ | ⟨_, _, _, _, _⟩
    · rcases hh₂ : e₂.2.choose with ⟨x₂, a₂, y₂⟩ | ⟨_, _, _, _, _⟩
      · have hgl : a₁.glove = a₂.glove := by simpa [pickGlove, hh₁, hh₂] using hg
        have hh1_m := hh₁ ▸ hs₁.1; have hh2_m := hh₂ ▸ hs₂.1
        have hedge_eq : (Handshake.single x₁ a₁ y₁).edge = (Handshake.single x₂ a₂ y₂).edge := by
          rcases GloveSide.eq_or_eq_flip_of_glove_eq hgl with rfl | rfl
          · simp [hc.touchesSide_unique hh1_m hh2_m (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩),
              hc.touchesSide_unique hh1_m hh2_m (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)]
          · simp [hc.touchesSide_unique hh1_m hh2_m (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, by simp⟩),
              hc.touchesSide_unique hh1_m hh2_m (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩),
              Sym2.eq_swap]
        exact Subtype.ext (hs₁.2.2.symm.trans ((hh₁ ▸ hedge_eq).trans (hh₂.symm ▸ hs₂.2.2)))
      · exact (hs₂.2.1 (by simp [hh₂])).elim
    · exact (hs₁.2.1 (by simp [hh₁])).elim

end Papers.arxiv_2610_17602
