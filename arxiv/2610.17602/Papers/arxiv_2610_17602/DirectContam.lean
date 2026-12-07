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

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2610_17602.ContamType

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Fresh Glove Contact and Quantitative Bounds on `(α, α)` and Unstable Handshakes

This module formalizes the fresh-glove reordering lemma (`\label{Not by handshake}`) and the
quantitative bounds on `(α, α)` handshakes (`\label{Few alpha alpha handshakes}`) and unstable
handshakes (`\label{Few unstable}`) from Byrne, Sherwood, and Wilmarth (*Clean handshake sequences*,
`arXiv:2610.17602v2`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.17602».GetsFreshSide`, `Papers.«arxiv-2610.17602».GetsFreshGlove`,
  `Papers.«arxiv-2610.17602».SideContamDirectly`, `Papers.«arxiv-2610.17602».ReceivesDirectly`.
- `Papers.«arxiv-2610.17602».exists_clean_seq_direct_sameSingle`: every clean double-gloved
  handshake sequence with bounded per-vertex glove touches admits a clean reordering in which every
  `(α, α)` handshake has at least one directly contaminated participant.
- `Papers.«arxiv-2610.17602».count_sameSingle_le`: at most `C ^ 2 * |V|` handshakes of type
  `(α, α)`.
- `Papers.«arxiv-2610.17602».count_unstable_double_le`: at most `4 * cost l` unstable handshakes.

## Source correspondence

- `revised.tex` (`arXiv:2610.17602v2`, lines 346–397): `\label{Not by handshake}` (354–376),
  `\label{Few alpha alpha handshakes}` (378–385), and `\label{Few unstable}` (387–397).
-/

public section

namespace Papers.arxiv_2610_17602

open SimpleGraph

/-! ### Fresh-glove contact and direct contamination in `(α, α)` handshakes -/

/-- Vertex `v` gets glove side `f` fresh in `l` if at some step `j < l.length`, `v` directly
touches `f` in `l[j]` while both `f` and `f.flip` are uncontaminated before step `j`. -/
def GetsFreshSide {V G : Type*} (l : List (Handshake V G)) (v : V) (f : GloveSide G) : Prop :=
  ∃ (j : ℕ) (hj : j < l.length), l[j].TouchesSide v f ∧
    contamBefore l j f = ∅ ∧ contamBefore l j f.flip = ∅

theorem getsFreshSide_def {V G : Type*} (l : List (Handshake V G)) (v : V) (f : GloveSide G) :
    GetsFreshSide l v f = (∃ (j : ℕ) (hj : j < l.length), l[j].TouchesSide v f ∧
      contamBefore l j f = ∅ ∧ contamBefore l j f.flip = ∅) := by rfl

@[simp] theorem getsFreshSide_iff {V G : Type*} {l : List (Handshake V G)} {v : V}
    {f : GloveSide G} : GetsFreshSide l v f ↔ ∃ (j : ℕ) (hj : j < l.length),
      l[j].TouchesSide v f ∧ contamBefore l j f = ∅ ∧ contamBefore l j f.flip = ∅ := by rfl

/-- Vertex `v` gets physical glove `g` fresh in `l` if `v` gets one of its sides fresh in `l`. -/
def GetsFreshGlove {V G : Type*} (l : List (Handshake V G)) (v : V) (g : G) : Prop :=
  ∃ f : GloveSide G, f.glove = g ∧ GetsFreshSide l v f

theorem getsFreshGlove_def {V G : Type*} (l : List (Handshake V G)) (v : V) (g : G) :
    GetsFreshGlove l v g = (∃ f : GloveSide G, f.glove = g ∧ GetsFreshSide l v f) := by rfl

@[simp] theorem getsFreshGlove_iff {V G : Type*} {l : List (Handshake V G)} {v : V} {g : G} :
    GetsFreshGlove l v g ↔ ∃ f : GloveSide G, f.glove = g ∧ GetsFreshSide l v f := by rfl

/-- Glove side `s` received contaminant `z` directly before step `i` in `l` if at the first step
`j₀ < i` after which `z` contaminates `s`, vertex `z` directly touched `s` in `l[j₀]`. -/
def SideContamDirectly {V G : Type*} (l : List (Handshake V G)) (i : ℕ)
    (s : GloveSide G) (z : V) : Prop :=
  ∃ (j₀ : ℕ) (hj₀ : j₀ < l.length), j₀ < i ∧
    z ∉ contamBefore l j₀ s ∧ z ∈ contamBefore l (j₀ + 1) s ∧ l[j₀].TouchesSide z s

theorem sideContamDirectly_def {V G : Type*} (l : List (Handshake V G)) (i : ℕ)
    (s : GloveSide G) (z : V) :
    SideContamDirectly l i s z = (∃ (j₀ : ℕ) (hj₀ : j₀ < l.length), j₀ < i ∧
      z ∉ contamBefore l j₀ s ∧ z ∈ contamBefore l (j₀ + 1) s ∧ l[j₀].TouchesSide z s) := by rfl

/-- Participant `v` received outside contaminant `z` directly in handshake `l[i]` when `v` touches
a glove side `s` in `l[i]` whose outside `s.flip` received `z` directly before step `i`. -/
def ReceivesDirectly {V G : Type*} (l : List (Handshake V G)) (i : ℕ) (v z : V) : Prop :=
  ∃ (hi : i < l.length) (s : GloveSide G), l[i].TouchesSide v s ∧ SideContamDirectly l i s.flip z

theorem receivesDirectly_def {V G : Type*} (l : List (Handshake V G)) (i : ℕ) (v z : V) :
    ReceivesDirectly l i v z = (∃ (hi : i < l.length) (s : GloveSide G),
      l[i].TouchesSide v s ∧ SideContamDirectly l i s.flip z) := by rfl

@[simp] theorem receivesDirectly_iff {V G : Type*} {l : List (Handshake V G)} {i : ℕ} {v z : V} :
    ReceivesDirectly l i v z ↔ ∃ (hi : i < l.length) (s : GloveSide G),
      l[i].TouchesSide v s ∧ SideContamDirectly l i s.flip z := by rfl

/-- In a sequence of double-gloved handshakes, no index entry is single-gloved. -/
theorem not_single_of_isDouble {V G : Type*} {l : List (Handshake V G)}
    (hdbl : ∀ h ∈ l, h.IsDouble) {r : ℕ} (hr : r < l.length) {x : V} {a : GloveSide G} {y : V}
    (hlr : l[r] = .single x a y) : False := by
  have hd := hdbl l[r] (List.getElem_mem hr); rw [hlr] at hd; exact hd

private lemma exists_first_step_mem {V G : Type*} {l : List (Handshake V G)} {i : ℕ}
    {s : GloveSide G} {z : V} (hz : z ∈ contamBefore l i s) :
    ∃ (j₀ : ℕ) (_ : j₀ < l.length), j₀ < i ∧
      z ∉ contamBefore l j₀ s ∧ z ∈ contamBefore l (j₀ + 1) s := by
  induction i with
  | zero => simp at hz
  | succ m ih =>
    by_cases hzm : z ∈ contamBefore l m s
    · obtain ⟨j₀, hj₀, hjm, hnot, hmem⟩ := ih hzm
      exact ⟨j₀, hj₀, Nat.lt_succ_of_lt hjm, hnot, hmem⟩
    · by_cases hm : m < l.length
      · exact ⟨m, hm, Nat.lt_succ_self m, hzm, hz⟩
      · exact (hzm (by simpa [contamBefore_def, List.take_of_length_le (Nat.not_lt.mp hm),
          List.take_of_length_le ((Nat.not_lt.mp hm).trans (Nat.le_succ m))] using hz)).elim

private lemma notMem_usedGloves_before_of_empty {V G : Type*} {l : List (Handshake V G)}
    {j : ℕ} {f : GloveSide G} (hf : contamBefore l j f = ∅)
    (hff : contamBefore l j f.flip = ∅) {r : ℕ} (hrj : r < j) (hr : r < l.length) :
    f.glove ∉ l[r].usedGloves := by
  intro hmem
  have hts_ex : ∃ v c, c.glove = f.glove ∧ l[r].TouchesSide v c := by
    cases h : l[r] with
    | single x a y =>
      rw [h] at hmem
      exact ⟨x, a, (by simpa using hmem : f.glove = a.glove).symm, Or.inl ⟨rfl, rfl⟩⟩
    | double x a b hab y =>
      rw [h] at hmem
      rcases (by simpa using hmem : f.glove = a.glove ∨ f.glove = b.glove) with hga | hgb
      · exact ⟨x, a, hga.symm, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨y, b, hgb.symm, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨v, c, hcg, hts⟩ := hts_ex
  have hvin : v ∈ contamBefore l j c := contamBefore_mono l (Nat.succ_le_of_lt hrj) c
    (by rw [contamBefore_succ hr]; exact touchesSide_mem_stepContam hts)
  rcases GloveSide.eq_or_eq_flip_of_glove_eq hcg with h1 | h2
  · rw [← h1] at hvin; exact Set.notMem_empty v (hf ▸ hvin)
  · rw [h2, GloveSide.flip_flip] at hff; exact Set.notMem_empty v (hff ▸ hvin)

/-- A physical glove can be obtained fresh by at most one vertex on one side in a double-gloved
handshake sequence. -/
theorem getsFreshSide_unique_of_isDouble {V G : Type*} {l : List (Handshake V G)}
    (hdbl : ∀ h ∈ l, h.IsDouble) {v₁ v₂ : V} {f₁ f₂ : GloveSide G}
    (h1 : GetsFreshSide l v₁ f₁) (h2 : GetsFreshSide l v₂ f₂) (hg : f₁.glove = f₂.glove) :
    v₁ = v₂ ∧ f₁ = f₂ := by
  obtain ⟨j₁, hj₁, ht₁, hf₁, hff₁⟩ := h1
  obtain ⟨j₂, hj₂, ht₂, hf₂, hff₂⟩ := h2
  have hg₁ := Handshake.touchesGlove_mem_usedGloves ⟨f₁, rfl, ht₁⟩
  have hg₂ := Handshake.touchesGlove_mem_usedGloves ⟨f₂, rfl, ht₂⟩
  have hj_eq : j₁ = j₂ := by
    rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
    · exact (notMem_usedGloves_before_of_empty hf₂ hff₂ hlt hj₁ (hg ▸ hg₁)).elim
    · exact heq
    · exact (notMem_usedGloves_before_of_empty hf₁ hff₁ hgt hj₂ (hg.symm ▸ hg₂)).elim
  subst hj_eq
  rcases hh : l[j₁] with ⟨x, a, y⟩ | ⟨x, a, b, hab, y⟩
  · exact (not_single_of_isDouble hdbl hj₁ hh).elim
  · rw [hh, Handshake.touchesSide_double] at ht₁ ht₂
    rcases ht₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact (hab hg).elim
    · exact (hab hg.symm).elim
    · exact ⟨rfl, rfl⟩

/-- If vertex `v` touches side `s` at step `j` in a clean double-gloved sequence while `s.flip` is
still uncontaminated, then `v` gets side `s` fresh. -/
theorem getsFreshSide_of_touchesSide_of_flip_empty {V G : Type*} {l : List (Handshake V G)}
    (hc : IsClean l) (hdbl : ∀ h ∈ l, h.IsDouble) {j : ℕ} (hj : j < l.length) {v : V}
    {s : GloveSide G} (hts : l[j].TouchesSide v s) (hflip : contamBefore l j s.flip = ∅) :
    GetsFreshSide l v s := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases Set.eq_empty_or_nonempty (contamBefore l j s) with hemp | ⟨z₀, hz₀⟩
    · exact ⟨j, hj, hts, hemp, hflip⟩
    · obtain ⟨r, hr, hrj, hnot, hmem⟩ := exists_first_step_mem hz₀
      have hflip_r1 :=
        Set.eq_empty_of_subset (contamBefore_mono l (Nat.succ_le_of_lt hrj) s.flip) hflip
      have hflip_r := Set.eq_empty_of_subset (contamBefore_mono l (Nat.le_of_lt hrj) s.flip) hflip
      rcases hlr : l[r] with ⟨x, a, y⟩ | ⟨x, a, b, hab, y⟩
      · exact (not_single_of_isDouble hdbl hr hlr).elim
      · rw [contamBefore_succ hr, hlr, mem_stepContam_double] at hmem
        refine ih r hrj hr ?_ hflip_r
        rcases hmem with ⟨_, _, hzr⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1 | h2, _⟩
        · exact (hnot hzr).elim
        · have hvx := hc.touchesSide_unique (List.getElem_mem hr) (List.getElem_mem hj)
            (by rw [hlr]; exact Or.inl ⟨rfl, rfl⟩) hts
          subst hvx; rw [hlr]; exact Or.inl ⟨rfl, rfl⟩
        · have hvy := hc.touchesSide_unique (List.getElem_mem hr) (List.getElem_mem hj)
            (by rw [hlr]; exact Or.inr ⟨rfl, rfl⟩) hts
          subst hvy; rw [hlr]; exact Or.inr ⟨rfl, rfl⟩
        · subst h1
          have hx : x ∈ contamBefore l (r + 1) a.flip.flip := by
            rw [contamBefore_succ hr, hlr, GloveSide.flip_flip, stepContam_double_left]; simp
          exact (Set.notMem_empty x (hflip_r1 ▸ hx)).elim
        · subst h2
          have hy : y ∈ contamBefore l (r + 1) b.flip.flip := by
            rw [contamBefore_succ hr, hlr, GloveSide.flip_flip, stepContam_double_right]; simp
          exact (Set.notMem_empty y (hflip_r1 ▸ hy)).elim

private def simState {V G : Type*} (l : List (Handshake V G)) (i : ℕ) (h₀ : Handshake V G) :
    ℕ → ContamState V G
  | 0 => stepContam (fun _ ↦ ∅) h₀
  | r + 1 =>
      if hr : r < l.length then
        if r = i then simState l i h₀ r else stepContam (simState l i h₀ r) l[r]
      else simState l i h₀ r

private lemma contamBefore_moveToFront_lt {V G : Type*} (l : List (Handshake V G))
    {i : ℕ} (hi : i < l.length) (h₀ : Handshake V G) {r : ℕ} (hri : r ≤ i) :
    contamBefore (h₀ :: l.eraseIdx i) (r + 1) = simState l i h₀ r := by
  induction r with
  | zero => rw [contamBefore_succ (Nat.zero_lt_succ _), contamBefore_zero]; rfl
  | succ m ih =>
    have hmi : m < i := Nat.lt_of_succ_le hri
    have hme : m < (l.eraseIdx i).length := by rw [List.length_eraseIdx_of_lt hi]; omega
    have hm1 : m + 1 < (h₀ :: l.eraseIdx i).length := Nat.succ_lt_succ hme
    have hget : (h₀ :: l.eraseIdx i)[m + 1] = l[m] := List.getElem_eraseIdx_of_lt hme hmi
    rw [contamBefore_succ hm1, ih (Nat.le_of_lt hmi), hget]; simp [simState, hmi.trans hi, hmi.ne]

private lemma contamBefore_moveToFront_gt {V G : Type*} (l : List (Handshake V G))
    {i : ℕ} (hi : i < l.length) (h₀ : Handshake V G) {r : ℕ} (hir : i < r) (hrl : r ≤ l.length) :
    contamBefore (h₀ :: l.eraseIdx i) r = simState l i h₀ r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hir
  induction d with
  | zero => rw [Nat.add_zero, contamBefore_moveToFront_lt l hi h₀ le_rfl]; simp [simState, hi]
  | succ d ih =>
    have hd_lt : i + 1 + d < l.length := Nat.lt_of_succ_le hrl
    have h_er : i + d < (l.eraseIdx i).length := by rw [List.length_eraseIdx_of_lt hi]; omega
    have h_len : i + 1 + d < (h₀ :: l.eraseIdx i).length := by
      rw [List.length_cons, List.length_eraseIdx_of_lt hi]; omega
    have hget : (h₀ :: l.eraseIdx i)[i + 1 + d] = l[i + 1 + d] := by
      have hidx : i + 1 + d = (i + d) + 1 := by omega
      simp only [hidx, List.getElem_cons_succ]
      rw [List.getElem_eraseIdx_of_ge h_er (Nat.le_add_right i d)]
    have hsucc : i + 1 + (d + 1) = (i + 1 + d) + 1 := by omega
    rw [hsucc, contamBefore_succ h_len, ih (by omega) (Nat.le_of_lt hd_lt), hget]
    simp [simState, hd_lt, show i + 1 + d ≠ i by omega]

private lemma moveToFront_at {V G : Type*} (l : List (Handshake V G)) {i : ℕ}
    (hi : i < l.length) (h₀ : Handshake V G) {r : ℕ} (hr : r < l.length) (hne : r ≠ i) :
    ∃ hm : (if r < i then r + 1 else r) < (h₀ :: l.eraseIdx i).length,
      (h₀ :: l.eraseIdx i)[if r < i then r + 1 else r] = l[r] ∧
      contamBefore (h₀ :: l.eraseIdx i) (if r < i then r + 1 else r) = simState l i h₀ r := by
  have hlen : (h₀ :: l.eraseIdx i).length = l.length := by
    rw [List.length_cons, List.length_eraseIdx_of_lt hi]; omega
  by_cases hlt : r < i
  · have hre : r < (l.eraseIdx i).length := by rw [List.length_eraseIdx_of_lt hi]; omega
    refine ⟨by simp [hlt, hlen]; omega, ?_⟩
    simp only [hlt, ↓reduceIte]
    exact ⟨List.getElem_eraseIdx_of_lt hre hlt,
      contamBefore_moveToFront_lt l hi h₀ (Nat.le_of_lt hlt)⟩
  · have hgt : i < r := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) hne.symm
    obtain ⟨k₀, hk₀⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hgt))
    have hk₀_er : k₀ < (l.eraseIdx i).length := by rw [List.length_eraseIdx_of_lt hi]; omega
    refine ⟨by simp [hlt, hlen, hr], ?_⟩
    simp only [hlt, ↓reduceIte]
    have hget : (h₀ :: l.eraseIdx i)[r] = l[r] := by
      simp only [hk₀, List.getElem_cons_succ]
      exact List.getElem_eraseIdx_of_ge hk₀_er (by omega)
    exact ⟨hget, contamBefore_moveToFront_gt l hi h₀ hgt (Nat.le_of_lt hr)⟩

private noncomputable def countEmptyEmpty {V G : Type*} (l : List (Handshake V G)) : ℕ :=
  (Finset.univ.filter fun i : Fin l.length ↦
    handshakeContamType (contamBefore l i.1) l[i.1] = .emptyEmpty).card

private lemma moveToFront_step {V G : Type*} [Finite V] {H : SimpleGraph V}
    {l : List (Handshake V G)} (hs : IsHandshakeSeq H l) (hc : IsClean l)
    (hdbl : ∀ h ∈ l, h.IsDouble) {i : ℕ} (hi : i < l.length)
    {x : V} {a b : GloveSide G} {hab : a.glove ≠ b.glove} {y : V}
    (hli : l[i] = .double x a b hab y)
    (hnot_ee : handshakeContamType (contamBefore l i) l[i] ≠ .emptyEmpty)
    {f k : GloveSide G} (hfx : GetsFreshSide l x f) (hky : GetsFreshSide l y k) :
    ∃ l' : List (Handshake V G),
      l'.length = l.length ∧ IsHandshakeSeq H l' ∧ IsClean l' ∧ (∀ h ∈ l', h.IsDouble) ∧
      cost l' ≤ cost l ∧
      (∀ v : V, {g : G | ∃ h ∈ l', h.TouchesGlove v g} ⊆
        {g : G | ∃ h ∈ l, h.TouchesGlove v g}) ∧
      countEmptyEmpty l < countEmptyEmpty l' := by
  have hxy : x ≠ y := by have hadj := hs.adj (List.getElem_mem hi); rw [hli] at hadj; exact hadj.ne
  have hfk : f.glove ≠ k.glove := fun hg ↦ hxy (getsFreshSide_unique_of_isDouble hdbl hfx hky hg).1
  obtain ⟨jx, hjx, htx, hfx0, hffx0⟩ := hfx
  obtain ⟨jy, hjy, hty, hky0, hfky0⟩ := hky
  let h₀ : Handshake V G := .double x f k hfk y
  let l' : List (Handshake V G) := h₀ :: l.eraseIdx i
  have hlen : l'.length = l.length := by
    dsimp only [l']; rw [List.length_cons, List.length_eraseIdx_of_lt hi]; omega
  have hdbl' : ∀ h ∈ l', h.IsDouble := fun h hh ↦
    (List.mem_cons.mp hh).elim (· ▸ trivial) (hdbl h ∘ (List.eraseIdx_sublist l i).mem)
  have hs' : IsHandshakeSeq H l' := by
    refine ⟨hlen.trans hs.1, fun e he ↦ ?_⟩
    obtain ⟨h, hh, rfl⟩ := hs.2 e he
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hh
    by_cases hri : r = i
    · exact ⟨h₀, List.mem_cons_self, by subst hri; simp [h₀, hli]⟩
    · obtain ⟨hm, hget, _⟩ := moveToFront_at l hi h₀ hr hri
      exact ⟨l'[if r < i then r + 1 else r], List.getElem_mem hm, congrArg Handshake.edge hget⟩
  have htouch_sub : ∀ v : V, {g : G | ∃ h ∈ l', h.TouchesGlove v g} ⊆
      {g : G | ∃ h ∈ l, h.TouchesGlove v g} := by
    rintro v g ⟨h, hh, htg⟩
    rcases List.mem_cons.mp hh with rfl | hh'
    · rcases (Handshake.touchesGlove_iff_double _ _ _ _ _ _ _).mp htg with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨l[jx], List.getElem_mem hjx, f, rfl, htx⟩
      · exact ⟨l[jy], List.getElem_mem hjy, k, rfl, hty⟩
    · exact ⟨h, (List.eraseIdx_sublist l i).mem hh', htg⟩
  have hused_sub : usedGloves l' ⊆ usedGloves l := fun g hg ↦ by
    rcases (usedGloves_cons h₀ (l.eraseIdx i) ▸ hg) with hg0 | hge
    · rcases (by simpa [h₀] using hg0 : g = f.glove ∨ g = k.glove) with rfl | rfl
      · exact mem_usedGloves.mpr ⟨l[jx], List.getElem_mem hjx,
          Handshake.touchesGlove_mem_usedGloves ⟨f, rfl, htx⟩⟩
      · exact mem_usedGloves.mpr ⟨l[jy], List.getElem_mem hjy,
          Handshake.touchesGlove_mem_usedGloves ⟨k, rfl, hty⟩⟩
    · exact usedGloves_sublist (List.eraseIdx_sublist l i) hge
  have hcost : cost l' ≤ cost l := Set.ncard_le_ncard hused_sub (usedGloves_finite l)
  let extra : ℕ → GloveSide G → Set V := fun r c ↦
    {v | (v = x ∧ c = f ∧ r ≤ jx) ∨ (v = y ∧ c = k ∧ r ≤ jy)}
  have hextra_step : ∀ (r : ℕ) (_ : r < l.length) (c : GloveSide G),
      contamBefore l r c ∪ extra r c ⊆ contamBefore l (r + 1) c ∪ extra (r + 1) c := by
    rintro r _ c v (hv0 | ⟨rfl, rfl, hrjx⟩ | ⟨rfl, rfl, hrjy⟩)
    · exact Or.inl (contamBefore_mono l (Nat.le_succ r) c hv0)
    · exact (eq_or_lt_of_le hrjx).elim
        (fun h ↦ Or.inl (by
          subst h; rw [contamBefore_succ hjx]; exact touchesSide_mem_stepContam htx))
        (fun h ↦ Or.inr (Or.inl ⟨rfl, rfl, Nat.succ_le_of_lt h⟩))
    · exact (eq_or_lt_of_le hrjy).elim
        (fun h ↦ Or.inl (by
          subst h; rw [contamBefore_succ hjy]; exact touchesSide_mem_stepContam hty))
        (fun h ↦ Or.inr (Or.inr ⟨rfl, rfl, Nat.succ_le_of_lt h⟩))
  have hextra_flip_empty : ∀ (r : ℕ) (hr : r < l.length) (u : V) (ar br : GloveSide G)
      (habr : ar.glove ≠ br.glove) (w : V),
      l[r] = .double u ar br habr w → extra r ar.flip = ∅ ∧ extra r br.flip = ∅ := by
    intro r hr u ar br habr w hlr
    have hfresh_no : ∀ (s fw : GloveSide G) (w₀ : V) (jw : ℕ) (hjw : jw < l.length),
        (s = ar ∨ s = br) → l[jw].TouchesSide w₀ fw → contamBefore l jw fw = ∅ →
        contamBefore l jw fw.flip = ∅ → s.flip = fw → r ≤ jw → False := by
      intro s fw w₀ jw hjw hs_ab htw hfw0 hffw0 hsf hrjw
      have hfg : fw.glove ∈ l[r].usedGloves := by
        rw [← hsf, GloveSide.flip_glove, hlr]; rcases hs_ab with rfl | rfl <;> simp
      rcases eq_or_lt_of_le hrjw with rfl | hlt
      · rw [hlr, Handshake.touchesSide_double] at htw
        rcases htw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hs_ab with rfl | rfl
        · exact GloveSide.flip_ne_self _ hsf
        · exact habr (by simpa using congrArg GloveSide.glove hsf.symm)
        · exact habr (by simpa using congrArg GloveSide.glove hsf)
        · exact GloveSide.flip_ne_self _ hsf
      · exact notMem_usedGloves_before_of_empty hfw0 hffw0 hlt hr hfg
    have hno : ∀ s : GloveSide G, s = ar ∨ s = br → extra r s.flip = ∅ := fun s hs_ab ↦
      Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ hv.elim
        (fun ⟨_, hsf, hrjx⟩ ↦ hfresh_no s f x jx hjx hs_ab htx hfx0 hffx0 hsf hrjx)
        (fun ⟨_, hsk, hrjy⟩ ↦ hfresh_no s k y jy hjy hs_ab hty hky0 hfky0 hsk hrjy)
    exact ⟨hno ar (Or.inl rfl), hno br (Or.inr rfl)⟩
  have hsim_sub : ∀ (r : ℕ), r ≤ l.length → ∀ c : GloveSide G,
      simState l i h₀ r c ⊆ contamBefore l r c ∪ extra r c := by
    intro r hrl; induction r with
    | zero =>
      intro c; dsimp only [simState, contamBefore_zero]
      by_cases hcf : c = f
      · subst hcf; rw [stepContam_double_left]; intro v hv
        exact Or.inr (Or.inl ⟨by simpa using hv, rfl, Nat.zero_le _⟩)
      · by_cases hck : c = k
        · subst hck; rw [stepContam_double_right]; intro v hv
          exact Or.inr (Or.inr ⟨by simpa using hv, rfl, Nat.zero_le _⟩)
        · by_cases hcff : c = f.flip
          · subst hcff; simp [h₀]
          · by_cases hckf : c = k.flip
            · subst hckf; simp [h₀]
            · rw [stepContam_double_other _ _ _ _ _ _ hcf hck hcff hckf]; exact Set.empty_subset _
    | succ r ih =>
      have hr : r < l.length := Nat.lt_of_succ_le hrl
      have ihr := ih (Nat.le_of_lt hr)
      intro c; simp only [simState, hr, ↓reduceDIte]
      split_ifs with hri
      · exact (ihr c).trans (hextra_step r hr c)
      · rcases hlr : l[r] with ⟨u, ar, w⟩ | ⟨u, ar, br, habr, w⟩
        · exact (not_single_of_isDouble hdbl hr hlr).elim
        · refine (stepContam_mono ihr _ c).trans ?_
          have ⟨he_ar, he_br⟩ := hextra_flip_empty r hr u ar br habr w hlr
          by_cases hca : c = ar
          · subst hca; rw [stepContam_double_left]
            exact Set.union_subset (hextra_step r hr c) (Set.singleton_subset_iff.mpr
              (Or.inl (by rw [contamBefore_succ hr, hlr, stepContam_double_left]; simp)))
          · by_cases hcb : c = br
            · subst hcb; rw [stepContam_double_right]
              exact Set.union_subset (hextra_step r hr c) (Set.singleton_subset_iff.mpr
                (Or.inl (by rw [contamBefore_succ hr, hlr, stepContam_double_right]; simp)))
            · by_cases hcaf : c = ar.flip
              · subst hcaf; rw [stepContam_double_mid_left, he_ar, he_br, Set.union_empty,
                  Set.union_empty]
                exact Set.Subset.trans
                  (by rw [contamBefore_succ hr, hlr, stepContam_double_mid_left])
                  Set.subset_union_left
              · by_cases hcbf : c = br.flip
                · subst hcbf; rw [stepContam_double_mid_right, he_ar, he_br, Set.union_empty,
                    Set.union_empty]
                  exact Set.Subset.trans
                    (by rw [contamBefore_succ hr, hlr, stepContam_double_mid_right])
                    Set.subset_union_left
                · rw [stepContam_double_other _ _ _ _ _ _ hca hcb hcaf hcbf]
                  exact hextra_step r hr c
  have hstep_clean_r : ∀ (r : ℕ) (hr : r < l.length), stepIsClean (simState l i h₀ r) l[r] := by
    intro r hr
    have hcr := (isClean_iff_forall_getElem l).mp hc r hr
    rcases hlr : l[r] with ⟨u, ar, w⟩ | ⟨u, ar, br, habr, w⟩
    · exact (not_single_of_isDouble hdbl hr hlr).elim
    · rw [hlr, stepIsClean_double] at hcr; rw [stepIsClean_double]
      have check_side : ∀ (s : GloveSide G) (z : V),
          contamBefore l r s ⊆ {z} → l[r].TouchesSide z s → simState l i h₀ r s ⊆ {z} := by
        intro s z hsub hts_z
        have hsg := Handshake.touchesGlove_mem_usedGloves ⟨s, rfl, hts_z⟩
        refine (hsim_sub r (Nat.le_of_lt hr) s).trans (Set.union_subset hsub ?_)
        rintro v (⟨rfl, rfl, hrjx⟩ | ⟨rfl, rfl, hrjy⟩)
        · exact (eq_or_lt_of_le hrjx).elim
            (fun h ↦ Set.mem_singleton_iff.mpr
              (hc.touchesSide_unique (List.getElem_mem hr) (List.getElem_mem hr) (h ▸ htx) hts_z))
            (fun h ↦ (notMem_usedGloves_before_of_empty hfx0 hffx0 h hr hsg).elim)
        · exact (eq_or_lt_of_le hrjy).elim
            (fun h ↦ Set.mem_singleton_iff.mpr
              (hc.touchesSide_unique (List.getElem_mem hr) (List.getElem_mem hr) (h ▸ hty) hts_z))
            (fun h ↦ (notMem_usedGloves_before_of_empty hky0 hfky0 h hr hsg).elim)
      exact ⟨check_side ar u hcr.1 (by rw [hlr]; exact Or.inl ⟨rfl, rfl⟩),
        check_side br w hcr.2 (by rw [hlr]; exact Or.inr ⟨rfl, rfl⟩)⟩
  have hc' : IsClean l' := by
    rw [isClean_iff_forall_getElem]; intro m hm
    rcases m with _ | m'
    · simp [l', h₀]
    · let r := if m' < i then m' else m' + 1
      have hr : r < l.length := by dsimp only [r]; split_ifs <;> omega
      have hri : r ≠ i := by dsimp only [r]; split_ifs <;> omega
      have hm_eq : m' + 1 = (if r < i then r + 1 else r) := by dsimp only [r]; split_ifs <;> omega
      obtain ⟨_, hget, hcb⟩ := moveToFront_at l hi h₀ hr hri
      have hstep_idx : l'[m' + 1] = l[r] := by simp only [l', hm_eq]; exact hget
      have hcb_idx : contamBefore l' (m' + 1) = simState l i h₀ r := by
        simp only [l', hm_eq]; exact hcb
      rw [hcb_idx, hstep_idx]; exact hstep_clean_r r hr
  have hcount : countEmptyEmpty l < countEmptyEmpty l' := by
    let S₀ : Finset (Fin l.length) := Finset.univ.filter fun r ↦
      handshakeContamType (contamBefore l r.1) l[r.1] = .emptyEmpty
    let S₁ : Finset (Fin l'.length) := Finset.univ.filter fun m ↦
      handshakeContamType (contamBefore l' m.1) l'[m.1] = .emptyEmpty
    have h0_lt : 0 < l'.length := by rw [hlen]; omega
    let embIdx : Fin l.length → Fin l'.length := fun r ↦
      if hlt : r.1 < i then ⟨r.1 + 1, by rw [hlen]; omega⟩
      else if r.1 = i then ⟨0, h0_lt⟩ else ⟨r.1, by rw [hlen]; exact r.2⟩
    have hemb_mem : ∀ r ∈ S₀, embIdx r ∈ S₁ := by
      intro r hrS
      have hree := (Finset.mem_filter.mp hrS).2
      have hr_ne_i : r.1 ≠ i := fun heq ↦ hnot_ee (heq ▸ hree)
      rcases hlr : l[r.1] with ⟨u, ar, w⟩ | ⟨u, ar, br, habr, w⟩
      · exact (not_single_of_isDouble hdbl r.2 hlr).elim
      · rw [hlr, handshakeContamType_double, pairContamType_eq_emptyEmpty_iff] at hree
        have ⟨he_ar, he_br⟩ := hextra_flip_empty r.1 r.2 u ar br habr w hlr
        obtain ⟨_, hget, hcb⟩ := moveToFront_at l hi h₀ r.2 hr_ne_i
        have hval : (embIdx r).1 = (if r.1 < i then r.1 + 1 else r.1) := by
          by_cases hlt : r.1 < i <;> simp [embIdx, hlt, hr_ne_i]
        have hstep_idx : l'[(embIdx r).1] = l[r.1] := by simp only [l', hval]; exact hget
        have hcb_idx : contamBefore l' (embIdx r).1 = simState l i h₀ r.1 := by
          simp only [l', hval]; exact hcb
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hcb_idx, hstep_idx, hlr, handshakeContamType_double, pairContamType_eq_emptyEmpty_iff]
        exact ⟨Set.eq_empty_of_subset (hsim_sub r.1 (Nat.le_of_lt r.2) ar.flip)
            (by rw [hree.1, he_ar, Set.empty_union]),
          Set.eq_empty_of_subset (hsim_sub r.1 (Nat.le_of_lt r.2) br.flip)
            (by rw [hree.2, he_br, Set.empty_union])⟩
    have hinj_S₀ : Set.InjOn embIdx S₀ := fun r₁ hr₁ r₂ hr₂ heq ↦ by
      have hne₁ : r₁.1 ≠ i := fun h ↦ hnot_ee (h ▸ (Finset.mem_filter.mp hr₁).2)
      have hne₂ : r₂.1 ≠ i := fun h ↦ hnot_ee (h ▸ (Finset.mem_filter.mp hr₂).2)
      have hval := congrArg Fin.val heq
      by_cases h1 : r₁.1 < i <;> by_cases h2 : r₂.1 < i <;>
        simp only [embIdx, h1, h2, hne₁, hne₂, ↓reduceDIte, ↓reduceIte] at hval <;>
        exact Fin.ext (by omega)
    let zeroIdx : Fin l'.length := ⟨0, h0_lt⟩
    have hzero_not_img : zeroIdx ∉ S₀.image embIdx := by
      rintro hp; obtain ⟨r, hrS, heq⟩ := Finset.mem_image.mp hp
      have hne : r.1 ≠ i := fun h ↦ hnot_ee (h ▸ (Finset.mem_filter.mp hrS).2)
      have hval := congrArg Fin.val heq
      by_cases hlt : r.1 < i <;>
        simp only [embIdx, hlt, hne, ↓reduceDIte, ↓reduceIte, zeroIdx] at hval <;> omega
    have hsub : insert zeroIdx (S₀.image embIdx) ⊆ S₁ := fun m hm ↦
      (Finset.mem_insert.mp hm).elim
        (fun h ↦ h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [zeroIdx, l', h₀]⟩)
        (fun h ↦ by obtain ⟨r, hrS, rfl⟩ := Finset.mem_image.mp h; exact hemb_mem r hrS)
    calc countEmptyEmpty l < S₀.card + 1 := Nat.lt_succ_self _
      _ = (insert zeroIdx (S₀.image embIdx)).card := by
          rw [Finset.card_insert_of_notMem hzero_not_img, Finset.card_image_of_injOn hinj_S₀]
      _ ≤ countEmptyEmpty l' := Finset.card_le_card hsub
  exact ⟨l', hlen, hs', hc', hdbl', hcost, htouch_sub, hcount⟩

/-- Reordering lemma ensuring direct contamination in all `(α, α)` handshakes: from any clean
double-gloved handshake sequence `s'` for a finite graph `H` where every vertex touches at most `C`
gloves, there exists a clean double-gloved handshake sequence `s''` for `H` of cost at most
`cost s'` preserving the `≤ C` per-vertex touch bound such that in every `(α, α)` handshake
`x|ab|cd|y` with outside contaminant `z`, at least one of `x, y` received `z` directly. -/
theorem exists_clean_seq_direct_sameSingle {V G : Type*} [Finite V] {H : SimpleGraph V}
    {s' : List (Handshake V G)} (hs' : IsHandshakeSeq H s') (hc' : IsClean s')
    (hdbl' : ∀ h ∈ s', h.IsDouble) {C : ℕ}
    (htouch' : ∀ v : V, {g : G | ∃ h ∈ s', h.TouchesGlove v g}.ncard ≤ C) :
    ∃ s'' : List (Handshake V G),
      IsHandshakeSeq H s'' ∧ IsClean s'' ∧ (∀ h ∈ s'', h.IsDouble) ∧
      cost s'' ≤ cost s' ∧
      (∀ v : V, {g : G | ∃ h ∈ s'', h.TouchesGlove v g}.ncard ≤ C) ∧
      ∀ (i : ℕ) (hi : i < s''.length) (x : V) (a b : GloveSide G)
        (hab : a.glove ≠ b.glove) (y z : V),
        s''[i] = .double x a b hab y →
        contamBefore s'' i a.flip = {z} →
        contamBefore s'' i b.flip = {z} →
        ReceivesDirectly s'' i x z ∨ ReceivesDirectly s'' i y z := by
  let DirectProp (s : List (Handshake V G)) : Prop :=
    ∀ (i : ℕ) (hi : i < s.length) (x : V) (a b : GloveSide G)
      (hab : a.glove ≠ b.glove) (y z : V),
      s[i] = .double x a b hab y → contamBefore s i a.flip = {z} →
      contamBefore s i b.flip = {z} → ReceivesDirectly s i x z ∨ ReceivesDirectly s i y z
  suffices ∀ (k : ℕ) (s : List (Handshake V G)),
      s.length - countEmptyEmpty s = k → IsHandshakeSeq H s → IsClean s →
      (∀ h ∈ s, h.IsDouble) → (∀ v : V, {g : G | ∃ h ∈ s, h.TouchesGlove v g}.ncard ≤ C) →
      ∃ s'', IsHandshakeSeq H s'' ∧ IsClean s'' ∧ (∀ h ∈ s'', h.IsDouble) ∧
        cost s'' ≤ cost s ∧ (∀ v : V, {g : G | ∃ h ∈ s'', h.TouchesGlove v g}.ncard ≤ C) ∧
        DirectProp s'' from this _ s' rfl hs' hc' hdbl' htouch'
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s hk hs hc hdbl htouch
    by_cases hex : ∃ (i : ℕ) (hi : i < s.length) (x : V) (a b : GloveSide G)
        (hab : a.glove ≠ b.glove) (y : V) (f k_side : GloveSide G),
        s[i] = .double x a b hab y ∧
        handshakeContamType (contamBefore s i) s[i] ≠ .emptyEmpty ∧
        GetsFreshSide s x f ∧ GetsFreshSide s y k_side
    · obtain ⟨i, hi, x, a, b, hab, y, f, k_side, hsi, hnot_ee, hfx, hky⟩ := hex
      obtain ⟨s₁, hlen₁, hs₁, hc₁, hdbl₁, hcost₁, htsub₁, hcnt₁⟩ :=
        moveToFront_step hs hc hdbl hi hsi hnot_ee hfx hky
      have hcnt_le : countEmptyEmpty s₁ ≤ s₁.length := by
        dsimp only [countEmptyEmpty]
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin s₁.length)) _
      have htouch₁ : ∀ v : V, {g : G | ∃ h ∈ s₁, h.TouchesGlove v g}.ncard ≤ C := fun v ↦
        (Set.ncard_le_ncard (htsub₁ v) ((usedGloves_finite s).subset fun g ⟨h, hh, htg⟩ ↦
          mem_usedGloves.mpr ⟨h, hh, Handshake.touchesGlove_mem_usedGloves htg⟩)).trans (htouch v)
      obtain ⟨s'', hs'', hc'', hdbl'', hcost'', htouch'', hdir''⟩ :=
        ih _ (by omega) s₁ rfl hs₁ hc₁ hdbl₁ htouch₁
      exact ⟨s'', hs'', hc'', hdbl'', hcost''.trans hcost₁, htouch'', hdir''⟩
    · refine ⟨s, hs, hc, hdbl, le_rfl, htouch, fun i hi x a b hab y z hsi haf hbf ↦ ?_⟩
      by_contra hnot_dir; rw [not_or] at hnot_dir
      have indirect_fresh : ∀ (v : V) (side : GloveSide G),
          s[i].TouchesSide v side → contamBefore s i side.flip = {z} →
          ¬ ReceivesDirectly s i v z → GetsFreshSide s v side := by
        intro v side hts_i hside_z hno_rec
        obtain ⟨j₀, hj₀, hj₀i, hz_not, hz_in⟩ :=
          exists_first_step_mem (s := side.flip) (z := z) (by rw [hside_z]; simp)
        have hj₀_sub := (contamBefore_mono s (Nat.le_of_lt hj₀i) side.flip).trans (by rw [hside_z])
        have hj₀_empty : contamBefore s j₀ side.flip = ∅ := Set.eq_empty_iff_forall_notMem.mpr
          fun w hw ↦ hz_not ((Set.mem_singleton_iff.mp (hj₀_sub hw)) ▸ hw)
        rcases hlj₀ : s[j₀] with ⟨u, c, w⟩ | ⟨u, c, d, hcd, w⟩
        · exact (not_single_of_isDouble hdbl hj₀ hlj₀).elim
        · have hz_in' := hz_in
          rw [contamBefore_succ hj₀, hlj₀, mem_stepContam_double] at hz_in'
          refine getsFreshSide_of_touchesSide_of_flip_empty hc hdbl hj₀ ?_ hj₀_empty
          rcases hz_in' with ⟨_, _, h1⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1 | h2, _⟩
          · exact (hz_not h1).elim
          · exact (hno_rec ⟨hi, side, hts_i, j₀, hj₀, hj₀i, hz_not, hz_in,
              by rw [hlj₀]; exact Or.inl ⟨rfl, h1⟩⟩).elim
          · exact (hno_rec ⟨hi, side, hts_i, j₀, hj₀, hj₀i, hz_not, hz_in,
              by rw [hlj₀]; exact Or.inr ⟨rfl, h1⟩⟩).elim
          · have hsc := GloveSide.flip_injective h1
            have huv : u = v := hc.touchesSide_unique (List.getElem_mem hj₀) (List.getElem_mem hi)
              (by rw [hlj₀, hsc]; exact Or.inl ⟨rfl, rfl⟩) hts_i
            rw [hlj₀, hsc, huv]; exact Or.inl ⟨rfl, rfl⟩
          · have hsd := GloveSide.flip_injective h2
            have hwv : w = v := hc.touchesSide_unique (List.getElem_mem hj₀) (List.getElem_mem hi)
              (by rw [hlj₀, hsd]; exact Or.inr ⟨rfl, rfl⟩) hts_i
            rw [hlj₀, hsd, hwv]; exact Or.inr ⟨rfl, rfl⟩
      have hnot_ee : handshakeContamType (contamBefore s i) s[i] ≠ .emptyEmpty := by
        rw [hsi, handshakeContamType_double, ne_eq, pairContamType_eq_emptyEmpty_iff, haf]; simp
      exact hex ⟨i, hi, x, a, b, hab, y, a, b, hsi, hnot_ee,
        indirect_fresh x a (by rw [hsi]; exact Or.inl ⟨rfl, rfl⟩) haf hnot_dir.1,
        indirect_fresh y b (by rw [hsi]; exact Or.inr ⟨rfl, rfl⟩) hbf hnot_dir.2⟩

/-! ### Quantitative upper bounds on `(α, α)` and unstable handshakes -/

/-- In a clean double-gloved handshake sequence `s` for a finite graph `H` where every vertex
touches at most `C` gloves and every `(α, α)` handshake has at least one directly contaminated
participant, the number of `(α, α)` handshakes is at most `C ^ 2 * |V(H)|`. -/
theorem count_sameSingle_le {V G : Type*} [Finite V] {H : SimpleGraph V}
    {s : List (Handshake V G)} (hs : IsHandshakeSeq H s) (hc : IsClean s)
    (hdbl : ∀ h ∈ s, h.IsDouble) {C : ℕ}
    (htouch : ∀ v : V, {g : G | ∃ h ∈ s, h.TouchesGlove v g}.ncard ≤ C)
    (hdir : ∀ (i : ℕ) (hi : i < s.length) (x : V) (a b : GloveSide G)
      (hab : a.glove ≠ b.glove) (y z : V),
      s[i] = .double x a b hab y → contamBefore s i a.flip = {z} →
      contamBefore s i b.flip = {z} →
      ReceivesDirectly s i x z ∨ ReceivesDirectly s i y z) :
    (Finset.univ.filter fun i : Fin s.length ↦
      handshakeContamType (contamBefore s i.1) s[i.1] = .sameSingle).card ≤
      C ^ 2 * Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let I_aa : Finset (Fin s.length) := Finset.univ.filter fun i ↦
    handshakeContamType (contamBefore s i.1) s[i.1] = .sameSingle
  have hex_tuple : ∀ i : I_aa, ∃ (u : V) (su : GloveSide G) (v : V) (sv : GloveSide G) (z : V),
      s[i.1.1].edge = s(u, v) ∧ s[i.1.1].TouchesSide u su ∧ s[i.1.1].TouchesSide v sv ∧
      contamBefore s i.1.1 su.flip = {z} ∧
      (∃ (j₀ : ℕ) (hj₀ : j₀ < s.length), s[j₀].TouchesSide z sv.flip) := by
    intro ⟨i, hiI⟩
    have hss := (Finset.mem_filter.mp hiI).2
    rcases hsi : s[i.1] with ⟨x, a, y⟩ | ⟨x, a, b, hab, y⟩
    · exact (not_single_of_isDouble hdbl i.2 hsi).elim
    · rw [hsi, handshakeContamType_double, pairContamType_eq_sameSingle_iff] at hss
      obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hss.1
      have hbz : contamBefore s i.1 b.flip = {z} := hss.2 ▸ hz
      have hxy : x ≠ y := by
        have hadj := hs.adj (List.getElem_mem i.2); rw [hsi] at hadj; exact hadj.ne
      rcases hdir i.1 i.2 x a b hab y z hsi hz hbz with hrec_x | hrec_y
      · obtain ⟨_, side, hts_x, j₀, hj₀, _, _, _, htz⟩ := hrec_x
        rw [hsi, Handshake.touchesSide_double] at hts_x
        have hsa : side = a := hts_x.elim (fun h ↦ h.2) (fun h ↦ (hxy h.1).elim)
        refine ⟨y, b, x, a, z, ?_, ?_, ?_, hbz, j₀, hj₀, hsa ▸ htz⟩
        · rw [Handshake.edge_double, Sym2.eq_swap]
        · rw [Handshake.touchesSide_double]; exact Or.inr ⟨rfl, rfl⟩
        · rw [Handshake.touchesSide_double]; exact Or.inl ⟨rfl, rfl⟩
      · obtain ⟨_, side, hts_y, j₀, hj₀, _, _, _, htz⟩ := hrec_y
        rw [hsi, Handshake.touchesSide_double] at hts_y
        have hsb : side = b := hts_y.elim (fun h ↦ (hxy h.1.symm).elim) (fun h ↦ h.2)
        refine ⟨x, a, y, b, z, ?_, ?_, ?_, hz, j₀, hj₀, hsb ▸ htz⟩
        · rw [Handshake.edge_double]
        · rw [Handshake.touchesSide_double]; exact Or.inl ⟨rfl, rfl⟩
        · rw [Handshake.touchesSide_double]; exact Or.inr ⟨rfl, rfl⟩
  let uOf : I_aa → V := fun i ↦ (hex_tuple i).choose
  let suOf : I_aa → GloveSide G := fun i ↦ (hex_tuple i).choose_spec.choose
  let vOf : I_aa → V := fun i ↦ (hex_tuple i).choose_spec.choose_spec.choose
  let svOf : I_aa → GloveSide G := fun i ↦
    (hex_tuple i).choose_spec.choose_spec.choose_spec.choose
  let zOf : I_aa → V := fun i ↦
    (hex_tuple i).choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hspec : ∀ i : I_aa,
      s[i.1.1].edge = s(uOf i, vOf i) ∧ s[i.1.1].TouchesSide (uOf i) (suOf i) ∧
      s[i.1.1].TouchesSide (vOf i) (svOf i) ∧ contamBefore s i.1.1 (suOf i).flip = {zOf i} ∧
      (∃ (j₀ : ℕ) (hj₀ : j₀ < s.length), s[j₀].TouchesSide (zOf i) (svOf i).flip) :=
    fun i ↦ (hex_tuple i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let touchedSet : V → Set G := fun w ↦ {g : G | ∃ h ∈ s, h.TouchesGlove w g}
  have hts_fin : ∀ w : V, (touchedSet w).Finite := fun w ↦
    (usedGloves_finite s).subset fun g ⟨h, hh, htg⟩ ↦
      mem_usedGloves.mpr ⟨h, hh, Handshake.touchesGlove_mem_usedGloves htg⟩
  have hcard_Z : ∀ u : V,
      (Finset.univ.filter fun z : V ↦ ∃ i : I_aa, uOf i = u ∧ zOf i = z).card ≤ C := by
    intro u
    let Zu : Set V := {z : V | ∃ i : I_aa, uOf i = u ∧ zOf i = z}
    let pickI : Zu → I_aa := fun z ↦ z.2.choose
    have hpickI : ∀ z : Zu, uOf (pickI z) = u ∧ zOf (pickI z) = z.1 := fun z ↦ z.2.choose_spec
    let fZ : Zu → G := fun z ↦ (suOf (pickI z)).glove
    have hfZ_mem : ∀ z : Zu, fZ z ∈ touchedSet u := fun z ↦
      ⟨s[(pickI z).1.1], List.getElem_mem (pickI z).1.2, suOf (pickI z), rfl,
        (hpickI z).1 ▸ (hspec (pickI z)).2.1⟩
    have hfZ_inj : Function.Injective fZ := by
      intro z₁ z₂ hg
      let i₁ := pickI z₁; let i₂ := pickI z₂
      have hi₁ := hpickI z₁; have hi₂ := hpickI z₂
      have hs₁ := hspec i₁; have hs₂ := hspec i₂
      have hz_eq : zOf i₁ = zOf i₂ := by
        rcases GloveSide.eq_or_eq_flip_of_glove_eq (hg : (suOf i₁).glove = (suOf i₂).glove) with
          hside | hside
        · rcases le_total i₁.1.1 i₂.1.1 with hle | hle
          · have hsub := contamBefore_mono s hle (suOf i₁).flip
            rw [hs₁.2.2.2.1, ← hside, hs₂.2.2.2.1] at hsub
            exact Set.singleton_subset_singleton.mp hsub
          · have hsub := contamBefore_mono s hle (suOf i₂).flip
            rw [hs₂.2.2.2.1, hside, hs₁.2.2.2.1] at hsub
            exact (Set.singleton_subset_singleton.mp hsub).symm
        · have hflip_lt : ∀ (a b : I_aa), a.1.1 < b.1.1 → suOf a = (suOf b).flip →
              uOf a = u → uOf b = u → zOf a = zOf b := by
            intro a b hlt hab_f hau hbu
            have hu_in : uOf a ∈ contamBefore s b.1.1 (suOf a) :=
              contamBefore_mono s (Nat.succ_le_of_lt hlt) (suOf a)
                (by rw [contamBefore_succ a.1.2]; exact touchesSide_mem_stepContam (hspec a).2.1)
            rw [hab_f, (hspec b).2.2.2.1] at hu_in
            have hzb_u : zOf b = u := (Set.mem_singleton_iff.mp hu_in).symm.trans hau
            have hcl_b := stepIsClean_touchesSide
              ((isClean_iff_forall_getElem s).mp hc b.1.1 b.1.2) (hspec b).2.1
            have hza_in : zOf a ∈ contamBefore s b.1.1 (suOf b) := by
              have hfa : (suOf a).flip = suOf b := by rw [hab_f, GloveSide.flip_flip]
              rw [← hfa]
              exact contamBefore_mono s (Nat.le_of_lt hlt) (suOf a).flip
                (by rw [(hspec a).2.2.2.1]; simp)
            exact ((Set.mem_singleton_iff.mp (hcl_b hza_in)).trans hbu).trans hzb_u.symm
          rcases lt_trichotomy i₁.1.1 i₂.1.1 with hlt | heq | hgt
          · exact hflip_lt i₁ i₂ hlt (by rw [hside, GloveSide.flip_flip]) hi₁.1 hi₂.1
          · rw [Subtype.ext (Fin.ext heq)]
          · exact (hflip_lt i₂ i₁ hgt hside hi₂.1 hi₁.1).symm
      exact Subtype.ext (hi₁.2.symm.trans (hz_eq.trans hi₂.2))
    have hZu_card : (Finset.univ.filter fun z : V ↦ ∃ i : I_aa, uOf i = u ∧ zOf i = z).card =
        Zu.ncard := by
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite Zu)]; congr 1; ext z; simp [Zu]
    have hrg : Zu.ncard = (Set.range fZ).ncard :=
      (Nat.card_coe_set_eq Zu).symm.trans (Set.ncard_range_of_injective hfZ_inj).symm
    rw [hZu_card, hrg]
    exact (Set.ncard_le_ncard (Set.range_subset_iff.mpr hfZ_mem) (hts_fin u)).trans (htouch u)
  have hcard_Iuz : ∀ u z : V,
      (Finset.univ.filter fun i : I_aa ↦ uOf i = u ∧ zOf i = z).card ≤ C := by
    intro u z
    let Suz : Set I_aa := {i : I_aa | uOf i = u ∧ zOf i = z}
    let fI : Suz → G := fun i ↦ (svOf i.1).glove
    have hfI_mem : ∀ i : Suz, fI i ∈ touchedSet z := by
      intro ⟨i, hi_uz⟩
      obtain ⟨j₀, hj₀, htz⟩ := (hspec i).2.2.2.2
      exact ⟨s[j₀], List.getElem_mem hj₀, (svOf i).flip, by simp [fI], hi_uz.2 ▸ htz⟩
    have hfI_inj : Function.Injective fI := by
      rintro ⟨i₁, hu₁, hz₁⟩ ⟨i₂, hu₂, hz₂⟩ hg
      have hs₁ := hspec i₁; have hs₂ := hspec i₂
      obtain ⟨j₁, hj₁, htz₁⟩ := hs₁.2.2.2.2
      obtain ⟨j₂, hj₂, htz₂⟩ := hs₂.2.2.2.2
      rw [hz₁] at htz₁; rw [hz₂] at htz₂
      have hv_eq : vOf i₁ = vOf i₂ := by
        rcases GloveSide.eq_or_eq_flip_of_glove_eq hg with hside | hside
        · exact hc.touchesSide_unique (List.getElem_mem i₁.1.2) (List.getElem_mem i₂.1.2)
            hs₁.2.2.1 (hside ▸ hs₂.2.2.1)
        · have hflip : (svOf i₂).flip = svOf i₁ := by rw [hside, GloveSide.flip_flip]
          have hv₁_z := hc.touchesSide_unique (List.getElem_mem i₁.1.2) (List.getElem_mem hj₂)
            hs₁.2.2.1 (hflip ▸ htz₂)
          have hv₂_z := hc.touchesSide_unique (List.getElem_mem i₂.1.2) (List.getElem_mem hj₁)
            hs₂.2.2.1 (hside ▸ htz₁)
          exact hv₁_z.trans hv₂_z.symm
      have hedge_eq : s[i₁.1.1].edge = s[i₂.1.1].edge := by rw [hs₁.1, hs₂.1, hu₁, hu₂, hv_eq]
      have hnd := hs.nodup_map_edge
      rw [List.nodup_iff_injective_get] at hnd
      have hm1 : i₁.1.1 < (s.map Handshake.edge).length := by simp [i₁.1.2]
      have hm2 : i₂.1.1 < (s.map Handshake.edge).length := by simp [i₂.1.2]
      have hfin := hnd (by simpa using hedge_eq :
        (s.map Handshake.edge).get ⟨i₁.1.1, hm1⟩ = (s.map Handshake.edge).get ⟨i₂.1.1, hm2⟩)
      exact Subtype.ext (Subtype.ext (Fin.ext (Fin.mk.inj hfin)))
    have hSuz_card : (Finset.univ.filter fun i : I_aa ↦ uOf i = u ∧ zOf i = z).card =
        Suz.ncard := by
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite Suz)]; congr 1; ext i; simp [Suz]
    have hrg : Suz.ncard = (Set.range fI).ncard :=
      (Nat.card_coe_set_eq Suz).symm.trans (Set.ncard_range_of_injective hfI_inj).symm
    rw [hSuz_card, hrg]
    exact (Set.ncard_le_ncard (Set.range_subset_iff.mpr hfI_mem) (hts_fin z)).trans (htouch z)
  have hpart : I_aa.card =
      ∑ u : V, ∑ z ∈ Finset.univ.filter (fun z : V ↦ ∃ i : I_aa, uOf i = u ∧ zOf i = z),
        (Finset.univ.filter fun i : I_aa ↦ uOf i = u ∧ zOf i = z).card := by
    calc I_aa.card = (Finset.univ : Finset I_aa).card := (Fintype.card_coe I_aa).symm
      _ = ∑ p ∈ (Finset.univ : Finset (V × V)),
            (Finset.univ.filter fun i : I_aa ↦ (uOf i, zOf i) = p).card :=
          Finset.card_eq_sum_card_fiberwise (f := fun i : I_aa ↦ (uOf i, zOf i))
            (fun _ _ ↦ Finset.mem_univ _)
      _ = ∑ u : V, ∑ z : V, (Finset.univ.filter fun i : I_aa ↦ uOf i = u ∧ zOf i = z).card := by
          rw [Fintype.sum_prod_type]
          simp only [Prod.mk.injEq]
      _ = ∑ u : V, ∑ z ∈ Finset.univ.filter (fun z : V ↦ ∃ i : I_aa, uOf i = u ∧ zOf i = z),
            (Finset.univ.filter fun i : I_aa ↦ uOf i = u ∧ zOf i = z).card := by
          refine Finset.sum_congr rfl fun u _ ↦ (Finset.sum_subset (Finset.subset_univ _) ?_).symm
          intro z _ hz_not
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun i _ hiz ↦ hz_not (Finset.mem_filter.mpr ⟨Finset.mem_univ z, i, hiz⟩)
  rw [hpart]
  calc ∑ u : V, ∑ z ∈ Finset.univ.filter (fun z : V ↦ ∃ i : I_aa, uOf i = u ∧ zOf i = z),
          (Finset.univ.filter fun i : I_aa ↦ uOf i = u ∧ zOf i = z).card
      ≤ ∑ u : V, ∑ _z ∈ Finset.univ.filter (fun z : V ↦ ∃ i : I_aa, uOf i = u ∧ zOf i = z), C :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun z _ ↦ hcard_Iuz u z
    _ = ∑ u : V,
          (Finset.univ.filter (fun z : V ↦ ∃ i : I_aa, uOf i = u ∧ zOf i = z)).card * C := by
        simp [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ _u : V, C * C := Finset.sum_le_sum fun u _ ↦ Nat.mul_le_mul_right C (hcard_Z u)
    _ = C ^ 2 * Nat.card V := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, sq,
          mul_comm]

/-- In any double-gloved handshake sequence `l`, every unstable handshake strictly increases the
sum of `min (|t c|) 2` over all oriented sides of `usedGloves l`, so the number of unstable
handshakes in `l` is at most `4 * cost l`. -/
theorem count_unstable_double_le {V G : Type*} {l : List (Handshake V G)}
    (hdbl : ∀ h ∈ l, h.IsDouble) :
    (Finset.univ.filter fun i : Fin l.length ↦
      ¬ (handshakeContamType (contamBefore l i.1) l[i.1]).IsStable).card ≤
      4 * cost l := by
  classical
  let U : Finset G := (usedGloves_finite l).toFinset
  have hU_card : U.card = cost l := by
    rw [cost_def, ← Set.ncard_eq_toFinset_card _ (usedGloves_finite l)]
  let Sides : Finset (GloveSide G) := U.biUnion fun g ↦ {.pos g, .neg g}
  have hSides_card : Sides.card ≤ 2 * cost l := by
    calc Sides.card
        ≤ ∑ g ∈ U, ({.pos g, .neg g} : Finset (GloveSide G)).card := Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ U, 2 := Finset.sum_le_sum fun g _ ↦ Finset.card_insert_le _ _
      _ = 2 * cost l := by rw [Finset.sum_const, smul_eq_mul, mul_comm, hU_card]
  have hmem_Sides : ∀ {c : GloveSide G}, c.glove ∈ usedGloves l → c ∈ Sides := by
    intro c hc_used
    rw [Finset.mem_biUnion]
    refine ⟨c.glove, (Set.Finite.mem_toFinset _).mpr hc_used, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases c with ⟨g, _ | _⟩
    · exact Or.inr (by ext <;> simp)
    · exact Or.inl (by ext <;> simp)
  let pot : ContamState V G → ℕ := fun t ↦ ∑ c ∈ Sides, min (t c).ncard 2
  have hpot_zero : pot (contamBefore l 0) = 0 := by simp [pot]
  have hpot_max : ∀ t : ContamState V G, pot t ≤ 4 * cost l := fun t ↦ by
    calc pot t ≤ ∑ _c ∈ Sides, 2 := Finset.sum_le_sum fun c _ ↦ Nat.min_le_right _ 2
      _ = 2 * Sides.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * (2 * cost l) := Nat.mul_le_mul_left 2 hSides_card
      _ = 4 * cost l := by omega
  have hpot_step : ∀ (i : ℕ) (hi : i < l.length),
      pot (contamBefore l i) +
        (if (handshakeContamType (contamBefore l i) l[i]).IsStable then 0 else 1) ≤
        pot (contamBefore l (i + 1)) := by
    intro i hi
    have hterm_le : ∀ c ∈ Sides,
        min (contamBefore l i c).ncard 2 ≤ min (contamBefore l (i + 1) c).ncard 2 := fun c _ ↦
      min_le_min_right 2 (Set.ncard_le_ncard (contamBefore_mono l (Nat.le_succ i) c)
        (contamBefore_finite l (i + 1) c))
    by_cases hst : (handshakeContamType (contamBefore l i) l[i]).IsStable
    · simp only [hst, ↓reduceIte, add_zero]
      exact Finset.sum_le_sum hterm_le
    · simp only [hst, ↓reduceIte]
      rcases hli : l[i] with ⟨x, a, y⟩ | ⟨x, a, b, hab, y⟩
      · exact (not_single_of_isDouble hdbl hi hli).elim
      · rw [hli, handshakeContamType_double] at hst
        have hinc := unstable_pair_increases_min
          (contamBefore_finite l i a.flip) (contamBefore_finite l i b.flip) hst
        have hex_c₀ : ∃ c₀ ∈ Sides,
            min (contamBefore l i c₀).ncard 2 + 1 ≤ min (contamBefore l (i + 1) c₀).ncard 2 := by
          rcases hinc with hA | hB
          · refine ⟨a.flip, hmem_Sides (mem_usedGloves.mpr ⟨l[i], List.getElem_mem hi,
              by rw [hli]; simp⟩), ?_⟩
            rw [contamBefore_succ hi, hli, stepContam_double_mid_left]; exact hA
          · refine ⟨b.flip, hmem_Sides (mem_usedGloves.mpr ⟨l[i], List.getElem_mem hi,
              by rw [hli]; simp⟩), ?_⟩
            rw [contamBefore_succ hi, hli, stepContam_double_mid_right]; exact hB
        obtain ⟨c₀, hc₀, hstrict⟩ := hex_c₀
        have hsplit₀ := (Finset.add_sum_erase Sides (fun c ↦ min (contamBefore l i c).ncard 2)
          hc₀).symm
        have hsplit₁ := (Finset.add_sum_erase Sides
          (fun c ↦ min (contamBefore l (i + 1) c).ncard 2) hc₀).symm
        dsimp only [pot]
        rw [hsplit₀, hsplit₁]
        have herase_le := Finset.sum_le_sum fun c (hc : c ∈ Sides.erase c₀) ↦
          hterm_le c (Finset.mem_of_mem_erase hc)
        omega
  have hfin_sum : ∀ k ≤ l.length,
      (Finset.univ.filter fun i : Fin l.length ↦
        i.1 < k ∧ ¬ (handshakeContamType (contamBefore l i.1) l[i.1]).IsStable).card ≤
        pot (contamBefore l k) := by
    intro k hk
    induction k with
    | zero => rw [hpot_zero]; simp
    | succ n ih =>
      have hn_lt : n < l.length := Nat.lt_of_succ_le hk
      have ihn := ih (Nat.le_of_lt hn_lt)
      have hstep := hpot_step n hn_lt
      let Sn : Finset (Fin l.length) := Finset.univ.filter fun i ↦
        i.1 < n ∧ ¬ (handshakeContamType (contamBefore l i.1) l[i.1]).IsStable
      let Sn1 : Finset (Fin l.length) := Finset.univ.filter fun i ↦
        i.1 < n + 1 ∧ ¬ (handshakeContamType (contamBefore l i.1) l[i.1]).IsStable
      by_cases hst : (handshakeContamType (contamBefore l n) l[n]).IsStable
      · have heq : Sn1 = Sn := by
          ext i; simp only [Sn1, Sn, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hlt, hu⟩ ↦ ⟨(eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt)).elim
            (fun heqn ↦ (hu (heqn ▸ hst)).elim) id, hu⟩,
            fun ⟨hlt, hu⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hu⟩⟩
        change Sn1.card ≤ pot (contamBefore l (n + 1))
        rw [heq]; simp only [hst, ↓reduceIte, add_zero] at hstep; exact ihn.trans hstep
      · have heq : Sn1 = insert ⟨n, hn_lt⟩ Sn := by
          ext i; simp only [Sn1, Sn, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Fin.ext_iff]
          exact ⟨fun ⟨hlt, hu⟩ ↦ (eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt)).elim
            Or.inl (fun hlt' ↦ Or.inr ⟨hlt', hu⟩),
            fun h ↦ h.elim (fun heqn ↦ ⟨heqn ▸ Nat.lt_succ_self n, heqn ▸ hst⟩)
              (fun ⟨hlt', hu⟩ ↦ ⟨Nat.lt_succ_of_lt hlt', hu⟩)⟩
        have hnot_mem : (⟨n, hn_lt⟩ : Fin l.length) ∉ Sn := by simp [Sn]
        change Sn1.card ≤ pot (contamBefore l (n + 1))
        rw [heq, Finset.card_insert_of_notMem hnot_mem]
        simp only [hst, ↓reduceIte] at hstep
        change Sn.card ≤ pot (contamBefore l n) at ihn
        omega
  have hfull := hfin_sum l.length le_rfl
  have hfilter_eq :
      (Finset.univ.filter fun i : Fin l.length ↦
        i.1 < l.length ∧ ¬ (handshakeContamType (contamBefore l i.1) l[i.1]).IsStable) =
      (Finset.univ.filter fun i : Fin l.length ↦
        ¬ (handshakeContamType (contamBefore l i.1) l[i.1]).IsStable) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, i.2]
  rw [hfilter_eq] at hfull
  exact hfull.trans (hpot_max _)

end Papers.arxiv_2610_17602
