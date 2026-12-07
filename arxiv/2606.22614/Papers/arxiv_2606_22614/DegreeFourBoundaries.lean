module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chakshu Gupta, "Height functions on the $m
   \times n$ Miura-ori flip graph: degree sequence and diameter", arXiv:2606.22614,
   https://arxiv.org/abs/2606.22614. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22614.Defs
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Envelope, Parity, Cone-Pair Bijection, and Boundary Lemmas for Degree-4 Vertices

Formalization of the Envelope Lemma, Parity Lemma, Cone-Pair Bijection, and Boundary Lemma
characterizing height functions with two strict local minima and two strict local maxima on the
$m \times n$ rectangular grid graph `Combinatorics.Grid.rectGridGraph`.

## Main declarations

- **Envelope Lemma**: `Papers.«arxiv-2606.22614».strictLocalMinSet_nonempty`,
  `Papers.«arxiv-2606.22614».strictLocalMaxSet_nonempty`,
  `Papers.«arxiv-2606.22614».eq_inf'_add_rectGridDist`,
  `Papers.«arxiv-2606.22614».eq_sup'_sub_rectGridDist`,
  `Papers.«arxiv-2606.22614».eq_min_of_strictLocalMinSet_eq_pair`,
  `Papers.«arxiv-2606.22614».eq_max_of_strictLocalMaxSet_eq_pair`.
- **Parity Lemma & Active Apexes**: `Papers.«arxiv-2606.22614».isHeightFn_conePairRaw`,
  `Papers.«arxiv-2606.22614».conePairHeightFn_swap`,
  `Papers.«arxiv-2606.22614».isStrictLocalMin_conePairRaw_iff`,
  `Papers.«arxiv-2606.22614».strictLocalMinSet_conePairHeightFn_eq_pair_iff`.
- **Cone-Pair Bijection**: `Papers.«arxiv-2606.22614».IsGridLexLT`,
  `Papers.«arxiv-2606.22614».IsAdmissibleConePair`,
  `Papers.«arxiv-2606.22614».admissibleConePairCount`,
  `Papers.«arxiv-2606.22614».twoMinTwoMaxEquivAdmissibleConePair`,
  `Papers.«arxiv-2606.22614».card_twoMinTwoMax_eq_sum`.
- **Boundary Lemma**:
  `Papers.«arxiv-2606.22614».cornerCells_subset_strictLocalMaxSet_of_interior`,
  `Papers.«arxiv-2606.22614».three_le_card_strictLocalMaxSet_of_interior`,
  `Papers.«arxiv-2606.22614».admissibleConePairCount_eq_zero_of_interior`,
  `Papers.«arxiv-2606.22614».strictLocalExtremaSet_subset_boundaryCells_of_twoTwo`.

## Source correspondence

- `main.tex` (`arXiv:2606.22614v2`, Section 3):
  - Lemma 3.5: `eq_inf'_add_rectGridDist`, `eq_sup'_sub_rectGridDist`.
  - Lemma 3.6: `isHeightFn_conePairRaw`.
  - Proposition 3.7: `isStrictLocalMin_conePairRaw_iff`,
    `twoMinTwoMaxEquivAdmissibleConePair`, `card_twoMinTwoMax_eq_sum`.
  - Lemma 3.8: `three_le_card_strictLocalMaxSet_of_interior`,
    `admissibleConePairCount_eq_zero_of_interior`,
    `strictLocalExtremaSet_subset_boundaryCells_of_twoTwo`.
-/

public section

namespace Papers.arxiv_2606_22614

open Combinatorics.Grid

section GridDistanceHelpers

/-- Across every edge of `Combinatorics.Grid.rectGridGraph`, the Manhattan distance to any fixed
cell $q$ changes by $\pm 1$. -/
lemma rectGridDist_adj_natAbs_eq_one {m n : ℕ} (q : Fin m × Fin n)
    {u v : Fin m × Fin n} (huv : (rectGridGraph m n).Adj u v) :
    ((rectGridDist q u : ℤ) - rectGridDist q v).natAbs = 1 := by
  rw [rectGridGraph_adj_iff] at huv
  rw [rectGridDist_def, rectGridDist_def]
  rcases huv with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
  · have h1v : (u.1 : ℤ) = v.1 := congrArg (fun x : Fin m ↦ (x : ℤ)) h1
    rw [h1v]
    omega
  · have h1v : (u.1 : ℤ) = v.1 := congrArg (fun x : Fin m ↦ (x : ℤ)) h1
    rw [h1v]
    omega
  · have h2v : (u.2 : ℤ) = v.2 := congrArg (fun x : Fin n ↦ (x : ℤ)) h2
    rw [h2v]
    omega
  · have h2v : (u.2 : ℤ) = v.2 := congrArg (fun x : Fin n ↦ (x : ℤ)) h2
    rw [h2v]
    omega

/-- Any cell $v \ne q$ has a grid neighbor $u$ strictly closer to $q$ by one step. -/
lemma exists_adj_rectGridDist_add_one {m n : ℕ} {q v : Fin m × Fin n} (hne : v ≠ q) :
    ∃ u : Fin m × Fin n,
      (rectGridGraph m n).Adj v u ∧ rectGridDist q u + 1 = rectGridDist q v := by
  have hcoord : v.1.1 ≠ q.1.1 ∨ v.2.1 ≠ q.2.1 := by
    by_contra hcon
    push Not at hcon
    exact hne (Prod.ext (Fin.ext hcon.1) (Fin.ext hcon.2))
  rcases hcoord with h1 | h2
  · rcases Nat.lt_or_gt_of_ne h1 with hlt | hgt
    · refine ⟨(⟨v.1.1 + 1, by omega⟩, v.2),
        rectGridGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inl rfl⟩), ?_⟩
      rw [rectGridDist_def, rectGridDist_def]
      dsimp only
      omega
    · refine ⟨(⟨v.1.1 - 1, by omega⟩, v.2),
        rectGridGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inr (by dsimp only; omega)⟩), ?_⟩
      rw [rectGridDist_def, rectGridDist_def]
      dsimp only
      omega
  · rcases Nat.lt_or_gt_of_ne h2 with hlt | hgt
    · refine ⟨(v.1, ⟨v.2.1 + 1, by omega⟩),
        rectGridGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩), ?_⟩
      rw [rectGridDist_def, rectGridDist_def]
      dsimp only
      omega
    · refine ⟨(v.1, ⟨v.2.1 - 1, by omega⟩),
        rectGridGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inr (by dsimp only; omega)⟩), ?_⟩
      rw [rectGridDist_def, rectGridDist_def]
      dsimp only
      omega

/-- Every grid neighbor $u$ of a corner cell $c$ moves strictly closer to any apex $p$ avoiding
both sides incident to $c$. -/
lemma rectGridDist_adj_sub_one_of_corner_ne {m n : ℕ} {p c u : Fin m × Fin n}
    (hc : IsCornerCell c) (hp1 : p.1 ≠ c.1) (hp2 : p.2 ≠ c.2)
    (hadj : (rectGridGraph m n).Adj c u) :
    rectGridDist p u + 1 = rectGridDist p c := by
  rw [isCornerCell_iff] at hc
  rw [rectGridGraph_adj_iff] at hadj
  rw [rectGridDist_def, rectGridDist_def]
  have hne1 : p.1.1 ≠ c.1.1 := Fin.val_ne_of_ne hp1
  have hne2 : p.2.1 ≠ c.2.1 := Fin.val_ne_of_ne hp2
  rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
  · have h1v : (c.1 : ℕ) = u.1 := congrArg Fin.val h1
    rw [h1v]
    rcases hc.2 with hc2 | hc2 <;> omega
  · have h1v : (c.1 : ℕ) = u.1 := congrArg Fin.val h1
    rw [h1v]
    rcases hc.2 with hc2 | hc2 <;> omega
  · have h2v : (c.2 : ℕ) = u.2 := congrArg Fin.val h2
    rw [h2v]
    rcases hc.1 with hc1 | hc1 <;> omega
  · have h2v : (c.2 : ℕ) = u.2 := congrArg Fin.val h2
    rw [h2v]
    rcases hc.1 with hc1 | hc1 <;> omega

/-- A corner cell avoided in both coordinates by both apexes $p_1$ and $p_2$ is a strict local
maximum of `conePairRaw` $p_1$ $p_2$ $\delta$. -/
lemma isStrictLocalMax_conePairRaw_of_corner_ne {m n : ℕ} {p₁ p₂ c : Fin m × Fin n}
    (hc : IsCornerCell c) (h11 : p₁.1 ≠ c.1) (h12 : p₁.2 ≠ c.2)
    (h21 : p₂.1 ≠ c.1) (h22 : p₂.2 ≠ c.2) (δ : ℤ) :
    IsStrictLocalMax (conePairRaw p₁ p₂ δ) c := by
  rw [isStrictLocalMax_iff]
  intro u hadj
  have hd1 := rectGridDist_adj_sub_one_of_corner_ne hc h11 h12 hadj
  have hd2 := rectGridDist_adj_sub_one_of_corner_ne hc h21 h22 hadj
  simp only [conePairRaw_apply]
  omega

end GridDistanceHelpers

section EnvelopeLemma

/-- Every `RectGridHeightFn` on a nonempty grid has at least one strict local minimum. -/
lemma strictLocalMinSet_nonempty {m n : ℕ} (h : RectGridHeightFn m n) (hm : 0 < m) (hn : 0 < n) :
    (strictLocalMinSet h).Nonempty := by
  have huniv : (Finset.univ : Finset (Fin m × Fin n)).Nonempty :=
    ⟨(⟨0, hm⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
  obtain ⟨p, _, hpmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m × Fin n)) h huniv
  refine ⟨p, mem_strictLocalMinSet_iff.mpr (isStrictLocalMin_iff.mpr fun u hu ↦ ?_)⟩
  have hle : h p ≤ h u := hpmin u (Finset.mem_univ u)
  have hstep := isHeightFn_iff.mp h.isHeight hu
  omega

/-- Every `RectGridHeightFn` on a nonempty grid has at least one strict local maximum. -/
lemma strictLocalMaxSet_nonempty {m n : ℕ} (h : RectGridHeightFn m n) (hm : 0 < m) (hn : 0 < n) :
    (strictLocalMaxSet h).Nonempty := by
  rw [← strictLocalMinSet_neg]
  exact strictLocalMinSet_nonempty (-h) hm hn

private lemma exists_walk_to_strictLocalMin {m n : ℕ} (h : RectGridHeightFn m n) (m₀ : ℤ)
    (hm₀ : ∀ w : Fin m × Fin n, m₀ ≤ h w) :
    ∀ k : ℕ, ∀ u : Fin m × Fin n, (h u - m₀).toNat = k →
      ∃ p ∈ strictLocalMinSet h, ∃ w : (rectGridGraph m n).Walk u p, (w.length : ℤ) = h u - h p
  | 0, u, hk => by
    have hle := hm₀ u
    have heq : h u = m₀ := by omega
    refine ⟨u, mem_strictLocalMinSet_iff.mpr (isStrictLocalMin_iff.mpr fun y hy ↦ ?_), .nil, ?_⟩
    · have hy_ge := hm₀ y
      have hstep := isHeightFn_iff.mp h.isHeight hy
      omega
    · simp
  | k + 1, u, hk => by
    by_cases hmin : u ∈ strictLocalMinSet h
    · exact ⟨u, hmin, .nil, by simp⟩
    · rw [mem_strictLocalMinSet_iff, isStrictLocalMin_rectGridHeightFn_iff] at hmin
      push Not at hmin
      obtain ⟨u', hadj, hne⟩ := hmin
      have hstep := isHeightFn_iff.mp h.isHeight hadj
      have hu' : h u' = h u - 1 := by omega
      have hle' := hm₀ u'
      have hk' : (h u' - m₀).toNat = k := by omega
      obtain ⟨p, hp, w, hw⟩ := exists_walk_to_strictLocalMin h m₀ hm₀ k u' hk'
      refine ⟨p, hp, .cons hadj w, ?_⟩
      rw [SimpleGraph.Walk.length_cons]
      omega

/-- **Envelope Lemma (lower envelope)**: every grid height function $h$ satisfies
$h(v) = \min_{p \in P} (h(p) + d(p, v))$ where $P$ is the set of strict local minima of $h$. -/
theorem eq_inf'_add_rectGridDist {m n : ℕ} (h : RectGridHeightFn m n) (v : Fin m × Fin n) :
    h v = (strictLocalMinSet h).inf' (strictLocalMinSet_nonempty h v.1.pos v.2.pos)
      fun p ↦ h p + (rectGridDist p v : ℤ) := by
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun p _ ↦ ?_
    have hle := h.isHeight.natAbs_sub_le_dist (reachable_rectGridGraph p v)
    rw [rectGridGraph_dist] at hle
    omega
  · let m₀ : ℤ := (Finset.univ : Finset (Fin m × Fin n)).inf' ⟨v, Finset.mem_univ v⟩ h
    have hm₀ : ∀ w : Fin m × Fin n, m₀ ≤ h w := fun w ↦ Finset.inf'_le h (Finset.mem_univ w)
    obtain ⟨p, hp, w, hw⟩ := exists_walk_to_strictLocalMin h m₀ hm₀ (h v - m₀).toNat v rfl
    have hdist : (rectGridDist p v : ℤ) ≤ h v - h p := by
      have hle := rectGridDist_le_walk_length w
      rw [rectGridDist_comm]
      omega
    exact (Finset.inf'_le (fun q ↦ h q + (rectGridDist q v : ℤ)) hp).trans (by omega)

private lemma neg_inf'_neg {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℤ) :
    -(s.inf' hs fun q ↦ -f q) = s.sup' hs f := by
  apply le_antisymm
  · rw [neg_le]
    refine Finset.le_inf' hs _ fun q hq ↦ ?_
    exact neg_le_neg (Finset.le_sup' f hq)
  · refine Finset.sup'_le hs _ fun q hq ↦ ?_
    exact le_neg.mp (Finset.inf'_le (fun a ↦ -f a) hq)

/-- **Envelope Lemma (upper envelope)**: every grid height function $h$ satisfies
$h(v) = \max_{q \in Q} (h(q) - d(q, v))$ where $Q$ is the set of strict local maxima of $h$. -/
theorem eq_sup'_sub_rectGridDist {m n : ℕ} (h : RectGridHeightFn m n) (v : Fin m × Fin n) :
    h v = (strictLocalMaxSet h).sup' (strictLocalMaxSet_nonempty h v.1.pos v.2.pos)
      fun q ↦ h q - (rectGridDist q v : ℤ) := by
  have hneg := eq_inf'_add_rectGridDist (-h) v
  have hval : (strictLocalMinSet (-h)).inf' (strictLocalMinSet_nonempty (-h) v.1.pos v.2.pos)
      (fun q ↦ (-h) q + (rectGridDist q v : ℤ)) =
      (strictLocalMaxSet h).inf' (strictLocalMaxSet_nonempty h v.1.pos v.2.pos)
      (fun q ↦ -(h q - (rectGridDist q v : ℤ))) := by
    apply le_antisymm
    · refine Finset.le_inf' _ _ fun q hq ↦ ?_
      have hq' : q ∈ strictLocalMinSet (-h) := strictLocalMinSet_neg h ▸ hq
      exact (Finset.inf'_le (fun a ↦ (-h) a + (rectGridDist a v : ℤ)) hq').trans_eq (by
        simp only [RectGridHeightFn.neg_apply]; ring)
    · refine Finset.le_inf' _ _ fun q hq ↦ ?_
      have hq' : q ∈ strictLocalMaxSet h := strictLocalMinSet_neg h ▸ hq
      exact (Finset.inf'_le (fun a ↦ -(h a - (rectGridDist a v : ℤ))) hq').trans_eq (by
        simp only [RectGridHeightFn.neg_apply]; ring)
  rw [hval] at hneg
  have hsup := congrArg Neg.neg hneg
  rw [RectGridHeightFn.neg_apply, neg_neg, neg_inf'_neg] at hsup
  exact hsup

/-- Specialization of the lower envelope lemma when $h$ has exact minimum set $\{p_1, p_2\}$. -/
lemma eq_min_of_strictLocalMinSet_eq_pair {m n : ℕ} {h : RectGridHeightFn m n}
    {p₁ p₂ : Fin m × Fin n} (hmin : strictLocalMinSet h = {p₁, p₂}) (v : Fin m × Fin n) :
    h v = min (h p₁ + (rectGridDist p₁ v : ℤ)) (h p₂ + (rectGridDist p₂ v : ℤ)) := by
  have hne : ({p₁, p₂} : Finset (Fin m × Fin n)).Nonempty := ⟨p₁, by simp⟩
  calc h v = (strictLocalMinSet h).inf' (strictLocalMinSet_nonempty h v.1.pos v.2.pos)
        (fun p ↦ h p + (rectGridDist p v : ℤ)) := eq_inf'_add_rectGridDist h v
    _ = ({p₁, p₂} : Finset (Fin m × Fin n)).inf' hne
        (fun p ↦ h p + (rectGridDist p v : ℤ)) := by simp [hmin]
    _ = min (h p₁ + (rectGridDist p₁ v : ℤ)) (h p₂ + (rectGridDist p₂ v : ℤ)) := by
        simp [Finset.inf'_insert, Finset.inf'_singleton]

/-- Specialization of the upper envelope lemma when $h$ has exact maximum set $\{q_1, q_2\}$. -/
lemma eq_max_of_strictLocalMaxSet_eq_pair {m n : ℕ} {h : RectGridHeightFn m n}
    {q₁ q₂ : Fin m × Fin n} (hmax : strictLocalMaxSet h = {q₁, q₂}) (v : Fin m × Fin n) :
    h v = max (h q₁ - (rectGridDist q₁ v : ℤ)) (h q₂ - (rectGridDist q₂ v : ℤ)) := by
  have hne : ({q₁, q₂} : Finset (Fin m × Fin n)).Nonempty := ⟨q₁, by simp⟩
  calc h v = (strictLocalMaxSet h).sup' (strictLocalMaxSet_nonempty h v.1.pos v.2.pos)
        (fun q ↦ h q - (rectGridDist q v : ℤ)) := eq_sup'_sub_rectGridDist h v
    _ = ({q₁, q₂} : Finset (Fin m × Fin n)).sup' hne
        (fun q ↦ h q - (rectGridDist q v : ℤ)) := by simp [hmax]
    _ = max (h q₁ - (rectGridDist q₁ v : ℤ)) (h q₂ - (rectGridDist q₂ v : ℤ)) := by
        simp [Finset.sup'_insert, Finset.sup'_singleton]

end EnvelopeLemma

section ParityAndActiveApexes

private lemma even_rectGridDist_sub_rectGridDist {m n : ℕ} (p₁ p₂ v : Fin m × Fin n) :
    Even ((rectGridDist p₁ v : ℤ) - (rectGridDist p₂ v : ℤ) - (rectGridDist p₁ p₂ : ℤ)) := by
  rw [rectGridDist_def, rectGridDist_def, rectGridDist_def]
  have hev : ∀ x : ℤ, Even ((x.natAbs : ℤ) - x) := fun x ↦ by
    rcases Int.natAbs_eq x with h | h
    · exact ⟨0, by omega⟩
    · exact ⟨-x, by omega⟩
  obtain ⟨r₁, hr₁⟩ := hev ((p₁.1 : ℤ) - v.1)
  obtain ⟨r₂, hr₂⟩ := hev ((p₁.2 : ℤ) - v.2)
  obtain ⟨s₁, hs₁⟩ := hev ((p₂.1 : ℤ) - v.1)
  obtain ⟨s₂, hs₂⟩ := hev ((p₂.2 : ℤ) - v.2)
  obtain ⟨t₁, ht₁⟩ := hev ((p₁.1 : ℤ) - p₂.1)
  obtain ⟨t₂, ht₂⟩ := hev ((p₁.2 : ℤ) - p₂.2)
  push_cast at hr₁ hr₂ hs₁ hs₂ ht₁ ht₂ ⊢
  exact ⟨r₁ + r₂ - s₁ - s₂ - t₁ - t₂, by linarith⟩

/-- **Parity Lemma**: whenever $\delta \equiv d(p_1, p_2) \pmod 2$, the raw cone-pair envelope
$v \mapsto \min(d(p_1, v), \delta + d(p_2, v))$ is a graph height function on
`Combinatorics.Grid.rectGridGraph`. -/
theorem isHeightFn_conePairRaw {m n : ℕ} (p₁ p₂ : Fin m × Fin n) (δ : ℤ)
    (hpar : Even (δ - (rectGridDist p₁ p₂ : ℤ))) :
    IsHeightFn (rectGridGraph m n) (conePairRaw p₁ p₂ δ) := by
  rw [isHeightFn_iff]
  intro u v huv
  have h1 := rectGridDist_adj_natAbs_eq_one p₁ huv
  have h2 := rectGridDist_adj_natAbs_eq_one p₂ huv
  have hlip : (conePairRaw p₁ p₂ δ u - conePairRaw p₁ p₂ δ v).natAbs ≤ 1 := by
    simp only [conePairRaw_apply]
    omega
  have hpar_at : ∀ w : Fin m × Fin n,
      Even (conePairRaw p₁ p₂ δ w - (rectGridDist p₁ w : ℤ)) := fun w ↦ by
    obtain ⟨a, ha⟩ := even_rectGridDist_sub_rectGridDist p₁ p₂ w
    obtain ⟨b, hb⟩ := hpar
    simp only [conePairRaw_apply]
    rcases min_choice (rectGridDist p₁ w : ℤ) (δ + (rectGridDist p₂ w : ℤ)) with hmin | hmin
    · rw [hmin]
      exact ⟨0, by omega⟩
    · rw [hmin]
      exact ⟨b - a, by omega⟩
  obtain ⟨ru, hru⟩ := hpar_at u
  obtain ⟨rv, hrv⟩ := hpar_at v
  omega

@[simp] lemma strictLocalMaxSet_conePairHeightFn {m n : ℕ} (p₁ p₂ : Fin m × Fin n) (δ : ℤ)
    (hpar : Even (δ - (rectGridDist p₁ p₂ : ℤ))) :
    strictLocalMaxSet (conePairHeightFn p₁ p₂ δ hpar) =
      strictLocalMaxSet (conePairRaw p₁ p₂ δ) := by
  have heq : (⇑(conePairHeightFn p₁ p₂ δ hpar) : Fin m × Fin n → ℤ) =
      fun v ↦ conePairRaw p₁ p₂ δ v - conePairRaw p₁ p₂ δ (⟨0, p₁.1.pos⟩, ⟨0, p₁.2.pos⟩) :=
    funext fun v ↦ conePairHeightFn_apply_eq_sub_raw p₁ p₂ δ hpar v
  rw [heq, strictLocalMaxSet_sub_const]

@[simp] lemma strictLocalMinSet_conePairHeightFn {m n : ℕ} (p₁ p₂ : Fin m × Fin n) (δ : ℤ)
    (hpar : Even (δ - (rectGridDist p₁ p₂ : ℤ))) :
    strictLocalMinSet (conePairHeightFn p₁ p₂ δ hpar) =
      strictLocalMinSet (conePairRaw p₁ p₂ δ) := by
  have heq : (⇑(conePairHeightFn p₁ p₂ δ hpar) : Fin m × Fin n → ℤ) =
      fun v ↦ conePairRaw p₁ p₂ δ v - conePairRaw p₁ p₂ δ (⟨0, p₁.1.pos⟩, ⟨0, p₁.2.pos⟩) :=
    funext fun v ↦ conePairHeightFn_apply_eq_sub_raw p₁ p₂ δ hpar v
  rw [heq, strictLocalMinSet_sub_const]

@[simp] lemma strictLocalExtremaSet_conePairHeightFn {m n : ℕ} (p₁ p₂ : Fin m × Fin n) (δ : ℤ)
    (hpar : Even (δ - (rectGridDist p₁ p₂ : ℤ))) :
    strictLocalExtremaSet (conePairHeightFn p₁ p₂ δ hpar) =
      strictLocalExtremaSet (conePairRaw p₁ p₂ δ) := by
  rw [strictLocalExtremaSet_eq_union, strictLocalExtremaSet_eq_union,
    strictLocalMaxSet_conePairHeightFn, strictLocalMinSet_conePairHeightFn]

@[simp] lemma isStrictLocalMax_conePairHeightFn_iff {m n : ℕ} {p₁ p₂ : Fin m × Fin n} {δ : ℤ}
    {hpar : Even (δ - (rectGridDist p₁ p₂ : ℤ))} {v : Fin m × Fin n} :
    IsStrictLocalMax (conePairHeightFn p₁ p₂ δ hpar) v ↔
      IsStrictLocalMax (conePairRaw p₁ p₂ δ) v := by
  rw [← mem_strictLocalMaxSet_iff, ← mem_strictLocalMaxSet_iff,
    strictLocalMaxSet_conePairHeightFn]

@[simp] lemma isStrictLocalMin_conePairHeightFn_iff {m n : ℕ} {p₁ p₂ : Fin m × Fin n} {δ : ℤ}
    {hpar : Even (δ - (rectGridDist p₁ p₂ : ℤ))} {v : Fin m × Fin n} :
    IsStrictLocalMin (conePairHeightFn p₁ p₂ δ hpar) v ↔
      IsStrictLocalMin (conePairRaw p₁ p₂ δ) v := by
  rw [← mem_strictLocalMinSet_iff, ← mem_strictLocalMinSet_iff,
    strictLocalMinSet_conePairHeightFn]

private lemma conePairRaw_swap {m n : ℕ} (p₁ p₂ : Fin m × Fin n) (δ : ℤ) (v : Fin m × Fin n) :
    conePairRaw p₂ p₁ (-δ) v = conePairRaw p₁ p₂ δ v - δ := by
  simp only [conePairRaw_apply]
  omega

/-- Swapping the two apexes negates the relative height offset $\delta$ while yielding the same
origin-normalized `conePairHeightFn`. -/
theorem conePairHeightFn_swap {m n : ℕ} (p₁ p₂ : Fin m × Fin n) (δ : ℤ)
    (hpar : Even (δ - (rectGridDist p₁ p₂ : ℤ)))
    (hpar' : Even (-δ - (rectGridDist p₂ p₁ : ℤ))) :
    conePairHeightFn p₂ p₁ (-δ) hpar' = conePairHeightFn p₁ p₂ δ hpar := by
  ext v
  rw [conePairHeightFn_apply_eq_sub_raw, conePairHeightFn_apply_eq_sub_raw]
  have ho : ((⟨0, p₂.1.pos⟩, ⟨0, p₂.2.pos⟩) : Fin m × Fin n) =
      (⟨0, p₁.1.pos⟩, ⟨0, p₁.2.pos⟩) := rfl
  rw [ho, conePairRaw_swap, conePairRaw_swap]
  ring

/-- Active-apex characterization of strict local minima of `conePairRaw`. -/
theorem isStrictLocalMin_conePairRaw_iff {m n : ℕ} {p₁ p₂ : Fin m × Fin n} (hne : p₁ ≠ p₂)
    {δ : ℤ} (hpar : Even (δ - (rectGridDist p₁ p₂ : ℤ))) (v : Fin m × Fin n) :
    IsStrictLocalMin (conePairRaw p₁ p₂ δ) v ↔
      (v = p₁ ∧ -(rectGridDist p₁ p₂ : ℤ) < δ) ∨
        (v = p₂ ∧ δ < (rectGridDist p₁ p₂ : ℤ)) := by
  constructor
  · intro hv
    by_cases hp₁ : v = p₁
    · refine Or.inl ⟨hp₁, ?_⟩
      rw [hp₁] at hv
      by_contra hle
      push Not at hle
      obtain ⟨u, hadj, hdist⟩ := exists_adj_rectGridDist_add_one hne
      have hu := isStrictLocalMin_iff.mp hv u hadj
      simp only [conePairRaw_apply, rectGridDist_self, Nat.cast_zero] at hu
      rw [rectGridDist_comm p₂ p₁] at hu hdist
      omega
    · by_cases hp₂ : v = p₂
      · refine Or.inr ⟨hp₂, ?_⟩
        rw [hp₂] at hv
        by_contra hle
        push Not at hle
        obtain ⟨u, hadj, hdist⟩ := exists_adj_rectGridDist_add_one hne.symm
        have hu := isStrictLocalMin_iff.mp hv u hadj
        simp only [conePairRaw_apply, rectGridDist_self, Nat.cast_zero] at hu
        omega
      · exfalso
        rcases min_choice (rectGridDist p₁ v : ℤ) (δ + (rectGridDist p₂ v : ℤ)) with hmin | hmin
        · obtain ⟨u, hadj, hdist⟩ := exists_adj_rectGridDist_add_one hp₁
          have hu := isStrictLocalMin_iff.mp hv u hadj
          simp only [conePairRaw_apply] at hu
          omega
        · obtain ⟨u, hadj, hdist⟩ := exists_adj_rectGridDist_add_one hp₂
          have hu := isStrictLocalMin_iff.mp hv u hadj
          simp only [conePairRaw_apply] at hu
          omega
  · rintro (⟨rfl, hlo⟩ | ⟨rfl, hhi⟩)
    · rw [isStrictLocalMin_iff]
      intro u hu
      have h1 : rectGridDist v u = 1 := rectGridGraph_adj.mp hu
      have htri : rectGridDist v p₂ ≤ rectGridDist v u + rectGridDist u p₂ :=
        rectGridDist_triangle v u p₂
      rw [rectGridDist_comm u p₂] at htri
      obtain ⟨k, hk⟩ := hpar
      simp only [conePairRaw_apply, rectGridDist_self, Nat.cast_zero]
      omega
    · rw [isStrictLocalMin_iff]
      intro u hu
      have h2 : rectGridDist v u = 1 := rectGridGraph_adj.mp hu
      have htri : rectGridDist p₁ v ≤ rectGridDist p₁ u + rectGridDist u v :=
        rectGridDist_triangle p₁ u v
      rw [rectGridDist_comm u v] at htri
      obtain ⟨k, hk⟩ := hpar
      simp only [conePairRaw_apply, rectGridDist_self, Nat.cast_zero]
      omega

/-- Both apexes $p_1 \ne p_2$ are strict local minima of `conePairHeightFn` $p_1$ $p_2$ $\delta$
if and only if $-d(p_1, p_2) < \delta < d(p_1, p_2)$. -/
theorem strictLocalMinSet_conePairHeightFn_eq_pair_iff {m n : ℕ} {p₁ p₂ : Fin m × Fin n}
    (hne : p₁ ≠ p₂) {δ : ℤ} (hpar : Even (δ - (rectGridDist p₁ p₂ : ℤ))) :
    strictLocalMinSet (conePairHeightFn p₁ p₂ δ hpar) = {p₁, p₂} ↔
      -(rectGridDist p₁ p₂ : ℤ) < δ ∧ δ < (rectGridDist p₁ p₂ : ℤ) := by
  rw [strictLocalMinSet_conePairHeightFn]
  constructor
  · intro heq
    have hp₁ : p₁ ∈ strictLocalMinSet (conePairRaw p₁ p₂ δ) := by simp [heq]
    have hp₂ : p₂ ∈ strictLocalMinSet (conePairRaw p₁ p₂ δ) := by simp [heq]
    rw [mem_strictLocalMinSet_iff, isStrictLocalMin_conePairRaw_iff hne hpar] at hp₁ hp₂
    refine ⟨?_, ?_⟩
    · rcases hp₁ with ⟨_, hlo⟩ | ⟨he, _⟩
      · exact hlo
      · exact absurd he hne
    · rcases hp₂ with ⟨he, _⟩ | ⟨_, hhi⟩
      · exact absurd he hne.symm
      · exact hhi
  · rintro ⟨hlo, hhi⟩
    ext v
    rw [mem_strictLocalMinSet_iff, isStrictLocalMin_conePairRaw_iff hne hpar]
    simp [hlo, hhi]

end ParityAndActiveApexes

section ConePairBijection

/-- Strict row-major lexicographic order on $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$, used to
canonically order distinct unordered pairs $\{p_1, p_2\}$. -/
def IsGridLexLT {m n : ℕ} (a b : Fin m × Fin n) : Prop :=
  (a.1 : ℕ) < b.1 ∨ (a.1 = b.1 ∧ (a.2 : ℕ) < b.2)

/-- Definitional expansion of `IsGridLexLT`. -/
lemma isGridLexLT_def {m n : ℕ} (a b : Fin m × Fin n) :
    IsGridLexLT a b = ((a.1 : ℕ) < b.1 ∨ (a.1 = b.1 ∧ (a.2 : ℕ) < b.2)) := by rfl

/-- Characterization of `IsGridLexLT`. -/
@[simp] lemma isGridLexLT_iff {m n : ℕ} {a b : Fin m × Fin n} :
    IsGridLexLT a b ↔ (a.1 : ℕ) < b.1 ∨ (a.1 = b.1 ∧ (a.2 : ℕ) < b.2) := Iff.rfl

/-- Decidability of `IsGridLexLT`. -/
instance instDecidableRelIsGridLexLT {m n : ℕ} :
    DecidableRel (IsGridLexLT (m := m) (n := n)) :=
  fun a b ↦ decidable_of_iff ((a.1 : ℕ) < b.1 ∨ (a.1 = b.1 ∧ (a.2 : ℕ) < b.2))
    isGridLexLT_iff.symm

lemma isGridLexLT_irrefl {m n : ℕ} (a : Fin m × Fin n) : ¬ IsGridLexLT a a := by
  rw [isGridLexLT_iff]
  omega

lemma isGridLexLT_trans {m n : ℕ} {a b c : Fin m × Fin n}
    (hab : IsGridLexLT a b) (hbc : IsGridLexLT b c) : IsGridLexLT a c := by
  rw [isGridLexLT_iff, Fin.ext_iff] at hab hbc ⊢
  omega

lemma isGridLexLT_asymm {m n : ℕ} {a b : Fin m × Fin n}
    (hab : IsGridLexLT a b) : ¬ IsGridLexLT b a :=
  fun hba ↦ isGridLexLT_irrefl a (isGridLexLT_trans hab hba)

lemma isGridLexLT_trichotomous {m n : ℕ} (a b : Fin m × Fin n) :
    IsGridLexLT a b ∨ a = b ∨ IsGridLexLT b a := by
  rw [isGridLexLT_iff, isGridLexLT_iff, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
  omega

lemma IsGridLexLT.ne {m n : ℕ} {a b : Fin m × Fin n} (hab : IsGridLexLT a b) : a ≠ b :=
  fun heq ↦ isGridLexLT_irrefl a (heq ▸ hab)

private lemma existsUnique_isGridLexLT_pair_eq {m n : ℕ} {s : Finset (Fin m × Fin n)}
    (hs : s.card = 2) :
    ∃! p : {p : (Fin m × Fin n) × (Fin m × Fin n) // IsGridLexLT p.1 p.2},
      s = {p.1.1, p.1.2} := by
  obtain ⟨x, y, hxy, hsxy⟩ := Finset.card_eq_two.mp hs
  have hex : ∃ p : {p : (Fin m × Fin n) × (Fin m × Fin n) // IsGridLexLT p.1 p.2},
      s = {p.1.1, p.1.2} := by
    rcases isGridLexLT_trichotomous x y with hlt | rfl | hgt
    · exact ⟨⟨(x, y), hlt⟩, hsxy⟩
    · exact absurd rfl hxy
    · exact ⟨⟨(y, x), hgt⟩, hsxy.trans (Finset.pair_comm x y)⟩
  obtain ⟨p, hp⟩ := hex
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  have hpair : ({q.1.1, q.1.2} : Finset (Fin m × Fin n)) = {p.1.1, p.1.2} := hq.symm.trans hp
  have hq1 : q.1.1 = p.1.1 ∨ q.1.1 = p.1.2 := by
    have hmem : q.1.1 ∈ ({p.1.1, p.1.2} : Finset (Fin m × Fin n)) := hpair ▸ (by simp)
    simpa using hmem
  have hq2 : q.1.2 = p.1.1 ∨ q.1.2 = p.1.2 := by
    have hmem : q.1.2 ∈ ({p.1.1, p.1.2} : Finset (Fin m × Fin n)) := hpair ▸ (by simp)
    simpa using hmem
  have hp1 : p.1.1 = q.1.1 ∨ p.1.1 = q.1.2 := by
    have hmem : p.1.1 ∈ ({q.1.1, q.1.2} : Finset (Fin m × Fin n)) := hpair.symm ▸ (by simp)
    simpa using hmem
  rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2
  · exact absurd (h1.trans h2.symm) q.2.ne
  · exact Subtype.ext (Prod.ext h1 h2)
  · rcases hp1 with h3 | h3
    · exact absurd (h3.trans h1) p.2.ne
    · exact absurd (h1 ▸ h3 ▸ q.2) (isGridLexLT_asymm p.2)
  · exact absurd (h1.trans h2.symm) q.2.ne

private noncomputable def lexPairOfCardTwo {m n : ℕ} (s : Finset (Fin m × Fin n))
    (hs : s.card = 2) :
    {p : (Fin m × Fin n) × (Fin m × Fin n) // IsGridLexLT p.1 p.2} :=
  Classical.choose (existsUnique_isGridLexLT_pair_eq hs)

private lemma lexPairOfCardTwo_spec {m n : ℕ} (s : Finset (Fin m × Fin n)) (hs : s.card = 2) :
    s = {(lexPairOfCardTwo s hs).1.1, (lexPairOfCardTwo s hs).1.2} :=
  (Classical.choose_spec (existsUnique_isGridLexLT_pair_eq hs)).1

private lemma lexPairOfCardTwo_eq {m n : ℕ} {s : Finset (Fin m × Fin n)} (hs : s.card = 2)
    {p : (Fin m × Fin n) × (Fin m × Fin n)} (hlt : IsGridLexLT p.1 p.2)
    (heq : s = {p.1, p.2}) :
    lexPairOfCardTwo s hs = ⟨p, hlt⟩ :=
  ((Classical.choose_spec (existsUnique_isGridLexLT_pair_eq hs)).2 ⟨p, hlt⟩ heq).symm

/-- Admissibility predicate for a cone-pair configuration $(p_1, p_2, \delta)$ producing a height
function with minimum set $\{p_1, p_2\}$ and exactly two strict local maxima. -/
def IsAdmissibleConePair {m n : ℕ} (p₁ p₂ : Fin m × Fin n) (δ : ℤ) : Prop :=
  p₁ ≠ p₂ ∧ Even (δ - (rectGridDist p₁ p₂ : ℤ)) ∧
    -(rectGridDist p₁ p₂ : ℤ) < δ ∧ δ < (rectGridDist p₁ p₂ : ℤ) ∧
    (strictLocalMaxSet (conePairRaw p₁ p₂ δ)).card = 2

/-- Definitional expansion of `IsAdmissibleConePair`. -/
lemma isAdmissibleConePair_def {m n : ℕ} (p₁ p₂ : Fin m × Fin n) (δ : ℤ) :
    IsAdmissibleConePair p₁ p₂ δ =
      (p₁ ≠ p₂ ∧ Even (δ - (rectGridDist p₁ p₂ : ℤ)) ∧
        -(rectGridDist p₁ p₂ : ℤ) < δ ∧ δ < (rectGridDist p₁ p₂ : ℤ) ∧
        (strictLocalMaxSet (conePairRaw p₁ p₂ δ)).card = 2) := by rfl

/-- Characterization of `IsAdmissibleConePair`. -/
@[simp] lemma isAdmissibleConePair_iff {m n : ℕ} {p₁ p₂ : Fin m × Fin n} {δ : ℤ} :
    IsAdmissibleConePair p₁ p₂ δ ↔
      p₁ ≠ p₂ ∧ Even (δ - (rectGridDist p₁ p₂ : ℤ)) ∧
        -(rectGridDist p₁ p₂ : ℤ) < δ ∧ δ < (rectGridDist p₁ p₂ : ℤ) ∧
        (strictLocalMaxSet (conePairRaw p₁ p₂ δ)).card = 2 := Iff.rfl

private local instance instDecidableEvenInt : DecidablePred (Even : ℤ → Prop) :=
  fun k ↦ decidable_of_iff (2 ∣ k) even_iff_two_dvd.symm

/-- Decidability of `IsAdmissibleConePair`. -/
instance instDecidablePredIsAdmissibleConePair {m n : ℕ} (p₁ p₂ : Fin m × Fin n) :
    DecidablePred (IsAdmissibleConePair p₁ p₂) :=
  fun δ ↦ decidable_of_iff
    (p₁ ≠ p₂ ∧ Even (δ - (rectGridDist p₁ p₂ : ℤ)) ∧
      -(rectGridDist p₁ p₂ : ℤ) < δ ∧ δ < (rectGridDist p₁ p₂ : ℤ) ∧
      (strictLocalMaxSet (conePairRaw p₁ p₂ δ)).card = 2)
    isAdmissibleConePair_iff.symm

/-- Number $N(p_1, p_2)$ of admissible offsets $\delta$ for the pair $(p_1, p_2)$. -/
def admissibleConePairCount {m n : ℕ} (p₁ p₂ : Fin m × Fin n) : ℕ :=
  ((Finset.Ioo (-(rectGridDist p₁ p₂ : ℤ)) (rectGridDist p₁ p₂ : ℤ)).filter
    fun δ ↦ Even (δ - (rectGridDist p₁ p₂ : ℤ)) ∧
      (strictLocalMaxSet (conePairRaw p₁ p₂ δ)).card = 2).card

/-- Definitional expansion of `admissibleConePairCount`. -/
lemma admissibleConePairCount_def {m n : ℕ} (p₁ p₂ : Fin m × Fin n) :
    admissibleConePairCount p₁ p₂ =
      ((Finset.Ioo (-(rectGridDist p₁ p₂ : ℤ)) (rectGridDist p₁ p₂ : ℤ)).filter
        fun δ ↦ Even (δ - (rectGridDist p₁ p₂ : ℤ)) ∧
          (strictLocalMaxSet (conePairRaw p₁ p₂ δ)).card = 2).card := by rfl

/-- Symmetry $N(p_1, p_2) = N(p_2, p_1)$. -/
lemma admissibleConePairCount_comm {m n : ℕ} (p₁ p₂ : Fin m × Fin n) :
    admissibleConePairCount p₁ p₂ = admissibleConePairCount p₂ p₁ := by
  rw [admissibleConePairCount_def, admissibleConePairCount_def]
  refine Finset.card_bij (fun δ _ ↦ -δ) ?_ ?_ ?_
  · intro δ hδ
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hδ ⊢
    rw [rectGridDist_comm p₂ p₁]
    refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
    · obtain ⟨k, hk⟩ := hδ.2.1
      exact ⟨-k - rectGridDist p₁ p₂, by omega⟩
    · have hset : strictLocalMaxSet (conePairRaw p₂ p₁ (-δ)) =
          strictLocalMaxSet (conePairRaw p₁ p₂ δ) := by
        have heq : conePairRaw p₂ p₁ (-δ) = fun v ↦ conePairRaw p₁ p₂ δ v - δ :=
          funext (conePairRaw_swap p₁ p₂ δ)
        rw [heq, strictLocalMaxSet_sub_const]
      rw [hset, hδ.2.2]
  · intro δ₁ _ δ₂ _ heq
    omega
  · intro δ hδ
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hδ
    refine ⟨-δ, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ?_, ?_, ?_⟩, neg_neg δ⟩
    · rw [rectGridDist_comm p₁ p₂]
      omega
    · rw [rectGridDist_comm p₁ p₂]
      obtain ⟨k, hk⟩ := hδ.2.1
      exact ⟨-k - rectGridDist p₂ p₁, by omega⟩
    · have hset : strictLocalMaxSet (conePairRaw p₁ p₂ (-δ)) =
          strictLocalMaxSet (conePairRaw p₂ p₁ δ) := by
        have heq : conePairRaw p₁ p₂ (-δ) = fun v ↦ conePairRaw p₂ p₁ δ v - δ :=
          funext (conePairRaw_swap p₂ p₁ δ)
        rw [heq, strictLocalMaxSet_sub_const]
      rw [hset, hδ.2.2]

private lemma rectGridHeightFn_even_sub_dist {m n : ℕ} (h : RectGridHeightFn m n)
    (p₁ p₂ : Fin m × Fin n) :
    Even ((h p₂ - h p₁) - (rectGridDist p₁ p₂ : ℤ)) := by
  obtain ⟨w, hw⟩ := (reachable_rectGridGraph p₁ p₂).exists_walk_length_eq_dist
  have hpar := (h.isHeight.walk_lipschitz_and_parity w).2
  rwa [hw, rectGridGraph_dist] at hpar

private lemma sub_eq_conePairRaw_of_strictLocalMinSet_eq_pair {m n : ℕ}
    {h : RectGridHeightFn m n} {p₁ p₂ : Fin m × Fin n}
    (hmin : strictLocalMinSet h = {p₁, p₂}) (v : Fin m × Fin n) :
    h v - h p₁ = conePairRaw p₁ p₂ (h p₂ - h p₁) v := by
  rw [eq_min_of_strictLocalMinSet_eq_pair hmin v, conePairRaw_apply]
  omega

private lemma eq_conePairHeightFn_of_strictLocalMinSet_eq_pair {m n : ℕ}
    {h : RectGridHeightFn m n} {p₁ p₂ : Fin m × Fin n}
    (hmin : strictLocalMinSet h = {p₁, p₂})
    (hpar : Even ((h p₂ - h p₁) - (rectGridDist p₁ p₂ : ℤ))) :
    conePairHeightFn p₁ p₂ (h p₂ - h p₁) hpar = h := by
  ext v
  rw [conePairHeightFn_apply_eq_sub_raw]
  have ho : ((⟨0, p₁.1.pos⟩, ⟨0, p₁.2.pos⟩) : Fin m × Fin n) =
      (⟨0, v.1.pos⟩, ⟨0, v.2.pos⟩) := rfl
  rw [← sub_eq_conePairRaw_of_strictLocalMinSet_eq_pair hmin v,
    ← sub_eq_conePairRaw_of_strictLocalMinSet_eq_pair hmin (⟨0, p₁.1.pos⟩, ⟨0, p₁.2.pos⟩),
    ho, h.origin_zero v.1.pos v.2.pos]
  ring

/-- **Cone-Pair Bijection**: height functions with two strict local minima and two strict local
maxima correspond bijectively to admissible triples $((p_1, p_2), \delta)$ with
`IsGridLexLT` $p_1$ $p_2$. -/
noncomputable def twoMinTwoMaxEquivAdmissibleConePair (m n : ℕ) :
    {h : RectGridHeightFn m n //
      (strictLocalMinSet h).card = 2 ∧ (strictLocalMaxSet h).card = 2} ≃
      {x : {p : (Fin m × Fin n) × (Fin m × Fin n) // IsGridLexLT p.1 p.2} × ℤ //
        IsAdmissibleConePair x.1.1.1 x.1.1.2 x.2} where
  toFun h :=
    let p := lexPairOfCardTwo (strictLocalMinSet h.1) h.2.1
    let p₁ := p.1.1
    let p₂ := p.1.2
    let δ := h.1 p₂ - h.1 p₁
    have hmin : strictLocalMinSet h.1 = {p₁, p₂} := lexPairOfCardTwo_spec _ h.2.1
    have hpar : Even (δ - (rectGridDist p₁ p₂ : ℤ)) := rectGridHeightFn_even_sub_dist h.1 p₁ p₂
    have heq : conePairHeightFn p₁ p₂ δ hpar = h.1 :=
      eq_conePairHeightFn_of_strictLocalMinSet_eq_pair hmin hpar
    have hact : -(rectGridDist p₁ p₂ : ℤ) < δ ∧ δ < (rectGridDist p₁ p₂ : ℤ) :=
      (strictLocalMinSet_conePairHeightFn_eq_pair_iff p.2.ne hpar).mp (by rw [heq, hmin])
    have hmax : (strictLocalMaxSet (conePairRaw p₁ p₂ δ)).card = 2 := by
      rw [← strictLocalMaxSet_conePairHeightFn p₁ p₂ δ hpar, heq]
      exact h.2.2
    ⟨(p, δ), isAdmissibleConePair_iff.mpr ⟨p.2.ne, hpar, hact.1, hact.2, hmax⟩⟩
  invFun x :=
    let p₁ := x.1.1.1.1
    let p₂ := x.1.1.1.2
    let δ := x.1.2
    have hpar : Even (δ - (rectGridDist p₁ p₂ : ℤ)) := x.2.2.1
    have hmin : strictLocalMinSet (conePairHeightFn p₁ p₂ δ hpar) = {p₁, p₂} :=
      (strictLocalMinSet_conePairHeightFn_eq_pair_iff x.2.1 hpar).mpr ⟨x.2.2.2.1, x.2.2.2.2.1⟩
    have hmin_card : (strictLocalMinSet (conePairHeightFn p₁ p₂ δ hpar)).card = 2 := by
      rw [hmin, Finset.card_pair x.2.1]
    have hmax_card : (strictLocalMaxSet (conePairHeightFn p₁ p₂ δ hpar)).card = 2 := by
      rw [strictLocalMaxSet_conePairHeightFn]
      exact x.2.2.2.2.2
    ⟨conePairHeightFn p₁ p₂ δ hpar, hmin_card, hmax_card⟩
  left_inv h := by
    apply Subtype.ext
    dsimp only
    exact eq_conePairHeightFn_of_strictLocalMinSet_eq_pair
      (lexPairOfCardTwo_spec (strictLocalMinSet h.1) h.2.1)
      (rectGridHeightFn_even_sub_dist h.1 _ _)
  right_inv x := by
    apply Subtype.ext
    rcases x with ⟨⟨⟨⟨p₁, p₂⟩, hlt⟩, δ⟩, hadm⟩
    dsimp only at hadm ⊢
    have hpar : Even (δ - (rectGridDist p₁ p₂ : ℤ)) := hadm.2.1
    have hmin : strictLocalMinSet (conePairHeightFn p₁ p₂ δ hpar) = {p₁, p₂} :=
      (strictLocalMinSet_conePairHeightFn_eq_pair_iff hadm.1 hpar).mpr
        ⟨hadm.2.2.1, hadm.2.2.2.1⟩
    have hp := lexPairOfCardTwo_eq
      (show (strictLocalMinSet (conePairHeightFn p₁ p₂ δ hpar)).card = 2 by
        rw [hmin, Finset.card_pair hadm.1]) hlt hmin
    have hδ : conePairHeightFn p₁ p₂ δ hpar p₂ - conePairHeightFn p₁ p₂ δ hpar p₁ = δ := by
      rw [conePairHeightFn_apply_eq_sub_raw, conePairHeightFn_apply_eq_sub_raw]
      have ho : ((⟨0, p₂.1.pos⟩, ⟨0, p₂.2.pos⟩) : Fin m × Fin n) =
          (⟨0, p₁.1.pos⟩, ⟨0, p₁.2.pos⟩) := rfl
      rw [ho]
      simp only [conePairRaw_apply, rectGridDist_self, Nat.cast_zero, sub_sub_sub_cancel_right]
      have hlo := hadm.2.2.1
      have hhi := hadm.2.2.2.1
      rw [rectGridDist_comm p₂ p₁]
      omega
    have hpf : (lexPairOfCardTwo (strictLocalMinSet ⇑(conePairHeightFn p₁ p₂ δ hpar))
        (by rw [hmin, Finset.card_pair hadm.1])) = ⟨(p₁, p₂), hlt⟩ := hp
    refine Prod.ext hpf ?_
    rw [hpf]
    exact hδ

/-- **Cone-Pair Counting Formula**: the number of `RectGridHeightFn` $m$ $n$ with two strict local
minima and two strict local maxima equals $\sum_{p_1 <_{\mathrm{lex}} p_2} N(p_1, p_2)$. -/
theorem card_twoMinTwoMax_eq_sum (m n : ℕ) :
    (Finset.univ.filter fun h : RectGridHeightFn m n ↦
      (strictLocalMinSet h).card = 2 ∧ (strictLocalMaxSet h).card = 2).card =
      ∑ p ∈ (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦ IsGridLexLT p.1 p.2),
        admissibleConePairCount p.1 p.2 := by
  let P : Finset ((Fin m × Fin n) × (Fin m × Fin n)) :=
    Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦ IsGridLexLT p.1 p.2
  let S : Finset (Σ _ : {p : (Fin m × Fin n) × (Fin m × Fin n) // IsGridLexLT p.1 p.2}, ℤ) :=
    (Finset.univ : Finset {p : (Fin m × Fin n) × (Fin m × Fin n) // IsGridLexLT p.1 p.2}).sigma
      fun p ↦ (Finset.Ioo (-(rectGridDist p.1.1 p.1.2 : ℤ))
        (rectGridDist p.1.1 p.1.2 : ℤ)).filter
        fun δ ↦ Even (δ - (rectGridDist p.1.1 p.1.2 : ℤ)) ∧
          (strictLocalMaxSet (conePairRaw p.1.1 p.1.2 δ)).card = 2
  have hS : ∀ x : {p : (Fin m × Fin n) × (Fin m × Fin n) // IsGridLexLT p.1 p.2} × ℤ,
      IsAdmissibleConePair x.1.1.1 x.1.1.2 x.2 ↔ ⟨x.1, x.2⟩ ∈ S := by
    rintro ⟨⟨⟨p₁, p₂⟩, hlt⟩, δ⟩
    simp only [S, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_Ioo,
      isAdmissibleConePair_iff]
    exact ⟨fun h ↦ ⟨⟨h.2.2.1, h.2.2.2.1⟩, h.2.1, h.2.2.2.2⟩,
      fun ⟨hIoo, hev, hmax⟩ ↦ ⟨hlt.ne, hev, hIoo.1, hIoo.2, hmax⟩⟩
  let e : {h : RectGridHeightFn m n //
      (strictLocalMinSet h).card = 2 ∧ (strictLocalMaxSet h).card = 2} ≃ S :=
    (twoMinTwoMaxEquivAdmissibleConePair m n).trans
      { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨x.1, x.2⟩, (hS x).mp hx⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨(x.1, x.2), (hS (x.1, x.2)).mpr hx⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have h1 : (Finset.univ.filter fun h : RectGridHeightFn m n ↦
      (strictLocalMinSet h).card = 2 ∧ (strictLocalMaxSet h).card = 2).card =
      Fintype.card {h : RectGridHeightFn m n //
        (strictLocalMinSet h).card = 2 ∧ (strictLocalMaxSet h).card = 2} :=
    (Fintype.card_subtype _).symm
  rw [h1, Fintype.card_congr e, Fintype.card_coe, Finset.card_sigma]
  refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
  · intro p _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, p.2⟩
  · intro a _ b _ heq
    exact Subtype.ext heq
  · intro p hp
    exact ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩
  · intro p _
    rw [admissibleConePairCount_def]

end ConePairBijection

section BoundaryLemma

private lemma isStrictLocalMax_conePairRaw_iso {m n m' n' : ℕ}
    (σ : Fin m × Fin n ≃ Fin m' × Fin n')
    (hdist : ∀ u v : Fin m × Fin n, rectGridDist (σ u) (σ v) = rectGridDist u v)
    (p₁ p₂ : Fin m × Fin n) (δ : ℤ) (v : Fin m × Fin n) :
    IsStrictLocalMax (conePairRaw (σ p₁) (σ p₂) δ) (σ v) ↔
      IsStrictLocalMax (conePairRaw p₁ p₂ δ) v := by
  rw [isStrictLocalMax_iff, isStrictLocalMax_iff]
  constructor
  · intro h u hu
    have hadj : (rectGridGraph m' n').Adj (σ v) (σ u) := by
      rw [rectGridGraph_adj, hdist]
      exact rectGridGraph_adj.mp hu
    have hlt := h (σ u) hadj
    simpa only [conePairRaw_apply, hdist] using hlt
  · intro h u hu
    have hadj : (rectGridGraph m n).Adj v (σ.symm u) := by
      rw [rectGridGraph_adj, ← hdist v (σ.symm u), σ.apply_symm_apply]
      exact rectGridGraph_adj.mp hu
    have hlt := h (σ.symm u) hadj
    have hd1 : rectGridDist (σ p₁) u = rectGridDist p₁ (σ.symm u) := by
      rw [← hdist p₁ (σ.symm u), σ.apply_symm_apply]
    have hd2 : rectGridDist (σ p₂) u = rectGridDist p₂ (σ.symm u) := by
      rw [← hdist p₂ (σ.symm u), σ.apply_symm_apply]
    have hdv1 : rectGridDist (σ p₁) (σ v) = rectGridDist p₁ v := hdist p₁ v
    have hdv2 : rectGridDist (σ p₂) (σ v) = rectGridDist p₂ v := hdist p₂ v
    simpa only [conePairRaw_apply, hd1, hd2, hdv1, hdv2] using hlt

private lemma card_strictLocalMaxSet_conePairRaw_iso {m n m' n' : ℕ}
    (σ : Fin m × Fin n ≃ Fin m' × Fin n')
    (hdist : ∀ u v : Fin m × Fin n, rectGridDist (σ u) (σ v) = rectGridDist u v)
    (p₁ p₂ : Fin m × Fin n) (δ : ℤ) :
    (strictLocalMaxSet (conePairRaw (σ p₁) (σ p₂) δ)).card =
      (strictLocalMaxSet (conePairRaw p₁ p₂ δ)).card := by
  refine Finset.card_bij (fun w _ ↦ σ.symm w) ?_ ?_ ?_
  · intro w hw
    rw [mem_strictLocalMaxSet_iff] at hw ⊢
    rw [← isStrictLocalMax_conePairRaw_iso σ hdist p₁ p₂ δ (σ.symm w), σ.apply_symm_apply]
    exact hw
  · intro a _ b _ heq
    exact σ.symm.injective heq
  · intro v hv
    rw [mem_strictLocalMaxSet_iff] at hv
    refine ⟨σ v, mem_strictLocalMaxSet_iff.mpr
      ((isStrictLocalMax_conePairRaw_iso σ hdist p₁ p₂ δ v).mpr hv), σ.symm_apply_apply v⟩

private def reflectRowEquiv (m n : ℕ) : Fin m × Fin n ≃ Fin m × Fin n where
  toFun v := (Fin.rev v.1, v.2)
  invFun v := (Fin.rev v.1, v.2)
  left_inv v := by simp
  right_inv v := by simp

private lemma rectGridDist_reflectRowEquiv {m n : ℕ} (u v : Fin m × Fin n) :
    rectGridDist (reflectRowEquiv m n u) (reflectRowEquiv m n v) = rectGridDist u v := by
  simp only [reflectRowEquiv, Equiv.coe_fn_mk, rectGridDist_def, Fin.val_rev]
  have hu := u.1.isLt
  have hv := v.1.isLt
  omega

private lemma isInteriorCell_reflectRowEquiv {m n : ℕ} {v : Fin m × Fin n} :
    IsInteriorCell (reflectRowEquiv m n v) ↔ IsInteriorCell v := by
  simp only [reflectRowEquiv, Equiv.coe_fn_mk, isInteriorCell_iff, Fin.val_rev]
  have hv := v.1.isLt
  omega

private def reflectColEquiv (m n : ℕ) : Fin m × Fin n ≃ Fin m × Fin n where
  toFun v := (v.1, Fin.rev v.2)
  invFun v := (v.1, Fin.rev v.2)
  left_inv v := by simp
  right_inv v := by simp

private lemma rectGridDist_reflectColEquiv {m n : ℕ} (u v : Fin m × Fin n) :
    rectGridDist (reflectColEquiv m n u) (reflectColEquiv m n v) = rectGridDist u v := by
  simp only [reflectColEquiv, Equiv.coe_fn_mk, rectGridDist_def, Fin.val_rev]
  have hu := u.2.isLt
  have hv := v.2.isLt
  omega

private lemma isInteriorCell_reflectColEquiv {m n : ℕ} {v : Fin m × Fin n} :
    IsInteriorCell (reflectColEquiv m n v) ↔ IsInteriorCell v := by
  simp only [reflectColEquiv, Equiv.coe_fn_mk, isInteriorCell_iff, Fin.val_rev]
  have hv := v.2.isLt
  omega

private lemma isInteriorCell_swap {m n : ℕ} {v : Fin m × Fin n} :
    IsInteriorCell v.swap ↔ IsInteriorCell v := by
  simp only [isInteriorCell_iff, Prod.fst_swap, Prod.snd_swap]
  tauto

/-- If both apexes $p_1, p_2$ are interior cells, every corner cell is a strict local maximum of
`conePairRaw` $p_1$ $p_2$ $\delta$, yielding at least $4$ strict local maxima. -/
theorem cornerCells_subset_strictLocalMaxSet_of_interior {m n : ℕ} {p₁ p₂ : Fin m × Fin n}
    (hp₁ : IsInteriorCell p₁) (hp₂ : IsInteriorCell p₂) (δ : ℤ) :
    cornerCells m n ⊆ strictLocalMaxSet (conePairRaw p₁ p₂ δ) ∧
      4 ≤ (strictLocalMaxSet (conePairRaw p₁ p₂ δ)).card := by
  have hp₁' := isInteriorCell_iff.mp hp₁
  have hp₂' := isInteriorCell_iff.mp hp₂
  have hsub : cornerCells m n ⊆ strictLocalMaxSet (conePairRaw p₁ p₂ δ) := by
    intro c hc
    rw [mem_cornerCells_iff] at hc
    rw [mem_strictLocalMaxSet_iff]
    have hca := isCornerCell_iff.mp hc
    refine isStrictLocalMax_conePairRaw_of_corner_ne hc ?_ ?_ ?_ ?_ δ <;>
      intro heq <;> have hval := congrArg Fin.val heq <;> omega
  have hm2 : 2 ≤ m := by omega
  have hn2 : 2 ≤ n := by omega
  refine ⟨hsub, ?_⟩
  calc 4 = (cornerCells m n).card := (card_cornerCells hm2 hn2).symm
    _ ≤ (strictLocalMaxSet (conePairRaw p₁ p₂ δ)).card := Finset.card_le_card hsub

private lemma exists_strictLocalMax_lastCol_topCorner {m n : ℕ} {p₁ p₂ : Fin m × Fin n}
    (hp₁ : IsInteriorCell p₁) (hp₂0 : p₂.1.1 = 0 ∧ p₂.2.1 = 0) {δ : ℤ}
    (hpar : Even (δ - (rectGridDist p₁ p₂ : ℤ)))
    (hlo : -(rectGridDist p₁ p₂ : ℤ) < δ) :
    ∃ i₀ : Fin m, i₀.1 < p₁.1.1 ∧
      IsStrictLocalMax (conePairRaw p₁ p₂ δ) (i₀, ⟨n - 1, by
        have := isInteriorCell_iff.mp hp₁; omega⟩) := by
  have hp₁' := isInteriorCell_iff.mp hp₁
  have hm3 : 3 ≤ m := by omega
  have hn3 : 3 ≤ n := by omega
  let h := conePairRaw p₁ p₂ δ
  have hh : IsHeightFn (rectGridGraph m n) h := isHeightFn_conePairRaw p₁ p₂ δ hpar
  have hcol_left : ∀ i : Fin m,
      h (i, ⟨n - 2, by omega⟩) < h (i, ⟨n - 1, by omega⟩) := fun i ↦ by
    simp only [h, conePairRaw_apply, rectGridDist_def]
    have hp₂1 : (p₂.1 : ℤ) = 0 := by exact_mod_cast hp₂0.1
    have hp₂2 : (p₂.2 : ℤ) = 0 := by exact_mod_cast hp₂0.2
    rw [hp₂1, hp₂2]
    omega
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.1 ≤ p₁.1.1
  have hS_ne : S.Nonempty := ⟨p₁.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  obtain ⟨i₀, hi₀S, hi₀max⟩ := Finset.exists_max_image S (fun i ↦ h (i, ⟨n - 1, by omega⟩)) hS_ne
  have hi₀_le : i₀.1 ≤ p₁.1.1 := (Finset.mem_filter.mp hi₀S).2
  have hi₀_lt : i₀.1 < p₁.1.1 := by
    by_contra hge
    have hi₀_eq : i₀ = p₁.1 := Fin.ext (by omega)
    let iPred : Fin m := ⟨p₁.1.1 - 1, by omega⟩
    have hiPredS : iPred ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [iPred]; omega⟩
    have hle := hi₀max iPred hiPredS
    rw [hi₀_eq] at hle
    obtain ⟨k, hk⟩ := hpar
    have hD : (rectGridDist p₁ p₂ : ℤ) = (p₁.1.1 : ℤ) + p₁.2.1 := by
      rw [rectGridDist_def]
      omega
    have hv1 : h (p₁.1, ⟨n - 1, by omega⟩) = (n - 1 : ℤ) - p₁.2.1 := by
      simp only [h, conePairRaw_apply, rectGridDist_def]
      have hp₂1 : (p₂.1 : ℤ) = 0 := by exact_mod_cast hp₂0.1
      have hp₂2 : (p₂.2 : ℤ) = 0 := by exact_mod_cast hp₂0.2
      rw [hp₂1, hp₂2]
      omega
    have hv2 : h (iPred, ⟨n - 1, by omega⟩) = (n - 1 : ℤ) - p₁.2.1 + 1 := by
      simp only [h, conePairRaw_apply, rectGridDist_def, iPred]
      have hp₂1 : (p₂.1 : ℤ) = 0 := by exact_mod_cast hp₂0.1
      have hp₂2 : (p₂.2 : ℤ) = 0 := by exact_mod_cast hp₂0.2
      rw [hp₂1, hp₂2]
      omega
    omega
  refine ⟨i₀, hi₀_lt, ?_⟩
  let vCol : Fin m × Fin n := (i₀, ⟨n - 1, by omega⟩)
  change IsStrictLocalMax h vCol
  rw [isStrictLocalMax_iff]
  intro u hadj
  rw [rectGridGraph_adj_iff] at hadj
  rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
  · have hu2 : u.2.1 = n := by dsimp only [vCol] at h2; omega
    exact absurd u.2.isLt (by omega)
  · have hu_eq : u = (i₀, ⟨n - 2, by omega⟩) :=
      Prod.ext h1.symm (Fin.ext (by dsimp only [vCol] at h2; change (u.2 : ℕ) = n - 2; omega))
    rw [hu_eq]
    exact hcol_left i₀
  · let iDown : Fin m := ⟨i₀.1 + 1, by omega⟩
    have hu_eq : u = (iDown, ⟨n - 1, by omega⟩) :=
      Prod.ext (Fin.ext (by dsimp only [vCol, iDown] at h1; change (u.1 : ℕ) = i₀.1 + 1; omega))
        h2.symm
    have hiDownS : iDown ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [iDown]; omega⟩
    have hle := hi₀max iDown hiDownS
    have hadj' : (rectGridGraph m n).Adj vCol (iDown, ⟨n - 1, by omega⟩) :=
      rectGridGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inl (by change i₀.1 + 1 = i₀.1 + 1; rfl)⟩)
    have hstep := isHeightFn_iff.mp hh hadj'
    rw [hu_eq]
    dsimp only [vCol] at hstep ⊢
    omega
  · dsimp only [vCol] at h1
    let iUp : Fin m := ⟨i₀.1 - 1, by omega⟩
    have hu_eq : u = (iUp, ⟨n - 1, by omega⟩) :=
      Prod.ext (Fin.ext (by change (u.1 : ℕ) = i₀.1 - 1; omega)) h2.symm
    have hiUpS : iUp ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [iUp]; omega⟩
    have hle := hi₀max iUp hiUpS
    have hadj' : (rectGridGraph m n).Adj vCol (iUp, ⟨n - 1, by omega⟩) :=
      rectGridGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inr (by change (i₀.1 - 1) + 1 = i₀.1; omega)⟩)
    have hstep := isHeightFn_iff.mp hh hadj'
    rw [hu_eq]
    dsimp only [vCol] at hstep ⊢
    omega

private lemma three_le_card_strictLocalMaxSet_topCorner {m n : ℕ} {p₁ p₂ : Fin m × Fin n}
    (hp₁ : IsInteriorCell p₁) (hp₂0 : p₂.1.1 = 0 ∧ p₂.2.1 = 0) {δ : ℤ}
    (hpar : Even (δ - (rectGridDist p₁ p₂ : ℤ)))
    (hlo : -(rectGridDist p₁ p₂ : ℤ) < δ) :
    3 ≤ (strictLocalMaxSet (conePairRaw p₁ p₂ δ)).card := by
  have hp₁' := isInteriorCell_iff.mp hp₁
  have hm3 : 3 ≤ m := by omega
  have hn3 : 3 ≤ n := by omega
  let h := conePairRaw p₁ p₂ δ
  let c₁₁ : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)
  have hc₁₁_corner : IsCornerCell c₁₁ := isCornerCell_iff.mpr ⟨Or.inr rfl, Or.inr rfl⟩
  have hc₁₁_max : IsStrictLocalMax h c₁₁ := by
    refine isStrictLocalMax_conePairRaw_of_corner_ne hc₁₁_corner ?_ ?_ ?_ ?_ δ <;>
      intro heq <;> have hval := congrArg Fin.val heq <;> dsimp only [c₁₁] at hval <;> omega
  obtain ⟨i₀, hi₀_lt, hvCol_max⟩ := exists_strictLocalMax_lastCol_topCorner hp₁ hp₂0 hpar hlo
  let vCol : Fin m × Fin n := (i₀, ⟨n - 1, by omega⟩)
  have hpar_sw : Even (δ - (rectGridDist p₁.swap p₂.swap : ℤ)) := by
    simpa [rectGridDist_swap] using hpar
  have hlo_sw : -(rectGridDist p₁.swap p₂.swap : ℤ) < δ := by
    simpa [rectGridDist_swap] using hlo
  obtain ⟨j₀, hj₀_lt, hvRow_sw⟩ := exists_strictLocalMax_lastCol_topCorner
    (isInteriorCell_swap.mpr hp₁) ⟨hp₂0.2, hp₂0.1⟩ hpar_sw hlo_sw
  let vRow : Fin m × Fin n := (⟨m - 1, by omega⟩, j₀)
  have hvRow_max : IsStrictLocalMax h vRow := by
    have heq : ((j₀, ⟨m - 1, by omega⟩) : Fin n × Fin m) =
        Equiv.prodComm (Fin m) (Fin n) vRow := rfl
    rw [heq] at hvRow_sw
    exact (isStrictLocalMax_conePairRaw_iso (Equiv.prodComm (Fin m) (Fin n))
      (fun u v ↦ rectGridDist_swap u v) p₁ p₂ δ vRow).mp hvRow_sw
  have hne1 : c₁₁ ≠ vCol := by
    intro heq
    have := congrArg (fun v : Fin m × Fin n ↦ v.1.1) heq
    dsimp only [c₁₁, vCol] at this
    omega
  have hne2 : c₁₁ ≠ vRow := by
    intro heq
    have := congrArg (fun v : Fin m × Fin n ↦ v.2.1) heq
    dsimp only [c₁₁, vRow] at this
    omega
  have hne3 : vCol ≠ vRow := by
    intro heq
    have := congrArg (fun v : Fin m × Fin n ↦ v.1.1) heq
    dsimp only [vCol, vRow] at this
    omega
  have hsub : ({c₁₁, vCol, vRow} : Finset (Fin m × Fin n)) ⊆ strictLocalMaxSet h := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rw [mem_strictLocalMaxSet_iff]
    rcases hv with rfl | rfl | rfl <;> assumption
  have hcard3 : ({c₁₁, vCol, vRow} : Finset (Fin m × Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]
  exact hcard3 ▸ Finset.card_le_card hsub

private lemma three_le_card_strictLocalMaxSet_topEdge {m n : ℕ} {p₁ p₂ : Fin m × Fin n}
    (hp₁ : IsInteriorCell p₁) (hp₂ : p₂.1.1 = 0 ∧ 0 < p₂.2.1 ∧ p₂.2.1 + 1 < n) {δ : ℤ}
    (hpar : Even (δ - (rectGridDist p₁ p₂ : ℤ)))
    (hlo : -(rectGridDist p₁ p₂ : ℤ) < δ) :
    3 ≤ (strictLocalMaxSet (conePairRaw p₁ p₂ δ)).card := by
  have hp₁' := isInteriorCell_iff.mp hp₁
  have hm3 : 3 ≤ m := by omega
  have hn3 : 3 ≤ n := by omega
  let h := conePairRaw p₁ p₂ δ
  let c₁₀ : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨0, by omega⟩)
  let c₁₁ : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)
  have hc₁₀_corner : IsCornerCell c₁₀ := isCornerCell_iff.mpr ⟨Or.inr rfl, Or.inl rfl⟩
  have hc₁₁_corner : IsCornerCell c₁₁ := isCornerCell_iff.mpr ⟨Or.inr rfl, Or.inr rfl⟩
  have hc₁₀_max : IsStrictLocalMax h c₁₀ := by
    refine isStrictLocalMax_conePairRaw_of_corner_ne hc₁₀_corner ?_ ?_ ?_ ?_ δ <;>
      intro heq <;> have hval := congrArg Fin.val heq <;> dsimp only [c₁₀] at hval <;> omega
  have hc₁₁_max : IsStrictLocalMax h c₁₁ := by
    refine isStrictLocalMax_conePairRaw_of_corner_ne hc₁₁_corner ?_ ?_ ?_ ?_ δ <;>
      intro heq <;> have hval := congrArg Fin.val heq <;> dsimp only [c₁₁] at hval <;> omega
  have hne_c : c₁₀ ≠ c₁₁ := by
    intro heq
    have := congrArg (fun v : Fin m × Fin n ↦ v.2.1) heq
    dsimp only [c₁₀, c₁₁] at this
    omega
  by_contra hlt3
  have hle2 : (strictLocalMaxSet h).card ≤ 2 := by
    dsimp only [h]
    omega
  let g := conePairHeightFn p₁ p₂ δ hpar
  have hsub : ({c₁₀, c₁₁} : Finset (Fin m × Fin n)) ⊆ strictLocalMaxSet g := by
    intro v hv
    rw [strictLocalMaxSet_conePairHeightFn, mem_strictLocalMaxSet_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have hcard_g : (strictLocalMaxSet g).card ≤ ({c₁₀, c₁₁} : Finset (Fin m × Fin n)).card := by
    rw [strictLocalMaxSet_conePairHeightFn, Finset.card_pair hne_c]
    exact hle2
  have hmax_eq : strictLocalMaxSet g = {c₁₀, c₁₁} :=
    (Finset.eq_of_subset_of_card_le hsub hcard_g).symm
  have hp_ne : p₁ ≠ p₂ := by
    intro heq
    rw [heq] at hp₁'
    omega
  have hp₁_min : IsStrictLocalMin g p₁ := by
    rw [isStrictLocalMin_conePairHeightFn_iff, isStrictLocalMin_conePairRaw_iff hp_ne hpar]
    exact Or.inl ⟨rfl, hlo⟩
  let u : Fin m × Fin n := (⟨p₁.1.1 - 1, by omega⟩, p₁.2)
  have hadj : (rectGridGraph m n).Adj p₁ u :=
    rectGridGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inr (by dsimp only [u]; omega)⟩)
  have hlt_gu := isStrictLocalMin_iff.mp hp₁_min u hadj
  have hgp1 := eq_max_of_strictLocalMaxSet_eq_pair hmax_eq p₁
  have hgu := eq_max_of_strictLocalMaxSet_eq_pair hmax_eq u
  have hd0 : rectGridDist c₁₀ u = rectGridDist c₁₀ p₁ + 1 := by
    rw [rectGridDist_def, rectGridDist_def]
    dsimp only [c₁₀, u]
    omega
  have hd1 : rectGridDist c₁₁ u = rectGridDist c₁₁ p₁ + 1 := by
    rw [rectGridDist_def, rectGridDist_def]
    dsimp only [c₁₁, u]
    omega
  omega

private lemma three_le_card_strictLocalMaxSet_topRow {m n : ℕ} {p₁ p₂ : Fin m × Fin n}
    (hp₁ : IsInteriorCell p₁) (hp₂ : p₂.1.1 = 0) {δ : ℤ}
    (hpar : Even (δ - (rectGridDist p₁ p₂ : ℤ)))
    (hlo : -(rectGridDist p₁ p₂ : ℤ) < δ) :
    3 ≤ (strictLocalMaxSet (conePairRaw p₁ p₂ δ)).card := by
  have hp₁' := isInteriorCell_iff.mp hp₁
  have hn2 : 2 ≤ n := by omega
  by_cases hc0 : p₂.2.1 = 0
  · exact three_le_card_strictLocalMaxSet_topCorner hp₁ ⟨hp₂, hc0⟩ hpar hlo
  · by_cases hcn : p₂.2.1 = n - 1
    · rw [← card_strictLocalMaxSet_conePairRaw_iso (reflectColEquiv m n)
        rectGridDist_reflectColEquiv p₁ p₂ δ]
      have hpar' : Even (δ - (rectGridDist (reflectColEquiv m n p₁)
          (reflectColEquiv m n p₂) : ℤ)) := by
        simpa [rectGridDist_reflectColEquiv] using hpar
      have hlo' : -(rectGridDist (reflectColEquiv m n p₁) (reflectColEquiv m n p₂) : ℤ) < δ := by
        simpa [rectGridDist_reflectColEquiv] using hlo
      have hp₂_0 : (reflectColEquiv m n p₂).1.1 = 0 := hp₂
      have hp₂_c : (reflectColEquiv m n p₂).2.1 = 0 := by
        simp only [reflectColEquiv, Equiv.coe_fn_mk, Fin.val_rev]
        omega
      exact three_le_card_strictLocalMaxSet_topCorner (isInteriorCell_reflectColEquiv.mpr hp₁)
        ⟨hp₂_0, hp₂_c⟩ hpar' hlo'
    · have hp₂2 := p₂.2.isLt
      exact three_le_card_strictLocalMaxSet_topEdge hp₁ ⟨hp₂, by omega, by omega⟩ hpar hlo

/-- If one apex is interior and the other lies on the grid boundary (with the interior apex
active), `conePairRaw` $p_1$ $p_2$ $\delta$ has at least $3$ strict local maxima. -/
theorem three_le_card_strictLocalMaxSet_of_interior_boundary {m n : ℕ} {p₁ p₂ : Fin m × Fin n}
    (hp₁ : IsInteriorCell p₁) (hp₂ : IsBoundaryCell p₂) {δ : ℤ}
    (hpar : Even (δ - (rectGridDist p₁ p₂ : ℤ)))
    (hlo : -(rectGridDist p₁ p₂ : ℤ) < δ) :
    3 ≤ (strictLocalMaxSet (conePairRaw p₁ p₂ δ)).card := by
  rw [isBoundaryCell_iff] at hp₂
  rcases hp₂ with h0 | hm | hc0 | hcn
  · exact three_le_card_strictLocalMaxSet_topRow hp₁ h0 hpar hlo
  · rw [← card_strictLocalMaxSet_conePairRaw_iso (reflectRowEquiv m n)
      rectGridDist_reflectRowEquiv p₁ p₂ δ]
    have hpar' : Even (δ - (rectGridDist (reflectRowEquiv m n p₁)
        (reflectRowEquiv m n p₂) : ℤ)) := by
      simpa [rectGridDist_reflectRowEquiv] using hpar
    have hlo' : -(rectGridDist (reflectRowEquiv m n p₁) (reflectRowEquiv m n p₂) : ℤ) < δ := by
      simpa [rectGridDist_reflectRowEquiv] using hlo
    refine three_le_card_strictLocalMaxSet_topRow (isInteriorCell_reflectRowEquiv.mpr hp₁) ?_
      hpar' hlo'
    simp only [reflectRowEquiv, Equiv.coe_fn_mk, Fin.val_rev]
    have := p₂.1.isLt
    omega
  · rw [← card_strictLocalMaxSet_conePairRaw_iso (Equiv.prodComm (Fin m) (Fin n))
      (fun u v ↦ rectGridDist_swap u v) p₁ p₂ δ]
    have hpar' : Even (δ - (rectGridDist p₁.swap p₂.swap : ℤ)) := by
      simpa [rectGridDist_swap] using hpar
    have hlo' : -(rectGridDist p₁.swap p₂.swap : ℤ) < δ := by
      simpa [rectGridDist_swap] using hlo
    exact three_le_card_strictLocalMaxSet_topRow (isInteriorCell_swap.mpr hp₁) hc0 hpar' hlo'
  · rw [← card_strictLocalMaxSet_conePairRaw_iso (Equiv.prodComm (Fin m) (Fin n))
      (fun u v ↦ rectGridDist_swap u v) p₁ p₂ δ]
    simp only [Equiv.prodComm_apply]
    rw [← card_strictLocalMaxSet_conePairRaw_iso (reflectRowEquiv n m)
      rectGridDist_reflectRowEquiv p₁.swap p₂.swap δ]
    have hpar' : Even (δ - (rectGridDist (reflectRowEquiv n m p₁.swap)
        (reflectRowEquiv n m p₂.swap) : ℤ)) := by
      simpa [rectGridDist_reflectRowEquiv, rectGridDist_swap] using hpar
    have hlo' : -(rectGridDist (reflectRowEquiv n m p₁.swap)
        (reflectRowEquiv n m p₂.swap) : ℤ) < δ := by
      simpa [rectGridDist_reflectRowEquiv, rectGridDist_swap] using hlo
    refine three_le_card_strictLocalMaxSet_topRow
      (isInteriorCell_reflectRowEquiv.mpr (isInteriorCell_swap.mpr hp₁)) ?_ hpar' hlo'
    simp only [reflectRowEquiv, Equiv.coe_fn_mk, Fin.val_rev, Prod.fst_swap]
    have := p₂.2.isLt
    omega

/-- **Boundary Lemma (cone-pair obstruction)**: if either apex $p_1$ or $p_2$ is an interior
cell (with both apexes active), then `conePairRaw` $p_1$ $p_2$ $\delta$ has at least $3$ strict
local maxima. -/
theorem three_le_card_strictLocalMaxSet_of_interior {m n : ℕ} {p₁ p₂ : Fin m × Fin n}
    (hint : IsInteriorCell p₁ ∨ IsInteriorCell p₂) {δ : ℤ}
    (hpar : Even (δ - (rectGridDist p₁ p₂ : ℤ)))
    (hlo : -(rectGridDist p₁ p₂ : ℤ) < δ) (hhi : δ < (rectGridDist p₁ p₂ : ℤ)) :
    3 ≤ (strictLocalMaxSet (conePairRaw p₁ p₂ δ)).card := by
  rcases hint with hp₁ | hp₂
  · by_cases hp₂ : IsInteriorCell p₂
    · exact le_trans (by decide : 3 ≤ 4)
        (cornerCells_subset_strictLocalMaxSet_of_interior hp₁ hp₂ δ).2
    · rw [isInteriorCell_iff_not_isBoundaryCell, not_not] at hp₂
      exact three_le_card_strictLocalMaxSet_of_interior_boundary hp₁ hp₂ hpar hlo
  · by_cases hp₁ : IsInteriorCell p₁
    · exact le_trans (by decide : 3 ≤ 4)
        (cornerCells_subset_strictLocalMaxSet_of_interior hp₁ hp₂ δ).2
    · rw [isInteriorCell_iff_not_isBoundaryCell, not_not] at hp₁
      have hpar' : Even (-δ - (rectGridDist p₂ p₁ : ℤ)) := by
        obtain ⟨k, hk⟩ := hpar
        rw [rectGridDist_comm p₂ p₁]
        exact ⟨-k - rectGridDist p₁ p₂, by omega⟩
      have hlo' : -(rectGridDist p₂ p₁ : ℤ) < -δ := by rw [rectGridDist_comm]; omega
      have h3 := three_le_card_strictLocalMaxSet_of_interior_boundary hp₂ hp₁ hpar' hlo'
      have hset : strictLocalMaxSet (conePairRaw p₂ p₁ (-δ)) =
          strictLocalMaxSet (conePairRaw p₁ p₂ δ) := by
        have heq : conePairRaw p₂ p₁ (-δ) = fun v ↦ conePairRaw p₁ p₂ δ v - δ :=
          funext (conePairRaw_swap p₁ p₂ δ)
        rw [heq, strictLocalMaxSet_sub_const]
      rwa [hset] at h3

/-- **Boundary Lemma (zero contribution)**: if $p_1$ or $p_2$ is an interior cell, then
$N(p_1, p_2) = 0$. -/
theorem admissibleConePairCount_eq_zero_of_interior {m n : ℕ} {p₁ p₂ : Fin m × Fin n}
    (hint : IsInteriorCell p₁ ∨ IsInteriorCell p₂) :
    admissibleConePairCount p₁ p₂ = 0 := by
  rw [admissibleConePairCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro δ hδ ⟨hpar, hmax⟩
  rw [Finset.mem_Ioo] at hδ
  have h3 := three_le_card_strictLocalMaxSet_of_interior hint hpar hδ.1 hδ.2
  omega

/-- **Boundary Lemma (extrema confinement)**: every grid height function with two strict local
minima and two strict local maxima has all four strict local extrema on the boundary of the grid.
-/
theorem strictLocalExtremaSet_subset_boundaryCells_of_twoTwo {m n : ℕ} {h : RectGridHeightFn m n}
    (hmin : (strictLocalMinSet h).card = 2) (hmax : (strictLocalMaxSet h).card = 2) :
    strictLocalExtremaSet h ⊆ boundaryCells m n := by
  have hmin_sub : ∀ f : RectGridHeightFn m n,
      (strictLocalMinSet f).card = 2 → (strictLocalMaxSet f).card = 2 →
      strictLocalMinSet f ⊆ boundaryCells m n := fun f hfmin hfmax v hv ↦ by
    rw [mem_boundaryCells_iff, ← not_not (a := IsBoundaryCell v),
      ← isInteriorCell_iff_not_isBoundaryCell]
    intro hv_int
    let x := twoMinTwoMaxEquivAdmissibleConePair m n ⟨f, hfmin, hfmax⟩
    have hx_adm : IsAdmissibleConePair x.1.1.1.1 x.1.1.1.2 x.1.2 := x.2
    have hmem : v ∈ ({x.1.1.1.1, x.1.1.1.2} : Finset (Fin m × Fin n)) := by
      have hs := lexPairOfCardTwo_spec (strictLocalMinSet f) hfmin
      exact hs ▸ hv
    have hint : IsInteriorCell x.1.1.1.1 ∨ IsInteriorCell x.1.1.1.2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> [exact Or.inl hv_int; exact Or.inr hv_int]
    have h3 := three_le_card_strictLocalMaxSet_of_interior hint
      hx_adm.2.1 hx_adm.2.2.1 hx_adm.2.2.2.1
    have h2 : (strictLocalMaxSet (conePairRaw x.1.1.1.1 x.1.1.1.2 x.1.2)).card = 2 :=
      hx_adm.2.2.2.2
    omega
  rw [strictLocalExtremaSet_eq_union]
  refine Finset.union_subset ?_ (hmin_sub h hmin hmax)
  have hneg : strictLocalMaxSet h = strictLocalMinSet (-h) := (strictLocalMinSet_neg h).symm
  rw [hneg]
  exact hmin_sub (-h) (by simpa using hmax) (by simpa using hmin)

end BoundaryLemma

end Papers.arxiv_2606_22614
