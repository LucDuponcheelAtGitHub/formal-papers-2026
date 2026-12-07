module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James L. Borg, Irene Sciriha, Zoia Sherman,
   "A Note on the Laplacian Eigenvectors of Threshold Graphs", arXiv:2605.03645,
   https://arxiv.org/abs/2605.03645. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03645.CreativeSequences

import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Connected Antiregular Threshold Graphs

Formalization of connected antiregular threshold graphs $C(2, 1, \dots, 1)$ and their binary
creative sequences, distinct vertex degrees, and monotonic degree sequences from Borg, Sciriha,
and Sherman (`arXiv:2605.03645v2`).

## Main declarations

* `Papers.arxiv_2605_03645.antiregularCCS`,
  `Papers.arxiv_2605_03645.antiregularCCS_sizes`,
  `Papers.arxiv_2605_03645.antiregularCCS_order`
* `Papers.arxiv_2605_03645.antiregularGraph`,
  `Papers.arxiv_2605_03645.antiregularBCS`,
  `Papers.arxiv_2605_03645.isBinaryCreativeSeq_antiregularBCS`,
  `Papers.arxiv_2605_03645.antiregularGraphIsoSeq`
* `Papers.arxiv_2605_03645.connected_antiregularGraph`,
  `Papers.arxiv_2605_03645.isThresholdGraph_antiregularGraph`,
  `Papers.arxiv_2605_03645.card_antiregularGraph`,
  `Papers.arxiv_2605_03645.card_range_degree_antiregularGraph`
* `Papers.arxiv_2605_03645.antiregularEvenDegreeList`,
  `Papers.arxiv_2605_03645.antiregularGraph_even_degrees_multiset`,
  `Papers.arxiv_2605_03645.antiregularGraph_even_sorted_degrees`

## Source correspondence

* Section 2.1, Definition 2.3 (`SpectralTechnqsNSGVertxLab.tex`, lines 170–177):
  `antiregularCCS`, `antiregularGraph`, `antiregularBCS`, `antiregularGraphIsoSeq`,
  `connected_antiregularGraph`, `isThresholdGraph_antiregularGraph`,
  `card_range_degree_antiregularGraph`
* Section 3, even-order degree sequence (`SpectralTechnqsNSGVertxLab.tex`, line 350):
  `antiregularEvenDegreeList`, `antiregularGraph_even_degrees_multiset`,
  `antiregularGraph_even_sorted_degrees`
-/

public section

namespace Papers.arxiv_2605_03645

open SimpleGraph

/-! ### Connected Antiregular Graphs `C(2, 1, ..., 1)` -/

section AntiregularGraph

/-- Compact creative sequence `C(2, 1, ..., 1)` of length `r` (`0 < r`). -/
@[expose, nolint defsWithUnderscore]
def antiregularCCS (r : ℕ) (hr : 0 < r) : CompactCreativeSeq r where
  sizes := fun i ↦ if i.val = 0 then 2 else 1
  pos_r := hr
  two_le_head := by simp
  pos_sizes := fun i ↦ by split_ifs <;> omega

/-- Cell sizes of `antiregularCCS r hr`. -/
@[simp, grind =]
theorem antiregularCCS_sizes (r : ℕ) (hr : 0 < r) (i : Fin r) :
    (antiregularCCS r hr).sizes i = if i.val = 0 then 2 else 1 := rfl

/-- The compact creative sequence `antiregularCCS r hr` has order `r + 1`. -/
theorem antiregularCCS_order (r : ℕ) (hr : 0 < r) :
    (antiregularCCS r hr).order = r + 1 := by
  rw [CompactCreativeSeq.order_def]
  have hterm : ∀ i : Fin r, (antiregularCCS r hr).sizes i =
      1 + if i = ⟨0, hr⟩ then 1 else 0 := fun i ↦ by
    simp only [antiregularCCS_sizes, Fin.ext_iff]; split_ifs <;> omega
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Finset.sum_ite_eq']
  simp

/-- Connected antiregular graph on `n` vertices (`2 ≤ n`), realized by `C(2, 1, ..., 1)` with
`n - 1` cells. -/
@[expose, nolint defsWithUnderscore]
def antiregularGraph (n : ℕ) (hn : 2 ≤ n) :
    SimpleGraph (Σ i : Fin (n - 1), Fin ((antiregularCCS (n - 1) (by omega)).sizes i)) :=
  (antiregularCCS (n - 1) (by omega)).toGraph

/-- Decidable adjacency instance for `antiregularGraph`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelAntiregularGraphAdj (n : ℕ) (hn : 2 ≤ n) :
    DecidableRel (antiregularGraph n hn).Adj :=
  CompactCreativeSeq.instDecidableRelToGraphAdj (antiregularCCS (n - 1) (by omega))

/-- Definitional expansion of `antiregularGraph`. -/
lemma antiregularGraph_def (n : ℕ) (hn : 2 ≤ n) :
    antiregularGraph n hn = (antiregularCCS (n - 1) (by omega)).toGraph := rfl

/-- Adjacency characterization of `antiregularGraph`. -/
@[simp, grind =]
theorem antiregularGraph_adj (n : ℕ) (hn : 2 ≤ n)
    {u v : Σ i : Fin (n - 1), Fin ((antiregularCCS (n - 1) (by omega)).sizes i)} :
    (antiregularGraph n hn).Adj u v ↔
      u ≠ v ∧ SimpleGraph.thresholdBagType (decide (Odd (n - 1))) (max u.1 v.1).val = true := by
  rw [antiregularGraph_def, CompactCreativeSeq.toGraph_adj]

/-- Binary creative sequence of length `n` corresponding to the connected antiregular graph on `n`
vertices. -/
@[expose, nolint defsWithUnderscore]
def antiregularBCS (n : ℕ) : Fin n → Bool :=
  fun i ↦ decide (Even (n - 1 - max i.val 1))

/-- Definitional expansion of `antiregularBCS`. -/
lemma antiregularBCS_def (n : ℕ) :
    antiregularBCS n = fun i ↦ decide (Even (n - 1 - max i.val 1)) := rfl

/-- Pointwise evaluation of `antiregularBCS`. -/
@[simp, grind =]
theorem antiregularBCS_apply (n : ℕ) (i : Fin n) :
    antiregularBCS n i = decide (Even (n - 1 - max i.val 1)) := rfl

/-- For every `n : ℕ`, `antiregularBCS n` is a valid binary creative sequence. -/
theorem isBinaryCreativeSeq_antiregularBCS (n : ℕ) :
    IsBinaryCreativeSeq (antiregularBCS n) := fun _ _ ↦ by simp [antiregularBCS_apply]

/-- Explicit graph isomorphism between `antiregularGraph n hn` and
`SimpleGraph.thresholdSeqGraph (antiregularBCS n)`. -/
@[nolint defsWithUnderscore]
def antiregularGraphIsoSeq (n : ℕ) (hn : 2 ≤ n) :
    antiregularGraph n hn ≃g SimpleGraph.thresholdSeqGraph (antiregularBCS n) := by
  let c := antiregularCCS (n - 1) (by omega)
  have hord : c.order = n := by rw [antiregularCCS_order]; omega
  refine c.toGraphIsoSeq.trans { toEquiv := finCongr hord, map_rel_iff' := fun {a b} ↦ ?_ }
  rw [SimpleGraph.thresholdSeqGraph_adj, SimpleGraph.thresholdSeqGraph_adj,
    (finCongr hord).injective.ne_iff]
  have hval_fn : ∀ u : Σ i : Fin (n - 1), Fin (c.sizes i),
      (finSigmaFinEquiv u : ℕ) = if u.1.val = 0 then u.2.val else u.1.val + 1 := by
    rintro ⟨i, x⟩; rw [finSigmaFinEquiv_apply]
    by_cases hi : i.val = 0
    · have hisum : (∑ k : Fin i, c.sizes (Fin.castLE i.2.le k)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by have hk : k.val < i.val := k.isLt; omega
      rw [hisum]; simp [hi]
    · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi
      have hterm : ∀ k : Fin i,
          c.sizes (Fin.castLE i.2.le k) = 1 + if k = ⟨0, hipos⟩ then 1 else 0 := fun k ↦ by
        simp only [c, antiregularCCS_sizes, Fin.val_castLE, Fin.ext_iff]; split_ifs <;> omega
      have hsum : (∑ k : Fin i, c.sizes (Fin.castLE i.2.le k)) = i.val + 1 := by
        rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, Finset.sum_ite_eq']; simp
      have hx0 : x.val = 0 := by
        have hlt := x.isLt; simp only [c, antiregularCCS_sizes, hi, ↓reduceIte] at hlt; omega
      simp [hi, hsum, hx0]
  have hbit : ∀ k : Fin c.order,
      c.toBCS (decide (Odd (n - 1))) k = antiregularBCS n (finCongr hord k) := fun k ↦ by
    obtain ⟨u, rfl⟩ := c.cellEquiv.surjective k
    rw [c.toBCS_cellEquiv, antiregularBCS_apply, finCongr_apply, Fin.val_cast,
      c.cellEquiv_apply_val, hval_fn u, SimpleGraph.thresholdBagType_def]
    have hu_lt : u.1.val < n - 1 := u.1.isLt
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hu_lt ⊢
    by_cases hu0 : u.1.val = 0
    · have hu_lt2 : u.2.val < 2 := by
        have := u.2.isLt; simpa [c, antiregularCCS_sizes, hu0] using this
      simp only [hu0, ↓reduceIte, show max u.2.val 1 = 1 by omega, Nat.zero_mod]
      rcases Nat.mod_two_eq_zero_or_one k with hn2 | hn2 <;>
        simp [Nat.odd_iff, Nat.even_iff, hn2,
          show (k - 1) % 2 = if k % 2 = 0 then 1 else 0 by split_ifs <;> omega]
    · simp only [hu0, ↓reduceIte, show max (u.1.val + 1) 1 = u.1.val + 1 by omega]
      rcases Nat.even_or_odd' k with ⟨q₁, rfl | rfl⟩ <;>
        rcases Nat.even_or_odd' u.1.val with ⟨q₂, hq₂ | hq₂⟩
      · simp [hq₂, Nat.odd_iff, Nat.even_iff]; omega
      · simp [hq₂, Nat.odd_iff, Nat.even_iff]; omega
      · simp [hq₂, Nat.even_iff]; omega
      · simp [hq₂, Nat.even_iff]; omega
  have hmax : max (finCongr hord a) (finCongr hord b) = finCongr hord (max a b) := by
    rcases le_total a b with hab | hba
    · exact (max_eq_right (show finCongr hord a ≤ finCongr hord b from hab)).trans
        (congrArg (finCongr hord) (max_eq_right hab).symm)
    · exact (max_eq_left (show finCongr hord b ≤ finCongr hord a from hba)).trans
        (congrArg (finCongr hord) (max_eq_left hba).symm)
  rw [hmax, hbit (max a b)]

/-- For `2 ≤ n`, `antiregularGraph n hn` is connected. -/
theorem connected_antiregularGraph (n : ℕ) (hn : 2 ≤ n) : (antiregularGraph n hn).Connected :=
  (antiregularCCS (n - 1) (by omega)).connected_toGraph

/-- For `2 ≤ n`, `antiregularGraph n hn` is a threshold graph. -/
theorem isThresholdGraph_antiregularGraph (n : ℕ) (hn : 2 ≤ n) :
    (antiregularGraph n hn).IsThresholdGraph :=
  (antiregularCCS (n - 1) (by omega)).isThresholdGraph_toGraph

/-- `antiregularGraph n hn` has `n` vertices. -/
theorem card_antiregularGraph (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card (Σ i : Fin (n - 1), Fin ((antiregularCCS (n - 1) (by omega)).sizes i)) = n := by
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
  rw [← CompactCreativeSeq.order_def, antiregularCCS_order]; omega

/-- `antiregularGraph n hn` has exactly `n - 1` distinct vertex degrees. -/
theorem card_range_degree_antiregularGraph (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card (Set.range fun v ↦ (antiregularGraph n hn).degree v) = n - 1 :=
  (antiregularCCS (n - 1) (by omega)).card_range_degree_toGraphWith (decide (Odd (n - 1)))

/-- Canonical descending degree list `{2m - 1, ..., m + 1, m, m, m - 1, ..., 1}` of the connected
antiregular graph on `2 * m` vertices (`1 ≤ m`). -/
@[expose, nolint defsWithUnderscore]
def antiregularEvenDegreeList (m : ℕ) : List ℕ :=
  (List.range m).reverse.map (· + m) ++ [m] ++ (List.range (m - 1)).reverse.map (· + 1)

/-- Definitional expansion of `antiregularEvenDegreeList`. -/
lemma antiregularEvenDegreeList_def (m : ℕ) :
    antiregularEvenDegreeList m =
      (List.range m).reverse.map (· + m) ++ [m] ++ (List.range (m - 1)).reverse.map (· + 1) := rfl

private lemma antiregularEvenDegreeList_sorted (m : ℕ) :
    (antiregularEvenDegreeList m).Pairwise (· ≥ ·) := by
  rw [antiregularEvenDegreeList_def, List.append_assoc]
  refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
  · exact List.Pairwise.map _ (fun a b hab ↦ by omega)
      (List.pairwise_reverse.mpr (List.pairwise_lt_range.imp fun h ↦ by omega))
  · refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, ?_⟩
    · rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
      rw [List.mem_reverse, List.mem_range] at hk; omega
    · exact List.Pairwise.map _ (fun a b hab ↦ by omega)
        (List.pairwise_reverse.mpr (List.pairwise_lt_range.imp fun h ↦ by omega))
  · intro x hx y hy
    simp only [List.mem_map, List.mem_reverse, List.mem_range] at hx
    rcases hx with ⟨k, hk, rfl⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · omega
    · rcases List.mem_map.mp hy' with ⟨l, hl, rfl⟩
      rw [List.mem_reverse, List.mem_range] at hl; omega

private lemma sum_fin_eq_of_eq {a b : ℕ} (h : a = b) (f : Fin a → ℕ) (g : Fin b → ℕ)
    (hfg : ∀ (i : ℕ) (ha : i < a) (hb : i < b), f ⟨i, ha⟩ = g ⟨i, hb⟩) :
    (∑ i : Fin a, f i) = ∑ i : Fin b, g i := by
  subst h; exact Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ hfg i hi hi

private lemma antiregular_even_cellDegree :
    ∀ (m : ℕ) (hm : 1 ≤ m) (i : Fin (2 * m - 1)),
      (antiregularCCS (2 * m - 1) (by omega)).cellDegree true i =
        if i.val % 2 = 0 then m + i.val / 2 else m - 1 - i.val / 2
  | 0, hm, _ => absurd hm (by omega)
  | 1, _, i => by fin_cases i; rfl
  | m + 2, _, i => by
    have hm : 1 ≤ m + 1 := by omega
    let c := antiregularCCS (2 * (m + 2) - 1) (by omega)
    let c' := antiregularCCS (2 * (m + 1) - 1) (by omega)
    have hbit : ∀ k : ℕ, SimpleGraph.thresholdBagType true k = decide (k % 2 = 0) := fun k ↦ by
      rw [SimpleGraph.thresholdBagType_def]; simp
    have hlen : 2 * (m + 2) - 1 = (2 * (m + 1) - 1 + 1) + 1 := by omega
    let iOdd : Fin (2 * (m + 2) - 1) := ⟨2 * m + 1, by omega⟩
    let iEven : Fin (2 * (m + 2) - 1) := ⟨2 * m + 2, by omega⟩
    have hbitOdd : SimpleGraph.thresholdBagType true iOdd.val = false := by rw [hbit]; simp [iOdd]
    have hbitEven : SimpleGraph.thresholdBagType true iEven.val = true := by rw [hbit]; simp [iEven]
    rw [CompactCreativeSeq.cellDegree_apply]
    rcases lt_trichotomy i.val (2 * m + 1) with hlt | heq | hgt
    · let i' : Fin (2 * (m + 1) - 1) := ⟨i.val, by omega⟩
      have ih := antiregular_even_cellDegree (m + 1) hm i'
      rw [CompactCreativeSeq.cellDegree_apply] at ih
      have hre : (∑ j : Fin (2 * (m + 2) - 1),
          if j < i then (if SimpleGraph.thresholdBagType true i.val then c.sizes j else 0)
          else if j = i then (if SimpleGraph.thresholdBagType true i.val then c.sizes i - 1 else 0)
          else (if SimpleGraph.thresholdBagType true j.val then c.sizes j else 0)) =
          ∑ k : Fin ((2 * (m + 1) - 1 + 1) + 1),
            if k.val < i.val then (if SimpleGraph.thresholdBagType true i.val then
              (if k.val = 0 then 2 else 1) else 0)
            else if k.val = i.val then (if SimpleGraph.thresholdBagType true i.val then
              (if i.val = 0 then 2 else 1) - 1 else 0)
            else (if SimpleGraph.thresholdBagType true k.val then
              (if k.val = 0 then 2 else 1) else 0) :=
        sum_fin_eq_of_eq hlen _ _ fun _ _ _ ↦ by
          simp [Fin.lt_def, Fin.ext_iff, c, antiregularCCS_sizes]
      rw [hre, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, hbit]
      have hlt0 : ¬ (2 * (m + 1) - 1 < i.val) := by omega
      have hne0 : (2 * (m + 1) - 1 : ℕ) ≠ i.val := by omega
      have hlt1 : ¬ (2 * (m + 1) - 1 + 1 < i.val) := by omega
      have hne1 : 2 * (m + 1) - 1 + 1 ≠ i.val := by omega
      have hm1 : (2 * (m + 1) - 1) % 2 = 1 := by
        rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; omega
      have hm2 : (2 * (m + 1) - 1 + 1) % 2 = 0 := by
        rw [show 2 * (m + 1) - 1 + 1 = 2 * (m + 1) by omega]; omega
      simp only [hlt0, ↓reduceIte, hne0, hlt1, hne1, hm1, hm2, Nat.one_ne_zero, decide_false,
        Bool.false_eq_true, decide_true]
      have hpref : (∑ x : Fin (2 * (m + 1) - 1),
          if x.val < i.val then (if decide (i.val % 2 = 0) then
            (if x.val = 0 then 2 else 1) else 0)
          else if x.val = i.val then (if decide (i.val % 2 = 0) then
            (if i.val = 0 then 2 else 1) - 1 else 0)
          else (if decide (x.val % 2 = 0) then
            (if x.val = 0 then 2 else 1) else 0)) =
          ∑ j : Fin (2 * (m + 1) - 1),
            if j < i' then (if SimpleGraph.thresholdBagType true i'.val then c'.sizes j else 0)
            else if j = i' then
              (if SimpleGraph.thresholdBagType true i'.val then c'.sizes i' - 1 else 0)
            else (if SimpleGraph.thresholdBagType true j.val then c'.sizes j else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [i', c']; rw [antiregularCCS_sizes]; simp only [Fin.lt_def, Fin.ext_iff, hbit]
        rfl
      rw [add_assoc, hpref, ih]
      change (if i.val % 2 = 0 then (m + 1) + i.val / 2 else (m + 1) - 1 - i.val / 2) +
        (0 + if 2 * (m + 1) - 1 + 1 = 0 then 2 else 1) = _
      have hzero' : (2 * (m + 1) - 1 + 1 = 0) ↔ False := by rw [Nat.mul_add]; simp
      simp only [hzero', ↓reduceIte, zero_add]
      rcases Nat.mod_two_eq_zero_or_one i.val with h2 | h2 <;> simp [h2] <;> omega
    · have hiOdd : i = iOdd := Fin.ext heq; subst hiOdd
      have hzero : ∀ j : Fin (2 * (m + 2) - 1),
          (if j < iOdd then (if SimpleGraph.thresholdBagType true iOdd.val then c.sizes j else 0)
          else if j = iOdd then
            (if SimpleGraph.thresholdBagType true iOdd.val then c.sizes iOdd - 1 else 0)
          else (if SimpleGraph.thresholdBagType true j.val then c.sizes j else 0)) =
          if j = iEven then 1 else 0 := fun j ↦ by
        rcases lt_trichotomy j iOdd with hlt | rfl | hgt
        · have hne : j ≠ iEven := (lt_trans hlt (Fin.mk_lt_mk.mpr (by omega))).ne
          simp [hlt, hbitOdd, hne]
        · have hne : iOdd ≠ iEven := Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by omega))
          simp [hbitOdd, hne]
        · have hjEven : j = iEven := Fin.ext (by
            have := j.isLt; have : 2 * m + 1 < j.val := hgt; dsimp [iEven]; omega)
          subst hjEven
          have hjlt : iOdd < iEven := Fin.mk_lt_mk.mpr (by omega)
          simp [not_lt_of_gt hjlt, hjlt.ne', hbitEven, c, antiregularCCS_sizes, iEven]
      rw [Finset.sum_congr rfl fun j _ ↦ hzero j, Finset.sum_ite_eq']; simp [iOdd]; omega
    · have hiEven : i = iEven := Fin.ext (by have := i.isLt; dsimp [iEven]; omega); subst hiEven
      have hterm : ∀ j : Fin (2 * (m + 2) - 1),
          (if j < iEven then (if SimpleGraph.thresholdBagType true iEven.val then c.sizes j else 0)
          else if j = iEven then
            (if SimpleGraph.thresholdBagType true iEven.val then c.sizes iEven - 1 else 0)
          else (if SimpleGraph.thresholdBagType true j.val then c.sizes j else 0)) =
          (if j = iEven then 0 else 1) + if j = ⟨0, by omega⟩ then 1 else 0 := fun j ↦ by
        have hjle : j ≤ iEven := Fin.le_def.mpr (by have := j.isLt; dsimp [iEven]; omega)
        rcases lt_or_eq_of_le hjle with hlt | rfl
        · have hjne : j ≠ iEven := hlt.ne
          by_cases hj0 : j.val = 0
          · have hj0' : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hj0']
            simp [hbitEven, c, antiregularCCS_sizes, iEven]
          · simp [hlt, hjne, hj0, hbitEven, c, antiregularCCS_sizes]
            simp [Fin.ext_iff, hj0]
        · simp [hbitEven, c, antiregularCCS_sizes, iEven]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_ite_eq']
      have hsum1 : (∑ j : Fin (2 * (m + 2) - 1), if j = iEven then 0 else 1) = 2 * m + 2 := by
        have htot : (∑ j : Fin (2 * (m + 2) - 1),
            ((if j = iEven then 0 else 1) + (if j = iEven then 1 else 0))) =
            ∑ _j : Fin (2 * (m + 2) - 1), 1 :=
          Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> omega
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Finset.sum_ite_eq'] at htot
        simp at htot; omega
      have hev : iEven.val % 2 = 0 := by dsimp [iEven]; omega
      have hdiv : iEven.val / 2 = m + 1 := by dsimp [iEven]; omega
      rw [hsum1, hev]; simp [hdiv]; omega

private lemma antiregularEvenDegreeList_succ (m : ℕ) (hm : 1 ≤ m) :
    antiregularEvenDegreeList (m + 1) =
      (2 * m + 1) :: (antiregularEvenDegreeList m).map (· + 1) ++ [1] := by
  rw [antiregularEvenDegreeList_def, antiregularEvenDegreeList_def]
  have h1 : ((List.range (m + 1)).reverse.map (· + (m + 1))) =
      (2 * m + 1) :: (List.range m).reverse.map (fun x ↦ x + m + 1) := by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, show m + (m + 1) = 2 * m + 1 by omega]
    congr 1
  have h2 : ((List.range (m + 1 - 1)).reverse.map (· + 1)) =
      ((List.range (m - 1)).reverse.map (fun x ↦ x + 1 + 1)) ++ [1] := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, List.range_succ_eq_map, List.reverse_cons,
      List.map_append, List.map_singleton, ← List.map_reverse, List.map_map]
    rfl
  rw [h1, h2]
  simp only [List.map_append, List.map_cons, List.map_map, Function.comp_def,
    List.append_assoc, List.cons_append, List.nil_append]

private def antiregularEvenCellDeg (k idx : ℕ) : ℕ :=
  if idx % 2 = 0 then k + idx / 2 else k - 1 - idx / 2

private lemma antiregular_even_cell_count (k : ℕ) (hk : 1 ≤ k) (hnk : 2 ≤ 2 * k) (x : ℕ) :
    Multiset.count x (Finset.univ.val.map (fun v ↦ (antiregularGraph (2 * k) hnk).degree v)) =
      (if k = x then 1 else 0) +
        ∑ i : Fin (2 * k - 1), if antiregularEvenCellDeg k i.val = x then 1 else 0 := by
  let c := antiregularCCS (2 * k - 1) (by omega)
  have hodd : decide (Odd (2 * k - 1)) = true := by
    simp [Nat.odd_iff, show (2 * k - 1) % 2 = 1 by omega]
  have hdeg : ∀ (i : Fin (2 * k - 1)) (y : Fin (c.sizes i)),
      (antiregularGraph (2 * k) hnk).degree ⟨i, y⟩ = antiregularEvenCellDeg k i.val := fun i y ↦ by
    change (c.toGraphWith (decide (Odd (2 * k - 1)))).degree ⟨i, y⟩ = _
    rw [CompactCreativeSeq.degree_toGraphWith_eq_cellDegree, hodd]
    exact antiregular_even_cellDegree k hk i
  rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val, Finset.card_filter,
    Fintype.sum_sigma]
  have hcell : ∀ i : Fin (2 * k - 1),
      (∑ y : Fin (c.sizes i), if x = (antiregularGraph (2 * k) hnk).degree ⟨i, y⟩ then 1 else 0) =
      (if i = ⟨0, by omega⟩ then (if k = x then 1 else 0) else 0) +
        if antiregularEvenCellDeg k i.val = x then 1 else 0 := fun i ↦ by
    have hcongr : (∑ y : Fin (c.sizes i),
        if x = (antiregularGraph (2 * k) hnk).degree ⟨i, y⟩ then 1 else 0) =
        ∑ _y : Fin (c.sizes i), if antiregularEvenCellDeg k i.val = x then 1 else 0 := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hdeg i y]; exact if_congr eq_comm rfl rfl
    rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    dsimp only [c]; rw [antiregularCCS_sizes]
    by_cases hi0 : i.val = 0
    · have hi0' : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hi0']
      simp [antiregularEvenCellDeg]; split_ifs <;> omega
    · have hi0' : i ≠ ⟨0, by omega⟩ := fun h ↦ hi0 (congrArg Fin.val h)
      simp [hi0, hi0']
  rw [Finset.sum_congr rfl fun i _ ↦ hcell i, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp

private lemma antiregular_even_degree_count :
    ∀ (m : ℕ), 1 ≤ m → ∀ (hn : 2 ≤ 2 * m) (d : ℕ),
      Multiset.count d (Finset.univ.val.map (fun v ↦ (antiregularGraph (2 * m) hn).degree v)) =
        (antiregularEvenDegreeList m).count d
  | 0, hm, _, _ => absurd hm (by omega)
  | 1, _, hn, d => by
    have hdeg : ∀ v : Σ i : Fin 1, Fin ((antiregularCCS 1 (by decide)).sizes i),
        (antiregularGraph 2 (by decide)).degree v = 1 := by decide
    have huniv : (Finset.univ : Finset (Σ i : Fin 1,
        Fin ((antiregularCCS 1 (by omega)).sizes i))).val.map
        (fun v ↦ (antiregularGraph 2 hn).degree v) =
        (Finset.univ : Finset (Σ i : Fin 1,
          Fin ((antiregularCCS 1 (by omega)).sizes i))).val.map (fun _ ↦ 1) :=
      Multiset.map_congr rfl fun v _ ↦ hdeg v
    rw [huniv, Multiset.map_const', Finset.card_val, Finset.card_univ, card_antiregularGraph 2 hn,
      Multiset.count_replicate]
    simp only [antiregularEvenDegreeList_def, Nat.sub_self, List.range_zero, List.reverse_nil,
      List.map_nil, List.append_nil, List.range_one, List.reverse_singleton, List.map_singleton,
      Nat.zero_add, List.singleton_append]
    rcases eq_or_ne d 1 with rfl | hd
    · simp
    · simp [hd.symm]
  | m + 2, _, hn, d => by
    have hm : 1 ≤ m + 1 := by omega
    have hn' : 2 ≤ 2 * (m + 1) := by omega
    rw [antiregular_even_cell_count (m + 2) (by omega) hn d,
      antiregularEvenDegreeList_succ (m + 1) hm, List.count_append, List.count_cons,
      List.count_singleton]
    have hlen : 2 * (m + 2) - 1 = (2 * (m + 1) - 1 + 1) + 1 := by omega
    have hre : ∀ x : ℕ,
        (∑ i : Fin (2 * (m + 2) - 1), if antiregularEvenCellDeg (m + 2) i.val = x then 1 else 0) =
        ∑ k : Fin ((2 * (m + 1) - 1 + 1) + 1),
          if antiregularEvenCellDeg (m + 2) k.val = x then 1 else 0 := fun x ↦
      sum_fin_eq_of_eq hlen _ _ fun _ _ _ ↦ rfl
    rw [hre d, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have h0 : ((Fin.last (2 * (m + 1) - 1)).castSucc :
        Fin ((2 * (m + 1) - 1 + 1) + 1)).val = 2 * m + 1 := by simp; omega
    have h1 : (Fin.last (2 * (m + 1) - 1 + 1) :
        Fin ((2 * (m + 1) - 1 + 1) + 1)).val = 2 * m + 2 := by simp; omega
    have hcd0 : antiregularEvenCellDeg (m + 2) (2 * m + 1) = 1 := by
      simp [antiregularEvenCellDeg, show (2 * m + 1) % 2 = 1 by omega,
        show (2 * m + 1) / 2 = m by omega]
    have hcd1 : antiregularEvenCellDeg (m + 2) (2 * m + 2) = 2 * m + 3 := by
      simp [antiregularEvenCellDeg, show (2 * m + 2) % 2 = 0 by omega,
        show (2 * m + 2) / 2 = m + 1 by omega]; omega
    rw [h0, h1, hcd0, hcd1]
    cases d with
    | zero =>
      have hpos : ∀ i : Fin (2 * (m + 1) - 1),
          antiregularEvenCellDeg (m + 2) i.val ≠ 0 := fun i ↦ by
        simp only [antiregularEvenCellDeg]; split_ifs <;> omega
      have hmap0 : ((antiregularEvenDegreeList (m + 1)).map (· + 1)).count 0 = 0 :=
        List.count_eq_zero.mpr fun h ↦ by rcases List.mem_map.mp h with ⟨_, _, hx⟩; omega
      simp [Fin.val_castSucc, hpos, hmap0]
    | succ d' =>
      have ih := antiregular_even_degree_count (m + 1) hm hn' d'
      rw [antiregular_even_cell_count (m + 1) hm hn' d'] at ih
      have hcongr : (∑ i : Fin (2 * (m + 1) - 1),
          if antiregularEvenCellDeg (m + 2) i.castSucc.castSucc.val = d' + 1 then 1 else 0) =
          ∑ i : Fin (2 * (m + 1) - 1),
            if antiregularEvenCellDeg (m + 1) i.val = d' then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hstep : antiregularEvenCellDeg (m + 2) i.castSucc.castSucc.val =
            antiregularEvenCellDeg (m + 1) i.val + 1 := by
          simp only [antiregularEvenCellDeg, Fin.val_castSucc]; split_ifs <;> omega
        rw [hstep]; simp
      have hmap : ((antiregularEvenDegreeList (m + 1)).map (· + 1)).count (d' + 1) =
          (antiregularEvenDegreeList (m + 1)).count d' := by
        generalize antiregularEvenDegreeList (m + 1) = L
        induction L with
        | nil => simp
        | cons a l ihl =>
          simp only [List.map_cons, List.count_cons, beq_iff_eq] at ihl ⊢; split_ifs <;> omega
      have hm12 : (m + 2 = d' + 1) ↔ (m + 1 = d') := Nat.succ_inj
      simp only [beq_iff_eq, hm12] at ih ⊢
      rw [hcongr, hmap, show 2 * (m + 1) + 1 = 2 * m + 3 by omega]
      linarith

/-- For even `n = 2 * m` (`1 ≤ m`), the vertex degrees of `antiregularGraph (2 * m) hn` form the
multiset `{2m - 1, ..., m + 1, m, m, m - 1, ..., 1}`. -/
theorem antiregularGraph_even_degrees_multiset (m : ℕ) (hm : 1 ≤ m)
    (hn : 2 ≤ 2 * m := by omega) :
    Finset.univ.val.map (fun v ↦ (antiregularGraph (2 * m) hn).degree v) =
      (antiregularEvenDegreeList m : Multiset ℕ) := by
  ext d; rw [Multiset.coe_count]; exact antiregular_even_degree_count m hm hn d

/-- For even `n = 2 * m` (`1 ≤ m`), sorting the vertex degrees of `antiregularGraph (2 * m) hn`
in descending order yields
`antiregularEvenDegreeList m = [2m - 1, ..., m + 1, m, m, m - 1, ..., 1]`. -/
theorem antiregularGraph_even_sorted_degrees (m : ℕ) (hm : 1 ≤ m)
    (hn : 2 ≤ 2 * m := by omega) :
    ((Finset.univ : Finset (Σ i : Fin (2 * m - 1),
        Fin ((antiregularCCS (2 * m - 1) (by omega)).sizes i))).toList.map
      (fun v ↦ (antiregularGraph (2 * m) hn).degree v)).mergeSort (· ≥ ·) =
      antiregularEvenDegreeList m := by
  refine List.Perm.eq_of_pairwise' (List.pairwise_mergeSort' (· ≥ ·) _)
    (antiregularEvenDegreeList_sorted m) ?_
  refine (List.mergeSort_perm _ _).trans ?_
  rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Finset.coe_toList]
  exact antiregularGraph_even_degrees_multiset m hm hn

end AntiregularGraph

end Papers.arxiv_2605_03645
