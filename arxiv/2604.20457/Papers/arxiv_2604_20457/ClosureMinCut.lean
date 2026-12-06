module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixin Cao, Peng Li, "Cluster Vertex
   Deletion on Chordal Graphs", arXiv:2604.20457, https://arxiv.org/abs/2604.20457. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Bipartite `s`-`t` Min-Cut Realization of Weighted-Coverage Maximization

After telescoping the dynamic programming objective `f_v(X)` of Section 3
(`dpObjective_eq_telescoped` in `ChordalDP.lean`) and clearing rational denominators, maximizing
`f_v(X)` over subsets `X` of `(Q \ P(K)) \ {v}` reduces to maximizing a weighted-coverage
objective `∑ u ∈ X, wU u - ∑ m, if (∃ u ∈ X, hit u m) then pen m else 0`
with signed integer item weights `wU : Fin kU → ℤ` and nonnegative set penalties `pen : Fin kF → ℕ`.

This module constructs the canonical bipartite `s`-`t` flow network (`closureNetwork`) of size
`2 + kU + kF` and proves (`closure_max_eq_of_isMinCut`) that any minimum `s`-`t` cut yields an
exact global maximizer `X*` of `closureObjective`.

## Main definitions

* `closureNetwork`: integral `s`-`t` flow network on `Fin (2 + kU + kF)`.
* `closureObjective`: weighted-coverage objective on `Finset (Fin kU)`.
* `closureSelectionOfCut`: item subset extracted from an `s`-`t` cut `A`.

## Main results

* `closure_max_eq_of_isMinCut`: every minimum `s`-`t` cut of `closureNetwork` extracts an exact
  maximizer of `closureObjective`, with optimal value `(∑ u, (wU u).toNat) - cutCapacity A`.
-/

public section

namespace Papers.arxiv_2604_20457

section ClosureMinCut

/-- Item vertex `2 + u` in `closureNetwork kU kF`. -/
def closureItemVert (kU kF : ℕ) (u : Fin kU) : Fin (2 + kU + kF) :=
  ⟨2 + u.1, by omega⟩

theorem closureItemVert_val (kU kF : ℕ) (u : Fin kU) :
    (closureItemVert kU kF u).1 = 2 + u.1 := by rfl

/-- Penalty-set vertex `2 + kU + m` in `closureNetwork kU kF`. -/
def closureSetVert (kU kF : ℕ) (m : Fin kF) : Fin (2 + kU + kF) :=
  ⟨2 + kU + m.1, by omega⟩

/-- Large capacity `1 + ∑ u, (wU u).toNat` enforcing closure constraints in `closureNetwork`. -/
def closureBigCap {kU : ℕ} (wU : Fin kU → ℤ) : ℕ :=
  1 + ∑ u : Fin kU, (wU u).toNat

theorem closureBigCap_eq {kU : ℕ} (wU : Fin kU → ℤ) :
    closureBigCap wU = 1 + ∑ u : Fin kU, (wU u).toNat := by rfl

/-- Bipartite project-selection `s`-`t` flow network on `Fin (2 + kU + kF)`:
index `0` is source `s`, index `1` is sink `t`, indices `2 .. 2 + kU - 1` represent items, and
indices `2 + kU .. 2 + kU + kF - 1` represent penalty sets. -/
def closureNetwork (kU kF : ℕ) (wU : Fin kU → ℤ) (pen : Fin kF → ℕ)
    (hit : Fin kU → Fin kF → Bool) :
    Cslib.Algorithms.Lean.MaxFlow.Network (Fin (2 + kU + kF)) where
  s := ⟨0, by omega⟩
  t := ⟨1, by omega⟩
  cap a b :=
    if h1 : a.1 = 0 ∧ 2 ≤ b.1 ∧ b.1 < 2 + kU then
      (wU ⟨b.1 - 2, by omega⟩).toNat
    else if h2 : 2 ≤ a.1 ∧ a.1 < 2 + kU ∧ 2 + kU ≤ b.1 then
      if hit ⟨a.1 - 2, by omega⟩ ⟨b.1 - (2 + kU), by omega⟩ then closureBigCap wU else 0
    else if h3 : 2 + kU ≤ a.1 ∧ b.1 = 1 then
      pen ⟨a.1 - (2 + kU), by omega⟩
    else 0

theorem closureNetwork_s_val (kU kF : ℕ) (wU : Fin kU → ℤ) (pen : Fin kF → ℕ)
    (hit : Fin kU → Fin kF → Bool) :
    (closureNetwork kU kF wU pen hit).s.1 = 0 := by rfl

theorem closureNetwork_t_val (kU kF : ℕ) (wU : Fin kU → ℤ) (pen : Fin kF → ℕ)
    (hit : Fin kU → Fin kF → Bool) :
    (closureNetwork kU kF wU pen hit).t.1 = 1 := by rfl

theorem closureNetwork_cap_eq (kU kF : ℕ) (wU : Fin kU → ℤ) (pen : Fin kF → ℕ)
    (hit : Fin kU → Fin kF → Bool) (a b : Fin (2 + kU + kF)) :
    (closureNetwork kU kF wU pen hit).cap a b =
      if h1 : a.1 = 0 ∧ 2 ≤ b.1 ∧ b.1 < 2 + kU then
        (wU ⟨b.1 - 2, by omega⟩).toNat
      else if h2 : 2 ≤ a.1 ∧ a.1 < 2 + kU ∧ 2 + kU ≤ b.1 then
        if hit ⟨a.1 - 2, by omega⟩ ⟨b.1 - (2 + kU), by omega⟩ then closureBigCap wU else 0
      else if h3 : 2 + kU ≤ a.1 ∧ b.1 = 1 then
        pen ⟨a.1 - (2 + kU), by omega⟩
      else 0 := by rfl

/-- Weighted-coverage objective on `Fin kU` with signed integer item weights `wU` and nonnegative
set penalties `pen`. -/
def closureObjective {kU kF : ℕ} (wU : Fin kU → ℤ) (pen : Fin kF → ℕ)
    (hit : Fin kU → Fin kF → Bool) (X : Finset (Fin kU)) : ℤ :=
  (∑ u ∈ X, wU u) - ∑ m : Fin kF, if ∃ u ∈ X, hit u m = true then (pen m : ℤ) else 0

theorem closureObjective_eq {kU kF : ℕ} (wU : Fin kU → ℤ) (pen : Fin kF → ℕ)
    (hit : Fin kU → Fin kF → Bool) (X : Finset (Fin kU)) :
    closureObjective wU pen hit X =
      (∑ u ∈ X, wU u) - ∑ m : Fin kF, if ∃ u ∈ X, hit u m = true then (pen m : ℤ) else 0 := by rfl

/-- Subset of positively weighted items on the source side of a cut `A`. -/
def closureSelectionOfCut {kU kF : ℕ} (wU : Fin kU → ℤ)
    (A : Finset (Fin (2 + kU + kF))) : Finset (Fin kU) :=
  Finset.univ.filter fun u ↦ 0 < wU u ∧ closureItemVert kU kF u ∈ A

theorem mem_closureSelectionOfCut {kU kF : ℕ} (wU : Fin kU → ℤ)
    (A : Finset (Fin (2 + kU + kF))) (u : Fin kU) :
    u ∈ closureSelectionOfCut wU A ↔ 0 < wU u ∧ closureItemVert kU kF u ∈ A := by
  simp [closureSelectionOfCut]

private lemma sum_fin_two_add_add {α : Type*} [AddCommMonoid α] (kU kF : ℕ)
    (g : Fin (2 + kU + kF) → α) :
    ∑ x : Fin (2 + kU + kF), g x =
      g ⟨0, by omega⟩ + g ⟨1, by omega⟩ +
      (∑ u : Fin kU, g (closureItemVert kU kF u)) +
      (∑ m : Fin kF, g (closureSetVert kU kF m)) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_two]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
  · refine Finset.sum_congr rfl fun u _ ↦ congrArg g (Fin.ext ?_)
    simp [closureItemVert]
  · refine Finset.sum_congr rfl fun m _ ↦ congrArg g (Fin.ext ?_)
    simp [closureSetVert]

private lemma closureNetwork_cap_s_item (kU kF : ℕ) (wU : Fin kU → ℤ) (pen : Fin kF → ℕ)
    (hit : Fin kU → Fin kF → Bool) (u : Fin kU) :
    (closureNetwork kU kF wU pen hit).cap ⟨0, by omega⟩ (closureItemVert kU kF u) =
      (wU u).toNat := by
  have h1 : (0 : ℕ) = 0 ∧ 2 ≤ 2 + u.1 ∧ 2 + u.1 < 2 + kU := ⟨rfl, by omega, by omega⟩
  simp [closureNetwork, closureItemVert, h1]

private lemma closureNetwork_cap_item_set (kU kF : ℕ) (wU : Fin kU → ℤ) (pen : Fin kF → ℕ)
    (hit : Fin kU → Fin kF → Bool) (u : Fin kU) (m : Fin kF) :
    (closureNetwork kU kF wU pen hit).cap (closureItemVert kU kF u) (closureSetVert kU kF m) =
      if hit u m = true then closureBigCap wU else 0 := by
  have h2 : 2 ≤ 2 + u.1 ∧ 2 + u.1 < 2 + kU ∧ 2 + kU ≤ 2 + kU + m.1 := by omega
  simp [closureNetwork, closureItemVert, closureSetVert, h2]

private lemma closureNetwork_cap_set_t (kU kF : ℕ) (wU : Fin kU → ℤ) (pen : Fin kF → ℕ)
    (hit : Fin kU → Fin kF → Bool) (m : Fin kF) :
    (closureNetwork kU kF wU pen hit).cap (closureSetVert kU kF m) ⟨1, by omega⟩ = pen m := by
  have h3 : 2 + kU ≤ 2 + kU + m.1 ∧ (1 : ℕ) = 1 := ⟨by omega, rfl⟩
  simp [closureNetwork, closureSetVert, h3]

private lemma closureNetwork_cap_eq_zero_of_other (kU kF : ℕ) (wU : Fin kU → ℤ) (pen : Fin kF → ℕ)
    (hit : Fin kU → Fin kF → Bool) {a b : Fin (2 + kU + kF)}
    (h1 : ¬ (a.1 = 0 ∧ 2 ≤ b.1 ∧ b.1 < 2 + kU))
    (h2 : ¬ (2 ≤ a.1 ∧ a.1 < 2 + kU ∧ 2 + kU ≤ b.1))
    (h3 : ¬ (2 + kU ≤ a.1 ∧ b.1 = 1)) :
    (closureNetwork kU kF wU pen hit).cap a b = 0 := by
  simp only [closureNetwork, h1, h2, h3, ↓reduceDIte]

private lemma closureNetwork_cutCapacity (kU kF : ℕ) (wU : Fin kU → ℤ) (pen : Fin kF → ℕ)
    (hit : Fin kU → Fin kF → Bool) {S : Finset (Fin (2 + kU + kF))}
    (hS : (closureNetwork kU kF wU pen hit).IsCut S) :
    (closureNetwork kU kF wU pen hit).cutCapacity S =
      (∑ u ∈ Finset.univ.filter (fun u : Fin kU ↦ closureItemVert kU kF u ∉ S), (wU u).toNat) +
      (∑ m ∈ Finset.univ.filter (fun m : Fin kF ↦ closureSetVert kU kF m ∈ S), pen m) +
      ∑ u : Fin kU, ∑ m : Fin kF,
        if closureItemVert kU kF u ∈ S ∧ closureSetVert kU kF m ∉ S ∧ hit u m = true then
          closureBigCap wU
        else 0 := by
  let N := closureNetwork kU kF wU pen hit
  have hsS : (⟨0, by omega⟩ : Fin (2 + kU + kF)) ∈ S := hS.1
  have htS : (⟨1, by omega⟩ : Fin (2 + kU + kF)) ∉ S := hS.2
  -- Rewrite `cutCapacity S` as a double sum over `Fin (2 + kU + kF)`.
  have hcc : N.cutCapacity S =
      ∑ a : Fin (2 + kU + kF), ∑ b : Fin (2 + kU + kF),
        if a ∈ S ∧ b ∉ S then N.cap a b else 0 := by
    rw [Cslib.Algorithms.Lean.MaxFlow.Network.cutCapacity]
    have h1 : ∀ a : Fin (2 + kU + kF),
        (∑ b ∈ Finset.univ \ S, N.cap a b) =
          ∑ b : Fin (2 + kU + kF), if b ∉ S then N.cap a b else 0 := by
      intro a
      rw [← Finset.sum_filter]
      congr 1; ext b; simp
    simp_rw [h1]
    have hf : Finset.univ.filter (· ∈ S) = S := by ext a; simp
    rw [← hf, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ∈ S <;> simp [ha]
  rw [show (closureNetwork kU kF wU pen hit).cutCapacity S = N.cutCapacity S from rfl, hcc]
  rw [sum_fin_two_add_add kU kF]
  have hzero_b (a : Fin (2 + kU + kF)) :
      (∑ b : Fin (2 + kU + kF), if a ∈ S ∧ b ∉ S then N.cap a b else 0) =
        (if a ∈ S ∧ (⟨0, by omega⟩ : Fin (2 + kU + kF)) ∉ S then N.cap a ⟨0, by omega⟩ else 0) +
        (if a ∈ S ∧ (⟨1, by omega⟩ : Fin (2 + kU + kF)) ∉ S then N.cap a ⟨1, by omega⟩ else 0) +
        (∑ u : Fin kU, if a ∈ S ∧ closureItemVert kU kF u ∉ S then
          N.cap a (closureItemVert kU kF u) else 0) +
        (∑ m : Fin kF, if a ∈ S ∧ closureSetVert kU kF m ∉ S then
          N.cap a (closureSetVert kU kF m) else 0) :=
    sum_fin_two_add_add kU kF _
  -- Evaluate each of the 4 row blocks: `a = s`, `a = t`, `a = item u`, `a = set m`.
  have hrow_s : (∑ b : Fin (2 + kU + kF),
        if (⟨0, by omega⟩ : Fin (2 + kU + kF)) ∈ S ∧ b ∉ S then
          N.cap ⟨0, by omega⟩ b else 0) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin kU ↦ closureItemVert kU kF u ∉ S), (wU u).toNat := by
    rw [hzero_b, Finset.sum_filter]
    have h01 : N.cap ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 :=
      closureNetwork_cap_eq_zero_of_other kU kF wU pen hit (by simp) (by simp) (by simp)
    have h0m : ∀ m : Fin kF, N.cap ⟨0, by omega⟩ (closureSetVert kU kF m) = 0 := fun m ↦
      closureNetwork_cap_eq_zero_of_other kU kF wU pen hit
        (by simp [closureSetVert]) (by simp [closureSetVert]) (by simp [closureSetVert])
    simp only [hsS, htS, h01, h0m, ite_self, Finset.sum_const_zero, zero_add, add_zero, true_and,
      not_true_eq_false, and_false, ↓reduceIte]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [show N.cap ⟨0, by omega⟩ (closureItemVert kU kF u) = (wU u).toNat from
      closureNetwork_cap_s_item kU kF wU pen hit u]
  have hrow_t : (∑ b : Fin (2 + kU + kF),
        if (⟨1, by omega⟩ : Fin (2 + kU + kF)) ∈ S ∧ b ∉ S then
          N.cap ⟨1, by omega⟩ b else 0) = 0 := by
    simp [htS]
  have hrow_u : ∀ u : Fin kU,
      (∑ b : Fin (2 + kU + kF),
        if closureItemVert kU kF u ∈ S ∧ b ∉ S then
          N.cap (closureItemVert kU kF u) b else 0) =
      ∑ m : Fin kF,
        if closureItemVert kU kF u ∈ S ∧ closureSetVert kU kF m ∉ S ∧ hit u m = true then
          closureBigCap wU
        else 0 := by
    intro u
    rw [hzero_b]
    have hu1 : N.cap (closureItemVert kU kF u) ⟨1, by omega⟩ = 0 :=
      closureNetwork_cap_eq_zero_of_other kU kF wU pen hit
        (by simp [closureItemVert]) (by simp [closureItemVert]; omega)
        (by simp [closureItemVert])
    have huu : ∀ u' : Fin kU, N.cap (closureItemVert kU kF u) (closureItemVert kU kF u') = 0 :=
      fun u' ↦ closureNetwork_cap_eq_zero_of_other kU kF wU pen hit
        (by simp [closureItemVert]) (by simp [closureItemVert])
        (by simp [closureItemVert])
    simp only [hsS, htS, hu1, huu, ite_self, Finset.sum_const_zero, zero_add,
      not_true_eq_false, and_false, ↓reduceIte]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show N.cap (closureItemVert kU kF u) (closureSetVert kU kF m) =
        if hit u m = true then closureBigCap wU else 0 from
      closureNetwork_cap_item_set kU kF wU pen hit u m]
    by_cases h1 : closureItemVert kU kF u ∈ S <;>
      by_cases h2 : closureSetVert kU kF m ∉ S <;>
      by_cases h3 : hit u m = true <;>
      simp [h1, h2, h3]
  have hrow_m : ∀ m : Fin kF,
      (∑ b : Fin (2 + kU + kF),
        if closureSetVert kU kF m ∈ S ∧ b ∉ S then
          N.cap (closureSetVert kU kF m) b else 0) =
      if closureSetVert kU kF m ∈ S then pen m else 0 := by
    intro m
    rw [hzero_b]
    have hmu : ∀ u : Fin kU, N.cap (closureSetVert kU kF m) (closureItemVert kU kF u) = 0 :=
      fun u ↦ closureNetwork_cap_eq_zero_of_other kU kF wU pen hit
        (by simp [closureSetVert]) (by simp [closureSetVert])
        (by simp [closureItemVert]; omega)
    have hmm : ∀ m' : Fin kF, N.cap (closureSetVert kU kF m) (closureSetVert kU kF m') = 0 :=
      fun m' ↦ closureNetwork_cap_eq_zero_of_other kU kF wU pen hit
        (by simp [closureSetVert]) (by simp [closureSetVert])
        (by simp [closureSetVert]; omega)
    simp only [hsS, htS, hmu, hmm, ite_self, Finset.sum_const_zero, zero_add, add_zero,
      not_true_eq_false, not_false_eq_true, and_false, and_true, ↓reduceIte]
    rw [show N.cap (closureSetVert kU kF m) ⟨1, by omega⟩ = pen m from
      closureNetwork_cap_set_t kU kF wU pen hit m]
  rw [hrow_s, hrow_t, add_zero, Finset.sum_congr rfl (fun u _ ↦ hrow_u u),
    Finset.sum_congr rfl (fun m _ ↦ hrow_m m), ← Finset.sum_filter]
  omega

/-- Exactness of the `s`-`t` min-cut realization: any minimum `s`-`t` cut `A` of `closureNetwork`
yields an exact global maximizer `X* = closureSelectionOfCut wU A` of `closureObjective`, with
optimal value `(∑ u, (wU u).toNat) - cutCapacity A`. -/
theorem closure_max_eq_of_isMinCut (kU kF : ℕ) (wU : Fin kU → ℤ) (pen : Fin kF → ℕ)
    (hit : Fin kU → Fin kF → Bool) {A : Finset (Fin (2 + kU + kF))}
    (hmin : (closureNetwork kU kF wU pen hit).IsMinCut A) :
    (∀ X : Finset (Fin kU),
      closureObjective wU pen hit X ≤
        closureObjective wU pen hit (closureSelectionOfCut wU A)) ∧
    closureObjective wU pen hit (closureSelectionOfCut wU A) =
      (∑ u : Fin kU, ((wU u).toNat : ℤ)) -
        ((closureNetwork kU kF wU pen hit).cutCapacity A : ℤ) := by
  let N := closureNetwork kU kF wU pen hit
  let sV : Fin (2 + kU + kF) := ⟨0, by omega⟩
  let tV : Fin (2 + kU + kF) := ⟨1, by omega⟩
  let Xstar := closureSelectionOfCut wU A
  -- The singleton cut `{s}` has capacity `∑ u, (wU u).toNat < closureBigCap wU`.
  have hsing_cut : N.IsCut {sV} := by
    refine ⟨Finset.mem_singleton_self sV, ?_⟩
    simp only [Finset.mem_singleton]
    intro h
    have := congrArg Fin.val h
    simp [N, closureNetwork, sV] at this
  have hsing_cap : N.cutCapacity {sV} = ∑ u : Fin kU, (wU u).toNat := by
    rw [closureNetwork_cutCapacity kU kF wU pen hit hsing_cut]
    have h1 : Finset.univ.filter (fun u : Fin kU ↦ closureItemVert kU kF u ∉ ({sV} : Finset _)) =
        Finset.univ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, iff_true]
      intro h; have := congrArg Fin.val h; simp [closureItemVert, sV] at this
    have h2 : Finset.univ.filter (fun m : Fin kF ↦ closureSetVert kU kF m ∈ ({sV} : Finset _)) =
        ∅ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Finset.notMem_empty, iff_false]
      intro h; have := congrArg Fin.val h; simp [closureSetVert, sV] at this
    have h3 : ∀ u : Fin kU, closureItemVert kU kF u ∉ ({sV} : Finset _) := by
      intro u h; have := congrArg Fin.val (Finset.mem_singleton.mp h)
      simp [closureItemVert, sV] at this
    rw [h1, h2]
    simp [h3]
  have hA_le_sing : N.cutCapacity A ≤ ∑ u : Fin kU, (wU u).toNat :=
    hsing_cap ▸ hmin.2 {sV} hsing_cut
  -- Hence `A` crosses zero infinite-capacity `item → set` edges.
  have hA_closed : ∀ u : Fin kU, ∀ m : Fin kF,
      closureItemVert kU kF u ∈ A → hit u m = true → closureSetVert kU kF m ∈ A := by
    intro u m huA hhit
    by_contra hmA
    have hge : closureBigCap wU ≤ N.cutCapacity A := by
      rw [closureNetwork_cutCapacity kU kF wU pen hit hmin.1]
      have hterm : closureBigCap wU ≤
          ∑ u' : Fin kU, ∑ m' : Fin kF,
            if closureItemVert kU kF u' ∈ A ∧ closureSetVert kU kF m' ∉ A ∧ hit u' m' = true then
              closureBigCap wU
            else 0 := by
        calc closureBigCap wU
            = (if closureItemVert kU kF u ∈ A ∧ closureSetVert kU kF m ∉ A ∧ hit u m = true then
                closureBigCap wU else 0) := by simp [huA, hmA, hhit]
          _ ≤ ∑ m' : Fin kF,
                if closureItemVert kU kF u ∈ A ∧ closureSetVert kU kF m' ∉ A ∧
                    hit u m' = true then
                  closureBigCap wU else 0 :=
              Finset.single_le_sum
                (f := fun m' : Fin kF ↦
                  if closureItemVert kU kF u ∈ A ∧ closureSetVert kU kF m' ∉ A ∧
                      hit u m' = true then
                    closureBigCap wU else 0)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m)
          _ ≤ ∑ u' : Fin kU, ∑ m' : Fin kF,
                if closureItemVert kU kF u' ∈ A ∧ closureSetVert kU kF m' ∉ A ∧
                    hit u' m' = true then
                  closureBigCap wU else 0 :=
              Finset.single_le_sum
                (f := fun u' : Fin kU ↦ ∑ m' : Fin kF,
                  if closureItemVert kU kF u' ∈ A ∧ closureSetVert kU kF m' ∉ A ∧
                      hit u' m' = true then
                    closureBigCap wU else 0)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
      omega
    rw [closureBigCap] at hge
    omega
  have hA_cap_eq : N.cutCapacity A =
      (∑ u ∈ Finset.univ.filter (fun u : Fin kU ↦ closureItemVert kU kF u ∉ A), (wU u).toNat) +
      (∑ m ∈ Finset.univ.filter (fun m : Fin kF ↦ closureSetVert kU kF m ∈ A), pen m) := by
    rw [closureNetwork_cutCapacity kU kF wU pen hit hmin.1]
    have hzero : (∑ u : Fin kU, ∑ m : Fin kF,
        if closureItemVert kU kF u ∈ A ∧ closureSetVert kU kF m ∉ A ∧ hit u m = true then
          closureBigCap wU else 0) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
      split_ifs with h
      · exact (h.2.1 (hA_closed u m h.1 h.2.2)).elim
      · rfl
    omega
  -- Lower bound: `(∑ u, (wU u).toNat) - cutCapacity A ≤ closureObjective Xstar`.
  have hlow : (∑ u : Fin kU, ((wU u).toNat : ℤ)) - (N.cutCapacity A : ℤ) ≤
      closureObjective wU pen hit Xstar := by
    have hpos_split : (∑ u : Fin kU, ((wU u).toNat : ℤ)) =
        (∑ u ∈ Finset.univ.filter (fun u : Fin kU ↦ closureItemVert kU kF u ∉ A),
          ((wU u).toNat : ℤ)) +
        (∑ u ∈ Xstar, wU u) := by
      have hpart : (∑ u : Fin kU, ((wU u).toNat : ℤ)) =
          (∑ u ∈ Finset.univ.filter (fun u : Fin kU ↦ closureItemVert kU kF u ∉ A),
            ((wU u).toNat : ℤ)) +
          (∑ u ∈ Finset.univ.filter (fun u : Fin kU ↦ closureItemVert kU kF u ∈ A),
            ((wU u).toNat : ℤ)) := by
        rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2)]
        congr 1; ext u; by_cases h : closureItemVert kU kF u ∈ A <;> simp [h]
      rw [hpart]
      congr 1
      rw [Finset.sum_filter, show (∑ u ∈ Xstar, wU u) =
          ∑ u : Fin kU, if 0 < wU u ∧ closureItemVert kU kF u ∈ A then wU u else 0 from
        Finset.sum_filter _ _]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases huA : closureItemVert kU kF u ∈ A
      · by_cases hpos : 0 < wU u
        · simp only [huA, hpos, and_self, ↓reduceIte, Int.toNat_of_nonneg hpos.le]
        · have hle : wU u ≤ 0 := by omega
          have h0 : (wU u).toNat = 0 := Int.toNat_eq_zero.mpr hle
          simp only [huA, hpos, false_and, ↓reduceIte, h0, Nat.cast_zero]
      · simp [huA]
    have hpen_le : (∑ m : Fin kF, if ∃ u ∈ Xstar, hit u m = true then (pen m : ℤ) else 0) ≤
        ∑ m ∈ Finset.univ.filter (fun m : Fin kF ↦ closureSetVert kU kF m ∈ A), (pen m : ℤ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      by_cases hex : ∃ u ∈ Xstar, hit u m = true
      · obtain ⟨u, huX, hhit⟩ := hex
        have huA : closureItemVert kU kF u ∈ A := (Finset.mem_filter.mp huX).2.2
        have hmA : closureSetVert kU kF m ∈ A := hA_closed u m huA hhit
        simp [hmA, show ∃ u ∈ Xstar, hit u m = true from ⟨u, huX, hhit⟩]
      · by_cases hmA : closureSetVert kU kF m ∈ A <;> simp [hex, hmA]
    rw [closureObjective, hA_cap_eq, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, hpos_split]
    linarith
  -- Upper bound: for every `X`, `closureObjective X ≤ (∑ u, (wU u).toNat) - cutCapacity A`.
  have hupp : ∀ X : Finset (Fin kU),
      closureObjective wU pen hit X ≤
        (∑ u : Fin kU, ((wU u).toNat : ℤ)) - (N.cutCapacity A : ℤ) := by
    intro X
    let Xp : Finset (Fin kU) := X.filter fun u ↦ 0 < wU u
    have hX_le_Xp : closureObjective wU pen hit X ≤ closureObjective wU pen hit Xp := by
      rw [closureObjective, closureObjective]
      have hw : ∑ u ∈ X, wU u ≤ ∑ u ∈ Xp, wU u := by
        have hpart : ∑ u ∈ X, wU u =
            (∑ u ∈ X.filter (fun u ↦ 0 < wU u), wU u) +
            (∑ u ∈ X.filter (fun u ↦ ¬ 0 < wU u), wU u) := by
          rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
          congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter]
          exact ⟨fun hu ↦ by by_cases h : 0 < wU u <;> [exact .inl ⟨hu, h⟩; exact .inr ⟨hu, h⟩],
            fun h ↦ h.elim And.left And.left⟩
        have hneg : ∑ u ∈ X.filter (fun u ↦ ¬ 0 < wU u), wU u ≤ 0 :=
          Finset.sum_nonpos fun u hu ↦ by have := (Finset.mem_filter.mp hu).2; omega
        linarith
      have hpen : (∑ m : Fin kF, if ∃ u ∈ Xp, hit u m = true then (pen m : ℤ) else 0) ≤
          ∑ m : Fin kF, if ∃ u ∈ X, hit u m = true then (pen m : ℤ) else 0 := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        by_cases h1 : ∃ u ∈ Xp, hit u m = true
        · obtain ⟨u, hu, hhit⟩ := h1
          have h2 : ∃ u ∈ X, hit u m = true := ⟨u, (Finset.mem_filter.mp hu).1, hhit⟩
          simp [show ∃ u ∈ Xp, hit u m = true from ⟨u, hu, hhit⟩, h2]
        · by_cases h2 : ∃ u ∈ X, hit u m = true <;> simp [h1, h2]
      linarith
    let SX : Finset (Fin (2 + kU + kF)) :=
      {sV} ∪ (Xp.image (closureItemVert kU kF)) ∪
        ((Finset.univ.filter fun m : Fin kF ↦ ∃ u ∈ Xp, hit u m = true).image
          (closureSetVert kU kF))
    have hSX_cut : N.IsCut SX := by
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self sV)), ?_⟩
      simp only [SX, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, not_or]
      refine ⟨⟨fun h ↦ by have := congrArg Fin.val h; simp [N, closureNetwork, sV] at this, ?_⟩, ?_⟩
      · rintro ⟨u, _, hu⟩; have := congrArg Fin.val hu
        simp [N, closureNetwork, closureItemVert] at this; omega
      · rintro ⟨m, _, hm⟩; have := congrArg Fin.val hm
        simp [N, closureNetwork, closureSetVert] at this; omega
    have hu_in_SX : ∀ u : Fin kU, closureItemVert kU kF u ∈ SX ↔ u ∈ Xp := by
      intro u
      simp only [SX, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro ((h | ⟨u', hu', h⟩) | ⟨m, _, h⟩)
        · have := congrArg Fin.val h; simp [closureItemVert, sV] at this
        · have heq : u' = u := Fin.ext
            (by have := congrArg Fin.val h; simp [closureItemVert] at this; omega)
          exact heq ▸ hu'
        · have := congrArg Fin.val h; simp [closureItemVert, closureSetVert] at this; omega
      · intro hu; exact .inl (.inr ⟨u, hu, rfl⟩)
    have hm_in_SX : ∀ m : Fin kF,
        closureSetVert kU kF m ∈ SX ↔ ∃ u ∈ Xp, hit u m = true := by
      intro m
      simp only [SX, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ((h | ⟨u, _, h⟩) | ⟨m', hm', h⟩)
        · have := congrArg Fin.val h; simp [closureSetVert, sV] at this
        · have := congrArg Fin.val h; simp [closureItemVert, closureSetVert] at this; omega
        · have heq : m' = m := Fin.ext
            (by have := congrArg Fin.val h; simp [closureSetVert] at this; omega)
          exact heq ▸ hm'
      · intro hm; exact .inr ⟨m, hm, rfl⟩
    have hSX_cap : N.cutCapacity SX =
        (∑ u ∈ Finset.univ.filter (fun u : Fin kU ↦ u ∉ Xp), (wU u).toNat) +
        (∑ m ∈ Finset.univ.filter (fun m : Fin kF ↦ ∃ u ∈ Xp, hit u m = true), pen m) := by
      rw [closureNetwork_cutCapacity kU kF wU pen hit hSX_cut]
      have hzero : (∑ u : Fin kU, ∑ m : Fin kF,
          if closureItemVert kU kF u ∈ SX ∧ closureSetVert kU kF m ∉ SX ∧ hit u m = true then
            closureBigCap wU else 0) = 0 := by
        refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
        split_ifs with h
        · exact (h.2.1 ((hm_in_SX m).mpr ⟨u, (hu_in_SX u).mp h.1, h.2.2⟩)).elim
        · rfl
      rw [hzero, add_zero]
      simp_rw [hu_in_SX, hm_in_SX]
    have hA_le_SX : (N.cutCapacity A : ℤ) ≤ (N.cutCapacity SX : ℤ) :=
      Nat.cast_le.mpr (hmin.2 SX hSX_cut)
    have hXp_split : (∑ u : Fin kU, ((wU u).toNat : ℤ)) =
        (∑ u ∈ Finset.univ.filter (fun u : Fin kU ↦ u ∉ Xp), ((wU u).toNat : ℤ)) +
        (∑ u ∈ Xp, wU u) := by
      have h1 : (∑ u : Fin kU, ((wU u).toNat : ℤ)) =
          (∑ u ∈ Finset.univ.filter (fun u : Fin kU ↦ u ∉ Xp), ((wU u).toNat : ℤ)) +
          (∑ u ∈ Finset.univ.filter (fun u : Fin kU ↦ u ∈ Xp), ((wU u).toNat : ℤ)) := by
        rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2)]
        congr 1; ext u; by_cases h : u ∈ Xp <;> simp [h]
      rw [h1]
      congr 1
      have hf : Finset.univ.filter (fun u : Fin kU ↦ u ∈ Xp) = Xp := by ext u; simp
      rw [hf]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hpos : 0 < wU u := (Finset.mem_filter.mp hu).2
      exact Int.toNat_of_nonneg hpos.le
    have hpen_eq : (∑ m ∈ Finset.univ.filter (fun m : Fin kF ↦ ∃ u ∈ Xp, hit u m = true),
        (pen m : ℤ)) =
        ∑ m : Fin kF, if ∃ u ∈ Xp, hit u m = true then (pen m : ℤ) else 0 :=
      Finset.sum_filter _ _
    have hSX_obj : (∑ u : Fin kU, ((wU u).toNat : ℤ)) - (N.cutCapacity SX : ℤ) =
        closureObjective wU pen hit Xp := by
      rw [closureObjective, hSX_cap, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, hXp_split, hpen_eq]
      linarith
    linarith
  refine ⟨fun X ↦ (hupp X).trans hlow, le_antisymm (hupp Xstar) hlow⟩

end ClosureMinCut

end Papers.arxiv_2604_20457
