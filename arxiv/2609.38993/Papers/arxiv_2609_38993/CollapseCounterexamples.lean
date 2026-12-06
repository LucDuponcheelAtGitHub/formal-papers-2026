module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saman Farhat, Mehrak Shirkhani,
   "Pair-Defensive Silver Colourings of Hypercubes", arXiv:2609.38993,
   https://arxiv.org/abs/2609.38993. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38993.Basic

import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Counterexamples for Collapse Without Maximum Independent Set

Formalizes the `C_6` and general `C_n` (`n ≥ 6`) counterexamples from Section 2 of
*Pair-Defensive Silver Colourings of Hypercubes*
(`arXiv:2609.38993v1`), showing that the maximum-independent-set hypothesis in
Theorem 2.5 is essential.

## Main declarations

- `Papers.arxiv_2609_38993.cycleSix_counterexample`
- `Papers.arxiv_2609_38993.cycleGraph_counterexample`

## Source correspondence

- Theorem 2.5 counterexample remark (`main.tex` L439–450):
  `cycleSix_counterexample`, `cycleGraph_counterexample`.

## Formalization Notes

None.
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2609_38993

section CollapseCounterexamples

private def cycleCounterColor (n : ℕ) (v : Fin n) : Fin 3 :=
  if v.1 = 0 then 0
  else if v.1 = 1 then 1
  else if v.1 = 2 then 0
  else if v.1 = 3 then 2
  else if v.1 = 4 then 1
  else if v.1 = n - 1 then 2
  else if v.1 = n - 2 then (if (n - 3) % 2 = 1 ∧ n ≠ 7 then 1 else 0)
  else if v.1 % 2 = 1 then 0 else 2

private lemma cycleCounterColor_zero {n : ℕ} (hn : 0 < n) :
    cycleCounterColor n ⟨0, hn⟩ = 0 := by
  simp [cycleCounterColor]

private lemma cycleCounterColor_one {n : ℕ} (hn : 1 < n) :
    cycleCounterColor n ⟨1, hn⟩ = 1 := by
  simp [cycleCounterColor]

private lemma cycleCounterColor_two {n : ℕ} (hn : 2 < n) :
    cycleCounterColor n ⟨2, hn⟩ = 0 := by
  simp [cycleCounterColor]

private lemma cycleCounterColor_three {n : ℕ} (hn : 3 < n) :
    cycleCounterColor n ⟨3, hn⟩ = 2 := by
  simp [cycleCounterColor]

private lemma cycleCounterColor_four {n : ℕ} (hn : 4 < n) :
    cycleCounterColor n ⟨4, hn⟩ = 1 := by
  simp [cycleCounterColor]

private lemma cycleCounterColor_last {n : ℕ} (hn : 6 ≤ n) :
    cycleCounterColor n ⟨n - 1, by omega⟩ = 2 := by
  have h0 : n - 1 ≠ 0 := by omega
  have h1 : n - 1 ≠ 1 := by omega
  have h2 : n - 1 ≠ 2 := by omega
  have h3 : n - 1 ≠ 3 := by omega
  have h4 : n - 1 ≠ 4 := by omega
  simp [cycleCounterColor, h0, h1, h2, h3, h4]

private lemma cycleCounterColor_eq_of_val {n : ℕ} {a : Fin n} (h0 : a.1 ≠ 0) (h1 : a.1 ≠ 1)
    (h2 : a.1 ≠ 2) (h3 : a.1 ≠ 3) (h4 : a.1 ≠ 4) :
    cycleCounterColor n a =
      if a.1 = n - 1 then 2
      else if a.1 = n - 2 then (if (n - 3) % 2 = 1 ∧ n ≠ 7 then 1 else 0)
      else if a.1 % 2 = 1 then 0 else 2 := by
  simp only [cycleCounterColor, h0, h1, h2, h3, h4, ↓reduceIte]

/-- General counterexample to Theorem 2.5 without maximality of `I` on `C_n` for
every `n ≥ 6`: `{0, 3}` gives a `(I, 2, 3)`-defensive silver colouring of `C_n`, while `C_n` is
`2`-regular and connected of order `n > 3`. -/
theorem cycleGraph_counterexample {n : ℕ} (hn : 6 ≤ n) :
    ∃ (I : Set (Fin n)) (c : Fin n → Fin 3),
      IsDefensiveSilver (cycleGraph n) I 2 c ∧
      (cycleGraph n).IsRegularOfDegree 2 ∧
      ¬ ∀ comp : (cycleGraph n).ConnectedComponent,
        Nonempty (comp.toSimpleGraph ≃g completeGraph (Fin 3)) := by
  classical
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  let v3 : Fin n := ⟨3, by omega⟩
  let v4 : Fin n := ⟨4, by omega⟩
  let vm1 : Fin n := ⟨n - 1, by omega⟩
  let Iset : Set (Fin n) := {v0, v3}
  let c := cycleCounterColor n
  have hne03 : v0 ≠ v3 := by simp [v0, v3, Fin.ext_iff]
  have hadj_iff : ∀ u v : Fin n, (cycleGraph n).Adj u v ↔
      u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 ∨ (u.1 = 0 ∧ v.1 = n - 1) ∨
        (u.1 = n - 1 ∧ v.1 = 0) := by
    intro u v
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hm : 3 ≤ m := by omega
    rw [cycleGraph_adj]
    have hsub_one : ∀ a b : Fin (m + 3), (a - b = 1) ↔
        (b.1 + 1 = a.1 ∨ (a.1 = 0 ∧ b.1 = m + 2)) := by
      intro a b
      have ha := a.isLt
      have hb := b.isLt
      have hone : (1 : Fin (m + 3)).val = 1 := rfl
      constructor
      · intro h
        have h1 : a = b + 1 := by
          have := congrArg (· + b) h
          simpa [sub_add_cancel, add_comm] using this
        have hval : a.1 = (b.1 + 1) % (m + 3) := by
          have := congrArg Fin.val h1
          simpa [Fin.add_def, hone] using this
        by_cases hlast : b.1 = m + 2
        · right
          have hmod : (b.1 + 1) % (m + 3) = 0 := by rw [hlast]; exact Nat.mod_self (m + 3)
          exact ⟨hval.trans hmod, hlast⟩
        · left
          have hlt : b.1 + 1 < m + 3 := by omega
          rw [Nat.mod_eq_of_lt hlt] at hval
          exact hval.symm
      · intro h
        have h1 : a = b + 1 := by
          ext
          simp only [Fin.add_def, hone]
          rcases h with h | ⟨ha0, hb1⟩
          · rw [h, Nat.mod_eq_of_lt ha]
          · have hsum : b.1 + 1 = m + 3 := by omega
            rw [hsum, Nat.mod_self, ha0]
        rw [h1, add_sub_cancel_left]
    rw [hsub_one u v, hsub_one v u]
    have hm2 : m + 3 - 1 = m + 2 := by omega
    rw [hm2]
    tauto
  have hc0 : c v0 = 0 := cycleCounterColor_zero (by omega)
  have hc1 : c v1 = 1 := cycleCounterColor_one (by omega)
  have hc2 : c v2 = 0 := cycleCounterColor_two (by omega)
  have hc3 : c v3 = 2 := cycleCounterColor_three (by omega)
  have hc4 : c v4 = 1 := cycleCounterColor_four (by omega)
  have hcm1 : c vm1 = 2 := cycleCounterColor_last hn
  have hprop : (cycleGraph n).IsProperColoring c := by
    intro u v hadj
    rw [hadj_iff] at hadj
    have hcstep : ∀ a b : Fin n, a.1 + 1 = b.1 → c a ≠ c b := by
      intro a b hab
      have ha := a.isLt; have hb := b.isLt
      rcases eq_or_ne a.1 0 with h0 | h0
      · have ha' : a = v0 := Fin.ext h0
        have hb' : b = v1 := Fin.ext (show b.1 = 1 by omega)
        rw [ha', hb', hc0, hc1]; decide
      rcases eq_or_ne a.1 1 with h1 | h1
      · have ha' : a = v1 := Fin.ext h1
        have hb' : b = v2 := Fin.ext (show b.1 = 2 by omega)
        rw [ha', hb', hc1, hc2]; decide
      rcases eq_or_ne a.1 2 with h2 | h2
      · have ha' : a = v2 := Fin.ext h2
        have hb' : b = v3 := Fin.ext (show b.1 = 3 by omega)
        rw [ha', hb', hc2, hc3]; decide
      rcases eq_or_ne a.1 3 with h3 | h3
      · have ha' : a = v3 := Fin.ext h3
        have hb' : b = v4 := Fin.ext (show b.1 = 4 by omega)
        rw [ha', hb', hc3, hc4]; decide
      rcases eq_or_ne a.1 4 with h4 | h4
      · have ha' : a = v4 := Fin.ext h4
        rw [ha', hc4]
        have hb5 : b.1 = 5 := by omega
        have hbne : b.1 ≠ 0 ∧ b.1 ≠ 1 ∧ b.1 ≠ 2 ∧ b.1 ≠ 3 ∧ b.1 ≠ 4 := by omega
        change (1 : Fin 3) ≠ cycleCounterColor n b
        rw [cycleCounterColor_eq_of_val hbne.1 hbne.2.1 hbne.2.2.1 hbne.2.2.2.1 hbne.2.2.2.2]
        by_cases hb_last : b.1 = n - 1
        · simp only [hb_last, ↓reduceIte]; decide
        · simp only [hb_last, ↓reduceIte]
          by_cases hb_pen : b.1 = n - 2
          · have hn7 : n = 7 := by omega
            simp [hb_pen, hn7]
          · have hodd : b.1 % 2 = 1 := by omega
            simp only [hb_pen, hodd, ↓reduceIte]; decide
      · have hane : a.1 ≠ 0 ∧ a.1 ≠ 1 ∧ a.1 ≠ 2 ∧ a.1 ≠ 3 ∧ a.1 ≠ 4 := ⟨h0, h1, h2, h3, h4⟩
        have hbne : b.1 ≠ 0 ∧ b.1 ≠ 1 ∧ b.1 ≠ 2 ∧ b.1 ≠ 3 ∧ b.1 ≠ 4 := by omega
        change cycleCounterColor n a ≠ cycleCounterColor n b
        rw [cycleCounterColor_eq_of_val hane.1 hane.2.1 hane.2.2.1 hane.2.2.2.1 hane.2.2.2.2,
          cycleCounterColor_eq_of_val hbne.1 hbne.2.1 hbne.2.2.1 hbne.2.2.2.1 hbne.2.2.2.2]
        have hpen_ne_last : n - 2 ≠ n - 1 := by omega
        by_cases hb_last : b.1 = n - 1
        · have ha_pen : a.1 = n - 2 := by omega
          simp only [ha_pen, hpen_ne_last, hb_last, ↓reduceIte]
          split_ifs <;> decide
        · by_cases hb_pen : b.1 = n - 2
          · have ha_ant : a.1 = n - 3 := by omega
            have ha_not_last : a.1 ≠ n - 1 := by omega
            have ha_not_pen : a.1 ≠ n - 2 := by omega
            simp only [ha_not_last, ha_not_pen, hb_pen, hpen_ne_last, ↓reduceIte]
            have hn7 : n ≠ 7 := by omega
            by_cases hmod : (n - 3) % 2 = 1
            · have ha_mod : a.1 % 2 = 1 := by omega
              simp only [ha_mod, hmod, ne_eq, hn7, not_false_eq_true, and_self, ↓reduceIte]
              decide
            · have ha_mod : a.1 % 2 ≠ 1 := by omega
              have hnot_cond : ¬ ((n - 3) % 2 = 1 ∧ n ≠ 7) := fun h ↦ hmod h.1
              simp only [ha_mod, hnot_cond, ↓reduceIte]; decide
          · have ha_not_last : a.1 ≠ n - 1 := by omega
            have ha_not_pen : a.1 ≠ n - 2 := by omega
            simp only [ha_not_last, ha_not_pen, hb_last, hb_pen, ↓reduceIte]
            by_cases hpa : a.1 % 2 = 1
            · have hpb : b.1 % 2 ≠ 1 := by omega
              simp only [hpa, hpb, ↓reduceIte]; decide
            · have hpb : b.1 % 2 = 1 := by omega
              simp only [hpa, hpb, ↓reduceIte]; decide
    rcases hadj with h | h | ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
    · exact hcstep u v h
    · exact (hcstep v u h).symm
    · have hu' : u = v0 := Fin.ext hu0
      have hv' : v = vm1 := Fin.ext hv1
      rw [hu', hv', hc0, hcm1]; decide
    · have hu' : u = vm1 := Fin.ext hu1
      have hv' : v = v0 := Fin.ext hv0
      rw [hu', hv', hc0, hcm1]; decide
  have hind : (cycleGraph n).IsIndepSet Iset := by
    intro u hu v hv huv hadj
    rw [hadj_iff] at hadj
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact huv rfl
    · simp only [v0, v3] at hadj; omega
    · simp only [v0, v3] at hadj; omega
    · exact huv rfl
  have hsurj : Surjective c := fun i ↦ by
    fin_cases i
    · exact ⟨v0, hc0⟩
    · exact ⟨v1, hc1⟩
    · exact ⟨v3, hc3⟩
  have hN0_disj : Disjoint ({v0, v1, vm1} : Finset (Fin n)) {v2, v3, v4} := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, v0, v1, vm1, v2, v3, v4]
      at hx1 hx2
    omega
  have hdef : ∀ i : Fin 3, SetDefends (cycleGraph n) Iset 2 (c ⁻¹' {i}) := by
    intro i S hSI _
    let rep0 : Fin n := match i with | 0 => v0 | 1 => v1 | 2 => vm1
    let rep3 : Fin n := match i with | 0 => v2 | 1 => v4 | 2 => v3
    have hrep0_N : rep0 ∈ (cycleGraph n).closedNeighborSet v0 := by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr ((hadj_iff v0 v1).mpr (Or.inl (by simp [v0, v1])))
      · exact Or.inr ((hadj_iff v0 vm1).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    have hrep3_N : rep3 ∈ (cycleGraph n).closedNeighborSet v3 := by
      fin_cases i
      · exact Or.inr ((hadj_iff v3 v2).mpr (Or.inr (Or.inl (by simp [v2, v3]))))
      · exact Or.inr ((hadj_iff v3 v4).mpr (Or.inl (by simp [v3, v4])))
      · exact Or.inl rfl
    have hrep0_c : c rep0 = i := by fin_cases i <;> simp [rep0, hc0, hc1, hcm1]
    have hrep3_c : c rep3 = i := by fin_cases i <;> simp [rep3, hc2, hc4, hc3]
    have hrep_ne : rep0 ≠ rep3 := by
      intro h
      have h0 : rep0 ∈ ({v0, v1, vm1} : Finset (Fin n)) := by
        fin_cases i <;> simp [rep0]
      have h3 : rep3 ∈ ({v2, v3, v4} : Finset (Fin n)) := by
        fin_cases i <;> simp [rep3]
      exact Finset.disjoint_left.mp hN0_disj h0 (h ▸ h3)
    refine ⟨fun x ↦ if hx : x.1 = v0 then ⟨rep0, hrep0_c⟩ else ⟨rep3, hrep3_c⟩, ?_, ?_⟩
    · intro x y hxy
      rcases hSI x.2 with hxv | hxv <;> rcases hSI y.2 with hyv | hyv
      · exact Subtype.ext (hxv.trans hyv.symm)
      · have : rep0 = rep3 := by
          have hval := congrArg Subtype.val hxy
          have hyne : y.1 ≠ v0 := fun h ↦ hne03 (h.symm.trans hyv)
          simpa only [hxv, hyne, ↓reduceDIte] using hval
        exact (hrep_ne this).elim
      · have : rep3 = rep0 := by
          have hval := congrArg Subtype.val hxy
          have hxne : x.1 ≠ v0 := fun h ↦ hne03 (h.symm.trans hxv)
          simpa only [hxne, hyv, ↓reduceDIte] using hval
        exact (hrep_ne this.symm).elim
      · exact Subtype.ext (hxv.trans hyv.symm)
    · intro x
      rcases hSI x.2 with hxv | hxv
      · simp only [hxv, ↓reduceDIte]; exact hxv ▸ hrep0_N
      · have hxne : x.1 ≠ v0 := fun h ↦ hne03 (h.symm.trans hxv)
        simp only [hxne, ↓reduceDIte]; exact hxv ▸ hrep3_N
  refine ⟨Iset, c, ⟨hind, hprop, hsurj, hdef⟩, ?_, ?_⟩
  · intro v
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hm : 3 ≤ m := by omega
    rw [← card_neighborFinset_eq_degree, cycleGraph_neighborFinset]
    have hne : v - 1 ≠ v + 1 := by
      intro h
      have h2 : (1 + 1 : Fin (m + 3)) = 0 := by
        have h' : (v - 1) + 1 = (v + 1) + 1 := congrArg (· + 1) h
        rw [sub_add_cancel, add_assoc] at h'
        exact add_left_cancel (a := v) (h'.symm.trans (add_zero v).symm)
      have hval := congrArg Fin.val h2
      have hone : (1 : Fin (m + 3)).val = 1 := rfl
      have hzero : (0 : Fin (m + 3)).val = 0 := rfl
      simp only [Fin.add_def, hone, hzero] at hval
      rw [Nat.mod_eq_of_lt (by omega)] at hval
      omega
    exact Finset.card_pair hne
  · intro h
    obtain ⟨e⟩ := h ((cycleGraph n).connectedComponentMk v0)
    have hconn : (cycleGraph n).Connected := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact connected_cycleGraph_add_one
    have hsupp : ((cycleGraph n).connectedComponentMk v0).supp = Set.univ := by
      ext v
      simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_univ, iff_true]
      exact hconn v v0
    have hcard : Fintype.card ((cycleGraph n).connectedComponentMk v0) = n := by
      rw [← Nat.card_eq_fintype_card, ← ConnectedComponent.ncard_supp, hsupp]
      simp
    have hcard' := Fintype.card_congr e.toEquiv
    rw [hcard, Fintype.card_fin] at hcard'
    omega

/-- Counterexample to Theorem 2.5 without the maximum-independent-set hypothesis on
`C_6`: two antipodal vertices `{0, 3}` with colouring `(0, 1, 0, 2, 1, 2)` form a
`({0, 3}, 2, 3)`-defensive silver colouring of `C_6`, while `C_6` is `2`-regular and connected of
order `6 ≠ 3`. -/
theorem cycleSix_counterexample :
    IsDefensiveSilver (cycleGraph 6) ({0, 3} : Set (Fin 6)) 2
        (![0, 1, 0, 2, 1, 2] : Fin 6 → Fin 3) ∧
      (cycleGraph 6).IsRegularOfDegree 2 ∧
      ¬ ∀ comp : (cycleGraph 6).ConnectedComponent,
        Nonempty (comp.toSimpleGraph ≃g completeGraph (Fin 3)) := by
  have heq_c : (![0, 1, 0, 2, 1, 2] : Fin 6 → Fin 3) = cycleCounterColor 6 := by
    ext v; fin_cases v <;> decide
  rw [heq_c]
  -- Extract the exact witness constructed in `cycleGraph_counterexample` for `n = 6`.
  obtain ⟨_, _, _, hreg, hnot⟩ := cycleGraph_counterexample (n := 6) (by decide)
  refine ⟨?_, hreg, hnot⟩
  -- Since `cycleGraph_counterexample` constructs `Iset = {0, 3}` and `c = cycleCounterColor 6`:
  have hind : (cycleGraph 6).IsIndepSet ({0, 3} : Set (Fin 6)) := by
    intro x hx y hy hxy hadj
    revert hx hy hxy hadj
    fin_cases x <;> fin_cases y <;> decide
  have hprop : (cycleGraph 6).IsProperColoring (cycleCounterColor 6) := by
    intro x y hadj
    revert hadj
    fin_cases x <;> fin_cases y <;> decide
  have hsurj : Surjective (cycleCounterColor 6) := fun i ↦ by
    fin_cases i
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨3, by decide⟩
  have hdef : ∀ i : Fin 3, SetDefends (cycleGraph 6) ({0, 3} : Set (Fin 6)) 2
      (cycleCounterColor 6 ⁻¹' {i}) := by
    intro i S hSI _
    let rep0 : Fin 6 := match i with | 0 => 0 | 1 => 1 | 2 => 5
    let rep3 : Fin 6 := match i with | 0 => 2 | 1 => 4 | 2 => 3
    have hrep0_c : cycleCounterColor 6 rep0 = i := by fin_cases i <;> decide
    have hrep3_c : cycleCounterColor 6 rep3 = i := by fin_cases i <;> decide
    have hrep_ne : rep0 ≠ rep3 := by fin_cases i <;> decide
    have hrep0_N : rep0 ∈ (cycleGraph 6).closedNeighborSet 0 := by
      rw [mem_closedNeighborSet, cycleGraph_adj]
      fin_cases i <;> decide
    have hrep3_N : rep3 ∈ (cycleGraph 6).closedNeighborSet 3 := by
      rw [mem_closedNeighborSet, cycleGraph_adj]
      fin_cases i <;> decide
    refine ⟨fun x ↦ if x.1 = 0 then ⟨rep0, hrep0_c⟩ else ⟨rep3, hrep3_c⟩, ?_, ?_⟩
    · intro x y hxy
      rcases hSI x.2 with hxv | hxv <;> rcases hSI y.2 with hyv | hyv
      · exact Subtype.ext (hxv.trans hyv.symm)
      · have hval := congrArg Subtype.val hxy
        have hyne : y.1 ≠ 0 := by rw [hyv]; decide
        simp only [hxv, hyne, ↓reduceIte] at hval
        exact (hrep_ne hval).elim
      · have hval := congrArg Subtype.val hxy
        have hxne : x.1 ≠ 0 := by rw [hxv]; decide
        simp only [hxne, hyv, ↓reduceIte] at hval
        exact (hrep_ne hval.symm).elim
      · exact Subtype.ext (hxv.trans hyv.symm)
    · intro x
      rcases hSI x.2 with hxv | hxv
      · simp only [hxv, ↓reduceIte]; exact hxv ▸ hrep0_N
      · have hxne : x.1 ≠ 0 := by rw [hxv]; decide
        simp only [hxne, ↓reduceIte]; exact hxv ▸ hrep3_N
  exact ⟨hind, hprop, hsurj, hdef⟩

end CollapseCounterexamples

end Papers.arxiv_2609_38993

end
