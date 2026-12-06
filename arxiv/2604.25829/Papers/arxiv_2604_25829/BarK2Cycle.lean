module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Hilal Hama Karim, "Induced
   planar Turán numbers", arXiv:2604.25829, https://arxiv.org/abs/2604.25829. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25829.Defs
public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Topology.JordanCurve.PlanarGraph.Models
import Mathlib.Topology.MetricSpace.Basic

/-!
# Planar Triangulation Family $\overline{K}_2 + C_{n-2}$

Formalizes the $K_4$-free planar triangulation family $\overline{K}_2 + C_m$ (`m = n - 2 ≥ 3`,
$K_4$-free whenever `m ≥ 4`, i.e., `n ≥ 6`) from Section 1 (`main.tex:231`) and Sections 3–4
(`main.tex:603, 1205`) of `arXiv:2604.25829`, proved planar via a Möbius inversion of a planar
star-and-cycle drawing in `ℂ`.

## Main declarations

* `joinBarK2Cycle`, `joinBarK2Cycle_ncard_edgeSet`, `cliqueFree_four_joinBarK2Cycle`,
  `isTopologicallyPlanar_joinBarK2Cycle`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2604.25829):
* Lines 231, 603, 1205 ($\overline{K}_2 + C_{n-2}$): `joinBarK2Cycle`,
  `joinBarK2Cycle_ncard_edgeSet`, `cliqueFree_four_joinBarK2Cycle`,
  `isTopologicallyPlanar_joinBarK2Cycle`.
-/

public section

open Complex Equiv SimpleGraph TauCeti

namespace Papers.arxiv_2604_25829

section Helpers

private lemma ncard_edgeSet_join_fin {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).edgeSet.ncard =
      G.edgeSet.ncard + H.edgeSet.ncard + Fintype.card V * Fintype.card W := by
  classical
  rw [← (G.join H).coe_edgeFinset, Set.ncard_coe_finset,
    ← G.coe_edgeFinset, Set.ncard_coe_finset,
    ← H.coe_edgeFinset, Set.ncard_coe_finset]
  exact card_edgeFinset_join

private lemma card_edgeFinset_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).edgeFinset.card = m := by
  classical
  have : NeZero m := ⟨by omega⟩
  have hdeg : ∀ v : Fin m, (cycleGraph m).degree v = 2 := fun v ↦ by
    cases m with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ n =>
        have hmem : (cycleGraph (n + 2)).neighborFinset v = {v - 1, v + 1} := by
          ext w
          rw [mem_neighborFinset, ← mem_neighborSet, cycleGraph_neighborSet, Set.mem_insert_iff,
            Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
        have hne : v - 1 ≠ v + 1 := by
          intro h
          have h1 : (2 : Fin (n + 2)) = 0 := by
            have := congrArg (fun x : Fin (n + 2) ↦ x - v + 1) h
            have hl : (v - 1) - v + 1 = 0 := by abel
            have hr : (v + 1) - v + 1 = (2 : Fin (n + 2)) := by
              change (v + 1) - v + 1 = (1 + 1 : Fin (n + 2))
              abel
            exact (hr.symm.trans this.symm).trans hl
          have hv := congrArg Fin.val h1
          change 2 % (n + 2) = 0 at hv
          rw [Nat.mod_eq_of_lt (by omega)] at hv
          omega
        rw [degree, hmem, Finset.card_pair hne]
  have hsum := (cycleGraph m).sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

private lemma ncard_edgeSet_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).edgeSet.ncard = m := by
  classical
  rw [← (cycleGraph m).coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_cycleGraph hm]

private lemma ncard_edgeSet_bot {V : Type*} : (⊥ : SimpleGraph V).edgeSet.ncard = 0 := by
  simp

end Helpers

section JoinBarK2Cycle

/-- The $K_4$-free planar triangulation $\overline{K}_2 + C_m$ (`m = n - 2 ≥ 3`). -/
@[expose] def joinBarK2Cycle (m : ℕ) : SimpleGraph (Fin 2 ⊕ Fin m) :=
  (⊥ : SimpleGraph (Fin 2)).join (cycleGraph m)

theorem joinBarK2Cycle_def (m : ℕ) :
    joinBarK2Cycle m = (⊥ : SimpleGraph (Fin 2)).join (cycleGraph m) := rfl

instance instDecidableRelJoinBarK2CycleAdj (m : ℕ) : DecidableRel (joinBarK2Cycle m).Adj :=
  instDecidableRelJoinAdj (⊥ : SimpleGraph (Fin 2)) (cycleGraph m)

@[simp]
theorem joinBarK2Cycle_not_adj_inl {m : ℕ} (u v : Fin 2) :
    ¬ (joinBarK2Cycle m).Adj (.inl u) (.inl v) := by
  simp [joinBarK2Cycle_def]

@[simp]
theorem joinBarK2Cycle_adj_inr {m : ℕ} {u v : Fin m} :
    (joinBarK2Cycle m).Adj (.inr u) (.inr v) ↔ (cycleGraph m).Adj u v := by
  simp [joinBarK2Cycle_def]

@[simp]
theorem joinBarK2Cycle_adj_inl_inr {m : ℕ} (u : Fin 2) (v : Fin m) :
    (joinBarK2Cycle m).Adj (.inl u) (.inr v) := trivial

@[simp]
theorem joinBarK2Cycle_adj_inr_inl {m : ℕ} (v : Fin m) (u : Fin 2) :
    (joinBarK2Cycle m).Adj (.inr v) (.inl u) := trivial

theorem joinBarK2Cycle_ncard_edgeSet {m : ℕ} (hm : 3 ≤ m) :
    (joinBarK2Cycle m).edgeSet.ncard = 3 * (m + 2) - 6 := by
  rw [joinBarK2Cycle_def, ncard_edgeSet_join_fin, ncard_edgeSet_bot,
    ncard_edgeSet_cycleGraph hm, Fintype.card_fin, Fintype.card_fin]
  omega

private lemma cycleGraph_cliqueFree_three {m : ℕ} (hm : 4 ≤ m) : (cycleGraph m).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
  have h1 := hs.1 (by simp) (by simp) hab
  have h2 := hs.1 (by simp) (by simp) hac
  have h3 := hs.1 (by simp) (by simp) hbc
  have : NeZero m := ⟨by omega⟩
  have hstep : ∀ {u v : Fin m}, (cycleGraph m).Adj u v →
      u - v = (1 : Fin m) ∨ u - v = -(1 : Fin m) := by
    intro u v huv
    rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with h | h
    · right
      rw [h, sub_add_eq_sub_sub, sub_self, zero_sub]
    · left
      rw [h, add_sub_cancel_left]
  have h1val : (1 : Fin m).val = 1 := by
    change 1 % m = 1; exact Nat.mod_eq_of_lt (by omega)
  have h3val : (3 : Fin m).val = 3 := by
    change 3 % m = 3; exact Nat.mod_eq_of_lt (by omega)
  have h10 : (1 : Fin m) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [h1val, Fin.val_zero] at hv
    omega
  have h30 : (3 : Fin m) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [h3val, Fin.val_zero] at hv
    omega
  have h3eq : (1 : Fin m) + 1 + 1 = 3 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_add, h1val, h3val, Nat.mod_eq_of_lt (by omega : 1 + 1 < m),
      Nat.mod_eq_of_lt (by omega)]
  have hsum : (a - b) + (b - c) + (c - a) = 0 := by
    rw [sub_add_sub_cancel, sub_add_sub_cancel, sub_self]
  rcases hstep h1 with d1 | d1 <;>
    rcases hstep h3 with d2 | d2 <;>
    rcases hstep h2.symm with d3 | d3 <;>
    rw [d1, d2, d3] at hsum
  · exact h30 (h3eq.symm.trans hsum)
  · apply h10
    calc (1 : Fin m) = (1 : Fin m) + 1 + -1 := by abel
      _ = 0 := hsum
  · apply h10
    calc (1 : Fin m) = (1 : Fin m) + -1 + 1 := by abel
      _ = 0 := hsum
  · apply h10
    calc (1 : Fin m) = -((1 : Fin m) + -1 + -1) := by abel
      _ = -0 := congrArg Neg.neg hsum
      _ = 0 := neg_zero
  · apply h10
    calc (1 : Fin m) = -(1 : Fin m) + 1 + 1 := by abel
      _ = 0 := hsum
  · apply h10
    calc (1 : Fin m) = -(-(1 : Fin m) + 1 + -1) := by abel
      _ = -0 := congrArg Neg.neg hsum
      _ = 0 := neg_zero
  · apply h10
    calc (1 : Fin m) = -(-(1 : Fin m) + -1 + 1) := by abel
      _ = -0 := congrArg Neg.neg hsum
      _ = 0 := neg_zero
  · apply h30
    calc (3 : Fin m) = -(-(1 : Fin m) + -1 + -1) := by rw [← h3eq]; abel
      _ = -0 := congrArg Neg.neg hsum
      _ = 0 := neg_zero

theorem cliqueFree_four_joinBarK2Cycle {m : ℕ} (hm : 4 ≤ m) :
    (joinBarK2Cycle m).CliqueFree 4 := by
  have hcf3 : (cycleGraph m).CliqueFree 3 := cycleGraph_cliqueFree_three hm
  intro s hs
  classical
  let sR : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ Sum.inr j ∈ s
  have hs_sub : s.card ≤ (Finset.univ.filter fun a : Fin 2 ↦ Sum.inl a ∈ s).card + sR.card := by
    let sL := Finset.univ.filter fun a : Fin 2 ↦ Sum.inl a ∈ s
    have hmap : s ⊆ sL.image Sum.inl ∪ sR.image Sum.inr := by
      rintro (a | j) hmem
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩)
    calc s.card ≤ (sL.image Sum.inl ∪ sR.image Sum.inr).card := Finset.card_le_card hmap
      _ ≤ (sL.image Sum.inl).card + (sR.image Sum.inr).card := Finset.card_union_le _ _
      _ ≤ sL.card + sR.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
  have hsL_le : (Finset.univ.filter fun a : Fin 2 ↦ Sum.inl a ∈ s).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    by_contra hab
    exact (joinBarK2Cycle_not_adj_inl a b)
      (hs.1 (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 (by simpa using hab))
  have hsR3 : 3 ≤ sR.card := by have := hs.2; omega
  obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq hsR3
  refine hcf3 t ⟨fun x hx y hy hxy ↦ ?_, htcard⟩
  have hx' := (Finset.mem_filter.mp (hts hx)).2
  have hy' := (Finset.mem_filter.mp (hts hy)).2
  exact joinBarK2Cycle_adj_inr.mp (hs.1 hx' hy' (Sum.inr_injective.ne hxy))

private noncomputable def cycPt (m : ℕ) (k : Fin m) : ℂ :=
  (Circle.exp (2 * Real.pi * (k.val : ℝ) / (m : ℝ)) : ℂ)

private noncomputable def cycArc (m : ℕ) (k : Fin m) (t : unitInterval) : ℂ :=
  (Circle.exp (2 * Real.pi * ((k.val : ℝ) + (t : ℝ)) / (m : ℝ)) : ℂ)

private noncomputable def cycPole (m : ℕ) : ℂ :=
  2 * (Circle.exp (Real.pi / (m : ℝ)) : ℂ)

private lemma norm_cycPt (m : ℕ) (k : Fin m) : ‖cycPt m k‖ = 1 :=
  Circle.norm_coe _

private lemma norm_cycArc (m : ℕ) (k : Fin m) (t : unitInterval) : ‖cycArc m k t‖ = 1 :=
  Circle.norm_coe _

private lemma norm_cycPole (m : ℕ) : ‖cycPole m‖ = 2 := by
  rw [cycPole, norm_mul, Circle.norm_coe, mul_one]
  norm_num

private lemma cycArc_zero (m : ℕ) (k : Fin m) : cycArc m k 0 = cycPt m k := by
  simp [cycArc, cycPt]

private lemma cycArc_one {m : ℕ} (hm : 3 ≤ m) (k : Fin m) :
    let _ : NeZero m := ⟨by omega⟩
    cycArc m k 1 = cycPt m (k + 1) := by
  intro _
  dsimp only [cycArc, cycPt]
  have h1r : ((1 : unitInterval) : ℝ) = 1 := rfl
  have h1val : (1 : Fin m).val = 1 := by
    change 1 % m = 1; exact Nat.mod_eq_of_lt (by omega)
  rw [h1r]
  by_cases hk : k.val + 1 < m
  · have hval : (k + 1).val = k.val + 1 := by
      rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hk]
    rw [hval]
    push_cast
    rfl
  · have hkm : k.val + 1 = m := by omega
    have hval : (k + 1).val = 0 := by
      rw [Fin.val_add, h1val, hkm, Nat.mod_self]
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hexp : 2 * Real.pi * ((k.val : ℝ) + 1) / (m : ℝ) = 2 * Real.pi := by
      have hcast : (k.val : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hkm
      rw [hcast, mul_div_cancel_right₀ _ hm0]
    have hcirc : Circle.exp (2 * Real.pi * ((k.val : ℝ) + 1) / (m : ℝ)) =
        Circle.exp (2 * Real.pi * (((k + 1).val : ℝ)) / (m : ℝ)) := by
      rw [hval, Nat.cast_zero, mul_zero, zero_div, Circle.exp_zero, hexp, Circle.exp_two_pi]
    exact congrArg (Subtype.val : Circle → ℂ) hcirc

private lemma cycAngle_mem_Ico {m : ℕ} (hm : 3 ≤ m) (k : Fin m) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * Real.pi * ((k.val : ℝ) + x) / (m : ℝ) ∈ Set.Ico 0 (2 * Real.pi) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  refine ⟨by positivity, (div_lt_iff₀ hm_pos).mpr ?_⟩
  have hk : (k.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast k.isLt
  nlinarith [Real.pi_pos]

private lemma eq_of_cycAngle_eq {m : ℕ} (hm : 3 ≤ m) {x y : ℝ}
    (hx : 2 * Real.pi * x / (m : ℝ) ∈ Set.Ico 0 (2 * Real.pi))
    (hy : 2 * Real.pi * y / (m : ℝ) ∈ Set.Ico 0 (2 * Real.pi))
    (h : (Circle.exp (2 * Real.pi * x / (m : ℝ)) : ℂ) =
      (Circle.exp (2 * Real.pi * y / (m : ℝ)) : ℂ)) : x = y := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have heq := Circle.exp_injOn_Ico (by linarith [Real.pi_pos]) hx hy (Subtype.ext h)
  exact mul_left_cancel₀ (by positivity) ((div_left_inj₀ hm_pos.ne').mp heq)

private lemma ray_ne_cycPole {m : ℕ} (hm : 3 ≤ m) (k : Fin m) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * cycPt m k ≠ cycPole m := by
  intro h
  have hn := congrArg norm h
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_cycPt, mul_one,
    norm_cycPole] at hn
  subst hn
  rw [cycPole, cycPt, show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl] at h
  have hexp : (Circle.exp (2 * Real.pi * (k.val : ℝ) / (m : ℝ)) : ℂ) =
      (Circle.exp (Real.pi / (m : ℝ)) : ℂ) := mul_left_cancel₀ (by norm_num) h
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hpole : Real.pi / (m : ℝ) ∈ Set.Ico 0 (2 * Real.pi) := by
    refine ⟨by positivity, (div_lt_iff₀ hm_pos).mpr ?_⟩
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith [Real.pi_pos]
  have hk_mem : 2 * Real.pi * (k.val : ℝ) / (m : ℝ) ∈ Set.Ico 0 (2 * Real.pi) := by
    simpa using cycAngle_mem_Ico hm k le_rfl zero_lt_one
  have heq := Circle.exp_injOn_Ico (by linarith [Real.pi_pos]) hk_mem hpole (Subtype.ext hexp)
  have halg : 2 * (k.val : ℝ) = 1 := by
    have := (div_left_inj₀ hm_pos.ne').mp heq
    exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  have hint : 2 * k.val = 1 := by exact_mod_cast halg
  omega

private lemma cycPt_ne_cycPole (m : ℕ) (k : Fin m) : cycPt m k ≠ cycPole m := by
  intro h
  have hn := congrArg norm h
  rw [norm_cycPt, norm_cycPole] at hn
  norm_num at hn

private lemma cycArc_ne_cycPole (m : ℕ) (k : Fin m) (t : unitInterval) :
    cycArc m k t ≠ cycPole m := by
  intro h
  have hn := congrArg norm h
  rw [norm_cycArc, norm_cycPole] at hn
  norm_num at hn

private lemma cycPt_inj {m : ℕ} (hm : 3 ≤ m) : Function.Injective (cycPt m) := by
  intro k₁ k₂ h
  have hval : (k₁.val : ℝ) = (k₂.val : ℝ) := by
    simpa using eq_of_cycAngle_eq hm
      (by simpa using cycAngle_mem_Ico hm k₁ le_rfl zero_lt_one)
      (by simpa using cycAngle_mem_Ico hm k₂ le_rfl zero_lt_one) h
  exact Fin.ext (Nat.cast_injective (R := ℝ) hval)

private lemma cycArc_inj {m : ℕ} (hm : 3 ≤ m) (k : Fin m) : Function.Injective (cycArc m k) := by
  intro s t hst
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set a := 2 * Real.pi * (k.val : ℝ) / (m : ℝ)
  set b := 2 * Real.pi * ((k.val : ℝ) + 1) / (m : ℝ)
  have hba : b - a < 2 * Real.pi := by
    have hdiff : b - a = 2 * Real.pi / (m : ℝ) := by dsimp [a, b]; ring
    rw [hdiff, div_lt_iff₀ hm_pos]
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith [Real.pi_pos]
  have hmem : ∀ u : unitInterval,
      2 * Real.pi * ((k.val : ℝ) + (u : ℝ)) / (m : ℝ) ∈ Set.Icc a b := fun u ↦
    ⟨div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos, u.2.1]) hm_pos.le,
      div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos, u.2.2]) hm_pos.le⟩
  have heq := Circle.exp_injOn_Icc hba (hmem s) (hmem t) (Subtype.ext hst)
  have hks : (k.val : ℝ) + (s : ℝ) = (k.val : ℝ) + (t : ℝ) :=
    mul_left_cancel₀ (by positivity) ((div_left_inj₀ hm_pos.ne').mp heq)
  exact Subtype.ext (by linarith)

private lemma cycPt_notMem_cycArc_Ioo {m : ℕ} (hm : 3 ≤ m) (k w : Fin m) :
    cycPt m w ∉ cycArc m k '' Set.Ioo (0 : unitInterval) 1 := by
  rintro ⟨t, ht, htw⟩
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have hkw : (k.val : ℝ) + (t : ℝ) = (w.val : ℝ) := by
    simpa using eq_of_cycAngle_eq hm (cycAngle_mem_Ico hm k ht0.le ht1)
      (by simpa using cycAngle_mem_Ico hm w le_rfl zero_lt_one) htw
  by_cases hle : w.val ≤ k.val
  · have hle' : (w.val : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hle
    linarith
  · have hge' : (k.val : ℝ) + 1 ≤ (w.val : ℝ) := by
      have : k.val + 1 ≤ w.val := by omega
      exact_mod_cast this
    linarith

private lemma disjoint_cycArc_Ioo {m : ℕ} (hm : 3 ≤ m) {i j : Fin m} (hij : i ≠ j) :
    Disjoint (cycArc m i '' Set.Ioo (0 : unitInterval) 1)
      (cycArc m j '' Set.Ioo (0 : unitInterval) 1) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
  have hs0 : (0 : ℝ) < (s : ℝ) := hs.1
  have hs1 : (s : ℝ) < 1 := hs.2
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have hij_eq : (i.val : ℝ) + (s : ℝ) = (j.val : ℝ) + (t : ℝ) :=
    eq_of_cycAngle_eq hm (cycAngle_mem_Ico hm i hs0.le hs1)
      (cycAngle_mem_Ico hm j ht0.le ht1) hst.symm
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hle : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
    linarith
  · have hle : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
    linarith

private noncomputable def mobiusInv (m : ℕ) (z : ℂ) : ℂ :=
  (z - cycPole m)⁻¹

private lemma mobiusInv_injOn {m : ℕ} {z₁ z₂ : ℂ} (_hz₁ : z₁ ≠ cycPole m) (_hz₂ : z₂ ≠ cycPole m)
    (heq : mobiusInv m z₁ = mobiusInv m z₂) : z₁ = z₂ :=
  sub_left_inj.mp (inv_inj.mp heq)

private noncomputable def joinBarK2Vertex (m : ℕ) : Fin 2 ⊕ Fin m → ℂ
  | .inl 0 => mobiusInv m 0
  | .inl 1 => 0
  | .inr k => mobiusInv m (cycPt m k)

private lemma norm_joinBarK2Vertex_inl_zero (m : ℕ) :
    ‖joinBarK2Vertex m (.inl 0)‖ = 1 / 2 := by
  rw [joinBarK2Vertex, mobiusInv, zero_sub, norm_inv, norm_neg, norm_cycPole]
  norm_num

private lemma norm_joinBarK2Vertex_inr (m : ℕ) (k : Fin m) :
    1 / 3 ≤ ‖joinBarK2Vertex m (.inr k)‖ ∧ ‖joinBarK2Vertex m (.inr k)‖ ≤ 1 := by
  rw [joinBarK2Vertex, mobiusInv, norm_inv]
  have h1 : 1 ≤ ‖cycPt m k - cycPole m‖ := by
    have := norm_sub_norm_le (cycPole m) (cycPt m k)
    rw [norm_sub_rev, norm_cycPole, norm_cycPt] at this
    linarith
  have h2 : ‖cycPt m k - cycPole m‖ ≤ 3 := by
    have := norm_add_le (cycPt m k) (-cycPole m)
    rw [← sub_eq_add_neg, norm_neg, norm_cycPt, norm_cycPole] at this
    linarith
  constructor
  · rw [one_div]
    exact inv_anti₀ (by positivity) h2
  · exact inv_le_one_of_one_le₀ h1

private lemma joinBarK2Vertex_injective {m : ℕ} (hm : 3 ≤ m) :
    Function.Injective (joinBarK2Vertex m) := by
  have hpole0 : (0 : ℂ) ≠ cycPole m := by
    intro h0; have hn := congrArg norm h0; rw [norm_zero, norm_cycPole] at hn; norm_num at hn
  rintro (a | i) (b | j) h
  · fin_cases a <;> fin_cases b
    · rfl
    · exfalso
      change joinBarK2Vertex m (.inl 0) = joinBarK2Vertex m (.inl 1) at h
      have hn := congrArg norm h
      rw [norm_joinBarK2Vertex_inl_zero, show joinBarK2Vertex m (.inl 1) = 0 from rfl,
        norm_zero] at hn
      norm_num at hn
    · exfalso
      change joinBarK2Vertex m (.inl 1) = joinBarK2Vertex m (.inl 0) at h
      have hn := congrArg norm h
      rw [norm_joinBarK2Vertex_inl_zero, show joinBarK2Vertex m (.inl 1) = 0 from rfl,
        norm_zero] at hn
      norm_num at hn
    · rfl
  · exfalso
    fin_cases a
    · change joinBarK2Vertex m (.inl 0) = joinBarK2Vertex m (.inr j) at h
      have h0pt : (0 : ℂ) = cycPt m j := mobiusInv_injOn hpole0 (cycPt_ne_cycPole m j) h
      have hn := congrArg norm h0pt
      rw [norm_zero, norm_cycPt] at hn
      norm_num at hn
    · change joinBarK2Vertex m (.inl 1) = joinBarK2Vertex m (.inr j) at h
      have hn := congrArg norm h
      rw [show joinBarK2Vertex m (.inl 1) = 0 from rfl, norm_zero] at hn
      have hge := (norm_joinBarK2Vertex_inr m j).1
      linarith
  · exfalso
    fin_cases b
    · change joinBarK2Vertex m (.inr i) = joinBarK2Vertex m (.inl 0) at h
      have hpt0 : cycPt m i = 0 := mobiusInv_injOn (cycPt_ne_cycPole m i) hpole0 h
      have hn := congrArg norm hpt0
      rw [norm_zero, norm_cycPt] at hn
      norm_num at hn
    · change joinBarK2Vertex m (.inr i) = joinBarK2Vertex m (.inl 1) at h
      have hn := congrArg norm h
      rw [show joinBarK2Vertex m (.inl 1) = 0 from rfl, norm_zero] at hn
      have hge := (norm_joinBarK2Vertex_inr m i).1
      linarith
  · exact congrArg Sum.inr (cycPt_inj hm (mobiusInv_injOn
      (cycPt_ne_cycPole m i) (cycPt_ne_cycPole m j) h))

private noncomputable def innerRayPath {m : ℕ} (hm : 3 ≤ m) (k : Fin m) :
    _root_.Path (joinBarK2Vertex m (.inl 0)) (joinBarK2Vertex m (.inr k)) where
  toFun t := mobiusInv m ((t : ℝ) • cycPt m k)
  continuous_toFun := by
    refine Continuous.inv₀ (by fun_prop) fun t ↦ ?_
    rw [sub_ne_zero, Complex.real_smul]
    by_cases ht0 : (t : ℝ) = 0
    · rw [ht0, Complex.ofReal_zero, zero_mul]
      intro h0
      have hn := congrArg norm h0
      rw [norm_zero, norm_cycPole] at hn
      norm_num at hn
    · exact ray_ne_cycPole hm k (lt_of_le_of_ne t.2.1 (Ne.symm ht0))
  source' := by simp [joinBarK2Vertex]
  target' := by simp [joinBarK2Vertex]

private noncomputable def outerRayPath {m : ℕ} (hm : 3 ≤ m) (k : Fin m) :
    _root_.Path (joinBarK2Vertex m (.inl 1)) (joinBarK2Vertex m (.inr k)) where
  toFun t := (t : ℂ) * (cycPt m k - (t : ℂ) * cycPole m)⁻¹
  continuous_toFun := by
    refine Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) fun t ↦ ?_)
    rw [sub_ne_zero]
    by_cases ht0 : (t : ℝ) = 0
    · rw [ht0, Complex.ofReal_zero, zero_mul]
      intro h0
      have hn := congrArg norm h0
      rw [norm_cycPt, norm_zero] at hn
      norm_num at hn
    · have htpos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      intro heq
      have hmul : (((t : ℝ)⁻¹ : ℝ) : ℂ) * cycPt m k = cycPole m := by
        rw [heq, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ htpos.ne',
          Complex.ofReal_one, one_mul]
      exact ray_ne_cycPole hm k (inv_pos.mpr htpos) hmul
  source' := by simp [joinBarK2Vertex]
  target' := by simp [joinBarK2Vertex, mobiusInv]

private noncomputable def cycleEdgePath {m : ℕ} (hm : 3 ≤ m) [NeZero m] (k : Fin m) :
    _root_.Path (joinBarK2Vertex m (.inr k)) (joinBarK2Vertex m (.inr (k + 1))) where
  toFun t := mobiusInv m (cycArc m k t)
  continuous_toFun := Continuous.inv₀ (by unfold cycArc; fun_prop)
    fun t ↦ sub_ne_zero.mpr (cycArc_ne_cycPole m k t)
  source' := by simp [joinBarK2Vertex, cycArc_zero]
  target' := by
    have h1 := cycArc_one hm k
    simp only [joinBarK2Vertex]
    exact congrArg (mobiusInv m) h1

private lemma outerRayPath_eq_mobiusInv {m : ℕ} (hm : 3 ≤ m) (k : Fin m) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    outerRayPath hm k t = mobiusInv m ((((t : ℝ)⁻¹ : ℝ) : ℂ) * cycPt m k) := by
  have htpos : (0 : ℝ) < (t : ℝ) := ht.1
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htpos.ne'
  change (t : ℂ) * (cycPt m k - (t : ℂ) * cycPole m)⁻¹ =
    ((((t : ℝ)⁻¹ : ℝ) : ℂ) * cycPt m k - cycPole m)⁻¹
  have hden : (((t : ℝ)⁻¹ : ℝ) : ℂ) * cycPt m k - cycPole m =
      ((t : ℂ))⁻¹ * (cycPt m k - (t : ℂ) * cycPole m) := by
    rw [Complex.ofReal_inv, mul_sub, ← mul_assoc, inv_mul_cancel₀ htc, one_mul]
  rw [hden, mul_inv, inv_inv]

private lemma innerRayPath_inj {m : ℕ} (hm : 3 ≤ m) (k : Fin m) :
    Function.Injective (innerRayPath hm k) := by
  intro s t hst
  have hz : ∀ u : unitInterval, (u : ℂ) * cycPt m k ≠ cycPole m := fun u ↦ by
    by_cases hu0 : (u : ℝ) = 0
    · rw [hu0, Complex.ofReal_zero, zero_mul]
      intro h0; have hn := congrArg norm h0; rw [norm_zero, norm_cycPole] at hn; norm_num at hn
    · exact ray_ne_cycPole hm k (lt_of_le_of_ne u.2.1 (Ne.symm hu0))
  have h1 := mobiusInv_injOn (hz s) (hz t) (by simpa [innerRayPath, Complex.real_smul] using hst)
  have hn := congrArg norm h1
  rw [norm_mul, norm_mul, norm_cycPt, mul_one, mul_one,
    Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg s.2.1, Real.norm_of_nonneg t.2.1] at hn
  exact Subtype.ext hn

private lemma outerRayPath_inj {m : ℕ} (hm : 3 ≤ m) (k : Fin m) :
    Function.Injective (outerRayPath hm k) := by
  intro s t hst
  by_cases hs0 : s = 0
  · subst hs0
    by_contra ht0
    have htpos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_ne t.2.1 (Subtype.coe_ne_coe.mpr ht0)
    have hden_ne : cycPt m k - (t : ℂ) * cycPole m ≠ 0 := by
      intro h0
      have hn := congrArg norm (sub_eq_zero.mp h0)
      rw [norm_cycPt, norm_mul, Complex.norm_real, Real.norm_of_nonneg htpos.le,
        norm_cycPole] at hn
      by_cases ht1 : (t : ℝ) = 1
      · rw [ht1] at hn; norm_num at hn
      · have hray := sub_eq_zero.mp h0
        have hmul : (((t : ℝ)⁻¹ : ℝ) : ℂ) * cycPt m k = cycPole m := by
          rw [hray, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ htpos.ne',
            Complex.ofReal_one, one_mul]
        exact ray_ne_cycPole hm k (inv_pos.mpr htpos) hmul
    rw [(outerRayPath hm k).source] at hst
    change (0 : ℂ) = (t : ℂ) * (cycPt m k - (t : ℂ) * cycPole m)⁻¹ at hst
    have hmul : (t : ℂ) * (cycPt m k - (t : ℂ) * cycPole m)⁻¹ = 0 := hst.symm
    rcases mul_eq_zero.mp hmul with htzero | hinvzero
    · exact htpos.ne' (Complex.ofReal_eq_zero.mp htzero)
    · exact hden_ne (inv_eq_zero.mp hinvzero)
  · by_cases ht0 : t = 0
    · subst ht0
      have hspos : (0 : ℝ) < (s : ℝ) := lt_of_le_of_ne s.2.1 (Subtype.coe_ne_coe.mpr hs0).symm
      have hden_ne : cycPt m k - (s : ℂ) * cycPole m ≠ 0 := by
        intro h0
        have hray := sub_eq_zero.mp h0
        have hmul : (((s : ℝ)⁻¹ : ℝ) : ℂ) * cycPt m k = cycPole m := by
          rw [hray, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hspos.ne',
            Complex.ofReal_one, one_mul]
        exact ray_ne_cycPole hm k (inv_pos.mpr hspos) hmul
      rw [(outerRayPath hm k).source] at hst
      change (s : ℂ) * (cycPt m k - (s : ℂ) * cycPole m)⁻¹ = (0 : ℂ) at hst
      rcases mul_eq_zero.mp hst with hszero | hinvzero
      · exact False.elim (hspos.ne' (Complex.ofReal_eq_zero.mp hszero))
      · exact False.elim (hden_ne (inv_eq_zero.mp hinvzero))
    · have hspos : (0 : ℝ) < (s : ℝ) := lt_of_le_of_ne s.2.1 (Subtype.coe_ne_coe.mpr hs0).symm
      have htpos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_ne t.2.1 (Subtype.coe_ne_coe.mpr ht0).symm
      have hden_eq : ∀ u : unitInterval, (0 : ℝ) < (u : ℝ) →
          outerRayPath hm k u = mobiusInv m ((((u : ℝ)⁻¹ : ℝ) : ℂ) * cycPt m k) := by
        intro u hupos
        have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hupos.ne'
        change (u : ℂ) * (cycPt m k - (u : ℂ) * cycPole m)⁻¹ =
          ((((u : ℝ)⁻¹ : ℝ) : ℂ) * cycPt m k - cycPole m)⁻¹
        have hden : (((u : ℝ)⁻¹ : ℝ) : ℂ) * cycPt m k - cycPole m =
            ((u : ℂ))⁻¹ * (cycPt m k - (u : ℂ) * cycPole m) := by
          rw [Complex.ofReal_inv, mul_sub, ← mul_assoc, inv_mul_cancel₀ huc, one_mul]
        rw [hden, mul_inv, inv_inv]
      rw [hden_eq s hspos, hden_eq t htpos] at hst
      have h1 := mobiusInv_injOn (ray_ne_cycPole hm k (inv_pos.mpr hspos))
        (ray_ne_cycPole hm k (inv_pos.mpr htpos)) hst
      have hn := congrArg norm h1
      rw [norm_mul, norm_mul, norm_cycPt, mul_one, mul_one,
        Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hspos.le),
        Real.norm_of_nonneg (inv_nonneg.mpr htpos.le)] at hn
      exact Subtype.ext (inv_inj.mp hn)

private lemma cycleEdgePath_inj {m : ℕ} (hm : 3 ≤ m) [NeZero m] (k : Fin m) :
    Function.Injective (cycleEdgePath hm k) := fun s t hst ↦
  cycArc_inj hm k (mobiusInv_injOn (cycArc_ne_cycPole m k s) (cycArc_ne_cycPole m k t) hst)

private lemma injective_path_symm {x y : ℂ} {α : _root_.Path x y} (hα : Function.Injective α) :
    Function.Injective α.symm := by
  intro s t hst
  have h1 := hα (by simpa [_root_.Path.symm_apply] using hst)
  have hval := congrArg (Subtype.val : unitInterval → ℝ) h1
  dsimp [_root_.Path.symm] at hval
  exact Subtype.ext (by linarith)

private lemma image_Ioo_symm_of_inj {x y : ℂ} (α : _root_.Path x y) :
    α.symm '' Set.Ioo (0 : unitInterval) 1 = α '' Set.Ioo (0 : unitInterval) 1 := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨1 - (t : ℝ), sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩,
      ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨1 - (t : ℝ), sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩,
      ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩, ?_⟩
    dsimp [_root_.Path.symm]
    congr 1
    ext
    dsimp
    ring

theorem isTopologicallyPlanar_joinBarK2Cycle {m : ℕ} (hm : 3 ≤ m) :
    (joinBarK2Cycle m).IsTopologicallyPlanar := by
  have : NeZero m := ⟨by omega⟩
  let ν := joinBarK2Vertex m
  have hν : Function.Injective ν := joinBarK2Vertex_injective hm
  let γ : ∀ ⦃u v : Fin 2 ⊕ Fin m⦄, (joinBarK2Cycle m).Adj u v →
      _root_.Path (ν u) (ν v) := fun u v hadj ↦
    match u, v with
    | .inl a, .inl b => (joinBarK2Cycle_not_adj_inl a b hadj).elim
    | .inl a, .inr k =>
      match a with
      | 0 => innerRayPath hm k
      | 1 => outerRayPath hm k
    | .inr k, .inl a =>
      match a with
      | 0 => (innerRayPath hm k).symm
      | 1 => (outerRayPath hm k).symm
    | .inr i, .inr j =>
      if h : j = i + 1 then
        (cycleEdgePath hm i).cast rfl (congrArg (fun x ↦ ν (.inr x)) h)
      else
        have hi : i = j + 1 :=
          (eq_add_one_or_eq_add_one_of_cycleGraph_adj
            (joinBarK2Cycle_adj_inr.mp hadj)).resolve_left h
        ((cycleEdgePath hm j).symm).cast (congrArg (fun x ↦ ν (.inr x)) hi) rfl
  have hγ_spec : ∀ ⦃u v : Fin 2 ⊕ Fin m⦄ (hadj : (joinBarK2Cycle m).Adj u v),
      Function.Injective (γ hadj) ∧
      ∃ zset : Set ℂ,
        (∀ z ∈ zset, z ≠ cycPole m) ∧
        γ hadj '' Set.Ioo (0 : unitInterval) 1 = mobiusInv m '' zset ∧
        ((∃ k : Fin m, s(u, v) = s(.inl 0, .inr k) ∧
            zset = {z | ∃ r : ℝ, 0 < r ∧ r < 1 ∧ z = (r : ℂ) * cycPt m k}) ∨
         (∃ k : Fin m, s(u, v) = s(.inl 1, .inr k) ∧
            zset = {z | ∃ r : ℝ, 1 < r ∧ z = (r : ℂ) * cycPt m k}) ∨
         (∃ k : Fin m, s(u, v) = s(.inr k, .inr (k + 1)) ∧
            zset = cycArc m k '' Set.Ioo (0 : unitInterval) 1)) := by
    intro u v hadj
    rcases u with a | i <;> rcases v with b | j
    · exact (joinBarK2Cycle_not_adj_inl a b hadj).elim
    · fin_cases a
      · change Function.Injective (innerRayPath hm j) ∧ _
        refine ⟨innerRayPath_inj hm j,
          {z | ∃ r : ℝ, 0 < r ∧ r < 1 ∧ z = (r : ℂ) * cycPt m j},
          ?_, ?_, Or.inl ⟨j, rfl, rfl⟩⟩
        · rintro _ ⟨r, hr0, _, rfl⟩; exact ray_ne_cycPole hm j hr0
        · ext w; constructor
          · rintro ⟨t, ht, rfl⟩
            exact ⟨(t : ℂ) * cycPt m j, ⟨t, ht.1, ht.2, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨r, hr0, hr1, rfl⟩, rfl⟩
            exact ⟨⟨r, hr0.le, hr1.le⟩, ⟨hr0, hr1⟩, rfl⟩
      · change Function.Injective (outerRayPath hm j) ∧ _
        refine ⟨outerRayPath_inj hm j,
          {z | ∃ r : ℝ, 1 < r ∧ z = (r : ℂ) * cycPt m j},
          ?_, ?_, Or.inr (Or.inl ⟨j, rfl, rfl⟩)⟩
        · rintro _ ⟨r, hr1, rfl⟩; exact ray_ne_cycPole hm j (by linarith)
        · ext w; constructor
          · rintro ⟨t, ht, rfl⟩
            refine ⟨(((t : ℝ)⁻¹ : ℝ) : ℂ) * cycPt m j,
              ⟨(t : ℝ)⁻¹, (one_lt_inv₀ ht.1).mpr ht.2, rfl⟩, ?_⟩
            exact (outerRayPath_eq_mobiusInv hm j ht).symm
          · rintro ⟨_, ⟨r, hr1, rfl⟩, rfl⟩
            have hrpos : (0 : ℝ) < r := by linarith
            let t : unitInterval := ⟨r⁻¹, inv_nonneg.mpr hrpos.le, (inv_lt_one_of_one_lt₀ hr1).le⟩
            have ht : t ∈ Set.Ioo (0 : unitInterval) 1 :=
              ⟨inv_pos.mpr hrpos, inv_lt_one_of_one_lt₀ hr1⟩
            refine ⟨t, ht, ?_⟩
            rw [outerRayPath_eq_mobiusInv hm j ht]
            simp [t]
    · fin_cases b
      · change Function.Injective (innerRayPath hm i).symm ∧ _
        refine ⟨injective_path_symm (innerRayPath_inj hm i),
          {z | ∃ r : ℝ, 0 < r ∧ r < 1 ∧ z = (r : ℂ) * cycPt m i},
          ?_, ?_, Or.inl ⟨i, Sym2.eq_swap, rfl⟩⟩
        · rintro _ ⟨r, hr0, _, rfl⟩; exact ray_ne_cycPole hm i hr0
        · rw [image_Ioo_symm_of_inj (innerRayPath hm i)]
          ext w; constructor
          · rintro ⟨t, ht, rfl⟩
            exact ⟨(t : ℂ) * cycPt m i, ⟨t, ht.1, ht.2, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨r, hr0, hr1, rfl⟩, rfl⟩
            exact ⟨⟨r, hr0.le, hr1.le⟩, ⟨hr0, hr1⟩, rfl⟩
      · change Function.Injective (outerRayPath hm i).symm ∧ _
        refine ⟨injective_path_symm (outerRayPath_inj hm i),
          {z | ∃ r : ℝ, 1 < r ∧ z = (r : ℂ) * cycPt m i},
          ?_, ?_, Or.inr (Or.inl ⟨i, Sym2.eq_swap, rfl⟩)⟩
        · rintro _ ⟨r, hr1, rfl⟩; exact ray_ne_cycPole hm i (by linarith)
        · rw [image_Ioo_symm_of_inj (outerRayPath hm i)]
          ext w; constructor
          · rintro ⟨t, ht, rfl⟩
            refine ⟨(((t : ℝ)⁻¹ : ℝ) : ℂ) * cycPt m i,
              ⟨(t : ℝ)⁻¹, (one_lt_inv₀ ht.1).mpr ht.2, rfl⟩, ?_⟩
            exact (outerRayPath_eq_mobiusInv hm i ht).symm
          · rintro ⟨_, ⟨r, hr1, rfl⟩, rfl⟩
            have hrpos : (0 : ℝ) < r := by linarith
            let t : unitInterval := ⟨r⁻¹, inv_nonneg.mpr hrpos.le, (inv_lt_one_of_one_lt₀ hr1).le⟩
            have ht : t ∈ Set.Ioo (0 : unitInterval) 1 :=
              ⟨inv_pos.mpr hrpos, inv_lt_one_of_one_lt₀ hr1⟩
            refine ⟨t, ht, ?_⟩
            rw [outerRayPath_eq_mobiusInv hm i ht]
            simp [t]
    · dsimp only [γ]
      split_ifs with hj
      · subst hj
        refine ⟨cycleEdgePath_inj hm i, cycArc m i '' Set.Ioo (0 : unitInterval) 1,
          fun _ ⟨t, _, h⟩ ↦ h ▸ cycArc_ne_cycPole m i t,
          ?_, Or.inr (Or.inr ⟨i, rfl, rfl⟩)⟩
        ext w; constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨cycArc m i t, ⟨t, ht, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩
      · have hi : i = j + 1 :=
          (eq_add_one_or_eq_add_one_of_cycleGraph_adj
            (joinBarK2Cycle_adj_inr.mp hadj)).resolve_left hj
        subst hi
        refine ⟨injective_path_symm (cycleEdgePath_inj hm j),
          cycArc m j '' Set.Ioo (0 : unitInterval) 1,
          fun _ ⟨t, _, h⟩ ↦ h ▸ cycArc_ne_cycPole m j t,
          ?_, Or.inr (Or.inr ⟨j, Sym2.eq_swap, rfl⟩)⟩
        change (cycleEdgePath hm j).symm '' Set.Ioo (0 : unitInterval) 1 = _
        rw [image_Ioo_symm_of_inj (cycleEdgePath hm j)]
        ext w; constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨cycArc m j t, ⟨t, ht, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩
  have hnorm_lt : ∀ {k : Fin m} {z : ℂ},
      z ∈ ({z | ∃ r : ℝ, 0 < r ∧ r < 1 ∧ z = (r : ℂ) * cycPt m k} : Set ℂ) → ‖z‖ < 1 := by
    rintro k _ ⟨r, hr0, hr1, rfl⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_cycPt, mul_one]
    exact hr1
  have hnorm_gt : ∀ {k : Fin m} {z : ℂ},
      z ∈ ({z | ∃ r : ℝ, 1 < r ∧ z = (r : ℂ) * cycPt m k} : Set ℂ) → 1 < ‖z‖ := by
    rintro k _ ⟨r, hr1, rfl⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_cycPt, mul_one]
    exact hr1
  have hnorm_eq : ∀ {k : Fin m} {z : ℂ},
      z ∈ cycArc m k '' Set.Ioo (0 : unitInterval) 1 → ‖z‖ = 1 := by
    rintro k _ ⟨t, _, rfl⟩; exact norm_cycArc m k t
  refine IsPlanarDrawing.of_unsymmetrized hν γ (fun _ _ hadj ↦ (hγ_spec hadj).1) ?_ ?_
  · intro u v hadj w hw
    obtain ⟨_, zset, hne_pole, himg, hcases⟩ := hγ_spec hadj
    rw [himg] at hw
    obtain ⟨z, hz, hzw⟩ := hw
    have hpole0 : (0 : ℂ) ≠ cycPole m := by
      intro h0; have hn := congrArg norm h0; rw [norm_zero, norm_cycPole] at hn; norm_num at hn
    rcases w with c | k
    · fin_cases c
      · have hz0 : z = 0 := mobiusInv_injOn (hne_pole z hz) hpole0 hzw
        subst hz0
        rcases hcases with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨j, _, rfl⟩
        · rcases hz with ⟨r, hr0, _, hr⟩
          have hn := congrArg norm hr
          rw [norm_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
            norm_cycPt, mul_one] at hn
          linarith
        · rcases hz with ⟨r, hr1, hr⟩
          have hn := congrArg norm hr
          rw [norm_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
            norm_cycPt, mul_one] at hn
          linarith
        · rcases hz with ⟨t, _, ht⟩
          have hn := congrArg norm ht
          rw [norm_cycArc, norm_zero] at hn
          norm_num at hn
      · change mobiusInv m z = (0 : ℂ) at hzw
        have hn := congrArg norm hzw
        rw [norm_zero, mobiusInv, norm_inv, inv_eq_zero, norm_eq_zero, sub_eq_zero] at hn
        exact hne_pole z hz hn
    · have hzk : z = cycPt m k :=
        mobiusInv_injOn (hne_pole z hz) (cycPt_ne_cycPole m k) hzw
      subst hzk
      rcases hcases with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨j, _, rfl⟩
      · have := hnorm_lt hz; rw [norm_cycPt] at this; linarith
      · have := hnorm_gt hz; rw [norm_cycPt] at this; linarith
      · exact cycPt_notMem_cycArc_Ioo hm j k hz
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    obtain ⟨_, zset₁, hne_pole₁, himg₁, hcases₁⟩ := hγ_spec h₁
    obtain ⟨_, zset₂, hne_pole₂, himg₂, hcases₂⟩ := hγ_spec h₂
    rw [himg₁, himg₂]
    refine Set.disjoint_left.mpr fun w ⟨z₁, hz₁, hzw₁⟩ ⟨z₂, hz₂, hzw₂⟩ ↦ ?_
    have hz12 : z₁ = z₂ :=
      mobiusInv_injOn (hne_pole₁ z₁ hz₁) (hne_pole₂ z₂ hz₂) (hzw₁.trans hzw₂.symm)
    subst hz12
    rcases hcases₁ with ⟨k₁, hs₁, rfl⟩ | ⟨k₁, hs₁, rfl⟩ | ⟨k₁, hs₁, rfl⟩ <;>
    rcases hcases₂ with ⟨k₂, hs₂, rfl⟩ | ⟨k₂, hs₂, rfl⟩ | ⟨k₂, hs₂, rfl⟩
    · rcases hz₁ with ⟨r₁, hr1_0, _, rfl⟩
      rcases hz₂ with ⟨r₂, hr2_0, _, hrr⟩
      have hn := congrArg norm hrr
      rw [norm_mul, norm_mul, norm_cycPt, norm_cycPt, mul_one, mul_one,
        Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hr1_0.le, Real.norm_of_nonneg hr2_0.le] at hn
      subst hn
      have hpt := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr1_0.ne') hrr
      have hk : k₁ = k₂ := cycPt_inj hm hpt
      subst hk
      exact hne (hs₁.trans hs₂.symm)
    · have := hnorm_lt hz₁; have := hnorm_gt hz₂; linarith
    · have := hnorm_lt hz₁; have := hnorm_eq hz₂; linarith
    · have := hnorm_gt hz₁; have := hnorm_lt hz₂; linarith
    · rcases hz₁ with ⟨r₁, hr1_1, rfl⟩
      rcases hz₂ with ⟨r₂, hr2_1, hrr⟩
      have hn := congrArg norm hrr
      rw [norm_mul, norm_mul, norm_cycPt, norm_cycPt, mul_one, mul_one,
        Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)] at hn
      subst hn
      have hpt := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith : r₁ ≠ 0)) hrr
      have hk : k₁ = k₂ := cycPt_inj hm hpt
      subst hk
      exact hne (hs₁.trans hs₂.symm)
    · have := hnorm_gt hz₁; have := hnorm_eq hz₂; linarith
    · have := hnorm_eq hz₁; have := hnorm_lt hz₂; linarith
    · have := hnorm_eq hz₁; have := hnorm_gt hz₂; linarith
    · by_cases hk : k₁ = k₂
      · subst hk; exact hne (hs₁.trans hs₂.symm)
      · exact Set.disjoint_left.mp (disjoint_cycArc_Ioo hm hk) hz₁ hz₂

end JoinBarK2Cycle

end Papers.arxiv_2604_25829
