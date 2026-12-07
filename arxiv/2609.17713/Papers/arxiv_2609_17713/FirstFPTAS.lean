module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciccarelli, Fabio Furini, "A tight
   1/3-approximation algorithm and fully polynomial-time approximation schemes for the Colored
   Knapsack Problem", arXiv:2609.17713 (v1), https://arxiv.org/abs/2609.17713v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2609_17713.Defs
public import Papers.arxiv_2609_17713.Structure
public import Papers.arxiv_2609_17713.LPApprox
public import Papers.arxiv_2609_17713.FirstDP

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Order.WithBot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First FPTAS for the Colored Knapsack Problem

This module formalizes Section 5 (Algorithm 5.1 and Proposition 5.1) of Ciccarelli and Furini
(`arXiv:2609.17713v1`), constructing the profit-scaled dynamic programming FPTAS based on
$\mathrm{DP}_1^p$ and proving its feasibility and $(1 - \varepsilon)\mathrm{OPT}$ approximation
guarantee under standard Lean axioms.

## Main declarations

- `ColoredKnapsack.fptasUB`, `ColoredKnapsack.fptasScaleFactor`,
  `ColoredKnapsack.scaledProfit`, `ColoredKnapsack.scaledProfits`,
  `ColoredKnapsack.scaledInstance`: profit scaling $\lambda = \varepsilon \cdot \mathrm{LB} / n$
  and $\hat p_i = \lfloor p_i / \lambda \rfloor$.
- `ColoredKnapsack.fptasZMin`, `ColoredKnapsack.fptasZMax`,
  `ColoredKnapsack.firstFPTASDPTable`, `ColoredKnapsack.fptasTerminalProfits`,
  `ColoredKnapsack.firstFPTASBacktrack`, `ColoredKnapsack.firstFPTASSorted`,
  `ColoredKnapsack.firstFPTAS`: restricted profit window $[z_{\min}, z_{\max}]$, capacity-pruned
  scaled DP table, explicit table backtracking, color-sorting wrapper, and FPTAS solution
  selection (Algorithm 5.1).
- `ColoredKnapsack.firstFPTASBacktrack_mem_and_weight`,
  `ColoredKnapsack.firstFPTASSorted_isFeasible`,
  `ColoredKnapsack.firstFPTASSorted_approx_guarantee`,
  `ColoredKnapsack.firstFPTAS_isFeasible`, `ColoredKnapsack.firstFPTAS_approx_guarantee`,
  `ColoredKnapsack.firstFPTAS_lpLowerBound_approx_guarantee`: backtracking correctness,
  feasibility, and $(1 - \varepsilon)\mathrm{OPT}$ approximation guarantee (Proposition 5.1).

## Source correspondence

- Section 5, Algorithm 5.1 (`manuscript.tex:720-752`):
  `ColoredKnapsack.fptasUB`, `ColoredKnapsack.fptasScaleFactor`,
  `ColoredKnapsack.scaledProfit`, `ColoredKnapsack.fptasZMin`, `ColoredKnapsack.fptasZMax`,
  `ColoredKnapsack.firstFPTASDPTable`, `ColoredKnapsack.firstFPTASBacktrack`,
  `ColoredKnapsack.firstFPTASSorted`, `ColoredKnapsack.firstFPTAS`.
- Proposition 5.1 (`manuscript.tex:756-841`):
  `ColoredKnapsack.firstFPTASBacktrack_mem_and_weight`,
  `ColoredKnapsack.firstFPTASSorted_isFeasible`,
  `ColoredKnapsack.firstFPTASSorted_approx_guarantee`,
  `ColoredKnapsack.firstFPTAS_isFeasible`, `ColoredKnapsack.firstFPTAS_approx_guarantee`, and
  `ColoredKnapsack.firstFPTAS_lpLowerBound_approx_guarantee`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17713

open Finset

namespace ColoredKnapsack

variable {n m : ℕ} (I : ColoredKnapsack n m)

/-- Upper bound $\mathrm{UB} = 3 \cdot \mathrm{LB}$. -/
@[expose] def fptasUB (LB : ℤ) : ℤ :=
  3 * LB

theorem fptasUB_def (LB : ℤ) : fptasUB LB = 3 * LB := by
  unfold fptasUB; rfl

/-- Scaling factor $\lambda = \varepsilon \cdot \mathrm{LB} / n$ (Algorithm 5.1, line 3). -/
@[expose] noncomputable def fptasScaleFactor (n : ℕ) (LB : ℤ) (ε : ℝ) : ℝ :=
  ε * (LB : ℝ) / (n : ℝ)

theorem fptasScaleFactor_def (n : ℕ) (LB : ℤ) (ε : ℝ) :
    fptasScaleFactor n LB ε = ε * (LB : ℝ) / (n : ℝ) := by
  unfold fptasScaleFactor; rfl

/-- Positivity of the scaling factor $\lambda = \varepsilon \cdot \mathrm{LB} / n$ when
$n \ge 1$, $\mathrm{LB} > 0$, and $\varepsilon > 0$. -/
theorem fptasScaleFactor_pos [NeZero n] {LB : ℤ} {ε : ℝ}
    (hLB : 0 < LB) (hε : 0 < ε) :
    0 < fptasScaleFactor n LB ε := by
  unfold fptasScaleFactor
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hLB' : (0 : ℝ) < (LB : ℝ) := Int.cast_pos.mpr hLB
  positivity

/-- Scaled profit $\hat p_i = \lfloor p_i / \lambda \rfloor$ of item $i$. -/
@[expose] noncomputable def scaledProfit (LB : ℤ) (ε : ℝ) (i : Fin n) : ℤ :=
  ⌊(I.profit i : ℝ) / fptasScaleFactor n LB ε⌋

theorem scaledProfit_def (LB : ℤ) (ε : ℝ) (i : Fin n) :
    I.scaledProfit LB ε i = ⌊(I.profit i : ℝ) / fptasScaleFactor n LB ε⌋ := by
  unfold scaledProfit; rfl

/-- Scaled profit vector $\hat p : \mathrm{Fin}\ n \to \mathbb{Z}$. -/
@[expose] noncomputable def scaledProfits (LB : ℤ) (ε : ℝ) : Fin n → ℤ :=
  fun i ↦ I.scaledProfit LB ε i

@[simp]
theorem scaledProfits_apply (LB : ℤ) (ε : ℝ) (i : Fin n) :
    I.scaledProfits LB ε i = I.scaledProfit LB ε i := by
  unfold scaledProfits; rfl

/-- Scaled $\mathrm{ColKP}$ instance obtained by replacing $p$ with $\hat p$. -/
@[expose] noncomputable def scaledInstance (LB : ℤ) (ε : ℝ) : ColoredKnapsack n m :=
  I.withProfit (I.scaledProfits LB ε)

theorem scaledInstance_def (LB : ℤ) (ε : ℝ) :
    I.scaledInstance LB ε = I.withProfit (I.scaledProfits LB ε) := by
  unfold scaledInstance; rfl

/-- Lower endpoint $z_{\min}$ of the scaled profit window (Algorithm 5.1, lines 4–8). -/
@[expose] noncomputable def fptasZMin [NeZero n] (LB : ℤ) (ε : ℝ) : ℤ :=
  if ∀ i : Fin n, 0 ≤ I.profit i then 0
  else ⌊-(n : ℝ) * (I.pMax : ℝ) / fptasScaleFactor n LB ε⌋

theorem fptasZMin_def [NeZero n] (LB : ℤ) (ε : ℝ) :
    I.fptasZMin LB ε =
      (if ∀ i : Fin n, 0 ≤ I.profit i then 0
      else ⌊-(n : ℝ) * (I.pMax : ℝ) / fptasScaleFactor n LB ε⌋) := rfl

theorem fptasZMin_of_forall_nonneg [NeZero n] {LB : ℤ} {ε : ℝ}
    (h : ∀ i : Fin n, 0 ≤ I.profit i) :
    I.fptasZMin LB ε = 0 :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

theorem fptasZMin_of_not_forall_nonneg [NeZero n] {LB : ℤ} {ε : ℝ}
    (h : ¬ ∀ i : Fin n, 0 ≤ I.profit i) :
    I.fptasZMin LB ε = ⌊-(n : ℝ) * (I.pMax : ℝ) / fptasScaleFactor n LB ε⌋ :=
  ite_eq_right_iff.mpr fun hall ↦ absurd hall h

/-- Upper endpoint $z_{\max}$ of the scaled profit window (Algorithm 5.1, lines 4–8). -/
@[expose] noncomputable def fptasZMax [NeZero n] (LB : ℤ) (ε : ℝ) : ℤ :=
  if ∀ i : Fin n, 0 ≤ I.profit i then
    ⌈(fptasUB LB : ℝ) / fptasScaleFactor n LB ε⌉
  else
    ⌈((fptasUB LB : ℝ) + (n : ℝ) * (I.pMax : ℝ)) / fptasScaleFactor n LB ε⌉

theorem fptasZMax_def [NeZero n] (LB : ℤ) (ε : ℝ) :
    I.fptasZMax LB ε =
      (if ∀ i : Fin n, 0 ≤ I.profit i then
        ⌈(fptasUB LB : ℝ) / fptasScaleFactor n LB ε⌉
      else
        ⌈((fptasUB LB : ℝ) + (n : ℝ) * (I.pMax : ℝ)) / fptasScaleFactor n LB ε⌉) := rfl

theorem fptasZMax_of_forall_nonneg [NeZero n] {LB : ℤ} {ε : ℝ}
    (h : ∀ i : Fin n, 0 ≤ I.profit i) :
    I.fptasZMax LB ε = ⌈(fptasUB LB : ℝ) / fptasScaleFactor n LB ε⌉ :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

theorem fptasZMax_of_not_forall_nonneg [NeZero n] {LB : ℤ} {ε : ℝ}
    (h : ¬ ∀ i : Fin n, 0 ≤ I.profit i) :
    I.fptasZMax LB ε =
      ⌈((fptasUB LB : ℝ) + (n : ℝ) * (I.pMax : ℝ)) / fptasScaleFactor n LB ε⌉ :=
  ite_eq_right_iff.mpr fun hall ↦ absurd hall h

/-- Restricted scaled DP table (Algorithm 5.1, line 10): executes `firstDPTable` on the scaled
profits $\hat p_i$, restricted to profit levels $z \in [z_{\min}, z_{\max}]$ and states with
$g \le b$. -/
@[expose] noncomputable def firstFPTASDPTable (I : ColoredKnapsack n m) [NeZero n] (LB : ℤ) (ε : ℝ)
    (i t d a : ℕ) (z : ℤ) : WithTop ℤ :=
  let zmin := I.fptasZMin LB ε
  let zmax := I.fptasZMax LB ε
  match i with
  | 0 =>
    if zmin ≤ z ∧ z ≤ zmax ∧ t = 0 ∧ d = 0 ∧ a = 0 ∧ z = 0 ∧ (0 : ℤ) ≤ I.capacity then
      (0 : WithTop ℤ)
    else ⊤
  | i + 1 =>
    if h : i < n ∧ zmin ≤ z ∧ z ≤ zmax then
      let hi : i < n := h.1
      let idx : Fin n := ⟨i, hi⟩
      let pHat := I.scaledProfit LB ε idx
      let noPack : WithTop ℤ :=
        (Finset.range (i + 1)).inf fun a0 ↦
          if I.resetColorCount i hi a0 = a then I.firstFPTASDPTable LB ε i t d a0 z else ⊤
      let pack : WithTop ℤ :=
        if 1 ≤ t ∧ 1 ≤ a then
          ((Finset.range (i + 1)) ×ˢ (Finset.range (i + 1))).inf fun p ↦
            let a0 := I.resetColorCount i hi p.2
            if a0 + 1 = a ∧ p.1 + firstDPSigma a0 p.1 = d then
              I.firstFPTASDPTable LB ε i (t - 1) p.1 p.2 (z - pHat) +
                (I.weight idx : WithTop ℤ)
            else ⊤
        else ⊤
      let val := min noPack pack
      if val ≤ (I.capacity : WithTop ℤ) then val else ⊤
    else ⊤

private theorem firstFPTASDPTable_le_of_prefix_bounds
    (I : ColoredKnapsack n m) [NeZero n]
    (hmono : Monotone I.color) (LB : ℤ) (ε : ℝ) {S : Finset (Fin n)}
    (hw : I.totalWeight S ≤ I.capacity)
    (hz : ∀ k ≤ n,
      I.fptasZMin LB ε ≤ (I.scaledInstance LB ε).totalProfit (S.filter fun j ↦ j.val < k) ∧
      (I.scaledInstance LB ε).totalProfit (S.filter fun j ↦ j.val < k) ≤ I.fptasZMax LB ε) :
    ∀ k ≤ n,
      let Sk := S.filter fun j ↦ j.val < k
      I.firstFPTASDPTable LB ε k Sk.card (I.maxColorCount Sk) (I.currentColorCount k Sk)
        ((I.scaledInstance LB ε).totalProfit Sk) ≤ (I.totalWeight Sk : WithTop ℤ)
  | 0, _ => by
    have hS0 : (S.filter fun j : Fin n ↦ j.val < 0) = ∅ := by
      ext j
      simp
    have hz0 := hz 0 (Nat.zero_le n)
    rw [hS0, totalProfit_empty] at hz0
    simp only [hS0, Finset.card_empty, maxColorCount_empty, currentColorCount_zero,
      totalProfit_empty, totalWeight_empty, firstFPTASDPTable]
    have hcond : I.fptasZMin LB ε ≤ 0 ∧ (0 : ℤ) ≤ I.fptasZMax LB ε ∧
        (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) ≤ I.capacity :=
      ⟨hz0.1, hz0.2, rfl, rfl, rfl, rfl, le_of_lt I.capacity_pos⟩
    simp [hcond]
  | k + 1, hk_le => by
    have hk : k < n := Nat.lt_of_succ_le hk_le
    have ih := I.firstFPTASDPTable_le_of_prefix_bounds hmono LB ε hw hz k (Nat.le_of_succ_le hk_le)
    dsimp only at ih
    let Sk := S.filter fun j ↦ j.val < k
    let Sk1 := S.filter fun j ↦ j.val < k + 1
    let idx : Fin n := ⟨k, hk⟩
    have hzk1 := hz (k + 1) hk_le
    have hcond : k < n ∧
        I.fptasZMin LB ε ≤ (I.scaledInstance LB ε).totalProfit Sk1 ∧
        (I.scaledInstance LB ε).totalProfit Sk1 ≤ I.fptasZMax LB ε :=
      ⟨hk, hzk1.1, hzk1.2⟩
    have hwt_k1 : (I.totalWeight Sk1 : WithTop ℤ) ≤ (I.capacity : WithTop ℤ) := by
      apply WithTop.coe_le_coe.mpr
      exact le_trans (I.totalWeight_mono (Finset.filter_subset _ S)) hw
    have hpref_k : ∀ j ∈ Sk, j.val < k := fun j hj ↦ (Finset.mem_filter.mp hj).2
    have hcard_k : Sk.card < k + 1 := Nat.lt_succ_of_le (card_le_of_forall_lt hpref_k)
    have hmax_k : I.maxColorCount Sk < k + 1 := by
      have hm : I.maxColorCount Sk ≤ Sk.card := by
        rw [maxColorCount_le_iff]
        intro c
        exact I.colorCount_le_card Sk c
      omega
    have hcur_k : I.currentColorCount k Sk < k + 1 :=
      Nat.lt_of_le_of_lt (I.currentColorCount_le_card k Sk) hcard_k
    by_cases hidx : idx ∈ S
    · have hidx_not_Sk : idx ∉ Sk := by
        simp [Sk, idx]
      have hSk1_eq : Sk1 = insert idx Sk := by
        ext j
        simp only [Sk1, Sk, idx, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hjS, hjlt⟩
          by_cases hjk : j.val = k
          · exact Or.inl (Fin.ext hjk)
          · exact Or.inr ⟨hjS, by omega⟩
        · rintro (rfl | ⟨hjS, hjlt⟩)
          · exact ⟨hidx, Nat.lt_succ_self k⟩
          · exact ⟨hjS, Nat.lt_succ_of_lt hjlt⟩
      have ha0_eq : I.resetColorCount k hk (I.currentColorCount k Sk) =
          I.colorCount Sk (I.color idx) := by
        have h1 := I.currentColorCount_succ_of_monotone hmono hk hpref_k
        rw [I.currentColorCount_succ hk] at h1
        exact h1.symm
      have hcard_eq : Sk1.card = Sk.card + 1 := by
        rw [hSk1_eq, Finset.card_insert_of_notMem hidx_not_Sk]
      have hmax_eq : I.maxColorCount Sk1 =
          I.maxColorCount Sk +
            firstDPSigma (I.resetColorCount k hk (I.currentColorCount k Sk))
              (I.maxColorCount Sk) := by
        rw [hSk1_eq, I.maxColorCount_insert_eq hidx_not_Sk, ha0_eq]
      have hcur_eq : I.currentColorCount (k + 1) Sk1 =
          I.resetColorCount k hk (I.currentColorCount k Sk) + 1 := by
        rw [I.currentColorCount_succ hk, hSk1_eq, I.colorCount_insert_of_eq hidx_not_Sk, ha0_eq]
      have hprof_eq : (I.scaledInstance LB ε).totalProfit Sk =
          (I.scaledInstance LB ε).totalProfit Sk1 - I.scaledProfit LB ε idx := by
        rw [hSk1_eq, (I.scaledInstance LB ε).totalProfit_insert hidx_not_Sk]
        simp [scaledInstance, scaledProfits]
      have hwt_eq : I.totalWeight Sk1 = I.totalWeight Sk + I.weight idx := by
        rw [hSk1_eq, I.totalWeight_insert hidx_not_Sk, add_comm]
      have hstep :
          (if 1 ≤ Sk1.card ∧ 1 ≤ I.currentColorCount (k + 1) Sk1 then
            ((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).inf fun p ↦
              let a0 := I.resetColorCount k hk p.2
              if a0 + 1 = I.currentColorCount (k + 1) Sk1 ∧
                  p.1 + firstDPSigma a0 p.1 = I.maxColorCount Sk1 then
                I.firstFPTASDPTable LB ε k (Sk1.card - 1) p.1 p.2
                    ((I.scaledInstance LB ε).totalProfit Sk1 - I.scaledProfit LB ε idx) +
                  (I.weight idx : WithTop ℤ)
              else ⊤
          else ⊤) ≤ (I.totalWeight Sk1 : WithTop ℤ) := by
        have hpos_cond : 1 ≤ Sk1.card ∧ 1 ≤ I.currentColorCount (k + 1) Sk1 := by omega
        simp only [hpos_cond, and_self, ↓reduceIte]
        have hmem : (I.maxColorCount Sk, I.currentColorCount k Sk) ∈
            Finset.range (k + 1) ×ˢ Finset.range (k + 1) :=
          Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr hmax_k, Finset.mem_range.mpr hcur_k⟩
        apply Finset.inf_le_of_le hmem
        have hinner :
            I.resetColorCount k hk (I.currentColorCount k Sk) + 1 =
              I.currentColorCount (k + 1) Sk1 ∧
            I.maxColorCount Sk +
              firstDPSigma (I.resetColorCount k hk (I.currentColorCount k Sk))
                (I.maxColorCount Sk) = I.maxColorCount Sk1 :=
          ⟨hcur_eq.symm, hmax_eq.symm⟩
        simp only [hinner, and_self, ↓reduceIte, hcard_eq, Nat.add_sub_cancel, ← hprof_eq,
          hwt_eq, WithTop.coe_add]
        exact add_le_add_left ih _
      have hval_le : min
          ((Finset.range (k + 1)).inf fun a0 ↦
            if I.resetColorCount k hk a0 = I.currentColorCount (k + 1) Sk1 then
              I.firstFPTASDPTable LB ε k Sk1.card (I.maxColorCount Sk1) a0
                ((I.scaledInstance LB ε).totalProfit Sk1)
            else ⊤)
          (if 1 ≤ Sk1.card ∧ 1 ≤ I.currentColorCount (k + 1) Sk1 then
            ((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).inf fun p ↦
              let a0 := I.resetColorCount k hk p.2
              if a0 + 1 = I.currentColorCount (k + 1) Sk1 ∧
                  p.1 + firstDPSigma a0 p.1 = I.maxColorCount Sk1 then
                I.firstFPTASDPTable LB ε k (Sk1.card - 1) p.1 p.2
                    ((I.scaledInstance LB ε).totalProfit Sk1 - I.scaledProfit LB ε idx) +
                  (I.weight idx : WithTop ℤ)
              else ⊤
          else ⊤) ≤ (I.totalWeight Sk1 : WithTop ℤ) :=
        min_le_of_right_le hstep
      dsimp only [Sk1] at hcond
      simp only [firstFPTASDPTable, hcond, and_self, ↓reduceDIte]
      have hcap : _ ≤ (I.capacity : WithTop ℤ) := le_trans hval_le hwt_k1
      rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hcap hnot)]
      exact hval_le
    · have hSk1_eq : Sk1 = Sk := by
        ext j
        simp only [Sk1, Sk, Finset.mem_filter]
        constructor
        · rintro ⟨hjS, hjlt⟩
          have hjk : j.val ≠ k := by
            intro h
            have heq : j = idx := Fin.ext h
            subst heq
            exact hidx hjS
          exact ⟨hjS, by omega⟩
        · rintro ⟨hjS, hjlt⟩
          exact ⟨hjS, Nat.lt_succ_of_lt hjlt⟩
      have hcur_eq : I.currentColorCount (k + 1) Sk =
          I.resetColorCount k hk (I.currentColorCount k Sk) :=
        I.currentColorCount_succ_of_monotone hmono hk hpref_k
      have hstep :
          ((Finset.range (k + 1)).inf fun a0 ↦
            if I.resetColorCount k hk a0 = I.currentColorCount (k + 1) Sk then
              I.firstFPTASDPTable LB ε k Sk.card (I.maxColorCount Sk) a0
                ((I.scaledInstance LB ε).totalProfit Sk)
            else ⊤) ≤ (I.totalWeight Sk : WithTop ℤ) := by
        apply Finset.inf_le_of_le (Finset.mem_range.mpr hcur_k)
        simp only [hcur_eq, ↓reduceIte]
        exact ih
      have hval_le : min
          ((Finset.range (k + 1)).inf fun a0 ↦
            if I.resetColorCount k hk a0 = I.currentColorCount (k + 1) Sk1 then
              I.firstFPTASDPTable LB ε k Sk1.card (I.maxColorCount Sk1) a0
                ((I.scaledInstance LB ε).totalProfit Sk1)
            else ⊤)
          (if 1 ≤ Sk1.card ∧ 1 ≤ I.currentColorCount (k + 1) Sk1 then
            ((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).inf fun p ↦
              let a0 := I.resetColorCount k hk p.2
              if a0 + 1 = I.currentColorCount (k + 1) Sk1 ∧
                  p.1 + firstDPSigma a0 p.1 = I.maxColorCount Sk1 then
                I.firstFPTASDPTable LB ε k (Sk1.card - 1) p.1 p.2
                    ((I.scaledInstance LB ε).totalProfit Sk1 - I.scaledProfit LB ε idx) +
                  (I.weight idx : WithTop ℤ)
              else ⊤
          else ⊤) ≤ (I.totalWeight Sk1 : WithTop ℤ) := by
        rw [hSk1_eq]
        exact min_le_of_left_le hstep
      dsimp only [Sk1] at hcond
      simp only [firstFPTASDPTable, hcond, and_self, ↓reduceDIte]
      have hcap : _ ≤ (I.capacity : WithTop ℤ) := le_trans hval_le hwt_k1
      rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hcap hnot)]
      exact hval_le

/-- Feasible scaled profit levels at stage $n$ of `firstFPTASDPTable` (Algorithm 5.1, line 11). -/
@[expose] noncomputable def fptasTerminalProfits [NeZero n] (LB : ℤ) (ε : ℝ) : Finset ℤ :=
  (Finset.Icc (I.fptasZMin LB ε) (I.fptasZMax LB ε)).filter fun z ↦
    ∃ t ≤ n, ∃ d ≤ n, ∃ a ≤ n, 2 * d ≤ t + 1 ∧
      I.firstFPTASDPTable LB ε n t d a z ≤ (I.capacity : WithTop ℤ)

/-- Explicit backtracking over `firstFPTASDPTable` to recover a subset realizing a finite DP
state $(i, t, d, a, z)$ (Algorithm 5.1, `manuscript.tex:747-750`). -/
@[expose] noncomputable def firstFPTASBacktrack (I : ColoredKnapsack n m) [NeZero n]
    (LB : ℤ) (ε : ℝ) :
    ℕ → ℕ → ℕ → ℕ → ℤ → Finset (Fin n)
  | 0, _, _, _, _ => ∅
  | i + 1, t, d, a, z =>
    if h : i < n ∧ I.fptasZMin LB ε ≤ z ∧ z ≤ I.fptasZMax LB ε then
      let hi : i < n := h.1
      let idx : Fin n := ⟨i, hi⟩
      let target := I.firstFPTASDPTable LB ε (i + 1) t d a z
      match (List.range (i + 1)).find? fun a0 ↦
          decide (I.resetColorCount i hi a0 = a ∧
            I.firstFPTASDPTable LB ε i t d a0 z = target) with
      | some a0 => I.firstFPTASBacktrack LB ε i t d a0 z
      | none =>
        if 1 ≤ t ∧ 1 ≤ a then
          match ((List.range (i + 1)).product (List.range (i + 1))).find? fun p ↦
              let a0 := I.resetColorCount i hi p.2
              decide (a0 + 1 = a ∧ p.1 + firstDPSigma a0 p.1 = d ∧
                I.firstFPTASDPTable LB ε i (t - 1) p.1 p.2
                  (z - I.scaledProfit LB ε idx) + (I.weight idx : WithTop ℤ) = target) with
          | some p =>
            insert idx
              (I.firstFPTASBacktrack LB ε i (t - 1) p.1 p.2 (z - I.scaledProfit LB ε idx))
          | none => ∅
        else ∅
    else ∅

/-- Any finite state in `firstFPTASDPTable` produces a realizing subset via `firstFPTASBacktrack`
whose total weight is at most the table value. -/
theorem firstFPTASBacktrack_mem_and_weight (I : ColoredKnapsack n m) [NeZero n]
    (hmono : Monotone I.color) (LB : ℤ) (ε : ℝ) :
    ∀ (i t d a : ℕ) (z : ℤ),
      I.firstFPTASDPTable LB ε i t d a z < ⊤ →
      I.firstFPTASBacktrack LB ε i t d a z ∈ (I.scaledInstance LB ε).firstDPStates i t d a z ∧
        (I.totalWeight (I.firstFPTASBacktrack LB ε i t d a z) : WithTop ℤ) ≤
          I.firstFPTASDPTable LB ε i t d a z
  | 0, t, d, a, z, hlt => by
    simp only [firstFPTASDPTable] at hlt ⊢
    split_ifs at hlt with h0
    · have h0' := h0
      obtain ⟨_, _, rfl, rfl, rfl, rfl, _⟩ := h0
      simp only [firstFPTASBacktrack, mem_firstDPStates_iff, totalWeight_empty]
      refine ⟨by simp, ?_⟩
      simp [h0']
    · exact absurd hlt (lt_irrefl _)
  | i + 1, t, d, a, z, hlt => by
    by_cases h : i < n ∧ I.fptasZMin LB ε ≤ z ∧ z ≤ I.fptasZMax LB ε
    · have hi : i < n := h.1
      have ih := I.firstFPTASBacktrack_mem_and_weight hmono LB ε i
      let idx : Fin n := ⟨i, hi⟩
      let target := I.firstFPTASDPTable LB ε (i + 1) t d a z
      let noPack : WithTop ℤ :=
        (Finset.range (i + 1)).inf fun a0 ↦
          if I.resetColorCount i hi a0 = a then I.firstFPTASDPTable LB ε i t d a0 z else ⊤
      let pack : WithTop ℤ :=
        if 1 ≤ t ∧ 1 ≤ a then
          ((Finset.range (i + 1)) ×ˢ (Finset.range (i + 1))).inf fun p ↦
            let a0 := I.resetColorCount i hi p.2
            if a0 + 1 = a ∧ p.1 + firstDPSigma a0 p.1 = d then
              I.firstFPTASDPTable LB ε i (t - 1) p.1 p.2 (z - I.scaledProfit LB ε idx) +
                (I.weight idx : WithTop ℤ)
            else ⊤
        else ⊤
      have hval_cap : min noPack pack ≤ (I.capacity : WithTop ℤ) := by
        by_contra hncap
        have htop : I.firstFPTASDPTable LB ε (i + 1) t d a z = ⊤ := by
          simp only [firstFPTASDPTable, h]
          exact ite_eq_right_iff.mpr fun hle ↦ absurd hle hncap
        rw [htop] at hlt
        exact lt_irrefl _ hlt
      have htarget : target = min noPack pack := by
        simp only [target, firstFPTASDPTable, h, noPack, pack, idx]
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd hval_cap hnot
      let p1 : ℕ → Bool := fun a0 ↦
        decide (I.resetColorCount i hi a0 = a ∧ I.firstFPTASDPTable LB ε i t d a0 z = target)
      let p2 : ℕ × ℕ → Bool := fun p ↦
        let a0 := I.resetColorCount i hi p.2
        decide (a0 + 1 = a ∧ p.1 + firstDPSigma a0 p.1 = d ∧
          I.firstFPTASDPTable LB ε i (t - 1) p.1 p.2 (z - I.scaledProfit LB ε idx) +
            (I.weight idx : WithTop ℤ) = target)
      cases hfind1 : (List.range (i + 1)).find? p1 with
      | some a0 =>
        have hspec := List.find?_some hfind1
        simp only [p1, decide_eq_true_eq] at hspec
        obtain ⟨ha0_reset, htab_eq⟩ := hspec
        have hlt_prev : I.firstFPTASDPTable LB ε i t d a0 z < ⊤ := by
          dsimp only [target] at htab_eq
          exact htab_eq ▸ hlt
        obtain ⟨hS_mem, hS_wt⟩ := ih t d a0 z hlt_prev
        rw [mem_firstDPStates_iff] at hS_mem
        obtain ⟨hpref, hcard, hmax, hcur, hprof⟩ := hS_mem
        have hbt : I.firstFPTASBacktrack LB ε (i + 1) t d a z =
            I.firstFPTASBacktrack LB ε i t d a0 z := by
          simp only [firstFPTASBacktrack, h]
          change (match (List.range (i + 1)).find? p1 with
            | some a0 => I.firstFPTASBacktrack LB ε i t d a0 z
            | none => _) = _
          rw [hfind1]
        rw [hbt]
        refine ⟨?_, le_trans hS_wt (le_of_eq htab_eq)⟩
        rw [mem_firstDPStates_iff]
        refine ⟨fun j hj ↦ Nat.lt_succ_of_lt (hpref j hj), hcard, hmax, ?_, hprof⟩
        rw [I.scaledInstance_def, I.withProfit_currentColorCount]
        rw [I.scaledInstance_def, I.withProfit_currentColorCount] at hcur
        rw [I.currentColorCount_succ_of_monotone hmono hi hpref]
        exact ha0_reset ▸ congrArg (I.resetColorCount i hi) hcur
      | none =>
        have hno_ne : noPack ≠ target := by
          intro hno_eq
          have hne_rng : (Finset.range (i + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
          obtain ⟨a0, ha0_mem, ha0_min⟩ :=
            Finset.exists_min_image (Finset.range (i + 1))
              (fun x ↦ if I.resetColorCount i hi x = a then
                I.firstFPTASDPTable LB ε i t d x z else ⊤)
              hne_rng
          have hno_val : noPack =
              if I.resetColorCount i hi a0 = a then
                I.firstFPTASDPTable LB ε i t d a0 z else ⊤ :=
            le_antisymm (Finset.inf_le ha0_mem) (Finset.le_inf ha0_min)
          rw [hno_eq] at hno_val
          have hlt_val : (if I.resetColorCount i hi a0 = a then
              I.firstFPTASDPTable LB ε i t d a0 z else ⊤) < ⊤ := hno_val ▸ hlt
          by_cases ha0_reset : I.resetColorCount i hi a0 = a
          · simp only [ha0_reset, ↓reduceIte] at hlt_val hno_val
            have hmem_list : a0 ∈ List.range (i + 1) :=
              List.mem_range.mpr (Finset.mem_range.mp ha0_mem)
            have hfalse := (List.find?_eq_none.mp hfind1) a0 hmem_list
            simp only [p1, decide_eq_true_eq] at hfalse
            exact hfalse ⟨ha0_reset, hno_val.symm⟩
          · simp only [ha0_reset, ↓reduceIte] at hlt_val
            exact lt_irrefl _ hlt_val
        have hpack_eq : pack = target := by
          rcases min_choice noPack pack with hmin | hmin
          · exact absurd (htarget.trans hmin).symm hno_ne
          · exact (htarget.trans hmin).symm
        have hpack_lt : pack < ⊤ := hpack_eq ▸ hlt
        have hcond : 1 ≤ t ∧ 1 ≤ a := by
          by_contra hnc
          simp only [pack, hnc, ↓reduceIte] at hpack_lt
          exact lt_irrefl _ hpack_lt
        have hprod_ne : ((Finset.range (i + 1)) ×ˢ (Finset.range (i + 1))).Nonempty :=
          ⟨(0, 0), Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩⟩
        let f2 : ℕ × ℕ → WithTop ℤ := fun p ↦
          let a0 := I.resetColorCount i hi p.2
          if a0 + 1 = a ∧ p.1 + firstDPSigma a0 p.1 = d then
            I.firstFPTASDPTable LB ε i (t - 1) p.1 p.2 (z - I.scaledProfit LB ε idx) +
              (I.weight idx : WithTop ℤ)
          else ⊤
        obtain ⟨p0, hp0_mem, hp0_min⟩ :=
          Finset.exists_min_image ((Finset.range (i + 1)) ×ˢ (Finset.range (i + 1))) f2 hprod_ne
        have hpack_val : pack = f2 p0 := by
          simp only [pack, hcond, and_self, ↓reduceIte]
          exact le_antisymm (Finset.inf_le hp0_mem) (Finset.le_inf hp0_min)
        rw [hpack_eq] at hpack_val
        have hf2_lt : f2 p0 < ⊤ := hpack_val ▸ hlt
        have hp0_cond : let a0 := I.resetColorCount i hi p0.2
            a0 + 1 = a ∧ p0.1 + firstDPSigma a0 p0.1 = d := by
          by_contra hnc
          simp only [f2, hnc, ↓reduceIte] at hf2_lt
          exact lt_irrefl _ hf2_lt
        have hf2_eq : I.firstFPTASDPTable LB ε i (t - 1) p0.1 p0.2
              (z - I.scaledProfit LB ε idx) + (I.weight idx : WithTop ℤ) = target := by
          have := hpack_val.symm
          dsimp only [f2] at this
          simpa only [hp0_cond, and_self, ↓reduceIte] using this
        have hp0_list : p0 ∈ (List.range (i + 1)).product (List.range (i + 1)) := by
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp0_mem
          exact List.mem_product.mpr ⟨List.mem_range.mpr hp0_mem.1, List.mem_range.mpr hp0_mem.2⟩
        have hfind2_ne : ((List.range (i + 1)).product (List.range (i + 1))).find? p2 ≠ none := by
          intro hnone
          have hfalse := (List.find?_eq_none.mp hnone) p0 hp0_list
          simp only [p2, decide_eq_true_eq] at hfalse
          exact hfalse ⟨hp0_cond.1, hp0_cond.2, hf2_eq⟩
        cases hfind2 : ((List.range (i + 1)).product (List.range (i + 1))).find? p2 with
        | none => exact absurd hfind2 hfind2_ne
        | some p =>
          have hspec2 := List.find?_some hfind2
          simp only [p2, decide_eq_true_eq] at hspec2
          obtain ⟨ha0_eq, hd0_eq, htab_eq⟩ := hspec2
          have hlt_prev : I.firstFPTASDPTable LB ε i (t - 1) p.1 p.2
              (z - I.scaledProfit LB ε idx) < ⊤ := by
            by_contra hnot
            rw [not_lt, top_le_iff] at hnot
            have htop_eq : I.firstFPTASDPTable LB ε i (t - 1) p.1 p.2
                (z - I.scaledProfit LB ε idx) + (I.weight idx : WithTop ℤ) = ⊤ := by
              rw [hnot, WithTop.top_add]
            rw [htop_eq] at htab_eq
            exact lt_irrefl _ (htab_eq ▸ hlt)
          obtain ⟨hS_mem, hS_wt⟩ := ih (t - 1) p.1 p.2 (z - I.scaledProfit LB ε idx) hlt_prev
          rw [mem_firstDPStates_iff] at hS_mem
          obtain ⟨hpref, hcard, hmax, hcur, hprof⟩ := hS_mem
          have hidx_not_S : idx ∉
              I.firstFPTASBacktrack LB ε i (t - 1) p.1 p.2 (z - I.scaledProfit LB ε idx) := by
            intro hmem
            have := hpref idx hmem
            dsimp only [idx] at this
            omega
          let S := I.firstFPTASBacktrack LB ε i (t - 1) p.1 p.2 (z - I.scaledProfit LB ε idx)
          have ha_cur : I.resetColorCount i hi p.2 = I.colorCount S (I.color idx) := by
            have hcur' : I.currentColorCount i S = p.2 := by
              simpa [I.scaledInstance_def] using hcur
            rw [← hcur', ← I.currentColorCount_succ_of_monotone hmono hi hpref,
              I.currentColorCount_succ hi]
          have hbt : I.firstFPTASBacktrack LB ε (i + 1) t d a z = insert idx S := by
            simp only [firstFPTASBacktrack, h]
            change (match (List.range (i + 1)).find? p1 with
              | some a0 => I.firstFPTASBacktrack LB ε i t d a0 z
              | none =>
                if 1 ≤ t ∧ 1 ≤ a then
                  match ((List.range (i + 1)).product (List.range (i + 1))).find? p2 with
                  | some p => insert idx
                      (I.firstFPTASBacktrack LB ε i (t - 1) p.1 p.2 (z - I.scaledProfit LB ε idx))
                  | none => ∅
                else ∅) = _
            rw [hfind1, hfind2]
            simp only [hcond, and_self, ↓reduceIte]
            rfl
          rw [hbt]
          refine ⟨?_, ?_⟩
          · rw [mem_firstDPStates_iff]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro j hj
              rcases Finset.mem_insert.mp hj with rfl | hjS
              · exact Nat.lt_succ_self i
              · exact Nat.lt_succ_of_lt (hpref j hjS)
            · rw [Finset.card_insert_of_notMem hidx_not_S, hcard]
              omega
            · change I.maxColorCount (insert idx S) = d
              change I.maxColorCount S = p.1 at hmax
              rw [I.maxColorCount_insert_eq hidx_not_S, hmax, ← ha_cur]
              exact hd0_eq
            · rw [I.scaledInstance_def, I.withProfit_currentColorCount]
              rw [I.currentColorCount_succ hi, I.colorCount_insert_of_eq hidx_not_S, ← ha_cur]
              exact ha0_eq
            · rw [(I.scaledInstance LB ε).totalProfit_insert hidx_not_S, hprof]
              simp only [scaledInstance, withProfit_profit, scaledProfits_apply]
              ring
          · rw [I.totalWeight_insert hidx_not_S, add_comm, WithTop.coe_add]
            exact le_trans (add_le_add hS_wt le_rfl) (le_of_eq htab_eq)
    · simp only [firstFPTASDPTable, h, ↓reduceDIte] at hlt
      exact absurd hlt (lt_irrefl _)

/-- Sorted-item FPTAS solution recovery (Algorithm 5.1, `manuscript.tex:747-750`):
searches stage-$n$ states of `firstFPTASDPTable` attaining the maximum feasible scaled profit
level `zHat` and recovers the subset via explicit backtracking `firstFPTASBacktrack`. -/
@[expose] noncomputable def firstFPTASSorted [NeZero n] (LB : ℤ) (ε : ℝ) : Finset (Fin n) :=
  if h : (I.fptasTerminalProfits LB ε).Nonempty then
    let zHat := (I.fptasTerminalProfits LB ε).max' h
    let rng := List.range (n + 1)
    let cands := rng.product (rng.product rng)
    match cands.find? fun s ↦
        decide (2 * s.2.1 ≤ s.1 + 1 ∧
          I.firstFPTASDPTable LB ε n s.1 s.2.1 s.2.2 zHat ≤ (I.capacity : WithTop ℤ)) with
    | some (t, d, a) => I.firstFPTASBacktrack LB ε n t d a zHat
    | none => ∅
  else ∅

theorem firstFPTASSorted_def [NeZero n] (LB : ℤ) (ε : ℝ) :
    I.firstFPTASSorted LB ε =
      (if h : (I.fptasTerminalProfits LB ε).Nonempty then
        let zHat := (I.fptasTerminalProfits LB ε).max' h
        let rng := List.range (n + 1)
        let cands := rng.product (rng.product rng)
        match cands.find? fun s ↦
            decide (2 * s.2.1 ≤ s.1 + 1 ∧
              I.firstFPTASDPTable LB ε n s.1 s.2.1 s.2.2 zHat ≤ (I.capacity : WithTop ℤ)) with
        | some (t, d, a) => I.firstFPTASBacktrack LB ε n t d a zHat
        | none => ∅
      else ∅) := rfl

/-- When items are ordered by nondecreasing color index, `firstFPTASSorted` always returns a
feasible $\mathrm{ColKP}$ subset. -/
theorem firstFPTASSorted_isFeasible (hmono : Monotone I.color) [NeZero n] (LB : ℤ) (ε : ℝ) :
    I.IsFeasible (I.firstFPTASSorted LB ε) := by
  by_cases h : (I.fptasTerminalProfits LB ε).Nonempty
  · let zHat := (I.fptasTerminalProfits LB ε).max' h
    have hzHat_mem : zHat ∈ I.fptasTerminalProfits LB ε := Finset.max'_mem _ h
    simp only [fptasTerminalProfits, Finset.mem_filter] at hzHat_mem
    obtain ⟨_, t0, ht0, d0, hd0, a0, ha0, hcf0, hwt0⟩ := hzHat_mem
    let rng := List.range (n + 1)
    let cands := rng.product (rng.product rng)
    let pred : ℕ × ℕ × ℕ → Bool := fun s ↦
      decide (2 * s.2.1 ≤ s.1 + 1 ∧
        I.firstFPTASDPTable LB ε n s.1 s.2.1 s.2.2 zHat ≤ (I.capacity : WithTop ℤ))
    have hc0_mem : (t0, d0, a0) ∈ cands :=
      List.mem_product.mpr ⟨List.mem_range.mpr (by omega),
        List.mem_product.mpr ⟨List.mem_range.mpr (by omega), List.mem_range.mpr (by omega)⟩⟩
    have hfind_ne : cands.find? pred ≠ none := by
      intro hnone
      have hfalse := (List.find?_eq_none.mp hnone) (t0, d0, a0) hc0_mem
      simp only [pred, decide_eq_true_eq] at hfalse
      exact hfalse ⟨hcf0, hwt0⟩
    cases hfind : cands.find? pred with
    | none => exact absurd hfind hfind_ne
    | some s =>
      have hspec := List.find?_some hfind
      simp only [pred, decide_eq_true_eq] at hspec
      obtain ⟨hcf, hwt⟩ := hspec
      have hlt : I.firstFPTASDPTable LB ε n s.1 s.2.1 s.2.2 zHat < ⊤ :=
        lt_of_le_of_lt hwt (WithTop.coe_lt_top _)
      obtain ⟨hS_mem, hS_wt⟩ :=
        I.firstFPTASBacktrack_mem_and_weight hmono LB ε n s.1 s.2.1 s.2.2 zHat hlt
      rw [mem_firstDPStates_iff] at hS_mem
      obtain ⟨_, hcard, hmax, _, _⟩ := hS_mem
      change I.maxColorCount _ = s.2.1 at hmax
      have hsol : I.firstFPTASSorted LB ε =
          I.firstFPTASBacktrack LB ε n s.1 s.2.1 s.2.2 zHat := by
        simp only [firstFPTASSorted, h, ↓reduceDIte]
        change (match cands.find? pred with
          | some (t, d, a) => I.firstFPTASBacktrack LB ε n t d a zHat
          | none => ∅) = _
        rw [hfind]
      rw [hsol]
      refine ⟨WithTop.coe_le_coe.mp (le_trans hS_wt hwt), ?_⟩
      rw [isColorFeasible_iff, hmax, hcard]
      exact hcf
  · simp [firstFPTASSorted, h, I.isFeasible_empty]

/-- First FPTAS for $\mathrm{ColKP}$ (Algorithm 5.1, `manuscript.tex:746-750`): sorts items by
nondecreasing color via `sortByColorEquiv`, executes `firstFPTASSorted`, and maps the recovered
subset back to the original item indices. -/
@[expose] noncomputable def firstFPTAS [NeZero n] (LB : ℤ) (ε : ℝ) : Finset (Fin n) :=
  let σ := I.sortByColorEquiv
  ((I.permute σ).firstFPTASSorted LB ε).image σ

theorem firstFPTAS_def [NeZero n] (LB : ℤ) (ε : ℝ) :
    I.firstFPTAS LB ε =
      ((I.permute I.sortByColorEquiv).firstFPTASSorted LB ε).image I.sortByColorEquiv := rfl

/-- **Proposition 5.1 — feasibility**: `firstFPTAS` always returns a
feasible $\mathrm{ColKP}$ subset. -/
theorem firstFPTAS_isFeasible [NeZero n] (LB : ℤ) (ε : ℝ) :
    I.IsFeasible (I.firstFPTAS LB ε) :=
  (I.permute_isFeasible_iff I.sortByColorEquiv _).mp
    ((I.permute I.sortByColorEquiv).firstFPTASSorted_isFeasible I.sortByColorEquiv_monotone LB ε)

private theorem fptasScaleFactor_lt_pMax [NeZero n] {LB : ℤ} {ε : ℝ}
    (hp_pos : 0 < I.pMax) (hLB_pos : 0 < LB) (hLB_hi : LB ≤ I.opt)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    fptasScaleFactor n LB ε < (I.pMax : ℝ) ∧
      1 < (I.pMax : ℝ) / fptasScaleFactor n LB ε := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hp' : (0 : ℝ) < (I.pMax : ℝ) := Int.cast_pos.mpr hp_pos
  have hopt_le : (I.opt : ℝ) ≤ (n : ℝ) * (I.pMax : ℝ) := by
    obtain ⟨S, _, hS_opt⟩ := I.exists_isOptimal
    rw [← hS_opt, totalProfit_def]
    have hsum : ∑ i ∈ S, I.profit i ≤ (S.card : ℤ) * I.pMax := by
      calc
        ∑ i ∈ S, I.profit i ≤ ∑ _ ∈ S, I.pMax :=
          Finset.sum_le_sum fun i _ ↦ I.profit_le_pMax i
        _ = (S.card : ℤ) * I.pMax := by simp
    have hcard : (S.card : ℤ) ≤ (n : ℤ) := by
      exact_mod_cast (by simpa using Finset.card_le_univ S : S.card ≤ n)
    have hmul : (S.card : ℤ) * I.pMax ≤ (n : ℤ) * I.pMax :=
      mul_le_mul_of_nonneg_right hcard (le_of_lt hp_pos)
    have htot : I.totalProfit S ≤ (n : ℤ) * I.pMax := le_trans hsum hmul
    exact_mod_cast htot
  have hLB_le : (LB : ℝ) ≤ (n : ℝ) * (I.pMax : ℝ) :=
    le_trans (Int.cast_le.mpr hLB_hi) hopt_le
  have hlam_pos : 0 < fptasScaleFactor n LB ε := fptasScaleFactor_pos hLB_pos hε_pos
  have hlam_lt : fptasScaleFactor n LB ε < (I.pMax : ℝ) := by
    unfold fptasScaleFactor
    have h1 : ε * (LB : ℝ) / (n : ℝ) ≤ ε * ((n : ℝ) * (I.pMax : ℝ)) / (n : ℝ) := by
      gcongr
    have h2 : ε * ((n : ℝ) * (I.pMax : ℝ)) / (n : ℝ) = ε * (I.pMax : ℝ) := by
      field_simp
    have h3 : ε * (I.pMax : ℝ) < 1 * (I.pMax : ℝ) :=
      mul_lt_mul_of_pos_right hε_lt hp'
    linarith
  refine ⟨hlam_lt, ?_⟩
  rw [one_lt_div hlam_pos]
  exact hlam_lt

private theorem scaledTotalProfit_bounds {LB : ℤ} {ε : ℝ}
    (hlam : 0 < fptasScaleFactor n LB ε) (S : Finset (Fin n)) :
    fptasScaleFactor n LB ε * ((I.scaledInstance LB ε).totalProfit S : ℝ) ≤
      (I.totalProfit S : ℝ) ∧
    (I.totalProfit S : ℝ) ≤
      fptasScaleFactor n LB ε * ((I.scaledInstance LB ε).totalProfit S : ℝ) +
        (S.card : ℝ) * fptasScaleFactor n LB ε := by
  have hitem : ∀ i : Fin n,
      fptasScaleFactor n LB ε * (I.scaledProfit LB ε i : ℝ) ≤ (I.profit i : ℝ) ∧
      (I.profit i : ℝ) ≤
        fptasScaleFactor n LB ε * (I.scaledProfit LB ε i : ℝ) + fptasScaleFactor n LB ε := by
    intro i
    have hfl1 : (I.scaledProfit LB ε i : ℝ) ≤ (I.profit i : ℝ) / fptasScaleFactor n LB ε :=
      Int.floor_le _
    have hfl2 : (I.profit i : ℝ) / fptasScaleFactor n LB ε < (I.scaledProfit LB ε i : ℝ) + 1 :=
      Int.lt_floor_add_one _
    refine ⟨?_, ?_⟩
    · have := (le_div_iff₀ hlam).mp hfl1
      linarith
    · have := (div_lt_iff₀ hlam).mp hfl2
      linarith
  have hprof_scaled : ((I.scaledInstance LB ε).totalProfit S : ℝ) =
      ∑ i ∈ S, (I.scaledProfit LB ε i : ℝ) := by
    rw [totalProfit_def]
    simp [scaledInstance]
  have hprof_orig : (I.totalProfit S : ℝ) = ∑ i ∈ S, (I.profit i : ℝ) := by
    rw [totalProfit_def, Int.cast_sum]
  rw [hprof_scaled, hprof_orig, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ ↦ (hitem i).1
  · calc
      ∑ i ∈ S, (I.profit i : ℝ) ≤
          ∑ i ∈ S, (fptasScaleFactor n LB ε * (I.scaledProfit LB ε i : ℝ) +
            fptasScaleFactor n LB ε) :=
        Finset.sum_le_sum fun i _ ↦ (hitem i).2
      _ = (∑ i ∈ S, fptasScaleFactor n LB ε * (I.scaledProfit LB ε i : ℝ)) +
            (S.card : ℝ) * fptasScaleFactor n LB ε := by
        rw [Finset.sum_add_distrib]
        simp

private theorem optimal_prefix_in_window [NeZero n]
    (hprof : I.HasBoundedProfitRange) {LB : ℤ} {ε : ℝ}
    (hLB_lo : I.pMax ≤ LB) (hLB_hi : LB ≤ I.opt) (hUB : I.opt ≤ fptasUB LB)
    (hε_pos : 0 < ε) (hε_lt : ε < 1)
    {Sstar : Finset (Fin n)} (hSstar : I.IsOptimal Sstar) :
    ∀ k ≤ n,
      let Sk := Sstar.filter fun j ↦ j.val < k
      I.fptasZMin LB ε ≤ (I.scaledInstance LB ε).totalProfit Sk ∧
      (I.scaledInstance LB ε).totalProfit Sk ≤ I.fptasZMax LB ε := by
  have hp_pos : 0 < I.pMax := hprof.1
  have hLB_pos : 0 < LB := lt_of_lt_of_le hp_pos hLB_lo
  have hlam : 0 < fptasScaleFactor n LB ε := fptasScaleFactor_pos hLB_pos hε_pos
  have ⟨_, hR_gt⟩ := I.fptasScaleFactor_lt_pMax hp_pos hLB_pos hLB_hi hε_pos hε_lt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hp_real : (0 : ℝ) < (I.pMax : ℝ) := Int.cast_pos.mpr hp_pos
  intro k _
  dsimp only
  let Sk := Sstar.filter fun j ↦ j.val < k
  by_cases hall_nonneg : ∀ i : Fin n, 0 ≤ I.profit i
  · have hzmin : I.fptasZMin LB ε = 0 := I.fptasZMin_of_forall_nonneg hall_nonneg
    have hzmax : I.fptasZMax LB ε = ⌈(fptasUB LB : ℝ) / fptasScaleFactor n LB ε⌉ :=
      I.fptasZMax_of_forall_nonneg hall_nonneg
    have hscaled_nonneg : ∀ i : Fin n, 0 ≤ I.scaledProfit LB ε i := by
      intro i
      unfold scaledProfit
      apply Int.floor_nonneg.mpr
      exact div_nonneg (by exact_mod_cast hall_nonneg i) (le_of_lt hlam)
    rw [hzmin, hzmax]
    refine ⟨?_, ?_⟩
    · rw [totalProfit_def]
      exact Finset.sum_nonneg fun i _ ↦ hscaled_nonneg i
    · have hsub_le : (I.scaledInstance LB ε).totalProfit Sk ≤
          (I.scaledInstance LB ε).totalProfit Sstar := by
        rw [totalProfit_def, totalProfit_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Sstar)
          fun i _ _ ↦ hscaled_nonneg i
      have h1 : fptasScaleFactor n LB ε * ((I.scaledInstance LB ε).totalProfit Sk : ℝ) ≤
          fptasScaleFactor n LB ε * ((I.scaledInstance LB ε).totalProfit Sstar : ℝ) :=
        mul_le_mul_of_nonneg_left (Int.cast_le.mpr hsub_le) (le_of_lt hlam)
      have h2 := (I.scaledTotalProfit_bounds hlam Sstar).1
      rw [hSstar.2] at h2
      have h3 : (I.opt : ℝ) ≤ (fptasUB LB : ℝ) := Int.cast_le.mpr hUB
      have hdiv : ((I.scaledInstance LB ε).totalProfit Sk : ℝ) ≤
          (fptasUB LB : ℝ) / fptasScaleFactor n LB ε := by
        rw [le_div_iff₀ hlam]
        linarith
      exact Int.cast_le.mp (le_trans hdiv (Int.le_ceil _))
  · have hzmin : I.fptasZMin LB ε =
        ⌊-(n : ℝ) * (I.pMax : ℝ) / fptasScaleFactor n LB ε⌋ :=
      I.fptasZMin_of_not_forall_nonneg hall_nonneg
    have hzmax : I.fptasZMax LB ε =
        ⌈((fptasUB LB : ℝ) + (n : ℝ) * (I.pMax : ℝ)) / fptasScaleFactor n LB ε⌉ :=
      I.fptasZMax_of_not_forall_nonneg hall_nonneg
    rw [hzmin, hzmax]
    let N := Sstar.filter fun j ↦ I.profit j < 0
    have hnonneg_rest : ∀ j ∉ N, j ∈ Sstar → 0 ≤ I.scaledProfit LB ε j := by
      intro j hjN hjS
      have hjp : 0 ≤ I.profit j := by
        by_contra hlt
        push Not at hlt
        exact hjN (Finset.mem_filter.mpr ⟨hjS, hlt⟩)
      unfold scaledProfit
      exact Int.floor_nonneg.mpr (div_nonneg (by exact_mod_cast hjp) (le_of_lt hlam))
    refine ⟨?_, ?_⟩
    · rw [Int.floor_le_iff]
      rcases N.eq_empty_or_nonempty with hN_empty | hN_ne
      · have hSk_nonneg : 0 ≤ (I.scaledInstance LB ε).totalProfit Sk := by
          rw [totalProfit_def]
          apply Finset.sum_nonneg
          intro j hj
          have hjS : j ∈ Sstar := (Finset.mem_filter.mp hj).1
          have hjN : j ∉ N := by simp [hN_empty]
          exact hnonneg_rest j hjN hjS
        have hneg_lt : -(n : ℝ) * (I.pMax : ℝ) / fptasScaleFactor n LB ε < 0 :=
          div_neg_of_neg_of_pos (by nlinarith) hlam
        have h0 : (0 : ℝ) ≤ ((I.scaledInstance LB ε).totalProfit Sk : ℝ) := by
          exact_mod_cast hSk_nonneg
        linarith
      · obtain ⟨i0, hi0N⟩ := hN_ne
        have hi0_mem := Finset.mem_filter.mp hi0N
        have hN_card := (IsOptimal.neg_profit_card_le I hSstar hi0_mem.1 hi0_mem.2).2
        have hN_card_real : 2 * (N.card : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hN_card
        let R := (I.pMax : ℝ) / fptasScaleFactor n LB ε
        have hitem_neg : ∀ j ∈ N, -(R + 1) < (I.scaledProfit LB ε j : ℝ) := by
          intro j hj
          have hjp := (hprof.2 j).1
          have hjp_real : -(I.pMax : ℝ) < (I.profit j : ℝ) := by exact_mod_cast hjp
          have hdiv : -R < (I.profit j : ℝ) / fptasScaleFactor n LB ε := by
            dsimp only [R]
            rw [← neg_div]
            exact div_lt_div_of_pos_right hjp_real hlam
          have hfl := Int.sub_one_lt_floor ((I.profit j : ℝ) / fptasScaleFactor n LB ε)
          change (I.profit j : ℝ) / fptasScaleFactor n LB ε - 1 <
            (I.scaledProfit LB ε j : ℝ) at hfl
          linarith
        have hsum_ge :
            ∑ j ∈ Sk ∩ N, (I.scaledProfit LB ε j : ℝ) ≤
              ((I.scaledInstance LB ε).totalProfit Sk : ℝ) := by
          have hprof_eq : ((I.scaledInstance LB ε).totalProfit Sk : ℝ) =
              ∑ j ∈ Sk, (I.scaledProfit LB ε j : ℝ) := by
            rw [totalProfit_def]
            simp [scaledInstance]
          rw [hprof_eq]
          apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
          intro j hjSk hjNotIn
          have hjS : j ∈ Sstar := (Finset.mem_filter.mp hjSk).1
          have hjN : j ∉ N := fun h ↦ hjNotIn (Finset.mem_inter.mpr ⟨hjSk, h⟩)
          exact_mod_cast hnonneg_rest j hjN hjS
        have hsub_N : Sk ∩ N ⊆ N := Finset.inter_subset_right
        have hcard_le : ((Sk ∩ N).card : ℝ) ≤ (N.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub_N)
        have hR_pos : 0 < R := by linarith
        have hsum_N : -(N.card : ℝ) * (R + 1) ≤ ∑ j ∈ Sk ∩ N, (I.scaledProfit LB ε j : ℝ) := by
          calc
            -(N.card : ℝ) * (R + 1) ≤ -((Sk ∩ N).card : ℝ) * (R + 1) := by nlinarith
            _ = ∑ _ ∈ Sk ∩ N, -(R + 1) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ ∑ j ∈ Sk ∩ N, (I.scaledProfit LB ε j : ℝ) :=
              Finset.sum_le_sum fun j hj ↦ le_of_lt (hitem_neg j (hsub_N hj))
        have hkey : -(n : ℝ) * R < -(N.card : ℝ) * (R + 1) := by
          have hR_le : R + 1 < 2 * R := by linarith
          have hN_nonneg : (0 : ℝ) ≤ (N.card : ℝ) := Nat.cast_nonneg _
          nlinarith
        have hneg_eq : -(n : ℝ) * (I.pMax : ℝ) / fptasScaleFactor n LB ε = -(n : ℝ) * R := by
          dsimp only [R]
          ring
        linarith
    · have horig_le : (I.totalProfit Sk : ℝ) ≤ ∑ j ∈ Sstar \ N, (I.profit j : ℝ) := by
        have hprof_eq : (I.totalProfit Sk : ℝ) = ∑ j ∈ Sk, (I.profit j : ℝ) := by
          rw [totalProfit_def, Int.cast_sum]
        rw [hprof_eq]
        have hsplit : ∑ j ∈ Sk, (I.profit j : ℝ) =
            (∑ j ∈ Sk \ N, (I.profit j : ℝ)) + (∑ j ∈ Sk ∩ N, (I.profit j : ℝ)) := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Sk N), Finset.sdiff_union_inter]
        rw [hsplit]
        have hneg_part : ∑ j ∈ Sk ∩ N, (I.profit j : ℝ) ≤ 0 := by
          apply Finset.sum_nonpos
          intro j hj
          have hjN := (Finset.mem_inter.mp hj).2
          have hlt : I.profit j < 0 := (Finset.mem_filter.mp hjN).2
          exact le_of_lt (by exact_mod_cast hlt)
        have hpos_part : ∑ j ∈ Sk \ N, (I.profit j : ℝ) ≤ ∑ j ∈ Sstar \ N, (I.profit j : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.sdiff_subset_sdiff (Finset.filter_subset _ Sstar) (Finset.Subset.refl N))
          intro j hjSdiff _
          have hj := Finset.mem_sdiff.mp hjSdiff
          have hjp : 0 ≤ I.profit j := by
            by_contra hlt
            push Not at hlt
            exact hj.2 (Finset.mem_filter.mpr ⟨hj.1, hlt⟩)
          exact_mod_cast hjp
        linarith
      have hSstar_split : (I.opt : ℝ) =
          (∑ j ∈ Sstar \ N, (I.profit j : ℝ)) + ∑ j ∈ N, (I.profit j : ℝ) := by
        rw [← hSstar.2, totalProfit_def, Int.cast_sum]
        have hunion : (Sstar \ N) ∪ N = Sstar :=
          Finset.sdiff_union_of_subset (Finset.filter_subset _ Sstar)
        conv_lhs => rw [← hunion]
        rw [Finset.sum_union Finset.sdiff_disjoint]
      have hN_sum : -(n : ℝ) * (I.pMax : ℝ) ≤ ∑ j ∈ N, (I.profit j : ℝ) := by
        have hN_card_le : (N.card : ℝ) ≤ (n : ℝ) :=
          Nat.cast_le.mpr (le_trans (Finset.card_le_card (Finset.filter_subset _ Sstar))
            (by simpa using Finset.card_le_univ Sstar))
        calc
          -(n : ℝ) * (I.pMax : ℝ) ≤ -(N.card : ℝ) * (I.pMax : ℝ) := by nlinarith
          _ = ∑ _ ∈ N, -(I.pMax : ℝ) := by simp
          _ ≤ ∑ j ∈ N, (I.profit j : ℝ) := by
            apply Finset.sum_le_sum
            intro j _
            exact le_of_lt (by exact_mod_cast (hprof.2 j).1)
      have hUB_real : (I.opt : ℝ) ≤ (fptasUB LB : ℝ) := Int.cast_le.mpr hUB
      have h1 := (I.scaledTotalProfit_bounds hlam Sk).1
      have hdiv : ((I.scaledInstance LB ε).totalProfit Sk : ℝ) ≤
          ((fptasUB LB : ℝ) + (n : ℝ) * (I.pMax : ℝ)) / fptasScaleFactor n LB ε := by
        rw [le_div_iff₀ hlam]
        linarith
      exact Int.cast_le.mp (le_trans hdiv (Int.le_ceil _))

/-- **Proposition 5.1 — sorted-instance approximation guarantee**:
when items are ordered by nondecreasing color index and $\varepsilon \in (0, 1)$,
`firstFPTASSorted` returns a feasible $\mathrm{ColKP}$ solution $\hat S$ satisfying
$(1 - \varepsilon)\mathrm{OPT} \le p(\hat S)$. -/
theorem firstFPTASSorted_approx_guarantee [NeZero n]
    (hmono : Monotone I.color) (hprof : I.HasBoundedProfitRange) {LB : ℤ} {ε : ℝ}
    (hLB_lo : I.pMax ≤ LB) (hLB_hi : LB ≤ I.opt) (hUB : I.opt ≤ fptasUB LB)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    (1 - ε) * (I.opt : ℝ) ≤ (I.totalProfit (I.firstFPTASSorted LB ε) : ℝ) := by
  have hp_pos : 0 < I.pMax := hprof.1
  have hLB_pos : 0 < LB := lt_of_lt_of_le hp_pos hLB_lo
  have hlam : 0 < fptasScaleFactor n LB ε := fptasScaleFactor_pos hLB_pos hε_pos
  obtain ⟨Sstar, hSstar_feas, hSstar_opt⟩ := I.exists_isOptimal
  have hSstar : I.IsOptimal Sstar := ⟨hSstar_feas, hSstar_opt⟩
  have hwin := I.optimal_prefix_in_window hprof hLB_lo hLB_hi hUB hε_pos hε_lt hSstar
  have hdp_le := I.firstFPTASDPTable_le_of_prefix_bounds hmono LB ε hSstar_feas.1 hwin n (le_refl n)
  have hSn_eq : (Sstar.filter fun j : Fin n ↦ j.val < n) = Sstar := by
    ext j
    simp
  simp only [hSn_eq] at hdp_le
  have hz_star_mem : (I.scaledInstance LB ε).totalProfit Sstar ∈ I.fptasTerminalProfits LB ε := by
    simp only [fptasTerminalProfits, Finset.mem_filter, Finset.mem_Icc]
    have hwin_n := hwin n (le_refl n)
    simp only [hSn_eq] at hwin_n
    refine ⟨hwin_n, Sstar.card, ?_, I.maxColorCount Sstar, ?_, I.currentColorCount n Sstar, ?_,
      hSstar_feas.2, le_trans hdp_le (WithTop.coe_le_coe.mpr hSstar_feas.1)⟩
    · simpa using Finset.card_le_univ Sstar
    · rw [maxColorCount_le_iff]
      intro c
      exact le_trans (I.colorCount_le_card Sstar c) (by simpa using Finset.card_le_univ Sstar)
    · exact le_trans (I.currentColorCount_le_card n Sstar)
        (by simpa using Finset.card_le_univ Sstar)
  have hterm_ne : (I.fptasTerminalProfits LB ε).Nonempty := ⟨_, hz_star_mem⟩
  let zHat := (I.fptasTerminalProfits LB ε).max' hterm_ne
  have hz_le_zHat : (I.scaledInstance LB ε).totalProfit Sstar ≤ zHat :=
    Finset.le_max' _ _ hz_star_mem
  have hzHat_mem := Finset.max'_mem (I.fptasTerminalProfits LB ε) hterm_ne
  simp only [fptasTerminalProfits, Finset.mem_filter] at hzHat_mem
  obtain ⟨_, t0, ht0, d0, hd0, a0, ha0, hcf0, hwt0⟩ := hzHat_mem
  let rng := List.range (n + 1)
  let cands := rng.product (rng.product rng)
  let pred : ℕ × ℕ × ℕ → Bool := fun s ↦
    decide (2 * s.2.1 ≤ s.1 + 1 ∧
      I.firstFPTASDPTable LB ε n s.1 s.2.1 s.2.2 zHat ≤ (I.capacity : WithTop ℤ))
  have hc0_mem : (t0, d0, a0) ∈ cands :=
    List.mem_product.mpr ⟨List.mem_range.mpr (by omega),
      List.mem_product.mpr ⟨List.mem_range.mpr (by omega), List.mem_range.mpr (by omega)⟩⟩
  have hfind_ne : cands.find? pred ≠ none := by
    intro hnone
    have hfalse := (List.find?_eq_none.mp hnone) (t0, d0, a0) hc0_mem
    simp only [pred, decide_eq_true_eq] at hfalse
    exact hfalse ⟨hcf0, hwt0⟩
  have hSHat_prof : (I.scaledInstance LB ε).totalProfit (I.firstFPTASSorted LB ε) = zHat := by
    cases hfind : cands.find? pred with
    | none => exact absurd hfind hfind_ne
    | some s =>
      have hspec := List.find?_some hfind
      simp only [pred, decide_eq_true_eq] at hspec
      obtain ⟨_, hwt⟩ := hspec
      have hlt : I.firstFPTASDPTable LB ε n s.1 s.2.1 s.2.2 zHat < ⊤ :=
        lt_of_le_of_lt hwt (WithTop.coe_lt_top _)
      obtain ⟨hS_mem, _⟩ :=
        I.firstFPTASBacktrack_mem_and_weight hmono LB ε n s.1 s.2.1 s.2.2 zHat hlt
      rw [mem_firstDPStates_iff] at hS_mem
      have hsol : I.firstFPTASSorted LB ε =
          I.firstFPTASBacktrack LB ε n s.1 s.2.1 s.2.2 zHat := by
        simp only [firstFPTASSorted, hterm_ne, ↓reduceDIte]
        change (match cands.find? pred with
          | some (t, d, a) => I.firstFPTASBacktrack LB ε n t d a zHat
          | none => ∅) = _
        rw [hfind]
      rw [hsol]
      exact hS_mem.2.2.2.2
  have h1 := (I.scaledTotalProfit_bounds hlam (I.firstFPTASSorted LB ε)).1
  have h2 : fptasScaleFactor n LB ε * ((I.scaledInstance LB ε).totalProfit Sstar : ℝ) ≤
      fptasScaleFactor n LB ε *
        ((I.scaledInstance LB ε).totalProfit (I.firstFPTASSorted LB ε) : ℝ) := by
    rw [hSHat_prof]
    exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr hz_le_zHat) (le_of_lt hlam)
  have h3 := (I.scaledTotalProfit_bounds hlam Sstar).2
  rw [hSstar_opt] at h3
  have hcard_le : (Sstar.card : ℝ) ≤ (n : ℝ) :=
    Nat.cast_le.mpr (by simpa using Finset.card_le_univ Sstar)
  have h4 : (Sstar.card : ℝ) * fptasScaleFactor n LB ε ≤ (n : ℝ) * fptasScaleFactor n LB ε :=
    mul_le_mul_of_nonneg_right hcard_le (le_of_lt hlam)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have h5 : (n : ℝ) * fptasScaleFactor n LB ε = ε * (LB : ℝ) := by
    unfold fptasScaleFactor
    field_simp
  have h6 : ε * (LB : ℝ) ≤ ε * (I.opt : ℝ) :=
    mul_le_mul_of_nonneg_left (Int.cast_le.mpr hLB_hi) (le_of_lt hε_pos)
  linarith

/-- **Proposition 5.1 — approximation guarantee**:
for every $\varepsilon \in (0, 1)$, `firstFPTAS` returns a feasible $\mathrm{ColKP}$ solution
$\hat S$ satisfying $(1 - \varepsilon)\mathrm{OPT} \le p(\hat S)$. -/
theorem firstFPTAS_approx_guarantee [NeZero n]
    (hprof : I.HasBoundedProfitRange) {LB : ℤ} {ε : ℝ}
    (hLB_lo : I.pMax ≤ LB) (hLB_hi : LB ≤ I.opt) (hUB : I.opt ≤ fptasUB LB)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    (1 - ε) * (I.opt : ℝ) ≤ (I.totalProfit (I.firstFPTAS LB ε) : ℝ) := by
  let σ := I.sortByColorEquiv
  let I' := I.permute σ
  have hmono' : Monotone I'.color := I.sortByColorEquiv_monotone
  have hprof' : I'.HasBoundedProfitRange := by
    refine ⟨?_, fun i ↦ ?_⟩
    · simpa [I', I.permute_pMax σ] using hprof.1
    · simpa [I', I.permute_pMax σ, I.permute_profit σ] using hprof.2 (σ i)
  have hLB_lo' : I'.pMax ≤ LB := by rwa [I.permute_pMax σ]
  have hLB_hi' : LB ≤ I'.opt := by rwa [I.permute_opt σ]
  have hUB' : I'.opt ≤ fptasUB LB := by rwa [I.permute_opt σ]
  have hguar := I'.firstFPTASSorted_approx_guarantee hmono' hprof'
    hLB_lo' hLB_hi' hUB' hε_pos hε_lt
  simpa [firstFPTAS, I', σ, I.permute_opt σ, I.permute_totalProfit σ] using hguar

/-- **Proposition 5.1 with $\mathrm{LB} = p(\textsc{LP-Round})$**:
instantiating Algorithm 5.1 with the lower bound `I.lpLowerBound` from Algorithm 3.1 yields a
feasible solution with profit at least $(1 - \varepsilon)\mathrm{OPT}$. -/
theorem firstFPTAS_lpLowerBound_approx_guarantee [NeZero n]
    (hw : ∀ i : Fin n, I.weight i ≤ I.capacity)
    (hprof : I.HasBoundedProfitRange)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    (1 - ε) * (I.opt : ℝ) ≤ (I.totalProfit (I.firstFPTAS I.lpLowerBound ε) : ℝ) :=
  I.firstFPTAS_approx_guarantee hprof I.pMax_le_lpLowerBound
    (I.lpLowerBound_le_opt hw)
    (by rw [fptasUB_def, ← lpUpperBound_eq]; exact I.opt_le_lpUpperBound) hε_pos hε_lt

end ColoredKnapsack

end Papers.arxiv_2609_17713
