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

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Papers.arxiv_2609_17713.Defs
public import Papers.arxiv_2609_17713.FirstFPTAS

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Basic.Real.Basic
import Papers.arxiv_2609_17713.Structure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Running-Time Analysis and Worked Example for the First FPTAS

This module formalizes Theorem 5.2 and the Section 5 worked example (Table 5.1, on Example 1.1)
of Ciccarelli and Furini (`arXiv:2609.17713v1`), bounding the profit-axis cardinality and total
state-transition count of Algorithm 5.1 by $O(n^5 / \varepsilon)$ for nonnegative profits and
$O(n^6 / \varepsilon)$ for arbitrary integer profits, and verifying the worked numerical example
for $\varepsilon = 1/2$ and $\varepsilon = 1/100$ under standard Lean axioms.

## Main declarations

- `ColoredKnapsack.fptasProfitLevels`, `ColoredKnapsack.firstFPTASStateCount`: profit-axis
  level count $\Pi = z_{\max} - z_{\min} + 1$ and total DP state count across stages $1, \dots, n$.
- `ColoredKnapsack.firstFPTAS_profitLevels_nonneg_le`,
  `ColoredKnapsack.firstFPTAS_profitLevels_general_le`,
  `ColoredKnapsack.firstFPTAS_profitLevels_general_bigO_le`,
  `ColoredKnapsack.sum_colorClass_card_sq_le`,
  `ColoredKnapsack.firstFPTASStateCount_eq_sum_colorClass`,
  `ColoredKnapsack.firstFPTAS_work_bound_nonneg`,
  `ColoredKnapsack.firstFPTAS_work_bound_general`,
  `ColoredKnapsack.firstFPTAS_work_nonneg_costIsBigO`,
  `ColoredKnapsack.firstFPTAS_work_general_costIsBigO`: profit-axis bounds, color-class
  sum-of-squares bound, explicit $80 n^5 / \varepsilon$ and $128 n^6 / \varepsilon$ work
  bounds, and formal `Cslib.CostIsBigO` asymptotic bounds (Theorem 5.2).
- `runningExample_fptas_half`, `runningExample_fptas_hundredth`: scaled profit vectors, profit
  windows, and approximation verification on the running example with $\mathrm{LB} = 12$ for
  $\varepsilon = 1/2$ and $\varepsilon = 1/100$ (Table 5.1, on Example 1.1).

## Source correspondence

- Theorem 5.2 (`manuscript.tex:846-880`):
  `ColoredKnapsack.fptasProfitLevels`, `ColoredKnapsack.firstFPTASStateCount`,
  `ColoredKnapsack.firstFPTAS_profitLevels_nonneg_le`,
  `ColoredKnapsack.firstFPTAS_profitLevels_general_le`,
  `ColoredKnapsack.firstFPTAS_profitLevels_general_bigO_le`,
  `ColoredKnapsack.sum_colorClass_card_sq_le`,
  `ColoredKnapsack.firstFPTASStateCount_eq_sum_colorClass`,
  `ColoredKnapsack.firstFPTAS_work_bound_nonneg`,
  `ColoredKnapsack.firstFPTAS_work_bound_general`,
  `ColoredKnapsack.firstFPTAS_work_nonneg_costIsBigO`, and
  `ColoredKnapsack.firstFPTAS_work_general_costIsBigO`.
- Section 5 worked example, Table 5.1 (`manuscript.tex:887-906`):
  `runningExample_fptas_half` and `runningExample_fptas_hundredth`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17713

/-- Valid input bundle for Theorem 5.2 in the nonnegative-profit case. -/
structure FirstFPTASNonnegInput where
  /-- Number of items $n \ge 1$. -/
  n : ℕ
  /-- Number of colors $m$. -/
  m : ℕ
  /-- Colored knapsack instance. -/
  inst : ColoredKnapsack n m
  /-- Positive lower bound $\mathrm{LB} > 0$. -/
  LB : ℤ
  /-- Accuracy parameter $\varepsilon \in (0, 1)$. -/
  ε : ℝ
  /-- Nonempty item set $n \ge 1$. -/
  hn : 1 ≤ n
  /-- Nonnegativity of all item profits. -/
  hnonneg : ∀ i : Fin n, 0 ≤ inst.profit i
  /-- Positivity of the lower bound. -/
  hLB : 0 < LB
  /-- Positivity of $\varepsilon$. -/
  hε_pos : 0 < ε
  /-- Upper bound $\varepsilon < 1$. -/
  hε_lt : ε < 1

/-- Valid input bundle for Theorem 5.2 in the general integer-profit case. -/
structure FirstFPTASGeneralInput where
  /-- Number of items $n \ge 1$. -/
  n : ℕ
  /-- Number of colors $m$. -/
  m : ℕ
  /-- Colored knapsack instance. -/
  inst : ColoredKnapsack n m
  /-- Positive lower bound $\mathrm{LB} \ge p_{\max}$. -/
  LB : ℤ
  /-- Accuracy parameter $\varepsilon \in (0, 1)$. -/
  ε : ℝ
  /-- Nonempty item set $n \ge 1$. -/
  hn : 1 ≤ n
  /-- Nonnegativity of $p_{\max}$ and $p_{\max} \le \mathrm{LB}$. -/
  hrange : ∀ _ : NeZero n, 0 ≤ inst.pMax ∧ inst.pMax ≤ LB
  /-- Positivity of the lower bound. -/
  hLB : 0 < LB
  /-- Positivity of $\varepsilon$. -/
  hε_pos : 0 < ε
  /-- Upper bound $\varepsilon < 1$. -/
  hε_lt : ε < 1

open Finset

namespace ColoredKnapsack

variable {n m : ℕ} (I : ColoredKnapsack n m)

/-- Number of scaled profit levels $\Pi = z_{\max} - z_{\min} + 1$ in the restricted DP table. -/
@[expose] noncomputable def fptasProfitLevels [NeZero n] (LB : ℤ) (ε : ℝ) : ℕ :=
  Int.toNat (I.fptasZMax LB ε - I.fptasZMin LB ε + 1)

theorem fptasProfitLevels_def [NeZero n] (LB : ℤ) (ε : ℝ) :
    I.fptasProfitLevels LB ε = Int.toNat (I.fptasZMax LB ε - I.fptasZMin LB ε + 1) := rfl

/-- **Theorem 5.2, part 1 (nonnegative profits)**:
when $p_i \ge 0$ for all $i \in \mathcal{I}$, the number of profit levels satisfies
$\Pi = z_{\max} + 1 \le 3 n / \varepsilon + 2 = O(n / \varepsilon)$. -/
theorem firstFPTAS_profitLevels_nonneg_le [NeZero n]
    (hnonneg : ∀ i : Fin n, 0 ≤ I.profit i) {LB : ℤ} {ε : ℝ}
    (hLB : 0 < LB) (hε : 0 < ε) :
    (I.fptasProfitLevels LB ε : ℝ) ≤ 3 * (n : ℝ) / ε + 2 := by
  have hlam : 0 < fptasScaleFactor n LB ε := fptasScaleFactor_pos hLB hε
  have hzmin : I.fptasZMin LB ε = 0 := I.fptasZMin_of_forall_nonneg hnonneg
  have hzmax : I.fptasZMax LB ε = ⌈(fptasUB LB : ℝ) / fptasScaleFactor n LB ε⌉ :=
    I.fptasZMax_of_forall_nonneg hnonneg
  have hUB_pos : (0 : ℝ) ≤ (fptasUB LB : ℝ) / fptasScaleFactor n LB ε := by
    rw [fptasUB_def]
    have hLB' : (0 : ℝ) < (LB : ℝ) := Int.cast_pos.mpr hLB
    positivity
  have hzmax_nonneg : 0 ≤ I.fptasZMax LB ε := by
    rw [hzmax]
    exact Int.ceil_nonneg hUB_pos
  have hdiff_nonneg : 0 ≤ I.fptasZMax LB ε - I.fptasZMin LB ε + 1 := by omega
  have hcast : (I.fptasProfitLevels LB ε : ℝ) = (I.fptasZMax LB ε : ℝ) + 1 := by
    have htoNat : ((I.fptasProfitLevels LB ε : ℕ) : ℤ) = I.fptasZMax LB ε + 1 := by
      unfold fptasProfitLevels
      rw [Int.toNat_of_nonneg hdiff_nonneg, hzmin]
      ring
    exact_mod_cast htoNat
  rw [hcast, hzmax]
  have hceil := Int.ceil_lt_add_one ((fptasUB LB : ℝ) / fptasScaleFactor n LB ε)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hLB' : (LB : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr hLB)
  have hratio : (fptasUB LB : ℝ) / fptasScaleFactor n LB ε = 3 * (n : ℝ) / ε := by
    rw [fptasUB_def, fptasScaleFactor_def]
    push_cast
    field_simp
  linarith

/-- **Theorem 5.2, part 2 (general integer profits)**:
for arbitrary integer profits,
$\Pi = z_{\max} - z_{\min} + 1 \le
\frac{3 \mathrm{LB} \cdot n + 2 n^2 p_{\max}}{\varepsilon \mathrm{LB}} + 3$. -/
theorem firstFPTAS_profitLevels_general_le [NeZero n]
    (hp_nonneg : 0 ≤ I.pMax) {LB : ℤ} {ε : ℝ}
    (hLB : 0 < LB) (hε : 0 < ε) :
    (I.fptasProfitLevels LB ε : ℝ) ≤
      (3 * (LB : ℝ) * (n : ℝ) + 2 * (n : ℝ) ^ 2 * (I.pMax : ℝ)) / (ε * (LB : ℝ)) + 3 := by
  have hlam : 0 < fptasScaleFactor n LB ε := fptasScaleFactor_pos hLB hε
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hLB_pos : (0 : ℝ) < (LB : ℝ) := Int.cast_pos.mpr hLB
  have hLB_ne : (LB : ℝ) ≠ 0 := ne_of_gt hLB_pos
  have hp_real : (0 : ℝ) ≤ (I.pMax : ℝ) := by exact_mod_cast hp_nonneg
  by_cases hall_nonneg : ∀ i : Fin n, 0 ≤ I.profit i
  · have h1 := I.firstFPTAS_profitLevels_nonneg_le hall_nonneg hLB hε
    have h2 : 3 * (n : ℝ) / ε ≤
        (3 * (LB : ℝ) * (n : ℝ) + 2 * (n : ℝ) ^ 2 * (I.pMax : ℝ)) / (ε * (LB : ℝ)) := by
      have hnum : 3 * (n : ℝ) * (LB : ℝ) ≤
          3 * (LB : ℝ) * (n : ℝ) + 2 * (n : ℝ) ^ 2 * (I.pMax : ℝ) := by
        nlinarith [sq_nonneg (n : ℝ)]
      have hdiv : (3 * (n : ℝ) * (LB : ℝ)) / (ε * (LB : ℝ)) ≤
          (3 * (LB : ℝ) * (n : ℝ) + 2 * (n : ℝ) ^ 2 * (I.pMax : ℝ)) / (ε * (LB : ℝ)) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      have hsimp : (3 * (n : ℝ) * (LB : ℝ)) / (ε * (LB : ℝ)) = 3 * (n : ℝ) / ε := by
        field_simp
      linarith
    linarith
  · have hzmin : I.fptasZMin LB ε =
        ⌊-(n : ℝ) * (I.pMax : ℝ) / fptasScaleFactor n LB ε⌋ :=
      I.fptasZMin_of_not_forall_nonneg hall_nonneg
    have hzmax : I.fptasZMax LB ε =
        ⌈((fptasUB LB : ℝ) + (n : ℝ) * (I.pMax : ℝ)) / fptasScaleFactor n LB ε⌉ :=
      I.fptasZMax_of_not_forall_nonneg hall_nonneg
    have hzmin_nonpos : I.fptasZMin LB ε ≤ 0 := by
      rw [hzmin]
      exact Int.floor_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (le_of_lt hlam))
    have hzmax_nonneg : 0 ≤ I.fptasZMax LB ε := by
      rw [hzmax]
      apply Int.ceil_nonneg
      rw [fptasUB_def]
      push_cast
      positivity
    have hdiff_nonneg : 0 ≤ I.fptasZMax LB ε - I.fptasZMin LB ε + 1 := by omega
    have hcast : (I.fptasProfitLevels LB ε : ℝ) =
        (I.fptasZMax LB ε : ℝ) - (I.fptasZMin LB ε : ℝ) + 1 := by
      have htoNat : ((I.fptasProfitLevels LB ε : ℕ) : ℤ) =
          I.fptasZMax LB ε - I.fptasZMin LB ε + 1 := by
        unfold fptasProfitLevels
        exact Int.toNat_of_nonneg hdiff_nonneg
      exact_mod_cast htoNat
    rw [hcast, hzmin, hzmax]
    have hceil := Int.ceil_lt_add_one
      (((fptasUB LB : ℝ) + (n : ℝ) * (I.pMax : ℝ)) / fptasScaleFactor n LB ε)
    have hfloor := Int.sub_one_lt_floor (-(n : ℝ) * (I.pMax : ℝ) / fptasScaleFactor n LB ε)
    have hratio :
        ((fptasUB LB : ℝ) + (n : ℝ) * (I.pMax : ℝ)) / fptasScaleFactor n LB ε -
          (-(n : ℝ) * (I.pMax : ℝ) / fptasScaleFactor n LB ε) =
        (3 * (LB : ℝ) * (n : ℝ) + 2 * (n : ℝ) ^ 2 * (I.pMax : ℝ)) / (ε * (LB : ℝ)) := by
      rw [fptasUB_def, fptasScaleFactor_def]
      push_cast
      field_simp
      ring
    linarith

/-- **Theorem 5.2, $O(n^2 / \varepsilon)$ profit-axis bound**:
when $0 < p_{\max} \le \mathrm{LB}$, $\Pi \le 5 n^2 / \varepsilon + 3$. -/
theorem firstFPTAS_profitLevels_general_bigO_le [NeZero n]
    (hp_nonneg : 0 ≤ I.pMax) {LB : ℤ} {ε : ℝ}
    (hLB_lo : I.pMax ≤ LB) (hLB : 0 < LB) (hε : 0 < ε) :
    (I.fptasProfitLevels LB ε : ℝ) ≤ 5 * (n : ℝ) ^ 2 / ε + 3 := by
  have h1 := I.firstFPTAS_profitLevels_general_le hp_nonneg hLB hε
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hLB_pos : (0 : ℝ) < (LB : ℝ) := Int.cast_pos.mpr hLB
  have hLB_ne : (LB : ℝ) ≠ 0 := ne_of_gt hLB_pos
  have hp_le : (I.pMax : ℝ) ≤ (LB : ℝ) := Int.cast_le.mpr hLB_lo
  have hnum : 3 * (LB : ℝ) * (n : ℝ) + 2 * (n : ℝ) ^ 2 * (I.pMax : ℝ) ≤
      (5 * (n : ℝ) ^ 2) * (LB : ℝ) := by
    have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hterm1 : 3 * (LB : ℝ) * (n : ℝ) ≤ 3 * (n : ℝ) ^ 2 * (LB : ℝ) := by nlinarith
    have hterm2 : 2 * (n : ℝ) ^ 2 * (I.pMax : ℝ) ≤ 2 * (n : ℝ) ^ 2 * (LB : ℝ) := by
      nlinarith [sq_nonneg (n : ℝ)]
    linarith
  have hdiv : (3 * (LB : ℝ) * (n : ℝ) + 2 * (n : ℝ) ^ 2 * (I.pMax : ℝ)) / (ε * (LB : ℝ)) ≤
      ((5 * (n : ℝ) ^ 2) * (LB : ℝ)) / (ε * (LB : ℝ)) :=
    div_le_div_of_nonneg_right hnum (by positivity)
  have hsimp : ((5 * (n : ℝ) ^ 2) * (LB : ℝ)) / (ε * (LB : ℝ)) = 5 * (n : ℝ) ^ 2 / ε := by
    field_simp
  linarith

private theorem sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ x ∈ s, f x ^ 2 ≤ (∑ x ∈ s, f x) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    omega

private theorem sum_colorClass_card_eq :
    ∑ c : Fin m, (I.colorClass c).card = n := by
  have hpart : (Finset.univ : Finset (Fin m)).biUnion I.colorClass = Finset.univ := by
    ext i
    simp [mem_colorClass_iff]
  rw [← Finset.card_biUnion]
  · rw [hpart, Finset.card_univ, Fintype.card_fin]
  · intro c₁ _ c₂ _ hne
    change Disjoint (I.colorClass c₁) (I.colorClass c₂)
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    rw [mem_colorClass_iff] at hi₁ hi₂
    exact hne (hi₁.symm.trans hi₂)

/-- **Theorem 5.2, color-class sum-of-squares bound**:
$\sum_{c \in \mathcal{C}} |\mathcal{I}_c|^2 \le
\left(\sum_{c \in \mathcal{C}} |\mathcal{I}_c|\right)^2 = n^2$. -/
theorem sum_colorClass_card_sq_le :
    ∑ c : Fin m, (I.colorClass c).card ^ 2 ≤ n ^ 2 := by
  calc
    ∑ c : Fin m, (I.colorClass c).card ^ 2 ≤
        (∑ c : Fin m, (I.colorClass c).card) ^ 2 := sum_sq_le_sq_sum Finset.univ _
    _ = n ^ 2 := by rw [I.sum_colorClass_card_eq]

/-- Total number of DP states across stages $1, \dots, n$, where at item $i$ of color
$c = \kappa_i$ we have $t \in \{0, \dots, n\}$, $d \in \{0, \dots, n\}$,
$a \in \{0, \dots, |\mathcal{I}_c|\}$, and $z \in [z_{\min}, z_{\max}]$. -/
@[expose] noncomputable def firstFPTASStateCount [NeZero n] (LB : ℤ) (ε : ℝ) : ℕ :=
  ∑ idx : Fin n, (n + 1) * (n + 1) * ((I.colorClass (I.color idx)).card + 1) *
    I.fptasProfitLevels LB ε

theorem firstFPTASStateCount_def [NeZero n] (LB : ℤ) (ε : ℝ) :
    I.firstFPTASStateCount LB ε =
      ∑ idx : Fin n, (n + 1) * (n + 1) * ((I.colorClass (I.color idx)).card + 1) *
        I.fptasProfitLevels LB ε := rfl

/-- Grouping the state count by color class yields
$(n + 1)^2 \cdot \Pi \cdot \sum_{c \in \mathcal{C}} |\mathcal{I}_c|(|\mathcal{I}_c| + 1)$
(Theorem 5.2). -/
theorem firstFPTASStateCount_eq_sum_colorClass [NeZero n] (LB : ℤ) (ε : ℝ) :
    I.firstFPTASStateCount LB ε =
      (n + 1) ^ 2 * I.fptasProfitLevels LB ε *
        ∑ c : Fin m, (I.colorClass c).card * ((I.colorClass c).card + 1) := by
  unfold firstFPTASStateCount
  have hpart : (Finset.univ : Finset (Fin n)) =
      (Finset.univ : Finset (Fin m)).biUnion I.colorClass := by
    ext i
    simp [mem_colorClass_iff]
  have hdisj : ∀ c₁ ∈ (Finset.univ : Finset (Fin m)), ∀ c₂ ∈ (Finset.univ : Finset (Fin m)),
      c₁ ≠ c₂ → Disjoint (I.colorClass c₁) (I.colorClass c₂) := by
    intro c₁ _ c₂ _ hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    rw [mem_colorClass_iff] at hi₁ hi₂
    exact hne (hi₁.symm.trans hi₂)
  rw [hpart, Finset.sum_biUnion hdisj]
  have hinner : ∀ c : Fin m,
      (∑ idx ∈ I.colorClass c,
        (n + 1) * (n + 1) * ((I.colorClass (I.color idx)).card + 1) *
          I.fptasProfitLevels LB ε) =
      (n + 1) ^ 2 * I.fptasProfitLevels LB ε *
        ((I.colorClass c).card * ((I.colorClass c).card + 1)) := by
    intro c
    have heq : ∀ idx ∈ I.colorClass c,
        (n + 1) * (n + 1) * ((I.colorClass (I.color idx)).card + 1) *
          I.fptasProfitLevels LB ε =
        (n + 1) ^ 2 * I.fptasProfitLevels LB ε * ((I.colorClass c).card + 1) := by
      intro idx hidx
      rw [(I.mem_colorClass_iff).mp hidx]
      ring
    rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul]
    ring
  simp_rw [hinner, ← Finset.mul_sum]

private theorem sum_colorClass_card_mul_succ_le :
    ∑ c : Fin m, (I.colorClass c).card * ((I.colorClass c).card + 1) ≤ 2 * n ^ 2 := by
  have hsq := I.sum_colorClass_card_sq_le
  have hsum_c := I.sum_colorClass_card_eq
  have hexp :
      ∑ c : Fin m, (I.colorClass c).card * ((I.colorClass c).card + 1) =
      (∑ c : Fin m, (I.colorClass c).card ^ 2) + ∑ c : Fin m, (I.colorClass c).card := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [hexp, hsum_c]
  nlinarith

/-- **Theorem 5.2, nonnegative-profit work bound**:
when all profits are nonnegative and $\varepsilon \in (0, 1)$, the total number of DP state
transitions $2 \cdot \mathrm{StateCount}$ is bounded by
$80 \, n^5 / \varepsilon = O(n^5 / \varepsilon)$. -/
theorem firstFPTAS_work_bound_nonneg [NeZero n]
    (hnonneg : ∀ i : Fin n, 0 ≤ I.profit i) {LB : ℤ} {ε : ℝ}
    (hLB : 0 < LB) (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    (2 * I.firstFPTASStateCount LB ε : ℝ) ≤ 80 * (n : ℝ) ^ 5 / ε := by
  have hn_pos : 1 ≤ n := NeZero.pos n
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hpi := I.firstFPTAS_profitLevels_nonneg_le hnonneg hLB hε_pos
  have hcolor_sum := I.sum_colorClass_card_mul_succ_le
  have hstate_le :
      (I.firstFPTASStateCount LB ε : ℝ) ≤
        (2 * (n : ℝ)) ^ 2 * (3 * (n : ℝ) / ε + 2) * (2 * (n : ℝ) ^ 2) := by
    rw [I.firstFPTASStateCount_eq_sum_colorClass, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_add, Nat.cast_one]
    have hn1 : ((n : ℝ) + 1) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 := by nlinarith
    have hcs : ((∑ c : Fin m, (I.colorClass c).card * ((I.colorClass c).card + 1) : ℕ) : ℝ) ≤
        2 * (n : ℝ) ^ 2 := by exact_mod_cast hcolor_sum
    have hpi_nonneg : (0 : ℝ) ≤ (I.fptasProfitLevels LB ε : ℝ) := Nat.cast_nonneg _
    have hstep1 :
        ((n : ℝ) + 1) ^ 2 * (I.fptasProfitLevels LB ε : ℝ) ≤
          (2 * (n : ℝ)) ^ 2 * (I.fptasProfitLevels LB ε : ℝ) :=
      mul_le_mul_of_nonneg_right hn1 hpi_nonneg
    have hstep2 :
        ((n : ℝ) + 1) ^ 2 * (I.fptasProfitLevels LB ε : ℝ) *
            ((∑ c : Fin m, (I.colorClass c).card * ((I.colorClass c).card + 1) : ℕ) : ℝ) ≤
          (2 * (n : ℝ)) ^ 2 * (I.fptasProfitLevels LB ε : ℝ) * (2 * (n : ℝ) ^ 2) :=
      mul_le_mul hstep1 hcs (Nat.cast_nonneg _) (by positivity)
    have hstep3 :
        (2 * (n : ℝ)) ^ 2 * (I.fptasProfitLevels LB ε : ℝ) * (2 * (n : ℝ) ^ 2) ≤
          (2 * (n : ℝ)) ^ 2 * (3 * (n : ℝ) / ε + 2) * (2 * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi (by positivity)) (by positivity)
    exact le_trans hstep2 hstep3
  have hpi_sim : 3 * (n : ℝ) / ε + 2 ≤ 5 * (n : ℝ) / ε := by
    have heq : 3 * (n : ℝ) / ε + 2 = (3 * (n : ℝ) + 2 * ε) / ε := by field_simp
    rw [heq]
    exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hε_pos)
  have hpow : (2 * (n : ℝ)) ^ 2 * (5 * (n : ℝ) / ε) * (2 * (n : ℝ) ^ 2) =
      40 * (n : ℝ) ^ 5 / ε := by
    ring
  have hstep4 :
      (2 * (n : ℝ)) ^ 2 * (3 * (n : ℝ) / ε + 2) * (2 * (n : ℝ) ^ 2) ≤
        (2 * (n : ℝ)) ^ 2 * (5 * (n : ℝ) / ε) * (2 * (n : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi_sim (by positivity)) (by positivity)
  calc
    (2 * I.firstFPTASStateCount LB ε : ℝ) = 2 * (I.firstFPTASStateCount LB ε : ℝ) := rfl
    _ ≤ 2 * ((2 * (n : ℝ)) ^ 2 * (3 * (n : ℝ) / ε + 2) * (2 * (n : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hstate_le (by norm_num)
    _ ≤ 2 * ((2 * (n : ℝ)) ^ 2 * (5 * (n : ℝ) / ε) * (2 * (n : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hstep4 (by norm_num)
    _ = 80 * (n : ℝ) ^ 5 / ε := by
      rw [hpow]
      ring

/-- **Theorem 5.2, arbitrary-profit work bound**:
for arbitrary integer profits with $0 \le p_{\max} \le \mathrm{LB}$ and $\varepsilon \in (0, 1)$,
the total number of DP state transitions $2 \cdot \mathrm{StateCount}$ is bounded by
$128 \, n^6 / \varepsilon = O(n^6 / \varepsilon)$. -/
theorem firstFPTAS_work_bound_general [NeZero n]
    (hp_nonneg : 0 ≤ I.pMax) {LB : ℤ} {ε : ℝ}
    (hLB_lo : I.pMax ≤ LB) (hLB : 0 < LB) (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    (2 * I.firstFPTASStateCount LB ε : ℝ) ≤ 128 * (n : ℝ) ^ 6 / ε := by
  have hn_pos : 1 ≤ n := NeZero.pos n
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hpi := I.firstFPTAS_profitLevels_general_bigO_le hp_nonneg hLB_lo hLB hε_pos
  have hcolor_sum := I.sum_colorClass_card_mul_succ_le
  have hstate_le :
      (I.firstFPTASStateCount LB ε : ℝ) ≤
        (2 * (n : ℝ)) ^ 2 * (5 * (n : ℝ) ^ 2 / ε + 3) * (2 * (n : ℝ) ^ 2) := by
    rw [I.firstFPTASStateCount_eq_sum_colorClass, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_add, Nat.cast_one]
    have hn1 : ((n : ℝ) + 1) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 := by nlinarith
    have hcs : ((∑ c : Fin m, (I.colorClass c).card * ((I.colorClass c).card + 1) : ℕ) : ℝ) ≤
        2 * (n : ℝ) ^ 2 := by exact_mod_cast hcolor_sum
    have hpi_nonneg : (0 : ℝ) ≤ (I.fptasProfitLevels LB ε : ℝ) := Nat.cast_nonneg _
    have hstep1 :
        ((n : ℝ) + 1) ^ 2 * (I.fptasProfitLevels LB ε : ℝ) ≤
          (2 * (n : ℝ)) ^ 2 * (I.fptasProfitLevels LB ε : ℝ) :=
      mul_le_mul_of_nonneg_right hn1 hpi_nonneg
    have hstep2 :
        ((n : ℝ) + 1) ^ 2 * (I.fptasProfitLevels LB ε : ℝ) *
            ((∑ c : Fin m, (I.colorClass c).card * ((I.colorClass c).card + 1) : ℕ) : ℝ) ≤
          (2 * (n : ℝ)) ^ 2 * (I.fptasProfitLevels LB ε : ℝ) * (2 * (n : ℝ) ^ 2) :=
      mul_le_mul hstep1 hcs (Nat.cast_nonneg _) (by positivity)
    have hstep3 :
        (2 * (n : ℝ)) ^ 2 * (I.fptasProfitLevels LB ε : ℝ) * (2 * (n : ℝ) ^ 2) ≤
          (2 * (n : ℝ)) ^ 2 * (5 * (n : ℝ) ^ 2 / ε + 3) * (2 * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi (by positivity)) (by positivity)
    exact le_trans hstep2 hstep3
  have hpi_sim : 5 * (n : ℝ) ^ 2 / ε + 3 ≤ 8 * (n : ℝ) ^ 2 / ε := by
    have heq : 5 * (n : ℝ) ^ 2 / ε + 3 = (5 * (n : ℝ) ^ 2 + 3 * ε) / ε := by field_simp
    rw [heq]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (n : ℝ)]) (le_of_lt hε_pos)
  have hpow : (2 * (n : ℝ)) ^ 2 * (8 * (n : ℝ) ^ 2 / ε) * (2 * (n : ℝ) ^ 2) =
      64 * (n : ℝ) ^ 6 / ε := by
    ring
  have hstep4 :
      (2 * (n : ℝ)) ^ 2 * (5 * (n : ℝ) ^ 2 / ε + 3) * (2 * (n : ℝ) ^ 2) ≤
        (2 * (n : ℝ)) ^ 2 * (8 * (n : ℝ) ^ 2 / ε) * (2 * (n : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi_sim (by positivity)) (by positivity)
  calc
    (2 * I.firstFPTASStateCount LB ε : ℝ) = 2 * (I.firstFPTASStateCount LB ε : ℝ) := rfl
    _ ≤ 2 * ((2 * (n : ℝ)) ^ 2 * (5 * (n : ℝ) ^ 2 / ε + 3) * (2 * (n : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hstate_le (by norm_num)
    _ ≤ 2 * ((2 * (n : ℝ)) ^ 2 * (8 * (n : ℝ) ^ 2 / ε) * (2 * (n : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hstep4 (by norm_num)
    _ = 128 * (n : ℝ) ^ 6 / ε := by
      rw [hpow]
      ring

/-- **Theorem 5.2, formal $O(n^5 / \varepsilon)$ asymptotic cost bound (nonnegative profits)**:
across all valid nonnegative-profit inputs $(n, m, I, \mathrm{LB}, \varepsilon)$ with $n \ge 1$,
$\mathrm{LB} > 0$, and $\varepsilon \in (0, 1)$, the total DP transition count
$2 \cdot \mathrm{StateCount}$ satisfies `Cslib.CostIsBigO` with respect to
$(n, \lceil 1/\varepsilon \rceil)$ and comparison function $(n, k) \mapsto n^5 k$. -/
theorem firstFPTAS_work_nonneg_costIsBigO :
    Cslib.CostIsBigO Filter.atTop (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 5 * (p.2 : ℝ))
      (fun inp : FirstFPTASNonnegInput ↦ (inp.n, Nat.ceil (1 / inp.ε)))
      (fun inp ↦
        let _ : NeZero inp.n := ⟨Nat.pos_iff_ne_zero.mp inp.hn⟩
        2 * inp.inst.firstFPTASStateCount inp.LB inp.ε) := by
  refine ⟨fun p : ℕ × ℕ ↦ 80 * (p.1 : ℝ) ^ 5 * (p.2 : ℝ), ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    dsimp only
    have h1 : (p.1 : ℝ) ≤ (q.1 : ℝ) := Nat.cast_le.mpr hpq.1
    have h2 : (p.2 : ℝ) ≤ (q.2 : ℝ) := Nat.cast_le.mpr hpq.2
    gcongr
  · intro p
    positivity
  · have hEq :
        (fun p : ℕ × ℕ ↦ 80 * (p.1 : ℝ) ^ 5 * (p.2 : ℝ)) =
          fun p : ℕ × ℕ ↦ 80 * ((p.1 : ℝ) ^ 5 * (p.2 : ℝ)) := by
      funext p
      ring
    rw [hEq]
    exact (Asymptotics.isBigO_refl _ Filter.atTop).const_mul_left 80
  · intro inp
    rcases inp with ⟨n, m, I, LB, ε, hn, hnonneg, hLB, hε_pos, hε_lt⟩
    let _ : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
    dsimp only
    have hbound := I.firstFPTAS_work_bound_nonneg hnonneg hLB hε_pos hε_lt
    have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil (1 / ε)
    calc
      ((2 * I.firstFPTASStateCount LB ε : ℕ) : ℝ) ≤ 80 * (n : ℝ) ^ 5 / ε := by
        exact_mod_cast hbound
      _ = 80 * (n : ℝ) ^ 5 * (1 / ε) := by ring
      _ ≤ 80 * (n : ℝ) ^ 5 * (Nat.ceil (1 / ε) : ℝ) := by gcongr

/-- **Theorem 5.2, formal $O(n^6 / \varepsilon)$ asymptotic cost bound (arbitrary profits)**:
across all valid inputs $(n, m, I, \mathrm{LB}, \varepsilon)$ with $n \ge 1$,
$0 \le p_{\max} \le \mathrm{LB}$, $\mathrm{LB} > 0$, and $\varepsilon \in (0, 1)$, the total DP
transition count $2 \cdot \mathrm{StateCount}$ satisfies `Cslib.CostIsBigO` with respect to
$(n, \lceil 1/\varepsilon \rceil)$ and comparison function $(n, k) \mapsto n^6 k$. -/
theorem firstFPTAS_work_general_costIsBigO :
    Cslib.CostIsBigO Filter.atTop (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 6 * (p.2 : ℝ))
      (fun inp : FirstFPTASGeneralInput ↦ (inp.n, Nat.ceil (1 / inp.ε)))
      (fun inp ↦
        let _ : NeZero inp.n := ⟨Nat.pos_iff_ne_zero.mp inp.hn⟩
        2 * inp.inst.firstFPTASStateCount inp.LB inp.ε) := by
  refine ⟨fun p : ℕ × ℕ ↦ 128 * (p.1 : ℝ) ^ 6 * (p.2 : ℝ), ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    dsimp only
    have h1 : (p.1 : ℝ) ≤ (q.1 : ℝ) := Nat.cast_le.mpr hpq.1
    have h2 : (p.2 : ℝ) ≤ (q.2 : ℝ) := Nat.cast_le.mpr hpq.2
    gcongr
  · intro p
    positivity
  · have hEq :
        (fun p : ℕ × ℕ ↦ 128 * (p.1 : ℝ) ^ 6 * (p.2 : ℝ)) =
          fun p : ℕ × ℕ ↦ 128 * ((p.1 : ℝ) ^ 6 * (p.2 : ℝ)) := by
      funext p
      ring
    rw [hEq]
    exact (Asymptotics.isBigO_refl _ Filter.atTop).const_mul_left 128
  · intro inp
    rcases inp with ⟨n, m, I, LB, ε, hn, hrange, hLB, hε_pos, hε_lt⟩
    let _ : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
    obtain ⟨hp_nonneg, hLB_lo⟩ := hrange inferInstance
    dsimp only
    have hbound := I.firstFPTAS_work_bound_general hp_nonneg hLB_lo hLB hε_pos hε_lt
    have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil (1 / ε)
    calc
      ((2 * I.firstFPTASStateCount LB ε : ℕ) : ℝ) ≤ 128 * (n : ℝ) ^ 6 / ε := by
        exact_mod_cast hbound
      _ = 128 * (n : ℝ) ^ 6 * (1 / ε) := by ring
      _ ≤ 128 * (n : ℝ) ^ 6 * (Nat.ceil (1 / ε) : ℝ) := by gcongr

end ColoredKnapsack

/-! ### Table 5.1: FPTAS on the Running Example (Example 1.1) -/

private theorem runningExample_profit_eq :
    runningExample.profit = ![4, 4, 11, 1, 12] := rfl

private theorem runningExample_pMax_eq : runningExample.pMax = 12 := by
  decide

private theorem runningExample_hasBoundedProfitRange :
    runningExample.HasBoundedProfitRange := by
  rw [ColoredKnapsack.hasBoundedProfitRange_iff, runningExample_pMax_eq]
  refine ⟨by omega, ?_⟩
  decide

/-- **Section 5 worked example (Table 5.1, on Example 1.1) — case $\varepsilon = 1/2$**:
on `runningExample` with $\mathrm{LB} = 12$, $\lambda = 6/5$, scaled profits are
$(3, 3, 9, 0, 10)$, $[z_{\min}, z_{\max}] = [0, 30]$, both $\{1, 4\}$ (profit $16$) and
$S^\star = \{1, 3, 4\}$ (profit $17$) achieve scaled profit $13$, and `firstFPTAS` returns a
feasible solution with $p(\hat S) \ge \frac{17}{2} = (1 - \varepsilon)\mathrm{OPT}$. -/
theorem runningExample_fptas_half :
    ColoredKnapsack.fptasScaleFactor 5 12 (1 / 2) = 6 / 5 ∧
    runningExample.scaledProfits 12 (1 / 2) = ![3, 3, 9, 0, 10] ∧
    runningExample.fptasZMin 12 (1 / 2) = 0 ∧
    runningExample.fptasZMax 12 (1 / 2) = 30 ∧
    (runningExample.scaledInstance 12 (1 / 2)).totalProfit {1, 4} = 13 ∧
    (runningExample.scaledInstance 12 (1 / 2)).totalProfit {1, 3, 4} = 13 ∧
    runningExample.IsFeasible (runningExample.firstFPTAS 12 (1 / 2)) ∧
    (17 / 2 : ℝ) ≤ (runningExample.totalProfit (runningExample.firstFPTAS 12 (1 / 2)) : ℝ) := by
  have hlam : ColoredKnapsack.fptasScaleFactor 5 12 (1 / 2) = 6 / 5 := by
    rw [ColoredKnapsack.fptasScaleFactor_def]
    norm_num
  have hvec : runningExample.scaledProfits 12 (1 / 2) = ![3, 3, 9, 0, 10] := by
    ext i
    rw [ColoredKnapsack.scaledProfits_apply, ColoredKnapsack.scaledProfit_def,
      runningExample_profit_eq, hlam]
    fin_cases i <;> simp <;> norm_num
  have hall_nonneg : ∀ i : Fin 5, 0 ≤ runningExample.profit i := by decide
  have hzmin : runningExample.fptasZMin 12 (1 / 2) = 0 :=
    runningExample.fptasZMin_of_forall_nonneg hall_nonneg
  have hzmax : runningExample.fptasZMax 12 (1 / 2) = 30 := by
    rw [runningExample.fptasZMax_of_forall_nonneg hall_nonneg,
      ColoredKnapsack.fptasUB_def, hlam]
    norm_num
  have hp14 : (runningExample.scaledInstance 12 (1 / 2)).totalProfit {1, 4} = 13 := by
    rw [ColoredKnapsack.scaledInstance_def, ColoredKnapsack.withProfit_totalProfit, hvec]
    decide
  have hp134 : (runningExample.scaledInstance 12 (1 / 2)).totalProfit {1, 3, 4} = 13 := by
    rw [ColoredKnapsack.scaledInstance_def, ColoredKnapsack.withProfit_totalProfit, hvec]
    decide
  have hopt : runningExample.opt = 17 := runningExample_isOptimal_star.2.2.2
  have hguar := runningExample.firstFPTAS_approx_guarantee (LB := 12) (ε := 1 / 2)
    runningExample_hasBoundedProfitRange
    (by rw [runningExample_pMax_eq]) (by omega)
    (by rw [ColoredKnapsack.fptasUB_def]; omega)
    (by norm_num) (by norm_num)
  rw [hopt] at hguar
  refine ⟨hlam, hvec, hzmin, hzmax, hp14, hp134,
    runningExample.firstFPTAS_isFeasible 12 (1 / 2), ?_⟩
  linarith

/-- **Section 5 worked example (Table 5.1, on Example 1.1) — case $\varepsilon = 1/100$**:
on `runningExample` with $\mathrm{LB} = 12$, $\lambda = 3/125$, scaled profits are
$(166, 166, 458, 41, 500)$, $[z_{\min}, z_{\max}] = [0, 1500]$, $S^\star = \{1, 3, 4\}$ achieves
scaled profit $707 > 666$, and `firstFPTAS` returns an optimal solution of true profit
$17 = \mathrm{OPT}$. -/
theorem runningExample_fptas_hundredth :
    ColoredKnapsack.fptasScaleFactor 5 12 (1 / 100) = 3 / 125 ∧
    runningExample.scaledProfits 12 (1 / 100) = ![166, 166, 458, 41, 500] ∧
    runningExample.fptasZMin 12 (1 / 100) = 0 ∧
    runningExample.fptasZMax 12 (1 / 100) = 1500 ∧
    (runningExample.scaledInstance 12 (1 / 100)).totalProfit {1, 4} = 666 ∧
    (runningExample.scaledInstance 12 (1 / 100)).totalProfit {1, 3, 4} = 707 ∧
    runningExample.IsOptimal (runningExample.firstFPTAS 12 (1 / 100)) := by
  have hlam : ColoredKnapsack.fptasScaleFactor 5 12 (1 / 100) = 3 / 125 := by
    rw [ColoredKnapsack.fptasScaleFactor_def]
    norm_num
  have hvec : runningExample.scaledProfits 12 (1 / 100) = ![166, 166, 458, 41, 500] := by
    ext i
    rw [ColoredKnapsack.scaledProfits_apply, ColoredKnapsack.scaledProfit_def,
      runningExample_profit_eq, hlam]
    fin_cases i <;> simp <;> norm_num
  have hall_nonneg : ∀ i : Fin 5, 0 ≤ runningExample.profit i := by decide
  have hzmin : runningExample.fptasZMin 12 (1 / 100) = 0 :=
    runningExample.fptasZMin_of_forall_nonneg hall_nonneg
  have hzmax : runningExample.fptasZMax 12 (1 / 100) = 1500 := by
    rw [runningExample.fptasZMax_of_forall_nonneg hall_nonneg,
      ColoredKnapsack.fptasUB_def, hlam]
    norm_num
  have hp14 : (runningExample.scaledInstance 12 (1 / 100)).totalProfit {1, 4} = 666 := by
    rw [ColoredKnapsack.scaledInstance_def, ColoredKnapsack.withProfit_totalProfit, hvec]
    decide
  have hp134 : (runningExample.scaledInstance 12 (1 / 100)).totalProfit {1, 3, 4} = 707 := by
    rw [ColoredKnapsack.scaledInstance_def, ColoredKnapsack.withProfit_totalProfit, hvec]
    decide
  have hopt : runningExample.opt = 17 := runningExample_isOptimal_star.2.2.2
  have hfeas := runningExample.firstFPTAS_isFeasible 12 (1 / 100)
  have hguar := runningExample.firstFPTAS_approx_guarantee (LB := 12) (ε := 1 / 100)
    runningExample_hasBoundedProfitRange
    (by rw [runningExample_pMax_eq]) (by omega)
    (by rw [ColoredKnapsack.fptasUB_def]; omega)
    (by norm_num) (by norm_num)
  have hle_opt := runningExample.totalProfit_le_opt hfeas
  rw [hopt] at hguar hle_opt
  have hprof_eq : runningExample.totalProfit (runningExample.firstFPTAS 12 (1 / 100)) = 17 := by
    have hgt16 : (16 : ℝ) <
        (runningExample.totalProfit (runningExample.firstFPTAS 12 (1 / 100)) : ℝ) := by
      linarith
    have hgt16_int : (16 : ℤ) <
        runningExample.totalProfit (runningExample.firstFPTAS 12 (1 / 100)) :=
      Int.cast_lt.mp hgt16
    omega
  refine ⟨hlam, hvec, hzmin, hzmax, hp14, hp134, hfeas, ?_⟩
  rw [hopt, hprof_eq]

end Papers.arxiv_2609_17713
