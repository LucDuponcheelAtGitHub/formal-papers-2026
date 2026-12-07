/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Moser, "Jacob's ladders and wander from
   Hardy-Littlewood integral (1918) to the $\zeta$-Platonic cube form of equivalent of the
   Fermat-Wiles theorem", arXiv:2610.37723v1, https://arxiv.org/abs/2610.37723v1. Original paper
   copyright (c) 2026 Jan Moser, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37723.SignalRectangles

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2610_37723.JacobsLadder

/-!
# Square Subdivisions of Rectangular Signals, Lemma 1, and Theorem 1

This module formalizes Sections 4.2 and 4.3 (eqs. (4.12)–(4.32)) of Jan Moser's preprint
`arXiv:2610.37723v1` (`JL83.tex`), subdividing the rectangular signals $\mathcal{A}_2(n)$ into
elementary squares $\mathcal{A}_3^{r,p}(n)$ and their union $\mathcal{A}_3(n)$ in $\mathbb{R}^2$,
and proving the bad-index estimate, good-index preservation, Lemma 1 (`mydef51`, eq. (4.31)), and
Theorem 1 (`mydef11`, eq. (4.32)) without extra paper-level assumptions for every admissible
ladder cutoff $\mu$.

## Main declarations

* `Papers.arxiv_2610_37723.subdivStep`, `Papers.arxiv_2610_37723.gridTimePoint`,
  `Papers.arxiv_2610_37723.gridHeightPoint`, `Papers.arxiv_2610_37723.squareCountQ`,
  `Papers.arxiv_2610_37723.IsBadIndex`, `Papers.arxiv_2610_37723.IsGoodIndex`,
  `Papers.arxiv_2610_37723.subSquareA3`, and `Papers.arxiv_2610_37723.squareUnionA3`:
  square edge length $\alpha_n = \frac{1}{6}(t_{n+1} - t_n)$, partition grids $\{t_n^r\}$ and
  $\{y_n^p\}$, layer count $q(n)$, bad/good index predicates, elementary squares
  $\mathcal{A}_3^{r,p}(n)$, and square approximation $\mathcal{A}_3(n)$ (eqs. (4.12)–(4.14),
  (4.20)–(4.29)).
* `Papers.arxiv_2610_37723.bad_signalRectA2_sum_isBigO` and
  `Papers.arxiv_2610_37723.good_signalRectA2_sum_isEquivalent`: negligible bad-index bound
  $\mathcal{O}(T / \ln^2 T)$ and asymptotic preservation over good indices (eqs. (4.16)–(4.19)).
* `Papers.arxiv_2610_37723.eventually_exists_goodIndex`: non-vacuity of good indices ($1 \le
  N_1(T)$ and $1 \le q(n)$) (eq. (4.20)).
* `Papers.arxiv_2610_37723.eq_4_25_hardyZ_sq_sub_q_isBigO`: height-approximation estimate
  $Z^2(\tilde{t}(n)) = \frac{1}{6}(t_{n+1} - t_n)q(n) + \mathcal{O}(1/\ln T)$ (eq. (4.25)).
* `Papers.arxiv_2610_37723.lemma1_uniform_rect_sub_square_area` and
  `Papers.arxiv_2610_37723.lemma1_rect_sub_square_area_isBigO`: Lemma 1 (`mydef51`,
  eqs. (4.30)–(4.31)), proving $|\mathcal{A}_2(n)| - |\mathcal{A}_3(n)| = \mathcal{O}(1/\ln^2 T)$.
* `Papers.arxiv_2610_37723.theorem1_squareUnionA3_sum_isEquivalent`: Theorem 1 (`mydef11`,
  eq. (4.32)), proving $\sum_{T < t_n < \overset{1}{T}(T)} |\mathcal{A}_3(n)| \sim (1 - c) T$.

## Source correspondence

* Equations (4.12)–(4.14), (4.20)–(4.29): Section 1 declarations.
* Equations (4.16)–(4.20), (4.25), (4.30)–(4.32), Lemma 1 (`mydef51`), and Theorem 1 (`mydef11`):
  Section 2 declarations.

## Formalization notes

* Equation (4.19) (`JL83.tex:736`) misprints $t_{\bar{n}}$ inside the summation index while
  defining the sum over good indices $n$ in the accompanying text.
-/

open Asymptotics Complex Filter MeasureTheory Set Topology

namespace Papers.arxiv_2610_37723

public section

/-! ### 1. Subdivision into squares $\mathcal{A}_3^{r,p}(n)$ and $\mathcal{A}_3(n)$ -/

/-- Elementary square edge length $\alpha_n = \frac{1}{6}(t_{n+1} - t_n)$ (eqs. (4.13), (4.22)). -/
noncomputable def subdivStep (tLocal : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / 6 : ℝ) * (tLocal (n + 1) - tLocal n)

/-- Defining formula for `subdivStep`. -/
theorem subdivStep_def (tLocal : ℕ → ℝ) (n : ℕ) :
    subdivStep tLocal n = (1 / 6 : ℝ) * (tLocal (n + 1) - tLocal n) := by
  rw [subdivStep]

/-- Nonnegativity of `subdivStep` when $t_n \le t_{n+1}$. -/
theorem subdivStep_nonneg {tLocal : ℕ → ℝ} {n : ℕ} (hle : tLocal n ≤ tLocal (n + 1)) :
    0 ≤ subdivStep tLocal n := by
  rw [subdivStep_def]
  linarith

/-- Positivity of `subdivStep` when $t_n < t_{n+1}$. -/
theorem subdivStep_pos {tLocal : ℕ → ℝ} {n : ℕ} (hlt : tLocal n < tLocal (n + 1)) :
    0 < subdivStep tLocal n := by
  rw [subdivStep_def]
  linarith

/-- Horizontal partition nodes $t_n^r = t_n + r \cdot \frac{1}{6}(t_{n+1} - t_n)$ for
$r = 0, \dots, 6$ (eqs. (4.12)–(4.13)). -/
noncomputable def gridTimePoint (tLocal : ℕ → ℝ) (n r : ℕ) : ℝ :=
  tLocal n + (r : ℝ) * subdivStep tLocal n

/-- Defining formula for `gridTimePoint`. -/
theorem gridTimePoint_def (tLocal : ℕ → ℝ) (n r : ℕ) :
    gridTimePoint tLocal n r = tLocal n + (r : ℝ) * subdivStep tLocal n := by
  rw [gridTimePoint]

/-- Step difference $t_n^{r+1} - t_n^r = \alpha_n$ (eq. (4.13)). -/
theorem gridTimePoint_succ_sub (tLocal : ℕ → ℝ) (n r : ℕ) :
    gridTimePoint tLocal n (r + 1) - gridTimePoint tLocal n r = subdivStep tLocal n := by
  simp only [gridTimePoint_def, Nat.cast_add, Nat.cast_one]
  ring

/-- Left endpoint value $t_n^0 = t_n$ (eq. (4.12)). -/
theorem gridTimePoint_zero (tLocal : ℕ → ℝ) (n : ℕ) :
    gridTimePoint tLocal n 0 = tLocal n := by
  simp [gridTimePoint_def]

/-- Right endpoint value $t_n^6 = t_{n+1}$ (eq. (4.12)). -/
theorem gridTimePoint_six (tLocal : ℕ → ℝ) (n : ℕ) :
    gridTimePoint tLocal n 6 = tLocal (n + 1) := by
  simp only [gridTimePoint_def, subdivStep_def, Nat.cast_ofNat]
  ring

/-- Vertical partition nodes $y_n^p = p \cdot \frac{1}{6}(t_{n+1} - t_n)$ (eqs. (4.21)–(4.22)). -/
noncomputable def gridHeightPoint (tLocal : ℕ → ℝ) (n p : ℕ) : ℝ :=
  (p : ℝ) * subdivStep tLocal n

/-- Defining formula for `gridHeightPoint`. -/
theorem gridHeightPoint_def (tLocal : ℕ → ℝ) (n p : ℕ) :
    gridHeightPoint tLocal n p = (p : ℝ) * subdivStep tLocal n := by
  rw [gridHeightPoint]

/-- Step difference $y_n^{p+1} - y_n^p = \alpha_n$ (eq. (4.22)). -/
theorem gridHeightPoint_succ_sub (tLocal : ℕ → ℝ) (n p : ℕ) :
    gridHeightPoint tLocal n (p + 1) - gridHeightPoint tLocal n p = subdivStep tLocal n := by
  simp only [gridHeightPoint_def, Nat.cast_add, Nat.cast_one]
  ring

/-- Number of vertical square layers $q(n) = \lfloor Z^2(\tilde{t}(n)) / \alpha_n \rfloor$
(eq. (4.24)). -/
noncomputable def squareCountQ (tLocal : ℕ → ℝ) (n : ℕ) : ℕ :=
  ⌊hardyZ (gramMeanPoint tLocal n) ^ 2 / subdivStep tLocal n⌋₊

/-- Defining formula for `squareCountQ`. -/
theorem squareCountQ_def (tLocal : ℕ → ℝ) (n : ℕ) :
    squareCountQ tLocal n = ⌊hardyZ (gramMeanPoint tLocal n) ^ 2 / subdivStep tLocal n⌋₊ := by
  rw [squareCountQ]

/-- Bad index predicate $Z^2(\tilde{t}(n)) < \frac{1}{6}(t_{n+1} - t_n)$ (case (A), eq. (4.14)). -/
def IsBadIndex (tLocal : ℕ → ℝ) (n : ℕ) : Prop :=
  hardyZ (gramMeanPoint tLocal n) ^ 2 < subdivStep tLocal n

/-- Unfolding equivalence for `IsBadIndex`. -/
@[simp]
theorem isBadIndex_iff (tLocal : ℕ → ℝ) (n : ℕ) :
    IsBadIndex tLocal n ↔ hardyZ (gramMeanPoint tLocal n) ^ 2 < subdivStep tLocal n := by
  rw [IsBadIndex]

/-- Good index predicate $Z^2(\tilde{t}(n)) \ge \frac{1}{6}(t_{n+1} - t_n)$ (eq. (4.20)). -/
def IsGoodIndex (tLocal : ℕ → ℝ) (n : ℕ) : Prop :=
  subdivStep tLocal n ≤ hardyZ (gramMeanPoint tLocal n) ^ 2

/-- Unfolding equivalence for `IsGoodIndex`. -/
@[simp]
theorem isGoodIndex_iff (tLocal : ℕ → ℝ) (n : ℕ) :
    IsGoodIndex tLocal n ↔ subdivStep tLocal n ≤ hardyZ (gramMeanPoint tLocal n) ^ 2 := by
  rw [IsGoodIndex]

/-- Bad indices are characterized by $q(n) = 0$ when $t_n < t_{n+1}$. -/
theorem isBadIndex_iff_squareCountQ_eq_zero {tLocal : ℕ → ℝ} {n : ℕ}
    (hlt : tLocal n < tLocal (n + 1)) :
    IsBadIndex tLocal n ↔ squareCountQ tLocal n = 0 := by
  have hpos := subdivStep_pos hlt
  rw [isBadIndex_iff, squareCountQ_def, Nat.floor_eq_zero, div_lt_one hpos]

/-- Good indices are characterized by $1 \le q(n)$ when $t_n < t_{n+1}$. -/
theorem isGoodIndex_iff_one_le_squareCountQ {tLocal : ℕ → ℝ} {n : ℕ}
    (hlt : tLocal n < tLocal (n + 1)) :
    IsGoodIndex tLocal n ↔ 1 ≤ squareCountQ tLocal n := by
  have hpos := subdivStep_pos hlt
  rw [isGoodIndex_iff, squareCountQ_def, Nat.one_le_floor_iff, le_div_iff₀ hpos, one_mul]

/-- Remainder bound (eqs. (4.23)–(4.24)): for every $n$ with $t_n < t_{n+1}$,
$0 \le Z^2(\tilde{t}(n)) - \alpha_n q(n) \le \alpha_n$. -/
theorem hardyZ_sq_sub_subdivStep_mul_q_bound {tLocal : ℕ → ℝ} {n : ℕ}
    (hlt : tLocal n < tLocal (n + 1)) :
    0 ≤ hardyZ (gramMeanPoint tLocal n) ^ 2 - subdivStep tLocal n * (squareCountQ tLocal n : ℝ) ∧
    hardyZ (gramMeanPoint tLocal n) ^ 2 - subdivStep tLocal n * (squareCountQ tLocal n : ℝ) ≤
      subdivStep tLocal n := by
  have hpos := subdivStep_pos hlt
  have hnn : 0 ≤ hardyZ (gramMeanPoint tLocal n) ^ 2 / subdivStep tLocal n :=
    div_nonneg (sq_nonneg _) (le_of_lt hpos)
  have hfloor_le : (squareCountQ tLocal n : ℝ) ≤
      hardyZ (gramMeanPoint tLocal n) ^ 2 / subdivStep tLocal n := by
    rw [squareCountQ_def]
    exact Nat.floor_le hnn
  have hlt_succ : hardyZ (gramMeanPoint tLocal n) ^ 2 / subdivStep tLocal n <
      (squareCountQ tLocal n : ℝ) + 1 := by
    rw [squareCountQ_def]
    exact Nat.lt_floor_add_one _
  constructor
  · have := (le_div_iff₀ hpos).mp hfloor_le
    linarith
  · have := (div_lt_iff₀ hpos).mp hlt_succ
    linarith

/-- Elementary square $\mathcal{A}_3^{r,p}(n) = [t_n^r, t_n^{r+1}] \times [y_n^p, y_n^{p+1}]$
for $r \in \{0, \dots, 5\}$ and $p \in \{0, \dots, q(n) - 1\}$ (eq. (4.26)). -/
noncomputable def subSquareA3 (tLocal : ℕ → ℝ) (n : ℕ) (r : Fin 6) (p : ℕ) : Set (ℝ × ℝ) :=
  rect2D (gridTimePoint tLocal n r.1) (gridTimePoint tLocal n (r.1 + 1))
    (gridHeightPoint tLocal n p) (gridHeightPoint tLocal n (p + 1))

/-- Defining formula for `subSquareA3`. -/
theorem subSquareA3_def (tLocal : ℕ → ℝ) (n : ℕ) (r : Fin 6) (p : ℕ) :
    subSquareA3 tLocal n r p =
      rect2D (gridTimePoint tLocal n r.1) (gridTimePoint tLocal n (r.1 + 1))
        (gridHeightPoint tLocal n p) (gridHeightPoint tLocal n (p + 1)) := by
  rw [subSquareA3]

/-- Area of each elementary square (eq. (4.27)):
$|\mathcal{A}_3^{r,p}(n)| = \frac{1}{36}(t_{n+1} - t_n)^2$. -/
theorem area2D_subSquareA3 {tLocal : ℕ → ℝ} {n : ℕ} (hle : tLocal n ≤ tLocal (n + 1))
    (r : Fin 6) (p : ℕ) :
    area2D (subSquareA3 tLocal n r p) = (1 / 36 : ℝ) * (tLocal (n + 1) - tLocal n) ^ 2 := by
  have htx : gridTimePoint tLocal n r.1 ≤ gridTimePoint tLocal n (r.1 + 1) := by
    linarith [gridTimePoint_succ_sub tLocal n r.1, subdivStep_nonneg hle]
  have hty : gridHeightPoint tLocal n p ≤ gridHeightPoint tLocal n (p + 1) := by
    linarith [gridHeightPoint_succ_sub tLocal n p, subdivStep_nonneg hle]
  rw [subSquareA3_def, area2D_rect2D htx hty, gridTimePoint_succ_sub, gridHeightPoint_succ_sub,
    subdivStep_def]
  ring

/-- The square approximation $\mathcal{A}_3(n) = \bigcup_{r=0}^5 \bigcup_{p=0}^{q(n)-1}
\mathcal{A}_3^{r,p}(n) \subset \mathbb{R}^2$ (eq. (4.28)). -/
noncomputable def squareUnionA3 (tLocal : ℕ → ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  ⋃ r : Fin 6, ⋃ p ∈ Finset.range (squareCountQ tLocal n), subSquareA3 tLocal n r p

/-- Defining formula for `squareUnionA3`. -/
theorem squareUnionA3_def (tLocal : ℕ → ℝ) (n : ℕ) :
    squareUnionA3 tLocal n =
      ⋃ r : Fin 6, ⋃ p ∈ Finset.range (squareCountQ tLocal n), subSquareA3 tLocal n r p := by
  rw [squareUnionA3]

private lemma volume_subSquareA3_inter_eq_zero {tLocal : ℕ → ℝ} {n : ℕ}
    (hle : tLocal n ≤ tLocal (n + 1)) {a b : Fin 6 × ℕ} (hne : a ≠ b) :
    MeasureTheory.volume (subSquareA3 tLocal n a.1 a.2 ∩ subSquareA3 tLocal n b.1 b.2) = 0 := by
  have hstep := subdivStep_nonneg hle
  by_cases hr : a.1 = b.1
  · have hp : a.2 ≠ b.2 := fun h ↦ hne (Prod.ext hr h)
    rcases Nat.lt_or_lt_of_ne hp with hlt | hlt
    · refine volume_rect2D_inter_eq_zero_of_le_vert ?_
      simp only [gridHeightPoint_def]
      have hcast : ((a.2 + 1 : ℕ) : ℝ) ≤ (b.2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      exact mul_le_mul_of_nonneg_right hcast hstep
    · rw [Set.inter_comm]
      refine volume_rect2D_inter_eq_zero_of_le_vert ?_
      simp only [gridHeightPoint_def]
      have hcast : ((b.2 + 1 : ℕ) : ℝ) ≤ (a.2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      exact mul_le_mul_of_nonneg_right hcast hstep
  · have hval : a.1.1 ≠ b.1.1 := Fin.val_ne_of_ne hr
    rcases Nat.lt_or_lt_of_ne hval with hlt | hlt
    · refine volume_rect2D_inter_eq_zero_of_le_horiz ?_
      simp only [gridTimePoint_def]
      have hcast : ((a.1.1 + 1 : ℕ) : ℝ) ≤ (b.1.1 : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [mul_le_mul_of_nonneg_right hcast hstep]
    · rw [Set.inter_comm]
      refine volume_rect2D_inter_eq_zero_of_le_horiz ?_
      simp only [gridTimePoint_def]
      have hcast : ((b.1.1 + 1 : ℕ) : ℝ) ≤ (a.1.1 : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [mul_le_mul_of_nonneg_right hcast hstep]

/-- Area of $\mathcal{A}_3(n)$ (eq. (4.29)):
$|\mathcal{A}_3(n)| = \sum_{r=1}^6 \sum_{p=1}^{q(n)} |\mathcal{A}_3^{r,p}(n)| =
\frac{1}{6}(t_{n+1} - t_n)^2 q(n)$. -/
theorem area2D_squareUnionA3 {tLocal : ℕ → ℝ} {n : ℕ} (hle : tLocal n ≤ tLocal (n + 1)) :
    area2D (squareUnionA3 tLocal n) =
      (1 / 6 : ℝ) * (tLocal (n + 1) - tLocal n) ^ 2 * (squareCountQ tLocal n : ℝ) := by
  let S : Finset (Fin 6 × ℕ) := Finset.univ ×ˢ Finset.range (squareCountQ tLocal n)
  have hunion : squareUnionA3 tLocal n = ⋃ x ∈ S, subSquareA3 tLocal n x.1 x.2 := by
    ext z
    simp only [squareUnionA3_def, S, Set.mem_iUnion, Finset.mem_product, Finset.mem_univ,
      true_and, Finset.mem_range, exists_prop, Prod.exists]
  have hvol : MeasureTheory.volume (squareUnionA3 tLocal n) =
      ∑ x ∈ S, MeasureTheory.volume (subSquareA3 tLocal n x.1 x.2) := by
    rw [hunion]
    exact volume_biUnion_eq_sum_of_inter_null S (fun x ↦ subSquareA3 tLocal n x.1 x.2)
      (fun _ _ ↦ measurableSet_rect2D _ _ _ _)
      (fun _ _ _ _ hne ↦ volume_subSquareA3_inter_eq_zero hle hne)
  have hfin : ∀ x ∈ S, MeasureTheory.volume (subSquareA3 tLocal n x.1 x.2) ≠ ⊤ := by
    intro x _
    rw [subSquareA3_def, rect2D_def, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [area2D_def, Measure.real, hvol, ENNReal.toReal_sum hfin]
  have hterm : ∀ x ∈ S,
      (MeasureTheory.volume (subSquareA3 tLocal n x.1 x.2)).toReal =
        (1 / 36 : ℝ) * (tLocal (n + 1) - tLocal n) ^ 2 := by
    intro x _
    change MeasureTheory.volume.real (subSquareA3 tLocal n x.1 x.2) = _
    rw [← area2D_def]
    exact area2D_subSquareA3 hle x.1 x.2
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_product, Finset.card_fin,
    Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-! ### 2. Bad-index bound, good-index sum, Lemma 1, and Theorem 1 -/

/-- Area bound (eq. (4.16)) for a bad index $\bar{n}$:
$|\mathcal{A}_2(\bar{n})| \le \frac{1}{6}(t_{\bar{n}+1} - t_{\bar{n}})^2$. -/
theorem bad_signalRectA2_bound {tLocal : ℕ → ℝ} {n : ℕ}
    (hle : tLocal n ≤ tLocal (n + 1)) (hbad : IsBadIndex tLocal n) :
    area2D (signalRectA2 tLocal n) ≤ (1 / 6 : ℝ) * (tLocal (n + 1) - tLocal n) ^ 2 := by
  rw [area2D_signalRectA2 hle]
  have hdt : 0 ≤ tLocal (n + 1) - tLocal n := sub_nonneg.mpr hle
  have hz : hardyZ (gramMeanPoint tLocal n) ^ 2 ≤ subdivStep tLocal n :=
    le_of_lt ((isBadIndex_iff tLocal n).mp hbad)
  calc
    hardyZ (gramMeanPoint tLocal n) ^ 2 * (tLocal (n + 1) - tLocal n)
      ≤ subdivStep tLocal n * (tLocal (n + 1) - tLocal n) :=
        mul_le_mul_of_nonneg_right hz hdt
    _ = (1 / 6 : ℝ) * (tLocal (n + 1) - tLocal n) ^ 2 := by
        rw [subdivStep_def]
        ring

/-- Finite set of bad local Gram indices $n \in \{1, \dots, N(T)\}$ where
$Z^2(\tilde{t}(n)) < \frac{1}{6}(t_{n+1} - t_n)$ (eq. (4.14)). -/
noncomputable def badGramIndices (μ : ℝ → ℝ) (T : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (localGramCount μ T)).filter (IsBadIndex (localGramPoint T))

/-- Membership characterization for `badGramIndices`. -/
@[simp]
theorem mem_badGramIndices_iff {μ : ℝ → ℝ} {T : ℝ} {n : ℕ} :
    n ∈ badGramIndices μ T ↔
      n ∈ Finset.Icc 1 (localGramCount μ T) ∧ IsBadIndex (localGramPoint T) n := by
  classical
  rw [badGramIndices]
  convert Finset.mem_filter

/-- Finite set of good local Gram indices $n \in \{1, \dots, N(T)\}$ where
$Z^2(\tilde{t}(n)) \ge \frac{1}{6}(t_{n+1} - t_n)$ (eq. (4.20)). -/
noncomputable def goodGramIndices (μ : ℝ → ℝ) (T : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (localGramCount μ T)).filter (IsGoodIndex (localGramPoint T))

/-- Membership characterization for `goodGramIndices`. -/
@[simp]
theorem mem_goodGramIndices_iff {μ : ℝ → ℝ} {T : ℝ} {n : ℕ} :
    n ∈ goodGramIndices μ T ↔
      n ∈ Finset.Icc 1 (localGramCount μ T) ∧ IsGoodIndex (localGramPoint T) n := by
  classical
  rw [goodGramIndices]
  convert Finset.mem_filter

/-- Equations (4.17)–(4.18): for every admissible cutoff $\mu$, the sum of rectangular areas over
bad indices satisfies $\sum_{\bar{n}} |\mathcal{A}_2(\bar{n})| = \mathcal{O}(T / \ln^2 T)$ as
$T \to \infty$. -/
theorem bad_signalRectA2_sum_isBigO {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) :
    (fun T : ℝ ↦
      ∑ n ∈ badGramIndices μ T, area2D (signalRectA2 (localGramPoint T) n)) =O[atTop]
      fun T : ℝ ↦ T / Real.log T ^ 2 := by
  have hN_bigO : (fun T : ℝ ↦ (localGramCount μ T : ℝ)) =O[atTop] fun T : ℝ ↦ T :=
    (localGramCount_isEquivalent hμ).isBigO.trans
      ((isBigO_refl (fun T : ℝ ↦ T) atTop).const_mul_left _)
  rw [isBigO_iff] at hN_bigO ⊢
  obtain ⟨CN, hCN_ev⟩ := hN_bigO
  refine ⟨(1 / 6 : ℝ) * (4 * Real.pi) ^ 2 * CN, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_localGram_partition hμ,
    eventually_localGram_step_le_div_log, hCN_ev] with
    T hT1 ⟨_, _, _, _, _, _, _, _, hmono⟩ hstep_le hCN
  have hTpos : 0 < T := zero_lt_one.trans hT1
  have hlogpos : 0 < Real.log T := Real.log_pos hT1
  have hsum_nn : 0 ≤
      ∑ n ∈ badGramIndices μ T, area2D (signalRectA2 (localGramPoint T) n) :=
    Finset.sum_nonneg fun _ _ ↦ area2D_nonneg _
  rw [Real.norm_of_nonneg hsum_nn,
    Real.norm_of_nonneg (div_nonneg hTpos.le (sq_nonneg _))]
  have hterm : ∀ n ∈ badGramIndices μ T,
      area2D (signalRectA2 (localGramPoint T) n) ≤
        (1 / 6 : ℝ) * (4 * Real.pi) ^ 2 / Real.log T ^ 2 := by
    intro n hn
    rw [mem_badGramIndices_iff] at hn
    have hle : localGramPoint T n ≤ localGramPoint T (n + 1) :=
      le_of_lt (hmono (Nat.lt_succ_self n))
    have hdt_nn : 0 ≤ localGramPoint T (n + 1) - localGramPoint T n := sub_nonneg.mpr hle
    have hsq : (localGramPoint T (n + 1) - localGramPoint T n) ^ 2 ≤
        (4 * Real.pi / Real.log T) ^ 2 :=
      pow_le_pow_left₀ hdt_nn (hstep_le n) 2
    calc
      area2D (signalRectA2 (localGramPoint T) n)
        ≤ (1 / 6 : ℝ) * (localGramPoint T (n + 1) - localGramPoint T n) ^ 2 :=
          bad_signalRectA2_bound hle hn.2
      _ ≤ (1 / 6 : ℝ) * (4 * Real.pi / Real.log T) ^ 2 := by linarith
      _ = (1 / 6 : ℝ) * (4 * Real.pi) ^ 2 / Real.log T ^ 2 := by ring
  have hsub_icc : badGramIndices μ T ⊆ Finset.Icc 1 (localGramCount μ T) := by
    intro n hn
    exact (mem_badGramIndices_iff.mp hn).1
  have hcard_le : ((badGramIndices μ T).card : ℝ) ≤ (localGramCount μ T : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub_icc)
      (by simp only [Nat.card_Icc, add_tsub_cancel_right, le_rfl])
  have hCN_bound : (localGramCount μ T : ℝ) ≤ CN * T := by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hTpos.le] at hCN
    exact hCN
  calc
    ∑ n ∈ badGramIndices μ T, area2D (signalRectA2 (localGramPoint T) n)
      ≤ ∑ _n ∈ badGramIndices μ T, ((1 / 6 : ℝ) * (4 * Real.pi) ^ 2 / Real.log T ^ 2) :=
        Finset.sum_le_sum hterm
    _ = ((badGramIndices μ T).card : ℝ) *
          ((1 / 6 : ℝ) * (4 * Real.pi) ^ 2 / Real.log T ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (localGramCount μ T : ℝ) * ((1 / 6 : ℝ) * (4 * Real.pi) ^ 2 / Real.log T ^ 2) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ ≤ (CN * T) * ((1 / 6 : ℝ) * (4 * Real.pi) ^ 2 / Real.log T ^ 2) :=
        mul_le_mul_of_nonneg_right hCN_bound (by positivity)
    _ = (1 / 6 : ℝ) * (4 * Real.pi) ^ 2 * CN * (T / Real.log T ^ 2) := by ring

/-- Equation (4.19): for every admissible cutoff $\mu$, restricting the rectangular sum to good
indices ($Z^2(\tilde{t}(n)) \ge \frac{1}{6}(t_{n+1} - t_n)$) preserves the asymptotic
$\sum_{n \text{ good}} |\mathcal{A}_2(n)| \sim (1 - c) T$. -/
theorem good_signalRectA2_sum_isEquivalent {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) :
    (fun T : ℝ ↦
      ∑ n ∈ goodGramIndices μ T, area2D (signalRectA2 (localGramPoint T) n)) ~[atTop]
      fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * T := by
  have htot := signalRectA2_sum_isEquivalent hμ
  have hbad_O := bad_signalRectA2_sum_isBigO hμ
  have hlog_sq : Tendsto (fun T : ℝ ↦ Real.log T ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp Real.tendsto_log_atTop
  have hinv_o : (fun T : ℝ ↦ 1 / Real.log T ^ 2) =o[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
    rw [isLittleO_one_iff]
    exact tendsto_const_nhds.div_atTop hlog_sq
  have hdiv_o : (fun T : ℝ ↦ T / Real.log T ^ 2) =o[atTop]
      fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * T := by
    have h1 : (fun T : ℝ ↦ T * (1 / Real.log T ^ 2)) =o[atTop] fun T : ℝ ↦ T * 1 :=
      (isBigO_refl (fun T : ℝ ↦ T) atTop).mul_isLittleO hinv_o
    have h2 : (fun T : ℝ ↦ T) =O[atTop] fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * T :=
      (isBigO_refl (fun T : ℝ ↦ T) atTop).const_mul_right one_sub_eulerMascheroniConstant_ne_zero
    have h3 : (fun T : ℝ ↦ T / Real.log T ^ 2) =o[atTop] fun T : ℝ ↦ T := by
      simpa only [mul_one, mul_one_div] using h1
    exact h3.trans_isBigO h2
  have hbad_o := hbad_O.trans_isLittleO hdiv_o
  have hsplit : ∀ T : ℝ,
      ∑ n ∈ goodGramIndices μ T, area2D (signalRectA2 (localGramPoint T) n) =
      (∑ n ∈ Finset.Icc 1 (localGramCount μ T), area2D (signalRectA2 (localGramPoint T) n)) -
      (∑ n ∈ badGramIndices μ T, area2D (signalRectA2 (localGramPoint T) n)) := by
    intro T
    classical
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (localGramCount μ T))
      (fun n ↦ IsGoodIndex (localGramPoint T) n)
      (fun n ↦ area2D (signalRectA2 (localGramPoint T) n))
    have hgood : (Finset.Icc 1 (localGramCount μ T)).filter
        (fun n ↦ IsGoodIndex (localGramPoint T) n) = goodGramIndices μ T := by
      ext n
      simp only [Finset.mem_filter, mem_goodGramIndices_iff]
    have hbad : (Finset.Icc 1 (localGramCount μ T)).filter
        (fun n ↦ ¬ IsGoodIndex (localGramPoint T) n) = badGramIndices μ T := by
      ext n
      simp only [Finset.mem_filter, mem_badGramIndices_iff, isGoodIndex_iff, isBadIndex_iff,
        not_le]
    rw [hgood, hbad] at hpart
    linarith
  have hsub := htot.sub_isLittleO hbad_o
  exact hsub.congr_left (Eventually.of_forall fun T ↦ (hsplit T).symm)

/-- Non-vacuity of the good-index class (eq. (4.20)): for every admissible cutoff $\mu$,
eventually as $T \to \infty$ there exists at least one good index $n \in [1, N(T)]$ (so
$1 \le N_1(T)$ and $1 \le q(n)$ for such $n$). -/
theorem eventually_exists_goodIndex {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) :
    ∀ᶠ T : ℝ in atTop,
      1 ≤ (goodGramIndices μ T).card ∧
      ∃ n ∈ Finset.Icc 1 (localGramCount μ T),
        IsGoodIndex (localGramPoint T) n ∧ 1 ≤ squareCountQ (localGramPoint T) n := by
  let S : ℝ → ℝ := fun T ↦
    ∑ n ∈ goodGramIndices μ T, area2D (signalRectA2 (localGramPoint T) n)
  have hdiv : Tendsto (fun T : ℝ ↦ S T / ((1 - Real.eulerMascheroniConstant) * T))
      atTop (nhds 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp (good_signalRectA2_sum_isEquivalent hμ)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact mul_ne_zero one_sub_eulerMascheroniConstant_ne_zero hT.ne'
  have hS_pos : ∀ᶠ T : ℝ in atTop, 0 < S T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hdiv.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with T hT hratio
    have hc : 0 < (1 - Real.eulerMascheroniConstant) * T :=
      mul_pos one_sub_eulerMascheroniConstant_pos hT
    exact lt_trans (by positivity) ((lt_div_iff₀ hc).mp hratio)
  filter_upwards [eventually_localGram_partition hμ, hS_pos] with
    T ⟨_, _, _, _, _, _, _, _, hmono⟩ hpos
  have hne : (goodGramIndices μ T).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hzero : S T = 0 := by simp [S, hempty]
    linarith
  obtain ⟨n, hn⟩ := hne
  have hn' := mem_goodGramIndices_iff.mp hn
  refine ⟨Finset.Nonempty.card_pos ⟨n, hn⟩, n, hn'.1, hn'.2, ?_⟩
  exact (isGoodIndex_iff_one_le_squareCountQ (hmono (Nat.lt_succ_self n))).mp hn'.2

/-- Equation (4.25), uniform form: for every $n \in \mathbb{N}$ simultaneously as $T \to \infty$,
$|Z^2(\tilde{t}(n)) - \frac{1}{6}(t_{n+1} - t_n)q(n)| \le \frac{2\pi}{3 \ln T}$. -/
theorem eq_4_25_uniform_hardyZ_sq_sub_q :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ n : ℕ,
      |hardyZ (gramMeanPoint (localGramPoint T) n) ^ 2 -
        subdivStep (localGramPoint T) n * (squareCountQ (localGramPoint T) n : ℝ)| ≤
        C / Real.log T := by
  refine ⟨2 * Real.pi / 3, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    tendsto_localGramIdx0_atTop.eventually_ge_atTop 1,
    eventually_localGram_step_le_div_log] with T hT1 h0 hstep n
  have hlogpos : 0 < Real.log T := Real.log_pos hT1
  have hmono := localGramPoint_strictMono h0
  obtain ⟨hlo, hhi⟩ := hardyZ_sq_sub_subdivStep_mul_q_bound (hmono (Nat.lt_succ_self n))
  rw [abs_of_nonneg hlo]
  calc
    hardyZ (gramMeanPoint (localGramPoint T) n) ^ 2 -
        subdivStep (localGramPoint T) n * (squareCountQ (localGramPoint T) n : ℝ)
      ≤ subdivStep (localGramPoint T) n := hhi
    _ = (1 / 6 : ℝ) * (localGramPoint T (n + 1) - localGramPoint T n) := subdivStep_def _ _
    _ ≤ (1 / 6 : ℝ) * (4 * Real.pi / Real.log T) := by linarith [hstep n]
    _ = (2 * Real.pi / 3) / Real.log T := by ring

/-- Equation (4.25): for every index sequence $n(T)$,
$Z^2(\tilde{t}(n(T))) - \frac{1}{6}(t_{n(T)+1} - t_{n(T)})q(n(T)) = \mathcal{O}(1 / \ln T)$
as $T \to \infty$. -/
theorem eq_4_25_hardyZ_sq_sub_q_isBigO (idx : ℝ → ℕ) :
    (fun T : ℝ ↦
      hardyZ (gramMeanPoint (localGramPoint T) (idx T)) ^ 2 -
        subdivStep (localGramPoint T) (idx T) *
          (squareCountQ (localGramPoint T) (idx T) : ℝ)) =O[atTop]
      fun T : ℝ ↦ 1 / Real.log T := by
  obtain ⟨C, _, hC_ev⟩ := eq_4_25_uniform_hardyZ_sq_sub_q
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), hC_ev] with T hT1 hC
  have hlogpos : 0 < Real.log T := Real.log_pos hT1
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  calc
    |hardyZ (gramMeanPoint (localGramPoint T) (idx T)) ^ 2 -
        subdivStep (localGramPoint T) (idx T) * (squareCountQ (localGramPoint T) (idx T) : ℝ)|
      ≤ C / Real.log T := hC (idx T)
    _ = C * (1 / Real.log T) := by ring

/-- Pointwise sandwich bound for every $n$ with $t_n < t_{n+1}$ (eqs. (4.30)–(4.31)):
$0 \le |\mathcal{A}_2(n)| - |\mathcal{A}_3(n)| \le \frac{1}{6}(t_{n+1} - t_n)^2$. -/
theorem area2D_signalRectA2_sub_squareUnionA3_bound {tLocal : ℕ → ℝ} {n : ℕ}
    (hlt : tLocal n < tLocal (n + 1)) :
    0 ≤ area2D (signalRectA2 tLocal n) - area2D (squareUnionA3 tLocal n) ∧
    area2D (signalRectA2 tLocal n) - area2D (squareUnionA3 tLocal n) ≤
      (1 / 6 : ℝ) * (tLocal (n + 1) - tLocal n) ^ 2 := by
  have hle : tLocal n ≤ tLocal (n + 1) := le_of_lt hlt
  have hdt : 0 ≤ tLocal (n + 1) - tLocal n := sub_nonneg.mpr hle
  obtain ⟨hrem_lo, hrem_hi⟩ := hardyZ_sq_sub_subdivStep_mul_q_bound hlt
  have hdiff : area2D (signalRectA2 tLocal n) - area2D (squareUnionA3 tLocal n) =
      (hardyZ (gramMeanPoint tLocal n) ^ 2 -
        subdivStep tLocal n * (squareCountQ tLocal n : ℝ)) *
        (tLocal (n + 1) - tLocal n) := by
    rw [area2D_signalRectA2 hle, area2D_squareUnionA3 hle, subdivStep_def]
    ring
  rw [hdiff]
  refine ⟨mul_nonneg hrem_lo hdt, ?_⟩
  calc
    (hardyZ (gramMeanPoint tLocal n) ^ 2 -
        subdivStep tLocal n * (squareCountQ tLocal n : ℝ)) *
        (tLocal (n + 1) - tLocal n)
      ≤ subdivStep tLocal n * (tLocal (n + 1) - tLocal n) :=
        mul_le_mul_of_nonneg_right hrem_hi hdt
    _ = (1 / 6 : ℝ) * (tLocal (n + 1) - tLocal n) ^ 2 := by
        rw [subdivStep_def]
        ring

/-- **Lemma 1, All-Index Uniform Form** (`mydef51`, eqs. (4.30)–(4.31)): uniformly over all
$n \in \mathbb{N}$, $|\mathcal{A}_2(n)| - |\mathcal{A}_3(n)| = \mathcal{O}(1 / \ln^2 T)$ as
$T \to \infty$. -/
theorem lemma1_all_rect_sub_square_area :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ n : ℕ,
      |area2D (signalRectA2 (localGramPoint T) n) -
        area2D (squareUnionA3 (localGramPoint T) n)| ≤
        C / Real.log T ^ 2 := by
  refine ⟨(1 / 6 : ℝ) * (4 * Real.pi) ^ 2, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    tendsto_localGramIdx0_atTop.eventually_ge_atTop 1,
    eventually_localGram_step_le_div_log] with T hT1 h0 hstep n
  have hlogpos : 0 < Real.log T := Real.log_pos hT1
  have hmono := localGramPoint_strictMono h0
  have hlt : localGramPoint T n < localGramPoint T (n + 1) := hmono (Nat.lt_succ_self n)
  obtain ⟨hlo, hhi⟩ := area2D_signalRectA2_sub_squareUnionA3_bound hlt
  rw [abs_of_nonneg hlo]
  have hdt_nn : 0 ≤ localGramPoint T (n + 1) - localGramPoint T n := sub_nonneg.mpr hlt.le
  have hsq : (localGramPoint T (n + 1) - localGramPoint T n) ^ 2 ≤
      (4 * Real.pi / Real.log T) ^ 2 :=
    pow_le_pow_left₀ hdt_nn (hstep n) 2
  calc
    area2D (signalRectA2 (localGramPoint T) n) - area2D (squareUnionA3 (localGramPoint T) n)
      ≤ (1 / 6 : ℝ) * (localGramPoint T (n + 1) - localGramPoint T n) ^ 2 := hhi
    _ ≤ (1 / 6 : ℝ) * (4 * Real.pi / Real.log T) ^ 2 := by linarith
    _ = (1 / 6 : ℝ) * (4 * Real.pi) ^ 2 / Real.log T ^ 2 := by ring

/-- **Lemma 1, Uniform Form** (`mydef51`, eq. (4.31)): uniformly over all
$n = 1, \dots, N(T)$, $|\mathcal{A}_2(n)| - |\mathcal{A}_3(n)| = \mathcal{O}(1 / \ln^2 T)$
as $T \to \infty$. -/
theorem lemma1_uniform_rect_sub_square_area {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ n ∈ Finset.Icc 1 (localGramCount μ T),
      |area2D (signalRectA2 (localGramPoint T) n) -
        area2D (squareUnionA3 (localGramPoint T) n)| ≤
        C / Real.log T ^ 2 := by
  obtain ⟨C, hC_pos, hC_ev⟩ := lemma1_all_rect_sub_square_area
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [eventually_localGram_partition hμ, hC_ev] with T _ hC n _
  exact hC n

/-- **Lemma 1** (`mydef51`, eq. (4.31)): for every index family $n(T) \in \mathbb{N}$,
$|\mathcal{A}_2(n(T))| - |\mathcal{A}_3(n(T))| = \mathcal{O}(1 / \ln^2 T)$ as $T \to \infty$. -/
theorem lemma1_rect_sub_square_area_isBigO (idx : ℝ → ℕ) :
    (fun T : ℝ ↦
      area2D (signalRectA2 (localGramPoint T) (idx T)) -
        area2D (squareUnionA3 (localGramPoint T) (idx T))) =O[atTop]
      fun T : ℝ ↦ 1 / Real.log T ^ 2 := by
  obtain ⟨C, _, hC_ev⟩ := lemma1_all_rect_sub_square_area
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), hC_ev] with T hT1 hC
  have hlogpos : 0 < Real.log T := Real.log_pos hT1
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  calc
    |area2D (signalRectA2 (localGramPoint T) (idx T)) -
        area2D (squareUnionA3 (localGramPoint T) (idx T))|
      ≤ C / Real.log T ^ 2 := hC (idx T)
    _ = C * (1 / Real.log T ^ 2) := by ring

/-- **Theorem 1** (`mydef11`, eq. (4.32)): for every admissible cutoff $\mu$, the sum of the
square-approximation areas over $T < t_n < \overset{1}{T}(T)$ satisfies
$\sum_{n=1}^{N(T)} |\mathcal{A}_3(n)| \sim (1 - c) T$ as $T \to \infty$. -/
theorem theorem1_squareUnionA3_sum_isEquivalent {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) :
    (fun T : ℝ ↦
      ∑ n ∈ Finset.Icc 1 (localGramCount μ T), area2D (squareUnionA3 (localGramPoint T) n)) ~[atTop]
      fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * T := by
  obtain ⟨C, _, hC_ev⟩ := lemma1_uniform_rect_sub_square_area hμ
  have htot := signalRectA2_sum_isEquivalent hμ
  have hN_asymp := localGramCount_isEquivalent hμ
  have hN_bigO : (fun T : ℝ ↦ (localGramCount μ T : ℝ)) =O[atTop] fun T : ℝ ↦ T :=
    hN_asymp.isBigO.trans ((isBigO_refl (fun T : ℝ ↦ T) atTop).const_mul_left _)
  have hdiff_bigO :
      (fun T : ℝ ↦
        (∑ n ∈ Finset.Icc 1 (localGramCount μ T), area2D (signalRectA2 (localGramPoint T) n)) -
        (∑ n ∈ Finset.Icc 1 (localGramCount μ T),
          area2D (squareUnionA3 (localGramPoint T) n))) =O[atTop]
        fun T : ℝ ↦ T / Real.log T ^ 2 := by
    rw [isBigO_iff] at hN_bigO ⊢
    obtain ⟨CN, hCN_ev⟩ := hN_bigO
    refine ⟨C * CN, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_localGram_partition hμ,
      hC_ev, hCN_ev] with T hT1 ⟨_, _, _, _, _, _, _, _, hmono⟩ hC hCN
    have hTpos : 0 < T := zero_lt_one.trans hT1
    have hlogpos : 0 < Real.log T := Real.log_pos hT1
    rw [← Finset.sum_sub_distrib]
    have hnn : 0 ≤ ∑ n ∈ Finset.Icc 1 (localGramCount μ T),
        (area2D (signalRectA2 (localGramPoint T) n) -
          area2D (squareUnionA3 (localGramPoint T) n)) := by
      refine Finset.sum_nonneg fun n _ ↦ ?_
      exact (area2D_signalRectA2_sub_squareUnionA3_bound (hmono (Nat.lt_succ_self n))).1
    rw [Real.norm_of_nonneg hnn,
      Real.norm_of_nonneg (div_nonneg hTpos.le (sq_nonneg _))]
    have hterm : ∀ n ∈ Finset.Icc 1 (localGramCount μ T),
        area2D (signalRectA2 (localGramPoint T) n) -
          area2D (squareUnionA3 (localGramPoint T) n) ≤
          C / Real.log T ^ 2 := by
      intro n hn
      have hsub_nn :=
        (area2D_signalRectA2_sub_squareUnionA3_bound (hmono (Nat.lt_succ_self n))).1
      rw [← abs_of_nonneg hsub_nn]
      exact hC n hn
    have hCN_bound : (localGramCount μ T : ℝ) ≤ CN * T := by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hTpos.le] at hCN
      exact hCN
    calc
      ∑ n ∈ Finset.Icc 1 (localGramCount μ T),
          (area2D (signalRectA2 (localGramPoint T) n) -
            area2D (squareUnionA3 (localGramPoint T) n))
        ≤ ∑ _n ∈ Finset.Icc 1 (localGramCount μ T), (C / Real.log T ^ 2) :=
          Finset.sum_le_sum hterm
      _ = (localGramCount μ T : ℝ) * (C / Real.log T ^ 2) := by
          rw [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
      _ ≤ (CN * T) * (C / Real.log T ^ 2) :=
          mul_le_mul_of_nonneg_right hCN_bound (by positivity)
      _ = C * CN * (T / Real.log T ^ 2) := by ring
  have hlog_sq : Tendsto (fun T : ℝ ↦ Real.log T ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp Real.tendsto_log_atTop
  have hinv_o : (fun T : ℝ ↦ 1 / Real.log T ^ 2) =o[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
    rw [isLittleO_one_iff]
    exact tendsto_const_nhds.div_atTop hlog_sq
  have hdiv_o : (fun T : ℝ ↦ T / Real.log T ^ 2) =o[atTop]
      fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * T := by
    have h1 : (fun T : ℝ ↦ T * (1 / Real.log T ^ 2)) =o[atTop] fun T : ℝ ↦ T * 1 :=
      (isBigO_refl (fun T : ℝ ↦ T) atTop).mul_isLittleO hinv_o
    have h2 : (fun T : ℝ ↦ T) =O[atTop] fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * T :=
      (isBigO_refl (fun T : ℝ ↦ T) atTop).const_mul_right one_sub_eulerMascheroniConstant_ne_zero
    have h3 : (fun T : ℝ ↦ T / Real.log T ^ 2) =o[atTop] fun T : ℝ ↦ T := by
      simpa only [mul_one, mul_one_div] using h1
    exact h3.trans_isBigO h2
  have hdiff_o := hdiff_bigO.trans_isLittleO hdiv_o
  have hsub := htot.sub_isLittleO hdiff_o
  refine hsub.congr' ?_ (EventuallyEq.refl _ _)
  exact Eventually.of_forall fun T ↦ by
    simp only [Pi.sub_apply]
    ring

end

end Papers.arxiv_2610_37723
