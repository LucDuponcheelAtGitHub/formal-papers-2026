module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Duaa Abdullah, "Analysis of
   the Density of Words under Morphism $\{a,b\}$", arXiv:2601.06150 (v2),
   https://arxiv.org/abs/2601.06150. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.BlockSubstitution
public import PaperLib.Combinatorics.Words.FibonacciWord
public import Papers.arxiv_2601_06150.Preliminaries

import PaperLib.Combinatorics.Words.FibonacciDensity
import PaperLib.NumberTheory.Beatty.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Mechanical Representation, Asymptotic Densities, Discrepancy, and Prefix Series of the Fibonacci
Word

This module formalizes Section 3 and Sections 4.1–4.4 of Jasem Hamoud and Duaa Abdullah,
*"Analysis of the Density of Words under Morphism $\{a,b\}$"* (`arXiv:2601.06150v2`), in Lean with
standard axioms. It establishes the complementary Beatty representation of the infinite Fibonacci
word in terms of $\varphi = (1 + \sqrt{5}) / 2$ and $\varphi^2 = \varphi + 1$, exact closed-form
and asymptotic letter densities, local factor structure and length-$3$ factor classification,
uniform $O(1)$ discrepancy bounds (sharpened to $C = 1$) on finite prefixes, weighted polynomial
and formal power series prefix identities, the equivalence between the unique prolongable morphic
fixed point (as a limit in the prefix ultrametric space) and the mechanical Beatty sequence, and
geometric staircase and finite Beatty coordinate properties.

## Main declarations

- **Complementary golden-ratio Beatty partition and mechanical Fibonacci word**:
  `beattyPhiSet`, `beattyPhiSqSet`, `disjoint_beattyPhiSet_beattyPhiSqSet`,
  `beattyPhiSet_union_beattyPhiSqSet`, `natSeq_goldenRatio_sq`, `mechanicalFibonacciWord`,
  `mechanicalFibonacciWord_eq_false_iff`, `mechanicalFibonacciWord_eq_true_iff`,
  `mechanicalFibonacciWord_eq_fibonacciWord`, `fibonacciWord_eq_false_iff_mem_beattyPhiSet`, and
  `fibonacciWord_eq_true_iff_mem_beattyPhiSqSet`.
- **Prefix symbol counts and asymptotic densities**:
  `countOnesPrefix`, `countZerosPrefix`, `countZerosPrefix_eq_sub`,
  `countOnesPrefix_fibonacciWord`, `countZerosPrefix_fibonacciWord`, `HasSymbolDensity`,
  `symbolDensity`, `HasSymbolDensity.symbolDensity_eq`, `hasSymbolDensity_add_eq_one`,
  `hasSymbolDensity_false_fibonacciWord`, `hasSymbolDensity_true_fibonacciWord`,
  `symbolDensity_false_fibonacciWord`, `symbolDensity_true_fibonacciWord`,
  `symbolDensity_true_lt_false_fibonacciWord`, and `symbolDensity_true_div_false_fibonacciWord`.
- **Local factor avoidance and sharp length-$3$ factor classification**:
  `fibonacciWord_avoids_11`, `infSlice_fibonacciWord_four_three`,
  `isFactorOfInf_101_fibonacciWord`, `not_forall_length_three_factor_count_true_eq_one`,
  `forall_infix_length_three_fibonacciWordIter_three`,
  `isFactorOfInf_length_three_fibonacciWord_iff`,
  `count_length_three_factor_fibonacciWord`, and
  `count_bounds_length_three_factor_fibonacciWord`.
- **Quantitative prefix discrepancy and combined density summary**:
  `abs_countOnesPrefix_fibonacciWord_sub_le_one`,
  `abs_countZerosPrefix_fibonacciWord_sub_le_one`,
  `exists_prefix_discrepancy_bound_fibonacciWord`, and `summary_density_fibonacciWord`.
- **Linearized polynomial and formal series identities for the $1$-indexed Fibonacci word**:
  `fibWordSeqNat`, `fibWordSeqNat_eq_zero_iff_mem_beattyPhiSet`,
  `fibWordSeqNat_eq_one_iff_mem_beattyPhiSqSet`, `sum_Icc_fibWordSeqNat`,
  `sum_weighted_pow_fibWordSeqNat_nat`, `sum_weighted_pow_fibWordSeqNat`,
  `sum_weighted_pow_fibWordSeqNat_iter_nat`, `sum_weighted_pow_fibWordSeqNat_iter`, and
  `formalSeries_weighted_pow_fibWordSeqNat`.
- **Morphic fixed-point uniqueness, ultrametric convergence, staircase path, and Beatty table**:
  `fibonacciMorphismEnd`, `isProlongableAt_fibonacciMorphismEnd`,
  `morphicFixedPoint_fibonacciMorphismEnd`, `isInfiniteFixedPoint_fibonacciWord`,
  `eq_fibonacciWord_of_isInfiniteFixedPoint`, `fibIterInfiniteWord`,
  `tendsto_fibIterInfiniteWord`, `sec2_proposition2`, `wordStaircasePath`,
  `abs_snd_wordStaircasePath_fibonacciWord_sub_le_one`, `fig1TikzVertices`, `fig1TikzLabels`,
  `wordStaircasePath_fibonacciWord_two_ne_fig1`, `fig1TikzLabels_not_factor_fibonacciWord`,
  `fig2BeattyPhi30`, `fig2BeattyPhiSq30`, `natSeq_goldenRatio_eq_fig2BeattyPhi30`, and
  `natSeq_goldenRatio_sq_eq_fig2BeattyPhiSq30`.

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2601.06150v2`), Section 3
(`\label{sec:main}`, lines 183–375) and Sections 4.1–4.4 (`\label{sec:series-products}`,
lines 377–551):
- Lemma 3.1 (`\label{lem:mechanical}`, lines 203–223): `beattyPhiSet`, `beattyPhiSqSet`,
  `disjoint_beattyPhiSet_beattyPhiSqSet`, `beattyPhiSet_union_beattyPhiSqSet`,
  `natSeq_goldenRatio_sq`, `mechanicalFibonacciWord`, `mechanicalFibonacciWord_eq_false_iff`,
  `mechanicalFibonacciWord_eq_true_iff`, `mechanicalFibonacciWord_eq_fibonacciWord`,
  `fibonacciWord_eq_false_iff_mem_beattyPhiSet`, `fibonacciWord_eq_true_iff_mem_beattyPhiSqSet`.
- Prefix counts and asymptotic symbol density definition (lines 225–247): `countOnesPrefix`,
  `countZerosPrefix`, `countZerosPrefix_eq_sub`, `countOnesPrefix_fibonacciWord`,
  `countZerosPrefix_fibonacciWord`, `HasSymbolDensity`, `symbolDensity`,
  `HasSymbolDensity.symbolDensity_eq`, `hasSymbolDensity_add_eq_one`.
- Theorem 3.2 (`\label{thm:density}`, lines 251–262): `hasSymbolDensity_false_fibonacciWord`,
  `hasSymbolDensity_true_fibonacciWord`, `symbolDensity_false_fibonacciWord`,
  `symbolDensity_true_fibonacciWord`, `symbolDensity_true_lt_false_fibonacciWord`,
  `symbolDensity_true_div_false_fibonacciWord`.
- Lemma 3.3 (`\label{lem:local}`, lines 311–320): `fibonacciWord_avoids_11`,
  `infSlice_fibonacciWord_four_three`, `isFactorOfInf_101_fibonacciWord`,
  `not_forall_length_three_factor_count_true_eq_one`,
  `forall_infix_length_three_fibonacciWordIter_three`,
  `isFactorOfInf_length_three_fibonacciWord_iff`, `count_length_three_factor_fibonacciWord`,
  `count_bounds_length_three_factor_fibonacciWord`.
- Theorem 3.4 (`\label{thm:prefix-density}`, lines 325–336):
  `abs_countOnesPrefix_fibonacciWord_sub_le_one`, `abs_countZerosPrefix_fibonacciWord_sub_le_one`,
  `exists_prefix_discrepancy_bound_fibonacciWord`.
- Theorem 3.5 (`\label{thm:summary-density}`, lines 357–375): `summary_density_fibonacciWord`.
- Proposition 4.1 (`\label{sec2:proposition1}`, lines 388–421):
  `fibWordSeqNat`, `fibWordSeqNat_eq_zero_iff_mem_beattyPhiSet`,
  `fibWordSeqNat_eq_one_iff_mem_beattyPhiSqSet`, `sum_Icc_fibWordSeqNat`,
  `sum_weighted_pow_fibWordSeqNat_nat`, `sum_weighted_pow_fibWordSeqNat`,
  `sum_weighted_pow_fibWordSeqNat_iter_nat`, `sum_weighted_pow_fibWordSeqNat_iter`,
  `formalSeries_weighted_pow_fibWordSeqNat`.
- Proposition 4.2 (`\label{sec2:proposition2}`, lines 429–456): `fibonacciMorphismEnd`,
  `isInfiniteFixedPoint_fibonacciWord`, `eq_fibonacciWord_of_isInfiniteFixedPoint`,
  `fibIterInfiniteWord`, `tendsto_fibIterInfiniteWord`, `sec2_proposition2`.
- Figure 1 staircase path and TikZ diagram comparison (`\label{fig001Morphism}`, lines 458–498):
  `wordStaircasePath`, `abs_snd_wordStaircasePath_fibonacciWord_sub_le_one`, `fig1TikzVertices`,
  `fig1TikzLabels`, `wordStaircasePath_fibonacciWord_two_ne_fig1`,
  `fig1TikzLabels_not_factor_fibonacciWord`.
- Section 4.3 and Figure 2 Beatty coordinate plots (`\label{fig002DuaaAvf}`, lines 500–540;
  Section 4.4 prose remark on lines 543–551 contains no formal claims): `fig2BeattyPhi30`,
  `fig2BeattyPhiSq30`, `natSeq_goldenRatio_eq_fig2BeattyPhi30`,
  `natSeq_goldenRatio_sq_eq_fig2BeattyPhiSq30`.

## Formalization Notes

In `Main.tex` (`arXiv:2601.06150v2`), Lemma 3.3
(`\label{lem:local}`, lines 311–320) and Theorem 3.5(iii) (`\label{thm:summary-density}`,
lines 372–373) state that every length-$3$ factor of the infinite Fibonacci word $F$ contains
exactly one symbol $1$ and two symbols $0$. While this holds for every length-$3$ factor of the
finite iterate $f_3 = \varphi^3(0) = 01001$ (`forall_infix_length_three_fibonacciWordIter_three`),
the next iterate $f_4 = \varphi^4(0) = 01001010$ (and hence $F$ itself) contains the length-$3$
factor $101$ starting at $0$-based index $4$ (`infSlice_fibonacciWord_four_three`,
`isFactorOfInf_101_fibonacciWord`), which has two $1$'s and one $0$
(`not_forall_length_three_factor_count_true_eq_one`). In line with the Sturmian balance property of
$F$ (complexity $p_F(3) = 4$), the exact set of length-$3$ factors of $F$ is
$\{001, 010, 100, 101\}$ (`isFactorOfInf_length_three_fibonacciWord_iff`), so every length-$3$
factor contains either one $1$ and two $0$'s, or two $1$'s and one $0$
(`count_length_three_factor_fibonacciWord`).

In addition, the schematic TikZ diagram in Figure 1 (`\label{fig001Morphism}`, lines 460–498 of
`arXiv:2601.06150v2`) draws the $10$-vertex polyline
`[(0, 0), (1, 0), (2, 0), (3, 1), (4, 1), (5, 1), (6, 2), (7, 2), (8, 3), (9, 3)]`
(`fig1TikzVertices`) above the $10$ letter nodes `a, b, a, a, a, b, a, b, a, a`
(`fig1TikzLabels`). Relative to the prefix staircase path `wordStaircasePath List.fibonacciWord`
($n \mapsto (n, |F[0..n-1]|_1)$), the drawn polyline shifts step heights (for example at $n = 2$,
`wordStaircasePath List.fibonacciWord 2 = (2, 1)` whereas `fig1TikzVertices[2] = (2, 0)`, see
`wordStaircasePath_fibonacciWord_two_ne_fig1`), and the label list contains three consecutive `a`
symbols (`[false, false, false]`) at $0$-based indices $2, 3, 4$ and therefore is not a factor of
`List.fibonacciWord` (`fig1TikzLabels_not_factor_fibonacciWord`).
-/

@[expose] public section

namespace Papers.arxiv_2601_06150

/-! ### 1. Mechanical Beatty Partition and Characterization of the Fibonacci Word -/

/-- The lower golden-ratio Beatty set $\{\lfloor n \varphi \rfloor_+ : n \ge 1\} \subseteq
\mathbb{N}$, which indexes the $1$-based positions of `false` ($0$) in the infinite Fibonacci
word. -/
def beattyPhiSet : Set ℕ :=
  { m : ℕ | ∃ n : ℕ, 1 ≤ n ∧ m = ⌊(n : ℝ) * Real.goldenRatio⌋₊ }

theorem beattyPhiSet_def :
    beattyPhiSet = { m : ℕ | ∃ n : ℕ, 1 ≤ n ∧ m = ⌊(n : ℝ) * Real.goldenRatio⌋₊ } := rfl

@[simp, grind =] theorem mem_beattyPhiSet_iff {m : ℕ} :
    m ∈ beattyPhiSet ↔ ∃ n : ℕ, 1 ≤ n ∧ m = ⌊(n : ℝ) * Real.goldenRatio⌋₊ := Iff.rfl

/-- The upper golden-ratio Beatty set $\{\lfloor n \varphi^2 \rfloor_+ : n \ge 1\} \subseteq
\mathbb{N}$, which indexes the $1$-based positions of `true` ($1$) in the infinite Fibonacci
word. -/
def beattyPhiSqSet : Set ℕ :=
  { m : ℕ | ∃ n : ℕ, 1 ≤ n ∧ m = ⌊(n : ℝ) * Real.goldenRatio ^ 2⌋₊ }

theorem beattyPhiSqSet_def :
    beattyPhiSqSet = { m : ℕ | ∃ n : ℕ, 1 ≤ n ∧ m = ⌊(n : ℝ) * Real.goldenRatio ^ 2⌋₊ } := rfl

@[simp, grind =] theorem mem_beattyPhiSqSet_iff {m : ℕ} :
    m ∈ beattyPhiSqSet ↔ ∃ n : ℕ, 1 ≤ n ∧ m = ⌊(n : ℝ) * Real.goldenRatio ^ 2⌋₊ := Iff.rfl

private theorem beattyPhiSet_eq_image :
    beattyPhiSet = Beatty.natSeq (Beatty.fraenkelAlpha 1) '' Set.Ioi 0 := by
  ext m
  simp only [mem_beattyPhiSet_iff, Set.mem_image, Set.mem_Ioi, Beatty.natSeq_def,
    Beatty.fraenkelAlpha_one]
  exact ⟨fun ⟨n, hn, hm⟩ ↦ ⟨n, hn, hm.symm⟩, fun ⟨n, hn, hm⟩ ↦ ⟨n, hn, hm.symm⟩⟩

private theorem beattyPhiSqSet_eq_image :
    beattyPhiSqSet = Beatty.natSeq (Beatty.fraenkelBeta 1) '' Set.Ioi 0 := by
  ext m
  simp only [mem_beattyPhiSqSet_iff, Set.mem_image, Set.mem_Ioi, Beatty.natSeq_def,
    Beatty.fraenkelBeta_one]
  exact ⟨fun ⟨n, hn, hm⟩ ↦ ⟨n, hn, hm.symm⟩, fun ⟨n, hn, hm⟩ ↦ ⟨n, hn, hm.symm⟩⟩

/-- The positive golden-ratio Beatty sets `beattyPhiSet` and `beattyPhiSqSet` are disjoint. -/
theorem disjoint_beattyPhiSet_beattyPhiSqSet : Disjoint beattyPhiSet beattyPhiSqSet := by
  rw [beattyPhiSet_eq_image, beattyPhiSqSet_eq_image]
  exact Beatty.disjoint_natSeq_pos (Beatty.holderConjugate_fraenkel 1)
    (Beatty.irrational_fraenkelAlpha le_rfl)

/-- The positive golden-ratio Beatty sets `beattyPhiSet` and `beattyPhiSqSet` cover
$\mathbb{N}_{\ge 1}$. -/
theorem beattyPhiSet_union_beattyPhiSqSet :
    beattyPhiSet ∪ beattyPhiSqSet = { m : ℕ | 1 ≤ m } := by
  rw [beattyPhiSet_eq_image, beattyPhiSqSet_eq_image,
    Beatty.natSeq_pos_union (Beatty.holderConjugate_fraenkel 1)
      (Beatty.irrational_fraenkelAlpha le_rfl)]
  ext m; simp only [Set.mem_Ioi, Set.mem_ofPred_eq]; omega

/-- Exact shift relation $\lfloor n \varphi^2 \rfloor_+ = \lfloor n \varphi \rfloor_+ + n$ between
the upper and lower golden-ratio Beatty sequences for every $n \in \mathbb{N}$. -/
theorem natSeq_goldenRatio_sq (n : ℕ) :
    ⌊(n : ℝ) * Real.goldenRatio ^ 2⌋₊ = ⌊(n : ℝ) * Real.goldenRatio⌋₊ + n := by
  simpa only [Beatty.natSeq_def, Beatty.fraenkelBeta_one, Beatty.fraenkelAlpha_one, one_mul] using
    Beatty.natSeq_fraenkelBeta 1 n

private theorem mem_beattyPhiSet_iff_not_mem_beattyPhiSqSet {m : ℕ} (hm : 1 ≤ m) :
    m ∈ beattyPhiSet ↔ m ∉ beattyPhiSqSet := by
  have hunion : m ∈ beattyPhiSet ∪ beattyPhiSqSet := beattyPhiSet_union_beattyPhiSqSet.symm ▸ hm
  exact ⟨fun h1 h2 ↦ Set.disjoint_left.mp disjoint_beattyPhiSet_beattyPhiSqSet h1 h2,
    fun hnot ↦ hunion.resolve_right hnot⟩

/-- The mechanical binary sequence on $\mathbb{N}$ associated with the golden-ratio Beatty
partition, taking the value `false` ($0$) when $k + 1 \in \mathrm{beattyPhiSet}$ and `true` ($1$)
when $k + 1 \in \mathrm{beattyPhiSqSet}$. -/
noncomputable def mechanicalFibonacciWord (k : ℕ) : Bool :=
  let _ := Classical.propDecidable (k + 1 ∈ beattyPhiSqSet)
  if k + 1 ∈ beattyPhiSqSet then true else false

theorem mechanicalFibonacciWord_def (k : ℕ) : mechanicalFibonacciWord k =
    (let _ := Classical.propDecidable (k + 1 ∈ beattyPhiSqSet)
     if k + 1 ∈ beattyPhiSqSet then true else false) := rfl

/-- `mechanicalFibonacciWord k = true` if and only if $k + 1 = \lfloor n \varphi^2 \rfloor_+$ for
some integer $n \ge 1$. -/
theorem mechanicalFibonacciWord_eq_true_iff (k : ℕ) :
    mechanicalFibonacciWord k = true ↔
      ∃ n : ℕ, 1 ≤ n ∧ k + 1 = ⌊(n : ℝ) * Real.goldenRatio ^ 2⌋₊ := by
  rw [mechanicalFibonacciWord_def, ← mem_beattyPhiSqSet_iff]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun hft ↦ False.elim (by cases hft), fun hm ↦ False.elim (h hm)⟩

/-- `mechanicalFibonacciWord k = false` if and only if $k + 1 = \lfloor n \varphi \rfloor_+$ for
some integer $n \ge 1$. -/
theorem mechanicalFibonacciWord_eq_false_iff (k : ℕ) :
    mechanicalFibonacciWord k = false ↔
      ∃ n : ℕ, 1 ≤ n ∧ k + 1 = ⌊(n : ℝ) * Real.goldenRatio⌋₊ := by
  rw [mechanicalFibonacciWord_def, ← mem_beattyPhiSet_iff,
    mem_beattyPhiSet_iff_not_mem_beattyPhiSqSet (by omega)]
  split_ifs with h
  · exact ⟨fun htf ↦ False.elim (by cases htf), fun hn ↦ False.elim (hn h)⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

private theorem goldenRatio_lt_two : Real.goldenRatio < 2 := by
  nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]
private theorem one_lt_goldenRatio_sq : 1 < Real.goldenRatio ^ 2 := by
  nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
private theorem two_lt_goldenRatio_sq : 2 < Real.goldenRatio ^ 2 := by
  nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
private theorem strictMono_floor_goldenRatio :
    StrictMono (fun n : ℕ ↦ ⌊(n : ℝ) * Real.goldenRatio⌋₊) :=
  Beatty.natSeq_strictMono Real.one_lt_goldenRatio
private theorem strictMono_floor_goldenRatio_sq :
    StrictMono (fun n : ℕ ↦ ⌊(n : ℝ) * Real.goldenRatio ^ 2⌋₊) :=
  Beatty.natSeq_strictMono one_lt_goldenRatio_sq

private theorem floor_one_goldenRatio : ⌊(1 : ℝ) * Real.goldenRatio⌋₊ = 1 := by
  rw [one_mul, Nat.floor_eq_iff Real.goldenRatio_pos.le]
  exact ⟨by exact_mod_cast Real.one_lt_goldenRatio.le, by norm_num [goldenRatio_lt_two]⟩

private theorem floor_one_goldenRatio_sq : ⌊(1 : ℝ) * Real.goldenRatio ^ 2⌋₊ = 2 := by
  have h := natSeq_goldenRatio_sq 1; rwa [Nat.cast_one, floor_one_goldenRatio] at h

private theorem list_count_false_add_count_true (l : List Bool) :
    l.count false + l.count true = l.length := by
  induction l with | nil => rfl | cons b _ _ => cases b <;> simp <;> omega

private theorem mechanical_prefix_counts_bounds (M : ℕ) :
    let c₀ := (List.infPrefix mechanicalFibonacciWord M).count false
    let c₁ := (List.infPrefix mechanicalFibonacciWord M).count true
    (⌊(c₀ : ℝ) * Real.goldenRatio⌋₊ ≤ M ∧ M < ⌊((c₀ + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊) ∧
      (⌊(c₁ : ℝ) * Real.goldenRatio ^ 2⌋₊ ≤ M ∧
        M < ⌊((c₁ + 1 : ℕ) : ℝ) * Real.goldenRatio ^ 2⌋₊) := by
  induction M with
  | zero =>
    simp only [List.infPrefix_zero, List.count_nil, Nat.cast_zero, zero_mul, Nat.floor_zero,
      le_rfl, zero_add, Nat.cast_one, floor_one_goldenRatio, floor_one_goldenRatio_sq]
    decide
  | succ M ih =>
    rcases ih with ⟨⟨ha_le, ha_lt⟩, ⟨hb_le, hb_lt⟩⟩
    set c₀ := (List.infPrefix mechanicalFibonacciWord M).count false
    set c₁ := (List.infPrefix mechanicalFibonacciWord M).count true
    rw [List.infPrefix_succ, List.count_append, List.count_append]
    cases hw : mechanicalFibonacciWord M with
    | false =>
      have hc0 : (List.infPrefix mechanicalFibonacciWord M).count false + [false].count false =
          c₀ + 1 := rfl
      have hc1 : (List.infPrefix mechanicalFibonacciWord M).count true + [false].count true =
          c₁ := by simp [c₁]
      rw [hc0, hc1]
      obtain ⟨n, hn1, hMn⟩ := (mechanicalFibonacciWord_eq_false_iff M).mp hw
      have hlt_n : c₀ < n := by
        by_contra hge
        have hle_a := strictMono_floor_goldenRatio.monotone (Nat.not_lt.mp hge)
        omega
      have ha_eq : M + 1 = ⌊((c₀ + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
        have hle_n := strictMono_floor_goldenRatio.monotone (by omega : c₀ + 1 ≤ n)
        omega
      have hb_ne : M + 1 ≠ ⌊((c₁ + 1 : ℕ) : ℝ) * Real.goldenRatio ^ 2⌋₊ := by
        intro heq
        exact Set.disjoint_left.mp disjoint_beattyPhiSet_beattyPhiSqSet
          ⟨n, hn1, hMn⟩ ⟨c₁ + 1, by omega, heq⟩
      refine ⟨⟨by omega, ?_⟩, ⟨by omega, by omega⟩⟩
      rw [ha_eq]
      exact strictMono_floor_goldenRatio (Nat.lt_succ_self (c₀ + 1))
    | true =>
      have hc0 : (List.infPrefix mechanicalFibonacciWord M).count false + [true].count false =
          c₀ := by simp [c₀]
      have hc1 : (List.infPrefix mechanicalFibonacciWord M).count true + [true].count true =
          c₁ + 1 := rfl
      rw [hc0, hc1]
      obtain ⟨n, hn1, hMn⟩ := (mechanicalFibonacciWord_eq_true_iff M).mp hw
      have hlt_n : c₁ < n := by
        by_contra hge
        have hle_b := strictMono_floor_goldenRatio_sq.monotone (Nat.not_lt.mp hge)
        omega
      have hb_eq : M + 1 = ⌊((c₁ + 1 : ℕ) : ℝ) * Real.goldenRatio ^ 2⌋₊ := by
        have hle_n := strictMono_floor_goldenRatio_sq.monotone (by omega : c₁ + 1 ≤ n)
        omega
      have ha_ne : M + 1 ≠ ⌊((c₀ + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
        intro heq
        exact Set.disjoint_left.mp disjoint_beattyPhiSet_beattyPhiSqSet
          ⟨c₀ + 1, by omega, heq⟩ ⟨n, hn1, hMn⟩
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, ?_⟩⟩
      rw [hb_eq]
      exact strictMono_floor_goldenRatio_sq (Nat.lt_succ_self (c₁ + 1))

private theorem fibonacciSubst_infPrefix_mechanical (M : ℕ) :
    List.fibonacciSubst (List.infPrefix mechanicalFibonacciWord M) =
      List.infPrefix mechanicalFibonacciWord
        (M + (List.infPrefix mechanicalFibonacciWord M).count false) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hbounds := mechanical_prefix_counts_bounds M
    set c₀ := (List.infPrefix mechanicalFibonacciWord M).count false
    set c₁ := (List.infPrefix mechanicalFibonacciWord M).count true
    have hsum : c₀ + c₁ = M := by
      simpa only [List.length_infPrefix] using
        list_count_false_add_count_true (List.infPrefix mechanicalFibonacciWord M)
    rw [List.infPrefix_succ, List.fibonacciSubst_append, ih, List.count_append]
    cases hw : mechanicalFibonacciWord M with
    | false =>
      have hc0 : c₀ + [false].count false = c₀ + 1 := rfl
      rw [hc0]
      obtain ⟨n, _, hMn⟩ := (mechanicalFibonacciWord_eq_false_iff M).mp hw
      have hlt_n : c₀ < n := by
        by_contra hge
        have hle_a := strictMono_floor_goldenRatio.monotone (Nat.not_lt.mp hge)
        have ha_le := hbounds.1.1
        omega
      have ha_eq : M + 1 = ⌊((c₀ + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
        have hle_n := strictMono_floor_goldenRatio.monotone (by omega : c₀ + 1 ≤ n)
        have ha_lt := hbounds.1.2
        omega
      have hb_next : (M + c₀ + 1) + 1 = ⌊((c₀ + 1 : ℕ) : ℝ) * Real.goldenRatio ^ 2⌋₊ := by
        rw [natSeq_goldenRatio_sq (c₀ + 1), ← ha_eq]
        omega
      have hw_true : mechanicalFibonacciWord (M + c₀ + 1) = true :=
        (mechanicalFibonacciWord_eq_true_iff (M + c₀ + 1)).mpr ⟨c₀ + 1, by omega, hb_next⟩
      have hw_false : mechanicalFibonacciWord (M + c₀) = false := by
        by_contra hnot
        have htr : mechanicalFibonacciWord (M + c₀) = true := Bool.eq_true_of_not_eq_false hnot
        obtain ⟨k, _, hk_eq⟩ := (mechanicalFibonacciWord_eq_true_iff (M + c₀)).mp htr
        have hlt_b : ⌊(k : ℝ) * Real.goldenRatio ^ 2⌋₊ <
            ⌊((c₀ + 1 : ℕ) : ℝ) * Real.goldenRatio ^ 2⌋₊ := by omega
        have hk_lt : k < c₀ + 1 := by
          by_contra hge
          have := strictMono_floor_goldenRatio_sq.monotone (Nat.not_lt.mp hge)
          omega
        have hk_succ_le : (k : ℝ) + 1 ≤ (c₀ : ℝ) + 1 := by
          exact_mod_cast (by omega : k + 1 ≤ c₀ + 1)
        have hφ2_pos : 0 ≤ Real.goldenRatio ^ 2 := by positivity
        have hfl_k : (⌊(k : ℝ) * Real.goldenRatio ^ 2⌋₊ : ℝ) ≤ (k : ℝ) * Real.goldenRatio ^ 2 :=
          Nat.floor_le (mul_nonneg k.cast_nonneg hφ2_pos)
        have hgap_real : ((⌊(k : ℝ) * Real.goldenRatio ^ 2⌋₊ + 2 : ℕ) : ℝ) ≤
            ((c₀ + 1 : ℕ) : ℝ) * Real.goldenRatio ^ 2 := by
          push_cast
          nlinarith [two_lt_goldenRatio_sq]
        have hgap : ⌊(k : ℝ) * Real.goldenRatio ^ 2⌋₊ + 2 ≤
            ⌊((c₀ + 1 : ℕ) : ℝ) * Real.goldenRatio ^ 2⌋₊ :=
          (Nat.le_floor_iff (mul_nonneg (c₀ + 1).cast_nonneg hφ2_pos)).mpr hgap_real
        omega
      have hidx : M + 1 + (c₀ + 1) = (M + c₀) + 1 + 1 := by omega
      rw [hidx, List.infPrefix_succ, List.infPrefix_succ, hw_false, hw_true]
      simp [List.fibonacciSubst_cons, List.fibonacciSubst_nil, List.append_assoc]
    | true =>
      have hc0 : c₀ + [true].count false = c₀ := by simp
      rw [hc0]
      obtain ⟨n, _, hMn⟩ := (mechanicalFibonacciWord_eq_true_iff M).mp hw
      have hlt_n : c₁ < n := by
        by_contra hge
        have hle_b := strictMono_floor_goldenRatio_sq.monotone (Nat.not_lt.mp hge)
        have hb_le := hbounds.2.1
        omega
      have hb_eq : M + 1 = ⌊((c₁ + 1 : ℕ) : ℝ) * Real.goldenRatio ^ 2⌋₊ := by
        have hle_n := strictMono_floor_goldenRatio_sq.monotone (by omega : c₁ + 1 ≤ n)
        have hb_lt := hbounds.2.2
        omega
      let K : ℕ := M + 1
      have hK_floor : ⌊(K : ℝ) * Real.goldenRatio⌋₊ = K + c₀ := by
        rw [Nat.floor_eq_iff (mul_nonneg K.cast_nonneg Real.goldenRatio_pos.le)]
        have hK_le : (K : ℝ) ≤ ((c₁ + 1 : ℕ) : ℝ) * Real.goldenRatio ^ 2 := by
          dsimp only [K]
          rw [hb_eq]
          exact Nat.floor_le (mul_nonneg (c₁ + 1).cast_nonneg (by positivity))
        have hK_lt : ((c₁ + 1 : ℕ) : ℝ) * Real.goldenRatio ^ 2 < (K : ℝ) + 1 := by
          dsimp only [K]
          rw [hb_eq]
          exact Nat.lt_floor_add_one _
        have hc0_real : (c₀ : ℝ) = (K : ℝ) - ((c₁ + 1 : ℕ) : ℝ) := by
          have hKm : K = c₀ + (c₁ + 1) := by dsimp only [K]; omega
          have hcast : (K : ℝ) = (c₀ : ℝ) + ((c₁ + 1 : ℕ) : ℝ) := by exact_mod_cast hKm
          linarith
        set ε : ℝ := ((c₁ + 1 : ℕ) : ℝ) * Real.goldenRatio ^ 2 - (K : ℝ)
        have hε0 : 0 ≤ ε := by linarith
        have hε1 : ε < 1 := by linarith
        have hid : (K : ℝ) * Real.goldenRatio - ((K : ℝ) + (c₀ : ℝ)) =
            ε * (2 - Real.goldenRatio) := by
          have hK_expr : (K : ℝ) = ((c₁ + 1 : ℕ) : ℝ) * (Real.goldenRatio + 1) - ε := by
            dsimp only [ε]
            rw [Real.goldenRatio_sq]
            ring
          rw [hc0_real, hK_expr]
          nlinarith [Real.goldenRatio_sq]
        have h2φ_pos : 0 < 2 - Real.goldenRatio := by linarith [goldenRatio_lt_two]
        have h2φ_lt1 : 2 - Real.goldenRatio < 1 := by linarith [Real.one_lt_goldenRatio]
        constructor
        · push_cast
          nlinarith [mul_nonneg hε0 h2φ_pos.le]
        · push_cast
          nlinarith
      have hw_false : mechanicalFibonacciWord (M + c₀) = false := by
        rw [mechanicalFibonacciWord_eq_false_iff]
        refine ⟨K, by dsimp only [K]; omega, ?_⟩
        rw [hK_floor]
        dsimp only [K]
        omega
      have hidx : M + 1 + c₀ = (M + c₀) + 1 := by omega
      rw [hidx, List.infPrefix_succ, hw_false]
      simp [List.fibonacciSubst_cons, List.fibonacciSubst_nil]

private theorem infPrefix_mechanical_fib (n : ℕ) :
    List.infPrefix mechanicalFibonacciWord (Nat.fib (n + 2)) = List.fibonacciWordIter n := by
  induction n with
  | zero =>
    have hw0 : mechanicalFibonacciWord 0 = false :=
      (mechanicalFibonacciWord_eq_false_iff 0).mpr
        ⟨1, le_rfl, by simpa using floor_one_goldenRatio.symm⟩
    simp [hw0]
  | succ n ih =>
    rw [List.fibonacciWordIter_succ, ← ih, fibonacciSubst_infPrefix_mechanical, ih,
      List.count_false_fibonacciWordIter]
    have hfib : Nat.fib (n + 2) + Nat.fib (n + 1) = Nat.fib (n + 3) := by
      rw [add_comm, ← Nat.fib_add_two]
    rw [hfib]

private theorem self_lt_fib_add_two (k : ℕ) : k < Nat.fib (k + 2) := by
  induction k with
  | zero => decide
  | succ k _ =>
    have hlt : Nat.fib (k + 2) < Nat.fib (k + 1 + 2) :=
      Nat.fib_add_two_strictMono (Nat.lt_succ_self k)
    omega

/-- The mechanical golden-ratio Beatty sequence `mechanicalFibonacciWord` coincides with the
infinite morphic Fibonacci word `List.fibonacciWord`. -/
theorem mechanicalFibonacciWord_eq_fibonacciWord :
    mechanicalFibonacciWord = List.fibonacciWord := by
  funext k
  have hk : k < (List.infPrefix mechanicalFibonacciWord (Nat.fib (k + 2))).length := by
    rw [List.length_infPrefix]
    exact self_lt_fib_add_two k
  have h1 := List.getElem_infPrefix mechanicalFibonacciWord (Nat.fib (k + 2)) k hk
  rw [← h1, List.fibonacciWord_def]
  exact congrArg (fun l : List Bool ↦ l[k]?) (infPrefix_mechanical_fib k) |> fun h ↦ by
    have hk2 : k < (List.fibonacciWordIter k).length := by
      rw [List.length_fibonacciWordIter]
      exact self_lt_fib_add_two k
    rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk2] at h
    exact Option.some.inj h

/-- For every $k \in \mathbb{N}$, `List.fibonacciWord k = false` holds if and only if
$k + 1 \in \mathrm{beattyPhiSet}$. -/
theorem fibonacciWord_eq_false_iff_mem_beattyPhiSet (k : ℕ) :
    List.fibonacciWord k = false ↔ k + 1 ∈ beattyPhiSet := by
  rw [← mechanicalFibonacciWord_eq_fibonacciWord, mechanicalFibonacciWord_eq_false_iff,
    mem_beattyPhiSet_iff]

/-- For every $k \in \mathbb{N}$, `List.fibonacciWord k = true` holds if and only if
$k + 1 \in \mathrm{beattyPhiSqSet}$. -/
theorem fibonacciWord_eq_true_iff_mem_beattyPhiSqSet (k : ℕ) :
    List.fibonacciWord k = true ↔ k + 1 ∈ beattyPhiSqSet := by
  rw [← mechanicalFibonacciWord_eq_fibonacciWord, mechanicalFibonacciWord_eq_true_iff,
    mem_beattyPhiSqSet_iff]

/-! ### 2. Prefix Symbol Counts and Asymptotic Densities -/

/-- Number of occurrences of `true` ($1$) in the length-`n` prefix `w[0..n-1]` of an infinite
binary word `w : ℕ → Bool`. -/
def countOnesPrefix (w : ℕ → Bool) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun k ↦ w k = true)).card

/-- Definitional unfolding of `countOnesPrefix`. -/
theorem countOnesPrefix_def (w : ℕ → Bool) (n : ℕ) :
    countOnesPrefix w n = ((Finset.range n).filter (fun k ↦ w k = true)).card :=
  rfl

/-- At prefix length `0`, `countOnesPrefix` is `0`. -/
@[simp, grind =]
theorem countOnesPrefix_zero (w : ℕ → Bool) : countOnesPrefix w 0 = 0 :=
  rfl

/-- Number of occurrences of `false` ($0$) in the length-`n` prefix `w[0..n-1]` of an infinite
binary word `w : ℕ → Bool`. -/
def countZerosPrefix (w : ℕ → Bool) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun k ↦ w k = false)).card

/-- Definitional unfolding of `countZerosPrefix`. -/
theorem countZerosPrefix_def (w : ℕ → Bool) (n : ℕ) :
    countZerosPrefix w n = ((Finset.range n).filter (fun k ↦ w k = false)).card :=
  rfl

/-- At prefix length `0`, `countZerosPrefix` is `0`. -/
@[simp, grind =]
theorem countZerosPrefix_zero (w : ℕ → Bool) : countZerosPrefix w 0 = 0 :=
  rfl

private theorem card_filter_range_eq_count_infPrefix (w : ℕ → Bool) (b : Bool) (n : ℕ) :
    ((Finset.range n).filter (fun k ↦ w k = b)).card = (List.infPrefix w n).count b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, List.infPrefix_succ, List.count_append]
    by_cases h : w n = b
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h',
        Finset.card_insert_of_notMem (by simp), ih, h, List.count_singleton_self, add_comm]
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, ih, List.count_singleton]
      have hne : (w n == b) = false := beq_false_of_ne h
      simp [hne]

/-- `countOnesPrefix w n` agrees with `(List.infPrefix w n).count true`. -/
theorem countOnesPrefix_eq_count_infPrefix (w : ℕ → Bool) (n : ℕ) :
    countOnesPrefix w n = (List.infPrefix w n).count true :=
  card_filter_range_eq_count_infPrefix w true n

/-- `countZerosPrefix w n` agrees with `(List.infPrefix w n).count false`. -/
theorem countZerosPrefix_eq_count_infPrefix (w : ℕ → Bool) (n : ℕ) :
    countZerosPrefix w n = (List.infPrefix w n).count false :=
  card_filter_range_eq_count_infPrefix w false n

/-- For every infinite binary word `w` and prefix length `n`, the counts of `false` and `true` in
`w[0..n-1]` sum to `n`. -/
theorem countZerosPrefix_add_countOnesPrefix (w : ℕ → Bool) (n : ℕ) :
    countZerosPrefix w n + countOnesPrefix w n = n := by
  rw [countZerosPrefix_eq_count_infPrefix, countOnesPrefix_eq_count_infPrefix,
    list_count_false_add_count_true, List.length_infPrefix]

/-- Complementarity of prefix counts: $|w[0..n-1]|_0 = n - |w[0..n-1]|_1$. -/
theorem countZerosPrefix_eq_sub (w : ℕ → Bool) (n : ℕ) :
    countZerosPrefix w n = n - countOnesPrefix w n := by
  have h := countZerosPrefix_add_countOnesPrefix w n
  omega

private theorem floor_le_iff_lt_add_one {x : ℝ} (hx : 0 ≤ x) (M : ℕ) :
    ⌊x⌋₊ ≤ M ↔ x < (M : ℝ) + 1 := by
  constructor
  · intro hle
    have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : (⌊x⌋₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
    linarith
  · intro hlt
    by_contra hgt
    have hle : M + 1 ≤ ⌊x⌋₊ := by omega
    have hcast : (M : ℝ) + 1 ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hle
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
    linarith

private theorem count_bounds_div_of_beatty_bounds {r : ℝ} (hr1 : 1 < r) (hr_irr : Irrational r)
    {M c : ℕ} (hle : ⌊(c : ℝ) * r⌋₊ ≤ M) (hlt : M < ⌊((c + 1 : ℕ) : ℝ) * r⌋₊) :
    (c : ℝ) < ((M : ℝ) + 1) / r ∧ ((M : ℝ) + 1) / r < (c : ℝ) + 1 := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have h1 : (c : ℝ) * r < (M : ℝ) + 1 :=
    (floor_le_iff_lt_add_one (mul_nonneg c.cast_nonneg hr0.le) M).mp hle
  have h2_not : ¬ (((c + 1 : ℕ) : ℝ) * r < (M : ℝ) + 1) := by
    rw [← floor_le_iff_lt_add_one (mul_nonneg (c + 1).cast_nonneg hr0.le) M]
    omega
  have h2_le : (M : ℝ) + 1 ≤ ((c + 1 : ℕ) : ℝ) * r := not_lt.mp h2_not
  have h2_ne : (M : ℝ) + 1 ≠ ((c + 1 : ℕ) : ℝ) * r := by
    intro heq
    have hirr : Irrational (((c + 1 : ℕ) : ℝ) * r) := hr_irr.natCast_mul (by omega)
    have heq' : ((c + 1 : ℕ) : ℝ) * r = ((M + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add M 1, Nat.cast_one]
      exact heq.symm
    exact hirr.ne_nat (M + 1) heq'
  have h2_lt : (M : ℝ) + 1 < ((c + 1 : ℕ) : ℝ) * r := lt_of_le_of_ne h2_le h2_ne
  refine ⟨(lt_div_iff₀ hr0).mpr h1, ?_⟩
  rw [div_lt_iff₀ hr0]
  simpa only [Nat.cast_add, Nat.cast_one] using h2_lt

/-- Exact closed-form count of `true` ($1$) symbols in the length-`n` prefix of
`List.fibonacciWord`: $|F[0..n-1]|_1 = \lfloor (n + 1) / \varphi^2 \rfloor_+$. -/
theorem countOnesPrefix_fibonacciWord (n : ℕ) :
    countOnesPrefix List.fibonacciWord n = ⌊((n : ℝ) + 1) / Real.goldenRatio ^ 2⌋₊ := by
  rw [countOnesPrefix_eq_count_infPrefix, ← mechanicalFibonacciWord_eq_fibonacciWord]
  have hb := (mechanical_prefix_counts_bounds n).2
  have hirr : Irrational (Real.goldenRatio ^ 2) := by
    rw [← Beatty.fraenkelBeta_one]
    exact Beatty.irrational_fraenkelBeta le_rfl
  obtain ⟨hlo, hhi⟩ := count_bounds_div_of_beatty_bounds one_lt_goldenRatio_sq hirr hb.1 hb.2
  symm
  rw [Nat.floor_eq_iff (by positivity)]
  exact ⟨hlo.le, hhi⟩

/-- Exact closed-form count of `false` ($0$) symbols in the length-`n` prefix of
`List.fibonacciWord`: $|F[0..n-1]|_0 = \lfloor (n + 1) / \varphi \rfloor_+$. -/
theorem countZerosPrefix_fibonacciWord (n : ℕ) :
    countZerosPrefix List.fibonacciWord n = ⌊((n : ℝ) + 1) / Real.goldenRatio⌋₊ := by
  rw [countZerosPrefix_eq_count_infPrefix, ← mechanicalFibonacciWord_eq_fibonacciWord]
  have ha := (mechanical_prefix_counts_bounds n).1
  have hirr : Irrational Real.goldenRatio := by
    rw [← Beatty.fraenkelAlpha_one]
    exact Beatty.irrational_fraenkelAlpha le_rfl
  obtain ⟨hlo, hhi⟩ := count_bounds_div_of_beatty_bounds Real.one_lt_goldenRatio hirr ha.1 ha.2
  symm
  rw [Nat.floor_eq_iff (by positivity)]
  exact ⟨hlo.le, hhi⟩

/-- Predicate asserting that symbol `b : Bool` has asymptotic density `d : ℝ` in the infinite
binary word `w : ℕ → Bool`, i.e., $\lim_{n \to \infty} |w[0..n-1]|_b / n = d$. -/
def HasSymbolDensity (w : ℕ → Bool) (b : Bool) (d : ℝ) : Prop :=
  Filter.Tendsto
    (fun n : ℕ ↦ (((Finset.range n).filter (fun k ↦ w k = b)).card : ℝ) / (n : ℝ))
    Filter.atTop (nhds d)

/-- Definitional unfolding of `HasSymbolDensity`. -/
theorem hasSymbolDensity_def (w : ℕ → Bool) (b : Bool) (d : ℝ) :
    HasSymbolDensity w b d =
      Filter.Tendsto
        (fun n : ℕ ↦ (((Finset.range n).filter (fun k ↦ w k = b)).card : ℝ) / (n : ℝ))
        Filter.atTop (nhds d) :=
  rfl

/-- Logical characterization of `HasSymbolDensity`. -/
@[simp, grind =]
theorem hasSymbolDensity_iff {w : ℕ → Bool} {b : Bool} {d : ℝ} :
    HasSymbolDensity w b d ↔
      Filter.Tendsto
        (fun n : ℕ ↦ (((Finset.range n).filter (fun k ↦ w k = b)).card : ℝ) / (n : ℝ))
        Filter.atTop (nhds d) :=
  Iff.rfl

/-- The asymptotic density $\delta_b(w) = \lim_{n \to \infty} |w[0..n-1]|_b / n$ of symbol
`b : Bool` in `w : ℕ → Bool` (defined via `Filter.limUnder`). -/
noncomputable def symbolDensity (w : ℕ → Bool) (b : Bool) : ℝ :=
  Filter.limUnder Filter.atTop
    (fun n : ℕ ↦ (((Finset.range n).filter (fun k ↦ w k = b)).card : ℝ) / (n : ℝ))

/-- Definitional unfolding of `symbolDensity`. -/
theorem symbolDensity_def (w : ℕ → Bool) (b : Bool) :
    symbolDensity w b =
      Filter.limUnder Filter.atTop
        (fun n : ℕ ↦ (((Finset.range n).filter (fun k ↦ w k = b)).card : ℝ) / (n : ℝ)) :=
  rfl

/-- Whenever `HasSymbolDensity w b d` holds, `symbolDensity w b` equals `d`. -/
theorem HasSymbolDensity.symbolDensity_eq {w : ℕ → Bool} {b : Bool} {d : ℝ}
    (h : HasSymbolDensity w b d) : symbolDensity w b = d :=
  h.limUnder_eq

/-- Whenever both symbol densities $\delta_0(w) = d_0$ and $\delta_1(w) = d_1$ exist in an infinite
binary word `w`, they satisfy $d_0 + d_1 = 1$. -/
theorem hasSymbolDensity_add_eq_one {w : ℕ → Bool} {d₀ d₁ : ℝ}
    (h₀ : HasSymbolDensity w false d₀) (h₁ : HasSymbolDensity w true d₁) :
    d₀ + d₁ = 1 := by
  have hadd := h₀.add h₁
  have hconst :
      Filter.Tendsto
        (fun n : ℕ ↦
          (((Finset.range n).filter (fun k ↦ w k = false)).card : ℝ) / (n : ℝ) +
            (((Finset.range n).filter (fun k ↦ w k = true)).card : ℝ) / (n : ℝ))
        Filter.atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← countZerosPrefix_def, ← countOnesPrefix_def, ← add_div]
    have hsum : (countZerosPrefix w n : ℝ) + (countOnesPrefix w n : ℝ) = (n : ℝ) := by
      exact_mod_cast countZerosPrefix_add_countOnesPrefix w n
    rw [hsum, div_self hn0]
  exact tendsto_nhds_unique hadd hconst

private theorem one_sub_inv_goldenRatio_eq_inv_sq :
    1 - 1 / Real.goldenRatio = 1 / Real.goldenRatio ^ 2 := by
  have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_pos.ne'
  have hφ2 : Real.goldenRatio ^ 2 ≠ 0 := pow_ne_zero 2 hφ
  apply mul_right_cancel₀ hφ2
  calc
    (1 - 1 / Real.goldenRatio) * Real.goldenRatio ^ 2
        = Real.goldenRatio ^ 2 - (1 / Real.goldenRatio * Real.goldenRatio) * Real.goldenRatio := by
          ring
    _ = Real.goldenRatio ^ 2 - 1 * Real.goldenRatio := by rw [one_div_mul_cancel hφ]
    _ = 1 := by linarith [Real.goldenRatio_sq]
    _ = 1 / Real.goldenRatio ^ 2 * Real.goldenRatio ^ 2 := (one_div_mul_cancel hφ2).symm

/-- The asymptotic density of `true` ($1$) in `List.fibonacciWord` exists and equals
$1 / \varphi^2$. -/
theorem hasSymbolDensity_true_fibonacciWord :
    HasSymbolDensity List.fibonacciWord true (1 / Real.goldenRatio ^ 2) := by
  rw [hasSymbolDensity_iff, ← one_sub_inv_goldenRatio_eq_inv_sq]
  exact List.tendsto_fibonacciWord_density

/-- The asymptotic density of `false` ($0$) in `List.fibonacciWord` exists and equals
$1 / \varphi$. -/
theorem hasSymbolDensity_false_fibonacciWord :
    HasSymbolDensity List.fibonacciWord false (1 / Real.goldenRatio) := by
  rw [hasSymbolDensity_iff]
  have h1 : 1 - 1 / Real.goldenRatio ^ 2 = 1 / Real.goldenRatio := by
    linarith [one_sub_inv_goldenRatio_eq_inv_sq]
  rw [← h1]
  have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub hasSymbolDensity_true_fibonacciWord
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change (1 : ℝ) - (countOnesPrefix List.fibonacciWord n : ℝ) / (n : ℝ) =
    (countZerosPrefix List.fibonacciWord n : ℝ) / (n : ℝ)
  have hsum : (countZerosPrefix List.fibonacciWord n : ℝ) =
      (n : ℝ) - (countOnesPrefix List.fibonacciWord n : ℝ) := by
    have h := countZerosPrefix_add_countOnesPrefix List.fibonacciWord n
    have hcast : (countZerosPrefix List.fibonacciWord n : ℝ) +
        (countOnesPrefix List.fibonacciWord n : ℝ) = (n : ℝ) := by exact_mod_cast h
    linarith
  rw [hsum, sub_div, div_self hn0]

/-- Exact value $\delta_0(F) = 1 / \varphi$ for the asymptotic density of `false` ($0$) in
`List.fibonacciWord`. -/
theorem symbolDensity_false_fibonacciWord :
    symbolDensity List.fibonacciWord false = 1 / Real.goldenRatio :=
  hasSymbolDensity_false_fibonacciWord.symbolDensity_eq

/-- Exact value $\delta_1(F) = 1 / \varphi^2$ for the asymptotic density of `true` ($1$) in
`List.fibonacciWord`. -/
theorem symbolDensity_true_fibonacciWord :
    symbolDensity List.fibonacciWord true = 1 / Real.goldenRatio ^ 2 :=
  hasSymbolDensity_true_fibonacciWord.symbolDensity_eq

/-- In `List.fibonacciWord`, the asymptotic frequency of `true` ($1$) is strictly smaller than the
asymptotic frequency of `false` ($0$). -/
theorem symbolDensity_true_lt_false_fibonacciWord :
    symbolDensity List.fibonacciWord true < symbolDensity List.fibonacciWord false := by
  rw [symbolDensity_true_fibonacciWord, symbolDensity_false_fibonacciWord]
  have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hlt : Real.goldenRatio < Real.goldenRatio ^ 2 := by
    nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]
  exact one_div_lt_one_div_of_lt hφ hlt

/-- The ratio $\delta_1(F) / \delta_0(F)$ of asymptotic symbol densities in `List.fibonacciWord`
equals $1 / \varphi$. -/
theorem symbolDensity_true_div_false_fibonacciWord :
    symbolDensity List.fibonacciWord true / symbolDensity List.fibonacciWord false =
      1 / Real.goldenRatio := by
  rw [symbolDensity_true_fibonacciWord, symbolDensity_false_fibonacciWord]
  have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_pos.ne'
  field_simp [hφ]

/-! ### 3. Local Factor Avoidance, Counterexample, and Sharp Length-3 Factor Classification -/

/-- The infinite Fibonacci word `List.fibonacciWord` avoids the factor `[true, true]` ($11$). -/
theorem fibonacciWord_avoids_11 : ¬ List.IsFactorOfInf [true, true] List.fibonacciWord :=
  List.not_isFactorOfInf_11_fibonacciWord

private theorem fibonacciWord_five : List.fibonacciWord 5 = false := rfl
private theorem fibonacciWord_six : List.fibonacciWord 6 = true := rfl

private theorem infSlice_fibonacciWord_zero_three :
    List.infSlice List.fibonacciWord 0 3 = [false, true, false] := by
  rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, List.infSlice_add, List.infSlice_add, List.infSlice_one,
    List.infSlice_one, List.infSlice_one]; rfl

private theorem infSlice_fibonacciWord_one_three :
    List.infSlice List.fibonacciWord 1 3 = [true, false, false] := by
  rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, List.infSlice_add, List.infSlice_add, List.infSlice_one,
    List.infSlice_one, List.infSlice_one]; rfl

private theorem infSlice_fibonacciWord_two_three :
    List.infSlice List.fibonacciWord 2 3 = [false, false, true] := by
  rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, List.infSlice_add, List.infSlice_add, List.infSlice_one,
    List.infSlice_one, List.infSlice_one]; rfl

/-- The length-$3$ slice of `List.fibonacciWord` starting at $0$-based index $4$ equals
`[true, false, true]` ($101$). -/
theorem infSlice_fibonacciWord_four_three :
    List.infSlice List.fibonacciWord 4 3 = [true, false, true] := by
  rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, List.infSlice_add, List.infSlice_add, List.infSlice_one,
    List.infSlice_one, List.infSlice_one, List.fibonacciWord_four, fibonacciWord_five,
    fibonacciWord_six]; rfl

/-- The binary word `[true, false, true]` ($101$) occurs as a contiguous factor of
`List.fibonacciWord`. -/
theorem isFactorOfInf_101_fibonacciWord :
    List.IsFactorOfInf [true, false, true] List.fibonacciWord :=
  ⟨4, infSlice_fibonacciWord_four_three⟩

/-- Refutation of the claim that every length-$3$ factor of `List.fibonacciWord` has `true`-count
equal to $1$ and `false`-count equal to $2$: the factor `[true, false, true]` ($101$) at index $4$
has two `true` symbols and one `false` symbol. -/
theorem not_forall_length_three_factor_count_true_eq_one :
    ¬ ∀ w : List Bool, List.IsFactorOfInf w List.fibonacciWord →
        w.length = 3 → w.count true = 1 ∧ w.count false = 2 := by
  intro h
  have h101 := h [true, false, true] isFactorOfInf_101_fibonacciWord rfl
  revert h101; decide

/-- In the finite iterate `List.fibonacciWordIter 3 = [false, true, false, false, true]` ($01001$),
every length-$3$ factor contains one `true` symbol and two `false` symbols (`101` first appears in
`List.fibonacciWordIter 4 = 01001010`). -/
theorem forall_infix_length_three_fibonacciWordIter_three :
    ∀ w : List Bool,
      w <:+: List.fibonacciWordIter 3 → w.length = 3 → w.count true = 1 ∧ w.count false = 2 := by
  have hiter3 : List.fibonacciWordIter 3 = [false, true, false, false, true] := rfl
  rw [hiter3]; intro w hinf hlen
  rcases w with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | w⟩⟩⟩
  · cases hlen
  · cases hlen
  · cases hlen
  · revert hinf; cases b₀ <;> cases b₁ <;> cases b₂ <;> decide
  · simp at hlen

/-- Exact classification of length-$3$ factors of `List.fibonacciWord`: a binary word `w` is a
length-$3$ factor of `List.fibonacciWord` if and only if `w` belongs to
`{[false, false, true], [false, true, false], [true, false, false], [true, false, true]}`
($\{001, 010, 100, 101\}$). -/
theorem isFactorOfInf_length_three_fibonacciWord_iff {w : List Bool} :
    (List.IsFactorOfInf w List.fibonacciWord ∧ w.length = 3) ↔
      w = [false, false, true] ∨ w = [false, true, false] ∨
        w = [true, false, false] ∨ w = [true, false, true] := by
  constructor
  · rintro ⟨hw, hlen⟩
    rcases w with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | w⟩⟩⟩
    · cases hlen
    · cases hlen
    · cases hlen
    · cases b₀ <;> cases b₁ <;> cases b₂
      · exact False.elim (List.not_isFactorOfInf_000_fibonacciWord hw)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact False.elim (List.not_isFactorOfInf_11_fibonacciWord (hw.of_infix ⟨[false], [], rfl⟩))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact False.elim (List.not_isFactorOfInf_11_fibonacciWord (hw.of_infix ⟨[], [false], rfl⟩))
      · exact False.elim (List.not_isFactorOfInf_111_fibonacciWord hw)
    · simp at hlen
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨2, infSlice_fibonacciWord_two_three⟩, rfl⟩
    · exact ⟨⟨0, infSlice_fibonacciWord_zero_three⟩, rfl⟩
    · exact ⟨⟨1, infSlice_fibonacciWord_one_three⟩, rfl⟩
    · exact ⟨isFactorOfInf_101_fibonacciWord, rfl⟩

/-- Sharp Sturmian balance on length-$3$ windows of `List.fibonacciWord`: every length-$3$ factor
contains either one `true` and two `false` symbols, or two `true` and one `false` symbol. -/
theorem count_length_three_factor_fibonacciWord {w : List Bool}
    (hw : List.IsFactorOfInf w List.fibonacciWord) (hlen : w.length = 3) :
    (w.count true = 1 ∧ w.count false = 2) ∨ (w.count true = 2 ∧ w.count false = 1) := by
  rcases isFactorOfInf_length_three_fibonacciWord_iff.mp ⟨hw, hlen⟩ with rfl | rfl | rfl | rfl <;>
    decide

/-- Every length-$3$ factor of `List.fibonacciWord` has both its `true` count and its `false` count
in the interval $[1, 2]$. -/
theorem count_bounds_length_three_factor_fibonacciWord {w : List Bool}
    (hw : List.IsFactorOfInf w List.fibonacciWord) (hlen : w.length = 3) :
    1 ≤ w.count true ∧ w.count true ≤ 2 ∧ 1 ≤ w.count false ∧ w.count false ≤ 2 := by
  rcases count_length_three_factor_fibonacciWord hw hlen with ⟨ht, hf⟩ | ⟨ht, hf⟩ <;> omega

/-! ### 4. Quantitative Prefix Discrepancy Bounds and Density Summary -/

/-- Uniform $C = 1$ prefix discrepancy bound for `true` ($1$) in `List.fibonacciWord`: for every
$n \in \mathbb{N}$, $\bigl||F[0..n-1]|_1 - n / \varphi^2\bigr| \le 1$. -/
theorem abs_countOnesPrefix_fibonacciWord_sub_le_one (n : ℕ) :
    |(countOnesPrefix List.fibonacciWord n : ℝ) - (n : ℝ) / Real.goldenRatio ^ 2| ≤ 1 := by
  have heq : (n : ℝ) / Real.goldenRatio ^ 2 = (n : ℝ) * (1 - 1 / Real.goldenRatio) := by
    rw [one_sub_inv_goldenRatio_eq_inv_sq, mul_one_div]
  rw [countOnesPrefix_def, heq]
  exact List.abs_card_filter_fibonacciWord_sub_le_one n

/-- Uniform $C = 1$ prefix discrepancy bound for `false` ($0$) in `List.fibonacciWord`: for every
$n \in \mathbb{N}$, $\bigl||F[0..n-1]|_0 - n / \varphi\bigr| \le 1$. -/
theorem abs_countZerosPrefix_fibonacciWord_sub_le_one (n : ℕ) :
    |(countZerosPrefix List.fibonacciWord n : ℝ) - (n : ℝ) / Real.goldenRatio| ≤ 1 := by
  have hsum : (countZerosPrefix List.fibonacciWord n : ℝ) =
      (n : ℝ) - (countOnesPrefix List.fibonacciWord n : ℝ) := by
    have h := countZerosPrefix_add_countOnesPrefix List.fibonacciWord n
    have hcast : (countZerosPrefix List.fibonacciWord n : ℝ) +
        (countOnesPrefix List.fibonacciWord n : ℝ) = (n : ℝ) := by exact_mod_cast h
    linarith
  have hdiff : (countZerosPrefix List.fibonacciWord n : ℝ) - (n : ℝ) / Real.goldenRatio =
      -((countOnesPrefix List.fibonacciWord n : ℝ) - (n : ℝ) / Real.goldenRatio ^ 2) := by
    rw [hsum]
    have hφ : 1 / Real.goldenRatio + 1 / Real.goldenRatio ^ 2 = 1 := by
      linarith [one_sub_inv_goldenRatio_eq_inv_sq]
    calc
      (n : ℝ) - (countOnesPrefix List.fibonacciWord n : ℝ) - (n : ℝ) / Real.goldenRatio
          = (n : ℝ) * (1 / Real.goldenRatio + 1 / Real.goldenRatio ^ 2) -
              (countOnesPrefix List.fibonacciWord n : ℝ) - (n : ℝ) * (1 / Real.goldenRatio) := by
            rw [hφ, mul_one, mul_one_div]
      _ = -((countOnesPrefix List.fibonacciWord n : ℝ) - (n : ℝ) / Real.goldenRatio ^ 2) := by
            rw [div_eq_mul_one_div]; ring
  rw [hdiff, abs_neg]
  exact abs_countOnesPrefix_fibonacciWord_sub_le_one n

/-- Existence of an absolute constant $C > 0$ bounding both prefix symbol discrepancies
$\bigl||F[0..n-1]|_1 - n / \varphi^2\bigr| \le C$ and
$\bigl||F[0..n-1]|_0 - n / \varphi\bigr| \le C$ uniformly for all $n \ge 1$. -/
theorem exists_prefix_discrepancy_bound_fibonacciWord :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      |(countOnesPrefix List.fibonacciWord n : ℝ) - (n : ℝ) / Real.goldenRatio ^ 2| ≤ C ∧
        |(countZerosPrefix List.fibonacciWord n : ℝ) - (n : ℝ) / Real.goldenRatio| ≤ C :=
  ⟨1, one_pos, fun n _ ↦
    ⟨abs_countOnesPrefix_fibonacciWord_sub_le_one n,
      abs_countZerosPrefix_fibonacciWord_sub_le_one n⟩⟩

/-- Combined summary of the global and local density properties of `List.fibonacciWord`:
(i) exact asymptotic symbol densities $\delta_0(F) = 1 / \varphi$ and
$\delta_1(F) = 1 / \varphi^2$;
(ii) uniform $O(1)$ finite-prefix discrepancy for both symbols across all $n \ge 1$; and
(iii) avoidance of `11` together with the sharp Sturmian balance $(1, 2) \vee (2, 1)$ on all
length-$3$ factors. -/
theorem summary_density_fibonacciWord :
    (HasSymbolDensity List.fibonacciWord false (1 / Real.goldenRatio) ∧
      HasSymbolDensity List.fibonacciWord true (1 / Real.goldenRatio ^ 2)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      |(countOnesPrefix List.fibonacciWord n : ℝ) - (n : ℝ) / Real.goldenRatio ^ 2| ≤ C ∧
        |(countZerosPrefix List.fibonacciWord n : ℝ) - (n : ℝ) / Real.goldenRatio| ≤ C) ∧
    (¬ List.IsFactorOfInf [true, true] List.fibonacciWord ∧
      ∀ w : List Bool, List.IsFactorOfInf w List.fibonacciWord → w.length = 3 →
        (w.count true = 1 ∧ w.count false = 2) ∨ (w.count true = 2 ∧ w.count false = 1)) :=
  ⟨⟨hasSymbolDensity_false_fibonacciWord, hasSymbolDensity_true_fibonacciWord⟩,
    exists_prefix_discrepancy_bound_fibonacciWord,
    ⟨fibonacciWord_avoids_11, fun _ hw hlen ↦ count_length_three_factor_fibonacciWord hw hlen⟩⟩

/-! ### 5. Linearized Polynomial and Formal Power Series Identities -/

/-- The $1$-indexed $\{0, 1\}$-valued infinite Fibonacci sequence $(F_k)_{k \ge 1}$ (extended by
`fibWordSeqNat 0 = 0`), defined by `fibWordSeqNat k = 1` if `List.fibonacciWord (k - 1) = true`
and `0` otherwise. -/
def fibWordSeqNat (k : ℕ) : ℕ := if List.fibonacciWord (k - 1) then 1 else 0

theorem fibWordSeqNat_def (k : ℕ) :
    fibWordSeqNat k = if List.fibonacciWord (k - 1) then 1 else 0 := rfl

@[simp, grind =] theorem fibWordSeqNat_zero : fibWordSeqNat 0 = 0 := rfl

@[simp, grind =] theorem fibWordSeqNat_succ (k : ℕ) :
    fibWordSeqNat (k + 1) = if List.fibonacciWord k then 1 else 0 := rfl

/-- Every value of `fibWordSeqNat` lies in $\{0, 1\}$. -/
theorem fibWordSeqNat_eq_zero_or_one (k : ℕ) :
    fibWordSeqNat k = 0 ∨ fibWordSeqNat k = 1 := by
  rw [fibWordSeqNat_def]; cases List.fibonacciWord (k - 1) <;> simp

/-- Idempotence of positive powers of `fibWordSeqNat k`: for every $m \ge 1$,
`(fibWordSeqNat k) ^ m = fibWordSeqNat k`. -/
theorem fibWordSeqNat_pow (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    fibWordSeqNat k ^ m = fibWordSeqNat k := by
  rcases fibWordSeqNat_eq_zero_or_one k with hk | hk
  · rw [hk, zero_pow (by omega)]
  · rw [hk, one_pow]

/-- Mechanical Beatty characterization of zeros of `fibWordSeqNat`: for $k \ge 1$,
`fibWordSeqNat k = 0` holds if and only if $k \in \mathrm{beattyPhiSet}$. -/
theorem fibWordSeqNat_eq_zero_iff_mem_beattyPhiSet {k : ℕ} (hk : 1 ≤ k) :
    fibWordSeqNat k = 0 ↔ k ∈ beattyPhiSet := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.mpr hk
  rw [fibWordSeqNat_succ, ← fibonacciWord_eq_false_iff_mem_beattyPhiSet]
  cases List.fibonacciWord j <;> simp

/-- Mechanical Beatty characterization of ones of `fibWordSeqNat`: for every $k \in \mathbb{N}$,
`fibWordSeqNat k = 1` holds if and only if $k \in \mathrm{beattyPhiSqSet}$. -/
theorem fibWordSeqNat_eq_one_iff_mem_beattyPhiSqSet (k : ℕ) :
    fibWordSeqNat k = 1 ↔ k ∈ beattyPhiSqSet := by
  rcases k with _ | j
  · refine ⟨fun h ↦ (by cases h), ?_⟩
    rw [mem_beattyPhiSqSet_iff]
    rintro ⟨n, hn1, h0⟩
    have hpos : 0 < ⌊(n : ℝ) * Real.goldenRatio ^ 2⌋₊ :=
      Beatty.natSeq_pos one_lt_goldenRatio_sq.le hn1
    omega
  · rw [fibWordSeqNat_succ, ← fibonacciWord_eq_true_iff_mem_beattyPhiSqSet]
    cases List.fibonacciWord j <;> simp

/-- The partial sum $\sum_{k=1}^N F_k$ of the $1$-indexed $\{0, 1\}$ Fibonacci sequence equals
`countOnesPrefix List.fibonacciWord N`. -/
theorem sum_Icc_fibWordSeqNat (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, fibWordSeqNat k = countOnesPrefix List.fibonacciWord N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, fibWordSeqNat_succ]
    simp only [countOnesPrefix_def, Finset.range_add_one, Finset.filter_insert]
    cases h : List.fibonacciWord N <;> simp [Finset.card_insert_of_notMem]

private theorem two_mul_sum_Icc_sub_eq (α : ℕ) :
    2 * ∑ j ∈ Finset.Icc 1 α, (α + 1 - j) = α * (α + 1) := by
  induction α with
  | zero => simp
  | succ α ih =>
    have hlast : α + 1 + 1 - (α + 1) = 1 := by omega
    rw [Finset.sum_Icc_succ_top (by omega), hlast]
    have hstep : ∑ j ∈ Finset.Icc 1 α, (α + 1 + 1 - j) =
        (∑ j ∈ Finset.Icc 1 α, (α + 1 - j)) + α := by
      have hcongr : ∑ j ∈ Finset.Icc 1 α, (α + 1 + 1 - j) =
          ∑ j ∈ Finset.Icc 1 α, ((α + 1 - j) + 1) :=
        Finset.sum_congr rfl fun j hj ↦ by have := (Finset.mem_Icc.mp hj).2; omega
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
      omega
    rw [hstep, mul_add, mul_add, ih]; ring

private theorem sum_Icc_sub_eq_nat (α : ℕ) :
    ∑ j ∈ Finset.Icc 1 α, (α + 1 - j) = α * (α + 1) / 2 := by
  have h := two_mul_sum_Icc_sub_eq α; omega

private theorem sum_Icc_sub_eq_real (α : ℕ) :
    (∑ j ∈ Finset.Icc 1 α, ((α + 1 - j : ℕ) : ℝ)) = ((α * (α + 1) : ℕ) : ℝ) / 2 := by
  have h : (2 : ℝ) * ∑ j ∈ Finset.Icc 1 α, ((α + 1 - j : ℕ) : ℝ) = ((α * (α + 1) : ℕ) : ℝ) := by
    exact_mod_cast two_mul_sum_Icc_sub_eq α
  linarith

private theorem weighted_pow_fibWordSeqNat_term_nat (α k : ℕ) :
    ∑ j ∈ Finset.Icc 1 α, (α + 1 - j) * fibWordSeqNat k ^ j =
      (α * (α + 1) / 2) * fibWordSeqNat k := by
  calc
    ∑ j ∈ Finset.Icc 1 α, (α + 1 - j) * fibWordSeqNat k ^ j
        = ∑ j ∈ Finset.Icc 1 α, (α + 1 - j) * fibWordSeqNat k :=
          Finset.sum_congr rfl fun j hj ↦ by rw [fibWordSeqNat_pow k (Finset.mem_Icc.mp hj).1]
    _ = (∑ j ∈ Finset.Icc 1 α, (α + 1 - j)) * fibWordSeqNat k := (Finset.sum_mul _ _ _).symm
    _ = (α * (α + 1) / 2) * fibWordSeqNat k := by rw [sum_Icc_sub_eq_nat]

private theorem weighted_pow_fibWordSeqNat_term_real (α k : ℕ) :
    (∑ j ∈ Finset.Icc 1 α, ((α + 1 - j : ℕ) : ℝ) * (fibWordSeqNat k : ℝ) ^ j) =
      ((α * (α + 1) : ℕ) : ℝ) / 2 * (fibWordSeqNat k : ℝ) := by
  calc
    (∑ j ∈ Finset.Icc 1 α, ((α + 1 - j : ℕ) : ℝ) * (fibWordSeqNat k : ℝ) ^ j)
        = ∑ j ∈ Finset.Icc 1 α, ((α + 1 - j : ℕ) : ℝ) * (fibWordSeqNat k : ℝ) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hpow : ((fibWordSeqNat k : ℝ) ^ j) = (fibWordSeqNat k : ℝ) := by
              exact_mod_cast fibWordSeqNat_pow k (Finset.mem_Icc.mp hj).1
            rw [hpow]
    _ = (∑ j ∈ Finset.Icc 1 α, ((α + 1 - j : ℕ) : ℝ)) * (fibWordSeqNat k : ℝ) :=
          (Finset.sum_mul _ _ _).symm
    _ = ((α * (α + 1) : ℕ) : ℝ) / 2 * (fibWordSeqNat k : ℝ) := by rw [sum_Icc_sub_eq_real]

/-- Natural-number form of the finite prefix weighted-power identity for the $\{0, 1\}$ Fibonacci
sequence: $\sum_{k=1}^N \sum_{j=1}^\alpha (\alpha + 1 - j) F_k^j =
\frac{\alpha(\alpha+1)}{2} \sum_{k=1}^N F_k$. -/
theorem sum_weighted_pow_fibWordSeqNat_nat (α N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 α, (α + 1 - j) * fibWordSeqNat k ^ j =
      (α * (α + 1) / 2) * ∑ k ∈ Finset.Icc 1 N, fibWordSeqNat k := by
  simp_rw [weighted_pow_fibWordSeqNat_term_nat, ← Finset.mul_sum]

/-- Real-valued finite prefix weighted-power identity for the $\{0, 1\}$ Fibonacci sequence:
$\sum_{k=1}^N \sum_{j=1}^\alpha (\alpha + 1 - j) F_k^j =
\frac{\alpha(\alpha+1)}{2} \sum_{k=1}^N F_k$ for all $\alpha, N \in \mathbb{N}$. -/
theorem sum_weighted_pow_fibWordSeqNat (α N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N,
        ∑ j ∈ Finset.Icc 1 α, ((α + 1 - j : ℕ) : ℝ) * (fibWordSeqNat k : ℝ) ^ j =
      ((α * (α + 1) : ℕ) : ℝ) / 2 * ∑ k ∈ Finset.Icc 1 N, (fibWordSeqNat k : ℝ) := by
  simp_rw [weighted_pow_fibWordSeqNat_term_real, ← Finset.mul_sum]

/-- Natural-number weighted-power identity restricted to the finite Fibonacci word $f_n$:
$\sum_{k=1}^{|f_n|} \sum_{j=1}^\alpha (\alpha + 1 - j) F_k^j =
\frac{\alpha(\alpha+1)}{2} |f_n|_1$. -/
theorem sum_weighted_pow_fibWordSeqNat_iter_nat (α n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (List.fibonacciWordIter n).length,
        ∑ j ∈ Finset.Icc 1 α, (α + 1 - j) * fibWordSeqNat k ^ j =
      (α * (α + 1) / 2) * (List.fibonacciWordIter n).count true := by
  rw [sum_weighted_pow_fibWordSeqNat_nat, sum_Icc_fibWordSeqNat,
    countOnesPrefix_eq_count_infPrefix, List.length_fibonacciWordIter,
    ← mechanicalFibonacciWord_eq_fibonacciWord, infPrefix_mechanical_fib]

/-- Real-valued weighted-power identity restricted to the finite Fibonacci word $f_n$:
$\sum_{k=1}^{|f_n|} \sum_{j=1}^\alpha (\alpha + 1 - j) F_k^j =
\frac{\alpha(\alpha+1)}{2} |f_n|_1$. -/
theorem sum_weighted_pow_fibWordSeqNat_iter (α n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (List.fibonacciWordIter n).length,
        ∑ j ∈ Finset.Icc 1 α, ((α + 1 - j : ℕ) : ℝ) * (fibWordSeqNat k : ℝ) ^ j =
      ((α * (α + 1) : ℕ) : ℝ) / 2 * ((List.fibonacciWordIter n).count true : ℝ) := by
  rw [sum_weighted_pow_fibWordSeqNat, ← Nat.cast_sum, sum_Icc_fibWordSeqNat,
    countOnesPrefix_eq_count_infPrefix, List.length_fibonacciWordIter,
    ← mechanicalFibonacciWord_eq_fibonacciWord, infPrefix_mechanical_fib]

/-- Formal power series identity corresponding to the infinite weighted-power series of the
$1$-indexed $\{0, 1\}$ Fibonacci sequence: in `PowerSeries ℝ`, the generating series of
$\sum_{j=1}^\alpha (\alpha + 1 - j) F_k^j$ ($k \ge 1$) equals $\frac{\alpha(\alpha+1)}{2}$ times
the counting series of $(F_k)_{k \ge 1}$. -/
theorem formalSeries_weighted_pow_fibWordSeqNat (α : ℕ) :
    PowerSeries.mk (fun k ↦
      if k = 0 then 0
      else ∑ j ∈ Finset.Icc 1 α, ((α + 1 - j : ℕ) : ℝ) * (fibWordSeqNat k : ℝ) ^ j) =
      PowerSeries.C (((α * (α + 1) : ℕ) : ℝ) / 2) *
        PowerSeries.mk (fun k ↦ if k = 0 then 0 else (fibWordSeqNat k : ℝ)) := by
  ext k; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
  split_ifs with hk
  · ring
  · exact weighted_pow_fibWordSeqNat_term_real α k

/-! ### 6. Morphic Fixed-Point Uniqueness, Ultrametric Convergence, and Geometric Visualizations -/

/-- The Fibonacci free-monoid endomorphism $\varphi : \{0, 1\}^* \to \{0, 1\}^*$ sending
`false` ($0$) to `ofList [false, true]` ($01$) and `true` ($1$) to `ofList [false]` ($0$). -/
def fibonacciMorphismEnd : Monoid.End (FreeMonoid Bool) :=
  FreeMonoid.lift fun b ↦ FreeMonoid.ofList (if b then [false] else [false, true])

theorem fibonacciMorphismEnd_def : fibonacciMorphismEnd =
    FreeMonoid.lift fun b ↦ FreeMonoid.ofList (if b then [false] else [false, true]) := rfl

@[simp, grind =] theorem fibonacciMorphismEnd_of (b : Bool) :
    fibonacciMorphismEnd (.of b) = FreeMonoid.ofList (if b then [false] else [false, true]) :=
  FreeMonoid.lift_eval_of _ _

/-- Action of `fibonacciMorphismEnd` on finite lists via `FreeMonoid.ofList` agrees with
`List.fibonacciSubst`. -/
theorem toList_fibonacciMorphismEnd_ofList (ω : List Bool) :
    (fibonacciMorphismEnd (FreeMonoid.ofList ω)).toList = List.fibonacciSubst ω := by
  induction ω with
  | nil => simp
  | cons b t ih =>
    rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.toList_mul, fibonacciMorphismEnd_of,
      FreeMonoid.toList_ofList, List.fibonacciSubst_cons, ih]

/-- For every $n \in \mathbb{N}$, the $n$-th iterate `(fibonacciMorphismEnd ^ n) (.of false)`
unpacks to `List.fibonacciWordIter n`. -/
theorem toList_fibonacciMorphismEnd_pow_false (n : ℕ) :
    ((fibonacciMorphismEnd ^ n) (.of false)).toList = List.fibonacciWordIter n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Monoid.End.coe_mul, Function.comp_apply,
      ← FreeMonoid.ofList_toList ((fibonacciMorphismEnd ^ n) (.of false)), ih,
      toList_fibonacciMorphismEnd_ofList, List.fibonacciWordIter_succ]

/-- The free-monoid endomorphism `fibonacciMorphismEnd` is prolongable at `false` ($0$). -/
theorem isProlongableAt_fibonacciMorphismEnd :
    FreeMonoid.IsProlongableAt fibonacciMorphismEnd false := by
  refine FreeMonoid.IsProlongableAt.of_nonErasing (fun b ↦ by cases b <;> simp) ?_ (by simp)
  simp only [fibonacciMorphismEnd_of, Bool.false_eq_true, ↓reduceIte, FreeMonoid.toList_ofList]
  exact ⟨[true], rfl⟩

/-- The canonical prolongable fixed point of `fibonacciMorphismEnd` starting at `false` coincides
with `List.fibonacciWord`. -/
theorem morphicFixedPoint_fibonacciMorphismEnd :
    FreeMonoid.morphicFixedPoint fibonacciMorphismEnd false
      isProlongableAt_fibonacciMorphismEnd = List.fibonacciWord := by
  funext k
  have hk_len : k < (List.fibonacciWordIter k).length := by
    rw [List.length_fibonacciWordIter]; exact self_lt_fib_add_two k
  have hpref := FreeMonoid.infPrefix_morphicFixedPoint fibonacciMorphismEnd false
    isProlongableAt_fibonacciMorphismEnd k
  rw [toList_fibonacciMorphismEnd_pow_false] at hpref
  have hget := congrArg (fun l : List Bool ↦ l[k]?) hpref
  rw [List.getElem?_infPrefix, ite_eq_left_iff.mpr fun h ↦ absurd hk_len h,
    List.getElem?_eq_getElem hk_len, Option.some.injEq] at hget
  exact hget.trans (List.fibonacciWord_eq_getElem hk_len).symm

/-- `List.fibonacciWord` is an infinite fixed point of `fibonacciMorphismEnd` starting with
`false`. -/
theorem isInfiniteFixedPoint_fibonacciWord :
    FreeMonoid.IsInfiniteFixedPoint fibonacciMorphismEnd List.fibonacciWord ∧
      List.fibonacciWord 0 = false :=
  ⟨morphicFixedPoint_fibonacciMorphismEnd ▸
      FreeMonoid.isInfiniteFixedPoint_morphicFixedPoint fibonacciMorphismEnd false
        isProlongableAt_fibonacciMorphismEnd,
    List.fibonacciWord_zero⟩

/-- Uniqueness of the Fibonacci fixed point: any right-infinite word `x : ℕ → Bool` that is an
infinite fixed point of `fibonacciMorphismEnd` and satisfies `x 0 = false` equals
`List.fibonacciWord`. -/
theorem eq_fibonacciWord_of_isInfiniteFixedPoint {x : ℕ → Bool}
    (hx : FreeMonoid.IsInfiniteFixedPoint fibonacciMorphismEnd x) (h0 : x 0 = false) :
    x = List.fibonacciWord :=
  (FreeMonoid.eq_morphicFixedPoint_of_isInfiniteFixedPoint
    isProlongableAt_fibonacciMorphismEnd hx h0).trans morphicFixedPoint_fibonacciMorphismEnd

/-- Embedding of the $n$-th finite Fibonacci word $\varphi^n(0)$ into the prefix ultrametric space
`InfiniteWordSpace Bool` by padding indices beyond `|φ^n(0)|` with `false`. -/
def fibIterInfiniteWord (n : ℕ) : InfiniteWordSpace Bool :=
  ⟨fun k ↦ (List.fibonacciWordIter n).getD k false⟩

theorem fibIterInfiniteWord_def (n : ℕ) :
    fibIterInfiniteWord n = ⟨fun k ↦ (List.fibonacciWordIter n).getD k false⟩ := rfl

@[simp, grind =] theorem fibIterInfiniteWord_toFun (n k : ℕ) :
    (fibIterInfiniteWord n).toFun k = (List.fibonacciWordIter n).getD k false := rfl

/-- Convergence $\lim_{n \to \infty} \varphi^n(0) = F$ in the prefix ultrametric space
`InfiniteWordSpace Bool`. -/
theorem tendsto_fibIterInfiniteWord :
    Filter.Tendsto fibIterInfiniteWord Filter.atTop (nhds ⟨List.fibonacciWord⟩) := by
  rw [tendsto_infiniteWordSpace_iff]
  intro k
  refine ⟨k, fun n hn i hi ↦ ?_⟩
  have hi_len : i < (List.fibonacciWordIter n).length := by
    rw [List.length_fibonacciWordIter]
    have hlt := self_lt_fib_add_two n
    omega
  rw [fibIterInfiniteWord_toFun, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len,
    Option.getD_some, InfiniteWordSpace.mk_toFun, List.fibonacciWord_eq_getElem hi_len]

/-- Equivalence of the morphic and mechanical characterizations of `List.fibonacciWord`:
(i) `List.fibonacciWord` is the unique infinite fixed point of `fibonacciMorphismEnd` starting
with `false`, and the sequence $\varphi^n(0)$ converges to `List.fibonacciWord` in the prefix
ultrametric space `InfiniteWordSpace Bool`; and
(ii) `List.fibonacciWord k` equals `false` iff $k + 1 \in \mathrm{beattyPhiSet}$ and `true` iff
$k + 1 \in \mathrm{beattyPhiSqSet}$. -/
theorem sec2_proposition2 :
    ((FreeMonoid.IsInfiniteFixedPoint fibonacciMorphismEnd List.fibonacciWord ∧
        List.fibonacciWord 0 = false ∧
        ∀ x : ℕ → Bool,
          FreeMonoid.IsInfiniteFixedPoint fibonacciMorphismEnd x →
            x 0 = false → x = List.fibonacciWord) ∧
      Filter.Tendsto fibIterInfiniteWord Filter.atTop (nhds ⟨List.fibonacciWord⟩)) ∧
    (∀ k : ℕ,
      (List.fibonacciWord k = false ↔ k + 1 ∈ beattyPhiSet) ∧
        (List.fibonacciWord k = true ↔ k + 1 ∈ beattyPhiSqSet)) :=
  ⟨⟨⟨isInfiniteFixedPoint_fibonacciWord.1, isInfiniteFixedPoint_fibonacciWord.2,
      fun _ hx h0 ↦ eq_fibonacciWord_of_isInfiniteFixedPoint hx h0⟩,
    tendsto_fibIterInfiniteWord⟩,
   fun k ↦ ⟨fibonacciWord_eq_false_iff_mem_beattyPhiSet k,
     fibonacciWord_eq_true_iff_mem_beattyPhiSqSet k⟩⟩

/-- Staircase lattice path $\mathbb{N} \to \mathbb{N} \times \mathbb{N}$ associated with a binary
word `w : ℕ → Bool`, mapping step `n` to `(n, countOnesPrefix w n)`. -/
def wordStaircasePath (w : ℕ → Bool) (n : ℕ) : ℕ × ℕ := (n, countOnesPrefix w n)

theorem wordStaircasePath_def (w : ℕ → Bool) (n : ℕ) :
    wordStaircasePath w n = (n, countOnesPrefix w n) := rfl

@[simp, grind =]
theorem wordStaircasePath_zero (w : ℕ → Bool) : wordStaircasePath w 0 = (0, 0) := rfl

/-- Stepwise transition of `wordStaircasePath`: advancing horizontally by `1` at step `n` and
rising vertically by `1` when `w n = true` (`0` when `w n = false`). -/
theorem wordStaircasePath_succ (w : ℕ → Bool) (n : ℕ) :
    wordStaircasePath w (n + 1) = (n + 1, countOnesPrefix w n + if w n then 1 else 0) := by
  rw [wordStaircasePath_def, countOnesPrefix_def, Finset.range_add_one, Finset.filter_insert]
  cases h : w n <;> simp [countOnesPrefix_def, Finset.card_insert_of_notMem]

/-- Every lattice vertex `(n, y) = wordStaircasePath List.fibonacciWord n` lies within vertical
distance at most $1$ of the line of slope $1 / \varphi^2$. -/
theorem abs_snd_wordStaircasePath_fibonacciWord_sub_le_one (n : ℕ) :
    |((wordStaircasePath List.fibonacciWord n).2 : ℝ) -
        ((wordStaircasePath List.fibonacciWord n).1 : ℝ) / Real.goldenRatio ^ 2| ≤ 1 :=
  abs_countOnesPrefix_fibonacciWord_sub_le_one n

/-- The $10$-vertex lattice polyline drawn in the schematic morphic staircase diagram:
`[(0, 0), (1, 0), (2, 0), (3, 1), (4, 1), (5, 1), (6, 2), (7, 2), (8, 3), (9, 3)]`. -/
def fig1TikzVertices : List (ℕ × ℕ) :=
  [(0, 0), (1, 0), (2, 0), (3, 1), (4, 1), (5, 1), (6, 2), (7, 2), (8, 3), (9, 3)]

theorem fig1TikzVertices_def : fig1TikzVertices =
    [(0, 0), (1, 0), (2, 0), (3, 1), (4, 1), (5, 1), (6, 2), (7, 2), (8, 3), (9, 3)] := rfl

@[simp, grind =] theorem length_fig1TikzVertices : fig1TikzVertices.length = 10 := rfl

/-- The $10$ binary letter labels (`a ↦ false`, `b ↦ true`) placed along the horizontal axis of the
schematic morphic staircase diagram: `a, b, a, a, a, b, a, b, a, a`. -/
def fig1TikzLabels : List Bool :=
  [false, true, false, false, false, true, false, true, false, false]

theorem fig1TikzLabels_def : fig1TikzLabels =
    [false, true, false, false, false, true, false, true, false, false] := rfl

@[simp, grind =] theorem length_fig1TikzLabels : fig1TikzLabels.length = 10 := rfl

/-- At step $2$, the Fibonacci staircase path `wordStaircasePath List.fibonacciWord` reaches
`(2, 1)`, differing from the third vertex `fig1TikzVertices[2] = (2, 0)` of the schematic
polyline. -/
theorem wordStaircasePath_fibonacciWord_two_ne_fig1 :
    wordStaircasePath List.fibonacciWord 2 = (2, 1) ∧
      wordStaircasePath List.fibonacciWord 2 ≠ fig1TikzVertices[2] :=
  ⟨rfl, by decide⟩

/-- The schematic label sequence `fig1TikzLabels` contains three consecutive `false` (`a`) symbols
and therefore cannot occur as a factor of `List.fibonacciWord`. -/
theorem fig1TikzLabels_not_factor_fibonacciWord :
    [false, false, false] <:+: fig1TikzLabels ∧
      ¬ List.IsFactorOfInf fig1TikzLabels List.fibonacciWord := by
  have hinf : [false, false, false] <:+: fig1TikzLabels :=
    ⟨[false, true], [true, false, true, false, false], rfl⟩
  exact ⟨hinf, fun h ↦ List.not_isFactorOfInf_000_fibonacciWord (h.of_infix hinf)⟩

/-- The initial $30$ values of the lower golden-ratio Beatty sequence
$f_1(n) = \lfloor n \varphi \rfloor_+$ for $1 \le n \le 30$. -/
def fig2BeattyPhi30 : List ℕ :=
  [1, 3, 4, 6, 8, 9, 11, 12, 14, 16, 17, 19, 21, 22, 24,
   25, 27, 29, 30, 32, 33, 35, 37, 38, 40, 42, 43, 45, 46, 48]

theorem fig2BeattyPhi30_def : fig2BeattyPhi30 =
    [1, 3, 4, 6, 8, 9, 11, 12, 14, 16, 17, 19, 21, 22, 24,
     25, 27, 29, 30, 32, 33, 35, 37, 38, 40, 42, 43, 45, 46, 48] := rfl

@[simp, grind =] theorem length_fig2BeattyPhi30 : fig2BeattyPhi30.length = 30 := rfl

/-- The initial $30$ values of the upper golden-ratio Beatty sequence
$f_2(n) = \lfloor n \varphi^2 \rfloor_+$ for $1 \le n \le 30$. -/
def fig2BeattyPhiSq30 : List ℕ :=
  [2, 5, 7, 10, 13, 15, 18, 20, 23, 26, 28, 31, 34, 36, 39,
   41, 44, 47, 49, 52, 54, 57, 60, 62, 65, 68, 70, 73, 75, 78]

theorem fig2BeattyPhiSq30_def : fig2BeattyPhiSq30 =
    [2, 5, 7, 10, 13, 15, 18, 20, 23, 26, 28, 31, 34, 36, 39,
     41, 44, 47, 49, 52, 54, 57, 60, 62, 65, 68, 70, 73, 75, 78] := rfl

@[simp, grind =] theorem length_fig2BeattyPhiSq30 : fig2BeattyPhiSq30.length = 30 := rfl

private theorem goldenRatio_tight_bounds :
    (161803 : ℝ) / 100000 < Real.goldenRatio ∧ Real.goldenRatio < (161804 : ℝ) / 100000 := by
  constructor <;> nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]

private theorem floor_mul_goldenRatio_of_nat_bounds {m k : ℕ}
    (hlo : 100000 * k ≤ 161803 * m) (hhi : 161804 * m < 100000 * (k + 1)) :
    ⌊(m : ℝ) * Real.goldenRatio⌋₊ = k := by
  obtain ⟨hφ_lo, hφ_hi⟩ := goldenRatio_tight_bounds
  rw [Nat.floor_eq_iff (mul_nonneg m.cast_nonneg Real.goldenRatio_pos.le)]
  have hlo_r : (100000 : ℝ) * (k : ℝ) ≤ (161803 : ℝ) * (m : ℝ) := by exact_mod_cast hlo
  have hhi_r : (161804 : ℝ) * (m : ℝ) < (100000 : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hhi
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := m.cast_nonneg
  constructor <;> nlinarith

private theorem fig2BeattyPhi30_nat_bounds : ∀ i : Fin 30,
    100000 * fig2BeattyPhi30[i.1] ≤ 161803 * (i.1 + 1) ∧
      161804 * (i.1 + 1) < 100000 * (fig2BeattyPhi30[i.1] + 1) := by decide

private theorem fig2BeattyPhiSq30_eq_add :
    ∀ i : Fin 30, fig2BeattyPhi30[i.1] + (i.1 + 1) = fig2BeattyPhiSq30[i.1] := by decide

/-- Verification of all $30$ coordinates $\lfloor (i + 1) \varphi \rfloor_+ =
\mathrm{fig2BeattyPhi30}[i]$ for $i \in \{0, \dots, 29\}$. -/
theorem natSeq_goldenRatio_eq_fig2BeattyPhi30 (i : Fin 30) :
    ⌊((i.1 + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ = fig2BeattyPhi30[i.1] := by
  obtain ⟨hlo, hhi⟩ := fig2BeattyPhi30_nat_bounds i
  exact floor_mul_goldenRatio_of_nat_bounds hlo hhi

/-- Verification of all $30$ coordinates $\lfloor (i + 1) \varphi^2 \rfloor_+ =
\mathrm{fig2BeattyPhiSq30}[i]$ for $i \in \{0, \dots, 29\}$. -/
theorem natSeq_goldenRatio_sq_eq_fig2BeattyPhiSq30 (i : Fin 30) :
    ⌊((i.1 + 1 : ℕ) : ℝ) * Real.goldenRatio ^ 2⌋₊ = fig2BeattyPhiSq30[i.1] := by
  rw [natSeq_goldenRatio_sq (i.1 + 1), natSeq_goldenRatio_eq_fig2BeattyPhi30 i,
    fig2BeattyPhiSq30_eq_add i]

end Papers.arxiv_2601_06150
