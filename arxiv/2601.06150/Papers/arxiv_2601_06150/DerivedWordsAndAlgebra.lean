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

public import PaperLib.Combinatorics.Words.FibonacciWord
public import Mathlib.Data.Fintype.Card
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Framed Fibonacci Words, Asymptotic Letter Densities, and Table 1

This module formalizes the Fibonacci-like word sequence $\mathbb{Y}$, the framed word sequence
$\mathbb{Q}$, their asymptotic letter densities, and the exact rational checks for Table 1 from
Section 4.5 of `Main.tex` under standard Lean axioms. For the
remaining parts of Sections 4.5–4.6, see `Papers.arxiv_2601_06150.FibLucasSeries`
(Fibonacci–Lucas dyadic telescoping series, Theorem 4.2) and
`Papers.arxiv_2601_06150.NoncommutativeInvariant` (noncommutative word algebra
$\mathbb{Z}\langle a, b \rangle$, `fibWordPow`, free-group invariant, and finite-word
$a$-densities, Section 4.6).

1. **Canonical two-letter alphabet $\{a, b\}$**: `TwoLetter`, its explicit two-element `Fintype`
   instance, and the bijection `twoLetterEquivBool : TwoLetter ≃ Bool` (`.a ↦ false`, `.b ↦ true`).
2. **Fibonacci-like sequence $\mathbb{Y}$ and framed sequence $\mathbb{Q}$**: recursive finite
   words `fibLikeWordY` ($y_0 = a$, $y_1 = ab$, $y_{n+2} = y_{n+1} y_n$), bridge to
   `List.fibonacciWordIter`, lengths $|y_n| = F_{n+2}$ and counts $|y_n|_a = F_{n+1}$,
   $|y_n|_b = F_n$, framed words `framedWordQ` ($q_m = a y_m b$) with $|q_m| = F_{m+2} + 2$,
   asymptotic letter densities $1/\varphi$ and $1/\varphi^2$ for $\mathbb{Q}$ and $\mathbb{Y}$, and
   exact rational density checks across $m = 3, \dots, 13$.

## Main declarations

* `Papers.arxiv_2601_06150.TwoLetter`, `Papers.arxiv_2601_06150.twoLetterEquivBool`,
  `Papers.arxiv_2601_06150.card_twoLetter`.
* `Papers.arxiv_2601_06150.fibLikeWordY`, `Papers.arxiv_2601_06150.framedWordQ`,
  `Papers.arxiv_2601_06150.HasWordSeqLetterDensity`,
  `Papers.arxiv_2601_06150.hasWordSeqLetterDensity_def`,
  `Papers.arxiv_2601_06150.wordSeqLetterDensity`,
  `Papers.arxiv_2601_06150.tendsto_fib_div_fib_succ`,
  `Papers.arxiv_2601_06150.tendsto_fib_div_fib_add_two`,
  `Papers.arxiv_2601_06150.hasWordSeqLetterDensity_framedWordQ_a`,
  `Papers.arxiv_2601_06150.hasWordSeqLetterDensity_framedWordQ_b`,
  `Papers.arxiv_2601_06150.hasWordSeqLetterDensity_fibLikeWordY_a`,
  `Papers.arxiv_2601_06150.hasWordSeqLetterDensity_fibLikeWordY_b`,
  `Papers.arxiv_2601_06150.framedWordQDensityA`, `Papers.arxiv_2601_06150.framedWordQDensityB`,
  `Papers.arxiv_2601_06150.fibLikeWordYDensityA`,
  `Papers.arxiv_2601_06150.fibLikeWordYDensityB`,
  `Papers.arxiv_2601_06150.framedWordQDensity_eq_tab1Exact`,
  `Papers.arxiv_2601_06150.abs_framedWordQDensity_sub_tab1Printed_lt_of_lt_four`,
  `Papers.arxiv_2601_06150.abs_framedWordQDensity_sub_tab1Printed_gt_of_four_le`,
  `Papers.arxiv_2601_06150.abs_fibLikeWordYDensityB_sub_tab1Printed_lt`,
  `Papers.arxiv_2601_06150.abs_fibLikeWordYDensityA_sub_tab1Printed_lt`,
  `Papers.arxiv_2601_06150.fibLikeWordYDensityA_eleven_truncation`.

## Source correspondence

Corresponds to Section 4.5 (before Theorem 4.2) of `Main.tex`
(`arXiv:2601.06150v2`, lines 552–699):
* Definition 4, Equation (4), Proposition 4.3: `fibLikeWordY`,
  `fibLikeWordY_def`, `fibLikeWordY_eq_map_fibonacciWordIter`, `length_fibLikeWordY`,
  `count_a_fibLikeWordY`, `count_b_fibLikeWordY`.
* Definition 5, Proposition 4.4: `framedWordQ`, `framedWordQ_def`,
  `framedWordQ_one`, `framedWordQ_two`, `framedWordQ_two_ne_aababa`, `length_framedWordQ`,
  `length_framedWordQ_eq_fib`, `count_a_framedWordQ`, `count_b_framedWordQ`.
* Theorem 4.1, Equation (5), Table 1:
  `HasWordSeqLetterDensity`, `hasWordSeqLetterDensity_def`, `wordSeqLetterDensity`,
  `tendsto_fib_div_fib_succ`, `tendsto_fib_div_fib_add_two`,
  `hasWordSeqLetterDensity_framedWordQ_a`, `hasWordSeqLetterDensity_framedWordQ_b`,
  `wordSeqLetterDensity_framedWordQ_a`, `wordSeqLetterDensity_framedWordQ_b`,
  `hasWordSeqLetterDensity_fibLikeWordY_a`, `hasWordSeqLetterDensity_fibLikeWordY_b`,
  `wordSeqLetterDensity_fibLikeWordY_a`, `wordSeqLetterDensity_fibLikeWordY_b`,
  `framedWordQDensityA`, `framedWordQDensityB`, `fibLikeWordYDensityA`, `fibLikeWordYDensityB`,
  `tab1PrintedQA`, `tab1PrintedQB`, `tab1PrintedYA`, `tab1PrintedYB`, `tab1ExactQA`, `tab1ExactQB`,
  `framedWordQDensity_eq_tab1Exact`, `abs_framedWordQDensity_sub_tab1Printed_lt_of_lt_four`,
  `abs_framedWordQDensity_sub_tab1Printed_gt_of_four_le`,
  `abs_fibLikeWordYDensityB_sub_tab1Printed_lt`, `abs_fibLikeWordYDensityA_sub_tab1Printed_lt`,
  `fibLikeWordYDensityA_eleven_truncation`.

## Formalization notes

Two compiled-source discrepancies in Section 4.5 of `Main.tex`
(`arXiv:2601.06150v2`) are recorded with explicit counterexamples and exact values:
1. Following Definition 5 (`Main.tex:602`), $q_2 = a y_2 b$ is printed as `aababa`,
   whereas $y_2 = aba$ gives $q_2 = \mathrm{aabab}$ (`framedWordQ_two`,
   `framedWordQ_two_ne_aababa`).
2. In Table 1 (`Main.tex:677-696`), the printed $\mathbb{Q}_m$
   densities match $(F_{m+1}+1)/(F_{m+2}+2)$ and $(F_m+1)/(F_{m+2}+2)$ to $6$ decimal places for
   $m = 3, \dots, 6$, whereas for $m = 7, \dots, 13$ each printed $\mathbb{Q}_m$ entry differs from
   the exact rational density by more than $0.005$
   (`abs_framedWordQDensity_sub_tab1Printed_gt_of_four_le`); for $\mathbb{Y}_m$, all entries round
   to $6$ decimals except $m = 11$ ($a$-density), where $144/233$ is truncated to `0.618025`
   (`fibLikeWordYDensityA_eleven_truncation`).
-/

@[expose] public section

namespace Papers.arxiv_2601_06150

/-! ### 1. Canonical two-letter alphabet $\{a, b\}$ -/

/-- The canonical two-letter alphabet $\{a, b\}$. -/
inductive TwoLetter : Type
  | a
  | b
  deriving DecidableEq, Repr

/-- Explicit two-element `Fintype` structure on `TwoLetter`. -/
instance instFintypeTwoLetter : Fintype TwoLetter where
  elems := {.a, .b}
  complete x := by cases x <;> simp

/-- The alphabet `TwoLetter` has cardinality `2`. -/
@[simp, grind =] theorem card_twoLetter : Fintype.card TwoLetter = 2 := rfl

/-- Canonical bijection between `TwoLetter` and `Bool` sending `.a ↦ false` and `.b ↦ true`. -/
def twoLetterEquivBool : TwoLetter ≃ Bool where
  toFun | .a => false | .b => true
  invFun | false => .a | true => .b
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Evaluation of `twoLetterEquivBool` on `.a`. -/
@[simp, grind =] theorem twoLetterEquivBool_a : twoLetterEquivBool .a = false := rfl

/-- Evaluation of `twoLetterEquivBool` on `.b`. -/
@[simp, grind =] theorem twoLetterEquivBool_b : twoLetterEquivBool .b = true := rfl

/-- Evaluation of `twoLetterEquivBool.symm` on `false`. -/
@[simp, grind =] theorem twoLetterEquivBool_symm_false : twoLetterEquivBool.symm false = .a := rfl

/-- Evaluation of `twoLetterEquivBool.symm` on `true`. -/
@[simp, grind =] theorem twoLetterEquivBool_symm_true : twoLetterEquivBool.symm true = .b := rfl

/-! ### 2. Fibonacci-like words $\mathbb{Y}$, framed words $\mathbb{Q}$, and asymptotic densities -/

/-- The Fibonacci-like sequence of finite words $\mathbb{Y} = (y_n)_{n \ge 0}$ over $\{a, b\}$,
defined recursively by $y_0 = a$, $y_1 = ab$, and $y_{n+2} = y_{n+1} y_n$. -/
def fibLikeWordY : ℕ → List TwoLetter
  | 0 => [.a]
  | 1 => [.a, .b]
  | n + 2 => fibLikeWordY (n + 1) ++ fibLikeWordY n

/-- Recursive unfolding equation for `fibLikeWordY`. -/
theorem fibLikeWordY_def (n : ℕ) :
    fibLikeWordY n = match n with
      | 0 => [.a] | 1 => [.a, .b] | k + 2 => fibLikeWordY (k + 1) ++ fibLikeWordY k := by
  cases n with | zero => rfl | succ k => cases k <;> rfl

/-- Initial word $y_0 = a$. -/
@[simp, grind =] theorem fibLikeWordY_zero : fibLikeWordY 0 = [.a] := rfl

/-- Initial word $y_1 = ab$. -/
@[simp, grind =] theorem fibLikeWordY_one : fibLikeWordY 1 = [.a, .b] := rfl

/-- Concatenation recurrence $y_{n+2} = y_{n+1} y_n$. -/
@[simp, grind =] theorem fibLikeWordY_add_two (n : ℕ) :
    fibLikeWordY (n + 2) = fibLikeWordY (n + 1) ++ fibLikeWordY n := rfl

/-- Identification of `fibLikeWordY n` with `List.fibonacciWordIter n` mapped along
`twoLetterEquivBool.symm`. -/
theorem fibLikeWordY_eq_map_fibonacciWordIter (n : ℕ) :
    fibLikeWordY n = (List.fibonacciWordIter n).map twoLetterEquivBool.symm := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih0 ih1 =>
    rw [fibLikeWordY_add_two, List.fibonacciWordIter_add_two, List.map_append, ih1, ih0]

/-- The $n$-th word $y_n$ has length $F_{n+2}$. -/
@[simp] theorem length_fibLikeWordY (n : ℕ) : (fibLikeWordY n).length = Nat.fib (n + 2) := by
  rw [fibLikeWordY_eq_map_fibonacciWordIter, List.length_map, List.length_fibonacciWordIter]

/-- The number of occurrences of `.a` in $y_n$ equals $F_{n+1}$. -/
@[simp] theorem count_a_fibLikeWordY (n : ℕ) : (fibLikeWordY n).count .a = Nat.fib (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih0 ih1 =>
    rw [fibLikeWordY_add_two, List.count_append, ih1, ih0,
      show k + 1 + 1 = k + 2 from rfl, show k + 2 + 1 = (k + 1) + 2 from rfl,
      Nat.fib_add_two (n := k + 1), add_comm]

/-- The number of occurrences of `.b` in $y_n$ equals $F_n$. -/
@[simp] theorem count_b_fibLikeWordY (n : ℕ) : (fibLikeWordY n).count .b = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih0 ih1 =>
    rw [fibLikeWordY_add_two, List.count_append, ih1, ih0, Nat.fib_add_two, add_comm]

/-- The framed word sequence $\mathbb{Q} = (q_m)_{m \ge 0}$ over $\{a, b\}$, obtained by framing
$y_m$ on the left by `.a` and on the right by `.b`: $q_m = a y_m b$. -/
def framedWordQ (m : ℕ) : List TwoLetter := [.a] ++ fibLikeWordY m ++ [.b]

/-- Definitional unfolding of `framedWordQ`. -/
theorem framedWordQ_def (m : ℕ) : framedWordQ m = [.a] ++ fibLikeWordY m ++ [.b] := rfl

/-- Evaluation $q_1 = a y_1 b = aabb$. -/
theorem framedWordQ_one : framedWordQ 1 = [.a, .a, .b, .b] := rfl

/-- Evaluation $q_2 = a y_2 b = aabab$ of length $5$. -/
theorem framedWordQ_two : framedWordQ 2 = [.a, .a, .b, .a, .b] := rfl

/-- The second framed word $q_2 = aabab$ differs from the six-letter string $aababa$. -/
theorem framedWordQ_two_ne_aababa : framedWordQ 2 ≠ [.a, .a, .b, .a, .b, .a] := by decide

/-- Framing adds two letters: $|q_m| = |y_m| + 2$ for every $m \in \mathbb{N}$. -/
theorem length_framedWordQ (m : ℕ) : (framedWordQ m).length = (fibLikeWordY m).length + 2 := by
  simp [framedWordQ_def]

/-- Closed-form length $|q_m| = F_{m+2} + 2$ for every $m \in \mathbb{N}$. -/
@[simp]
theorem length_framedWordQ_eq_fib (m : ℕ) : (framedWordQ m).length = Nat.fib (m + 2) + 2 := by
  rw [length_framedWordQ, length_fibLikeWordY]

/-- Number of occurrences of `.a` in $q_m$: $|q_m|_a = F_{m+1} + 1$. -/
@[simp] theorem count_a_framedWordQ (m : ℕ) : (framedWordQ m).count .a = Nat.fib (m + 1) + 1 := by
  rw [framedWordQ_def, List.count_append, List.count_append, count_a_fibLikeWordY]
  change 1 + Nat.fib (m + 1) + 0 = Nat.fib (m + 1) + 1; omega

/-- Number of occurrences of `.b` in $q_m$: $|q_m|_b = F_m + 1$. -/
@[simp] theorem count_b_framedWordQ (m : ℕ) : (framedWordQ m).count .b = Nat.fib m + 1 := by
  rw [framedWordQ_def, List.count_append, List.count_append, count_b_fibLikeWordY]
  change 0 + Nat.fib m + 1 = Nat.fib m + 1; omega

/-- Predicate asserting that the sequence of finite words `W : ℕ → List TwoLetter` has asymptotic
letter density `d` for the symbol `c`. -/
def HasWordSeqLetterDensity (W : ℕ → List TwoLetter) (c : TwoLetter) (d : ℝ) : Prop :=
  Filter.Tendsto (fun m : ℕ ↦ ((W m).count c : ℝ) / ((W m).length : ℝ)) Filter.atTop (nhds d)

/-- Definitional unfolding of `HasWordSeqLetterDensity`. -/
theorem hasWordSeqLetterDensity_def (W : ℕ → List TwoLetter) (c : TwoLetter) (d : ℝ) :
    HasWordSeqLetterDensity W c d =
      Filter.Tendsto (fun m : ℕ ↦ ((W m).count c : ℝ) / ((W m).length : ℝ))
        Filter.atTop (nhds d) := rfl

/-- Unfolding equivalence for `HasWordSeqLetterDensity`. -/
@[simp, grind =] theorem hasWordSeqLetterDensity_iff (W : ℕ → List TwoLetter) (c : TwoLetter)
    (d : ℝ) : HasWordSeqLetterDensity W c d ↔
      Filter.Tendsto (fun m : ℕ ↦ ((W m).count c : ℝ) / ((W m).length : ℝ))
        Filter.atTop (nhds d) := Iff.rfl

/-- The asymptotic letter density of `c` in a word sequence `W`, defined as the limit along
`Filter.atTop` of `((W m).count c : ℝ) / ((W m).length : ℝ)`. -/
noncomputable def wordSeqLetterDensity (W : ℕ → List TwoLetter) (c : TwoLetter) : ℝ :=
  Filter.limUnder Filter.atTop (fun m : ℕ ↦ ((W m).count c : ℝ) / ((W m).length : ℝ))

/-- Definitional unfolding of `wordSeqLetterDensity`. -/
theorem wordSeqLetterDensity_def (W : ℕ → List TwoLetter) (c : TwoLetter) :
    wordSeqLetterDensity W c =
      Filter.limUnder Filter.atTop (fun m : ℕ ↦ ((W m).count c : ℝ) / ((W m).length : ℝ)) := rfl

/-- If `W` has asymptotic letter density `d` for `c`, then `wordSeqLetterDensity W c = d`. -/
theorem HasWordSeqLetterDensity.wordSeqLetterDensity_eq {W : ℕ → List TwoLetter} {c : TwoLetter}
    {d : ℝ} (h : HasWordSeqLetterDensity W c d) : wordSeqLetterDensity W c = d :=
  wordSeqLetterDensity_def W c ▸ h.limUnder_eq

private lemma tendsto_goldenConj_div_goldenRatio_pow :
    Filter.Tendsto (fun k : ℕ ↦ (Real.goldenConj / Real.goldenRatio) ^ k)
      Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have habs_lt : |Real.goldenConj / Real.goldenRatio| < 1 := by
    rw [abs_div, abs_of_neg Real.goldenConj_neg, abs_of_pos Real.goldenRatio_pos,
      div_lt_one Real.goldenRatio_pos]
    linarith [Real.neg_one_lt_goldenConj, Real.one_lt_goldenRatio]
  have hgeom := tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := |Real.goldenConj / Real.goldenRatio|) (abs_nonneg _) habs_lt
  exact hgeom.congr fun k ↦ (abs_pow (Real.goldenConj / Real.goldenRatio) k).symm

/-- Consecutive Fibonacci ratios satisfy $\lim_{k \to \infty} F_k / F_{k+1} = 1 / \varphi$. -/
theorem tendsto_fib_div_fib_succ :
    Filter.Tendsto (fun k : ℕ ↦ (Nat.fib k : ℝ) / (Nat.fib (k + 1) : ℝ))
      Filter.atTop (nhds (1 / Real.goldenRatio)) := by
  set r : ℝ := Real.goldenConj / Real.goldenRatio
  have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  have hsqrt5 : (Real.sqrt 5 : ℝ) ≠ 0 := by positivity
  have hr := tendsto_goldenConj_div_goldenRatio_pow
  have hnum : Filter.Tendsto (fun k : ℕ ↦ 1 - r ^ k) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hr
  have hden : Filter.Tendsto (fun k : ℕ ↦ Real.goldenRatio - Real.goldenConj * r ^ k)
      Filter.atTop (nhds Real.goldenRatio) := by
    simpa using (tendsto_const_nhds (x := Real.goldenRatio)).sub (hr.const_mul Real.goldenConj)
  refine (hnum.div hden hφ).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k _
  change (1 - r ^ k) / (Real.goldenRatio - Real.goldenConj * r ^ k) =
    (Nat.fib k : ℝ) / (Nat.fib (k + 1) : ℝ)
  have hpow : (Real.goldenRatio : ℝ) ^ k ≠ 0 := pow_ne_zero k hφ
  have hψ : Real.goldenConj ^ k = Real.goldenRatio ^ k * r ^ k := by
    rw [← mul_pow, mul_div_cancel₀ _ hφ]
  have hψ1 : Real.goldenConj ^ (k + 1) = Real.goldenConj * (Real.goldenRatio ^ k * r ^ k) := by
    rw [pow_succ', hψ]
  rw [Real.coe_fib_eq k, Real.coe_fib_eq (k + 1), div_div_div_cancel_right₀ hsqrt5,
    hψ, pow_succ', hψ1]
  have hnum_eq : Real.goldenRatio ^ k - Real.goldenRatio ^ k * r ^ k =
      Real.goldenRatio ^ k * (1 - r ^ k) := by ring
  have hden_eq : Real.goldenRatio * Real.goldenRatio ^ k -
      Real.goldenConj * (Real.goldenRatio ^ k * r ^ k) =
      Real.goldenRatio ^ k * (Real.goldenRatio - Real.goldenConj * r ^ k) := by ring
  rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hpow]

/-- Two-step Fibonacci ratios satisfy $\lim_{k \to \infty} F_k / F_{k+2} = 1 / \varphi^2$. -/
theorem tendsto_fib_div_fib_add_two :
    Filter.Tendsto (fun k : ℕ ↦ (Nat.fib k : ℝ) / (Nat.fib (k + 2) : ℝ))
      Filter.atTop (nhds (1 / Real.goldenRatio ^ 2)) := by
  have h2 := tendsto_fib_div_fib_succ.comp (Filter.tendsto_add_atTop_nat 1)
  have hmul : Filter.Tendsto
      (fun k : ℕ ↦ ((Nat.fib k : ℝ) / (Nat.fib (k + 1) : ℝ)) *
        ((Nat.fib (k + 1) : ℝ) / (Nat.fib (k + 2) : ℝ)))
      Filter.atTop (nhds (1 / Real.goldenRatio ^ 2)) := by
    have htarget : (1 / Real.goldenRatio) * (1 / Real.goldenRatio) =
        1 / Real.goldenRatio ^ 2 := by field_simp [Real.goldenRatio_ne_zero]
    rw [← htarget]; exact tendsto_fib_div_fib_succ.mul h2
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 0] with k _
  have hpos : (Nat.fib (k + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (Nat.succ_pos k)).ne'
  field_simp [hpos]

private lemma tendsto_fib_add_two_inv :
    Filter.Tendsto (fun m : ℕ ↦ 1 / (Nat.fib (m + 2) : ℝ)) Filter.atTop (nhds 0) := by
  have hlt_fib : ∀ n : ℕ, n < Nat.fib (n + 2) := fun n ↦ by
    induction n with
    | zero => decide
    | succ k ih =>
      have : Nat.fib (k + 2) < Nat.fib (k + 1 + 2) :=
        Nat.fib_add_two_strictMono (Nat.lt_succ_self k)
      omega
  refine squeeze_zero' (Filter.Eventually.of_forall fun m ↦ by positivity) ?_
    tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr (hlt_fib m).le)

/-- The framed word sequence $\mathbb{Q}$ has asymptotic `.a`-density $1 / \varphi$. -/
theorem hasWordSeqLetterDensity_framedWordQ_a :
    HasWordSeqLetterDensity framedWordQ .a (1 / Real.goldenRatio) := by
  rw [hasWordSeqLetterDensity_iff]
  have hratio := tendsto_fib_div_fib_succ.comp (Filter.tendsto_add_atTop_nat 1)
  have hinv := tendsto_fib_add_two_inv
  have hnum : Filter.Tendsto
      (fun m : ℕ ↦ (Nat.fib (m + 1) : ℝ) / (Nat.fib (m + 2) : ℝ) + 1 / (Nat.fib (m + 2) : ℝ))
      Filter.atTop (nhds (1 / Real.goldenRatio)) := by simpa using hratio.add hinv
  have hden : Filter.Tendsto (fun m : ℕ ↦ 1 + 2 * (1 / (Nat.fib (m + 2) : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul 2)
  have hquot := Filter.Tendsto.div hnum hden one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 0] with m _
  have hfib_ne : (Nat.fib (m + 2) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne'
  dsimp; rw [count_a_framedWordQ, length_framedWordQ_eq_fib]; push_cast; field_simp [hfib_ne]

/-- The framed word sequence $\mathbb{Q}$ has asymptotic `.b`-density $1 / \varphi^2$. -/
theorem hasWordSeqLetterDensity_framedWordQ_b :
    HasWordSeqLetterDensity framedWordQ .b (1 / Real.goldenRatio ^ 2) := by
  rw [hasWordSeqLetterDensity_iff]
  have hinv := tendsto_fib_add_two_inv
  have hnum : Filter.Tendsto
      (fun m : ℕ ↦ (Nat.fib m : ℝ) / (Nat.fib (m + 2) : ℝ) + 1 / (Nat.fib (m + 2) : ℝ))
      Filter.atTop (nhds (1 / Real.goldenRatio ^ 2)) := by
    simpa using tendsto_fib_div_fib_add_two.add hinv
  have hden : Filter.Tendsto (fun m : ℕ ↦ 1 + 2 * (1 / (Nat.fib (m + 2) : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul 2)
  have hquot := Filter.Tendsto.div hnum hden one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 0] with m _
  have hfib_ne : (Nat.fib (m + 2) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne'
  dsimp; rw [count_b_framedWordQ, length_framedWordQ_eq_fib]; push_cast; field_simp [hfib_ne]

/-- Exact value of the asymptotic `.a`-density in $\mathbb{Q}$:
`wordSeqLetterDensity framedWordQ .a = 1 / Real.goldenRatio`. -/
theorem wordSeqLetterDensity_framedWordQ_a :
    wordSeqLetterDensity framedWordQ .a = 1 / Real.goldenRatio :=
  hasWordSeqLetterDensity_framedWordQ_a.wordSeqLetterDensity_eq

/-- Exact value of the asymptotic `.b`-density in $\mathbb{Q}$:
`wordSeqLetterDensity framedWordQ .b = 1 / Real.goldenRatio ^ 2`. -/
theorem wordSeqLetterDensity_framedWordQ_b :
    wordSeqLetterDensity framedWordQ .b = 1 / Real.goldenRatio ^ 2 :=
  hasWordSeqLetterDensity_framedWordQ_b.wordSeqLetterDensity_eq

/-- The unframed Fibonacci-like sequence $\mathbb{Y}$ has asymptotic `.a`-density $1 / \varphi$. -/
theorem hasWordSeqLetterDensity_fibLikeWordY_a :
    HasWordSeqLetterDensity fibLikeWordY .a (1 / Real.goldenRatio) := by
  rw [hasWordSeqLetterDensity_iff]
  refine (tendsto_fib_div_fib_succ.comp (Filter.tendsto_add_atTop_nat 1)).congr fun m ↦ ?_
  simp [Function.comp_apply]

/-- The unframed Fibonacci-like sequence $\mathbb{Y}$ has asymptotic `.b`-density
$1 / \varphi^2$. -/
theorem hasWordSeqLetterDensity_fibLikeWordY_b :
    HasWordSeqLetterDensity fibLikeWordY .b (1 / Real.goldenRatio ^ 2) := by
  rw [hasWordSeqLetterDensity_iff]
  exact tendsto_fib_div_fib_add_two.congr fun m ↦ by simp

/-- Exact value of the asymptotic `.a`-density in $\mathbb{Y}$. -/
theorem wordSeqLetterDensity_fibLikeWordY_a :
    wordSeqLetterDensity fibLikeWordY .a = 1 / Real.goldenRatio :=
  hasWordSeqLetterDensity_fibLikeWordY_a.wordSeqLetterDensity_eq

/-- Exact value of the asymptotic `.b`-density in $\mathbb{Y}$. -/
theorem wordSeqLetterDensity_fibLikeWordY_b :
    wordSeqLetterDensity fibLikeWordY .b = 1 / Real.goldenRatio ^ 2 :=
  hasWordSeqLetterDensity_fibLikeWordY_b.wordSeqLetterDensity_eq

/-- Exact rational `.a`-density `|q_m|_a / |q_m|` of the finite framed word `framedWordQ m`. -/
def framedWordQDensityA (m : ℕ) : ℚ :=
  ((framedWordQ m).count .a : ℚ) / ((framedWordQ m).length : ℚ)

/-- Definitional unfolding of `framedWordQDensityA`. -/
theorem framedWordQDensityA_def (m : ℕ) :
    framedWordQDensityA m = ((framedWordQ m).count .a : ℚ) / ((framedWordQ m).length : ℚ) := rfl

/-- Exact rational `.b`-density `|q_m|_b / |q_m|` of the finite framed word `framedWordQ m`. -/
def framedWordQDensityB (m : ℕ) : ℚ :=
  ((framedWordQ m).count .b : ℚ) / ((framedWordQ m).length : ℚ)

/-- Definitional unfolding of `framedWordQDensityB`. -/
theorem framedWordQDensityB_def (m : ℕ) :
    framedWordQDensityB m = ((framedWordQ m).count .b : ℚ) / ((framedWordQ m).length : ℚ) := rfl

/-- Exact rational `.a`-density `|y_m|_a / |y_m|` of the Fibonacci-like word `fibLikeWordY m`. -/
def fibLikeWordYDensityA (m : ℕ) : ℚ :=
  ((fibLikeWordY m).count .a : ℚ) / ((fibLikeWordY m).length : ℚ)

/-- Definitional unfolding of `fibLikeWordYDensityA`. -/
theorem fibLikeWordYDensityA_def (m : ℕ) :
    fibLikeWordYDensityA m = ((fibLikeWordY m).count .a : ℚ) / ((fibLikeWordY m).length : ℚ) := rfl

/-- Exact rational `.b`-density `|y_m|_b / |y_m|` of the Fibonacci-like word `fibLikeWordY m`. -/
def fibLikeWordYDensityB (m : ℕ) : ℚ :=
  ((fibLikeWordY m).count .b : ℚ) / ((fibLikeWordY m).length : ℚ)

/-- Definitional unfolding of `fibLikeWordYDensityB`. -/
theorem fibLikeWordYDensityB_def (m : ℕ) :
    fibLikeWordYDensityB m = ((fibLikeWordY m).count .b : ℚ) / ((fibLikeWordY m).length : ℚ) := rfl

/-- Printed 6-decimal `.a`-density values for `framedWordQ m` across $m = 3, \dots, 13$. -/
def tab1PrintedQA : List ℚ :=
  [571429 / 1000000, 600000 / 1000000, 600000 / 1000000, 608696 / 1000000,
   605263 / 1000000, 606557 / 1000000, 606061 / 1000000, 606250 / 1000000,
   606178 / 1000000, 606206 / 1000000, 606195 / 1000000]

/-- Definitional unfolding of `tab1PrintedQA`. -/
theorem tab1PrintedQA_def : tab1PrintedQA =
    [571429 / 1000000, 600000 / 1000000, 600000 / 1000000, 608696 / 1000000,
     605263 / 1000000, 606557 / 1000000, 606061 / 1000000, 606250 / 1000000,
     606178 / 1000000, 606206 / 1000000, 606195 / 1000000] := rfl

/-- Length of `tab1PrintedQA`. -/
@[simp, grind =] theorem length_tab1PrintedQA : tab1PrintedQA.length = 11 := rfl

/-- Printed 6-decimal `.b`-density values for `framedWordQ m` across $m = 3, \dots, 13$. -/
def tab1PrintedQB : List ℚ :=
  [428571 / 1000000, 400000 / 1000000, 400000 / 1000000, 391304 / 1000000,
   394737 / 1000000, 393443 / 1000000, 393939 / 1000000, 393750 / 1000000,
   393822 / 1000000, 393794 / 1000000, 393805 / 1000000]

/-- Definitional unfolding of `tab1PrintedQB`. -/
theorem tab1PrintedQB_def : tab1PrintedQB =
    [428571 / 1000000, 400000 / 1000000, 400000 / 1000000, 391304 / 1000000,
     394737 / 1000000, 393443 / 1000000, 393939 / 1000000, 393750 / 1000000,
     393822 / 1000000, 393794 / 1000000, 393805 / 1000000] := rfl

/-- Length of `tab1PrintedQB`. -/
@[simp, grind =] theorem length_tab1PrintedQB : tab1PrintedQB.length = 11 := rfl

/-- Printed 6-decimal `.a`-density values for `fibLikeWordY m` across $m = 3, \dots, 13$. -/
def tab1PrintedYA : List ℚ :=
  [600000 / 1000000, 625000 / 1000000, 615385 / 1000000, 619048 / 1000000,
   617647 / 1000000, 618182 / 1000000, 617978 / 1000000, 618056 / 1000000,
   618025 / 1000000, 618037 / 1000000, 618033 / 1000000]

/-- Definitional unfolding of `tab1PrintedYA`. -/
theorem tab1PrintedYA_def : tab1PrintedYA =
    [600000 / 1000000, 625000 / 1000000, 615385 / 1000000, 619048 / 1000000,
     617647 / 1000000, 618182 / 1000000, 617978 / 1000000, 618056 / 1000000,
     618025 / 1000000, 618037 / 1000000, 618033 / 1000000] := rfl

/-- Length of `tab1PrintedYA`. -/
@[simp, grind =] theorem length_tab1PrintedYA : tab1PrintedYA.length = 11 := rfl

/-- Printed 6-decimal `.b`-density values for `fibLikeWordY m` across $m = 3, \dots, 13$. -/
def tab1PrintedYB : List ℚ :=
  [400000 / 1000000, 375000 / 1000000, 384615 / 1000000, 380952 / 1000000,
   382353 / 1000000, 381818 / 1000000, 382022 / 1000000, 381944 / 1000000,
   381974 / 1000000, 381963 / 1000000, 381967 / 1000000]

/-- Definitional unfolding of `tab1PrintedYB`. -/
theorem tab1PrintedYB_def : tab1PrintedYB =
    [400000 / 1000000, 375000 / 1000000, 384615 / 1000000, 380952 / 1000000,
     382353 / 1000000, 381818 / 1000000, 382022 / 1000000, 381944 / 1000000,
     381974 / 1000000, 381963 / 1000000, 381967 / 1000000] := rfl

/-- Length of `tab1PrintedYB`. -/
@[simp, grind =] theorem length_tab1PrintedYB : tab1PrintedYB.length = 11 := rfl

/-- Exact rational `.a`-density values for `framedWordQ m` across $m = 3, \dots, 13$. -/
def tab1ExactQA : List ℚ :=
  [4 / 7, 3 / 5, 3 / 5, 14 / 23, 11 / 18, 35 / 57, 8 / 13, 45 / 73, 29 / 47, 234 / 379, 21 / 34]

/-- Definitional unfolding of `tab1ExactQA`. -/
theorem tab1ExactQA_def : tab1ExactQA =
    [4 / 7, 3 / 5, 3 / 5, 14 / 23, 11 / 18, 35 / 57, 8 / 13, 45 / 73, 29 / 47,
     234 / 379, 21 / 34] := rfl

/-- Length of `tab1ExactQA`. -/
@[simp, grind =] theorem length_tab1ExactQA : tab1ExactQA.length = 11 := rfl

/-- Exact rational `.b`-density values for `framedWordQ m` across $m = 3, \dots, 13$. -/
def tab1ExactQB : List ℚ :=
  [3 / 7, 2 / 5, 2 / 5, 9 / 23, 7 / 18, 22 / 57, 5 / 13, 28 / 73, 18 / 47, 145 / 379, 13 / 34]

/-- Definitional unfolding of `tab1ExactQB`. -/
theorem tab1ExactQB_def : tab1ExactQB =
    [3 / 7, 2 / 5, 2 / 5, 9 / 23, 7 / 18, 22 / 57, 5 / 13, 28 / 73, 18 / 47,
     145 / 379, 13 / 34] := rfl

/-- Length of `tab1ExactQB`. -/
@[simp, grind =] theorem length_tab1ExactQB : tab1ExactQB.length = 11 := rfl

private lemma fib_small :
    Nat.fib 3 = 2 ∧ Nat.fib 4 = 3 ∧ Nat.fib 5 = 5 ∧ Nat.fib 6 = 8 ∧ Nat.fib 7 = 13 ∧
    Nat.fib 8 = 21 ∧ Nat.fib 9 = 34 ∧ Nat.fib 10 = 55 ∧ Nat.fib 11 = 89 ∧ Nat.fib 12 = 144 ∧
    Nat.fib 13 = 233 ∧ Nat.fib 14 = 377 ∧ Nat.fib 15 = 610 := by decide

/-- Exact rational `.a`- and `.b`-densities of `framedWordQ (i.1 + 3)` for `i : Fin 11`. -/
theorem framedWordQDensity_eq_tab1Exact (i : Fin 11) :
    framedWordQDensityA (i.1 + 3) = tab1ExactQA[i.1] ∧
      framedWordQDensityB (i.1 + 3) = tab1ExactQB[i.1] := by
  rw [framedWordQDensityA_def, framedWordQDensityB_def, count_a_framedWordQ, count_b_framedWordQ,
    length_framedWordQ_eq_fib]
  fin_cases i <;> norm_num [fib_small, tab1ExactQA, tab1ExactQB]

/-- For $m \in \{3, 4, 5, 6\}$ (`i.1 < 4`), the printed `.a`- and `.b`-densities of `framedWordQ m`
agree with the exact rational densities to $6$ decimal places (error $< 5 \times 10^{-7}$). -/
theorem abs_framedWordQDensity_sub_tab1Printed_lt_of_lt_four (i : Fin 11) (hi : i.1 < 4) :
    |framedWordQDensityA (i.1 + 3) - tab1PrintedQA[i.1]| < 1 / 2000000 ∧
      |framedWordQDensityB (i.1 + 3) - tab1PrintedQB[i.1]| < 1 / 2000000 := by
  rw [(framedWordQDensity_eq_tab1Exact i).1, (framedWordQDensity_eq_tab1Exact i).2]
  fin_cases i <;> first | (dsimp at hi; omega) |
    norm_num [tab1ExactQA, tab1ExactQB, tab1PrintedQA, tab1PrintedQB]

/-- For $m \in \{7, \dots, 13\}$ (`4 ≤ i.1`), both printed densities for `framedWordQ m` deviate
from the exact rational densities by more than $1 / 200 = 0.005$. -/
theorem abs_framedWordQDensity_sub_tab1Printed_gt_of_four_le (i : Fin 11) (hi : 4 ≤ i.1) :
    1 / 200 < |framedWordQDensityA (i.1 + 3) - tab1PrintedQA[i.1]| ∧
      1 / 200 < |framedWordQDensityB (i.1 + 3) - tab1PrintedQB[i.1]| := by
  rw [(framedWordQDensity_eq_tab1Exact i).1, (framedWordQDensity_eq_tab1Exact i).2]
  fin_cases i <;> first | (dsimp at hi; omega) |
    norm_num [tab1ExactQA, tab1ExactQB, tab1PrintedQA, tab1PrintedQB]

/-- For all $m \in \{3, \dots, 13\}$, the printed `.b`-densities of `fibLikeWordY m` agree with the
exact rational densities to $6$ decimal places (error $< 5 \times 10^{-7}$). -/
theorem abs_fibLikeWordYDensityB_sub_tab1Printed_lt (i : Fin 11) :
    |fibLikeWordYDensityB (i.1 + 3) - tab1PrintedYB[i.1]| < 1 / 2000000 := by
  rw [fibLikeWordYDensityB_def, count_b_fibLikeWordY, length_fibLikeWordY]
  fin_cases i <;> norm_num [fib_small, tab1PrintedYB]

/-- For $m \in \{3, \dots, 13\} \setminus \{11\}$ (`i.1 ≠ 8`), the printed `.a`-densities of
`fibLikeWordY m` agree with the exact rational densities to $6$ decimal places. -/
theorem abs_fibLikeWordYDensityA_sub_tab1Printed_lt (i : Fin 11) (hi : i.1 ≠ 8) :
    |fibLikeWordYDensityA (i.1 + 3) - tab1PrintedYA[i.1]| < 1 / 2000000 := by
  rw [fibLikeWordYDensityA_def, count_a_fibLikeWordY, length_fibLikeWordY]
  fin_cases i <;> first | contradiction | norm_num [fib_small, tab1PrintedYA]

/-- At $m = 11$, `fibLikeWordYDensityA 11 = 144 / 233` differs from the truncated value `0.618025`
by strictly between $5 \times 10^{-7}$ and $10^{-6}$. -/
theorem fibLikeWordYDensityA_eleven_truncation :
    fibLikeWordYDensityA 11 = 144 / 233 ∧
      1 / 2000000 < |fibLikeWordYDensityA 11 - tab1PrintedYA[8]| ∧
      |fibLikeWordYDensityA 11 - tab1PrintedYA[8]| < 1 / 1000000 := by
  rw [fibLikeWordYDensityA_def, count_a_fibLikeWordY, length_fibLikeWordY]
  norm_num [fib_small, tab1PrintedYA]

end Papers.arxiv_2601_06150
