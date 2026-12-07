module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Tavakoli, Thinh Nguyen, Bella Bose,
   "Combinatorial Capacity Bounds for the $q$-ary Deletion Channel", arXiv:2607.19559 (v2),
   https://arxiv.org/abs/2607.19559v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19559.CapacitySandwich

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FinCases
import all PaperLib.InformationTheory.ChannelCapacity.DeletionChannel.Capacity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Entropy Correction $\Phi$ and Exact Uniform-Input Rate (`arXiv:2607.19559v2`)

This module formalizes the first half of Section 4 (`\label{sec:tighter}`, *Main Results 2:
Tightening via the Entropy Correction $\Phi$*) of Hassan Tavakoli, Thinh Nguyen, and Bella Bose,
*"Combinatorial Capacity Bounds for the $q$-ary Deletion Channel"* (`arXiv:2607.19559v2`), under
standard Lean axioms on top of `Papers.arxiv_2607_19559.CapacitySandwich`:

1. **Entropy correction quantities**: defines the per-input correction $\phi_{k,n}(x)$
   (`perInputCorrection`), total logarithmic concentration sum $S_{k,n}$ (`sumEntropyLog`),
   average correction $\Phi_{k,n}$ (`avgCorrection`), and weighted correction $\Delta_n(d)$
   (`deltaCorrection`), together with nonnegativity, boundary vanishing at $k = 0$ and $k = n$,
   zero characterization, and $\Phi_{1,2} = 1 / q$.
2. **Binary $n = 2$ correction example**: evaluates $\phi_{1,2}(x)$ on $\{00, 01, 10, 11\}$,
   $\Phi_{1,2} = 1/2$, and $\Delta_2(d) = d(1 - d) > 0$ for $d \in (0, 1)$ (`example_phi_n2q2`).
3. **Exact conditional entropy**: establishes the binomial identity
   $H_{\mathrm{Bin}}(n, 1 - d) + \sum_{k=0}^n w_k \log_2 \binom{n}{k} = n h_2(d)$
   (`binomialEntropyBase2_add_sum_logb_choose`), computes
   $H_2(Y \mid X = x) = n h_2(d) - \sum_{k=0}^n w_k \phi_{k,n}(x)$
   (`condEntropy_eq_binEntropy_sub_perInputCorrection`), and averages uniformly to obtain
   $H_2(Y \mid X) = n h_2(d) - \Delta_n(d)$ (`uniformInput_condEntropy_eq`), together with the
   $n = 2, q = 2$ equality verification (`binomialEntropyBase2_two`, `example_equality_n2q2`).
4. **Exact uniform rate and Diggavi–Grossglauser comparison**: defines `lbPlus`, proves the exact
   uniform-input mutual information rate (`exact_uniform_rate`) and finite-block lower bound
   (`exact_uniform_lower_bound`), expresses the difference against `lb2` (`uniform_rate_sub_lb2`),
   and proves strict dominance over `lb2` for small $d > 0$ (`uniform_rate_gt_lb2_small`).

## Main declarations

* `Papers.arxiv_2607_19559.perInputCorrection`,
  `Papers.arxiv_2607_19559.perInputCorrection_def`,
  `Papers.arxiv_2607_19559.perInputCorrection_nonneg`,
  `Papers.arxiv_2607_19559.perInputCorrection_eq_zero_iff`,
  `Papers.arxiv_2607_19559.perInputCorrection_zero_left`,
  `Papers.arxiv_2607_19559.perInputCorrection_self`,
  `Papers.arxiv_2607_19559.sumEntropyLog`,
  `Papers.arxiv_2607_19559.sumEntropyLog_def`,
  `Papers.arxiv_2607_19559.sumEntropyLog_nonneg`,
  `Papers.arxiv_2607_19559.avgCorrection`,
  `Papers.arxiv_2607_19559.avgCorrection_def`,
  `Papers.arxiv_2607_19559.avgCorrection_nonneg`,
  `Papers.arxiv_2607_19559.avgCorrection_eq_average_perInputCorrection`,
  `Papers.arxiv_2607_19559.avgCorrection_zero_left`,
  `Papers.arxiv_2607_19559.avgCorrection_self`,
  `Papers.arxiv_2607_19559.avgCorrection_one_two`,
  `Papers.arxiv_2607_19559.deltaCorrection`,
  `Papers.arxiv_2607_19559.deltaCorrection_def`,
  `Papers.arxiv_2607_19559.deltaCorrection_nonneg`,
  `Papers.arxiv_2607_19559.deltaCorrection_eq_sum_range`,
  `Papers.arxiv_2607_19559.deltaCorrection_eq_average_sum_perInput`:
  entropy correction definitions and basic identities.
* `Papers.arxiv_2607_19559.example_phi_n2q2`,
  `Papers.arxiv_2607_19559.binomialEntropyBase2_two`,
  `Papers.arxiv_2607_19559.example_equality_n2q2`:
  exact binary $n = 2$ correction and conditional entropy calculations.
* `Papers.arxiv_2607_19559.binomialEntropyBase2_add_sum_logb_choose`,
  `Papers.arxiv_2607_19559.condEntropy_eq_binEntropy_sub_perInputCorrection`,
  `Papers.arxiv_2607_19559.uniformInput_condEntropy_eq`:
  exact conditional entropy formulas.
* `Papers.arxiv_2607_19559.lbPlus`,
  `Papers.arxiv_2607_19559.lbPlus_def`,
  `Papers.arxiv_2607_19559.exact_uniform_rate`,
  `Papers.arxiv_2607_19559.exact_uniform_lower_bound`,
  `Papers.arxiv_2607_19559.uniform_rate_sub_lb2`,
  `Papers.arxiv_2607_19559.uniform_rate_gt_lb2_small`:
  exact uniform-input rate, lower bound, and small-$d$ comparison with `lb2`.

## Source correspondence

Corresponds to Section 4 of
`CameraReadyDC.tex` (`arXiv:2607.19559v2`):

* `\label{def:Phi}`: `perInputCorrection`, `sumEntropyLog`, `avgCorrection`, `deltaCorrection` and
  their basic properties.
* `\label{ex:phi}`: `example_phi_n2q2`.
* `\label{thm:tighter_HYX}`: `binomialEntropyBase2_add_sum_logb_choose`,
  `condEntropy_eq_binEntropy_sub_perInputCorrection`, `uniformInput_condEntropy_eq`.
* `\label{ex:equality}`: `binomialEntropyBase2_two`, `example_equality_n2q2`.
* `\label{thm:exact_uniform_rate}`: `lbPlus`, `exact_uniform_rate`.
* `\label{cor:exact_uniform_lb}`: `exact_uniform_lower_bound`.
* `\label{rem:B2_compare}`: `uniform_rate_sub_lb2`, `uniform_rate_gt_lb2_small`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory PaperLib.InformationTheory

namespace Papers.arxiv_2607_19559

/-! ### 1. Entropy correction definitions and basic properties -/

section Definitions

private lemma nat_mul_logb_two_nonneg (c : ℕ) :
    0 ≤ (c : ℝ) * Real.logb 2 (c : ℝ) := by
  cases c with
  | zero => simp
  | succ m =>
    have hge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    exact mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) hge1)

private lemma nat_mul_logb_two_eq_zero_iff (c : ℕ) :
    (c : ℝ) * Real.logb 2 (c : ℝ) = 0 ↔ c ≤ 1 := by
  rcases Nat.lt_trichotomy c 1 with hc0 | rfl | hc2
  · have hc : c = 0 := by omega
    subst hc
    simp
  · simp
  · have hpos_c : (0 : ℝ) < c := by positivity
    have hge2 : (2 : ℝ) ≤ c := by exact_mod_cast hc2
    have hlog_ge : (1 : ℝ) ≤ Real.logb 2 (c : ℝ) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hge2
    have hne : (c : ℝ) * Real.logb 2 (c : ℝ) ≠ 0 := (mul_pos hpos_c (by linarith)).ne'
    exact iff_of_false hne (by omega)

private lemma deletionPatternCount_two_one_singleton {q : ℕ} (a b c : Fin q) :
    deletionPatternCount (Fin.cons a (Fin.cons b Fin.elim0)) [c] =
      (if b = c then 1 else 0) + (if a = c then 1 else 0) := by
  rw [patternCount_recursion_list, patternCount_recursion_list,
    deletionPatternCount_eq_zero_of_lt Fin.elim0 (by simp), patternCount_nil,
    patternCount_nil, zero_add]

private lemma list_ofFn_fin_one {α : Type*} (y : Fin 1 → α) :
    List.ofFn y = [y 0] := by
  simp [List.ofFn_succ]

/-- Per-input entropy correction $\phi_{k,n}(x) = \binom{n}{k}^{-1} \sum_{y \in \Sigma_q^k}
N_n(x, y) \log_2 N_n(x, y)$ quantifying deletion-pattern concentration for `x : Fin n → Fin q`.
-/
def perInputCorrection (q n k : ℕ) (x : Fin n → Fin q) : ℝ :=
  (∑ y : Fin k → Fin q,
    (deletionPatternCount x (List.ofFn y) : ℝ) *
      Real.logb 2 (deletionPatternCount x (List.ofFn y))) / (n.choose k : ℝ)

/-- Definitional unfolding of `perInputCorrection`. -/
theorem perInputCorrection_def (q n k : ℕ) (x : Fin n → Fin q) :
    perInputCorrection q n k x =
      (∑ y : Fin k → Fin q,
        (deletionPatternCount x (List.ofFn y) : ℝ) *
          Real.logb 2 (deletionPatternCount x (List.ofFn y))) / (n.choose k : ℝ) :=
  rfl

/-- `perInputCorrection q n k x` is always nonnegative. -/
theorem perInputCorrection_nonneg (q n k : ℕ) (x : Fin n → Fin q) :
    0 ≤ perInputCorrection q n k x := by
  rw [perInputCorrection_def]
  exact div_nonneg (Finset.sum_nonneg fun y _ ↦ nat_mul_logb_two_nonneg _) (Nat.cast_nonneg _)

/-- For `k ≤ n`, `perInputCorrection q n k x = 0` iff every length-`k` output has pattern count
at most `1`. -/
theorem perInputCorrection_eq_zero_iff {q n k : ℕ} (hk : k ≤ n) (x : Fin n → Fin q) :
    perInputCorrection q n k x = 0 ↔
      ∀ y : Fin k → Fin q, deletionPatternCount x (List.ofFn y) ≤ 1 := by
  have hpos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  rw [perInputCorrection_def, div_eq_zero_iff, or_iff_left hpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ nat_mul_logb_two_nonneg _]
  refine ⟨fun h y ↦ (nat_mul_logb_two_eq_zero_iff _).mp (h y (Finset.mem_univ y)),
    fun h y _ ↦ (nat_mul_logb_two_eq_zero_iff _).mpr (h y)⟩

/-- At `k = 0`, `perInputCorrection q n 0 x = 0`. -/
@[simp]
theorem perInputCorrection_zero_left (q n : ℕ) (x : Fin n → Fin q) :
    perInputCorrection q n 0 x = 0 := by
  rw [perInputCorrection_eq_zero_iff (Nat.zero_le n)]
  intro y
  have hnil : List.ofFn y = [] := List.length_eq_zero_iff.mp (by simp)
  rw [hnil, patternCount_nil]

/-- At `k = n`, `perInputCorrection q n n x = 0`. -/
@[simp]
theorem perInputCorrection_self (q n : ℕ) (x : Fin n → Fin q) :
    perInputCorrection q n n x = 0 := by
  rw [perInputCorrection_eq_zero_iff le_rfl]
  intro y
  by_cases hyx : y = x
  · subst hyx
    rw [patternCount_self]
  · rw [patternCount_ofFn_ne hyx]
    exact Nat.zero_le 1

/-- Total logarithmic pattern-count concentration sum
$S_{k,n} = \sum_{x \in \Sigma_q^n} \sum_{y \in \Sigma_q^k} N_n(x, y) \log_2 N_n(x, y)$. -/
def sumEntropyLog (q n k : ℕ) : ℝ :=
  ∑ x : Fin n → Fin q, ∑ y : Fin k → Fin q,
    (deletionPatternCount x (List.ofFn y) : ℝ) *
      Real.logb 2 (deletionPatternCount x (List.ofFn y))

/-- Definitional unfolding of `sumEntropyLog`. -/
theorem sumEntropyLog_def (q n k : ℕ) :
    sumEntropyLog q n k =
      ∑ x : Fin n → Fin q, ∑ y : Fin k → Fin q,
        (deletionPatternCount x (List.ofFn y) : ℝ) *
          Real.logb 2 (deletionPatternCount x (List.ofFn y)) :=
  rfl

/-- `sumEntropyLog q n k` is always nonnegative. -/
theorem sumEntropyLog_nonneg (q n k : ℕ) : 0 ≤ sumEntropyLog q n k :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ nat_mul_logb_two_nonneg _

/-- Average entropy correction $\Phi_{k,n} = (q^n \binom{n}{k})^{-1} S_{k,n}$. -/
def avgCorrection (q n k : ℕ) : ℝ :=
  sumEntropyLog q n k / ((q : ℝ) ^ n * (n.choose k : ℝ))

/-- Definitional unfolding of `avgCorrection`. -/
theorem avgCorrection_def (q n k : ℕ) :
    avgCorrection q n k = sumEntropyLog q n k / ((q : ℝ) ^ n * (n.choose k : ℝ)) :=
  rfl

/-- `avgCorrection q n k` is always nonnegative. -/
theorem avgCorrection_nonneg (q n k : ℕ) : 0 ≤ avgCorrection q n k :=
  div_nonneg (sumEntropyLog_nonneg q n k)
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))

/-- `avgCorrection q n k` is the uniform average of `perInputCorrection q n k x` over
`x : Fin n → Fin q`. -/
theorem avgCorrection_eq_average_perInputCorrection (q n k : ℕ) :
    avgCorrection q n k =
      ((q : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Fin q, perInputCorrection q n k x := by
  rw [avgCorrection_def, sumEntropyLog_def]
  simp_rw [perInputCorrection_def]
  rw [← Finset.sum_div, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
  ring

/-- At `k = 0`, `avgCorrection q n 0 = 0`. -/
@[simp]
theorem avgCorrection_zero_left (q n : ℕ) : avgCorrection q n 0 = 0 := by
  simp [avgCorrection_eq_average_perInputCorrection]

/-- At `k = n`, `avgCorrection q n n = 0`. -/
@[simp]
theorem avgCorrection_self (q n : ℕ) : avgCorrection q n n = 0 := by
  simp [avgCorrection_eq_average_perInputCorrection]

private lemma sumEntropyLog_one_two (q : ℕ) :
    sumEntropyLog q 2 1 = 2 * (q : ℝ) := by
  let e2 : (Fin q × Fin q) ≃ (Fin 2 → Fin q) :=
    { toFun := fun p ↦ Fin.cons p.1 (Fin.cons p.2 Fin.elim0)
      invFun := fun x ↦ (x 0, x 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun x ↦ by
        ext i
        fin_cases i <;> rfl }
  let e1 : Fin q ≃ (Fin 1 → Fin q) :=
    { toFun := fun c ↦ Fin.cons c Fin.elim0
      invFun := fun y ↦ y 0
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by
        ext i
        fin_cases i
        rfl }
  rw [sumEntropyLog_def, ← e2.sum_comp, Fintype.sum_prod_type]
  have hinner : ∀ a b : Fin q,
      (∑ y : Fin 1 → Fin q,
        (deletionPatternCount (e2 (a, b)) (List.ofFn y) : ℝ) *
          Real.logb 2 (deletionPatternCount (e2 (a, b)) (List.ofFn y))) =
        if a = b then 2 else 0 := fun a b ↦ by
    rw [← e1.sum_comp]
    have hterm : ∀ c : Fin q,
        (deletionPatternCount (e2 (a, b)) (List.ofFn (e1 c)) : ℝ) *
          Real.logb 2 (deletionPatternCount (e2 (a, b)) (List.ofFn (e1 c))) =
          if c = a ∧ a = b then 2 else 0 := fun c ↦ by
      rw [show List.ofFn (e1 c) = [c] by rw [list_ofFn_fin_one]; rfl]
      change (deletionPatternCount (Fin.cons a (Fin.cons b Fin.elim0)) [c] : ℝ) *
          Real.logb 2 (deletionPatternCount (Fin.cons a (Fin.cons b Fin.elim0)) [c]) = _
      rw [deletionPatternCount_two_one_singleton]
      by_cases hab : a = b
      · subst hab
        by_cases hca : c = a
        · subst hca; simp
        · simp [hca, Ne.symm hca]
      · by_cases hca : c = a
        · subst hca; simp [hab, Ne.symm hab]
        · by_cases hcb : c = b
          · subst hcb; simp [hab, hca]
          · simp [hca, Ne.symm hca, Ne.symm hcb]
    simp_rw [hterm]
    by_cases hab : a = b <;> simp [hab]
  have hrow : ∀ a : Fin q,
      (∑ b : Fin q, ∑ y : Fin 1 → Fin q,
        (deletionPatternCount (e2 (a, b)) (List.ofFn y) : ℝ) *
          Real.logb 2 (deletionPatternCount (e2 (a, b)) (List.ofFn y))) = 2 := fun a ↦ by
    simp_rw [hinner]; simp
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- For every `1 ≤ q`, `avgCorrection q 2 1 = 1 / q`. -/
theorem avgCorrection_one_two {q : ℕ} (hq : 1 ≤ q) :
    avgCorrection q 2 1 = 1 / (q : ℝ) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [avgCorrection_def, sumEntropyLog_one_two]
  norm_num [Nat.choose]
  field_simp [hq_pos.ne']

/-- Binomial-weighted total entropy correction
$\Delta_n(d) = \sum_{k = 1}^{n - 1} w_k \Phi_{k,n}$. -/
def deltaCorrection (q n : ℕ) (d : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ico 1 n, binWeight n k d * avgCorrection q n k

/-- Definitional unfolding of `deltaCorrection`. -/
theorem deltaCorrection_def (q n : ℕ) (d : ℝ) :
    deltaCorrection q n d = ∑ k ∈ Finset.Ico 1 n, binWeight n k d * avgCorrection q n k :=
  rfl

/-- `deltaCorrection q n d` is nonnegative for `0 ≤ d ≤ 1`. -/
theorem deltaCorrection_nonneg (q n : ℕ) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    0 ≤ deltaCorrection q n d :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (binWeight_nonneg hd0 hd1) (avgCorrection_nonneg _ _ _)

/-- For `0 < n`, `deltaCorrection q n d` equals the full range sum
$\sum_{k = 0}^n w_k \Phi_{k,n}$ because $\Phi_{0,n} = \Phi_{n,n} = 0$. -/
theorem deltaCorrection_eq_sum_range (q : ℕ) {n : ℕ} (hn : 0 < n) (d : ℝ) :
    deltaCorrection q n d =
      ∑ k ∈ Finset.range (n + 1), binWeight n k d * avgCorrection q n k := by
  rw [deltaCorrection_def, Finset.sum_range_succ, avgCorrection_self, mul_zero, add_zero,
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn, avgCorrection_zero_left,
    mul_zero, zero_add]

/-- Uniform-average per-input expansion of `deltaCorrection`:
`deltaCorrection q n d = ((q : ℝ) ^ n)⁻¹ * ∑ x, ∑ k ∈ Finset.range (n + 1), w_k * ϕ_{k,n}(x)`.
-/
theorem deltaCorrection_eq_average_sum_perInput (q n : ℕ) (d : ℝ) :
    deltaCorrection q n d =
      ((q : ℝ) ^ n)⁻¹ *
        ∑ x : Fin n → Fin q,
          ∑ k ∈ Finset.range (n + 1), binWeight n k d * perInputCorrection q n k x := by
  rw [Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((q : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Fin q, binWeight n k d * perInputCorrection q n k x =
        binWeight n k d * avgCorrection q n k := fun k _ ↦ by
    rw [← Finset.mul_sum, mul_left_comm, ← avgCorrection_eq_average_perInputCorrection]
  rw [Finset.sum_congr rfl hterm]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [deltaCorrection_def]
  · rw [deltaCorrection_eq_sum_range q hn d]

end Definitions

/-! ### 2. Binary $n = 2$ correction example -/

section ExamplePhi

/-- Exact evaluation of the entropy correction for `n = 2`, `q = 2`, `k = 1`:
$\phi_{1,2}(00) = 1$, $\phi_{1,2}(01) = \phi_{1,2}(10) = 0$, $\phi_{1,2}(11) = 1$,
$\Phi_{1,2} = 1/2$, $\Delta_2(d) = d(1 - d)$, and $0 < \Delta_2(d)$ for $d \in (0, 1)$. -/
theorem example_phi_n2q2 :
    let x00 : Fin 2 → Fin 2 := Fin.cons 0 (Fin.cons 0 Fin.elim0)
    let x01 : Fin 2 → Fin 2 := Fin.cons 0 (Fin.cons 1 Fin.elim0)
    let x10 : Fin 2 → Fin 2 := Fin.cons 1 (Fin.cons 0 Fin.elim0)
    let x11 : Fin 2 → Fin 2 := Fin.cons 1 (Fin.cons 1 Fin.elim0)
    perInputCorrection 2 2 1 x00 = 1 ∧
      perInputCorrection 2 2 1 x01 = 0 ∧
      perInputCorrection 2 2 1 x10 = 0 ∧
      perInputCorrection 2 2 1 x11 = 1 ∧
      avgCorrection 2 2 1 = 1 / 2 ∧
      (∀ d : ℝ, deltaCorrection 2 2 d = d * (1 - d)) ∧
      (∀ d : ℝ, 0 < d → d < 1 → 0 < deltaCorrection 2 2 d) := by
  dsimp only
  let e1 : Fin 2 ≃ (Fin 1 → Fin 2) :=
    { toFun := fun c ↦ Fin.cons c Fin.elim0
      invFun := fun y ↦ y 0
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by ext i; fin_cases i; rfl }
  have hpt : ∀ a b : Fin 2,
      perInputCorrection 2 2 1 (Fin.cons a (Fin.cons b Fin.elim0)) =
        if a = b then 1 else 0 := fun a b ↦ by
    rw [perInputCorrection_def, ← e1.sum_comp]
    have hof : ∀ c : Fin 2, List.ofFn (e1 c) = [c] := fun c ↦ by
      rw [list_ofFn_fin_one]; rfl
    simp_rw [hof, deletionPatternCount_two_one_singleton, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp
  have havg : avgCorrection 2 2 1 = 1 / 2 := by
    simpa using avgCorrection_one_two (q := 2) (by decide)
  have hdelta : ∀ d : ℝ, deltaCorrection 2 2 d = d * (1 - d) := fun d ↦ by
    rw [deltaCorrection_def, show (Finset.Ico 1 2 : Finset ℕ) = {1} by decide,
      Finset.sum_singleton, binWeight_def, havg]
    norm_num [Nat.choose]; ring
  refine ⟨by simpa using hpt 0 0, by simpa using hpt 0 1, by simpa using hpt 1 0,
    by simpa using hpt 1 1, havg, hdelta, fun d hd0 hd1 ↦ ?_⟩
  rw [hdelta]
  exact mul_pos hd0 (sub_pos.mpr hd1)

end ExamplePhi

/-! ### 3. Exact conditional entropy and $n = 2, q = 2$ equality -/

section ConditionalEntropy

private lemma binomialEntropyBase2_eq_sum_binWeight_logb (n : ℕ) (d : ℝ) :
    binomialEntropyBase2 n (1 - d) =
      -∑ k ∈ Finset.range (n + 1), binWeight n k d * Real.logb 2 (binWeight n k d) := by
  rw [binomialEntropyBase2_eq_sum_logb]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heq : (n.choose k : ℝ) * (1 - d) ^ k * (1 - (1 - d)) ^ (n - k) = binWeight n k d := by
    rw [binWeight_def]
    ring
  rw [heq]

private lemma binomialEntropyBase2_add_sum_logb_choose_open (n : ℕ) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) :
    binomialEntropyBase2 n (1 - d) +
        ∑ k ∈ Finset.range (n + 1), binWeight n k d * Real.logb 2 (n.choose k) =
      (n : ℝ) * binEntropyBase2 d := by
  have h1d : 0 < 1 - d := sub_pos.mpr hd1
  have hterm : ∀ k ∈ Finset.range (n + 1),
      binWeight n k d * Real.logb 2 (binWeight n k d) =
        binWeight n k d * Real.logb 2 (n.choose k) +
          ((n : ℝ) - k) * binWeight n k d * Real.logb 2 d +
          (k : ℝ) * binWeight n k d * Real.logb 2 (1 - d) := fun k hk ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
    have hd_pow : d ^ (n - k) ≠ 0 := pow_ne_zero _ hd0.ne'
    have h1d_pow : (1 - d) ^ k ≠ 0 := pow_ne_zero _ h1d.ne'
    have hmul_pos : d ^ (n - k) * (1 - d) ^ k ≠ 0 := mul_ne_zero hd_pow h1d_pow
    rw [binWeight_def, mul_assoc (n.choose k : ℝ),
      Real.logb_mul hch_pos.ne' hmul_pos, Real.logb_mul hd_pow h1d_pow,
      Real.logb_pow, Real.logb_pow, Nat.cast_sub hkn]
    ring
  rw [binomialEntropyBase2_eq_sum_binWeight_logb, Finset.sum_congr rfl hterm]
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_sub_mul_binWeight_eq,
    sum_mul_binWeight_eq]
  rw [binEntropyBase2_eq_logb]
  ring

/-- Binomial-entropy identity: for `0 ≤ d ≤ 1`,
$H_{\mathrm{Bin}}(n, 1 - d) + \sum_{k=0}^n w_k \log_2 \binom{n}{k} = n h_2(d)$. -/
theorem binomialEntropyBase2_add_sum_logb_choose (n : ℕ) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    binomialEntropyBase2 n (1 - d) +
        ∑ k ∈ Finset.range (n + 1), binWeight n k d * Real.logb 2 (n.choose k) =
      (n : ℝ) * binEntropyBase2 d := by
  rcases eq_or_lt_of_le hd0 with rfl | hd0_pos
  · rw [sub_zero, binomialEntropyBase2_one_right, zero_add, binEntropyBase2_zero, mul_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hkn_eq : k = n
    · subst hkn_eq
      simp
    · have hlt : 0 < n - k := by omega
      simp [binWeight_def, zero_pow hlt.ne']
  · rcases eq_or_lt_of_le hd1 with rfl | hd1_lt
    · rw [sub_self, binomialEntropyBase2_zero_right, zero_add, binEntropyBase2_one, mul_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      cases k with
      | zero => simp
      | succ j => simp [binWeight_def, zero_pow (Nat.succ_ne_zero j)]
    · exact binomialEntropyBase2_add_sum_logb_choose_open n hd0_pos hd1_lt

private lemma pmfEntropyBase_two_eq_neg_sum_mul_logb {X : Type*} [Fintype X] (p : PMF X) :
    pmfEntropyBase 2 p =
      -∑ y : X, (p y).toReal * Real.logb 2 (p y).toReal := by
  rw [pmfEntropyBase_def, Nat.cast_ofNat, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Real.negMulLog_def, Real.logb]
  ring

private lemma condEntropy_open (q n : ℕ) {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (x : Fin n → Fin q) :
    pmfEntropyBase 2 (wordDeletionChannel (Fin q) n d hd0.le hd1.le x) =
      (n : ℝ) * binEntropyBase2 d -
        ∑ k ∈ Finset.range (n + 1), binWeight n k d * perInputCorrection q n k x := by
  let W := wordDeletionChannel (Fin q) n d hd0.le hd1.le x
  rw [pmfEntropyBase_two_eq_neg_sum_mul_logb]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.range (n + 1)) (g := fun y : BoundedWord (Fin q) n ↦ y.val.length)
    (fun y _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le y.length_le))]
  have hfiber : ∀ k ∈ Finset.range (n + 1),
      (∑ y ∈ Finset.univ.filter (fun y : BoundedWord (Fin q) n ↦ y.val.length = k),
        (W y).toReal * Real.logb 2 (W y).toReal) =
        binWeight n k d * perInputCorrection q n k x +
          binWeight n k d * Real.logb 2 (binWeight n k d) -
          binWeight n k d * Real.logb 2 (n.choose k) := fun k hk ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsig_pos : 0 < sigmaWeight n k d := sigmaWeight_pos hd0 hd1
    have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
    have hsig_eq : sigmaWeight n k d = binWeight n k d / (n.choose k : ℝ) := by
      rw [binWeight_eq_choose_mul_sigmaWeight, mul_div_cancel_left₀ _ hch_pos.ne']
    have hfilt :
        (∑ y ∈ Finset.univ.filter (fun y : BoundedWord (Fin q) n ↦ y.val.length = k),
          (W y).toReal * Real.logb 2 (W y).toReal) =
          ∑ y : Fin k → Fin q,
            (W (boundedWordOfFn hkn y)).toReal *
              Real.logb 2 (W (boundedWordOfFn hkn y)).toReal := by
      rw [← Finset.sum_coe_sort
        (Finset.univ.filter fun y : BoundedWord (Fin q) n ↦ y.val.length = k)]
      have hsub :
          (∑ y : {y : BoundedWord (Fin q) n //
              y ∈ Finset.univ.filter fun y : BoundedWord (Fin q) n ↦ y.val.length = k},
            (W y.1).toReal * Real.logb 2 (W y.1).toReal) =
            ∑ y : {y : BoundedWord (Fin q) n // y.val.length = k},
              (W y.1).toReal * Real.logb 2 (W y.1).toReal :=
        Fintype.sum_equiv (Equiv.subtypeEquivRight fun y ↦ by simp) _ _ fun _ ↦ rfl
      rw [hsub]
      refine Fintype.sum_equiv (BoundedWord.ofLengthEquiv hkn) _ _ fun y ↦ ?_
      have hval : boundedWordOfFn hkn (BoundedWord.ofLengthEquiv hkn y) = y.1 := by
        ext1
        rw [val_boundedWordOfFn]
        refine List.ext_getElem (by simp [y.2]) fun i _ _ ↦ ?_
        simp
      rw [hval]
    rw [hfilt]
    have hterm : ∀ y : Fin k → Fin q,
        (W (boundedWordOfFn hkn y)).toReal * Real.logb 2 (W (boundedWordOfFn hkn y)).toReal =
          sigmaWeight n k d *
            ((deletionPatternCount x (List.ofFn y) : ℝ) *
              Real.logb 2 (deletionPatternCount x (List.ofFn y))) +
            (deletionPatternCount x (List.ofFn y) : ℝ) * sigmaWeight n k d *
              (Real.logb 2 (binWeight n k d) - Real.logb 2 (n.choose k)) := fun y ↦ by
      rw [show W (boundedWordOfFn hkn y) =
        wordDeletionChannel (Fin q) n d hd0.le hd1.le x (boundedWordOfFn hkn y) from rfl,
        patternCount_factorization_ofFn]
      by_cases hN : deletionPatternCount x (List.ofFn y) = 0
      · simp [hN]
      · have hN_pos : (0 : ℝ) < deletionPatternCount x (List.ofFn y) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
        have hw_pos : 0 < binWeight n k d := binWeight_pos hkn hd0 hd1
        rw [Real.logb_mul hN_pos.ne' hsig_pos.ne', hsig_eq,
          Real.logb_div hw_pos.ne' hch_pos.ne', ← hsig_eq]
        ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hrow : (∑ y : Fin k → Fin q, (deletionPatternCount x (List.ofFn y) : ℝ)) =
        (n.choose k : ℝ) := by
      exact_mod_cast rowSum_identity hkn x
    rw [hrow, perInputCorrection_def, hsig_eq]
    field_simp [hch_pos.ne']
    ring
  rw [Finset.sum_congr rfl hfiber]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hid := binomialEntropyBase2_add_sum_logb_choose n hd0.le hd1.le
  rw [binomialEntropyBase2_eq_sum_binWeight_logb] at hid
  linarith

/-- Exact conditional output entropy given a fixed input `x : Fin n → Fin q`:
$H_2(Y \mid X = x) = n h_2(d) - \sum_{k=0}^n w_k \phi_{k,n}(x)$. -/
theorem condEntropy_eq_binEntropy_sub_perInputCorrection (q n : ℕ) {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (x : Fin n → Fin q) :
    pmfEntropyBase 2 (wordDeletionChannel (Fin q) n d hd0 hd1 x) =
      (n : ℝ) * binEntropyBase2 d -
        ∑ k ∈ Finset.range (n + 1), binWeight n k d * perInputCorrection q n k x := by
  rcases eq_or_lt_of_le hd0 with rfl | hd0_pos
  · have hrhs :
        (n : ℝ) * binEntropyBase2 0 -
            ∑ k ∈ Finset.range (n + 1), binWeight n k 0 * perInputCorrection q n k x = 0 := by
      rw [binEntropyBase2_zero, mul_zero, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hkn_eq : k = n
      · subst hkn_eq; simp
      · simp [binWeight_def, zero_pow (by omega : n - k ≠ 0)]
    rw [hrhs, pmfEntropyBase_two_eq_neg_sum_mul_logb, neg_eq_zero]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [patternCount_factorization_pow]
    by_cases hyn : y.val.length = n
    · rw [patternCount_length_eq x hyn]; split_ifs <;> simp [hyn]
    · have hle := y.length_le; simp [zero_pow (by omega : n - y.val.length ≠ 0)]
  · rcases eq_or_lt_of_le hd1 with rfl | hd1_lt
    · have hrhs :
          (n : ℝ) * binEntropyBase2 1 -
              ∑ k ∈ Finset.range (n + 1), binWeight n k 1 * perInputCorrection q n k x = 0 := by
        rw [binEntropyBase2_one, mul_zero, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        cases k with
        | zero => simp
        | succ j => simp [binWeight_def, zero_pow (Nat.succ_ne_zero j)]
      rw [hrhs, pmfEntropyBase_two_eq_neg_sum_mul_logb, neg_eq_zero]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      rw [patternCount_factorization_pow]
      cases hy : y.val.length with
      | zero => simp [List.length_eq_zero_iff.mp hy]
      | succ j => simp [zero_pow (Nat.succ_ne_zero j)]
    · exact condEntropy_open q n hd0_pos hd1_lt x

/-- Exact conditional output entropy under uniform input on `Fin n → Fin q`:
$\sum_{x \in \Sigma_q^n} q^{-n} H_2(Y \mid X = x) = n h_2(d) - \Delta_n(d)$. -/
theorem uniformInput_condEntropy_eq (q n : ℕ) [NeZero q] (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    ∑ x : Fin n → Fin q,
        (PMF.uniformFintype (Fin n → Fin q) x).toReal *
          pmfEntropyBase 2 (wordDeletionChannel (Fin q) n d hd0 hd1 x) =
      (n : ℝ) * binEntropyBase2 d - deltaCorrection q n d := by
  have hu : ∀ x : Fin n → Fin q,
      (PMF.uniformFintype (Fin n → Fin q) x).toReal = ((q : ℝ) ^ n)⁻¹ := fun x ↦ by
    rw [PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow]
  have hsum_u : ∑ x : Fin n → Fin q, (PMF.uniformFintype (Fin n → Fin q) x).toReal = 1 :=
    (PMF.uniformFintype (Fin n → Fin q)).sum_toReal_eq_one
  simp_rw [condEntropy_eq_binEntropy_sub_perInputCorrection, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hsum_u, one_mul, hu, ← Finset.mul_sum,
    ← deltaCorrection_eq_average_sum_perInput]

end ConditionalEntropy

/-! ### 4. Binary $n = 2$ equality example -/

section ExampleEquality

/-- Exact formula for `binomialEntropyBase2 2 d` for `0 ≤ d ≤ 1`:
$H_{\mathrm{Bin}}(2, d) = 2 h_2(d) - 2 d(1 - d)$. -/
theorem binomialEntropyBase2_two {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    binomialEntropyBase2 2 d = 2 * binEntropyBase2 d - 2 * d * (1 - d) := by
  rw [← binomialEntropyBase2_one_sub 2 d]
  have hid := binomialEntropyBase2_add_sum_logb_choose 2 hd0 hd1
  have hsum :
      (∑ k ∈ Finset.range (2 + 1), binWeight 2 k d * Real.logb 2 (Nat.choose 2 k)) =
        2 * d * (1 - d) := by
    have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      binWeight_def]
    norm_num [Nat.choose, hlog2]
  rw [hsum] at hid
  norm_num at hid
  linarith

/-- Exact conditional entropy equality at `n = 2`, `q = 2` for every individual input word and
under uniform input. -/
theorem example_equality_n2q2 {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    (∀ x : Fin 2 → Fin 2,
      pmfEntropyBase 2 (wordDeletionChannel (Fin 2) 2 d hd0 hd1 x) =
        binomialEntropyBase2 2 d + 2 * d * (1 - d) * (1 - perInputCorrection 2 2 1 x)) ∧
      let u := PMF.uniformFintype (Fin 2 → Fin 2)
      (∑ x : Fin 2 → Fin 2,
          (u x).toReal * pmfEntropyBase 2 (wordDeletionChannel (Fin 2) 2 d hd0 hd1 x) =
          binomialEntropyBase2 2 d + d * (1 - d) ∧
        ∑ x : Fin 2 → Fin 2,
          (u x).toReal * pmfEntropyBase 2 (wordDeletionChannel (Fin 2) 2 d hd0 hd1 x) =
          2 * binEntropyBase2 d - deltaCorrection 2 2 d) := by
  have hbin := binomialEntropyBase2_two hd0 hd1
  have hrow : ∀ x : Fin 2 → Fin 2,
      pmfEntropyBase 2 (wordDeletionChannel (Fin 2) 2 d hd0 hd1 x) =
        binomialEntropyBase2 2 d + 2 * d * (1 - d) * (1 - perInputCorrection 2 2 1 x) :=
    fun x ↦ by
      rw [condEntropy_eq_binEntropy_sub_perInputCorrection]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        perInputCorrection_zero_left, perInputCorrection_self, mul_zero, add_zero, zero_add]
      rw [binWeight_def, hbin]
      norm_num [Nat.choose]
      ring
  refine ⟨hrow, ?_⟩
  dsimp only
  have hunif := uniformInput_condEntropy_eq 2 2 d hd0 hd1
  have hdelta := example_phi_n2q2.2.2.2.2.2.1 d
  refine ⟨?_, by simpa using hunif⟩
  rw [hunif, hdelta, hbin]
  ring

end ExampleEquality

/-! ### 5. Exact uniform-input rate, lower bound, and Diggavi–Grossglauser comparison -/

section UniformRateAndComparisons

private lemma channelMutualInfo_eq_pmfEntropyBase_sub {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfo p W =
      pmfEntropyBase 2 (channelOutputPMF p W) -
        ∑ x : X, (p x).toReal * pmfEntropyBase 2 (W x) := by
  rw [channelMutualInfo_def, pmfEntropyBase_def, Nat.cast_ofNat, sub_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def, mul_div_assoc]

/-- Tightened uniform-input achievable-rate formula
$\mathrm{LB}^+(q, n, d) = (1 - d)\log_2 q + \frac{1}{n} H_{\mathrm{Bin}}(n, 1 - d) - h_2(d) +
\frac{\Delta_n(d)}{n}$. -/
def lbPlus (q n : ℕ) (d : ℝ) : ℝ :=
  (1 - d) * Real.logb 2 q + binomialEntropyBase2 n (1 - d) / (n : ℝ) -
    binEntropyBase2 d + deltaCorrection q n d / (n : ℝ)

/-- Definitional unfolding of `lbPlus`. -/
theorem lbPlus_def (q n : ℕ) (d : ℝ) :
    lbPlus q n d =
      (1 - d) * Real.logb 2 q + binomialEntropyBase2 n (1 - d) / (n : ℝ) -
        binEntropyBase2 d + deltaCorrection q n d / (n : ℝ) :=
  rfl

/-- Exact uniform-input mutual information rate per symbol: for `1 ≤ n` and `0 ≤ d ≤ 1`,
`channelMutualInfo (PMF.uniformFintype (Fin n → Fin q))`
`  (wordDeletionChannel ...) / n = lbPlus q n d`. -/
theorem exact_uniform_rate (q n : ℕ) [NeZero q] (hn : 1 ≤ n) (d : ℝ) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) :
    channelMutualInfo (PMF.uniformFintype (Fin n → Fin q))
        (wordDeletionChannel (Fin q) n d hd0 hd1) / (n : ℝ) =
      lbPlus q n d := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [channelMutualInfo_eq_pmfEntropyBase_sub, uniformInput_outputEntropy,
    uniformInput_condEntropy_eq, lbPlus_def]
  field_simp [hn_pos.ne']
  ring

/-- Exact uniform-input lower bound on finite-block per-symbol deletion capacity:
`lbPlus q n d ≤ deletionPerSymbolCapacity (Fin q) n d hd0 hd1` for `0 < q`, `1 ≤ n`, and
`0 ≤ d ≤ 1`. -/
theorem exact_uniform_lower_bound (q n : ℕ) (hq : 0 < q) (hn : 1 ≤ n) (d : ℝ) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) :
    lbPlus q n d ≤ deletionPerSymbolCapacity (Fin q) n d hd0 hd1 := by
  let _ : NeZero q := ⟨hq.ne'⟩
  rw [← exact_uniform_rate q n hn d hd0 hd1]
  exact div_le_div_of_nonneg_right
    (channelMutualInfo_le_infoCapacity (PMF.uniformFintype (Fin n → Fin q)) _)
    (Nat.cast_nonneg n)

/-- Excess of the uniform-input rate over the Diggavi–Grossglauser lower bound `lb2 q d` for
`2 ≤ q`, `1 ≤ n`, and `0 ≤ d ≤ 1`. -/
theorem uniform_rate_sub_lb2 (q n : ℕ) [NeZero q] (hq : 2 ≤ q) (hn : 1 ≤ n) (d : ℝ)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    channelMutualInfo (PMF.uniformFintype (Fin n → Fin q))
          (wordDeletionChannel (Fin q) n d hd0 hd1) / (n : ℝ) - lb2 q d =
      binomialEntropyBase2 n (1 - d) / (n : ℝ) + deltaCorrection q n d / (n : ℝ) -
        d * Real.logb 2 ((q : ℝ) / ((q : ℝ) - 1)) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hq1 : (q : ℝ) - 1 ≠ 0 := by
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  rw [exact_uniform_rate q n hn d hd0 hd1, lbPlus_def, lb2_def, Real.logb_div hq0 hq1]
  ring

private lemma binomialEntropyBase2_ge_term_one {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd0 : 0 < d)
    (hd1 : d < 1) :
    (n : ℝ) * d * (1 - d) ^ (n - 1) * (-Real.logb 2 ((n : ℝ) * d)) ≤
      binomialEntropyBase2 n (1 - d) := by
  rw [binomialEntropyBase2_one_sub, binomialEntropyBase2_def]
  let p : ℕ → ℝ := fun k ↦ (n.choose k : ℝ) * d ^ k * (1 - d) ^ (n - k)
  have hp_nn : ∀ k : ℕ, 0 ≤ p k := fun k ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hd0.le _))
      (pow_nonneg (sub_nonneg.mpr hd1.le) _)
  have hp_le1 : ∀ k ∈ Finset.range (n + 1), p k ≤ 1 := fun k hk ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show p k = (binomialPMF n d hd0.le hd1.le ⟨k, Nat.lt_succ_of_le hkn⟩).toReal by
      rw [toReal_binomialPMF_apply]]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have hterm_nn : ∀ k ∈ Finset.range (n + 1), 0 ≤ Real.negMulLog (p k) := fun k hk ↦
    Real.negMulLog_nonneg (hp_nn k) (hp_le1 k hk)
  have h1_mem : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hsingle : Real.negMulLog (p 1) ≤ ∑ k ∈ Finset.range (n + 1), Real.negMulLog (p k) :=
    Finset.single_le_sum hterm_nn h1_mem
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hdiv : Real.negMulLog (p 1) / Real.log 2 ≤
      (∑ k ∈ Finset.range (n + 1), Real.negMulLog (p k)) / Real.log 2 :=
    div_le_div_of_nonneg_right hsingle hlog2_pos.le
  have hp1_eq : p 1 = (n : ℝ) * d * (1 - d) ^ (n - 1) := by
    simp [p, Nat.choose_one_right]
  have hp1_pos : 0 < p 1 := by
    rw [hp1_eq]
    exact mul_pos (mul_pos (by exact_mod_cast (by omega : 0 < n)) hd0)
      (pow_pos (sub_pos.mpr hd1) _)
  have hp1_le : p 1 ≤ (n : ℝ) * d := by
    rw [hp1_eq]
    exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) hd0.le)
      (pow_le_one₀ (sub_nonneg.mpr hd1.le) (sub_le_self 1 hd0.le))
  have hlog_le : Real.logb 2 (p 1) ≤ Real.logb 2 ((n : ℝ) * d) :=
    Real.logb_le_logb_of_le (by norm_num) hp1_pos hp1_le
  have hneg : p 1 * (-Real.logb 2 ((n : ℝ) * d)) ≤ Real.negMulLog (p 1) / Real.log 2 := by
    have heq : Real.negMulLog (p 1) / Real.log 2 = p 1 * (-Real.logb 2 (p 1)) := by
      rw [Real.negMulLog_def]
      dsimp only
      rw [Real.logb]
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (neg_le_neg hlog_le) hp1_pos.le
  calc
    (n : ℝ) * d * (1 - d) ^ (n - 1) * (-Real.logb 2 ((n : ℝ) * d))
        = p 1 * (-Real.logb 2 ((n : ℝ) * d)) := by rw [hp1_eq]
    _ ≤ Real.negMulLog (p 1) / Real.log 2 := hneg
    _ ≤ (∑ k ∈ Finset.range (n + 1), Real.negMulLog (p k)) / Real.log 2 := hdiv

/-- For every fixed `q ≥ 2` and `n ≥ 2`, the uniform-input rate strictly exceeds `lb2 q d` for
all sufficiently small `d > 0`. -/
theorem uniform_rate_gt_lb2_small (q n : ℕ) [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ hδ1 : δ ≤ 1, ∀ (d : ℝ) (hd0 : 0 < d) (hd1 : d < δ),
      lb2 q d <
        channelMutualInfo (PMF.uniformFintype (Fin n → Fin q))
          (wordDeletionChannel (Fin q) n d hd0.le (hd1.le.trans hδ1)) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let c : ℝ := Real.logb 2 ((q : ℝ) / ((q : ℝ) - 1))
  let M : ℝ := (2 : ℝ) ^ (n - 1) * (max c 0 + 1)
  let δ : ℝ := min (1 / 2 : ℝ) (Real.exp (-M * Real.log 2) / (n : ℝ))
  have hδ_pos : 0 < δ :=
    lt_min (by norm_num) (div_pos (Real.exp_pos _) hn_pos)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  refine ⟨δ, hδ_pos, hδ1, fun d hd0 hd1 ↦ ?_⟩
  have hd_half : d < 1 / 2 := hd1.trans_le (min_le_left _ _)
  have hd_lt1 : d < 1 := hd1.trans_le hδ1
  have hd_exp : d < Real.exp (-M * Real.log 2) / (n : ℝ) :=
    hd1.trans_le (min_le_right _ _)
  have hnd_pos : 0 < (n : ℝ) * d := mul_pos hn_pos hd0
  have hnd_lt : (n : ℝ) * d < Real.exp (-M * Real.log 2) := by
    rwa [lt_div_iff₀ hn_pos, mul_comm] at hd_exp
  have hlog_nd : Real.log ((n : ℝ) * d) < -M * Real.log 2 := by
    have h := Real.log_lt_log hnd_pos hnd_lt
    rwa [Real.log_exp] at h
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogb_nd : M < -Real.logb 2 ((n : ℝ) * d) := by
    rw [Real.logb, lt_neg]
    exact (div_lt_iff₀ hlog2_pos).mpr (by linarith)
  have h1d_half : (1 / 2 : ℝ) ≤ 1 - d := by linarith
  have hpow_ge : (1 / 2 : ℝ) ^ (n - 1) ≤ (1 - d) ^ (n - 1) :=
    pow_le_pow_left₀ (by norm_num) h1d_half (n - 1)
  have hM_ge : (2 : ℝ) ^ (n - 1) * (c + 1) ≤ M := by
    dsimp [M]
    exact mul_le_mul_of_nonneg_left (by linarith [le_max_left c 0]) (by positivity)
  have hc_lt : c < (1 - d) ^ (n - 1) * (-Real.logb 2 ((n : ℝ) * d)) := by
    have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
    have hM_pos : 0 < M := by
      dsimp [M]
      have : 0 < max c 0 + 1 := by positivity
      positivity
    have hmul_lt : (1 / 2 : ℝ) ^ (n - 1) * M <
        (1 - d) ^ (n - 1) * (-Real.logb 2 ((n : ℝ) * d)) := by
      calc
        (1 / 2 : ℝ) ^ (n - 1) * M
            ≤ (1 - d) ^ (n - 1) * M := mul_le_mul_of_nonneg_right hpow_ge hM_pos.le
        _ < (1 - d) ^ (n - 1) * (-Real.logb 2 ((n : ℝ) * d)) :=
              mul_lt_mul_of_pos_left hlogb_nd (by positivity)
    have hinv_eq : (1 / 2 : ℝ) ^ (n - 1) * M = ((2 : ℝ) ^ (n - 1))⁻¹ * M := by
      rw [one_div, inv_pow]
    have h1 : c + 1 ≤ (1 / 2 : ℝ) ^ (n - 1) * M := by
      rw [hinv_eq]
      exact (le_inv_mul_iff₀ h2pow_pos).mpr hM_ge
    linarith
  have hbin_ge := binomialEntropyBase2_ge_term_one hn hd0 hd_lt1
  have hbin_div : d * (1 - d) ^ (n - 1) * (-Real.logb 2 ((n : ℝ) * d)) ≤
      binomialEntropyBase2 n (1 - d) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    linarith
  have hdelta_nn : 0 ≤ deltaCorrection q n d / (n : ℝ) :=
    div_nonneg (deltaCorrection_nonneg q n hd0.le hd_lt1.le) hn_pos.le
  have hsub := uniform_rate_sub_lb2 q n hq (by omega : 1 ≤ n) d hd0.le hd_lt1.le
  have hdiff_pos : 0 < d * (1 - d) ^ (n - 1) * (-Real.logb 2 ((n : ℝ) * d)) - d * c := by
    have heq :
        d * (1 - d) ^ (n - 1) * (-Real.logb 2 ((n : ℝ) * d)) - d * c =
          d * ((1 - d) ^ (n - 1) * (-Real.logb 2 ((n : ℝ) * d)) - c) := by ring
    rw [heq]
    exact mul_pos hd0 (sub_pos.mpr hc_lt)
  dsimp [c] at hdiff_pos
  linarith

end UniformRateAndComparisons

end Papers.arxiv_2607_19559

end
