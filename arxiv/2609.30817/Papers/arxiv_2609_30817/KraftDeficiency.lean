module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Chandelkar, Samrath Singh Chadha,
   "Quadratic bounds for uncompletable words and matrix mortality", arXiv:2609.30817 (v2),
   https://arxiv.org/abs/2609.30817. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30817.FlowerRenewal
public import Papers.arxiv_2609_30817.ExtractionDescent
import Papers.arxiv_2609_30817.KraftCompleteness

/-!
# Short-Horizon Renewal and Kraft Deficiency (`arXiv:2609.30817v2`)

Descends the literal flower automaton's short-horizon petal-deletion matrix identity to the suffix
automaton (`suffixAdjacency`), derives the finite integer Kraft balance from full weighted suffix
coefficients at horizon `2 * k - 1`, and proves completeness from full coefficients without
generating functions or spectral arguments.

## Main declarations

* `Papers.arxiv_2609_30817.KraftDeficiency.suffixAdjacency`,
  `Papers.arxiv_2609_30817.KraftDeficiency.suffixAdjacency_def`,
  `Papers.arxiv_2609_30817.KraftDeficiency.suffixAdjacency_apply`
* `Papers.arxiv_2609_30817.KraftDeficiency.adjacency_quotient`,
  `Papers.arxiv_2609_30817.KraftDeficiency.adjacency_pow_quotient`,
  `Papers.arxiv_2609_30817.KraftDeficiency.quotient_mul_apply`,
  `Papers.arxiv_2609_30817.KraftDeficiency.suffix_renewal_of_flower`,
  `Papers.arxiv_2609_30817.KraftDeficiency.suffix_renewal`
* `Papers.arxiv_2609_30817.KraftDeficiency.future_eq_mulVec_power`,
  `Papers.arxiv_2609_30817.KraftDeficiency.scalar_add_right`,
  `Papers.arxiv_2609_30817.KraftDeficiency.scalar_sum_mulVec`,
  `Papers.arxiv_2609_30817.KraftDeficiency.coefficient_renewal_of_matrix`
* `Papers.arxiv_2609_30817.KraftDeficiency.kraft_balance_of_full_coefficients`,
  `Papers.arxiv_2609_30817.KraftDeficiency.short_horizon_kraft_balance`,
  `Papers.arxiv_2609_30817.KraftDeficiency.complete_of_full_coefficients`

## Source correspondence

* `code-bounds-proof.tex` (,
  `\eqref{eq:deletion}`, `\eqref{eq:finite-recurrence}`, , and
  `\eqref{eq:kraft}` in Subsection ).
* `anc/proof/Proof/KraftDeficiency.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace KraftDeficiency

open scoped BigOperators

section QuotientRenewal

variable {α : Type*} [DecidableEq α]

/-- Entrywise multiplication on the left by the literal-flower quotient matrix evaluates `M` at
the projected suffix state. -/
theorem quotient_mul_apply (C : Finset (List α))
    (M : Matrix (CodeAutomaton.State C) (CodeAutomaton.State C) ℕ)
    (s : FlowerAutomaton.State C) (t : CodeAutomaton.State C) :
    (FlowerAutomaton.quotientMatrix C * M) s t = M (FlowerAutomaton.projection C s) t := by
  simp [Matrix.mul_apply, FlowerAutomaton.quotientMatrix_apply]

variable [Fintype α]

/-- Unlabelled adjacency matrix of the suffix automaton for `C`, summing single-letter transitions
over the alphabet. -/
def suffixAdjacency (C : Finset (List α)) :
    Matrix (CodeAutomaton.State C) (CodeAutomaton.State C) ℕ :=
  ∑ a : α, CodeAutomaton.transition C [a]

/-- Definitional unfolding of `suffixAdjacency`. -/
theorem suffixAdjacency_def (C : Finset (List α)) :
    suffixAdjacency C = ∑ a : α, CodeAutomaton.transition C [a] := rfl

/-- Entrywise evaluation of `suffixAdjacency C`. -/
theorem suffixAdjacency_apply (C : Finset (List α))
    (s t : CodeAutomaton.State C) :
    suffixAdjacency C s t = ∑ a : α, CodeAutomaton.transition C [a] s t := by
  simp [suffixAdjacency_def, Matrix.sum_apply]

/-- The literal-flower adjacency matrix intertwines with `suffixAdjacency` across
`quotientMatrix`. -/
theorem adjacency_quotient (C : Finset (List α)) :
    FlowerAutomaton.adjacency C * FlowerAutomaton.quotientMatrix C =
      FlowerAutomaton.quotientMatrix C * suffixAdjacency C := by
  simp only [FlowerAutomaton.adjacency_def, suffixAdjacency_def, Matrix.sum_mul, Matrix.mul_sum,
    FlowerAutomaton.transition_quotient]

/-- Powers of the literal-flower adjacency matrix intertwine with powers of `suffixAdjacency`. -/
theorem adjacency_pow_quotient (C : Finset (List α)) (n : ℕ) :
    FlowerAutomaton.adjacency C ^ n * FlowerAutomaton.quotientMatrix C =
      FlowerAutomaton.quotientMatrix C * suffixAdjacency C ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_assoc, adjacency_quotient, ← Matrix.mul_assoc,
      ih, Matrix.mul_assoc, ← pow_succ]

/-- The literal flower renewal relation descends through the surjective state projection without
generating functions or spectral arguments. -/
theorem suffix_renewal_of_flower (C : Finset (List α)) (n : ℕ)
    (hflower : FlowerAutomaton.adjacency C ^ n =
      ∑ c ∈ C, FlowerAutomaton.adjacency C ^ (n - c.length)) :
    suffixAdjacency C ^ n = ∑ c ∈ C, suffixAdjacency C ^ (n - c.length) := by
  have hq := congrArg (fun M => M * FlowerAutomaton.quotientMatrix C) hflower
  simp only [Matrix.sum_mul, adjacency_pow_quotient] at hq
  rw [← Matrix.mul_sum] at hq
  ext s t
  obtain ⟨q, hqs⟩ := FlowerAutomaton.projection_surjective C s
  have he := congrFun (congrFun hq q) t
  simpa only [quotient_mul_apply, hqs] using he

/-- Short-horizon matrix identity obtained by deleting and reinserting the first complete flower
petal, transferred to suffix states. -/
theorem suffix_renewal (C : Finset (List α)) (k n : ℕ) (hk : 1 ≤ k)
    (hpos : ∀ c ∈ C, c ≠ []) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hn : 2 * k - 1 ≤ n) :
    suffixAdjacency C ^ n = ∑ c ∈ C, suffixAdjacency C ^ (n - c.length) := by
  apply suffix_renewal_of_flower C n
  exact FlowerAutomaton.adjacency_renewal C k n hk
    (fun c hc => List.length_pos_iff.mpr (hpos c hc)) hbound hn

end QuotientRenewal

section ScalarCoefficients

/-- Length-`n` future suffix weights equal multiplying `y` by the `n`-th power of the summed
letter transitions. -/
theorem future_eq_mulVec_power {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (B : α → Matrix ι ι ℕ) (y : ι → ℕ) (n : ℕ) :
    PrefixExtraction.future B y n = Matrix.mulVec ((∑ a, B a) ^ n) y := by
  induction n with
  | zero => simp [PrefixExtraction.future_zero]
  | succ n ih =>
    rw [PrefixExtraction.future_succ, ih, Matrix.mulVec_mulVec, pow_succ']

/-- `PrefixExtraction.scalar` distributes additively over its right vector argument. -/
theorem scalar_add_right {ι : Type*} [Fintype ι] (x y z : ι → ℕ) :
    PrefixExtraction.scalar x (y + z) =
      PrefixExtraction.scalar x y + PrefixExtraction.scalar x z := by
  simp [PrefixExtraction.scalar_def, Nat.mul_add, Finset.sum_add_distrib]

/-- `PrefixExtraction.scalar` distributes over finite matrix sums acting on `y`. -/
theorem scalar_sum_mulVec {ι β : Type*} [Fintype ι]
    (S : Finset β) (M : β → Matrix ι ι ℕ) (x y : ι → ℕ) :
    PrefixExtraction.scalar x (Matrix.mulVec (∑ c ∈ S, M c) y) =
      ∑ c ∈ S, PrefixExtraction.scalar x (Matrix.mulVec (M c) y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [PrefixExtraction.scalar_def]
  | @insert c S hc ih => simp [hc, Matrix.add_mulVec, scalar_add_right, ih]

end ScalarCoefficients

section DeficiencyCompleteness

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Any matrix renewal identity induces the corresponding recurrence on weighted future scalar
coefficients. -/
theorem coefficient_renewal_of_matrix (C : Finset (List α))
    (x y : CodeAutomaton.State C → ℕ) (n : ℕ)
    (hmatrix : suffixAdjacency C ^ n = ∑ c ∈ C, suffixAdjacency C ^ (n - c.length)) :
    PrefixExtraction.scalar x
        (PrefixExtraction.future (fun a => CodeAutomaton.transition C [a]) y n) =
      ∑ c ∈ C, PrefixExtraction.scalar x
        (PrefixExtraction.future (fun a => CodeAutomaton.transition C [a]) y (n - c.length)) := by
  simp only [future_eq_mulVec_power, ← suffixAdjacency_def, hmatrix, scalar_sum_mulVec]

/-- Full coefficients at a renewal horizon force the finite integer form of Kraft equality by
cancelling the positive multiplier `r`. -/
theorem kraft_balance_of_full_coefficients (C : Finset (List α))
    (x y : CodeAutomaton.State C → ℕ) (r n : ℕ) (hr : 0 < r)
    (hmatrix : suffixAdjacency C ^ n = ∑ c ∈ C, suffixAdjacency C ^ (n - c.length))
    (hfull : ∀ j ≤ n,
      PrefixExtraction.scalar x
        (PrefixExtraction.future (fun a => CodeAutomaton.transition C [a]) y j) =
          r * Fintype.card α ^ j) :
    (∑ c ∈ C, Fintype.card α ^ (n - c.length)) = Fintype.card α ^ n := by
  have hrec := coefficient_renewal_of_matrix C x y n hmatrix
  rw [hfull n (by omega)] at hrec
  have hs :
      (∑ c ∈ C, PrefixExtraction.scalar x
        (PrefixExtraction.future (fun a => CodeAutomaton.transition C [a]) y (n - c.length))) =
      r * (∑ c ∈ C, Fintype.card α ^ (n - c.length)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    exact hfull (n - c.length) (Nat.sub_le n c.length)
  rw [hs] at hrec
  exact (Nat.eq_of_mul_eq_mul_left hr hrec).symm

/-- Full coefficients up to length `2 * k - 1` yield the integer Kraft balance equation at horizon
`2 * k - 1`. -/
theorem short_horizon_kraft_balance (C : Finset (List α)) (k r : ℕ)
    (hk : 1 ≤ k) (hr : 0 < r)
    (hpos : ∀ c ∈ C, c ≠ []) (hbound : ∀ c ∈ C, c.length ≤ k)
    (x y : CodeAutomaton.State C → ℕ)
    (hfull : ∀ j ≤ 2 * k - 1,
      PrefixExtraction.scalar x
        (PrefixExtraction.future (fun a => CodeAutomaton.transition C [a]) y j) =
          r * Fintype.card α ^ j) :
    (∑ c ∈ C, Fintype.card α ^ (2 * k - 1 - c.length)) = Fintype.card α ^ (2 * k - 1) :=
  kraft_balance_of_full_coefficients C x y r (2 * k - 1) hr
    (suffix_renewal C k (2 * k - 1) hk hpos hbound (by omega)) hfull

/-- Full weighted suffix coefficients up to length `2 * k - 1` imply factor completeness for any
uniquely decipherable code `C` without generating functions. -/
theorem complete_of_full_coefficients (C : Finset (List α)) (hcode : Target.IsCode C)
    (k r : ℕ) (hk : 1 ≤ k) (hr : 0 < r)
    (hpos : ∀ c ∈ C, c ≠ []) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hd : 0 < Fintype.card α) (x y : CodeAutomaton.State C → ℕ)
    (hfull : ∀ j ≤ 2 * k - 1,
      PrefixExtraction.scalar x
        (PrefixExtraction.future (fun a => CodeAutomaton.transition C [a]) y j) =
          r * Fintype.card α ^ j) :
    ∀ w, Target.Completable C w := by
  apply CodeAutomaton.kraft_balance_complete C hcode hpos (2 * k - 1)
    (fun c hc => (hbound c hc).trans (by omega)) hd
  exact short_horizon_kraft_balance C k r hk hr hpos hbound x y hfull

end DeficiencyCompleteness

end KraftDeficiency

end Papers.arxiv_2609_30817
