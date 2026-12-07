module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Lucas Teyssier,
"The Aldous chain on cladograms mixes in order n^2 steps", arXiv:2609.16955 (v2),
https://arxiv.org/abs/2609.16955. Original paper copyright (c) 2026 Valentin Féray,
Lucas Teyssier, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_16955.MulticolorCoupling
public import Papers.arxiv_2609_16955.SplitLowerBound
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Quadratic Mixing Time of the Aldous Chain on Cladograms (Theorem 1.1)

This module combines **Lemma 2.1** (`aldousTvDist_le_coloredStoppingTime_tail`), **Lemma 3.2**
(`coloredStoppingTime_tail_le_inv`), and the quadratic relaxation lower bound from `SplitLowerBound`
(`exists_pos_forall_four_le_mul_sq_le_aldousMixingTime`) to establish the mixing-time upper bound
$t_{\mathrm{mix}}^{(n)} \le 4 n^2$ and **Theorem 1.1** (`thm: main mixing time cladograms`),
$$
  t_{\mathrm{mix}}^{(n)} = \Theta(n^2) \quad \text{as } n \to \infty,
$$
together with concrete domain non-vacuity witnesses at $n = 3$ and $n = 4$.

## Main declarations

- `aldousTvDist_mul_sq_le_inv`: $\mathrm{d}^{(n)}(\beta n^2) \le 1 / \beta$ for all $n \ge 4$
  and integer $\beta \ge 1$ (`Section 3.4`, Equation `(3.6)`).
- `aldousTvDist_four_mul_sq_le_quarter`, `aldousMixingTime_le_four_mul_sq`,
  `aldousMixingTime_le_four_mul_sq_of_three_le`: explicit upper bound
  $t_{\mathrm{mix}}^{(n)} \le 4 n^2$ ($\beta = 4$).
- `aldousMixingTime_bounds_four_le`, `aldousMixingTime_theta_sq`, `aldousMixingTime_isTheta_sq`:
  **Theorem 1.1** in uniform-$n \ge 4$, explicit
  asymptotic-$N$, and Mathlib `IsTheta` forms.
- `nonempty_coloredCladogram_four`, `exists_coupledState_invariant_four`: non-vacuity of the
  colored cladogram and multicolor coupling carriers on the non-degenerate $n = 4$ state space
  (`|\mathcal{C}_4| = 3`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.16955v2`),
Section 1.3 (`\label{thm: main mixing time cladograms}`, lines 714–723) and
Section 3.4 (`Proof of Theorem 1.1`, lines 2357–2364).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset Nat
open Asymptotics Filter PhylogeneticTree ProbabilityTheory

namespace Papers.arxiv_2609_16955

/-! ### 1. Upper Bound $t_{\mathrm{mix}}^{(n)} \le 4 n^2$ (Section 3.4) -/

/-- Polynomial tail decay of total-variation distance on quadratic time scales:
$$
  \mathrm{d}^{(n)}(\beta n^2) \le \mathbb{P}(T > \beta n^2) \le \frac{1}{\beta}
$$
for every $n \ge 4$ and integer $\beta \ge 1$. -/
theorem aldousTvDist_mul_sq_le_inv {n : ℕ} (hn : 4 ≤ n) {β : ℕ} (hβ : 1 ≤ β) :
    aldousTvDist n (β * n ^ 2) ≤ 1 / (β : ℝ) := by
  obtain ⟨x⟩ := nonempty_cladogramN (by omega : 2 ≤ n)
  exact (aldousTvDist_le_coloredStoppingTime_tail hn (β * n ^ 2) x).trans
    (coloredStoppingTime_tail_le_inv hn x hβ)

/-- Taking $\beta = 4$ gives $\mathrm{d}^{(n)}(4 n^2) \le 1 / 4$ for every $n \ge 4$. -/
theorem aldousTvDist_four_mul_sq_le_quarter {n : ℕ} (hn : 4 ≤ n) :
    aldousTvDist n (4 * n ^ 2) ≤ 1 / 4 := by
  simpa using aldousTvDist_mul_sq_le_inv hn (β := 4) (by decide)

/-- Mixing-time upper bound: $t_{\mathrm{mix}}^{(n)} \le 4 n^2$ for every $n \ge 4$. -/
theorem aldousMixingTime_le_four_mul_sq {n : ℕ} (hn : 4 ≤ n) :
    aldousMixingTime n ≤ 4 * n ^ 2 :=
  aldousMixingTime_le_of_le (aldousTvDist_four_mul_sq_le_quarter hn)

/-- Mixing-time upper bound for all $n \ge 3$: $t_{\mathrm{mix}}^{(n)} \le 4 n^2$. -/
theorem aldousMixingTime_le_four_mul_sq_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    aldousMixingTime n ≤ 4 * n ^ 2 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp [aldousMixingTime_three]
  · exact aldousMixingTime_le_four_mul_sq hgt

/-! ### 2. Main Mixing-Time Theorem (`Theorem 1.1`: $t_{\mathrm{mix}}^{(n)} = \Theta(n^2)$) -/

/-- Uniform two-sided quadratic bound for all $n \ge 4$: there exists $c > 0$ such that
$$
  c\, n^2 \le t_{\mathrm{mix}}^{(n)} \le 4 n^2 \qquad \forall n \ge 4.
$$ -/
theorem aldousMixingTime_bounds_four_le :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 4 ≤ n →
      c * (n : ℝ) ^ 2 ≤ (aldousMixingTime n : ℝ) ∧ (aldousMixingTime n : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
  obtain ⟨c, hc, hlow⟩ := exists_pos_forall_four_le_mul_sq_le_aldousMixingTime
  refine ⟨c, hc, fun n hn ↦ ⟨hlow n hn, ?_⟩⟩
  exact_mod_cast aldousMixingTime_le_four_mul_sq hn

/-- Quadratic mixing-time scaling: there exist constants $c, C > 0$ and $N \ge 3$ such that
$$
  c\, n^2 \le t_{\mathrm{mix}}^{(n)} \le C\, n^2 \qquad \forall n \ge N.
$$ -/
theorem aldousMixingTime_theta_sq :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      c * (n : ℝ) ^ 2 ≤ (aldousMixingTime n : ℝ) ∧ (aldousMixingTime n : ℝ) ≤ C * (n : ℝ) ^ 2 := by
  obtain ⟨c, hc, hbd⟩ := aldousMixingTime_bounds_four_le
  exact ⟨c, 4, hc, by norm_num, 4, by decide, hbd⟩

/-- Asymptotic `IsTheta` formulation of the quadratic mixing-time bound:
$t_{\mathrm{mix}}^{(n)} = \Theta(n^2)$ as $n \to \infty$. -/
theorem aldousMixingTime_isTheta_sq :
    (fun n : ℕ ↦ (aldousMixingTime n : ℝ)) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 := by
  obtain ⟨c, C, hc, hC, N, _, hbd⟩ := aldousMixingTime_theta_sq
  refine ⟨?_, ?_⟩
  · refine IsBigO.of_bound C (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hnonneg : (0 : ℝ) ≤ (aldousMixingTime n : ℝ) := Nat.cast_nonneg _
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (sq_nonneg _)]
    exact (hbd n hn).2
  · refine IsBigO.of_bound c⁻¹ (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hnonneg : (0 : ℝ) ≤ (aldousMixingTime n : ℝ) := Nat.cast_nonneg _
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hnonneg]
    calc (n : ℝ) ^ 2 = c⁻¹ * (c * (n : ℝ) ^ 2) := by
          have hc_ne : c ≠ 0 := hc.ne'
          field_simp
      _ ≤ c⁻¹ * (aldousMixingTime n : ℝ) :=
          mul_le_mul_of_nonneg_left (hbd n hn).1 (inv_nonneg.mpr hc.le)

/-! ### 3. Domain Non-Vacuity and Concrete Benchmark Checks -/

/-- Non-vacuity witness on the non-degenerate $n = 4$ state space (`|\mathcal{C}_4| = 3`):
every cladogram `x₀` in $\mathcal{C}_4$ lifts to a $4$-color cladogram satisfying
`1 ≤ expectedPhiDrift X`. -/
theorem nonempty_coloredCladogram_four :
    ∃ X : ColoredCladogram 4, 4 ≤ X.numColors ∧ 1 ≤ expectedPhiDrift X := by
  obtain ⟨x₀⟩ := nonempty_cladogramN (by decide : 2 ≤ 4)
  refine ⟨addColors (le_refl 4) x₀, by simp, ?_⟩
  exact one_le_expectedPhiDrift _ (by simp)

/-- Joint non-vacuity of the multicolor coupling on $\mathcal{C}_4$: there exist distinct
uncolored cladograms $x_0 \ne y_0 \in \mathcal{C}_4$ whose initial coupled state satisfies
`IsCoupledInvariant`, stays absorbed after time $T$, and yields `aldousMixingTime 4 = 1 ≤ 64`. -/
theorem exists_coupledState_invariant_four :
    ∃ x₀ y₀ : CladogramN 4, x₀ ≠ y₀ ∧
      IsCoupledInvariant (initCoupledState (le_refl 4) x₀ y₀) ∧
      aldousTvDist 4 64 ≤ 1 / 4 ∧
      aldousMixingTime 4 ≤ 4 * 4 ^ 2 := by
  obtain ⟨x₀, y₀, hne⟩ := nontrivial_cladogramN (by decide : 4 ≤ 4)
  exact ⟨x₀, y₀, hne, isCoupledInvariant_initCoupledState (le_refl 4) x₀ y₀,
    aldousTvDist_four_mul_sq_le_quarter (le_refl 4),
    aldousMixingTime_le_four_mul_sq (le_refl 4)⟩

end Papers.arxiv_2609_16955
