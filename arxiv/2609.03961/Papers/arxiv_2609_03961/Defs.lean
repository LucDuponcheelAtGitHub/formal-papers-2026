module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, Alexandru Zaharescu, Dirk
   Zeindler, "On the exponential sum over squarefree integers", arXiv:2609.03961v1,
   https://arxiv.org/abs/2609.03961. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.LSeries.Classical
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.Analytic.PolyaVinogradov
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ZetaValues
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.Primitive
import TauCeti.NumberTheory.DirichletCharacter.Quadratic

/-!
# Core Definitions, Classical Identities, and Quadratic Characters

This module formalizes the core definitions, classical Section 1 identities, and Section 2
quadratic-character primitives for Nicolas Robles, Alexandru Zaharescu, and Dirk Zeindler,
*On the exponential sum over squarefree integers* (`arXiv:2609.03961v1`) in Lean with standard
axioms:

- **Core definitions**: `logScale`, `halfDistCap`, `sqfreeExpSum`, `sqfreeRepCount`, `majorArcs`,
  and `minorArcs`.
- **Classical identities and orthogonality**: `moebius_sq_eq_sum_sq_dvd`,
  `sqfreeExpSum_eq_sum_moebius_mul_geom`, `sqfreeRepCount_eq_integral`, `hasSum_moebius_div_sq`,
  `tsum_moebius_div_sq`, `hasProd_one_sub_inv_prime_sq`, and `exists_sqfreeCount_sub_le_sqrt`.
- **Section 2 character and Gauss sum definitions**: `quadProdChar`, `quadProdDirichletChar`,
  `isQuadratic_quadProdDirichletChar`, `isPrimitive_quadProdDirichletChar`,
  `quadProdDirichletChar_ne_one`, `norm_sum_Ioc_quadProdChar_le`, `gaussSumQuadProd`, and
  `gaussSumQuadProd_eq_gaussSum`.

## Main declarations

- `Papers.arxiv_2609_03961.logScale`, `Papers.arxiv_2609_03961.halfDistCap`,
  `Papers.arxiv_2609_03961.sqfreeExpSum`, `Papers.arxiv_2609_03961.sqfreeRepCount`,
  `Papers.arxiv_2609_03961.majorArcs`, `Papers.arxiv_2609_03961.minorArcs`
- `Papers.arxiv_2609_03961.moebius_sq_eq_sum_sq_dvd`,
  `Papers.arxiv_2609_03961.sqfreeExpSum_eq_sum_moebius_mul_geom`,
  `Papers.arxiv_2609_03961.sqfreeRepCount_eq_integral`,
  `Papers.arxiv_2609_03961.hasSum_moebius_div_sq`,
  `Papers.arxiv_2609_03961.tsum_moebius_div_sq`,
  `Papers.arxiv_2609_03961.hasProd_one_sub_inv_prime_sq`,
  `Papers.arxiv_2609_03961.exists_sqfreeCount_sub_le_sqrt`
- `Papers.arxiv_2609_03961.quadProdChar`,
  `Papers.arxiv_2609_03961.quadProdDirichletChar`,
  `Papers.arxiv_2609_03961.isPrimitive_quadProdDirichletChar`,
  `Papers.arxiv_2609_03961.gaussSumQuadProd`

## Source correspondence

- Section 1 (`eq:S-def`): `sqfreeExpSum`.
- Section 1 (`eq:r-def`): `sqfreeRepCount`.
- Section 1 (`eq:orthogonality`): `sqfreeRepCount_eq_integral`.
- Section 1 (`eq:major-arcs`): `majorArcs`, `minorArcs`.
- Section 1 (`eq:mu2`): `moebius_sq_eq_sum_sq_dvd`, `sqfreeExpSum_eq_sum_moebius_mul_geom`.
- Section 1 (`eq:zeta2`): `hasSum_moebius_div_sq`, `tsum_moebius_div_sq`,
  `hasProd_one_sub_inv_prime_sq`.
- Section 1 (`eq:squarefree-count`): `exists_sqfreeCount_sub_le_sqrt`.
- Section 2 (`eq:L-def`): `logScale`.
- Section 2 (`eq:chi-def` and $\min(Y, (2\|t\|)^{-1})$ convention): `halfDistCap`,
  `quadProdChar`, `quadProdDirichletChar`.
- Section 2 (`lem:Gauss` definition): `gaussSumQuadProd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_03961

open scoped ArithmeticFunction.Moebius BigOperators LSeries.notation

private lemma abs_mul_le_of_le_one {a b C : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ C) :
    |a * b| ≤ C := by
  rw [abs_mul]; exact (mul_le_mul_of_nonneg_right ha (abs_nonneg b)).trans (by simpa using hb)

private lemma squarefree_five : Squarefree 5 := (by decide : Nat.Prime 5).squarefree

private lemma not_squarefree_four : ¬ Squarefree 4 := fun h ↦ by
  have := h 2 (by decide); revert this; decide

/-! ### Core definitions -/

section CoreDefs

/-- The logarithmic scale $L := \log(2 N)$ for real threshold $N$. -/
noncomputable def logScale (N : ℝ) : ℝ := Real.log (2 * N)

/-- Definitional equality for `logScale`. -/
theorem logScale_def (N : ℝ) : logScale N = Real.log (2 * N) := by rfl

/-- Positivity of `logScale N` whenever $1 / 2 < N$. -/
theorem logScale_pos {N : ℝ} (hN : 1 / 2 < N) : 0 < logScale N := Real.log_pos (by linarith)

/-- For $N \ge 2$, the logarithmic scale satisfies $1 \le \log(2 N)$. -/
theorem one_le_logScale {N : ℝ} (hN : 2 ≤ N) : 1 ≤ logScale N := by
  simpa [logScale, Real.log_exp] using
    Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 2 * N)

/-- Monotonicity of `logScale` on positive reals. -/
theorem logScale_mono {N₁ N₂ : ℝ} (h1 : 0 < N₁) (h : N₁ ≤ N₂) : logScale N₁ ≤ logScale N₂ :=
  Real.log_le_log (by linarith) (by linarith)

/-- Guarded reciprocal geometric-sum cap $\min(Y, (2\|t\|)^{-1})$, equal to $Y$ when $\|t\| = 0$. -/
noncomputable def halfDistCap (Y t : ℝ) : ℝ :=
  if Real.distInt t = 0 then Y else min Y (2 * Real.distInt t)⁻¹

/-- Definitional equality for `halfDistCap`. -/
theorem halfDistCap_def (Y t : ℝ) :
    halfDistCap Y t = if Real.distInt t = 0 then Y else min Y (2 * Real.distInt t)⁻¹ := by rfl

/-- Evaluation of `halfDistCap` when $\|t\| = 0$. -/
@[simp, grind =]
theorem halfDistCap_of_distInt_eq_zero {Y t : ℝ} (h : Real.distInt t = 0) :
    halfDistCap Y t = Y := by simp [halfDistCap, h]

/-- Evaluation of `halfDistCap` when $\|t\| > 0$. -/
theorem halfDistCap_of_distInt_pos {Y t : ℝ} (h : 0 < Real.distInt t) :
    halfDistCap Y t = min Y (2 * Real.distInt t)⁻¹ := by simp [halfDistCap, h.ne']

/-- Nonnegativity of `halfDistCap` for $Y \ge 0$. -/
theorem halfDistCap_nonneg {Y : ℝ} (hY : 0 ≤ Y) (t : ℝ) : 0 ≤ halfDistCap Y t := by
  by_cases h : Real.distInt t = 0
  · simp [h, hY]
  · simp only [halfDistCap, h, ↓reduceIte, le_min_iff, inv_nonneg]
    exact ⟨hY, mul_nonneg zero_le_two (Real.distInt_nonneg t)⟩

/-- The guarded cap `halfDistCap Y t` never exceeds $Y$. -/
theorem halfDistCap_le_left (Y t : ℝ) : halfDistCap Y t ≤ Y := by
  by_cases h : Real.distInt t = 0 <;> simp [halfDistCap, h]

/-- When $\|t\| > 0$, `halfDistCap Y t` is at most $(2\|t\|)^{-1}$. -/
theorem halfDistCap_le_inv_two_mul_distInt {Y t : ℝ} (h : 0 < Real.distInt t) :
    halfDistCap Y t ≤ (2 * Real.distInt t)⁻¹ := by
  rw [halfDistCap_of_distInt_pos h]; exact min_le_right Y _

/-- Monotonicity of `halfDistCap` in the cap parameter $Y$. -/
theorem halfDistCap_mono_left {Y₁ Y₂ : ℝ} (h : Y₁ ≤ Y₂) (t : ℝ) :
    halfDistCap Y₁ t ≤ halfDistCap Y₂ t := by
  by_cases ht : Real.distInt t = 0 <;> simp [halfDistCap, ht, h, min_le_min_right]

/-- Evenness `halfDistCap Y (-t) = halfDistCap Y t`. -/
@[simp, grind =]
theorem halfDistCap_neg_right (Y t : ℝ) : halfDistCap Y (-t) = halfDistCap Y t := by
  simp [halfDistCap]

/-- Integer-translation invariance of `halfDistCap` in the frequency argument. -/
@[simp, grind =]
theorem halfDistCap_add_intCast_right (Y t : ℝ) (m : ℤ) :
    halfDistCap Y (t + m) = halfDistCap Y t := by simp [halfDistCap]

/-- Integer-subtraction invariance of `halfDistCap` in the frequency argument. -/
@[simp, grind =]
theorem halfDistCap_sub_intCast_right (Y t : ℝ) (m : ℤ) :
    halfDistCap Y (t - m) = halfDistCap Y t := by simp [halfDistCap]

/-- Scaling relation `halfDistCap Y t = Real.expSumCap (2 * Y) t / 2`. -/
theorem halfDistCap_eq_expSumCap_of_scale (Y t : ℝ) :
    halfDistCap Y t = Real.expSumCap (2 * Y) t / 2 := by
  by_cases h : Real.distInt t = 0
  · simp [h]
  · simp only [halfDistCap, Real.expSumCap_def, h, ↓reduceIte]
    rw [← min_div_div_right (zero_le_two : (0 : ℝ) ≤ 2),
      show (2 * Y) / 2 = Y by ring, show (Real.distInt t)⁻¹ / 2 = (2 * Real.distInt t)⁻¹ by
        rw [mul_inv_rev]; ring]

/-- Comparison with `Real.expSumCap`: `halfDistCap Y t ≤ Real.expSumCap Y t`. -/
theorem halfDistCap_le_expSumCap (Y t : ℝ) : halfDistCap Y t ≤ Real.expSumCap Y t := by
  by_cases h : Real.distInt t = 0
  · simp [h]
  · have hpos : 0 < Real.distInt t := lt_of_le_of_ne (Real.distInt_nonneg t) (Ne.symm h)
    rw [halfDistCap_of_distInt_pos hpos, Real.expSumCap_of_distInt_pos hpos]
    exact min_le_min_left Y (inv_anti₀ hpos (by linarith))

/-- Exponential sum over squarefree positive integers $S(\alpha; N) = \sum_{1 \le n \le N}
\mu(n)^2 e(\alpha n)$. -/
noncomputable def sqfreeExpSum (α N : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ((μ n : ℂ) ^ 2) * CircleMethod.stdExp (α * n)

/-- Definitional equality for `sqfreeExpSum`. -/
theorem sqfreeExpSum_def (α N : ℝ) :
    sqfreeExpSum α N =
      ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ((μ n : ℂ) ^ 2) * CircleMethod.stdExp (α * n) := by rfl

/-- For $N < 1$, the exponential sum `sqfreeExpSum α N` vanishes. -/
@[simp, grind =]
theorem sqfreeExpSum_of_lt_one (α : ℝ) {N : ℝ} (hN : N < 1) : sqfreeExpSum α N = 0 := by
  simp [sqfreeExpSum, Nat.floor_eq_zero.mpr hN]

/-- Integer-translation invariance of `sqfreeExpSum` in the frequency $\alpha$. -/
@[simp, grind =]
theorem sqfreeExpSum_add_intCast (α N : ℝ) (m : ℤ) :
    sqfreeExpSum (α + m) N = sqfreeExpSum α N := by
  simp only [sqfreeExpSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [add_mul, show (m : ℝ) * (n : ℝ) = ((m * n : ℤ) : ℝ) by push_cast; ring,
    CircleMethod.stdExp_add_intCast]

/-- Unit-shift invariance $S(\alpha + 1; N) = S(\alpha; N)$. -/
@[simp, grind =]
theorem sqfreeExpSum_add_one (α N : ℝ) : sqfreeExpSum (α + 1) N = sqfreeExpSum α N := by
  simpa using sqfreeExpSum_add_intCast α N 1

/-- $1$-periodicity of `sqfreeExpSum` in $\alpha$. -/
theorem sqfreeExpSum_periodic (N : ℝ) : Function.Periodic (fun α ↦ sqfreeExpSum α N) 1 :=
  fun α ↦ sqfreeExpSum_add_one α N

/-- Trivial upper bound $|S(\alpha; N)| \le N$ for $N \ge 0$. -/
theorem norm_sqfreeExpSum_le (α : ℝ) {N : ℝ} (hN : 0 ≤ N) : ‖sqfreeExpSum α N‖ ≤ N := by
  calc ‖sqfreeExpSum α N‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ‖((μ n : ℂ) ^ 2) * CircleMethod.stdExp (α * n)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.Icc 1 ⌊N⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ by
        rw [norm_mul, norm_pow, CircleMethod.norm_stdExp, mul_one]
        have hmu : ‖(μ n : ℂ)‖ ≤ 1 := by
          simpa using (Int.cast_le (R := ℝ)).mpr (ArithmeticFunction.abs_moebius_le_one (n := n))
        nlinarith [norm_nonneg (μ n : ℂ)]
    _ = (⌊N⌋₊ : ℝ) := by simp
    _ ≤ N := Nat.floor_le hN

/-- Characterization of `sqfreeExpSum` as the sum over squarefree integers in $[1, N]$. -/
theorem sqfreeExpSum_eq_sum_filter_squarefree (α N : ℝ) :
    sqfreeExpSum α N =
      ∑ n ∈ (Finset.Icc 1 ⌊N⌋₊).filter Squarefree, CircleMethod.stdExp (α * n) := by
  rw [sqfreeExpSum_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hsq := ArithmeticFunction.moebius_sq (n := n)
  split_ifs with h
  · rw [show (μ n : ℂ) ^ 2 = 1 by exact_mod_cast (ite_eq_left h ▸ hsq), one_mul]
  · rw [show (μ n : ℂ) ^ 2 = 0 by exact_mod_cast (ite_eq_right h ▸ hsq), zero_mul]

/-- Formulation of `sqfreeExpSum` in terms of `ArithmeticFunction.sqfree`. -/
theorem sqfreeExpSum_eq_sum_sqfree (α N : ℝ) :
    sqfreeExpSum α N =
      ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (ArithmeticFunction.sqfree n : ℂ) * CircleMethod.stdExp (α * n) := by
  simp only [sqfreeExpSum_def, ArithmeticFunction.complexCast_sqfree_apply]

/-- Benchmark check: the squarefree integers in $[1, 5]$ are $1, 2, 3, 5$, so $S(0; 5) = 4$. -/
theorem sqfreeExpSum_zero_five : sqfreeExpSum 0 5 = 4 := by
  rw [sqfreeExpSum_def, show ⌊(5 : ℝ)⌋₊ = 5 by norm_num,
    show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide]
  simp [ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three,
    ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 5),
    ArithmeticFunction.moebius_eq_zero_of_not_squarefree not_squarefree_four]
  norm_num

/-- Number $r_\nu(N)$ of representations of $N$ as a sum of $\nu$ squarefree positive
integers. -/
def sqfreeRepCount (ν N : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin ν ↦ Finset.Icc 1 N).filter (fun n ↦ ∑ i, n i = N)).sum
    (fun n ↦ ∏ i, (μ (n i)).natAbs ^ 2)

/-- Definitional equality for `sqfreeRepCount`. -/
theorem sqfreeRepCount_def (ν N : ℕ) :
    sqfreeRepCount ν N =
      ((Fintype.piFinset fun _ : Fin ν ↦ Finset.Icc 1 N).filter (fun n ↦ ∑ i, n i = N)).sum
        (fun n ↦ ∏ i, (μ (n i)).natAbs ^ 2) := by rfl

/-- Combinatorial characterization of `sqfreeRepCount` as the cardinality of squarefree
$\nu$-tuples summing to $N$. -/
theorem sqfreeRepCount_eq_card_filter (ν N : ℕ) :
    sqfreeRepCount ν N =
      ((Fintype.piFinset fun _ : Fin ν ↦ Finset.Icc 1 N).filter
        (fun n ↦ (∑ i, n i = N) ∧ ∀ i, Squarefree (n i))).card := by
  rw [sqfreeRepCount_def, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hsum : ∑ i, n i = N
  · simp only [hsum, true_and, ↓reduceIte]
    by_cases hsq : ∀ i, Squarefree (n i)
    · rw [ite_eq_left hsq]
      exact Finset.prod_eq_one fun i _ ↦ by
        simp [Int.natAbs_eq_iff.mpr
          ((abs_eq zero_le_one).mp (ArithmeticFunction.abs_moebius_eq_one_of_squarefree (hsq i)))]
    · rw [ite_eq_right hsq]; push Not at hsq; obtain ⟨i, hi⟩ := hsq
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hi])
  · simp [hsum]

private lemma sqfreeRepCount_two_eq (N : ℕ) :
    sqfreeRepCount 2 N =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
        if a + b = N ∧ Squarefree a ∧ Squarefree b then 1 else 0 := by
  rw [sqfreeRepCount_eq_card_filter, Finset.card_eq_sum_ones, Finset.sum_filter,
    ← Finset.sum_product']
  refine Finset.sum_nbij' (fun n ↦ (n 0, n 1)) (fun p ↦ ![p.1, p.2])
    (fun _ hn ↦ by simpa [Fin.forall_fin_two] using hn)
    (fun _ hp ↦ by simpa [Fin.forall_fin_two] using hp)
    (fun n _ ↦ by ext i; fin_cases i <;> rfl) (fun _ _ ↦ rfl)
    fun _ _ ↦ by simp [Fin.sum_univ_two, Fin.forall_fin_two]

/-- Benchmark check: $4 = 1 + 3 = 2 + 2 = 3 + 1$ gives $r_2(4) = 3$. -/
theorem sqfreeRepCount_two_four : sqfreeRepCount 2 4 = 3 := by
  rw [sqfreeRepCount_two_eq, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
  simp [-Finset.sum_boole, Nat.prime_two.squarefree, Nat.prime_three.squarefree,
    not_squarefree_four]

/-- Benchmark check: $5 = 2 + 3 = 3 + 2$ gives $r_2(5) = 2$ (since $4$ is not squarefree). -/
theorem sqfreeRepCount_two_five : sqfreeRepCount 2 5 = 2 := by
  rw [sqfreeRepCount_two_eq, show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide]
  simp [-Finset.sum_boole, Nat.prime_two.squarefree, Nat.prime_three.squarefree,
    not_squarefree_four, squarefree_five]

/-- Hardy–Littlewood major arcs $\mathfrak{M}(Q) \subseteq [0, 1]$ with cutoff $Q$ and
scale $N$. -/
def majorArcs (Q N : ℝ) : Set ℝ :=
  {α ∈ Set.Icc (0 : ℝ) 1 |
    ∃ r : ℕ, 1 ≤ (r : ℝ) ∧ (r : ℝ) ≤ Q ∧ ∃ b : ℤ, IsCoprime b (r : ℤ) ∧ |(r : ℝ) * α - b| ≤ Q / N}

/-- Definitional equality for `majorArcs`. -/
theorem majorArcs_def (Q N : ℝ) :
    majorArcs Q N = {α ∈ Set.Icc (0 : ℝ) 1 |
      ∃ r : ℕ, 1 ≤ (r : ℝ) ∧ (r : ℝ) ≤ Q ∧
        ∃ b : ℤ, IsCoprime b (r : ℤ) ∧ |(r : ℝ) * α - b| ≤ Q / N} := by rfl

/-- Membership characterization for `majorArcs`. -/
@[simp, grind =]
theorem mem_majorArcs_iff {Q N α : ℝ} :
    α ∈ majorArcs Q N ↔ α ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ r : ℕ, 1 ≤ (r : ℝ) ∧ (r : ℝ) ≤ Q ∧
        ∃ b : ℤ, IsCoprime b (r : ℤ) ∧ |(r : ℝ) * α - b| ≤ Q / N := by rfl

/-- Every major arc lies in $[0, 1]$. -/
theorem majorArcs_subset_Icc (Q N : ℝ) : majorArcs Q N ⊆ Set.Icc 0 1 := fun _ h ↦ h.1

/-- Monotonicity of `majorArcs` in the parameter $Q$ when $0 \le N$. -/
theorem majorArcs_mono_left {Q₁ Q₂ N : ℝ} (hQ : Q₁ ≤ Q₂) (hN : 0 ≤ N) :
    majorArcs Q₁ N ⊆ majorArcs Q₂ N := fun _ hα ↦ by
  rcases mem_majorArcs_iff.mp hα with ⟨hI, r, hr1, hrQ, b, hcop, hdist⟩
  exact mem_majorArcs_iff.mpr ⟨hI, r, hr1, hrQ.trans hQ, b, hcop,
    hdist.trans (div_le_div_of_nonneg_right hQ hN)⟩

/-- Non-vacuity witness: $0 \in \mathfrak{M}(Q)$ whenever $Q \ge 1$ and $N \ge 0$. -/
theorem zero_mem_majorArcs {Q N : ℝ} (hQ : 1 ≤ Q) (hN : 0 ≤ N) : (0 : ℝ) ∈ majorArcs Q N :=
  mem_majorArcs_iff.mpr ⟨by norm_num, 1, by norm_num, by simpa using hQ, 0,
    isCoprime_zero_left.mpr isUnit_one, by simpa using div_nonneg (zero_le_one.trans hQ) hN⟩

/-- Non-vacuity witness: $1 \in \mathfrak{M}(Q)$ whenever $Q \ge 1$ and $N \ge 0$. -/
theorem one_mem_majorArcs {Q N : ℝ} (hQ : 1 ≤ Q) (hN : 0 ≤ N) : (1 : ℝ) ∈ majorArcs Q N :=
  mem_majorArcs_iff.mpr ⟨by norm_num, 1, by norm_num, by simpa using hQ, 1,
    isCoprime_one_left, by simpa using div_nonneg (zero_le_one.trans hQ) hN⟩

/-- Hardy–Littlewood minor arcs $\mathfrak{m}(Q) = [0, 1] \setminus \mathfrak{M}(Q)$. -/
def minorArcs (Q N : ℝ) : Set ℝ := Set.Icc (0 : ℝ) 1 \ majorArcs Q N

/-- Definitional equality for `minorArcs`. -/
theorem minorArcs_def (Q N : ℝ) : minorArcs Q N = Set.Icc (0 : ℝ) 1 \ majorArcs Q N := by rfl

/-- Membership characterization for `minorArcs`. -/
@[simp, grind =]
theorem mem_minorArcs_iff {Q N α : ℝ} :
    α ∈ minorArcs Q N ↔ α ∈ Set.Icc (0 : ℝ) 1 ∧ α ∉ majorArcs Q N := by rfl

/-- Every minor arc lies in $[0, 1]$. -/
theorem minorArcs_subset_Icc (Q N : ℝ) : minorArcs Q N ⊆ Set.Icc 0 1 := Set.sdiff_subset

/-- Major and minor arcs are disjoint. -/
theorem disjoint_majorArcs_minorArcs (Q N : ℝ) : Disjoint (majorArcs Q N) (minorArcs Q N) :=
  disjoint_sdiff_self_right

/-- Major and minor arcs partition $[0, 1]$. -/
theorem majorArcs_union_minorArcs (Q N : ℝ) : majorArcs Q N ∪ minorArcs Q N = Set.Icc 0 1 :=
  Set.union_sdiff_cancel' (fun _ h ↦ h) (majorArcs_subset_Icc Q N)

/-- Antitonicity of `minorArcs` in $Q$ when $0 \le N$. -/
theorem minorArcs_antitone_left {Q₁ Q₂ N : ℝ} (hQ : Q₁ ≤ Q₂) (hN : 0 ≤ N) :
    minorArcs Q₂ N ⊆ minorArcs Q₁ N :=
  Set.sdiff_subset_sdiff_right (majorArcs_mono_left hQ hN)

/-- Non-vacuity witness: $1 / 2 \in \mathfrak{m}(1)$ at scale $N = 3$. -/
theorem half_mem_minorArcs_one_three : (1 / 2 : ℝ) ∈ minorArcs 1 3 := by
  refine mem_minorArcs_iff.mpr ⟨by norm_num, ?_⟩
  rintro ⟨-, r, hr1, hrQ, b, -, hdist⟩
  have hr_eq : r = 1 := by exact_mod_cast le_antisymm hrQ hr1
  subst hr_eq; simp only [Nat.cast_one, one_mul] at hdist
  rcases (by omega : b ≤ 0 ∨ 1 ≤ b) with hb | hb
  · linarith [(abs_le.mp hdist).2, show (b : ℝ) ≤ 0 by exact_mod_cast hb]
  · linarith [(abs_le.mp hdist).1, show (1 : ℝ) ≤ b by exact_mod_cast hb]

end CoreDefs

/-! ### Classical identities and orthogonality -/

section ClassicalIdentities

/-- Möbius square-divisor identity $\mu(n)^2 = \sum_{d^2 \mid n} \mu(d)$ for $n \ge 1$. -/
theorem moebius_sq_eq_sum_sq_dvd {n : ℕ} (hn : 1 ≤ n) :
    μ n ^ 2 = ∑ d ∈ n.divisors.filter (fun d ↦ d ^ 2 ∣ n), μ d := by
  obtain ⟨a, b, _, hb, hba, hsa⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hn0 : n ≠ 0 := by omega
  have hb0 : b ≠ 0 := hb.ne'
  have hfilt : n.divisors.filter (fun d ↦ d ^ 2 ∣ n) = b.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq, hn0, not_false_eq_true, and_true, hb0]
    refine ⟨fun ⟨hdn, hd2⟩ ↦ ?_, fun hdb ↦ ?_⟩
    · have hd0 : d ≠ 0 := fun h ↦ hn0 (by simpa [h] using hdn)
      rw [← Nat.factorization_le_iff_dvd hd0 hb0]; intro p
      have hle : (d ^ 2).factorization p ≤ (b ^ 2 * a).factorization p :=
        hba ▸ (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd0) hn0).mpr hd2 p
      rw [Nat.factorization_pow, Nat.factorization_mul (pow_ne_zero 2 hb0) hsa.ne_zero,
        Nat.factorization_pow] at hle
      simp only [Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul] at hle
      have ha1 := hsa.natFactorization_le_one p; omega
    · have hd2 : d ^ 2 ∣ n := (pow_dvd_pow_of_dvd hdb 2).trans ⟨a, hba.symm⟩
      exact ⟨(dvd_pow_self d two_ne_zero).trans hd2, hd2⟩
  rw [hfilt]
  have hmul :
      (∑ d ∈ b.divisors, μ d) = (μ * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) b := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (fun x y ↦ μ x * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d ≠ 0 := fun h ↦ hb0 (by simpa [h] using Nat.dvd_of_mem_divisors hd)
    simp [ArithmeticFunction.zeta_apply_ne
      (Nat.div_ne_zero_iff.mpr ⟨hd0, Nat.le_of_dvd hb (Nat.dvd_of_mem_divisors hd)⟩)]
  rw [hmul, ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply,
    ArithmeticFunction.moebius_sq]
  have hiff : b = 1 ↔ Squarefree n := ⟨fun h ↦ by simpa [h, ← hba] using hsa, fun hsq ↦
    Nat.isUnit_iff.mp (hsq b (by rw [← sq, ← hba]; exact dvd_mul_right _ _))⟩
  by_cases hb1 : b = 1
  · rw [ite_eq_left (hiff.mp hb1), ite_eq_left hb1]
  · rw [ite_eq_right (mt hiff.mpr hb1), ite_eq_right hb1]

/-- Rearrangement $S(\alpha; N) = \sum_{1 \le d \le \sqrt{N}} \mu(d)
\sum_{1 \le m \le N / d^2} e(\alpha d^2 m)$ for $N \ge 0$. -/
theorem sqfreeExpSum_eq_sum_moebius_mul_geom (α : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    sqfreeExpSum α N =
      ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt N⌋₊,
        (μ d : ℂ) * ∑ m ∈ Finset.Icc 1 ⌊N / (d : ℝ) ^ 2⌋₊,
          CircleMethod.stdExp (α * (d : ℝ) ^ 2 * m) := by
  rw [sqfreeExpSum_def]
  have hsub : ∀ n ∈ Finset.Icc 1 ⌊N⌋₊,
      ((μ n : ℂ) ^ 2) * CircleMethod.stdExp (α * n) =
        ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt N⌋₊,
          if d ^ 2 ∣ n then (μ d : ℂ) * CircleMethod.stdExp (α * n) else 0 := fun n hn ↦ by
    rw [Finset.mem_Icc] at hn
    have hmu2 := congrArg (Int.cast : ℤ → ℂ) (moebius_sq_eq_sum_sq_dvd hn.1)
    rw [Int.cast_pow, Int.cast_sum] at hmu2
    rw [hmu2, Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun d ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc, ne_eq]
    refine ⟨fun ⟨_, hd2⟩ ↦ ?_, fun ⟨_, hd2⟩ ↦
      ⟨⟨(dvd_pow_self d two_ne_zero).trans hd2, by omega⟩, hd2⟩⟩
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hd2; omega
    have hd2_le_N : (d : ℝ) ^ 2 ≤ N :=
      le_trans (by exact_mod_cast Nat.le_of_dvd hn.1 hd2) ((Nat.le_floor_iff hN).mp hn.2)
    exact ⟨⟨hd1, Nat.le_floor (Real.le_sqrt_of_sq_le hd2_le_N)⟩, hd2⟩
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  rw [← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_nbij' (fun n ↦ n / d ^ 2) (fun m ↦ d ^ 2 * m)
    (fun n hn ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      obtain ⟨⟨_, hnN⟩, ⟨k, hk⟩⟩ := hn
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hk; omega
      rw [hk, Nat.mul_div_cancel_left _ (pow_pos hd1 2)]
      refine ⟨hk_pos, Nat.le_floor ((le_div_iff₀ hd2_pos).mpr ?_)⟩
      have hkN : ((d ^ 2 * k : ℕ) : ℝ) ≤ N := hk ▸ (Nat.cast_le.mpr hnN).trans (Nat.floor_le hN)
      simpa [mul_comm] using hkN)
    (fun m hm ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      have hmN : (m : ℝ) ≤ N / (d : ℝ) ^ 2 :=
        (Nat.cast_le.mpr hm.2).trans (Nat.floor_le (div_nonneg hN hd2_pos.le))
      rw [le_div_iff₀ hd2_pos] at hmN
      exact ⟨⟨Nat.mul_pos (pow_pos hd1 2) hm.1, Nat.le_floor (by push_cast; linarith)⟩,
        dvd_mul_right _ _⟩)
    (fun _ hn ↦ Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2)
    (fun m _ ↦ Nat.mul_div_cancel_left m (pow_pos hd1 2))
    fun n hn ↦ by
      have hmul : d ^ 2 * (n / d ^ 2) = n := Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
      rw [show (n : ℝ) = (d : ℝ) ^ 2 * ((n / d ^ 2 : ℕ) : ℝ) by exact_mod_cast hmul.symm]; ring_nf

private lemma integral_stdExp_mul_int (k : ℤ) :
    ∫ α in (0 : ℝ)..1, CircleMethod.stdExp (α * k) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · let c : ℂ := 2 * Real.pi * Complex.I * k
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ CircleMethod.stdExp (t * k) / c)
          (CircleMethod.stdExp (α * k)) α := fun α _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * (k : ℝ)) (k : ℝ) α := by
        simpa using (hasDerivAt_id α).mul_const (k : ℝ)
      refine ((HasDerivAt.scomp α (CircleMethod.hasDerivAt_stdExp (α * k)) h1).div_const
        c).congr_deriv ?_
      rw [Complex.real_smul]; dsimp [c]; field_simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]
    have hint : IntervalIntegrable (fun t : ℝ ↦ CircleMethod.stdExp (t * k))
        MeasureTheory.volume 0 1 :=
      (CircleMethod.continuous_stdExp.comp (continuous_id.mul continuous_const)).intervalIntegrable
        0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, ite_eq_right hk]; simp

private lemma prod_stdExp_eq_stdExp_sum {ν : ℕ} (f : Fin ν → ℝ) :
    ∏ i, CircleMethod.stdExp (f i) = CircleMethod.stdExp (∑ i, f i) := by
  have h : ∀ s : Finset (Fin ν),
      ∏ i ∈ s, CircleMethod.stdExp (f i) = CircleMethod.stdExp (∑ i ∈ s, f i) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, CircleMethod.stdExp_add]
  exact h Finset.univ

/-- Orthogonality relation $r_\nu(N) = \int_0^1 S(\alpha; N)^\nu e(-\alpha N)\,d\alpha$ for
$\nu, N \in \mathbb{N}$ (in particular $N \ge 1$). -/
theorem sqfreeRepCount_eq_integral (ν N : ℕ) :
    (sqfreeRepCount ν N : ℂ) =
      ∫ α in (0 : ℝ)..1, sqfreeExpSum α N ^ ν * CircleMethod.stdExp (-α * N) := by
  have hfloor : ⌊(N : ℝ)⌋₊ = N := Nat.floor_natCast N
  have hexpand : ∀ α : ℝ,
      sqfreeExpSum α N ^ ν * CircleMethod.stdExp (-α * N) =
        ∑ n ∈ Fintype.piFinset (fun _ : Fin ν ↦ Finset.Icc 1 N),
          (∏ i, (μ (n i) : ℂ) ^ 2) *
            CircleMethod.stdExp (α * ((((∑ i, n i : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ)) := fun α ↦ by
    rw [sqfreeExpSum_def, hfloor, Finset.sum_pow', Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.prod_mul_distrib, mul_assoc, prod_stdExp_eq_stdExp_sum, ← CircleMethod.stdExp_add]
    congr 2; rw [← Finset.mul_sum]; push_cast; ring
  simp_rw [hexpand]
  have hint : ∀ n ∈ Fintype.piFinset (fun _ : Fin ν ↦ Finset.Icc 1 N),
      IntervalIntegrable (fun α : ℝ ↦
        (∏ i, (μ (n i) : ℂ) ^ 2) *
          CircleMethod.stdExp (α * ((((∑ i, n i : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ)))
        MeasureTheory.volume 0 1 := fun _ _ ↦
    (continuous_const.mul (CircleMethod.continuous_stdExp.comp
      (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_finsetSum hint]
  simp_rw [intervalIntegral.integral_const_mul, integral_stdExp_mul_int]
  rw [sqfreeRepCount_def, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hcast : (((∏ i, (μ (n i)).natAbs ^ 2 : ℕ) : ℂ)) = ∏ i, (μ (n i) : ℂ) ^ 2 := by
    push_cast; refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h1 : ((μ (n i)).natAbs : ℤ) ^ 2 = μ (n i) ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
    rw [← Int.cast_natCast, ← Int.cast_pow, h1, Int.cast_pow]
  rw [hcast]
  by_cases hsum : ∑ i, n i = N
  · rw [ite_eq_left hsum, ite_eq_left (by omega : ((∑ i, n i : ℕ) : ℤ) - (N : ℤ) = 0), mul_one]
  · rw [ite_eq_right hsum, ite_eq_right (by omega : ((∑ i, n i : ℕ) : ℤ) - (N : ℤ) ≠ 0), mul_zero]

/-- Summability of the reciprocal squares $\sum_{n \ge 1} 1 / n^2$. -/
theorem summable_inv_nat_sq : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
  hasSum_zeta_two.summable

/-- Summability of $\mu(n) / n^2$ restricted to any predicate $P : \mathbb{N} \to \mathrm{Prop}$. -/
theorem summable_moebius_div_sq_pred (P : ℕ → Prop) [DecidablePred P] :
    Summable (fun n : ℕ ↦ if n ≠ 0 ∧ P n then (μ n : ℝ) / (n : ℝ) ^ 2 else 0) :=
  Summable.of_norm_bounded (g := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) summable_inv_nat_sq fun n ↦ by
    split_ifs with h
    · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]
      exact div_le_div_of_nonneg_right (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one)
        (sq_nonneg _)
    · rw [norm_zero]; positivity

/-- Series evaluation $\sum_{n \ge 1} \mu(n) / n^2 = 6 / \pi^2$. -/
theorem hasSum_moebius_div_sq :
    HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (μ n : ℝ) / (n : ℝ) ^ 2) (6 / Real.pi ^ 2) := by
  have hmu : LSeriesSummable ↗μ 2 :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr (by norm_num)
  have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius (s := 2) (by norm_num)
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta (by norm_num), riemannZeta_two] at hmul
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hLmu : LSeries ↗μ 2 = 6 / (Real.pi : ℂ) ^ 2 := by
    apply mul_left_cancel₀ (show (Real.pi : ℂ) ^ 2 / 6 ≠ 0 by simp [Real.pi_ne_zero])
    rw [hmul]; field_simp [hpi]
  have hsumC : HasSum (fun n : ℕ ↦ LSeries.term ↗μ 2 n) (6 / (Real.pi : ℂ) ^ 2) :=
    hLmu ▸ hmu.LSeriesHasSum
  have hterm : ∀ n : ℕ, LSeries.term ↗μ 2 n =
      ((if n = 0 then (0 : ℝ) else (μ n : ℝ) / (n : ℝ) ^ 2 : ℝ) : ℂ) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn <;>
      [simp; (rw [LSeries.term_of_ne_zero hn, ite_eq_right hn]; norm_cast)]
  simp_rw [hterm] at hsumC
  have hre : ((6 / (Real.pi : ℂ) ^ 2).re) = 6 / Real.pi ^ 2 := by
    rw [show (6 / (Real.pi : ℂ) ^ 2) = ((6 / Real.pi ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  simpa only [Complex.reCLM_apply, Complex.ofReal_re, hre] using Complex.reCLM.hasSum hsumC

/-- Infinite-sum form $\sum'_{n} \mu(n) / n^2 = 6 / \pi^2$. -/
theorem tsum_moebius_div_sq :
    (∑' n : ℕ, if n = 0 then (0 : ℝ) else (μ n : ℝ) / (n : ℝ) ^ 2) = 6 / Real.pi ^ 2 :=
  hasSum_moebius_div_sq.tsum_eq

/-- Euler product $\prod_p (1 - 1 / p^2) = 6 / \pi^2$. -/
theorem hasProd_one_sub_inv_prime_sq :
    HasProd (fun p : Nat.Primes ↦ (1 : ℝ) - 1 / (p : ℝ) ^ 2) (6 / Real.pi ^ 2) := by
  have hz := riemannZeta_eulerProduct_hasProd (s := (2 : ℂ)) (by norm_num)
  rw [riemannZeta_two] at hz
  have hinv : Filter.Tendsto
      (fun s : Finset Nat.Primes ↦ (∏ p ∈ s, (1 - (p : ℂ) ^ (-2 : ℂ))⁻¹)⁻¹)
      Filter.atTop (nhds (((Real.pi : ℂ) ^ 2 / 6)⁻¹)) :=
    Filter.Tendsto.inv₀ hz (by simp [Real.pi_ne_zero])
  have hterm : ∀ s : Finset Nat.Primes, (∏ p ∈ s, (1 - (p : ℂ) ^ (-2 : ℂ))⁻¹)⁻¹ =
      ((∏ p ∈ s, ((1 : ℝ) - 1 / (p : ℝ) ^ 2) : ℝ) : ℂ) := fun s ↦ by
    rw [← Finset.prod_inv_distrib, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [inv_inv, show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg,
      Complex.cpow_natCast, ← one_div]
    push_cast; rfl
  have hval : ((Real.pi : ℂ) ^ 2 / 6)⁻¹ = ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [inv_div]; push_cast; rfl
  simp_rw [hterm, hval] at hinv
  have hcomp := Complex.continuous_re.continuousAt.tendsto.comp hinv
  rw [Complex.ofReal_re] at hcomp
  simpa [HasProd, Function.comp_def, -Complex.ofReal_prod] using hcomp

private lemma abs_tsum_moebius_div_sq_tail_le (P : ℕ → Prop) [DecidablePred P]
    {M : ℕ} (hM : 1 ≤ M) :
    |(∑' n : ℕ, if n ≠ 0 ∧ P n then (μ n : ℝ) / (n : ℝ) ^ 2 else 0) -
      ∑ d ∈ Finset.Icc 1 M, (if P d then (μ d : ℝ) / (d : ℝ) ^ 2 else 0)| ≤ 1 / (M : ℝ) := by
  let g : ℕ → ℝ := fun n ↦ if n ≠ 0 ∧ P n then (μ n : ℝ) / (n : ℝ) ^ 2 else 0
  have hg : Summable g := summable_moebius_div_sq_pred P
  rw [← hg.sum_add_tsum_nat_add (M + 1)]
  have hpref : ∑ d ∈ Finset.range (M + 1), g d =
      ∑ d ∈ Finset.Icc 1 M, (if P d then (μ d : ℝ) / (d : ℝ) ^ 2 else 0) := by
    rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.succ_pos M),
      Finset.sum_insert (by simp), show g 0 = 0 by simp [g], zero_add, Nat.succ_eq_add_one,
      show Finset.Ico (0 + 1) (M + 1) = Finset.Icc 1 M by rfl]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd; simp [g, Nat.ne_of_gt hd.1]
  rw [hpref, add_sub_cancel_left]
  have hg_shift : Summable (fun k ↦ g (k + (M + 1))) := hg.comp_injective (fun _ _ h ↦ by omega)
  have hsum_bd : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + (M + 1) : ℕ) : ℝ) ^ 2) :=
    summable_inv_nat_sq.comp_injective (fun _ _ h ↦ by omega)
  have hnorm : ∀ k : ℕ, ‖g (k + (M + 1))‖ ≤ (1 : ℝ) / ((k + (M + 1) : ℕ) : ℝ) ^ 2 := fun k ↦ by
    change |g (k + (M + 1))| ≤ _; dsimp [g]
    by_cases hp : k + (M + 1) ≠ 0 ∧ P (k + (M + 1))
    · rw [ite_eq_left hp, abs_div, abs_of_nonneg (sq_nonneg ((k + (M + 1) : ℕ) : ℝ))]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one) (sq_nonneg _)
    · rw [ite_eq_right hp, abs_zero]; positivity
  have htail : ∑' k : ℕ, (1 : ℝ) / ((k + (M + 1) : ℕ) : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
    refine hsum_bd.tsum_le_of_sum_range_le fun K ↦ ?_
    calc ∑ k ∈ Finset.range K, (1 : ℝ) / ((k + (M + 1) : ℕ) : ℝ) ^ 2
        ≤ ∑ k ∈ Finset.range K, (1 / ((k + M : ℕ) : ℝ) - 1 / ((k + 1 + M : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ by
            have hkm : (0 : ℝ) < (k + M : ℕ) := Nat.cast_pos.mpr (by omega)
            have hk1 : (0 : ℝ) < (k + 1 + M : ℕ) := Nat.cast_pos.mpr (by omega)
            rw [show 1 / ((k + M : ℕ) : ℝ) - 1 / ((k + 1 + M : ℕ) : ℝ) =
                1 / (((k + M : ℕ) : ℝ) * ((k + 1 + M : ℕ) : ℝ)) by
              field_simp [hkm.ne', hk1.ne']; push_cast; ring,
              show ((k + (M + 1) : ℕ) : ℝ) = ((k + 1 + M : ℕ) : ℝ) by
                exact_mod_cast (by omega : k + (M + 1) = k + 1 + M)]
            refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
            rw [sq]; exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast (by omega : k + M ≤ k + 1 + M)) hk1.le
      _ = 1 / (M : ℝ) - 1 / ((K + M : ℕ) : ℝ) := by
          simpa using Finset.sum_range_sub' (fun k ↦ 1 / ((k + M : ℕ) : ℝ)) K
      _ ≤ 1 / (M : ℝ) := sub_le_self _ (by positivity)
  exact (norm_tsum_le_tsum_norm hg_shift.norm).trans
    ((hg_shift.norm.tsum_le_tsum hnorm hsum_bd).trans htail)

/-- Uniform bound $\bigl|\sum_{n \ge 1, P(n)} \mu(n) / n^2\bigr| \le 2$. -/
theorem abs_tsum_moebius_div_sq_pred_le (P : ℕ → Prop) [DecidablePred P] :
    |∑' n : ℕ, if n ≠ 0 ∧ P n then (μ n : ℝ) / (n : ℝ) ^ 2 else 0| ≤ 2 := by
  have hpi : Real.pi ^ 2 / 6 ≤ 2 := by have := Real.pi_lt_d2; nlinarith [Real.pi_pos]
  have h1 := summable_moebius_div_sq_pred P
  calc |∑' n : ℕ, if n ≠ 0 ∧ P n then (μ n : ℝ) / (n : ℝ) ^ 2 else 0|
      ≤ ∑' n : ℕ, ‖if n ≠ 0 ∧ P n then (μ n : ℝ) / (n : ℝ) ^ 2 else 0‖ :=
        norm_tsum_le_tsum_norm h1.norm
    _ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := h1.norm.tsum_le_tsum (fun n ↦ by
        rw [Real.norm_eq_abs]; split_ifs
        · rw [abs_div, abs_of_nonneg (sq_nonneg ((n : ℝ)))]
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one) (sq_nonneg _)
        · rw [abs_zero]; positivity) summable_inv_nat_sq
    _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
    _ ≤ 2 := hpi

/-- Quantitative estimate $\bigl|\sum_{d \le \sqrt{N/c}, P(d)} \mu(d)\lfloor N / (cd^2) \rfloor
- \frac{N}{c}\sum_{d \ge 1, P(d)} \mu(d)/d^2\bigr| \le 3\sqrt{N/c}$ for $0 < c \le N$. -/
theorem abs_sum_Icc_moebius_floor_div_sub_le (P : ℕ → Prop) [DecidablePred P]
    {N c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ N) :
    |(∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt (N / c)⌋₊).filter P,
        (μ d : ℝ) * (⌊N / (c * (d : ℝ) ^ 2)⌋₊ : ℝ)) -
      (N / c) * ∑' d : ℕ, (if d ≠ 0 ∧ P d then (μ d : ℝ) / (d : ℝ) ^ 2 else 0)| ≤
      3 * Real.sqrt (N / c) := by
  have hy1 : 1 ≤ N / c := (one_le_div hc_pos).mpr hc_le
  have hy0 : 0 ≤ N / c := zero_le_one.trans hy1
  let y : ℝ := N / c
  let M : ℕ := ⌊Real.sqrt y⌋₊
  have hM : 1 ≤ M := Nat.floor_pos.mpr (Real.one_le_sqrt.mpr hy1)
  have hM_le : (M : ℝ) ≤ Real.sqrt y := Nat.floor_le (Real.sqrt_nonneg y)
  have hsqrt_lt : Real.sqrt y < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1M : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM_ge : Real.sqrt y / 2 ≤ (M : ℝ) := by linarith
  simp_rw [show ∀ d : ℕ, N / (c * (d : ℝ) ^ 2) = y / (d : ℝ) ^ 2 from fun d ↦ by
    dsimp [y]; rw [div_div]]
  have hsplit :
      (∑ d ∈ (Finset.Icc 1 M).filter P, (μ d : ℝ) * (⌊y / (d : ℝ) ^ 2⌋₊ : ℝ)) -
        y * ∑' d : ℕ, (if d ≠ 0 ∧ P d then (μ d : ℝ) / (d : ℝ) ^ 2 else 0) =
        (∑ d ∈ (Finset.Icc 1 M).filter P,
          (μ d : ℝ) * ((⌊y / (d : ℝ) ^ 2⌋₊ : ℝ) - y / (d : ℝ) ^ 2)) +
        y * ((∑ d ∈ Finset.Icc 1 M, if P d then (μ d : ℝ) / (d : ℝ) ^ 2 else 0) -
          ∑' d : ℕ, (if d ≠ 0 ∧ P d then (μ d : ℝ) / (d : ℝ) ^ 2 else 0)) := by
    simp only [Finset.sum_filter, mul_sub, Finset.mul_sum]
    rw [sub_eq_add_neg]; conv_rhs => rw [sub_eq_add_neg]
    rw [← add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ by split_ifs <;> ring
  have hround : |∑ d ∈ (Finset.Icc 1 M).filter P,
      (μ d : ℝ) * ((⌊y / (d : ℝ) ^ 2⌋₊ : ℝ) - y / (d : ℝ) ^ 2)| ≤ Real.sqrt y := by
    calc |_| ≤ ∑ d ∈ (Finset.Icc 1 M).filter P,
          |(μ d : ℝ) * ((⌊y / (d : ℝ) ^ 2⌋₊ : ℝ) - y / (d : ℝ) ^ 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ (Finset.Icc 1 M).filter P, (1 : ℝ) := Finset.sum_le_sum fun d _ ↦ by
          have hmu : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          have h1 : (⌊y / (d : ℝ) ^ 2⌋₊ : ℝ) ≤ y / (d : ℝ) ^ 2 :=
            Nat.floor_le (div_nonneg hy0 (sq_nonneg _))
          have h2 : y / (d : ℝ) ^ 2 < (⌊y / (d : ℝ) ^ 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          exact abs_mul_le_of_le_one hmu (abs_le.mpr ⟨by linarith, by linarith⟩)
      _ ≤ (M : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
          exact (Finset.card_filter_le _ _).trans (by simp)
      _ ≤ Real.sqrt y := hM_le
  have htail := abs_tsum_moebius_div_sq_tail_le P hM
  rw [abs_sub_comm] at htail
  have hsq_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr (by linarith)
  have h1 : 1 / (M : ℝ) ≤ 2 / Real.sqrt y := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hM) hsq_pos]; linarith
  have hdiv : y / Real.sqrt y = Real.sqrt y :=
    (div_eq_iff hsq_pos.ne').mpr (Real.mul_self_sqrt hy0).symm
  have htail2 : |y * ((∑ d ∈ Finset.Icc 1 M, if P d then (μ d : ℝ) / (d : ℝ) ^ 2 else 0) -
      ∑' d : ℕ, (if d ≠ 0 ∧ P d then (μ d : ℝ) / (d : ℝ) ^ 2 else 0))| ≤ 2 * Real.sqrt y := by
    rw [abs_mul, abs_of_nonneg hy0]
    calc y * |_| ≤ y * (2 / Real.sqrt y) := mul_le_mul_of_nonneg_left (htail.trans h1) hy0
      _ = 2 * (y / Real.sqrt y) := by ring
      _ = 2 * Real.sqrt y := by rw [hdiv]
  change |∑ d ∈ (Finset.Icc 1 M).filter P, _ - y * _| ≤ 3 * Real.sqrt y
  rw [hsplit]; exact (abs_add_le _ _).trans (by linarith)

/-- Squarefree counting estimate $\bigl|\sum_{n \le y} \mu^2(n) - \frac{6}{\pi^2} y\bigr|
\le C y^{1/2}$ for $y \ge 1$. -/
theorem exists_sqfreeCount_sub_le_sqrt :
    ∃ C > 0, ∀ y : ℝ, 1 ≤ y →
      |(∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2)) - (6 / Real.pi ^ 2) * y| ≤
        C * Real.sqrt y := by
  refine ⟨3, by norm_num, fun y hy ↦ ?_⟩
  have hcount : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℝ) ^ 2) =
      ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt (y / 1)⌋₊).filter (fun _ ↦ True),
        (μ d : ℝ) * (⌊y / (1 * (d : ℝ) ^ 2)⌋₊ : ℝ) := by
    have heq := sqfreeExpSum_eq_sum_moebius_mul_geom 0 (zero_le_one.trans hy)
    simp only [sqfreeExpSum_def, zero_mul, CircleMethod.stdExp_zero, mul_one,
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_one] at heq
    have heq_ofReal : (((∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 : ℝ) : ℂ)) =
        (((∑ d ∈ Finset.Icc 1 ⌊Real.sqrt y⌋₊,
          (μ d : ℝ) * (⌊y / (d : ℝ) ^ 2⌋₊ : ℝ) : ℝ) : ℂ)) := by push_cast; exact heq
    simpa [one_mul, div_one, Finset.filter_true] using Complex.ofReal_inj.mp heq_ofReal
  have htsum_eq : (∑' d : ℕ, if d ≠ 0 ∧ True then (μ d : ℝ) / (d : ℝ) ^ 2 else 0) =
      6 / Real.pi ^ 2 := by
    rw [← tsum_moebius_div_sq]; congr 1; ext n; by_cases hn : n = 0 <;> simp [hn]
  have hbd := abs_sum_Icc_moebius_floor_div_sub_le (fun _ ↦ True) (N := y) (c := 1) zero_lt_one hy
  rw [div_one, htsum_eq, mul_comm y _] at hbd
  simpa [hcount] using hbd

end ClassicalIdentities

/-! ### Section 2 character and Gauss sum definitions -/

section QuadChars

/-- Quadratic product character $\chi_{pp'}(n) := \bigl(\frac{n}{p}\bigr)\bigl(\frac{n}{p'}\bigr)$,
realized via Jacobi symbols so no `Fact` instance is required at use sites. -/
def quadProdChar (p p' : ℕ) (n : ℤ) : ℤ := jacobiSym n p * jacobiSym n p'

/-- Definitional equality for `quadProdChar`. -/
theorem quadProdChar_def (p p' : ℕ) (n : ℤ) :
    quadProdChar p p' n = jacobiSym n p * jacobiSym n p' := by rfl

/-- Identification of `quadProdChar` with the product of Legendre symbols when `[Fact p.Prime]`
and `[Fact p'.Prime]` are available. -/
@[simp, grind =]
theorem quadProdChar_eq_legendreSym (p p' : ℕ) [Fact p.Prime] [Fact p'.Prime] (n : ℤ) :
    quadProdChar p p' n = legendreSym p n * legendreSym p' n := by
  rw [quadProdChar_def, jacobiSym.legendreSym.to_jacobiSym, jacobiSym.legendreSym.to_jacobiSym]

/-- Identification of `quadProdChar` with Legendre symbols from explicit primality proofs. -/
theorem quadProdChar_of_prime {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime) (n : ℤ) :
    quadProdChar p p' n = (@legendreSym p ⟨hp⟩ n) * (@legendreSym p' ⟨hp'⟩ n) := by
  have : Fact p.Prime := ⟨hp⟩; have : Fact p'.Prime := ⟨hp'⟩
  exact quadProdChar_eq_legendreSym p p' n

/-- When $p, p' \ne 0$, `quadProdChar p p' n` equals `jacobiSym n (p * p')`. -/
theorem quadProdChar_eq_jacobiSym_mul {p p' : ℕ} (hp : p ≠ 0) (hp' : p' ≠ 0) (n : ℤ) :
    quadProdChar p p' n = jacobiSym n (p * p') := (jacobiSym.mul_right' n hp hp').symm

/-- Multiplicativity of `quadProdChar p p'` in the integer argument. -/
theorem quadProdChar_mul (p p' : ℕ) (a b : ℤ) :
    quadProdChar p p' (a * b) = quadProdChar p p' a * quadProdChar p p' b := by
  simp only [quadProdChar_def, jacobiSym.mul_left]; ring

/-- Periodicity of `quadProdChar p p'` modulo $p p'$ when $p, p' \ne 0$. -/
theorem quadProdChar_mod {p p' : ℕ} (hp : p ≠ 0) (hp' : p' ≠ 0) (n : ℤ) :
    quadProdChar p p' n = quadProdChar p p' (n % ((p * p' : ℕ) : ℤ)) := by
  rw [quadProdChar_eq_jacobiSym_mul hp hp', jacobiSym.mod_left,
    ← quadProdChar_eq_jacobiSym_mul hp hp']

/-- `quadProdChar p p' n` takes values in $\{0, 1, -1\}$. -/
theorem quadProdChar_trichotomy (p p' : ℕ) (n : ℤ) :
    quadProdChar p p' n = 0 ∨ quadProdChar p p' n = 1 ∨ quadProdChar p p' n = -1 := by
  rcases jacobiSym.trichotomy n p with h1 | h1 | h1 <;>
    rcases jacobiSym.trichotomy n p' with h2 | h2 | h2 <;>
    simp [quadProdChar_def, h1, h2]

/-- Upper bound $| \chi_{pp'}(n) | \le 1$ in $\mathbb{C}$. -/
theorem norm_quadProdChar_le_one (p p' : ℕ) (n : ℤ) : ‖(quadProdChar p p' n : ℂ)‖ ≤ 1 := by
  rcases quadProdChar_trichotomy p p' n with h | h | h <;> simp [h]

/-- Square bound $\chi_{pp'}(n)^2 \le 1$. -/
theorem quadProdChar_sq_le_one (p p' : ℕ) (n : ℤ) : (quadProdChar p p' n) ^ 2 ≤ 1 := by
  rcases quadProdChar_trichotomy p p' n with h | h | h <;> simp [h]

/-- Benchmark check: $11 \equiv 2 \pmod 3$ and $11 \equiv 1 \pmod 5$ gives $\chi_{15}(11) = -1$,
witnessing non-principality. -/
theorem quadProdChar_three_five_eleven : quadProdChar 3 5 11 = -1 := by
  rw [quadProdChar_def, jacobiSym.mod_left 11 3, jacobiSym.mod_left 11 5]
  norm_num [jacobiSym.at_two (by decide : Odd 3)]

/-- Bundled `DirichletCharacter ℂ (p * p')` realizing `quadProdChar p p'` when $p, p' \ne 0$. -/
noncomputable def quadProdDirichletChar {p p' : ℕ} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    DirichletCharacter ℂ (p * p') where
  toFun x := (quadProdChar p p' (x.val : ℤ) : ℂ)
  map_one' := by
    have : NeZero (p * p') := ⟨mul_ne_zero hp hp'⟩
    by_cases h1 : p * p' = 1
    · rcases p with _ | _ | p <;> rcases p' with _ | _ | p' <;> simp_all [quadProdChar_def]
    · simp [ZMod.val_one'' h1, quadProdChar_def]
  map_mul' x y := by
    have : NeZero (p * p') := ⟨mul_ne_zero hp hp'⟩
    rw [ZMod.val_mul, Int.natCast_emod, Int.natCast_mul, ← quadProdChar_mod hp hp',
      quadProdChar_mul, Int.cast_mul]
  map_nonunit' x hx := by
    have : NeZero (p * p') := ⟨mul_ne_zero hp hp'⟩
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime] at hx
    have hx_nc : ¬ Int.gcd (x.val : ℤ) ((p : ℤ) * (p' : ℤ)) = 1 := by
      rw [← Nat.cast_mul, Int.gcd_natCast_natCast]; exact hx
    rw [quadProdChar_eq_jacobiSym_mul hp hp', jacobiSym.eq_zero_iff_not_coprime.mpr hx_nc,
      Int.cast_zero]

/-- Evaluation of `quadProdDirichletChar` on integers agrees everywhere with `quadProdChar`. -/
@[simp, grind =]
theorem quadProdDirichletChar_apply_intCast {p p' : ℕ} (hp : p ≠ 0) (hp' : p' ≠ 0) (n : ℤ) :
    quadProdDirichletChar hp hp' n = (quadProdChar p p' n : ℂ) := by
  have : NeZero (p * p') := ⟨mul_ne_zero hp hp'⟩
  change (quadProdChar p p' (((n : ZMod (p * p')).val : ℕ) : ℤ) : ℂ) = (quadProdChar p p' n : ℂ)
  rw [ZMod.val_intCast, ← quadProdChar_mod hp hp']

/-- `quadProdDirichletChar` is a quadratic character. -/
theorem isQuadratic_quadProdDirichletChar {p p' : ℕ} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    (quadProdDirichletChar hp hp').IsQuadratic := fun x ↦ by
  have : NeZero (p * p') := ⟨mul_ne_zero hp hp'⟩
  change (quadProdChar p p' (x.val : ℤ) : ℂ) = 0 ∨ (quadProdChar p p' (x.val : ℤ) : ℂ) = 1 ∨
    (quadProdChar p p' (x.val : ℤ) : ℂ) = -1
  rcases quadProdChar_trichotomy p p' (x.val : ℤ) with h | h | h
  · left; exact_mod_cast h
  · right; left; exact_mod_cast h
  · right; right; exact_mod_cast h

/-- For distinct odd primes $p \ne p'$, `quadProdDirichletChar` is a primitive Dirichlet character
modulo $p p'$. -/
theorem isPrimitive_quadProdDirichletChar {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime)
    (hp_odd : Odd p) (hp'_odd : Odd p') (hne : p ≠ p') :
    (quadProdDirichletChar hp.ne_zero hp'.ne_zero).IsPrimitive := by
  have : Fact p.Prime := ⟨hp⟩; have : Fact p'.Prime := ⟨hp'⟩
  have : NeZero (p * p') := ⟨mul_ne_zero hp.ne_zero hp'.ne_zero⟩
  let χ₁ : DirichletCharacter ℂ p := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  let χ₂ : DirichletCharacter ℂ p' := (quadraticChar (ZMod p')).ringHomComp (Int.castRingHom ℂ)
  let ψ₁ : DirichletCharacter ℂ (p * p') :=
    DirichletCharacter.changeLevel (Nat.dvd_mul_right p p') χ₁
  let ψ₂ : DirichletCharacter ℂ (p * p') :=
    DirichletCharacter.changeLevel (Nat.dvd_mul_left p' p) χ₂
  have heq : quadProdDirichletChar hp.ne_zero hp'.ne_zero = ψ₁ * ψ₂ := by
    ext x
    have hcop : IsCoprime ((x : ZMod (p * p')).val : ℤ) ((p * p' : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (ZMod.val_coe_unit_coprime x)
    rw [MulChar.mul_apply, ← ZMod.natCast_zmod_val (x : ZMod (p * p')),
      ← Int.cast_natCast (x : ZMod (p * p')).val,
      quadProdDirichletChar_apply_intCast, quadProdChar_eq_legendreSym]
    have hψ₁ : ψ₁ ((x : ZMod (p * p')).val : ℤ) = (legendreSym p (x : ZMod (p * p')).val : ℂ) := by
      dsimp [ψ₁, χ₁]
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hcop, MulChar.ringHomComp_apply]
      simp [legendreSym]
    have hψ₂ : ψ₂ ((x : ZMod (p * p')).val : ℤ) =
        (legendreSym p' (x : ZMod (p * p')).val : ℂ) := by
      dsimp [ψ₂, χ₂]
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hcop, MulChar.ringHomComp_apply]
      simp [legendreSym]
    rw [hψ₁, hψ₂]; push_cast; rfl
  have hp2 : p ≠ 2 := fun h ↦ by subst h; exact absurd hp_odd (by decide)
  have hp'2 : p' ≠ 2 := fun h ↦ by subst h; exact absurd hp'_odd (by decide)
  have hcond1 : ψ₁.conductor = p :=
    DirichletCharacter.conductor_changeLevel_quadraticChar (R := ℂ) (by simp) hp2
      (Nat.dvd_mul_right p p')
  have hcond2 : ψ₂.conductor = p' :=
    DirichletCharacter.conductor_changeLevel_quadraticChar (R := ℂ) (by simp) hp'2
      (Nat.dvd_mul_left p' p)
  have hcop : Nat.Coprime ψ₁.conductor ψ₂.conductor := by
    rw [hcond1, hcond2]; exact (Nat.coprime_primes hp hp').mpr hne
  rw [DirichletCharacter.isPrimitive_def, heq,
    DirichletCharacter.conductor_mul_of_coprime hcop, hcond1, hcond2]

/-- For distinct odd primes $p \ne p'$, `quadProdDirichletChar` is non-principal. -/
theorem quadProdDirichletChar_ne_one {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime)
    (hp_odd : Odd p) (hp'_odd : Odd p') (hne : p ≠ p') :
    quadProdDirichletChar hp.ne_zero hp'.ne_zero ≠ 1 := by
  have : NeZero (p * p') := ⟨mul_ne_zero hp.ne_zero hp'.ne_zero⟩
  rw [ne_eq, (isPrimitive_quadProdDirichletChar hp hp' hp_odd hp'_odd hne).eq_one_iff]
  have hp3 : 3 ≤ p := by
    rcases Nat.Prime.eq_two_or_odd hp with h2 | _
    · exfalso; subst h2; exact absurd hp_odd (by decide)
    · have := hp.two_le; omega
  have hp'3 : 3 ≤ p' := by
    rcases Nat.Prime.eq_two_or_odd hp' with h2 | _
    · exfalso; subst h2; exact absurd hp'_odd (by decide)
    · have := hp'.two_le; omega
  nlinarith

/-- Pólya–Vinogradov inequality directly for `quadProdChar p p'` when $p \ne p'$ are odd
primes. -/
theorem norm_sum_Ioc_quadProdChar_le {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime)
    (hp_odd : Odd p) (hp'_odd : Odd p') (hne : p ≠ p') (A B : ℤ) :
    ‖∑ n ∈ Finset.Ioc A B, (quadProdChar p p' n : ℂ)‖ ≤
      Real.sqrt ((p * p' : ℕ) : ℝ) * (1 + Real.log ((p * p' : ℕ) : ℝ)) := by
  have hprim := isPrimitive_quadProdDirichletChar hp hp' hp_odd hp'_odd hne
  have h2 : 2 ≤ p * p' := by nlinarith [hp.two_le, hp'.two_le]
  simpa [quadProdDirichletChar_apply_intCast] using
    hprim.norm_sum_Ioc_le_polyaVinogradov h2 A B

/-- Gauss sum $G_{pp'}(t) = \sum_{u \bmod pp'} \chi_{pp'}(u)\, e(tu / (pp'))$ attached to the
quadratic product character. -/
noncomputable def gaussSumQuadProd (p p' : ℕ) (t : ℤ) : ℂ :=
  ∑ u ∈ Finset.range (p * p'),
    (quadProdChar p p' u : ℂ) * CircleMethod.stdExp ((t : ℝ) * u / ((p * p' : ℕ) : ℝ))

/-- Definitional equality for `gaussSumQuadProd`. -/
theorem gaussSumQuadProd_def (p p' : ℕ) (t : ℤ) :
    gaussSumQuadProd p p' t = ∑ u ∈ Finset.range (p * p'),
      (quadProdChar p p' u : ℂ) * CircleMethod.stdExp ((t : ℝ) * u / ((p * p' : ℕ) : ℝ)) := by rfl

/-- Periodicity of `gaussSumQuadProd p p'` in $t$ modulo $p p'$. -/
theorem gaussSumQuadProd_add_mul (p p' : ℕ) (t k : ℤ) :
    gaussSumQuadProd p p' (t + k * ((p * p' : ℕ) : ℤ)) = gaussSumQuadProd p p' t := by
  rcases eq_or_ne (p * p') 0 with h0 | hne
  · simp [gaussSumQuadProd_def, h0]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (left_ne_zero_of_mul hne)
  have hp'0 : (p' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (right_ne_zero_of_mul hne)
  simp only [gaussSumQuadProd_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1
  rw [show ((t + k * ((p * p' : ℕ) : ℤ) : ℤ) : ℝ) * u / ((p * p' : ℕ) : ℝ) =
      (t : ℝ) * u / ((p * p' : ℕ) : ℝ) + ((k * (u : ℤ) : ℤ) : ℝ) by
    push_cast; field_simp [hp0, hp'0], CircleMethod.stdExp_add_intCast]

/-- Bridge expressing `gaussSumQuadProd p p' t` as the Mathlib `gaussSum` of
`quadProdDirichletChar` against the shifted primitive additive character `ZMod.stdAddChar`. -/
theorem gaussSumQuadProd_eq_gaussSum {p p' : ℕ} [NeZero p] [NeZero p'] (t : ℤ) :
    gaussSumQuadProd p p' t =
      gaussSum (quadProdDirichletChar (NeZero.ne p) (NeZero.ne p'))
        (ZMod.stdAddChar.mulShift (t : ZMod (p * p'))) := by
  rw [gaussSumQuadProd_def]; dsimp [gaussSum]
  refine Finset.sum_nbij' (fun u ↦ (u : ZMod (p * p'))) ZMod.val
    (fun _ _ ↦ Finset.mem_univ _) (fun u _ ↦ Finset.mem_range.mpr u.val_lt)
    (fun u hu ↦ ZMod.val_natCast_of_lt (Finset.mem_range.mp hu))
    (fun u _ ↦ ZMod.natCast_zmod_val u) fun u _ ↦ ?_
  have hchi : quadProdDirichletChar (NeZero.ne p) (NeZero.ne p') (u : ZMod (p * p')) =
      (quadProdChar p p' u : ℂ) := by
    simpa using quadProdDirichletChar_apply_intCast (NeZero.ne p) (NeZero.ne p') (u : ℤ)
  have hadd : ZMod.stdAddChar ((t : ZMod (p * p')) * (u : ZMod (p * p'))) =
      CircleMethod.stdExp ((t : ℝ) * u / ((p * p' : ℕ) : ℝ)) := by
    rw [← Int.cast_natCast u, ← Int.cast_mul,
      ← CircleMethod.stdExp_div_eq_stdAddChar (q := p * p') (t * (u : ℤ))]
    congr 1; push_cast; ring
  rw [hchi, hadd]

end QuadChars

end Papers.arxiv_2609_03961
