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

public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import PaperLib.NumberTheory.Farey.Dissection
public import Papers.arxiv_2609_03961.Defs

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Brüdern–Perelli Definitions, Farey Major-Arc Approximation, and Main Term

This module formalizes the Brüdern–Perelli smoothed exponential sum, multiplicative weight,
singular series, Farey dissection approximation, and major-arc main-term evaluation needed in
Section 6 (`sec:three`) of Nicolas Robles, Alexandru Zaharescu, and Dirk Zeindler, *On the
exponential sum over squarefree integers* (`arXiv:2609.03961v1`) in Lean with standard axioms:

- **Smoothed exponential sum**: `abelSqfreeExpSum` ($\tilde S(\alpha; N)$), $1$-periodicity,
  continuity, uniform bound $\|\tilde S(\alpha; N)\| \le N$, orthogonality integral for
  $e^{-1} r_\nu(N)$, and Laplace/partial-summation identity
  $\tilde S(\alpha; N) = \frac{1}{N} \int_0^\infty S(\alpha; x) e^{-x/N}\,dx$.
- **Multiplicative factor $G(q)$**: `bpMultG`, multiplicativity, sharp cube-free bound
  $|G(q_1 q_2^2)| \le \frac{\pi^2}{6 (q_1 q_2)^2}$, and $|G(q)| \le \frac{\pi^2}{6 q}$.
- **Singular series $\mathfrak{S}_3(N)$**: `singularSeriesLocalFactor`, `singularSeriesThree`,
  Euler product convergence, and exact identification with $\sum_{q=1}^\infty G(q)^3 c_q(-N)$.
- **Farey major-arc approximation and smoothing kernel**: `fareyCenter`, `majorArcApprox`
  ($\tilde S^*(\alpha; N)$), `majorArcDiscrepancy` ($\Xi(\alpha; N)$), pointwise arc bound,
  minor-arc bound $\|\tilde S^*(\alpha; N)\| \le 2 N / Q$, and the major-arc Fourier smoothing
  kernel evaluation $\int_{-\infty}^\infty (\frac{1}{N} - 2\pi i \beta)^{-3} e(-\beta N)\,d\beta =
  \frac{N^2}{2e}$.

## Main declarations

- `Papers.arxiv_2609_03961.abelSqfreeExpSum`,
  `Papers.arxiv_2609_03961.integral_abelSqfreeExpSum_pow_mul_stdExp`,
  `Papers.arxiv_2609_03961.abelSqfreeExpSum_eq_laplace_integral`
- `Papers.arxiv_2609_03961.bpMultG`, `Papers.arxiv_2609_03961.cubeFreePart₁`,
  `Papers.arxiv_2609_03961.cubeFreePart₂`, `Papers.arxiv_2609_03961.cubeFreePart₁_pos`,
  `Papers.arxiv_2609_03961.cubeFreePart₂_pos`,
  `Papers.arxiv_2609_03961.abs_bpMultG_le_cubeFree`,
  `Papers.arxiv_2609_03961.abs_bpMultG_le`
- `Papers.arxiv_2609_03961.singularSeriesThree`,
  `Papers.arxiv_2609_03961.hasSum_bpMultG_pow_three_mul_intRamanujanSum`
- `Papers.arxiv_2609_03961.fareyCenter`, `Papers.arxiv_2609_03961.majorArcApprox`,
  `Papers.arxiv_2609_03961.majorArcDiscrepancy`,
  `Papers.arxiv_2609_03961.norm_majorArcApprox_le_on_arc`,
  `Papers.arxiv_2609_03961.norm_majorArcApprox_le_of_mem_minorArcs`,
  `Papers.arxiv_2609_03961.intervalIntegrable_majorArcApprox`,
  `Papers.arxiv_2609_03961.intervalIntegrable_majorArcApprox_pow_mul_stdExp`,
  `Papers.arxiv_2609_03961.integral_inv_sub_two_pi_mul_I_cube_mul_stdExp`

## Source correspondence

- `squarefree_rzz_arxiv.tex` (Section 6, `sec:three`):
  - `eq:S-def`, `eq:S-tilde`: `abelSqfreeExpSum`, `integral_abelSqfreeExpSum_pow_mul_stdExp`,
    `abelSqfreeExpSum_eq_laplace_integral`.
  - `eq:G-bound`: `bpMultG`, `abs_bpMultG_le_cubeFree`, `abs_bpMultG_le`.
  - `eq:S-star`, `eq:S-star-bound`: `fareyCenter`, `majorArcApprox`, `majorArcDiscrepancy`,
    `norm_majorArcApprox_le_on_arc`.
  - Minor-arc bound on $\tilde S^*$: `norm_majorArcApprox_le_of_mem_minorArcs`.
  - `eq:singular-series`: `singularSeriesThree`,
    `hasSum_bpMultG_pow_three_mul_intRamanujanSum`.
  - Major-arc Fourier kernel evaluation: `integral_inv_sub_two_pi_mul_I_cube_mul_stdExp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_03961

open Complex Filter MeasureTheory Real Set
open scoped ArithmeticFunction.Moebius BigOperators FourierTransform Topology

/-! ### Smoothed exponential sum `abelSqfreeExpSum` -/

section AbelExpSum

/-- Abel-smoothed exponential sum over squarefree integers
$\tilde S(\alpha; N) = \sum_{n \ge 1} e^{-n/N} \mu(n)^2 e(\alpha n)$, guarded to $0$ for
$N \le 0$. -/
noncomputable def abelSqfreeExpSum (α N : ℝ) : ℂ :=
  if 0 < N then
    ∑' n : ℕ, (Real.exp (-(n : ℝ) / N) : ℂ) * ((μ n : ℂ) ^ 2) * CircleMethod.stdExp (α * n)
  else 0

/-- Definitional equality for `abelSqfreeExpSum`. -/
theorem abelSqfreeExpSum_def (α N : ℝ) :
    abelSqfreeExpSum α N =
      if 0 < N then
        ∑' n : ℕ, (Real.exp (-(n : ℝ) / N) : ℂ) * ((μ n : ℂ) ^ 2) * CircleMethod.stdExp (α * n)
      else 0 := by rfl

/-- Evaluation of `abelSqfreeExpSum` for $N \le 0$. -/
@[simp, grind =]
theorem abelSqfreeExpSum_of_nonpos (α : ℝ) {N : ℝ} (hN : N ≤ 0) :
    abelSqfreeExpSum α N = 0 := by
  simp [abelSqfreeExpSum_def, not_lt.mpr hN]

private lemma norm_abelTerm_le (α N : ℝ) (n : ℕ) :
    ‖(Real.exp (-(n : ℝ) / N) : ℂ) * ((μ n : ℂ) ^ 2) * CircleMethod.stdExp (α * n)‖ ≤
      (Real.exp (-(1 : ℝ) / N)) ^ n := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    CircleMethod.norm_stdExp, mul_one, norm_pow]
  have hmu : ‖(μ n : ℂ)‖ ≤ 1 := by
    simpa using (Int.cast_le (R := ℝ)).mpr (ArithmeticFunction.abs_moebius_le_one (n := n))
  have hmu2 : ‖(μ n : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (μ n : ℂ)]
  rw [show Real.exp (-(n : ℝ) / N) = (Real.exp (-(1 : ℝ) / N)) ^ n by
    rw [← Real.exp_nat_mul]; congr 1; ring]
  exact mul_le_of_le_one_right (pow_nonneg (Real.exp_pos _).le n) hmu2

/-- Summability of the defining series of `abelSqfreeExpSum` for $N > 0$. -/
theorem summable_abelSqfreeExpSum_term (α : ℝ) {N : ℝ} (hN : 0 < N) :
    Summable fun n : ℕ ↦
      (Real.exp (-(n : ℝ) / N) : ℂ) * ((μ n : ℂ) ^ 2) * CircleMethod.stdExp (α * n) :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos neg_one_lt_zero hN))).of_norm_bounded
    (norm_abelTerm_le α N)

/-- Integer-translation invariance of `abelSqfreeExpSum` in $\alpha$. -/
@[simp, grind =]
theorem abelSqfreeExpSum_add_intCast (α N : ℝ) (m : ℤ) :
    abelSqfreeExpSum (α + m) N = abelSqfreeExpSum α N := by
  by_cases hN : 0 < N
  · simp only [abelSqfreeExpSum_def, hN, ↓reduceIte]
    refine tsum_congr fun n ↦ ?_
    rw [add_mul, show (m : ℝ) * n = ((m * n : ℤ) : ℝ) by push_cast; ring,
      CircleMethod.stdExp_add_intCast]
  · simp [abelSqfreeExpSum_def, hN]

/-- Unit-shift invariance $\tilde S(\alpha + 1; N) = \tilde S(\alpha; N)$. -/
@[simp, grind =]
theorem abelSqfreeExpSum_add_one (α N : ℝ) :
    abelSqfreeExpSum (α + 1) N = abelSqfreeExpSum α N := by
  simpa using abelSqfreeExpSum_add_intCast α N 1

/-- $1$-periodicity of `abelSqfreeExpSum` in $\alpha$. -/
theorem abelSqfreeExpSum_periodic (N : ℝ) : Function.Periodic (fun α ↦ abelSqfreeExpSum α N) 1 :=
  fun α ↦ abelSqfreeExpSum_add_one α N

/-- Continuity of $\alpha \mapsto \tilde S(\alpha; N)$. -/
theorem continuous_abelSqfreeExpSum (N : ℝ) : Continuous (fun α ↦ abelSqfreeExpSum α N) := by
  by_cases hN : 0 < N
  · have hsum : (fun α : ℝ ↦ abelSqfreeExpSum α N) = fun α ↦ ∑' n : ℕ,
        (Real.exp (-(n : ℝ) / N) : ℂ) * ((μ n : ℂ) ^ 2) * CircleMethod.stdExp (α * n) :=
      funext fun α ↦ by simp [abelSqfreeExpSum_def, hN]
    rw [hsum]
    refine continuous_tsum (fun n ↦ by fun_prop)
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos neg_one_lt_zero hN)))
      (fun n α ↦ norm_abelTerm_le α N n)
  · rw [show (fun α : ℝ ↦ abelSqfreeExpSum α N) = 0 from
      funext fun α ↦ by simp [abelSqfreeExpSum_def, hN]]
    exact continuous_zero

private lemma exp_neg_inv_div_one_sub_le {N : ℝ} (hN : 0 < N) :
    Real.exp (-(1 : ℝ) / N) / (1 - Real.exp (-(1 : ℝ) / N)) ≤ N := by
  set r : ℝ := Real.exp (-(1 : ℝ) / N)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos neg_one_lt_zero hN)
  have h1r : 1 / N ≤ 1 / r - 1 := by
    rw [show 1 / r = Real.exp (1 / N) by dsimp [r]; rw [one_div, ← Real.exp_neg]; congr 1; ring]
    linarith [Real.add_one_le_exp (1 / N)]
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1r hr_pos.le) hN.le
  rw [mul_sub, mul_one, show r * (1 / r) = 1 by field_simp [hr_pos.ne'],
    show N * (r * (1 / N)) = r by field_simp [hN.ne']] at hmul
  exact (div_le_iff₀ (sub_pos.mpr hr_lt)).mpr (by linarith)

private lemma sum_Icc_exp_neg_div_le {N : ℝ} (hN : 0 < N) (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, (Real.exp (-(1 : ℝ) / N)) ^ n ≤ N := by
  set r : ℝ := Real.exp (-(1 : ℝ) / N)
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos neg_one_lt_zero hN)
  have hgeom := (summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt)
  have h1 : ∑ n ∈ Finset.Icc 1 M, r ^ n = ∑ n ∈ Finset.range M, r ^ (n + 1) :=
    Finset.sum_bij (fun n _ ↦ n - 1)
      (fun n hn ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega))
      (fun a ha b hb h ↦ by
        have ha' := Finset.mem_Icc.mp ha
        have hb' := Finset.mem_Icc.mp hb
        omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
        by omega⟩)
      (fun n hn ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hn).1])
  have htsum : ∑' n : ℕ, r ^ (n + 1) = r / (1 - r) := by
    rw [show (fun n : ℕ ↦ r ^ (n + 1)) = fun n ↦ r * r ^ n from funext fun n ↦ by ring,
      tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt, div_eq_mul_inv]
    rfl
  have hle := hgeom.sum_le_tsum (Finset.range M) fun _ _ ↦ pow_nonneg (Real.exp_pos _).le _
  rw [← h1, htsum] at hle
  exact hle.trans (exp_neg_inv_div_one_sub_le hN)

/-- Uniform bound $\|\tilde S(\alpha; N)\| \le N$ for $N \ge 0$. -/
theorem norm_abelSqfreeExpSum_le (α : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    ‖abelSqfreeExpSum α N‖ ≤ N := by
  rcases eq_or_lt_of_le hN with rfl | hNpos
  · simp
  simp only [abelSqfreeExpSum_def, hNpos, ↓reduceIte]
  set r : ℝ := Real.exp (-(1 : ℝ) / N)
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos neg_one_lt_zero hNpos)
  have hsum := summable_abelSqfreeExpSum_term α hNpos
  rw [hsum.tsum_eq_zero_add]
  have h0 : (Real.exp (-(0 : ℝ) / N) : ℂ) * ((μ 0 : ℂ) ^ 2) *
      CircleMethod.stdExp (α * (0 : ℝ)) = 0 := by simp
  rw [show (Real.exp (-((0 : ℕ) : ℝ) / N) : ℂ) * ((μ 0 : ℂ) ^ 2) *
      CircleMethod.stdExp (α * ((0 : ℕ) : ℝ)) = 0 by simp, zero_add]
  have hsum_shift := (summable_nat_add_iff 1).mpr hsum
  have hgeom_shift := (summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt)
  have htsum_geom : ∑' n : ℕ, r ^ (n + 1) = r / (1 - r) := by
    rw [show (fun n : ℕ ↦ r ^ (n + 1)) = fun n ↦ r * r ^ n from funext fun n ↦ by ring,
      tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt, div_eq_mul_inv]
    rfl
  have h_bd : ∑' n : ℕ, r ^ (n + 1) ≤ N := htsum_geom ▸ exp_neg_inv_div_one_sub_le hNpos
  exact ((norm_tsum_le_tsum_norm hsum_shift.norm).trans
    (hsum_shift.norm.tsum_le_tsum (fun n ↦ norm_abelTerm_le α N (n + 1)) hgeom_shift)).trans h_bd

/-- Uniform bound $\|\tilde S(\alpha; N)\| \le N + 1$ for $N \ge 0$. -/
theorem norm_abelSqfreeExpSum_le_add_one (α : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    ‖abelSqfreeExpSum α N‖ ≤ N + 1 :=
  (norm_abelSqfreeExpSum_le α hN).trans (by linarith)

private lemma integral_stdExp_mul_int' (k : ℤ) :
    ∫ α in (0 : ℝ)..1, CircleMethod.stdExp (α * k) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · let c : ℂ := 2 * Real.pi * Complex.I * k
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ CircleMethod.stdExp (t * k) / c)
          (CircleMethod.stdExp (α * k)) α := fun α _ ↦ by
      refine ((HasDerivAt.scomp α (CircleMethod.hasDerivAt_stdExp (α * k))
        (by simpa using (hasDerivAt_id α).mul_const (k : ℝ))).div_const c).congr_deriv ?_
      rw [Complex.real_smul]; dsimp [c]; field_simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((CircleMethod.continuous_stdExp.comp (continuous_id.mul continuous_const)).intervalIntegrable
        0 1)]
    simp [hk]

private lemma prod_stdExp_eq_stdExp_sum' {ν : ℕ} (f : Fin ν → ℝ) :
    ∏ i, CircleMethod.stdExp (f i) = CircleMethod.stdExp (∑ i, f i) := by
  have h : ∀ s : Finset (Fin ν),
      ∏ i ∈ s, CircleMethod.stdExp (f i) = CircleMethod.stdExp (∑ i ∈ s, f i) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, CircleMethod.stdExp_add]
  exact h Finset.univ

/-- Orthogonality relation
$\int_0^1 \tilde S(\alpha; N)^\nu e(-\alpha N)\,d\alpha = e^{-1} r_\nu(N)$ for $\nu \in \mathbb{N}$
and positive integer $N \ge 1$. -/
theorem integral_abelSqfreeExpSum_pow_mul_stdExp (ν : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ∫ α in (0 : ℝ)..1, abelSqfreeExpSum α N ^ ν * CircleMethod.stdExp (-α * N) =
      (Real.exp (-1) : ℂ) * (sqfreeRepCount ν N : ℂ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let term : ℕ → ℝ → ℂ := fun n α ↦
    (Real.exp (-(n : ℝ) / N) : ℂ) * ((μ n : ℂ) ^ 2) * CircleMethod.stdExp (α * n)
  let S_part : ℕ → ℝ → ℂ := fun M α ↦ ∑ n ∈ Finset.Icc 1 M, term n α
  have hS_tendsto : ∀ α : ℝ, Tendsto (fun M ↦ S_part M α) atTop (𝓝 (abelSqfreeExpSum α N)) := by
    intro α
    simp only [abelSqfreeExpSum_def, hNpos, ↓reduceIte]
    refine ((summable_abelSqfreeExpSum_term α hNpos).hasSum.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)).congr fun M ↦ ?_
    have hr : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by ext k; simp; omega
    simp only [Function.comp_apply]
    rw [hr, Finset.sum_insert (by simp), show (Real.exp (-((0 : ℕ) : ℝ) / N) : ℂ) *
      ((μ 0 : ℂ) ^ 2) * CircleMethod.stdExp (α * ((0 : ℕ) : ℝ)) = 0 by simp, zero_add]
  have hS_norm : ∀ M : ℕ, ∀ α : ℝ, ‖S_part M α ^ ν * CircleMethod.stdExp (-α * N)‖ ≤
      (N : ℝ) ^ ν := fun M α ↦ by
    rw [norm_mul, CircleMethod.norm_stdExp, mul_one, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun n _ ↦ norm_abelTerm_le α N n)).trans
      (sum_Icc_exp_neg_div_le hNpos M)) ν
  have hS_int : ∀ M : ℕ, N ≤ M →
      ∫ α in (0 : ℝ)..1, S_part M α ^ ν * CircleMethod.stdExp (-α * N) =
        (Real.exp (-1) : ℂ) * (sqfreeRepCount ν N : ℂ) := fun M hNM ↦ by
    have hexp : ∀ α : ℝ, S_part M α ^ ν * CircleMethod.stdExp (-α * N) =
        ∑ n ∈ Fintype.piFinset (fun _ : Fin ν ↦ Finset.Icc 1 M),
          (Real.exp (-(∑ i, (n i : ℝ)) / N) : ℂ) * (∏ i, (μ (n i) : ℂ) ^ 2) *
            CircleMethod.stdExp (α * ((((∑ i, n i : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ)) := fun α ↦ by
      dsimp [S_part]; rw [Finset.sum_pow', Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hprod_term : ∏ i, term (n i) α =
          (Real.exp (-(∑ i, (n i : ℝ)) / N) : ℂ) * (∏ i, (μ (n i) : ℂ) ^ 2) *
            CircleMethod.stdExp (α * (∑ i, (n i : ℝ))) := by
        have h1 : ∏ i : Fin ν, (Real.exp (-(n i : ℝ) / N) : ℂ) =
            (Real.exp (-(∑ i, (n i : ℝ)) / N) : ℂ) := by
          rw [← Complex.ofReal_prod, ← Real.exp_sum]
          congr 2; simp only [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
        have h2 : ∏ i : Fin ν, CircleMethod.stdExp (α * (n i : ℝ)) =
            CircleMethod.stdExp (α * (∑ i, (n i : ℝ))) := by
          rw [prod_stdExp_eq_stdExp_sum', ← Finset.mul_sum]
        dsimp [term]
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, h1, h2]
      rw [hprod_term, mul_assoc ((Real.exp _ : ℂ) * _), ← CircleMethod.stdExp_add]
      congr 2; push_cast; ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum fun _ _ ↦
      Continuous.intervalIntegrable (by fun_prop) 0 1]
    simp_rw [intervalIntegral.integral_const_mul, integral_stdExp_mul_int']
    have hsplit : (Fintype.piFinset fun _ : Fin ν ↦ Finset.Icc 1 M).filter (fun n ↦ ∑ i, n i = N) =
        (Fintype.piFinset fun _ : Fin ν ↦ Finset.Icc 1 N).filter (fun n ↦ ∑ i, n i = N) := by
      ext n; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨fun ⟨hn, hsum⟩ ↦ ⟨fun i ↦ ⟨(hn i).1, hsum ▸ Finset.single_le_sum
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)⟩, hsum⟩,
        fun ⟨hn, hsum⟩ ↦ ⟨fun i ↦ ⟨(hn i).1, (hn i).2.trans hNM⟩, hsum⟩⟩
    have hsum_eq :
        ∑ n ∈ Fintype.piFinset (fun _ : Fin ν ↦ Finset.Icc 1 M),
          (Real.exp (-(∑ i, (n i : ℝ)) / N) : ℂ) * (∏ i, (μ (n i) : ℂ) ^ 2) *
            (if (((∑ i, n i : ℕ) : ℤ) - (N : ℤ)) = 0 then (1 : ℂ) else 0) =
        ∑ n ∈ (Fintype.piFinset fun _ : Fin ν ↦ Finset.Icc 1 M).filter (fun n ↦ ∑ i, n i = N),
          (Real.exp (-1) : ℂ) * (∏ i, (μ (n i) : ℂ) ^ 2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hsum : ∑ i, n i = N
      · have hsumR : -(∑ i : Fin ν, (n i : ℝ)) / N = -1 := by
          have hcast : ∑ i : Fin ν, (n i : ℝ) = (N : ℝ) := by exact_mod_cast hsum
          rw [hcast, neg_div, div_self hNpos.ne']
        simp [hsum, hsumR]
      · have hZ : (((∑ i, n i : ℕ) : ℤ) - (N : ℤ)) ≠ 0 := by omega
        simp only [hZ, ↓reduceIte, mul_zero, hsum]
    rw [hsum_eq, hsplit, sqfreeRepCount_def, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1; rw [Nat.cast_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Int.cast_pow,
      show (μ (n i) : ℤ) ^ 2 = ((μ (n i)).natAbs ^ 2 : ℕ) by
        rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs],
      Int.cast_natCast]
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  have hmeas_part : ∀ M : ℕ, AEStronglyMeasurable
      (fun α : ℝ ↦ S_part M α ^ ν * CircleMethod.stdExp (-α * N))
      (MeasureTheory.volume.restrict (Set.Ioc 0 1)) := fun M ↦
    Continuous.aestronglyMeasurable (by fun_prop)
  have hlim_int : Tendsto (fun M : ℕ ↦
      ∫ α in Set.Ioc (0 : ℝ) 1, S_part M α ^ ν * CircleMethod.stdExp (-α * N)) atTop
      (𝓝 (∫ α in Set.Ioc (0 : ℝ) 1, abelSqfreeExpSum α N ^ ν * CircleMethod.stdExp (-α * N))) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (N : ℝ) ^ ν) hmeas_part
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (fun M ↦ Eventually.of_forall fun α ↦ hS_norm M α)
      (Eventually.of_forall fun α ↦ ((hS_tendsto α).pow ν).mul_const _)
  exact tendsto_nhds_unique hlim_int (tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_ge_atTop N] with M hNM
    rw [← intervalIntegral.integral_of_le zero_le_one, hS_int M hNM])

private lemma intervalIntegral_sqfreeExpSum_mul_exp_unit (α : ℝ) {N : ℝ} (hN : 0 < N) (k : ℕ) :
    ∫ x in (k : ℝ)..(k + 1 : ℝ), sqfreeExpSum α x * (Real.exp (-x / N) : ℂ) =
      sqfreeExpSum α k * ((N : ℂ) * ((Real.exp (-(k : ℝ) / N) : ℂ) -
        (Real.exp (-((k + 1 : ℕ) : ℝ) / N) : ℂ))) := by
  have hcongr : ∫ x in (k : ℝ)..(k + 1 : ℝ), sqfreeExpSum α x * (Real.exp (-x / N) : ℂ) =
      ∫ x in (k : ℝ)..(k + 1 : ℝ), sqfreeExpSum α k * (Real.exp (-x / N) : ℂ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hmem : ∀ᵐ x ∂MeasureTheory.volume, x ≠ (k + 1 : ℝ) := by
      rw [ae_iff, show {x : ℝ | ¬ x ≠ (k + 1 : ℝ)} = {(k + 1 : ℝ)} by ext x; simp]
      exact measure_singleton _
    filter_upwards [hmem] with x hx hxI
    rw [Set.uIoc_of_le (by linarith)] at hxI
    have hfl : ⌊x⌋₊ = k := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hxI.1.le)).mpr
      ⟨hxI.1.le, lt_of_le_of_ne hxI.2 hx⟩
    rw [sqfreeExpSum_def, sqfreeExpSum_def, hfl, Nat.floor_natCast]
  rw [hcongr, intervalIntegral.integral_const_mul]
  congr 1
  have hderiv : ∀ x ∈ Set.uIcc (k : ℝ) (k + 1 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -N * Real.exp (-t / N)) (Real.exp (-x / N)) x := fun x _ ↦ by
    refine (((((hasDerivAt_id x).fun_neg.div_const N).exp).const_mul (-N))).congr_deriv ?_
    simp; field_simp [hN.ne']
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_id.neg.div_const N)).intervalIntegrable _ _)]
  push_cast; ring

/-- Laplace / partial-summation representation
$\tilde S(\alpha; N) = \frac{1}{N} \int_0^\infty S(\alpha; x) e^{-x/N}\,dx$ for $N > 0$. -/
theorem abelSqfreeExpSum_eq_laplace_integral (α : ℝ) {N : ℝ} (hN : 0 < N) :
    abelSqfreeExpSum α N =
      ((1 / N : ℝ) : ℂ) * ∫ x in Set.Ioi (0 : ℝ), sqfreeExpSum α x * (Real.exp (-x / N) : ℂ) := by
  have hint_oi : IntegrableOn (fun x : ℝ ↦ sqfreeExpSum α x * (Real.exp (-x / N) : ℂ))
      (Set.Ioi (0 : ℝ)) := by
    have hmaj : IntegrableOn (fun x : ℝ ↦ (2 * N) * Real.exp (-(1 / (2 * N)) * x))
        (Set.Ioi (0 : ℝ)) :=
      (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < 1 / (2 * N))).const_mul (2 * N)
    have hsq_meas : Measurable fun x : ℝ ↦ sqfreeExpSum α x := by
      rw [show (fun x : ℝ ↦ sqfreeExpSum α x) = (fun k : ℕ ↦ sqfreeExpSum α k) ∘ Nat.floor from
        funext fun x ↦ by simp [sqfreeExpSum_def]]
      exact (measurable_of_countable _).comp Nat.floor_mono.measurable
    refine hmaj.mono' (AEStronglyMeasurable.mul hsq_meas.aestronglyMeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp_le : x / (2 * N) ≤ Real.exp (x / (2 * N)) :=
      (by linarith [Real.add_one_le_exp (x / (2 * N))])
    have hx_le : x * Real.exp (-x / N) ≤ (2 * N) * Real.exp (-(1 / (2 * N)) * x) := by
      have h1 : x ≤ (2 * N) * Real.exp (x / (2 * N)) := by
        have := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ 2 * N)
        rwa [mul_div_cancel₀ _ (by positivity)] at this
      calc x * Real.exp (-x / N)
          ≤ (2 * N * Real.exp (x / (2 * N))) * Real.exp (-x / N) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = (2 * N) * Real.exp (-(1 / (2 * N)) * x) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    exact (mul_le_mul_of_nonneg_right
      (norm_sqfreeExpSum_le α hx.le) (Real.exp_pos _).le).trans hx_le
  have htend_int : Tendsto (fun M : ℕ ↦
      ((1 / N : ℝ) : ℂ) * ∫ x in (0 : ℝ)..(M : ℝ), sqfreeExpSum α x * (Real.exp (-x / N) : ℂ))
      atTop (𝓝 (((1 / N : ℝ) : ℂ) *
        ∫ x in Set.Ioi (0 : ℝ), sqfreeExpSum α x * (Real.exp (-x / N) : ℂ))) :=
    tendsto_const_nhds.mul ((intervalIntegral_tendsto_integral_Ioi 0 hint_oi tendsto_id).comp
      tendsto_natCast_atTop_atTop)
  have hsum_part : ∀ M : ℕ, 1 ≤ M →
      ((1 / N : ℝ) : ℂ) * ∫ x in (0 : ℝ)..(M : ℝ), sqfreeExpSum α x * (Real.exp (-x / N) : ℂ) =
        (∑ n ∈ Finset.Icc 1 (M - 1),
          (Real.exp (-(n : ℝ) / N) : ℂ) * ((μ n : ℂ) ^ 2) * CircleMethod.stdExp (α * n)) -
          sqfreeExpSum α (M - 1) * (Real.exp (-(M : ℝ) / N) : ℂ) := fun M hM ↦ by
    have hsplit : ∑ k ∈ Finset.range M,
          ∫ x in ((k : ℕ) : ℝ)..(((k + 1 : ℕ) : ℝ)), sqfreeExpSum α x * (Real.exp (-x / N) : ℂ) =
        ∫ x in (0 : ℝ)..(M : ℝ), sqfreeExpSum α x * (Real.exp (-x / N) : ℂ) := by
      simpa using intervalIntegral.sum_integral_adjacent_intervals
        (a := fun k : ℕ ↦ (k : ℝ))
        (f := fun x : ℝ ↦ sqfreeExpSum α x * (Real.exp (-x / N) : ℂ))
        (n := M) fun k _ ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le
          (by push_cast; linarith : (k : ℝ) ≤ (k + 1 : ℕ))).mpr
            (hint_oi.mono_set (Set.Ioc_subset_Ioi_self.trans
              (Set.Ioi_subset_Ioi (Nat.cast_nonneg k))))
    rw [← hsplit, Finset.mul_sum]
    have heval : ∑ k ∈ Finset.range M, ((1 / N : ℝ) : ℂ) *
          ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), sqfreeExpSum α x * (Real.exp (-x / N) : ℂ) =
        ∑ k ∈ Finset.range M, sqfreeExpSum α k *
          ((Real.exp (-(k : ℝ) / N) : ℂ) - (Real.exp (-((k + 1 : ℕ) : ℝ) / N) : ℂ)) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [Nat.cast_add, Nat.cast_one, intervalIntegral_sqfreeExpSum_mul_exp_unit α hN k]
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hN.ne']
    have htelescope : ∀ M₀ : ℕ, 1 ≤ M₀ →
        ∑ k ∈ Finset.range M₀, sqfreeExpSum α k *
            ((Real.exp (-(k : ℝ) / N) : ℂ) - (Real.exp (-((k + 1 : ℕ) : ℝ) / N) : ℂ)) =
          (∑ n ∈ Finset.Icc 1 (M₀ - 1),
            (Real.exp (-(n : ℝ) / N) : ℂ) * ((μ n : ℂ) ^ 2) * CircleMethod.stdExp (α * n)) -
            sqfreeExpSum α ((M₀ - 1 : ℕ) : ℝ) * (Real.exp (-(M₀ : ℝ) / N) : ℂ) := by
      intro M₀ hM₀
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM₀
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep := ih (by omega)
        rw [show m + 1 - 1 = m by omega] at hstep
        rw [Finset.sum_range_succ, hstep, Nat.add_sub_cancel,
          Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
        have hdiff : sqfreeExpSum α ((m + 1 : ℕ) : ℝ) = sqfreeExpSum α (m : ℝ) +
            ((μ (m + 1) : ℂ) ^ 2) * CircleMethod.stdExp (α * ((m + 1 : ℕ) : ℝ)) := by
          simp only [sqfreeExpSum_def, Nat.floor_natCast,
            Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
        have hdiff2 : sqfreeExpSum α ((m + 1 : ℕ) : ℝ) * (Real.exp (-((m + 1 : ℕ) : ℝ) / N) : ℂ) =
            sqfreeExpSum α (m : ℝ) * (Real.exp (-((m + 1 : ℕ) : ℝ) / N) : ℂ) +
              (Real.exp (-((m + 1 : ℕ) : ℝ) / N) : ℂ) * ((μ (m + 1) : ℂ) ^ 2) *
                CircleMethod.stdExp (α * ((m + 1 : ℕ) : ℝ)) := by
          rw [hdiff]; ring
        linear_combination hdiff2
    rw [heval]
    convert htelescope M hM using 2
    rw [Nat.cast_sub hM, Nat.cast_one]
  have hsum_lim : Tendsto (fun M : ℕ ↦
      (∑ n ∈ Finset.Icc 1 (M - 1),
        (Real.exp (-(n : ℝ) / N) : ℂ) * ((μ n : ℂ) ^ 2) * CircleMethod.stdExp (α * n)) -
        sqfreeExpSum α (M - 1) * (Real.exp (-(M : ℝ) / N) : ℂ))
      atTop (𝓝 (abelSqfreeExpSum α N - 0)) := by
    refine Tendsto.sub ?_ (squeeze_zero_norm
      (a := fun M : ℕ ↦ (M : ℝ) * Real.exp (-(M : ℝ) / N)) (fun M ↦ ?_) ?_)
    · simp only [abelSqfreeExpSum_def, hN, ↓reduceIte]
      refine (summable_abelSqfreeExpSum_term α hN).hasSum.tendsto_sum_nat.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with M hM
      have hr : Finset.range M = insert 0 (Finset.Icc 1 (M - 1)) := by ext k; simp; omega
      rw [hr, Finset.sum_insert (by simp)]
      rw [show (Real.exp (-((0 : ℕ) : ℝ) / N) : ℂ) * ((μ 0 : ℂ) ^ 2) *
        CircleMethod.stdExp (α * ((0 : ℕ) : ℝ)) = 0 by simp, zero_add]
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rcases Nat.eq_zero_or_pos M with rfl | hMpos
      · simp
      · have h0 : (0 : ℝ) ≤ (M : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hMpos)
        exact (norm_sqfreeExpSum_le α h0).trans (by linarith)
    · have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_natCast_atTop_atTop.atTop_div_const hN)).const_mul N
      rw [mul_zero] at ht
      exact ht.congr fun M ↦ by
        simp only [Function.comp_apply, pow_one, neg_div]
        field_simp [hN.ne']
  rw [sub_zero] at hsum_lim
  exact (tendsto_nhds_unique htend_int (hsum_lim.congr' <| by
    filter_upwards [eventually_ge_atTop 1] with M hM; exact (hsum_part M hM).symm)).symm

end AbelExpSum

/-! ### Multiplicative weight `bpMultG` and sharp cube-free bounds (`eq:G-bound`) -/

section BpMultG

/-- Multiplicative function $G(q)$ of Brüdern–Perelli (`eq:G-bound`) with
$G(p) = G(p^2) = (1 - p^2)^{-1}$ and $G(p^l) = 0$ for $l \ge 3$. -/
noncomputable def bpMultG (q : ℕ) : ℝ :=
  if q = 0 then 0
  else ∏ p ∈ q.primeFactors, if q.factorization p ≤ 2 then 1 / (1 - (p : ℝ) ^ 2) else 0

/-- Definitional equality for `bpMultG`. -/
theorem bpMultG_def (q : ℕ) :
    bpMultG q = if q = 0 then 0
      else ∏ p ∈ q.primeFactors, if q.factorization p ≤ 2 then 1 / (1 - (p : ℝ) ^ 2) else 0 := by
  rfl

@[simp, grind =] theorem bpMultG_zero : bpMultG 0 = 0 := by simp [bpMultG_def]
@[simp, grind =] theorem bpMultG_one : bpMultG 1 = 1 := by simp [bpMultG_def]

/-- Value of `bpMultG` on prime powers. -/
theorem bpMultG_prime_pow {p k : ℕ} (hp : p.Prime) :
    bpMultG (p ^ k) =
      if k = 0 then 1 else if k ≤ 2 then 1 / (1 - (p : ℝ) ^ 2) else 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  simp only [bpMultG_def, pow_ne_zero k hp.ne_zero, ↓reduceIte, hk,
    Nat.primeFactors_prime_pow hk hp, Finset.prod_singleton,
    Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]

theorem bpMultG_prime {p : ℕ} (hp : p.Prime) : bpMultG p = 1 / (1 - (p : ℝ) ^ 2) := by
  simpa using bpMultG_prime_pow (k := 1) hp

theorem bpMultG_prime_sq {p : ℕ} (hp : p.Prime) : bpMultG (p ^ 2) = 1 / (1 - (p : ℝ) ^ 2) := by
  simpa using bpMultG_prime_pow (k := 2) hp

/-- Multiplicativity of `bpMultG` on coprime integers. -/
theorem bpMultG_mul_of_coprime {m n : ℕ} (hcop : m.Coprime n) :
    bpMultG (m * n) = bpMultG m * bpMultG n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp only [bpMultG_def, mul_ne_zero hm hn, hm, hn, ↓reduceIte,
    Nat.Coprime.primeFactors_mul hcop, Finset.prod_union hcop.disjoint_primeFactors]
  have hfac := Nat.factorization_mul_of_coprime hcop
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hnz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (Nat.support_factorization n ▸ Finset.disjoint_left.mp hcop.disjoint_primeFactors hp)
    simp [hfac, hnz]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hmz : m.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (Nat.support_factorization m ▸ Finset.disjoint_right.mp hcop.disjoint_primeFactors hp)
    simp [hfac, hmz]

/-- Squarefree part $q_1$ of a cube-free integer $q = q_1 q_2^2$. -/
def cubeFreePart₁ (q : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors.filter (fun p ↦ q.factorization p = 1), p

/-- Square-root part $q_2$ of a cube-free integer $q = q_1 q_2^2$. -/
def cubeFreePart₂ (q : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors.filter (fun p ↦ q.factorization p = 2), p

/-- Positivity $1 \le q_1$ of `cubeFreePart₁ q`. -/
theorem cubeFreePart₁_pos (q : ℕ) : 1 ≤ cubeFreePart₁ q :=
  Nat.succ_le_of_lt <| Finset.prod_pos fun _ hp ↦
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

/-- Positivity $1 \le q_2$ of `cubeFreePart₂ q`. -/
theorem cubeFreePart₂_pos (q : ℕ) : 1 ≤ cubeFreePart₂ q :=
  Nat.succ_le_of_lt <| Finset.prod_pos fun _ hp ↦
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

/-- If `bpMultG q ≠ 0`, then $q \ge 1$ and every prime factor exponent of $q$ is at most $2$. -/
theorem factorization_le_two_of_bpMultG_ne_zero {q : ℕ} (hq : bpMultG q ≠ 0) :
    1 ≤ q ∧ ∀ p ∈ q.primeFactors, q.factorization p ≤ 2 := by
  have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hq
  refine ⟨Nat.pos_of_ne_zero hq0, fun p hp ↦ ?_⟩
  by_contra hgt; push Not at hgt
  simp only [bpMultG_def, hq0, ↓reduceIte] at hq
  exact hq (Finset.prod_eq_zero hp (by simp [show ¬ q.factorization p ≤ 2 by omega]))

/-- If $q \ge 1$ is cube-free ($\forall p \in q.\mathrm{primeFactors},\ v_p(q) \le 2$), then
$q = q_1 q_2^2$ and $q_1 q_2 = \mathrm{rad}(q)$. -/
theorem cubeFreePart_mul_sq {q : ℕ} (hq0 : q ≠ 0)
    (hcf : ∀ p ∈ q.primeFactors, q.factorization p ≤ 2) :
    q = cubeFreePart₁ q * cubeFreePart₂ q ^ 2 ∧
      cubeFreePart₁ q * cubeFreePart₂ q = ∏ p ∈ q.primeFactors, p := by
  let S₁ := q.primeFactors.filter (fun p ↦ q.factorization p = 1)
  let S₂ := q.primeFactors.filter (fun p ↦ q.factorization p = 2)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ by omega
  have hunion : S₁ ∪ S₂ = q.primeFactors := by
    ext p; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hp ↦ ?_⟩
    have hpos : 1 ≤ q.factorization p :=
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hq0
        (Nat.dvd_of_mem_primeFactors hp)
    have hle := hcf p hp
    rcases (by omega : q.factorization p = 1 ∨ q.factorization p = 2) with h1 | h2
    · exact Or.inl ⟨hp, h1⟩
    · exact Or.inr ⟨hp, h2⟩
  have hrad : cubeFreePart₁ q * cubeFreePart₂ q = ∏ p ∈ q.primeFactors, p := by
    dsimp [cubeFreePart₁, cubeFreePart₂]; rw [← Finset.prod_union hdisj, hunion]
  have hsplit : ∏ p ∈ q.primeFactors, p ^ q.factorization p =
      (∏ p ∈ S₁, p) * (∏ p ∈ S₂, p) ^ 2 := by
    rw [← hunion, Finset.prod_union hdisj]
    congr 1
    · exact Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2, pow_one]
    · rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  exact ⟨(Nat.prod_primeFactors_pow_factorization hq0).trans hsplit, hrad⟩

private lemma prod_one_sub_inv_prime_sq_ge {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    6 / Real.pi ^ 2 ≤ ∏ p ∈ S, ((1 : ℝ) - 1 / (p : ℝ) ^ 2) := by
  let f : Nat.Primes → ℝ := fun p ↦ 1 - 1 / (p : ℝ) ^ 2
  let toPrime : ↥S → Nat.Primes := fun p ↦ ⟨p.1, hS p.1 p.2⟩
  have hinj : Function.Injective toPrime :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun x : Nat.Primes ↦ (x : ℕ)) h)
  let S' : Finset Nat.Primes := S.attach.map ⟨toPrime, hinj⟩
  have hf_mem : ∀ p : Nat.Primes, 0 < f p ∧ f p ≤ 1 := fun p ↦ by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast p.2.two_le
    have hp_sq : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    have hlt1 : 1 / (p : ℝ) ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    dsimp [f]; exact ⟨sub_pos.mpr hlt1, sub_le_self _ (by positivity)⟩
  have hprod_eq : ∏ p ∈ S, ((1 : ℝ) - 1 / (p : ℝ) ^ 2) = ∏ p ∈ S', f p := by
    symm
    refine Finset.prod_bij (fun p _ ↦ (p : ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨⟨a, ha⟩, -, rfl⟩ := Finset.mem_map.mp hp
      exact ha
    · intro a _ b _ h; exact Subtype.ext h
    · intro a ha
      refine ⟨toPrime ⟨a, ha⟩, Finset.mem_map.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
    · intro _ _; rfl
  rw [hprod_eq]
  refine le_of_tendsto_of_tendsto hasProd_one_sub_inv_prime_sq tendsto_const_nhds
    (eventually_atTop.mpr ⟨S', fun T hST ↦ ?_⟩)
  dsimp only
  rw [← Finset.union_sdiff_of_subset hST, Finset.prod_union disjoint_sdiff_self_right, mul_comm]
  have hprod_le_one : ∀ U : Finset Nat.Primes, 0 ≤ ∏ p ∈ U, f p ∧ ∏ p ∈ U, f p ≤ 1 := by
    intro U; classical induction U using Finset.induction_on with
    | empty => simp
    | insert p U hpU ih =>
      rw [Finset.prod_insert hpU]
      exact ⟨mul_nonneg (hf_mem p).1.le ih.1,
        (mul_le_mul (hf_mem p).2 ih.2 ih.1 zero_le_one).trans_eq (one_mul 1)⟩
  exact mul_le_of_le_one_left (hprod_le_one S').1 (hprod_le_one (T \ S')).2

/-- Sharp cube-free bound for `bpMultG`: whenever $q \ge 1$ and $G(q) \ne 0$,
$q = q_1 q_2^2$ and $|G(q)| \le \frac{\pi^2}{6 (q_1 q_2)^2}$. -/
theorem abs_bpMultG_le_cubeFree {q : ℕ} (hq0 : q ≠ 0) :
    (bpMultG q = 0 ∨
      (q = cubeFreePart₁ q * cubeFreePart₂ q ^ 2 ∧
        |bpMultG q| ≤ (Real.pi ^ 2 / 6) / ((cubeFreePart₁ q : ℝ) * cubeFreePart₂ q) ^ 2)) := by
  by_cases hcf : ∀ p ∈ q.primeFactors, q.factorization p ≤ 2
  · right
    obtain ⟨hq_eq, hrad⟩ := cubeFreePart_mul_sq hq0 hcf
    refine ⟨hq_eq, ?_⟩
    simp only [bpMultG_def, hq0, ↓reduceIte]
    have hprod : (∏ p ∈ q.primeFactors,
        if q.factorization p ≤ 2 then 1 / (1 - (p : ℝ) ^ 2) else 0) =
        ∏ p ∈ q.primeFactors, (1 / (1 - (p : ℝ) ^ 2)) :=
      Finset.prod_congr rfl fun p hp ↦ by simp only [hcf p hp, ↓reduceIte]
    rw [hprod, Finset.abs_prod]
    have hterm : ∀ p ∈ q.primeFactors,
        |1 / (1 - (p : ℝ) ^ 2)| = (1 / (p : ℝ) ^ 2) * (1 - 1 / (p : ℝ) ^ 2)⁻¹ := fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hp_pos : (0 : ℝ) < p := by linarith
      have hp2_sub : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
      rw [abs_div, abs_one, abs_of_neg (by nlinarith : 1 - (p : ℝ) ^ 2 < 0),
        show -(1 - (p : ℝ) ^ 2) = (p : ℝ) ^ 2 - 1 by ring]
      field_simp [hp_pos.ne', hp2_sub.ne']
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
    have hradR : ((cubeFreePart₁ q : ℝ) * cubeFreePart₂ q) ^ 2 =
        ∏ p ∈ q.primeFactors, (p : ℝ) ^ 2 := by
      have h2 := congrArg (fun n : ℕ ↦ ((n : ℝ) ^ 2)) hrad
      push_cast at h2; rw [h2, Finset.prod_pow]
    have hinv_prod : (∏ p ∈ q.primeFactors, (1 / (p : ℝ) ^ 2)) =
        1 / ((cubeFreePart₁ q : ℝ) * cubeFreePart₂ q) ^ 2 := by
      rw [hradR, Finset.prod_div_distrib, Finset.prod_const_one]
    have hzeta_le : ∏ p ∈ q.primeFactors, ((1 : ℝ) - 1 / (p : ℝ) ^ 2)⁻¹ ≤ Real.pi ^ 2 / 6 := by
      rw [Finset.prod_inv_distrib]
      exact (inv_anti₀ (by positivity : 0 < 6 / Real.pi ^ 2)
        (prod_one_sub_inv_prime_sq_ge fun p hp ↦ Nat.prime_of_mem_primeFactors hp)).trans_eq
        (inv_div _ _)
    rw [hinv_prod]
    exact (mul_le_mul_of_nonneg_left hzeta_le (by positivity)).trans_eq (by ring)
  · left; push Not at hcf; obtain ⟨p, hp, hgt⟩ := hcf
    simp only [bpMultG_def, hq0, ↓reduceIte]
    exact Finset.prod_eq_zero hp (by simp [show ¬ q.factorization p ≤ 2 by omega])

/-- Uniform bound (`eq:G-bound`): $|G(q)| \le \frac{\pi^2}{6 q}$ for all $q \ge 1$. -/
theorem abs_bpMultG_le {q : ℕ} (hq : 1 ≤ q) :
    |bpMultG q| ≤ (Real.pi ^ 2 / 6) / (q : ℝ) := by
  rcases abs_bpMultG_le_cubeFree (Nat.ne_of_gt hq) with h0 | ⟨hq_eq, hbd⟩
  · rw [h0, abs_zero]; positivity
  · refine hbd.trans (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hq) ?_)
    have hq1_pos : (1 : ℝ) ≤ cubeFreePart₁ q := by exact_mod_cast cubeFreePart₁_pos q
    have hqR : (q : ℝ) = (cubeFreePart₁ q : ℝ) * (cubeFreePart₂ q : ℝ) ^ 2 := by
      exact_mod_cast hq_eq
    rw [hqR]
    calc (cubeFreePart₁ q : ℝ) * (cubeFreePart₂ q : ℝ) ^ 2
        ≤ (cubeFreePart₁ q : ℝ) * ((cubeFreePart₁ q : ℝ) * (cubeFreePart₂ q : ℝ) ^ 2) :=
          le_mul_of_one_le_left (by positivity) hq1_pos
      _ = ((cubeFreePart₁ q : ℝ) * cubeFreePart₂ q) ^ 2 := by ring

end BpMultG

/-! ### Singular series `singularSeriesThree` and Ramanujan-sum expansion (`eq:singular-series`) -/

section SingularSeries

/-- Prime-$p$ Euler factor of the three-squarefree singular series $\mathfrak{S}_3(N)$. -/
noncomputable def singularSeriesLocalFactor (N p : ℕ) : ℝ :=
  if p ^ 2 ∣ N then 1 - 1 / (1 - (p : ℝ) ^ 2) ^ 2 else 1 - 1 / (1 - (p : ℝ) ^ 2) ^ 3

theorem singularSeriesLocalFactor_def (N p : ℕ) :
    singularSeriesLocalFactor N p =
      if p ^ 2 ∣ N then 1 - 1 / (1 - (p : ℝ) ^ 2) ^ 2
      else 1 - 1 / (1 - (p : ℝ) ^ 2) ^ 3 := by rfl

/-- Three-squarefree singular series $\mathfrak{S}_3(N)$ (`eq:singular-series`). -/
noncomputable def singularSeriesThree (N : ℕ) : ℝ :=
  ∏' p : Nat.Primes, singularSeriesLocalFactor N p

theorem singularSeriesThree_def (N : ℕ) :
    singularSeriesThree N = ∏' p : Nat.Primes, singularSeriesLocalFactor N p := by rfl

private lemma abs_singularSeriesLocalFactor_sub_one_le {N p : ℕ} (hp : p.Prime) :
    |singularSeriesLocalFactor N p - 1| ≤ 1 / (p : ℝ) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp_sq : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
  have hsq : (p : ℝ) ^ 2 ≤ (1 - (p : ℝ) ^ 2) ^ 2 := by nlinarith
  have hcb : (p : ℝ) ^ 2 ≤ -((1 - (p : ℝ) ^ 2) ^ 3) := by
    have h1 : (p : ℝ) ^ 2 ≤ ((p : ℝ) ^ 2 - 1) ^ 3 := by
      have : (0 : ℝ) ≤ ((p : ℝ) ^ 2 - 2) := by linarith
      nlinarith [sq_nonneg ((p : ℝ) ^ 2 - 1)]
    linarith
  rw [singularSeriesLocalFactor_def]
  split_ifs
  · rw [show (1 - 1 / (1 - (p : ℝ) ^ 2) ^ 2) - 1 = -(1 / (1 - (p : ℝ) ^ 2) ^ 2) by ring,
      abs_neg, abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) hsq
  · rw [show (1 - 1 / (1 - (p : ℝ) ^ 2) ^ 3) - 1 = -(1 / (1 - (p : ℝ) ^ 2) ^ 3) by ring,
      abs_neg, abs_div, abs_one, abs_of_neg (by nlinarith : (1 - (p : ℝ) ^ 2) ^ 3 < 0)]
    exact one_div_le_one_div_of_le (by positivity) hcb

/-- Absolute convergence and Euler product `HasProd` of `singularSeriesThree`. -/
theorem hasProd_singularSeriesLocalFactor (N : ℕ) :
    HasProd (fun p : Nat.Primes ↦ singularSeriesLocalFactor N p) (singularSeriesThree N) := by
  have hm := Real.multipliable_one_add_of_summable
    ((summable_inv_nat_sq.comp_injective Subtype.coe_injective).of_norm_bounded fun p ↦ by
      simpa [Real.norm_eq_abs] using abs_singularSeriesLocalFactor_sub_one_le (N := N) p.2)
  have heq : (fun p : Nat.Primes ↦ 1 + (singularSeriesLocalFactor N p - 1)) =
      fun p : Nat.Primes ↦ singularSeriesLocalFactor N p := funext fun _ ↦ by ring
  rw [singularSeriesThree_def, ← heq]
  exact hm.hasProd

private lemma abs_intRamanujanSum_le {q : ℕ} (hq : 1 ≤ q) (a : ℤ) :
    |(ZMod.intRamanujanSum q a : ℝ)| ≤ (q : ℝ) := by
  have hq0 : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hZ : |ZMod.intRamanujanSum q a| ≤ (q : ℤ) := by
    rw [ZMod.intRamanujanSum_eq_holder, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    exact (mul_le_mul ArithmeticFunction.abs_moebius_le_one
      (Int.ofNat_le.mpr ((Nat.div_le_self _ _).trans (Nat.totient_le q)))
      (Int.natCast_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact_mod_cast hZ

/-- Summability of $q \mapsto G(q)^3 c_q(-N)$ for all $N : \mathbb{N}$. -/
theorem summable_bpMultG_pow_three_mul_intRamanujanSum (N : ℕ) :
    Summable fun q : ℕ ↦ bpMultG q ^ 3 * (ZMod.intRamanujanSum q (-N) : ℝ) := by
  refine (summable_inv_nat_sq.mul_left ((Real.pi ^ 2 / 6) ^ 3)).of_norm_bounded fun q ↦ ?_
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |bpMultG q| ^ 3 * |(ZMod.intRamanujanSum q (-N) : ℝ)|
      ≤ ((Real.pi ^ 2 / 6) / (q : ℝ)) ^ 3 * (q : ℝ) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (abs_bpMultG_le hq1) 3)
          (abs_intRamanujanSum_le hq1 (-N)) (abs_nonneg _) (by positivity)
    _ = (Real.pi ^ 2 / 6) ^ 3 * ((1 : ℝ) / (q : ℝ) ^ 2) := by
        field_simp [show (q : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hq]

private lemma singularSeriesLocalFactor_eq_sum_bpMultG_prime_pow (N : ℕ) {p : ℕ} (hp : p.Prime) :
    singularSeriesLocalFactor N p =
      1 + bpMultG p ^ 3 * (ZMod.intRamanujanSum p (-N) : ℝ) +
        bpMultG (p ^ 2) ^ 3 * (ZMod.intRamanujanSum (p ^ 2) (-N) : ℝ) := by
  have hp0 : NeZero p := ⟨hp.ne_zero⟩
  have hp20 : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rw [ZMod.intRamanujanSum_neg_right, ZMod.intRamanujanSum_neg_right]
  have hdiv_sum := ZMod.sum_divisors_intRamanujanSum (p ^ 2) (N : ℤ)
  rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one, ZMod.intRamanujanSum_one_left] at hdiv_sum
  have hdvdZ : ((p ^ 2 : ℕ) : ℤ) ∣ (N : ℤ) ↔ p ^ 2 ∣ N := Int.natCast_dvd_natCast
  have hdiv_sum2 : 1 + ZMod.intRamanujanSum p (N : ℤ) + ZMod.intRamanujanSum (p ^ 2) (N : ℤ) =
      if p ^ 2 ∣ N then (p : ℤ) ^ 2 else 0 := by
    refine hdiv_sum.trans ?_
    by_cases hd : p ^ 2 ∣ N
    · simp only [hd, ↓reduceIte, hdvdZ.mpr hd]; push_cast; rfl
    · simp only [hd, ↓reduceIte, mt hdvdZ.mp hd]
  have hsumZ : ZMod.intRamanujanSum p (N : ℤ) + ZMod.intRamanujanSum (p ^ 2) (N : ℤ) =
      if p ^ 2 ∣ N then (p : ℤ) ^ 2 - 1 else -1 := by
    by_cases hd : p ^ 2 ∣ N <;> simp only [hd, ↓reduceIte] at hdiv_sum2 ⊢ <;> omega
  have hsumR : (ZMod.intRamanujanSum p (N : ℤ) : ℝ) +
      (ZMod.intRamanujanSum (p ^ 2) (N : ℤ) : ℝ) =
      if p ^ 2 ∣ N then (p : ℝ) ^ 2 - 1 else -1 := by
    have := congrArg (Int.cast : ℤ → ℝ) hsumZ; push_cast at this; exact this
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp2_ne : 1 - (p : ℝ) ^ 2 ≠ 0 := by nlinarith
  rw [singularSeriesLocalFactor_def, bpMultG_prime hp, bpMultG_prime_sq hp]
  split_ifs with h
  · simp only [h, ↓reduceIte] at hsumR
    calc 1 - 1 / (1 - (p : ℝ) ^ 2) ^ 2 = 1 + (1 / (1 - (p : ℝ) ^ 2)) ^ 3 * ((p : ℝ) ^ 2 - 1) := by
          field_simp [hp2_ne]; ring
      _ = _ := by rw [← hsumR]; ring
  · simp only [h, ↓reduceIte] at hsumR
    calc 1 - 1 / (1 - (p : ℝ) ^ 2) ^ 3 = 1 + (1 / (1 - (p : ℝ) ^ 2)) ^ 3 * (-1) := by
          rw [one_div, ← inv_pow]; ring
      _ = _ := by rw [← hsumR]; ring

private lemma sum_divisors_prod_prime_sq {N : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ q ∈ (∏ p ∈ S, p ^ 2).divisors,
        bpMultG q ^ 3 * (ZMod.intRamanujanSum q (-N) : ℝ) =
      ∏ p ∈ S, singularSeriesLocalFactor N p := by
  classical
  let f : ArithmeticFunction ℝ :=
    ⟨fun q ↦ bpMultG q ^ 3 * (ZMod.intRamanujanSum q (-N) : ℝ), by simp⟩
  have hf_mul : f.IsMultiplicative := (ArithmeticFunction.IsMultiplicative.iff_ne_zero).mpr
    ⟨by simp [f], fun {m n} _ _ hcop ↦ by
      change bpMultG (m * n) ^ 3 * (ZMod.intRamanujanSum (m * n) (-N) : ℝ) = _
      rw [bpMultG_mul_of_coprime hcop, ZMod.intRamanujanSum_mul_of_coprime hcop]
      dsimp [f]; push_cast; ring⟩
  let F : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * f
  have hF_mul : F.IsMultiplicative := ArithmeticFunction.isMultiplicative_zeta.natCast.mul hf_mul
  have hF_eq : ∀ n : ℕ, F n = ∑ q ∈ n.divisors, f q := fun _ ↦
    ArithmeticFunction.coe_zeta_mul_apply
  change ∑ q ∈ (∏ p ∈ S, p ^ 2).divisors, f q = _
  rw [← hF_eq]
  induction S using Finset.induction_on with
  | empty => simp [hF_mul.map_one]
  | insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hcop_prod : (p ^ 2).Coprime (∏ q ∈ S, q ^ 2) := Nat.Coprime.pow_left 2
      (Nat.Coprime.prod_right fun q hq ↦
        Nat.Coprime.pow_right 2 ((Nat.coprime_primes hp (hS' q hq)).mpr fun h ↦ hpS (h ▸ hq)))
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS, hF_mul.map_mul_of_coprime hcop_prod,
      ih hS', hF_eq (p ^ 2)]
    congr 1
    rw [Nat.divisors_prime_pow hp, Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Function.Embedding.coeFn_mk, pow_zero, pow_one,
      singularSeriesLocalFactor_eq_sum_bpMultG_prime_pow N hp, f, ArithmeticFunction.coe_mk,
      bpMultG_one, one_pow, ZMod.intRamanujanSum_one_left, Int.cast_one, mul_one]

/-- Euler product identity
$\sum_{q \ge 1} G(q)^3 c_q(-N) = \mathfrak{S}_3(N)$ (`eq:singular-series`). -/
theorem hasSum_bpMultG_pow_three_mul_intRamanujanSum (N : ℕ) :
    HasSum (fun q : ℕ ↦ bpMultG q ^ 3 * (ZMod.intRamanujanSum q (-N) : ℝ))
      (singularSeriesThree N) := by
  let f : ℕ → ℝ := fun q ↦ bpMultG q ^ 3 * (ZMod.intRamanujanSum q (-N) : ℝ)
  have hf_sum := summable_bpMultG_pow_three_mul_intRamanujanSum N
  refine (hasSum_iff_tendsto_nat_of_summable_norm hf_sum.norm).mpr ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hprod_fin := hasProd_singularSeriesLocalFactor N
  rw [HasProd, SummationFilter.unconditional_filter] at hprod_fin
  have h_ev := hprod_fin.eventually_mem (Metric.ball_mem_nhds (singularSeriesThree N) (half_pos hε))
  rw [Filter.eventually_atTop] at h_ev
  obtain ⟨S₀, hS₀⟩ := h_ev
  obtain ⟨T₀, hM₀⟩ := hf_sum.norm.vanishing (Metric.ball_mem_nhds 0 (half_pos hε))
  refine Filter.eventually_atTop.mpr
    ⟨max (T₀.sup id + 1) (S₀.sup (fun p : Nat.Primes ↦ (p : ℕ)) + 1), fun M hM ↦ ?_⟩
  let S_M_nat : Finset ℕ := (Finset.range M).filter Nat.Prime
  let toPrimeM : ↥S_M_nat → Nat.Primes := fun p ↦ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩
  have hinjM : Function.Injective toPrimeM :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun x : Nat.Primes ↦ (x : ℕ)) h)
  let S_M : Finset Nat.Primes := S_M_nat.attach.map ⟨toPrimeM, hinjM⟩
  have hS₀_sub : S₀ ⊆ S_M := fun p hp ↦ Finset.mem_map.mpr
    ⟨⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (lt_of_le_of_lt (Finset.le_sup (f := fun x : Nat.Primes ↦ (x : ℕ)) hp)
        (lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hM))), p.2⟩⟩,
      Finset.mem_attach _ _, rfl⟩
  have hprod_dist : dist (∏ p ∈ S_M_nat, singularSeriesLocalFactor N p)
      (singularSeriesThree N) < ε / 2 := by
    have h1 := hS₀ S_M hS₀_sub
    have hpeq : ∏ p ∈ S_M, singularSeriesLocalFactor N p =
        ∏ p ∈ S_M_nat, singularSeriesLocalFactor N p := by
      refine Finset.prod_bij (fun p _ ↦ (p : ℕ)) ?_ ?_ ?_ ?_
      · intro p hp; obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hp; exact a.2
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro p hp; exact ⟨toPrimeM ⟨p, hp⟩, Finset.mem_map.mpr
          ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
      · intro _ _; rfl
    rwa [hpeq] at h1
  let P_M : ℕ := ∏ p ∈ S_M_nat, p ^ 2
  have hP_pos : 0 < P_M := Finset.prod_pos fun _ hp ↦ pow_pos (Finset.mem_filter.mp hp).2.pos 2
  have hdiv_sum : ∑ q ∈ P_M.divisors, f q = ∏ p ∈ S_M_nat, singularSeriesLocalFactor N p :=
    sum_divisors_prod_prime_sq S_M_nat fun _ hp ↦ (Finset.mem_filter.mp hp).2
  have hrange_sub : (Finset.range M).filter (fun q ↦ f q ≠ 0) ⊆ P_M.divisors := by
    intro q hq
    obtain ⟨hq_r, hqf⟩ := Finset.mem_filter.mp hq
    have hqf' : bpMultG q ^ 3 * (ZMod.intRamanujanSum q (-N) : ℝ) ≠ 0 := hqf
    obtain ⟨hq1, hcf⟩ := @factorization_le_two_of_bpMultG_ne_zero q
      fun h ↦ hqf' (by rw [h]; norm_num)
    refine Nat.mem_divisors.mpr ⟨(Nat.factorization_le_iff_dvd (Nat.ne_of_gt hq1) hP_pos.ne').mp
      fun p ↦ ?_, hP_pos.ne'⟩
    by_cases hp : p ∈ q.primeFactors
    · have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp_mem : p ∈ S_M_nat := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (lt_of_le_of_lt (Nat.le_of_mem_primeFactors hp)
          (Finset.mem_range.mp hq_r)), hp_pr⟩
      have h2 := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp_pr.ne_zero) hP_pos.ne').mpr
        (Finset.dvd_prod_of_mem _ hp_mem) p
      simp only [Nat.Prime.factorization_pow hp_pr, Finsupp.single_eq_same] at h2
      exact (hcf p hp).trans h2
    · rw [Finsupp.notMem_support_iff.mp (Nat.support_factorization q ▸ hp)]; exact Nat.zero_le _
  have hdiff_eq : ∑ q ∈ P_M.divisors, f q - ∑ q ∈ Finset.range M, f q =
      ∑ q ∈ P_M.divisors \ Finset.range M, f q := by
    rw [← Finset.sum_filter_ne_zero (s := Finset.range M), ← Finset.sum_sdiff hrange_sub]
    have hsdiff : P_M.divisors \ (Finset.range M).filter (fun q ↦ f q ≠ 0) =
        (P_M.divisors \ Finset.range M) ∪
          (P_M.divisors ∩ (Finset.range M).filter (fun q ↦ f q = 0)) := by
      ext q; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
      tauto
    rw [hsdiff, Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).1),
      Finset.sum_eq_zero (fun _ hq ↦ (Finset.mem_filter.mp (Finset.mem_inter.mp hq).2).2),
      add_zero]
    ring
  have htail_bd : |∑ q ∈ P_M.divisors \ Finset.range M, f q| < ε / 2 := by
    have hdisj : Disjoint (P_M.divisors \ Finset.range M) T₀ :=
      Finset.disjoint_left.mpr fun q h1 h2 ↦ (Finset.mem_sdiff.mp h1).2
        (Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) h2)
          (lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_left _ _) hM))))
    have h2 := hM₀ (P_M.divisors \ Finset.range M) hdisj
    rw [Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at h2
    simp only [Real.norm_eq_abs] at h2
    exact (Finset.abs_sum_le_sum_abs _ _).trans_lt h2
  rw [Real.dist_eq, ← hdiv_sum] at hprod_dist
  rw [Real.dist_eq]
  calc |∑ q ∈ Finset.range M, f q - singularSeriesThree N|
      ≤ |∑ q ∈ P_M.divisors, f q - ∑ q ∈ Finset.range M, f q| +
          |∑ q ∈ P_M.divisors, f q - singularSeriesThree N| := by
        rw [show ∑ q ∈ Finset.range M, f q - singularSeriesThree N =
          -(∑ q ∈ P_M.divisors, f q - ∑ q ∈ Finset.range M, f q) +
            (∑ q ∈ P_M.divisors, f q - singularSeriesThree N) by ring]
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    _ < ε / 2 + ε / 2 := by rw [hdiff_eq]; exact add_lt_add htail_bd hprod_dist
    _ = ε := add_halves ε

end SingularSeries

/-! ### Farey major-arc approximation `majorArcApprox` (`eq:S-star`, `eq:S-star-bound`) -/

section MajorArcApprox

private lemma exists_fareyCenterFrac (M₀ : ℕ) (hM₀ : 1 ≤ M₀) (x : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ r, r ∈ Rat.fareyFinset M₀ ∧ x ∈ Rat.fareyArc M₀ r := by
  have hx' : x ∈ ⋃ r ∈ Rat.fareyFinset M₀, Rat.fareyArc M₀ r := by
    rw [Rat.biUnion_fareyArc hM₀]; exact hx
  rcases Set.mem_iUnion₂.mp hx' with ⟨r, hr, hxr⟩
  exact ⟨r, hr, hxr⟩

private noncomputable def fareyCenterFrac (M₀ : ℕ) (hM₀ : 1 ≤ M₀) (x : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : ℚ :=
  (exists_fareyCenterFrac M₀ hM₀ x hx).choose

/-- Selected Farey center `r ∈ fareyFinset ⌊√N⌋₊` containing `Int.fract α` in `fareyArc`. -/
noncomputable def fareyCenter (N α : ℝ) : ℚ :=
  if hN : 1 ≤ N then
    fareyCenterFrac ⌊Real.sqrt N⌋₊ (Nat.floor_pos.mpr (Real.one_le_sqrt.mpr hN))
      (Int.fract α) ⟨Int.fract_nonneg α, (Int.fract_lt_one α).le⟩
  else 0

theorem fareyCenter_mem_fareyFinset {N : ℝ} (hN : 1 ≤ N) (α : ℝ) :
    fareyCenter N α ∈ Rat.fareyFinset ⌊Real.sqrt N⌋₊ := by
  simp only [fareyCenter, hN, ↓reduceDIte, fareyCenterFrac]
  exact (exists_fareyCenterFrac ⌊Real.sqrt N⌋₊ (Nat.floor_pos.mpr (Real.one_le_sqrt.mpr hN))
    (Int.fract α) ⟨Int.fract_nonneg α, (Int.fract_lt_one α).le⟩).choose_spec.1

theorem fract_mem_fareyArc_fareyCenter {N : ℝ} (hN : 1 ≤ N) (α : ℝ) :
    Int.fract α ∈ Rat.fareyArc ⌊Real.sqrt N⌋₊ (fareyCenter N α) := by
  simp only [fareyCenter, hN, ↓reduceDIte, fareyCenterFrac]
  exact (exists_fareyCenterFrac ⌊Real.sqrt N⌋₊ (Nat.floor_pos.mpr (Real.one_le_sqrt.mpr hN))
    (Int.fract α) ⟨Int.fract_nonneg α, (Int.fract_lt_one α).le⟩).choose_spec.2

@[simp, grind =]
theorem fareyCenter_add_intCast (N α : ℝ) (m : ℤ) :
    fareyCenter N (α + m) = fareyCenter N α := by
  by_cases hN : 1 ≤ N
  · simp only [fareyCenter, hN, ↓reduceDIte, Int.fract_add_intCast]
  · simp [fareyCenter, hN]

/-- On the open Farey arc `(fareyLeftCut M₀ r, fareyRightCut M₀ r)`, `fareyCenter N x = r`. -/
theorem fareyCenter_eq_of_mem_Ioo {N : ℝ} (hN : 1 ≤ N) {r : ℚ}
    (hr : r ∈ Rat.fareyFinset ⌊Real.sqrt N⌋₊) {x : ℝ}
    (hx : x ∈ Set.Ioo (Rat.fareyLeftCut ⌊Real.sqrt N⌋₊ r : ℝ)
      (Rat.fareyRightCut ⌊Real.sqrt N⌋₊ r : ℝ)) :
    fareyCenter N x = r := by
  have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 :=
    Rat.fareyArc_subset_Icc hr (Rat.mem_fareyArc.mpr (Set.Ioo_subset_Icc_self hx))
  have hlt1 : x < 1 := lt_of_lt_of_le hx.2
    (Rat.fareyArc_subset_Icc hr (Rat.mem_fareyArc.mpr
      ⟨Rat.cast_le.mpr ((Rat.fareyLeftCut_le_self hr).trans (Rat.self_le_fareyRightCut hr)),
        le_rfl⟩)).2
  have hr_mem := fareyCenter_mem_fareyFinset hN x
  have hx_arc := fract_mem_fareyArc_fareyCenter hN x
  rw [Int.fract_eq_self.mpr ⟨hx_Icc.1, hlt1⟩, Rat.mem_fareyArc] at hx_arc
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hcut : (Rat.fareyRightCut ⌊Real.sqrt N⌋₊ (fareyCenter N x) : ℝ) ≤
        (Rat.fareyLeftCut ⌊Real.sqrt N⌋₊ r : ℝ) :=
      Rat.cast_le.mpr (Rat.fareyRightCut_le_fareyLeftCut hr_mem hr hlt)
    linarith [hx.1, hx_arc.2]
  · have hcut : (Rat.fareyRightCut ⌊Real.sqrt N⌋₊ r : ℝ) ≤
        (Rat.fareyLeftCut ⌊Real.sqrt N⌋₊ (fareyCenter N x) : ℝ) :=
      Rat.cast_le.mpr (Rat.fareyRightCut_le_fareyLeftCut hr hr_mem hgt)
    linarith [hx.2, hx_arc.1]

/-- $1$-periodic Farey-dissection major-arc approximation $\tilde S^*(\alpha; N)$ (`eq:S-star`). -/
noncomputable def majorArcApprox (N α : ℝ) : ℂ :=
  if 1 ≤ N then
    let r := fareyCenter N α
    ((6 / Real.pi ^ 2 : ℝ) : ℂ) * (bpMultG r.den : ℂ) *
      ((1 / (N : ℂ)) - 2 * Real.pi * Complex.I * ((Int.fract α - (r : ℝ) : ℝ) : ℂ))⁻¹
  else 0

theorem majorArcApprox_def (N α : ℝ) :
    majorArcApprox N α =
      if 1 ≤ N then
        let r := fareyCenter N α
        ((6 / Real.pi ^ 2 : ℝ) : ℂ) * (bpMultG r.den : ℂ) *
          ((1 / (N : ℂ)) - 2 * Real.pi * Complex.I * ((Int.fract α - (r : ℝ) : ℝ) : ℂ))⁻¹
      else 0 := by rfl

@[simp, grind =]
theorem majorArcApprox_add_intCast (N α : ℝ) (m : ℤ) :
    majorArcApprox N (α + m) = majorArcApprox N α := by
  by_cases hN : 1 ≤ N
  · simp only [majorArcApprox_def, hN, ↓reduceIte, fareyCenter_add_intCast, Int.fract_add_intCast]
  · simp [majorArcApprox_def, hN]

theorem majorArcApprox_periodic (N : ℝ) : Function.Periodic (majorArcApprox N) 1 :=
  fun α ↦ by simpa using majorArcApprox_add_intCast N α 1

/-- Major-arc discrepancy $\Xi(\alpha; N) := \tilde S(\alpha; N) - \tilde S^*(\alpha; N)$. -/
noncomputable def majorArcDiscrepancy (N α : ℝ) : ℂ :=
  abelSqfreeExpSum α N - majorArcApprox N α

theorem majorArcDiscrepancy_def (N α : ℝ) :
    majorArcDiscrepancy N α = abelSqfreeExpSum α N - majorArcApprox N α := by rfl

@[simp, grind =]
theorem majorArcDiscrepancy_add_intCast (N α : ℝ) (m : ℤ) :
    majorArcDiscrepancy N (α + m) = majorArcDiscrepancy N α := by
  simp [majorArcDiscrepancy_def]

theorem majorArcDiscrepancy_periodic (N : ℝ) : Function.Periodic (majorArcDiscrepancy N) 1 :=
  fun α ↦ by simpa using majorArcDiscrepancy_add_intCast N α 1

/-- Pointwise bound on `majorArcApprox` (`eq:S-star-bound`):
$\|\tilde S^*(\alpha; N)\| \le \frac{2 N}{q (1 + N |\beta|)}$. -/
theorem norm_majorArcApprox_le_on_arc {N : ℝ} (hN : 1 ≤ N) (α : ℝ) :
    ‖majorArcApprox N α‖ ≤
      2 * (N / ((fareyCenter N α).den : ℝ)) /
        (1 + N * |Int.fract α - (fareyCenter N α : ℝ)|) := by
  set r := fareyCenter N α
  set q : ℕ := r.den
  set β : ℝ := Int.fract α - (r : ℝ)
  have hq : 1 ≤ q := r.den_pos
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hN_pos : 0 < N := by linarith
  have hden_norm : (1 / N + |β|) / 2 ≤
      ‖(1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ)‖ := by
    have hnsq : ‖(1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ)‖ ^ 2 =
        (1 / N) ^ 2 + (2 * Real.pi * β) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]; ring
    have h1 : (1 / N + |β|) ^ 2 ≤ 2 * ((1 / N) ^ 2 + |β| ^ 2) := by
      nlinarith [sq_nonneg (1 / N - |β|)]
    have h4pi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
    have h2 : |β| ^ 2 ≤ (2 * Real.pi * β) ^ 2 := by
      rw [sq_abs]; nlinarith [sq_nonneg β, h4pi]
    have hsq_le : ((1 / N + |β|) / 2) ^ 2 ≤
        ‖(1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ)‖ ^ 2 := by
      rw [hnsq]; nlinarith [sq_nonneg (1 / N), sq_nonneg β]
    exact (abs_le_of_sq_le_sq' hsq_le (norm_nonneg _)).2
  have hinv_le : ‖((1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ))⁻¹‖ ≤
      2 * N / (1 + N * |β|) := by
    rw [norm_inv]
    exact (inv_anti₀ (by positivity : 0 < (1 / N + |β|) / 2) hden_norm).trans_eq
      (by field_simp [hN_pos.ne'])
  simp only [majorArcApprox_def, hN, ↓reduceIte]
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 6 / Real.pi ^ 2)]
  calc (6 / Real.pi ^ 2) * |bpMultG q| *
        ‖((1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ))⁻¹‖
      ≤ (6 / Real.pi ^ 2) * ((Real.pi ^ 2 / 6) / (q : ℝ)) * (2 * N / (1 + N * |β|)) := by
        gcongr; exact abs_bpMultG_le hq
    _ = 2 * (N / (q : ℝ)) / (1 + N * |β|) := by
        field_simp [show Real.pi ^ 2 ≠ 0 by positivity, hq_pos.ne']

/-- Minor-arc bound (`lines 1072–1077`): for $1 \le N$, $1 \le Q$, and $\alpha \in \mathfrak{m}(Q)$,
$\|\tilde S^*(\alpha; N)\| \le 2 N / Q$. -/
theorem norm_majorArcApprox_le_of_mem_minorArcs {N Q : ℝ} (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    {α : ℝ} (hα : α ∈ minorArcs Q N) :
    ‖majorArcApprox N α‖ ≤ 2 * N / Q := by
  have hQ_pos : 0 < Q := by linarith
  have hN_pos : 0 < N := by linarith
  rw [mem_minorArcs_iff] at hα
  have hα0 : α ≠ 0 := fun h ↦ hα.2 <| by
    subst h; rw [mem_majorArcs_iff]
    exact ⟨⟨le_rfl, zero_le_one⟩, 1, by simp, by simpa using hQ, 0,
      isCoprime_zero_left.mpr isUnit_one, by norm_num; positivity⟩
  have hα1 : α ≠ 1 := fun h ↦ hα.2 <| by
    subst h; rw [mem_majorArcs_iff]
    exact ⟨⟨zero_le_one, le_rfl⟩, 1, by simp, by simpa using hQ, 1, isCoprime_one_left,
      by norm_num; positivity⟩
  have hfract : Int.fract α = α := Int.fract_eq_self.mpr
    ⟨hα.1.1, lt_of_le_of_ne hα.1.2 hα1⟩
  set r := fareyCenter N α
  set q : ℕ := r.den
  have hq : 1 ≤ q := r.den_pos
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hbd := norm_majorArcApprox_le_on_arc hN α
  rw [hfract] at hbd
  by_cases hqQ : Q < (q : ℝ)
  · refine hbd.trans ?_
    have hdenom : (1 : ℝ) ≤ 1 + N * |α - (r : ℝ)| := by
      linarith [mul_nonneg hN_pos.le (abs_nonneg (α - (r : ℝ)))]
    calc 2 * (N / (q : ℝ)) / (1 + N * |α - (r : ℝ)|)
        ≤ 2 * (N / (q : ℝ)) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hdenom
      _ = 2 * N / (q : ℝ) := by ring
      _ ≤ 2 * N / Q := div_le_div_of_nonneg_left (by positivity) hQ_pos hqQ.le
  · push Not at hqQ
    have hr_mem := fareyCenter_mem_fareyFinset hN α
    have hr_Icc := (Rat.mem_fareyFinset.mp hr_mem).1
    have ha_nn : 0 ≤ r.num := Rat.num_nonneg.mpr hr_Icc.1
    have hcop : IsCoprime r.num (q : ℤ) := by
      have h1 := r.reduced.symm.isCoprime.symm
      rwa [Int.natAbs_of_nonneg ha_nn] at h1
    have hgt : Q < |(q : ℝ) * α - (r.num : ℝ)| * N := by
      by_contra hle; push Not at hle
      apply hα.2; rw [mem_majorArcs_iff]
      exact ⟨hα.1, q, by exact_mod_cast hq, hqQ, r.num, hcop, (le_div_iff₀ hN_pos).mpr hle⟩
    have hdenom_gt : Q / (q : ℝ) < 1 + N * |α - (r : ℝ)| := by
      have h1 : |(q : ℝ) * α - (r.num : ℝ)| = (q : ℝ) * |α - (r : ℝ)| := by
        rw [Rat.cast_def, ← abs_of_pos hq_pos, ← abs_mul]; congr 1
        rw [abs_of_pos hq_pos]; field_simp [hq_pos.ne']
      rw [h1] at hgt
      have h2 : Q / (q : ℝ) < N * |α - (r : ℝ)| := by
        rw [div_lt_iff₀ hq_pos]; linarith
      linarith
    refine hbd.trans ?_
    calc 2 * (N / (q : ℝ)) / (1 + N * |α - (r : ℝ)|)
        ≤ 2 * (N / (q : ℝ)) / (Q / (q : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom_gt.le
      _ = 2 * N / Q := by field_simp [hq_pos.ne', hQ_pos.ne']

end MajorArcApprox

/-! ### Major-arc integrability and Fourier inversion kernel -/

section MajorArcIntegrability

private lemma norm_majorArcApprox_le_two_mul {N : ℝ} (hN : 1 ≤ N) (α : ℝ) :
    ‖majorArcApprox N α‖ ≤ 2 * N := by
  have hNpos : 0 < N := by linarith
  have hq : (1 : ℝ) ≤ (fareyCenter N α).den := by exact_mod_cast (fareyCenter N α).den_pos
  have hden : (1 : ℝ) ≤ 1 + N * |Int.fract α - (fareyCenter N α : ℝ)| := by
    linarith [mul_nonneg hNpos.le (abs_nonneg (Int.fract α - (fareyCenter N α : ℝ)))]
  exact (norm_majorArcApprox_le_on_arc hN α).trans <| by
    calc 2 * (N / (fareyCenter N α).den) / (1 + N * |Int.fract α - (fareyCenter N α : ℝ)|)
        ≤ 2 * (N / 1) / 1 := div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hNpos.le zero_lt_one hq)
            zero_le_two)
          zero_lt_one hden
      _ = 2 * N := by ring

private lemma aestronglyMeasurable_majorArcApprox_Ioc {N : ℝ} (hN : 1 ≤ N) :
    AEStronglyMeasurable (majorArcApprox N) (MeasureTheory.volume.restrict (Set.Ioc 0 1)) := by
  let M₀ : ℕ := ⌊Real.sqrt N⌋₊
  have hM₀ : 1 ≤ M₀ := Nat.floor_pos.mpr (Real.one_le_sqrt.mpr hN)
  let U : Set ℝ := ⋃ r ∈ Rat.fareyFinset M₀,
    Set.Ioo (Rat.fareyLeftCut M₀ r : ℝ) (Rat.fareyRightCut M₀ r : ℝ)
  let F : Set ℝ :=
    ((Rat.fareyFinset M₀).image (fun r ↦ (Rat.fareyLeftCut M₀ r : ℝ)) : Set ℝ) ∪
      ((Rat.fareyFinset M₀).image (fun r ↦ (Rat.fareyRightCut M₀ r : ℝ)) : Set ℝ) ∪ {0, 1}
  have hF_meas : MeasureTheory.volume F = 0 :=
    (((Finset.finite_toSet _).union (Finset.finite_toSet _)).union
      (Set.finite_insert.mpr (Set.finite_singleton _))).measure_zero _
  have hU_int : IntegrableOn (majorArcApprox N) U := by
    refine integrableOn_finset_iUnion.mpr fun r hr ↦ ?_
    let g : ℝ → ℂ := fun α ↦ ((6 / Real.pi ^ 2 : ℝ) : ℂ) * (bpMultG r.den : ℂ) *
      ((1 / (N : ℂ)) - 2 * Real.pi * Complex.I * ((α - (r : ℝ) : ℝ) : ℂ))⁻¹
    have hg_cont : Continuous g := by
      refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun α h ↦ ?_)
      have hre := congrArg Complex.re h
      simp only [Complex.sub_re, one_div, Complex.inv_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.normSq_ofReal, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re,
        mul_zero, Complex.I_im, mul_one, sub_zero, mul_im, Complex.zero_re, zero_mul] at hre
      exact (one_div_pos.mpr (by linarith : 0 < N)).ne' (by simpa using hre)
    refine (hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
      (fun α hα ↦ ?_) measurableSet_Ioo
    have hIcc := Rat.fareyArc_subset_Icc hr (Rat.mem_fareyArc.mpr (Set.Ioo_subset_Icc_self hα))
    have hlt1 : α < 1 := lt_of_lt_of_le hα.2 (Rat.fareyArc_subset_Icc hr (Rat.mem_fareyArc.mpr
      ⟨Rat.cast_le.mpr ((Rat.fareyLeftCut_le_self hr).trans (Rat.self_le_fareyRightCut hr)),
        le_rfl⟩)).2
    simp [majorArcApprox_def, hN, fareyCenter_eq_of_mem_Ioo hN hr hα,
      Int.fract_eq_self.mpr ⟨hIcc.1, hlt1⟩, g]
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ U ∪ F := fun x hx ↦ by
    have hx_mem : x ∈ ⋃ r ∈ Rat.fareyFinset M₀, Rat.fareyArc M₀ r := by
      rw [Rat.biUnion_fareyArc hM₀]; exact ⟨hx.1.le, hx.2⟩
    rcases Set.mem_iUnion₂.mp hx_mem with ⟨r, hr, hxr⟩
    rw [Rat.mem_fareyArc] at hxr
    by_cases hL : x = (Rat.fareyLeftCut M₀ r : ℝ)
    · right; left; left; exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r, hr, hL.symm⟩)
    · by_cases hR : x = (Rat.fareyRightCut M₀ r : ℝ)
      · right; left; right; exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r, hr, hR.symm⟩)
      · left; exact Set.mem_iUnion₂.mpr
          ⟨r, hr, lt_of_le_of_ne hxr.1 (Ne.symm hL), lt_of_le_of_ne hxr.2 hR⟩
  have hF_int : IntegrableOn (majorArcApprox N) F := by
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr hF_meas]; exact integrable_zero_measure
  exact ((hU_int.union hF_int).mono_set hsub).aestronglyMeasurable

/-- On $[0, 1]$, `majorArcApprox N` is interval integrable when $1 \le N$. -/
theorem intervalIntegrable_majorArcApprox {N : ℝ} (hN : 1 ≤ N) :
    IntervalIntegrable (majorArcApprox N) MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine (integrableOn_const (C := 2 * N) (hs := measure_Ioc_lt_top.ne)).mono'
    (aestronglyMeasurable_majorArcApprox_Ioc hN) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with α _
  exact norm_majorArcApprox_le_two_mul hN α

/-- On $[0, 1]$, `majorArcApprox N α ^ k * stdExp (-α * m)` is interval integrable for $1 \le N$. -/
theorem intervalIntegrable_majorArcApprox_pow_mul_stdExp {N : ℝ} (hN : 1 ≤ N) (k : ℕ) (m : ℝ) :
    IntervalIntegrable (fun α : ℝ ↦ majorArcApprox N α ^ k * CircleMethod.stdExp (-α * m))
      MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine (integrableOn_const (C := (2 * N) ^ k) (hs := measure_Ioc_lt_top.ne)).mono'
    (((aestronglyMeasurable_majorArcApprox_Ioc hN).pow k).mul
      (CircleMethod.continuous_stdExp.comp (continuous_id.neg.mul continuous_const)
        |>.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with α _
  simp only [norm_mul, CircleMethod.norm_stdExp, mul_one, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_majorArcApprox_le_two_mul hN α) k

private noncomputable def bpTestFun (x : ℝ) : ℂ :=
  if 0 ≤ x then (((2 * Real.pi) ^ 3 * x ^ 2 / 2 * Real.exp (-2 * Real.pi * x) : ℝ) : ℂ) else 0

private lemma continuous_bpTestFun : Continuous bpTestFun :=
  Continuous.if_le (Complex.continuous_ofReal.comp (by fun_prop)) continuous_const
    continuous_const continuous_id fun x hx ↦ by simp [← hx]

private lemma integrable_bpTestFun : Integrable bpTestFun := by
  have hIic_eq : Set.EqOn (fun _ : ℝ ↦ (0 : ℂ)) bpTestFun (Set.Iic 0) := fun x hx ↦ by
    rcases lt_or_eq_of_le (Set.mem_Iic.mp hx) with h | rfl
    · simp [bpTestFun, h.not_ge]
    · simp [bpTestFun]
  have hIic : IntegrableOn bpTestFun (Set.Iic 0) :=
    (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℂ)) (Set.Iic 0)).congr_fun
      hIic_eq measurableSet_Iic
  have hIoi : IntegrableOn bpTestFun (Set.Ioi 0) := by
    refine ((exp_neg_integrableOn_Ioi 0 Real.pi_pos).const_mul (8 * Real.pi)).mono'
      continuous_bpTestFun.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_nn : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    simp only [bpTestFun, hx_nn, ↓reduceIte, Complex.norm_real]
    rw [Real.norm_of_nonneg (by positivity)]
    have h2 : (Real.pi * x) ^ 2 / 2 ≤ Real.exp (Real.pi * x) := by
      simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (Real.pi * x) (by positivity) 2
    calc (2 * Real.pi) ^ 3 * x ^ 2 / 2 * Real.exp (-2 * Real.pi * x)
        = (8 * Real.pi * ((Real.pi * x) ^ 2 / 2)) * Real.exp (-2 * Real.pi * x) := by ring
      _ ≤ (8 * Real.pi * Real.exp (Real.pi * x)) * Real.exp (-2 * Real.pi * x) := by gcongr
      _ = 8 * Real.pi * Real.exp (-Real.pi * x) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma fourierIntegral_bpTestFun (u : ℝ) :
    𝓕 bpTestFun u = (1 + (u : ℂ) * Complex.I) ^ (-3 : ℤ) := by
  let α : ℂ := 2 * Real.pi * (1 + (u : ℂ) * Complex.I)
  have hα_re : 0 < α.re := by simp [α, Real.pi_pos]
  have hα : α ≠ 0 := fun h ↦ by simp [h] at hα_re
  have hF_eq : ∀ x : ℝ, 0 < x →
      Complex.exp (((-2 * Real.pi * inner ℝ x u : ℝ) : ℂ) * Complex.I) • bpTestFun x =
        ((2 * Real.pi) ^ 3 / 2 : ℂ) * ((x : ℂ) ^ 2 * Complex.exp (-α * (x : ℂ))) := by
    intro x hx
    rw [show inner ℝ x u = x * u by simp [mul_comm], smul_eq_mul,
      show bpTestFun x = (((2 * Real.pi) ^ 3 * x ^ 2 / 2 * Real.exp (-2 * Real.pi * x) : ℝ) : ℂ) by
        simp [bpTestFun, hx.le]]
    push_cast
    calc Complex.exp (-(2 : ℂ) * Real.pi * (x * u) * Complex.I) *
          ((2 * Real.pi) ^ 3 * x ^ 2 / 2 * Complex.exp (-2 * Real.pi * x))
        = ((2 * Real.pi) ^ 3 / 2 : ℂ) *
            ((x : ℂ) ^ 2 * (Complex.exp (-(2 : ℂ) * Real.pi * (x * u) * Complex.I) *
              Complex.exp (-2 * Real.pi * x))) := by ring
      _ = _ := by
          rw [← Complex.exp_add]; congr 3; simp only [α]; ring
  have hIic0 : ∫ x in Set.Iic (0 : ℝ),
      Complex.exp (((-2 * Real.pi * inner ℝ x u : ℝ) : ℂ) * Complex.I) • bpTestFun x = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rcases lt_or_eq_of_le (Set.mem_Iic.mp hx) with h | rfl
      · simp [bpTestFun, not_le.mpr h]
      · simp [bpTestFun]
  have hint_eq : Integrable fun x : ℝ ↦
      Complex.exp (((-2 * Real.pi * inner ℝ x u : ℝ) : ℂ) * Complex.I) • bpTestFun x := by
    have hcont_exp : Continuous fun x : ℝ ↦
        Complex.exp (((-2 * Real.pi * inner ℝ x u : ℝ) : ℂ) * Complex.I) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul
          (continuous_id.inner continuous_const))).mul continuous_const)
    refine integrable_bpTestFun.norm.mono'
      (hcont_exp.aestronglyMeasurable.smul integrable_bpTestFun.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_smul, Complex.norm_exp]; simp
  have h𝓕_eq : 𝓕 bpTestFun u = ((2 * Real.pi) ^ 3 / 2 : ℂ) *
      ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ 2 * Complex.exp (-α * (x : ℂ)) := by
    rw [Real.fourier_eq', ← intervalIntegral.integral_Iic_add_Ioi
      hint_eq.integrableOn hint_eq.integrableOn, hIic0, zero_add, ← integral_const_mul]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ hF_eq x hx
  let F : ℝ → ℂ := fun x ↦
    -Complex.exp (-α * (x : ℂ)) * ((x : ℂ) ^ 2 / α + 2 * (x : ℂ) / α ^ 2 + 2 / α ^ 3)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt F ((x : ℂ) ^ 2 * Complex.exp (-α * (x : ℂ))) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -Complex.exp (-α * (t : ℂ)))
        (α * Complex.exp (-α * (x : ℂ))) x := by
      refine (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-α)).cexp.fun_neg).congr_deriv ?_
      simp [Complex.ofRealCLM_apply]; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2 / α + 2 * (t : ℂ) / α ^ 2 + 2 / α ^ 3)
        (2 * (x : ℂ) / α + 2 / α ^ 2) x := by
      have hd1 := ((Complex.ofRealCLM.hasDerivAt (x := x)).pow 2).div_const α
      have hd2 := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2 : ℂ)).div_const (α ^ 2)
      simpa using ((hd1.add hd2).add_const (2 / α ^ 3)).congr_deriv (by simp)
    exact (h1.mul h2).congr_deriv (by field_simp [hα]; ring)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have he0 : Tendsto (fun x : ℝ ↦ Real.exp (-2 * Real.pi * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos]))
    have he1 : Tendsto (fun x : ℝ ↦ x * Real.exp (-2 * Real.pi * x)) atTop (𝓝 0) := by
      have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * Real.pi))).const_mul
        (1 / (2 * Real.pi))
      rw [mul_zero] at ht
      exact ht.congr fun x ↦ by
        simp only [Function.comp_apply, id_eq, pow_one]
        field_simp [Real.pi_ne_zero]
    have he2 : Tendsto (fun x : ℝ ↦ x ^ 2 * Real.exp (-2 * Real.pi * x)) atTop (𝓝 0) := by
      have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * Real.pi))).const_mul
        (1 / (2 * Real.pi) ^ 2)
      rw [mul_zero] at ht
      exact ht.congr fun x ↦ by
        simp only [Function.comp_apply, id_eq]
        field_simp [Real.pi_ne_zero]
    have hlim_sum : Tendsto (fun x : ℝ ↦
        ‖α‖⁻¹ * (x ^ 2 * Real.exp (-2 * Real.pi * x)) +
          2 * (‖α‖ ^ 2)⁻¹ * (x * Real.exp (-2 * Real.pi * x)) +
          2 * (‖α‖ ^ 3)⁻¹ * Real.exp (-2 * Real.pi * x)) atTop (𝓝 0) := by
      simpa [mul_zero, add_zero] using
        ((he2.const_mul ‖α‖⁻¹).add (he1.const_mul (2 * (‖α‖ ^ 2)⁻¹))).add
          (he0.const_mul (2 * (‖α‖ ^ 3)⁻¹))
    refine squeeze_zero_norm' ?_ hlim_sum
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [norm_mul, norm_neg, Complex.norm_exp,
      show (-α * (x : ℂ)).re = -2 * Real.pi * x by simp [α]]
    have hn : ‖(x : ℂ) ^ 2 / α + 2 * (x : ℂ) / α ^ 2 + 2 / α ^ 3‖ ≤
        x ^ 2 * ‖α‖⁻¹ + 2 * x * (‖α‖ ^ 2)⁻¹ + 2 * (‖α‖ ^ 3)⁻¹ := by
      calc ‖_‖ ≤ ‖(x : ℂ) ^ 2 / α‖ + ‖2 * (x : ℂ) / α ^ 2‖ + ‖2 / α ^ 3‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ = x ^ 2 * ‖α‖⁻¹ + 2 * x * (‖α‖ ^ 2)⁻¹ + 2 * (‖α‖ ^ 3)⁻¹ := by
            simp [div_eq_mul_inv, abs_of_nonneg hx]
    calc Real.exp (-2 * Real.pi * x) * ‖(x : ℂ) ^ 2 / α + 2 * (x : ℂ) / α ^ 2 + 2 / α ^ 3‖
        ≤ Real.exp (-2 * Real.pi * x) *
            (x ^ 2 * ‖α‖⁻¹ + 2 * x * (‖α‖ ^ 2)⁻¹ + 2 * (‖α‖ ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le
      _ = ‖α‖⁻¹ * (x ^ 2 * Real.exp (-2 * Real.pi * x)) +
            2 * (‖α‖ ^ 2)⁻¹ * (x * Real.exp (-2 * Real.pi * x)) +
            2 * (‖α‖ ^ 3)⁻¹ * Real.exp (-2 * Real.pi * x) := by ring
  have hint_oi : ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ 2 * Complex.exp (-α * (x : ℂ)) = 0 - F 0 := by
    refine MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv ?_ hlim
    refine ((hint_eq.const_mul ((2 / (2 * Real.pi) ^ 3 : ℝ) : ℂ)).integrableOn).congr_fun
      (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [smul_eq_mul, mul_assoc, ← smul_eq_mul (Complex.exp _),
      show (-2 * (Real.pi * inner ℝ x u)) = -2 * Real.pi * inner ℝ x u by ring, hF_eq x hx]
    push_cast; field_simp [Real.pi_ne_zero]
  rw [h𝓕_eq, hint_oi]
  have h1u : 1 + (u : ℂ) * Complex.I ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre
  simp only [F, Complex.ofReal_zero, mul_zero, Complex.exp_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero, zero_add, neg_one_mul,
    zero_sub, neg_neg, zpow_neg, zpow_ofNat, α]
  field_simp [Real.pi_ne_zero, h1u]

private lemma integrable_fourier_bpTestFun : Integrable (𝓕 bpTestFun) := by
  rw [show 𝓕 bpTestFun = fun u : ℝ ↦ (1 + (u : ℂ) * Complex.I) ^ (-3 : ℤ) from
    funext fourierIntegral_bpTestFun]
  refine integrable_inv_one_add_sq.mono' (Continuous.aestronglyMeasurable
    (Continuous.zpow₀ (by fun_prop) _ fun u ↦ Or.inl fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre)) (Eventually.of_forall fun u ↦ ?_)
  rw [norm_zpow, zpow_neg, zpow_ofNat,
    show ‖1 + (u : ℂ) * Complex.I‖ = Real.sqrt (1 + u ^ 2) by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]]
  have h1 : 1 ≤ Real.sqrt (1 + u ^ 2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg u])
  have hsq : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : 1 + u ^ 2 ≤ Real.sqrt (1 + u ^ 2) ^ 3 := by
    nlinarith [h1, Real.sqrt_nonneg (1 + u ^ 2), hsq]
  exact inv_anti₀ (by positivity) h2

/-- Fourier inversion evaluation of the major-arc smoothing kernel:
$$\int_{-\infty}^{\infty} \left(\frac{1}{N} - 2\pi i \beta\right)^{-3} e(-\beta N)\,d\beta
  = \frac{N^2}{2 e}.$$ -/
theorem integral_inv_sub_two_pi_mul_I_cube_mul_stdExp {N : ℝ} (hN : 0 < N) :
    ∫ β : ℝ, ((1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ)) ^ (-3 : ℤ) *
        CircleMethod.stdExp (-β * N) =
      (((N ^ 2 / (2 * Real.exp 1) : ℝ) : ℂ)) := by
  have hinv := integrable_bpTestFun.fourierInv_fourier_eq integrable_fourier_bpTestFun
    (continuous_bpTestFun.continuousAt (x := 1 / (2 * Real.pi)))
  have hval : bpTestFun (1 / (2 * Real.pi)) = ((Real.pi / Real.exp 1 : ℝ) : ℂ) := by
    simp only [bpTestFun, show (0 : ℝ) ≤ 1 / (2 * Real.pi) by positivity, ↓reduceIte]
    congr 1; rw [show -2 * Real.pi * (1 / (2 * Real.pi)) = -1 by field_simp [Real.pi_ne_zero],
      Real.exp_neg]; field_simp [Real.pi_ne_zero]
  rw [hval, Real.fourierInv_eq'] at hinv
  have h1 : ∫ u : ℝ, (1 + (u : ℂ) * Complex.I) ^ (-3 : ℤ) *
        Complex.exp (Complex.I * (u : ℂ)) = ((Real.pi / Real.exp 1 : ℝ) : ℂ) := by
    refine hinv.symm ▸ MeasureTheory.integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [show inner ℝ u (1 / (2 * Real.pi)) = u * (1 / (2 * Real.pi)) by simp [mul_comm],
      smul_eq_mul, fourierIntegral_bpTestFun, mul_comm]
    congr 2; push_cast; field_simp [Real.pi_ne_zero]
  have hneg : ∫ u : ℝ, (1 - (u : ℂ) * Complex.I) ^ (-3 : ℤ) *
        Complex.exp (-Complex.I * (u : ℂ)) = ((Real.pi / Real.exp 1 : ℝ) : ℂ) := by
    rw [← h1, ← MeasureTheory.integral_neg_eq_self]
    exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun u ↦ by simp [sub_eq_add_neg])
  let c : ℝ := 2 * Real.pi * N
  have hc : 0 < c := by positivity
  have hscale := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ (1 - (u : ℂ) * Complex.I) ^ (-3 : ℤ) * Complex.exp (-Complex.I * (u : ℂ))) c
  rw [hneg, abs_inv, abs_of_pos hc, Complex.real_smul] at hscale
  have hint_eq : ∫ β : ℝ, ((1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ)) ^ (-3 : ℤ) *
        CircleMethod.stdExp (-β * N) =
      (N : ℂ) ^ 3 * ∫ β : ℝ, (1 - ((c * β : ℝ) : ℂ) * Complex.I) ^ (-3 : ℤ) *
        Complex.exp (-Complex.I * ((c * β : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun β ↦ ?_)
    dsimp only
    have h1N : (1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ) =
        (N : ℂ)⁻¹ * (1 - ((c * β : ℝ) : ℂ) * Complex.I) := by
      simp only [c]; push_cast; field_simp [hN.ne']
    rw [h1N, zpow_neg, zpow_ofNat, mul_pow, mul_inv, inv_pow, zpow_neg, zpow_ofNat, inv_inv,
      CircleMethod.stdExp_def,
      show 2 * Real.pi * Complex.I * ((-β * N : ℝ) : ℂ) = -Complex.I * ((c * β : ℝ) : ℂ) by
        simp only [c]; push_cast; ring]
    ring
  rw [hint_eq, hscale]; dsimp only [c]; push_cast
  field_simp [hN.ne', Real.pi_ne_zero, (Real.exp_pos 1).ne']

end MajorArcIntegrability

end Papers.arxiv_2609_03961

