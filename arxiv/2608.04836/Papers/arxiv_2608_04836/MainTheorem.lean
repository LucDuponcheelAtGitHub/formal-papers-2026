module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Otten, Nam Nguyen, Thomas Watts,
   "Preservation of Positive-Definiteness by Bernstein Operators on the Circle",
   arXiv:2608.04836, https://arxiv.org/abs/2608.04836v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04836.BochnerCircle
public import Papers.arxiv_2608_04836.IntegralAndRegimes

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Topology.Circle.AddCircle

/-!
# Preservation of Positive-Definiteness by Bernstein Operators on $S^1$

Formalizes the proof of Theorem 1 of Otten, Nguyen, and Watts
(`arXiv:2608.04836v1`):

- `Papers.arxiv_2608_04836.aliasIndex` and `Papers.arxiv_2608_04836.QFun_alias`: the
  Bernstein-node aliasing reduction $m \mapsto m^\sharp \in \{0, \dots, n\}$ satisfying
  $Q_{n,m} = Q_{n,m^\sharp}$.
- `Papers.arxiv_2608_04836.rescaledCosineCoeff_QFun_nonneg`: nonnegativity
  $\widehat{Q}_{n,m}(k) \ge 0$ for all $n \ge 1$ and all $m, k \ge 0$.
- `Papers.arxiv_2608_04836.cosineCoeffPi_bernsteinOpPi_nonneg` and
  `Papers.arxiv_2608_04836.summable_cosineCoeffPi_bernsteinOpPi`: nonnegativity and
  $O(k^{-2})$ summability of the cosine coefficients of $B_n[f]$.
- `Papers.arxiv_2608_04836.bernsteinOpPi_isPositiveDefiniteOnCircle`: for every integer
  $n \ge 1$, the Bernstein operator $B_n$ preserves positive-definiteness on $S^1$.

## Source correspondence

* `main.tex` (`arXiv:2608.04836v1`):
  - `\label{thm:main}`: `bernsteinOpPi_isPositiveDefiniteOnCircle`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_04836

open scoped Polynomial Real
open Complex Filter MeasureTheory Polynomial Set Topology

/-! ### Aliasing reduction $m \mapsto m^\sharp$ and nonnegativity of $\widehat{Q}_{n,m}(k)$ -/

/-- The Bernstein-node aliased frequency $m^\sharp \in \{0, \dots, n\}$ associated to $m \ge 0$,
defined from $r = m \bmod 2n$ by $m^\sharp = r$ if $r \le n$ and $m^\sharp = 2n - r$ if
$n < r < 2n$. -/
def aliasIndex (n m : ℕ) : ℕ :=
  let r := m % (2 * n)
  if r ≤ n then r else 2 * n - r

/-- For $n \ge 1$ and $m \ge 0$, the aliased index satisfies $m^\sharp \le n$. -/
lemma aliasIndex_le {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : aliasIndex n m ≤ n := by
  dsimp only [aliasIndex]
  have hr : m % (2 * n) < 2 * n := Nat.mod_lt m (by omega)
  split_ifs with hle <;> omega

private lemma cos_pi_mul_aliasIndex {n : ℕ} (hn : 1 ≤ n) (m j : ℕ) :
    Real.cos ((m : ℝ) * Real.pi * (j : ℝ) / (n : ℝ)) =
      Real.cos ((aliasIndex n m : ℝ) * Real.pi * (j : ℝ) / (n : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let q : ℕ := m / (2 * n)
  let r : ℕ := m % (2 * n)
  have hmod_arg : (m : ℝ) * Real.pi * (j : ℝ) / (n : ℝ) =
      (r : ℝ) * Real.pi * (j : ℝ) / (n : ℝ) + ((q * j : ℕ) : ℝ) * (2 * Real.pi) := by
    have hnat : (m : ℝ) = (r : ℝ) + (q : ℝ) * (2 * (n : ℝ)) := by
      have hdiv : m = r + q * (2 * n) := (Nat.mod_add_div' m (2 * n)).symm
      exact_mod_cast hdiv
    rw [hnat, Nat.cast_mul]
    field_simp [hn_ne]
  rw [hmod_arg, Real.cos_add_nat_mul_two_pi]
  dsimp only [aliasIndex]
  change Real.cos ((r : ℝ) * Real.pi * (j : ℝ) / (n : ℝ)) =
    Real.cos (((if r ≤ n then r else 2 * n - r : ℕ) : ℝ) * Real.pi * (j : ℝ) / (n : ℝ))
  split_ifs with hle
  · rfl
  · have hr_lt : r < 2 * n := Nat.mod_lt m (by omega)
    have hsub : ((2 * n - r : ℕ) : ℝ) = 2 * (n : ℝ) - (r : ℝ) := by
      rw [Nat.cast_sub (by omega : r ≤ 2 * n)]
      push_cast
      ring
    rw [hsub]
    have harg2 : (2 * (n : ℝ) - (r : ℝ)) * Real.pi * (j : ℝ) / (n : ℝ) =
        -((r : ℝ) * Real.pi * (j : ℝ) / (n : ℝ)) + (j : ℝ) * (2 * Real.pi) := by
      field_simp [hn_ne]
      ring
    rw [harg2, Real.cos_add_nat_mul_two_pi _ j, Real.cos_neg]

private lemma QFun_eq_sum (n : ℕ) (m : ℤ) (t : ℝ) :
    QFun n m t = ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j) *
        Real.cos ((m : ℝ) * Real.pi * (j : ℝ) / (n : ℝ)) := by
  rw [QFun_def, bernsteinOpPi_pi_mul, bernsteinOpUnit_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  ring

/-- Aliasing invariance of the basis images: $Q_{n,m} = Q_{n,m^\sharp}$ for every $n \ge 1$ and
$m \ge 0$. -/
theorem QFun_alias {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : QFun n m = QFun n (aliasIndex n m) := by
  ext t
  rw [QFun_eq_sum, QFun_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  rw [cos_pi_mul_aliasIndex hn m j]

/-- Universal nonnegativity of the rescaled cosine coefficients of the basis images:
$\widehat{Q}_{n,m}(k) \ge 0$ for all $n \ge 1$ and all $m, k \ge 0$. -/
theorem rescaledCosineCoeff_QFun_nonneg {n : ℕ} (hn : 1 ≤ n) (m k : ℕ) :
    0 ≤ rescaledCosineCoeff (QFun n m) k := by
  rw [QFun_alias hn m]
  set m' : ℕ := aliasIndex n m
  have hm' : m' ≤ n := aliasIndex_le hn m
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · exact rescaledCosineCoeff_QFun_zero_nonneg hn hm'
  · rcases Nat.eq_zero_or_pos m' with hm0 | hm1
    · have hQ0 : QFun n m' = fun _ ↦ 1 := by
        ext t
        rw [hm0, Nat.cast_zero, QFun_eq_sum]
        have hbin := add_pow t (1 - t) n
        rw [add_sub_cancel, one_pow] at hbin
        symm
        convert hbin using 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Int.cast_zero, zero_mul, zero_div, Real.cos_zero, mul_one]
        ring
      rw [hQ0, rescaledCosineCoeff_def]
      have hint0 : ∫ t in (0 : ℝ)..1, (1 : ℝ) * Real.cos ((k : ℝ) * Real.pi * t) = 0 := by
        simp only [one_mul]
        have hsub := intervalIntegral.integral_comp_mul_left
          (fun x : ℝ ↦ Real.cos x) (show (k : ℝ) * Real.pi ≠ 0 by positivity) (a := 0) (b := 1)
        simp only [mul_zero, mul_one, smul_eq_mul] at hsub
        have hcos_int : ∫ x in (0 : ℝ)..(k : ℝ) * Real.pi, Real.cos x =
            Real.sin ((k : ℝ) * Real.pi) - Real.sin 0 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun x _ ↦ Real.hasDerivAt_sin x)
            (Real.continuous_cos.intervalIntegrable 0 ((k : ℝ) * Real.pi))
        rw [hsub, hcos_int, Real.sin_zero, sub_zero, Real.sin_nat_mul_pi, mul_zero]
      rw [hint0, mul_zero]
    · rcases Int.even_or_odd ((k : ℤ) + (m' : ℤ)) with heven | hodd
      · rcases le_or_gt m' k with hmk | hkm
        · exact rescaledCosineCoeff_QFun_nonneg_of_le hn hm1 hm' hmk heven
        · exact rescaledCosineCoeff_QFun_nonneg_of_lt hn hm1 hm' hk1 hkm heven
      · rw [rescaledCosineCoeff_QFun_eq_zero_of_odd hn (m' : ℤ) hk1
          (Int.not_even_iff_odd.mpr hodd)]

/-! ### Polynomial representation, series expansion, and summability of $B_n[f]$ -/

/-- The polynomial $P_{n,f}(X) \in \mathbb{R}[X]$ such that $B_n[f](\pi t) = P_{n,f}(t)$. -/
noncomputable def bernsteinPolyPi (n : ℕ) (f : ℝ → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.C ((n.choose j : ℝ) * f ((j : ℝ) * Real.pi / (n : ℝ))) *
      X ^ j * ((1 : ℝ[X]) - X) ^ (n - j)

/-- The polynomial $P_{n,f}$ has degree at most $n$. -/
lemma natDegree_bernsteinPolyPi_le (n : ℕ) (f : ℝ → ℝ) :
    (bernsteinPolyPi n f).natDegree ≤ n := by
  dsimp only [bernsteinPolyPi]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le n, fun j hj ↦ ?_⟩
  rw [Finset.mem_range] at hj
  have h1X : ((1 : ℝ[X]) - X).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le (1 : ℝ[X]) X).trans (by simp)
  calc (Polynomial.C ((n.choose j : ℝ) * f ((j : ℝ) * Real.pi / (n : ℝ))) *
          X ^ j * ((1 : ℝ[X]) - X) ^ (n - j)).natDegree
      ≤ (Polynomial.C ((n.choose j : ℝ) * f ((j : ℝ) * Real.pi / (n : ℝ))) *
          X ^ j).natDegree + (((1 : ℝ[X]) - X) ^ (n - j)).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ ((Polynomial.C ((n.choose j : ℝ) * f ((j : ℝ) * Real.pi / (n : ℝ)))).natDegree +
          (X ^ j).natDegree) + (n - j) * ((1 : ℝ[X]) - X).natDegree :=
        add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_pow_le
    _ ≤ (0 + j) + (n - j) * 1 := by
        gcongr
        · exact (Polynomial.natDegree_C _).le
        · exact Polynomial.natDegree_X_pow_le j
    _ ≤ n := by omega

/-- Evaluating `bernsteinPolyPi n f` at $t$ equals `bernsteinOpPi n f (π * t)`. -/
lemma eval_bernsteinPolyPi (n : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    (bernsteinPolyPi n f).eval t = bernsteinOpPi n f (Real.pi * t) := by
  rw [bernsteinOpPi_pi_mul, bernsteinOpUnit_def]
  have heval_sum : (bernsteinPolyPi n f).eval t =
      ∑ j ∈ Finset.range (n + 1),
        (Polynomial.C ((n.choose j : ℝ) * f ((j : ℝ) * Real.pi / (n : ℝ))) *
          X ^ j * ((1 : ℝ[X]) - X) ^ (n - j)).eval t :=
    map_sum (Polynomial.evalRingHom t) _ _
  rw [heval_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_one]
  have harg : (j : ℝ) * Real.pi / (n : ℝ) = Real.pi * ((j : ℝ) / (n : ℝ)) := by ring
  rw [harg]
  ring

/-- For every $n \ge 0$ and $f : \mathbb{R} \to \mathbb{R}$, $B_n[f]$ is continuous on
$[0, \pi]$. -/
lemma continuousOn_bernsteinOpPi (n : ℕ) (f : ℝ → ℝ) :
    ContinuousOn (bernsteinOpPi n f) (Set.Icc 0 Real.pi) := by
  have heq : bernsteinOpPi n f = fun x : ℝ ↦ (bernsteinPolyPi n f).eval (x / Real.pi) := by
    ext x
    rw [eval_bernsteinPolyPi, mul_div_cancel₀ x Real.pi_ne_zero]
  rw [heq]
  exact ((bernsteinPolyPi n f).continuous.comp (continuous_id.div_const Real.pi)).continuousOn

private lemma sum_bernstein_basis_eq_one (n : ℕ) (t : ℝ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j) = 1 := by
  have hbin := add_pow t (1 - t) n
  rw [add_sub_cancel, one_pow] at hbin
  symm
  convert hbin using 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma abs_QFun_le_one (n : ℕ) (m : ℤ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |QFun n m t| ≤ 1 := by
  rw [QFun_eq_sum]
  calc |∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j) *
            Real.cos ((m : ℝ) * Real.pi * (j : ℝ) / (n : ℝ))|
      ≤ ∑ j ∈ Finset.range (n + 1),
          |(n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j) *
            Real.cos ((m : ℝ) * Real.pi * (j : ℝ) / (n : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hnonneg : 0 ≤ (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j) := by
          have : 0 ≤ 1 - t := by linarith
          positivity
        rw [abs_mul, abs_of_nonneg hnonneg]
        exact mul_le_of_le_one_right hnonneg (Real.abs_cos_le_one _)
    _ = 1 := sum_bernstein_basis_eq_one n t

/-- Basis expansion of $B_n[f](\pi t)$ for a positive-definite kernel $f$ with Bochner–Schoenberg
cosine coefficients $(b_m)_{m \ge 0}$. -/
theorem bernsteinOpPi_pi_mul_eq_series {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : IsPositiveDefiniteOnCircle f) :
    ∃ b : ℕ → ℝ, (∀ m, 0 ≤ b m) ∧ Summable b ∧
      ∀ t : ℝ, bernsteinOpPi n f (Real.pi * t) =
        b 0 / 2 + ∑' m : ℕ, b (m + 1) * QFun n (m + 1) t := by
  rcases (isPositiveDefiniteOnCircle_iff_cosineSeries f).mp hf with
    ⟨b, hb_nonneg, hb_sum, hrep⟩
  refine ⟨b, hb_nonneg, hb_sum, fun t ↦ ?_⟩
  have hb_succ : Summable (fun m : ℕ ↦ b (m + 1)) := (summable_nat_add_iff 1).mpr hb_sum
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [bernsteinOpPi_pi_mul, bernsteinOpUnit_def]
  have hterm_j : ∀ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j) *
        f (Real.pi * ((j : ℝ) / (n : ℝ))) =
      ((n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j)) * (b 0 / 2) +
        ∑' m : ℕ, ((n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j)) *
          (b (m + 1) * Real.cos ((m + 1 : ℕ) * (Real.pi * ((j : ℝ) / (n : ℝ))))) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hx_mem : Real.pi * ((j : ℝ) / (n : ℝ)) ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      have hj_le : (j : ℝ) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]
        exact Nat.cast_le.mpr (by omega)
      nlinarith
    rw [hrep _ hx_mem, mul_add]
    congr 1
    have hs_j : Summable (fun m : ℕ ↦
        b (m + 1) * Real.cos ((m + 1 : ℕ) * (Real.pi * ((j : ℝ) / (n : ℝ))))) := by
      refine Summable.of_norm_bounded (g := fun m ↦ b (m + 1)) hb_succ (fun m ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb_nonneg (m + 1))]
      exact mul_le_of_le_one_right (hb_nonneg (m + 1)) (Real.abs_cos_le_one _)
    rw [tsum_mul_left]
  rw [Finset.sum_congr rfl hterm_j, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_bernstein_basis_eq_one, one_mul]
  congr 1
  have hs_all : ∀ j ∈ Finset.range (n + 1),
      Summable (fun m : ℕ ↦
        ((n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j)) *
          (b (m + 1) * Real.cos ((m + 1 : ℕ) * (Real.pi * ((j : ℝ) / (n : ℝ)))))) := by
    intro j _
    refine Summable.mul_left _ (Summable.of_norm_bounded (g := fun m ↦ b (m + 1)) hb_succ
      (fun m ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb_nonneg (m + 1))]
    exact mul_le_of_le_one_right (hb_nonneg (m + 1)) (Real.abs_cos_le_one _)
  rw [← Summable.tsum_finsetSum hs_all]
  refine tsum_congr fun m ↦ ?_
  rw [QFun_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  have harg : ((m : ℝ) + 1) * (Real.pi * ((j : ℝ) / (n : ℝ))) =
      ((m : ℝ) + 1) * Real.pi * (j : ℝ) / (n : ℝ) := by ring
  rw [harg]
  ring

/-- Every cosine coefficient $\widehat{B_n[f]}_k$ ($k \ge 0$) is nonnegative whenever $f$ is
positive-definite on $S^1$. -/
theorem cosineCoeffPi_bernsteinOpPi_nonneg {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : IsPositiveDefiniteOnCircle f) (k : ℕ) :
    0 ≤ cosineCoeffPi (bernsteinOpPi n f) k := by
  rcases bernsteinOpPi_pi_mul_eq_series hn hf with ⟨b, hb_nonneg, hb_sum, hser⟩
  have hb_succ : Summable (fun m : ℕ ↦ b (m + 1)) := (summable_nat_add_iff 1).mpr hb_sum
  rw [cosineCoeffPi_eq_rescaledCosineCoeff, rescaledCosineCoeff_def]
  have hrew : ∀ t : ℝ, bernsteinOpPi n f (Real.pi * t) * Real.cos ((k : ℝ) * Real.pi * t) =
      (b 0 / 2) * Real.cos ((k : ℝ) * Real.pi * t) +
        ∑' m : ℕ, b (m + 1) * QFun n (m + 1) t * Real.cos ((k : ℝ) * Real.pi * t) := by
    intro t
    rw [hser t, add_mul]
    congr 1
    have hs_t : Summable (fun m : ℕ ↦ b (m + 1) * QFun n (m + 1) t) := by
      by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
      · refine Summable.of_norm_bounded (g := fun m ↦ b (m + 1)) hb_succ (fun m ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb_nonneg (m + 1))]
        exact mul_le_of_le_one_right (hb_nonneg (m + 1))
          (abs_QFun_le_one n (m + 1 : ℕ) ht.1 ht.2)
      · have hQ_bound : ∀ m : ℕ, |QFun n (m + 1) t| ≤
            ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * |t| ^ j * |1 - t| ^ (n - j) := by
          intro m
          rw [QFun_eq_sum]
          calc |∑ j ∈ Finset.range (n + 1),
                  (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j) *
                    Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * (j : ℝ) / (n : ℝ))|
              ≤ ∑ j ∈ Finset.range (n + 1),
                  |(n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j) *
                    Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * (j : ℝ) / (n : ℝ))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j ∈ Finset.range (n + 1),
                  (n.choose j : ℝ) * |t| ^ j * |1 - t| ^ (n - j) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast (n.choose j), abs_pow, abs_pow]
                have hnonneg : 0 ≤ (n.choose j : ℝ) * |t| ^ j * |1 - t| ^ (n - j) := by positivity
                exact mul_le_of_le_one_right hnonneg (Real.abs_cos_le_one _)
        set C : ℝ := ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * |t| ^ j * |1 - t| ^ (n - j)
        refine Summable.of_norm_bounded (g := fun m ↦ C * b (m + 1))
          (hb_succ.mul_left C) (fun m ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb_nonneg (m + 1)), mul_comm C]
        exact mul_le_mul_of_nonneg_left (hQ_bound m) (hb_nonneg (m + 1))
    rw [← tsum_mul_right]
  simp_rw [hrew]
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ (b 0 / 2) * Real.cos ((k : ℝ) * Real.pi * t)) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦
      (b 0 / 2) * Real.cos ((k : ℝ) * Real.pi * t)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ ∑' m : ℕ, b (m + 1) * QFun n (m + 1) t * Real.cos ((k : ℝ) * Real.pi * t))
      volume 0 1 := by
    have hcont : Continuous
        (fun t : ℝ ↦
          ∑' m : ℕ, b (m + 1) * QFun n (m + 1) t * Real.cos ((k : ℝ) * Real.pi * t)) := by
      refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
      have hs_loc : ∀ R : ℝ, 0 < R →
          ContinuousOn
            (fun t : ℝ ↦ ∑' m : ℕ, b (m + 1) * QFun n (m + 1) t * Real.cos ((k : ℝ) * Real.pi * t))
            (Set.Icc (-R) R) := by
        intro R hR
        set C : ℝ := ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * R ^ j * (1 + R) ^ (n - j)
        refine continuousOn_tsum (fun m ↦ by
          simp_rw [QFun_eq_sum]
          fun_prop) (hb_succ.mul_left C) (fun m t ht ↦ ?_)
        rw [Set.mem_Icc] at ht
        have habs_t : |t| ≤ R := abs_le.mpr ht
        have habs_1t : |1 - t| ≤ 1 + R := by
          rw [abs_le]
          constructor <;> linarith [ht.1, ht.2]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hb_nonneg (m + 1))]
        have h2 : |QFun n (m + 1) t| ≤ C := by
          rw [QFun_eq_sum]
          calc |∑ j ∈ Finset.range (n + 1),
                  (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j) *
                    Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * (j : ℝ) / (n : ℝ))|
              ≤ ∑ j ∈ Finset.range (n + 1),
                  |(n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j) *
                    Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * (j : ℝ) / (n : ℝ))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ C := by
                dsimp only [C]
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast (n.choose j), abs_pow, abs_pow]
                have hnonneg : 0 ≤ (n.choose j : ℝ) * |t| ^ j * |1 - t| ^ (n - j) := by positivity
                calc (n.choose j : ℝ) * |t| ^ j * |1 - t| ^ (n - j) *
                        |Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * (j : ℝ) / (n : ℝ))|
                    ≤ (n.choose j : ℝ) * |t| ^ j * |1 - t| ^ (n - j) :=
                      mul_le_of_le_one_right hnonneg (Real.abs_cos_le_one _)
                  _ ≤ (n.choose j : ℝ) * R ^ j * (1 + R) ^ (n - j) := by gcongr
        calc b (m + 1) * |QFun n (m + 1) t| * |Real.cos ((k : ℝ) * Real.pi * t)|
            = b (m + 1) * (|QFun n (m + 1) t| * |Real.cos ((k : ℝ) * Real.pi * t)|) := by ring
          _ ≤ b (m + 1) * C :=
              mul_le_mul_of_nonneg_left
                ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans h2)
                (hb_nonneg (m + 1))
          _ = C * b (m + 1) := by ring
      have hR : 0 < |t₀| + 1 := by positivity
      exact (hs_loc (|t₀| + 1) hR).continuousAt
        (Icc_mem_nhds (by linarith [neg_abs_le t₀]) (by linarith [le_abs_self t₀]))
    exact hcont.intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hint1 hint2]
  have hswap : (∫ t in (0 : ℝ)..1,
      ∑' m : ℕ, b (m + 1) * QFun n (m + 1) t * Real.cos ((k : ℝ) * Real.pi * t)) =
      ∑' m : ℕ, ∫ t in (0 : ℝ)..1,
        b (m + 1) * QFun n (m + 1) t * Real.cos ((k : ℝ) * Real.pi * t) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.integral_tsum (fun m ↦ ?_) ?_
    · refine Continuous.aestronglyMeasurable ?_
      simp_rw [QFun_eq_sum]
      fun_prop
    · have hfin : (∑' m : ℕ, ENNReal.ofReal (b (m + 1))) < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ hb_nonneg (m + 1)) hb_succ]
        exact ENNReal.ofReal_lt_top
      refine ne_top_of_le_ne_top hfin.ne (tsum_le_tsum fun m ↦ ?_)
      have hbound_ae : ∀ᵐ t ∂ (volume.restrict (Set.Ioc (0 : ℝ) 1)),
          ‖b (m + 1) * QFun n (m + 1) t * Real.cos ((k : ℝ) * Real.pi * t)‖ₑ ≤
            ENNReal.ofReal (b (m + 1)) := by
        refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (hb_nonneg (m + 1))]
        rw [abs_mul, abs_mul, abs_of_nonneg (hb_nonneg (m + 1))]
        have h1 : |QFun n (m + 1) t| ≤ 1 := abs_QFun_le_one n (m + 1 : ℕ) ht.1.le ht.2
        calc b (m + 1) * |QFun n (m + 1) t| * |Real.cos ((k : ℝ) * Real.pi * t)|
            ≤ b (m + 1) * 1 * 1 :=
              mul_le_mul
                ((mul_le_of_le_one_right (hb_nonneg (m + 1)) h1).trans_eq (mul_one _).symm)
                (Real.abs_cos_le_one _) (abs_nonneg _) (mul_nonneg (hb_nonneg (m + 1)) zero_le_one)
          _ = b (m + 1) := by ring
      calc ∫⁻ t in Set.Ioc (0 : ℝ) 1,
              ‖b (m + 1) * QFun n (m + 1) t * Real.cos ((k : ℝ) * Real.pi * t)‖ₑ
          ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (b (m + 1)) :=
            lintegral_mono_ae hbound_ae
        _ = ENNReal.ofReal (b (m + 1)) * volume.restrict (Set.Ioc (0 : ℝ) 1) Set.univ := by
            simp
        _ = ENNReal.ofReal (b (m + 1)) := by
            simp [Real.volume_Ioc]
  rw [hswap]
  have hterm_nonneg : ∀ m : ℕ,
      0 ≤ ∫ t in (0 : ℝ)..1,
        b (m + 1) * QFun n (m + 1) t * Real.cos ((k : ℝ) * Real.pi * t) := by
    intro m
    have hpull : (∫ t in (0 : ℝ)..1,
        b (m + 1) * QFun n (m + 1) t * Real.cos ((k : ℝ) * Real.pi * t)) =
        (b (m + 1) / 2) * rescaledCosineCoeff (QFun n (m + 1)) k := by
      rw [rescaledCosineCoeff_def]
      have hrew_m : ∀ t : ℝ,
          b (m + 1) * QFun n (m + 1) t * Real.cos ((k : ℝ) * Real.pi * t) =
          b (m + 1) * (QFun n (m + 1) t * Real.cos ((k : ℝ) * Real.pi * t)) := fun t ↦ by ring
      simp_rw [hrew_m]
      rw [intervalIntegral.integral_const_mul]
      ring
    rw [hpull]
    exact mul_nonneg (div_nonneg (hb_nonneg (m + 1)) zero_le_two)
      (rescaledCosineCoeff_QFun_nonneg hn (m + 1) k)
  have hfirst_nonneg :
      0 ≤ ∫ t in (0 : ℝ)..1, (b 0 / 2) * Real.cos ((k : ℝ) * Real.pi * t) := by
    rw [intervalIntegral.integral_const_mul]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp only [Nat.cast_zero, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, mul_one]
      exact div_nonneg (hb_nonneg 0) zero_le_two
    · have hsub := intervalIntegral.integral_comp_mul_left
        (fun x : ℝ ↦ Real.cos x) (show (k : ℝ) * Real.pi ≠ 0 by positivity) (a := 0) (b := 1)
      simp only [mul_zero, mul_one, smul_eq_mul] at hsub
      have hcos_int : ∫ x in (0 : ℝ)..(k : ℝ) * Real.pi, Real.cos x =
          Real.sin ((k : ℝ) * Real.pi) - Real.sin 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ ↦ Real.hasDerivAt_sin x)
          (Real.continuous_cos.intervalIntegrable 0 ((k : ℝ) * Real.pi))
      rw [hsub, hcos_int, Real.sin_zero, sub_zero, Real.sin_nat_mul_pi, mul_zero, mul_zero]
  exact mul_nonneg zero_le_two (add_nonneg hfirst_nonneg (tsum_nonneg hterm_nonneg))

/-- Summability of the cosine coefficients of $B_n[f]$ via the endpoint formula, which bounds
$|\widehat{B_n[f]}_k| = O(k^{-2})$. -/
theorem summable_cosineCoeffPi_bernsteinOpPi (n : ℕ) (f : ℝ → ℝ) :
    Summable (cosineCoeffPi (bernsteinOpPi n f)) := by
  let P := bernsteinPolyPi n f
  let C : ℝ := 2 * ∑ r ∈ Finset.range ((n + 1) / 2),
    (|(Polynomial.derivative^[2 * r + 1] P).eval 1| +
      |(Polynomial.derivative^[2 * r + 1] P).eval 0|) / Real.pi ^ (2 * r + 2)
  have hbound : ∀ k : ℕ, 1 ≤ k → ‖cosineCoeffPi (bernsteinOpPi n f) k‖ ≤ C / (k : ℝ) ^ 2 := by
    intro k hk
    rw [Real.norm_eq_abs, cosineCoeffPi_eq_rescaledCosineCoeff]
    have heq_P : rescaledCosineCoeff (fun t ↦ bernsteinOpPi n f (Real.pi * t)) k =
        rescaledCosineCoeff (fun t ↦ P.eval t) k := by
      rw [rescaledCosineCoeff_def, rescaledCosineCoeff_def]
      congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [eval_bernsteinPolyPi]
    rw [heq_P, rescaledCosineCoeff_polynomial_eq
      (Polynomial.natDegree_le_iff_degree_le.mp (natDegree_bernsteinPolyPi_le n f)) hk]
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    calc |2 * ∑ r ∈ Finset.range ((n + 1) / 2),
            (-1 : ℝ) ^ r *
              (((-1 : ℝ) ^ k * (Polynomial.derivative^[2 * r + 1] P).eval 1 -
                (Polynomial.derivative^[2 * r + 1] P).eval 0) /
                ((k : ℝ) * Real.pi) ^ (2 * r + 2))|
        = 2 * |∑ r ∈ Finset.range ((n + 1) / 2),
            (-1 : ℝ) ^ r *
              (((-1 : ℝ) ^ k * (Polynomial.derivative^[2 * r + 1] P).eval 1 -
                (Polynomial.derivative^[2 * r + 1] P).eval 0) /
                ((k : ℝ) * Real.pi) ^ (2 * r + 2))| := by
          rw [abs_mul, abs_of_pos zero_lt_two]
      _ ≤ 2 * ∑ r ∈ Finset.range ((n + 1) / 2),
            |(-1 : ℝ) ^ r *
              (((-1 : ℝ) ^ k * (Polynomial.derivative^[2 * r + 1] P).eval 1 -
                (Polynomial.derivative^[2 * r + 1] P).eval 0) /
                ((k : ℝ) * Real.pi) ^ (2 * r + 2))| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ 2 * ∑ r ∈ Finset.range ((n + 1) / 2),
            ((|(Polynomial.derivative^[2 * r + 1] P).eval 1| +
              |(Polynomial.derivative^[2 * r + 1] P).eval 0|) / Real.pi ^ (2 * r + 2)) /
              (k : ℝ) ^ 2 := by
          gcongr with r _
          have hkpi : (0 : ℝ) < ((k : ℝ) * Real.pi) ^ (2 * r + 2) := by positivity
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div, abs_of_pos hkpi]
          have hnum : |(-1 : ℝ) ^ k * (Polynomial.derivative^[2 * r + 1] P).eval 1 -
              (Polynomial.derivative^[2 * r + 1] P).eval 0| ≤
              |(Polynomial.derivative^[2 * r + 1] P).eval 1| +
              |(Polynomial.derivative^[2 * r + 1] P).eval 0| := by
            calc |(-1 : ℝ) ^ k * (Polynomial.derivative^[2 * r + 1] P).eval 1 -
                    (Polynomial.derivative^[2 * r + 1] P).eval 0|
                ≤ |(-1 : ℝ) ^ k * (Polynomial.derivative^[2 * r + 1] P).eval 1| +
                    |(Polynomial.derivative^[2 * r + 1] P).eval 0| := abs_sub _ _
              _ = |(Polynomial.derivative^[2 * r + 1] P).eval 1| +
                    |(Polynomial.derivative^[2 * r + 1] P).eval 0| := by
                  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have hpow_ge : Real.pi ^ (2 * r + 2) * (k : ℝ) ^ 2 ≤
              ((k : ℝ) * Real.pi) ^ (2 * r + 2) := by
            rw [mul_pow, mul_comm]
            have hk_pow : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ (2 * r + 2) :=
              pow_le_pow_right₀ hk_ge1 (by omega)
            gcongr
          rw [div_div]
          exact div_le_div₀ (by positivity) hnum (by positivity) hpow_ge
      _ = C / (k : ℝ) ^ 2 := by
          dsimp only [C]
          rw [← Finset.sum_div]
          ring
  rw [← summable_nat_add_iff 1]
  have hp : Summable (fun k : ℕ ↦ C * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : (1 : ℕ) < 2))).mul_left C
  refine Summable.of_norm_bounded hp fun k ↦ ?_
  have h1 := hbound (k + 1) (by omega)
  linarith [show C / ((k + 1 : ℕ) : ℝ) ^ 2 = C * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) by ring]

/-! ### Uniqueness of cosine series on $[0, \pi]$ and Main Theorem -/

private noncomputable def circleEvenLift (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 Real.pi)) :
    C(AddCircle (2 * Real.pi), ℂ) :=
  ⟨fun z ↦ (g (Circle.geodesicDist (AddCircle.toCircle z) 1) : ℂ), by
    have hcont : Continuous (fun z : AddCircle (2 * Real.pi) ↦
        Circle.geodesicDist (AddCircle.toCircle z) 1) :=
      Circle.continuous_geodesicDist.comp
        ((AddCircle.continuous_toCircle (T := 2 * Real.pi)).prodMk continuous_const)
    exact continuousOn_univ.mp
      (Complex.continuous_ofReal.comp_continuousOn (hg.comp hcont.continuousOn
        (fun z _ ↦ ⟨Circle.geodesicDist_nonneg _ _, Circle.geodesicDist_le_pi _ _⟩)))⟩

private lemma toCircle_coe_two_pi' (θ : ℝ) :
    AddCircle.toCircle (θ : AddCircle (2 * Real.pi)) = Circle.exp θ := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine Subtype.ext (Complex.ext ?_ ?_)
  · have hre := AddCircle.re_toCircle_coe (2 * Real.pi) θ
    rw [hre]
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    congr 1
    field_simp [hpi]
  · have him := AddCircle.im_toCircle_coe (2 * Real.pi) θ
    rw [him]
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    congr 1
    field_simp [hpi]

private lemma geodesicDist_exp_one' (θ : ℝ) (h0 : 0 ≤ θ) (h2pi : θ ≤ 2 * Real.pi) :
    Circle.geodesicDist (Circle.exp θ) 1 = min θ (2 * Real.pi - θ) := by
  rw [Circle.geodesicDist_one_right]
  rcases le_or_gt θ Real.pi with hpi | hpi
  · rw [Circle.coe_exp, Complex.arg_exp_mul_I,
      toIocMod_eq_self Real.two_pi_pos |>.mpr ⟨by linarith [Real.pi_pos], by linarith⟩,
      abs_of_nonneg h0, min_eq_left (by linarith)]
  · have h1 := Circle.exp_int_mul_two_pi (-1)
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h1
    have hsub : Circle.exp θ = Circle.exp (θ - 2 * Real.pi) := by
      rw [sub_eq_add_neg, Circle.exp_add, h1, mul_one]
    rw [hsub, Circle.coe_exp, Complex.arg_exp_mul_I,
      toIocMod_eq_self Real.two_pi_pos |>.mpr ⟨by linarith, by linarith⟩,
      abs_of_nonpos (by linarith), neg_sub, min_eq_right (by linarith)]

private lemma continuousOn_comp_min_two_pi {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 Real.pi)) :
    ContinuousOn (fun θ : ℝ ↦ u (min θ (2 * Real.pi - θ))) (Set.Icc 0 (2 * Real.pi)) := by
  have hmin_cont : Continuous (fun θ : ℝ ↦ min θ (2 * Real.pi - θ)) :=
    continuous_id.min (continuous_const.sub continuous_id)
  refine hu.comp hmin_cont.continuousOn fun θ hθ ↦ ⟨le_min hθ.1 (by linarith [hθ.2]), ?_⟩
  rcases le_or_gt θ Real.pi with h | h
  · exact min_le_of_left_le h
  · exact min_le_of_right_le (by linarith [hθ.2])

private lemma eq_zero_of_cosineCoeffPi_eq_zero {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 Real.pi))
    (hzero : ∀ m : ℕ, cosineCoeffPi u m = 0) :
    ∀ x ∈ Set.Icc 0 Real.pi, u x = 0 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have _ : Fact (0 < 2 * Real.pi) := ⟨h2pi⟩
  let uCirc := circleEvenLift u hu
  have hcoeff : ∀ k : ℤ, fourierCoeff (T := 2 * Real.pi) uCirc k = 0 := by
    intro k
    rw [fourierCoeff_eq_intervalIntegral uCirc k 0, zero_add]
    have hcongr : EqOn
        (fun θ : ℝ ↦ fourier (-k) (θ : AddCircle (2 * Real.pi)) •
          uCirc (θ : AddCircle (2 * Real.pi)))
        (fun θ : ℝ ↦
          ((u (min θ (2 * Real.pi - θ)) * Real.cos ((k.natAbs : ℝ) * θ) : ℝ) : ℂ) -
          Complex.I * ((u (min θ (2 * Real.pi - θ)) * Real.sin ((k : ℝ) * θ) : ℝ) : ℂ))
        (Set.uIcc 0 (2 * Real.pi)) := by
      intro θ hθ
      rw [Set.uIcc_of_le h2pi.le] at hθ
      have hd : Circle.geodesicDist (AddCircle.toCircle (θ : AddCircle (2 * Real.pi))) 1 =
          min θ (2 * Real.pi - θ) := by
        rw [toCircle_coe_two_pi']
        exact geodesicDist_exp_one' θ hθ.1 hθ.2
      simp only [uCirc, circleEvenLift, ContinuousMap.coe_mk, hd, smul_eq_mul, fourier_coe_apply]
      have harg : 2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (θ : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
          ((-((k : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        field_simp [h2pi.ne']
      rw [harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      have hcos_nat : Real.cos ((k : ℝ) * θ) = Real.cos ((k.natAbs : ℝ) * θ) := by
        rcases le_or_gt 0 k with hk0 | hk0
        · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
          simp
        · obtain ⟨m, rfl⟩ := Int.eq_negSucc_of_lt_zero hk0
          simp only [Int.natAbs_negSucc, Int.cast_negSucc]
          rw [neg_mul, Real.cos_neg]
      rw [hcos_nat]
      push_cast
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hcont_re : IntervalIntegrable
        (fun θ : ℝ ↦ ((u (min θ (2 * Real.pi - θ)) * Real.cos ((k.natAbs : ℝ) * θ) : ℝ) : ℂ))
        volume 0 (2 * Real.pi) :=
      (Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_comp_min_two_pi hu).mul
          (by fun_prop : Continuous fun θ : ℝ ↦
            Real.cos ((k.natAbs : ℝ) * θ)).continuousOn)).intervalIntegrable_of_Icc h2pi.le
    have hcont_im : IntervalIntegrable
        (fun θ : ℝ ↦
          Complex.I * ((u (min θ (2 * Real.pi - θ)) * Real.sin ((k : ℝ) * θ) : ℝ) : ℂ))
        volume 0 (2 * Real.pi) :=
      ((Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_comp_min_two_pi hu).mul
          (by fun_prop : Continuous fun θ : ℝ ↦
            Real.sin ((k : ℝ) * θ)).continuousOn)).const_mul Complex.I).intervalIntegrable_of_Icc
        h2pi.le
    rw [intervalIntegral.integral_sub hcont_re hcont_im]
    have hre0 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((u (min θ (2 * Real.pi - θ)) * Real.cos ((k.natAbs : ℝ) * θ) : ℝ) : ℂ)) = 0 := by
      rw [intervalIntegral.integral_ofReal]
      have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          u (min θ (2 * Real.pi - θ)) * Real.cos ((k.natAbs : ℝ) * θ) =
          (∫ θ in (0 : ℝ)..Real.pi,
            u (min θ (2 * Real.pi - θ)) * Real.cos ((k.natAbs : ℝ) * θ)) +
          (∫ θ in Real.pi..(2 * Real.pi),
            u (min θ (2 * Real.pi - θ)) * Real.cos ((k.natAbs : ℝ) * θ)) := by
        have hint_all : IntervalIntegrable
            (fun θ : ℝ ↦ u (min θ (2 * Real.pi - θ)) * Real.cos ((k.natAbs : ℝ) * θ))
            volume 0 (2 * Real.pi) :=
          ((continuousOn_comp_min_two_pi hu).mul
            (by fun_prop : Continuous fun θ : ℝ ↦
              Real.cos ((k.natAbs : ℝ) * θ)).continuousOn).intervalIntegrable_of_Icc h2pi.le
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hint_all.mono_set (Set.uIcc_subset_uIcc_left
            (Set.mem_uIcc_of_le hpi.le (by linarith))))
          (hint_all.mono_set (Set.uIcc_subset_uIcc_right
            (Set.mem_uIcc_of_le hpi.le (by linarith))))).symm
      have hfirst : (∫ θ in (0 : ℝ)..Real.pi,
          u (min θ (2 * Real.pi - θ)) * Real.cos ((k.natAbs : ℝ) * θ)) =
          (Real.pi / 2) * cosineCoeffPi u k.natAbs := by
        have hcongr1 : EqOn
            (fun θ : ℝ ↦ u (min θ (2 * Real.pi - θ)) * Real.cos ((k.natAbs : ℝ) * θ))
            (fun θ : ℝ ↦ u θ * Real.cos ((k.natAbs : ℝ) * θ)) (Set.uIcc 0 Real.pi) := by
          intro θ hθ
          rw [Set.uIcc_of_le hpi.le] at hθ
          dsimp only
          rw [min_eq_left (by linarith [hθ.2])]
        rw [intervalIntegral.integral_congr hcongr1, cosineCoeffPi_def]
        field_simp [hpi.ne']
      have hsecond : (∫ θ in Real.pi..(2 * Real.pi),
          u (min θ (2 * Real.pi - θ)) * Real.cos ((k.natAbs : ℝ) * θ)) =
          (Real.pi / 2) * cosineCoeffPi u k.natAbs := by
        have hrefl := intervalIntegral.integral_comp_sub_left
          (fun θ : ℝ ↦ u (min θ (2 * Real.pi - θ)) * Real.cos ((k.natAbs : ℝ) * θ))
          (2 * Real.pi) (a := 0) (b := Real.pi)
        have hsub2 : 2 * Real.pi - Real.pi = Real.pi := by ring
        rw [sub_zero, hsub2] at hrefl
        rw [← hrefl]
        have hcongr2 : EqOn
            (fun θ : ℝ ↦ u (min (2 * Real.pi - θ) (2 * Real.pi - (2 * Real.pi - θ))) *
              Real.cos ((k.natAbs : ℝ) * (2 * Real.pi - θ)))
            (fun θ : ℝ ↦ u θ * Real.cos ((k.natAbs : ℝ) * θ)) (Set.uIcc 0 Real.pi) := by
          intro θ hθ
          rw [Set.uIcc_of_le hpi.le] at hθ
          dsimp only
          have hmin : min (2 * Real.pi - θ) (2 * Real.pi - (2 * Real.pi - θ)) = θ := by
            have : 2 * Real.pi - (2 * Real.pi - θ) = θ := by ring
            rw [this, min_eq_right (by linarith [hθ.2])]
          have hcos2 : Real.cos ((k.natAbs : ℝ) * (2 * Real.pi - θ)) =
              Real.cos ((k.natAbs : ℝ) * θ) := by
            have harg2 : (k.natAbs : ℝ) * (2 * Real.pi - θ) =
                -((k.natAbs : ℝ) * θ) + (k.natAbs : ℝ) * (2 * Real.pi) := by ring
            rw [harg2, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
          rw [hmin, hcos2]
        rw [intervalIntegral.integral_congr hcongr2, cosineCoeffPi_def]
        field_simp [hpi.ne']
      rw [hsplit, hfirst, hsecond, hzero k.natAbs, mul_zero, add_zero, Complex.ofReal_zero]
    have him0 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.I * ((u (min θ (2 * Real.pi - θ)) * Real.sin ((k : ℝ) * θ) : ℝ) : ℂ)) = 0 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
      have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          u (min θ (2 * Real.pi - θ)) * Real.sin ((k : ℝ) * θ) =
          (∫ θ in (0 : ℝ)..Real.pi,
            u (min θ (2 * Real.pi - θ)) * Real.sin ((k : ℝ) * θ)) +
          (∫ θ in Real.pi..(2 * Real.pi),
            u (min θ (2 * Real.pi - θ)) * Real.sin ((k : ℝ) * θ)) := by
        have hint_all : IntervalIntegrable
            (fun θ : ℝ ↦ u (min θ (2 * Real.pi - θ)) * Real.sin ((k : ℝ) * θ))
            volume 0 (2 * Real.pi) :=
          ((continuousOn_comp_min_two_pi hu).mul
            (by fun_prop : Continuous fun θ : ℝ ↦
              Real.sin ((k : ℝ) * θ)).continuousOn).intervalIntegrable_of_Icc h2pi.le
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hint_all.mono_set (Set.uIcc_subset_uIcc_left
            (Set.mem_uIcc_of_le hpi.le (by linarith))))
          (hint_all.mono_set (Set.uIcc_subset_uIcc_right
            (Set.mem_uIcc_of_le hpi.le (by linarith))))).symm
      have hrefl := intervalIntegral.integral_comp_sub_left
        (fun θ : ℝ ↦ u (min θ (2 * Real.pi - θ)) * Real.sin ((k : ℝ) * θ))
        (2 * Real.pi) (a := 0) (b := Real.pi)
      have hsub2 : 2 * Real.pi - Real.pi = Real.pi := by ring
      rw [sub_zero, hsub2] at hrefl
      have hneg_int : (∫ θ in Real.pi..(2 * Real.pi),
          u (min θ (2 * Real.pi - θ)) * Real.sin ((k : ℝ) * θ)) =
          -(∫ θ in (0 : ℝ)..Real.pi,
            u (min θ (2 * Real.pi - θ)) * Real.sin ((k : ℝ) * θ)) := by
        rw [← hrefl, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [Set.uIcc_of_le hpi.le] at hθ
        have hmin1 : min (2 * Real.pi - θ) (2 * Real.pi - (2 * Real.pi - θ)) = θ := by
          have : 2 * Real.pi - (2 * Real.pi - θ) = θ := by ring
          rw [this, min_eq_right (by linarith [hθ.2])]
        have hmin2 : min θ (2 * Real.pi - θ) = θ := min_eq_left (by linarith [hθ.2])
        have hsin2 : Real.sin ((k : ℝ) * (2 * Real.pi - θ)) = -Real.sin ((k : ℝ) * θ) := by
          have harg2 : (k : ℝ) * (2 * Real.pi - θ) =
              -((k : ℝ) * θ) + (k : ℤ) * (2 * Real.pi) := by ring
          rw [harg2, Real.sin_add_int_mul_two_pi, Real.sin_neg]
        rw [hmin1, hmin2, hsin2]
        ring
      rw [hsplit, hneg_int, add_neg_cancel, Complex.ofReal_zero, mul_zero]
    rw [hre0, him0, sub_zero, smul_zero]
  have hsum_fc : Summable (fourierCoeff (T := 2 * Real.pi) uCirc) := by
    rw [funext hcoeff]
    exact summable_zero
  have hfsum := has_pointwise_sum_fourier_series_of_summable hsum_fc
  intro x hx
  have hpt := hfsum (x : AddCircle (2 * Real.pi))
  have h0sum : HasSum (fun _ : ℤ ↦ (0 : ℂ)) 0 := hasSum_zero
  have heq0 : uCirc (x : AddCircle (2 * Real.pi)) = 0 := by
    refine hpt.unique ?_
    convert h0sum using 1
    ext k
    rw [hcoeff k, zero_smul]
  have hval : (uCirc (x : AddCircle (2 * Real.pi))).re = u x := by
    simp only [uCirc, circleEvenLift, ContinuousMap.coe_mk, Complex.ofReal_re,
      toCircle_coe_two_pi']
    rw [geodesicDist_exp_one' x hx.1 (by linarith [hx.2]), min_eq_left (by linarith [hx.2])]
  rw [← hval, heq0, Complex.zero_re]

/-- **Main Theorem**: for every integer $n \ge 1$, the Bernstein operator
$B_n$ preserves positive-definiteness on $S^1$. -/
theorem bernsteinOpPi_isPositiveDefiniteOnCircle {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : IsPositiveDefiniteOnCircle f) :
    IsPositiveDefiniteOnCircle (bernsteinOpPi n f) := by
  rw [isPositiveDefiniteOnCircle_iff_cosineSeries]
  let b : ℕ → ℝ := cosineCoeffPi (bernsteinOpPi n f)
  have hb_nonneg : ∀ k, 0 ≤ b k := cosineCoeffPi_bernsteinOpPi_nonneg hn hf
  have hb_sum : Summable b := summable_cosineCoeffPi_bernsteinOpPi n f
  have hb_succ : Summable (fun k : ℕ ↦ b (k + 1)) := (summable_nat_add_iff 1).mpr hb_sum
  refine ⟨b, hb_nonneg, hb_sum, ?_⟩
  let h : ℝ → ℝ := fun x ↦ b 0 / 2 + ∑' k : ℕ, b (k + 1) * Real.cos ((k + 1 : ℕ) * x)
  have hh_cont : ContinuousOn h (Set.Icc 0 Real.pi) := by
    have hts : ContinuousOn
        (fun x : ℝ ↦ ∑' k : ℕ, b (k + 1) * Real.cos ((k + 1 : ℕ) * x)) (Set.Icc 0 Real.pi) := by
      refine continuousOn_tsum (fun k ↦ by fun_prop) hb_succ (fun k x _ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb_nonneg (k + 1))]
      exact mul_le_of_le_one_right (hb_nonneg (k + 1)) (Real.abs_cos_le_one _)
    exact continuousOn_const.add hts
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hh_coeff : ∀ m : ℕ, cosineCoeffPi h m = b m := by
    intro m
    rw [cosineCoeffPi_def]
    have hrew : ∀ x : ℝ, h x * Real.cos ((m : ℝ) * x) =
        (b 0 / 2) * Real.cos ((m : ℝ) * x) +
          ∑' k : ℕ, b (k + 1) * Real.cos ((k + 1 : ℕ) * x) * Real.cos ((m : ℝ) * x) := by
      intro x
      dsimp only [h]
      rw [add_mul]
      congr 1
      have hs_x : Summable (fun k : ℕ ↦ b (k + 1) * Real.cos ((k + 1 : ℕ) * x)) := by
        refine Summable.of_norm_bounded (g := fun k ↦ b (k + 1)) hb_succ (fun k ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb_nonneg (k + 1))]
        exact mul_le_of_le_one_right (hb_nonneg (k + 1)) (Real.abs_cos_le_one _)
      rw [← tsum_mul_right]
    simp_rw [hrew]
    have hint1 : IntervalIntegrable
        (fun x : ℝ ↦ (b 0 / 2) * Real.cos ((m : ℝ) * x)) volume 0 Real.pi :=
      (by fun_prop : Continuous fun x : ℝ ↦
        (b 0 / 2) * Real.cos ((m : ℝ) * x)).intervalIntegrable 0 Real.pi
    have hint2 : IntervalIntegrable
        (fun x : ℝ ↦ ∑' k : ℕ, b (k + 1) * Real.cos ((k + 1 : ℕ) * x) * Real.cos ((m : ℝ) * x))
        volume 0 Real.pi :=
      ((hh_cont.sub
          (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ b 0 / 2) (Set.Icc 0 Real.pi))).mul
        (by fun_prop : Continuous fun x : ℝ ↦ Real.cos ((m : ℝ) * x)).continuousOn).congr
        (fun x _ ↦ by
          change ∑' k : ℕ, b (k + 1) * Real.cos ((k + 1 : ℕ) * x) * Real.cos ((m : ℝ) * x) =
            ((b 0 / 2 + ∑' k : ℕ, b (k + 1) * Real.cos ((k + 1 : ℕ) * x)) - b 0 / 2) *
              Real.cos ((m : ℝ) * x)
          rw [add_sub_cancel_left, ← tsum_mul_right]) |>.intervalIntegrable_of_Icc hpi.le
    rw [intervalIntegral.integral_add hint1 hint2]
    have hswap : (∫ x in (0 : ℝ)..Real.pi,
        ∑' k : ℕ, b (k + 1) * Real.cos ((k + 1 : ℕ) * x) * Real.cos ((m : ℝ) * x)) =
        ∑' k : ℕ, ∫ x in (0 : ℝ)..Real.pi,
          b (k + 1) * Real.cos ((k + 1 : ℕ) * x) * Real.cos ((m : ℝ) * x) := by
      rw [intervalIntegral.integral_of_le hpi.le]
      simp_rw [intervalIntegral.integral_of_le hpi.le]
      refine MeasureTheory.integral_tsum
        (fun k ↦ (by fun_prop : Continuous _).aestronglyMeasurable) ?_
      have hfin : (∑' k : ℕ, ENNReal.ofReal (b (k + 1) * Real.pi)) < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun k ↦ mul_nonneg (hb_nonneg (k + 1)) hpi.le) (hb_succ.mul_right Real.pi)]
        exact ENNReal.ofReal_lt_top
      refine ne_top_of_le_ne_top hfin.ne (tsum_le_tsum fun k ↦ ?_)
      have hbound_ae : ∀ᵐ x ∂ (volume.restrict (Set.Ioc (0 : ℝ) Real.pi)),
          ‖b (k + 1) * Real.cos ((k + 1 : ℕ) * x) * Real.cos ((m : ℝ) * x)‖ₑ ≤
            ENNReal.ofReal (b (k + 1)) := by
        refine (ae_restrict_mem measurableSet_Ioc).mono fun x _ ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (hb_nonneg (k + 1))]
        rw [abs_mul, abs_mul, abs_of_nonneg (hb_nonneg (k + 1))]
        calc b (k + 1) * |Real.cos ((k + 1 : ℕ) * x)| * |Real.cos ((m : ℝ) * x)|
            ≤ b (k + 1) * 1 * 1 :=
              mul_le_mul
                ((mul_le_of_le_one_right
                  (hb_nonneg (k + 1)) (Real.abs_cos_le_one _)).trans_eq (mul_one _).symm)
                (Real.abs_cos_le_one _) (abs_nonneg _) (mul_nonneg (hb_nonneg (k + 1)) zero_le_one)
          _ = b (k + 1) := by ring
      calc ∫⁻ t in Set.Ioc (0 : ℝ) Real.pi,
              ‖b (k + 1) * Real.cos ((k + 1 : ℕ) * t) * Real.cos ((m : ℝ) * t)‖ₑ
          ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) Real.pi, ENNReal.ofReal (b (k + 1)) :=
            lintegral_mono_ae hbound_ae
        _ = ENNReal.ofReal (b (k + 1)) * volume.restrict (Set.Ioc (0 : ℝ) Real.pi) Set.univ := by
            simp
        _ = ENNReal.ofReal (b (k + 1) * Real.pi) := by
            simp [Real.volume_Ioc, ENNReal.ofReal_mul (hb_nonneg (k + 1))]
    rw [hswap]
    have horth_cos : ∀ (p q : ℕ),
        (∫ x in (0 : ℝ)..Real.pi, Real.cos ((p : ℝ) * x) * Real.cos ((q : ℝ) * x)) =
        if p = q then (if p = 0 then Real.pi else Real.pi / 2) else 0 := by
      intro p q
      have hprod : ∀ x : ℝ, Real.cos ((p : ℝ) * x) * Real.cos ((q : ℝ) * x) =
          (Real.cos (((p : ℝ) - (q : ℝ)) * x) + Real.cos (((p : ℝ) + (q : ℝ)) * x)) / 2 := by
        intro x
        have h1 := Real.cos_add ((p : ℝ) * x) ((q : ℝ) * x)
        have h2 := Real.cos_sub ((p : ℝ) * x) ((q : ℝ) * x)
        have ha : (p : ℝ) * x + (q : ℝ) * x = ((p : ℝ) + (q : ℝ)) * x := by ring
        have hb : (p : ℝ) * x - (q : ℝ) * x = ((p : ℝ) - (q : ℝ)) * x := by ring
        rw [ha] at h1
        rw [hb] at h2
        linarith
      simp_rw [hprod]
      have hint_a : IntervalIntegrable
          (fun x : ℝ ↦ Real.cos (((p : ℝ) - (q : ℝ)) * x)) volume 0 Real.pi :=
        (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
      have hint_b : IntervalIntegrable
          (fun x : ℝ ↦ Real.cos (((p : ℝ) + (q : ℝ)) * x)) volume 0 Real.pi :=
        (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add hint_a hint_b]
      have hint_z : ∀ (z : ℤ),
          (∫ x in (0 : ℝ)..Real.pi, Real.cos ((z : ℝ) * x)) =
          if z = 0 then Real.pi else 0 := by
        intro z
        split_ifs with hz
        · subst hz; simp
        · have hz_ne : (z : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hz
          have hsub := intervalIntegral.integral_comp_mul_left
            (fun y : ℝ ↦ Real.cos y) hz_ne (a := 0) (b := Real.pi)
          simp only [mul_zero, smul_eq_mul] at hsub
          have hcos_int : ∫ x in (0 : ℝ)..(z : ℝ) * Real.pi, Real.cos x =
              Real.sin ((z : ℝ) * Real.pi) - Real.sin 0 :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun x _ ↦ Real.hasDerivAt_sin x)
              (Real.continuous_cos.intervalIntegrable 0 ((z : ℝ) * Real.pi))
          rw [hsub, hcos_int, Real.sin_zero, sub_zero]
          have hsin_z : Real.sin ((z : ℝ) * Real.pi) = 0 := by
            rcases le_or_gt 0 z with hz0 | hz0
            · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
              simp [Real.sin_nat_mul_pi]
            · obtain ⟨r, rfl⟩ := Int.eq_negSucc_of_lt_zero hz0
              have harg : (Int.negSucc r : ℝ) * Real.pi = -(((r + 1 : ℕ) : ℝ) * Real.pi) := by
                push_cast; ring
              rw [harg, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero]
          rw [hsin_z, mul_zero]
      have ha_z : (∫ x in (0 : ℝ)..Real.pi, Real.cos (((p : ℝ) - (q : ℝ)) * x)) =
          ∫ x in (0 : ℝ)..Real.pi, Real.cos ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * x) := by
        congr 1; ext x; push_cast; rfl
      have hb_z : (∫ x in (0 : ℝ)..Real.pi, Real.cos (((p : ℝ) + (q : ℝ)) * x)) =
          ∫ x in (0 : ℝ)..Real.pi, Real.cos ((((p : ℤ) + (q : ℤ) : ℤ) : ℝ) * x) := by
        congr 1; ext x; push_cast; rfl
      rw [ha_z, hb_z, hint_z ((p : ℤ) - (q : ℤ)), hint_z ((p : ℤ) + (q : ℤ))]
      by_cases hpq : p = q
      · subst hpq
        simp only [sub_self, ↓reduceIte]
        by_cases hp0 : p = 0
        · subst hp0; simp
        · have hne : (p : ℤ) + (p : ℤ) ≠ 0 := by omega
          simp [hp0, hne]
      · have hne1 : (p : ℤ) - (q : ℤ) ≠ 0 := by omega
        have hne2 : (p : ℤ) + (q : ℤ) ≠ 0 := by omega
        simp [hpq, hne1, hne2]
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hts0 : (∑' k : ℕ, ∫ x in (0 : ℝ)..Real.pi,
          b (k + 1) * Real.cos ((k + 1 : ℕ) * x)) = 0 := by
        have hterm0 : ∀ k : ℕ,
            (∫ x in (0 : ℝ)..Real.pi, b (k + 1) * Real.cos ((k + 1 : ℕ) * x)) = 0 := by
          intro k
          rw [intervalIntegral.integral_const_mul]
          have h1 := horth_cos (k + 1) 0
          simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at h1
          rw [h1]
          simp
        simp_rw [hterm0, tsum_zero]
      rw [hts0, add_zero]
      field_simp [hpi.ne']
    · have hfirst0 : (∫ x in (0 : ℝ)..Real.pi, (b 0 / 2) * Real.cos ((m : ℝ) * x)) = 0 := by
        rw [intervalIntegral.integral_const_mul]
        have h1 := horth_cos m 0
        simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at h1
        rw [h1]
        simp [hm1.ne']
      rw [hfirst0, zero_add]
      obtain ⟨m₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm1.ne'
      have hterm_k : ∀ k : ℕ,
          (∫ x in (0 : ℝ)..Real.pi,
            b (k + 1) * Real.cos ((k + 1 : ℕ) * x) * Real.cos (((m₀ + 1 : ℕ) : ℝ) * x)) =
          if k = m₀ then b (m₀ + 1) * (Real.pi / 2) else 0 := by
        intro k
        have hpull : (∫ x in (0 : ℝ)..Real.pi,
            b (k + 1) * Real.cos ((k + 1 : ℕ) * x) * Real.cos (((m₀ + 1 : ℕ) : ℝ) * x)) =
            b (k + 1) * ∫ x in (0 : ℝ)..Real.pi,
              Real.cos (((k + 1 : ℕ) : ℝ) * x) * Real.cos (((m₀ + 1 : ℕ) : ℝ) * x) := by
          have hrew_k : ∀ x : ℝ,
              b (k + 1) * Real.cos ((k + 1 : ℕ) * x) * Real.cos (((m₀ + 1 : ℕ) : ℝ) * x) =
              b (k + 1) *
                (Real.cos (((k + 1 : ℕ) : ℝ) * x) * Real.cos (((m₀ + 1 : ℕ) : ℝ) * x)) :=
            fun x ↦ by ring
          simp_rw [hrew_k, intervalIntegral.integral_const_mul]
        rw [hpull, horth_cos (k + 1) (m₀ + 1)]
        by_cases hkm : k = m₀
        · subst hkm; simp
        · split_ifs with h1 h2
          · omega
          · omega
          · exact mul_zero _
      simp_rw [hterm_k]
      rw [tsum_ite_eq]
      field_simp [hpi.ne']
  have hu_diff : ∀ x ∈ Set.Icc 0 Real.pi, (bernsteinOpPi n f - h) x = 0 := by
    refine eq_zero_of_cosineCoeffPi_eq_zero ((continuousOn_bernsteinOpPi n f).sub hh_cont) ?_
    intro m
    rw [cosineCoeffPi_def]
    have hsub_int : ∫ x in (0 : ℝ)..Real.pi,
        (bernsteinOpPi n f - h) x * Real.cos ((m : ℝ) * x) =
        (∫ x in (0 : ℝ)..Real.pi, bernsteinOpPi n f x * Real.cos ((m : ℝ) * x)) -
        (∫ x in (0 : ℝ)..Real.pi, h x * Real.cos ((m : ℝ) * x)) := by
      have hint_a : IntervalIntegrable
          (fun x : ℝ ↦ bernsteinOpPi n f x * Real.cos ((m : ℝ) * x)) volume 0 Real.pi :=
        ((continuousOn_bernsteinOpPi n f).mul
          (by fun_prop : Continuous fun x : ℝ ↦
            Real.cos ((m : ℝ) * x)).continuousOn).intervalIntegrable_of_Icc hpi.le
      have hint_b : IntervalIntegrable
          (fun x : ℝ ↦ h x * Real.cos ((m : ℝ) * x)) volume 0 Real.pi :=
        (hh_cont.mul
          (by fun_prop : Continuous fun x : ℝ ↦
            Real.cos ((m : ℝ) * x)).continuousOn).intervalIntegrable_of_Icc hpi.le
      have hrew_sub : ∀ x : ℝ, (bernsteinOpPi n f - h) x * Real.cos ((m : ℝ) * x) =
          bernsteinOpPi n f x * Real.cos ((m : ℝ) * x) - h x * Real.cos ((m : ℝ) * x) :=
        fun x ↦ by simp only [Pi.sub_apply]; ring
      simp_rw [hrew_sub]
      exact intervalIntegral.integral_sub hint_a hint_b
    rw [hsub_int, mul_sub]
    change cosineCoeffPi (bernsteinOpPi n f) m - cosineCoeffPi h m = 0
    rw [hh_coeff m]
    dsimp only [b]
    ring
  intro x hx
  have h0 := hu_diff x hx
  simp only [Pi.sub_apply, sub_eq_zero] at h0
  exact h0

end Papers.arxiv_2608_04836
