module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Dmitrishin, Daniel Gray, Alexander
   Stokolos, "Reciprocal Polynomials with Zeros on the Unit Circle and Derivatives of Chebyshev
   Polynomials of the Second Kind", arXiv:2602.19132, https://arxiv.org/abs/2602.19132. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2602_19132.BoundaryExamples
public import Papers.arxiv_2602_19132.MainIdentities

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.IntermediateValue

/-!
# Extremal Coefficient Bounds and Sharpness for Unit-Circle Reciprocal Polynomials

This module formalizes Section 4 ("Extremal properties of polynomials with zeros on the unit
circle", `main.tex` lines 417–466) and the reflected positive-coefficient extremal polynomial
remark (`main.tex` line 582) of Dmitrishin, Gray, and Stokolos, *Reciprocal Polynomials with Zeros
on the Unit Circle and Derivatives of Chebyshev Polynomials of the Second Kind*
(`arXiv:2602.19132v1`), proved in Lean with standard axioms:

1. **Sufficient $\ell^1$ unit-circle criterion**:
   `sum_abs_coeff_derivative_antisymmetricReciprocalPoly`,
   `allRootsOnUnitCircle_of_sum_abs_le_one`, and
   `allRootsOnUnitCircle_coeffSpacePoly_of_sum_abs_le_one`, proving that
   $\sum_{j=1}^s |\gamma_j| \le 1$ confines all complex zeros of $P(z)$ to the unit circle.
2. **Iterated formal derivatives, Gauss–Lucas disk invariance, Vieta bounds, and necessary
   extremal inequalities**: `iterate_derivative_succ_antisymmetricReciprocalPoly`,
   `hasRootsInClosedUnitDisk_derivative`, `hasRootsInClosedUnitDisk_iterate_derivative`,
   `norm_coeff_sub_multiset_prod_X_sub_C_le_choose`,
   `abs_gamma_le_extremalGamma_of_allRootsOnUnitCircle`,
   `abs_gamma_le_choose_of_allRootsOnUnitCircle`, and
   `abs_apply_le_extremalGamma_of_allRootsOnUnitCircle`.
3. **Coefficient-space geometry and box sharpness**: `unitCircleCoeffSet` ($\mathcal{U}_{N,s}$),
   `outerParallelepiped` ($\hat{\Pi}$), and `innerL1Cube` ($\tilde{\Pi}$), establishing the
   inclusion chain $\tilde{\Pi} \subseteq \mathcal{U}_{N,s} \subseteq \hat{\Pi}$, attainment at
   `extremalCoeffVec`, and minimality of $\hat{\Pi}$ among coordinatewise symmetric boxes.
4. **Sharpness of $\tilde{\Pi}$ and complete parity/mod-$4$ analysis of the sparse $s = 2$
   example**: general $\ell^1$-radius sharpness for even $N - s$
   (`not_l1Ball_subset_unitCircleCoeffSet_of_one_lt`) and complete analysis of
   $P(z) = (1 - z^{N+3}) + \gamma_2 (z^2 - z^{N+1})$ (`sparseGamma2Poly`), including the lower
   bound $\gamma_2 \ge -1$ for even $N$, the composition bridge $P(z) = q_{(N+3)/2}(z^2)$ for odd
   $N$, the counterexample $N = 5, \gamma_2 = 2$ refuting the unqualified $\gamma_2 \le 1$ claim
   for $N \equiv 1 \pmod 4$, the sharp upper bound $\gamma_2 \le 1$ for $N \equiv 3 \pmod 4$, and
   the sharp bound $|\gamma_2| \le \frac{N+3}{N-1}$ with attainment for $N \equiv 1 \pmod 4$.
5. **Positive-coefficient reflected extremal polynomials and non-degenerate joint witness**:
   `comp_neg_X_antisymmetricReciprocalPoly_of_even`, `extremalGamma_pos`,
   `coeff_nonneg_comp_neg_X_extremalAntisymmetricPoly`,
   `coeff_pos_comp_neg_X_extremalAntisymmetricPoly_of_le`,
   `coeff_pos_comp_neg_X_extremalAntisymmetricPoly_of_high`,
   `coeff_pos_comp_neg_X_extremalAntisymmetricPoly_self`,
   `allRootsOnUnitCircle_comp_neg_X_extremalAntisymmetricPoly`, and the intended-domain joint
   witness `extremalBounds_intended_domain_witness_six_two` at $N = 6, s = 2$.

## Main declarations

* `Papers.arxiv_2602_19132.allRootsOnUnitCircle_of_sum_abs_le_one`,
  `Papers.arxiv_2602_19132.allRootsOnUnitCircle_coeffSpacePoly_of_sum_abs_le_one`
* `Papers.arxiv_2602_19132.iterate_derivative_succ_antisymmetricReciprocalPoly`,
  `Papers.arxiv_2602_19132.hasRootsInClosedUnitDisk_iterate_derivative`,
  `Papers.arxiv_2602_19132.norm_coeff_sub_multiset_prod_X_sub_C_le_choose`
* `Papers.arxiv_2602_19132.abs_gamma_le_extremalGamma_of_allRootsOnUnitCircle`,
  `Papers.arxiv_2602_19132.abs_gamma_le_choose_of_allRootsOnUnitCircle`,
  `Papers.arxiv_2602_19132.abs_apply_le_extremalGamma_of_allRootsOnUnitCircle`
* `Papers.arxiv_2602_19132.unitCircleCoeffSet`,
  `Papers.arxiv_2602_19132.outerParallelepiped`,
  `Papers.arxiv_2602_19132.innerL1Cube`,
  `Papers.arxiv_2602_19132.extremalCoeffVec`,
  `Papers.arxiv_2602_19132.not_unitCircleCoeffSet_subset_of_lt_extremalGamma`,
  `Papers.arxiv_2602_19132.not_l1Ball_subset_unitCircleCoeffSet_of_one_lt`
* `Papers.arxiv_2602_19132.sparseGamma2Poly`,
  `Papers.arxiv_2602_19132.neg_one_le_of_allRootsOnUnitCircle_sparseGamma2Poly_even`,
  `Papers.arxiv_2602_19132.allRootsOnUnitCircle_sparseGamma2Poly_five_two`,
  `Papers.arxiv_2602_19132.le_one_of_allRootsOnUnitCircle_sparseGamma2Poly_four_mul_add_three`,
  `Papers.arxiv_2602_19132.abs_le_of_allRootsOnUnitCircle_sparseGamma2Poly_four_mul_add_one`
* `Papers.arxiv_2602_19132.comp_neg_X_antisymmetricReciprocalPoly_of_even`,
  `Papers.arxiv_2602_19132.coeff_nonneg_comp_neg_X_extremalAntisymmetricPoly`,
  `Papers.arxiv_2602_19132.coeff_pos_comp_neg_X_extremalAntisymmetricPoly_self`,
  `Papers.arxiv_2602_19132.extremalBounds_intended_domain_witness_six_two`

## Source correspondence

* `main.tex` (`arXiv:2602.19132v1`), Section 4 (lines 417–466) and
  Section 5 concluding remark (line 582):
  * `\label{lem3}` (lines 426–436): `sum_abs_coeff_derivative_antisymmetricReciprocalPoly`,
    `allRootsOnUnitCircle_of_sum_abs_le_one`,
    `allRootsOnUnitCircle_coeffSpacePoly_of_sum_abs_le_one`.
  * `\label{thm4}` and Eq. `\label{eqn9}` (lines 438–455):
    `iterate_derivative_succ_antisymmetricReciprocalPoly_eq_neg_sum`,
    `iterate_derivative_succ_antisymmetricReciprocalPoly`,
    `hasRootsInClosedUnitDisk_derivative`, `hasRootsInClosedUnitDisk_iterate_derivative`,
    `AllRootsOnUnitCircle.iterate_derivative_hasRootsInClosedUnitDisk`,
    `norm_coeff_multiset_prod_X_sub_C_le_choose`,
    `norm_coeff_sub_multiset_prod_X_sub_C_le_choose`,
    `abs_gamma_mul_factorial_le_choose_of_allRootsOnUnitCircle`,
    `abs_gamma_le_extremalGamma_of_allRootsOnUnitCircle`,
    `abs_gamma_le_choose_of_allRootsOnUnitCircle`,
    `abs_apply_le_extremalGamma_of_allRootsOnUnitCircle`.
  * Coefficient-space sets $\hat{\Pi}$ and $\tilde{\Pi}$ and unimprovability (lines 457–466):
    `unitCircleCoeffSet`, `outerParallelepiped`, `innerL1Cube`,
    `innerL1Cube_subset_unitCircleCoeffSet`, `unitCircleCoeffSet_subset_outerParallelepiped`,
    `extremalCoeffVec`, `extremalCoeffVec_mem_unitCircleCoeffSet`,
    `outerParallelepiped_minimal`, `not_unitCircleCoeffSet_subset_of_lt_extremalGamma`,
    `not_l1Ball_subset_unitCircleCoeffSet_of_one_lt`, `sparseGamma2Poly`.
  * Reflected positive-coefficient extremal polynomial $P(-z)$ (line 582):
    `comp_neg_X_antisymmetricReciprocalPoly_of_even`, `extremalGamma_pos`,
    `coeff_nonneg_comp_neg_X_extremalAntisymmetricPoly`,
    `coeff_pos_comp_neg_X_extremalAntisymmetricPoly_of_le`,
    `coeff_pos_comp_neg_X_extremalAntisymmetricPoly_of_high`,
    `coeff_pos_comp_neg_X_extremalAntisymmetricPoly_self`,
    `allRootsOnUnitCircle_comp_neg_X_extremalAntisymmetricPoly`.

## Formalization Notes

* **Abstract coefficient bound (`main.tex` line 38, `arXiv:2602.19132v1`)**: writes
  $|\gamma_j| \le \binom{s}{j}\binom{N+s+1}{j}^{-1}$ instead of the body's
  $\binom{s}{j}\binom{N+s+1}{j}\binom{N}{j}^{-1}$ (`thm4`). Refuted directly at $N = 1, s = 1$
  (`|\gamma_1| = 3 > 1/3`) in `abstract_coeff_bound_refutation`.
* **Section 4, sparse $s = 2$ upper bound for odd $N$ (`main.tex` line 465, `arXiv:2602.19132v1`)**:
  for $P(z) = (1 - z^{N+3}) + \gamma_2 (z^2 - z^{N+1})$, line 465 states that $\gamma_2 \le 1$ for
  odd $N$ and $\gamma_2 \ge -1$ for even $N$. When $N = 2m + 3$ is odd, substituting $w = z^2$
  identifies $P(z) = q_{m+3}(z^2)$ (`sparseGamma2Poly_two_mul_add_three_eq_comp_X_sq`), whose degree
  in $w$ is $k = (N + 3) / 2 = m + 3$. By the introductory quadrinomial bounds (`main.tex` lines
  68–71), the upper bound $\gamma_2 \le 1$ holds when $k$ is odd, i.e., $N \equiv 3 \pmod 4$
  (`le_one_of_allRootsOnUnitCircle_sparseGamma2Poly_four_mul_add_three`), whereas when $k$ is even,
  i.e., $N \equiv 1 \pmod 4$ ($N = 4m + 1$, $m \ge 1$), the sharp necessary and attainable upper
  bound is $\gamma_2 \le \frac{k}{k - 2} = \frac{N + 3}{N - 1} = \frac{m + 1}{m} > 1$
  (`abs_le_of_allRootsOnUnitCircle_sparseGamma2Poly_four_mul_add_one`,
  `allRootsOnUnitCircle_sparseGamma2Poly_four_mul_add_one_extremal`). In particular, at $N = 5$
  ($s = 2 \le 5$, $N$ odd) and $\gamma_2 = 2 > 1$,
  $P(z) = (1 - z^8) + 2(z^2 - z^6) = (1 - z^2)(1 + z^2)^3$ has all complex roots on the unit circle
  (`sparseGamma2Poly_five_two`, `allRootsOnUnitCircle_sparseGamma2Poly_five_two`).
-/

@[expose] public section

open scoped Nat Polynomial

namespace Papers.arxiv_2602_19132

noncomputable section

private lemma coeff_finset_sum_real {ι : Type*} (s : Finset ι) (F : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, F i).coeff k = ∑ i ∈ s, (F i).coeff k := by
  rw [← Polynomial.lcoeff_apply, map_sum]; rfl

private lemma cast_fac_ne_zero' (n : ℕ) : ((n ! : ℕ) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private lemma sum_Icc_one_coeffExt_eq (s : ℕ) (γ : Fin s → ℝ) (F : ℕ → ℝ → ℝ) :
    ∑ j ∈ Finset.Icc 1 s, F j (coeffExt s γ j) = ∑ i : Fin s, F (i.val + 1) (γ i) := by
  refine Finset.sum_bij (fun j hj ↦ ⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ h ↦ by
      rw [Finset.mem_Icc] at hj₁ hj₂
      have hv := congr_arg Fin.val h; dsimp at hv; omega)
    (fun i _ ↦ ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, i.isLt⟩, by ext; simp⟩)
    (fun j hj ↦ ?_)
  rw [Finset.mem_Icc] at hj
  let i : Fin s := ⟨j - 1, by omega⟩
  have hj_eq : j = i.val + 1 := by simp [i]; omega
  conv_lhs => rw [hj_eq]
  rw [coeffExt_succ]

/-! ### Section 1: Sufficient $\ell^1$ Coefficient Bound for Unit-Circle Roots -/

/-- `coeffSpacePoly N s γ` always vanishes at `1`. -/
@[simp]
theorem eval_one_coeffSpacePoly (N s : ℕ) (γ : Fin s → ℝ) :
    (coeffSpacePoly N s γ).eval 1 = 0 :=
  eval_one_antisymmetricReciprocalPoly N s (coeffExt s γ)

/-- When `N - s` is odd, `coeffSpacePoly N s γ` vanishes at `-1`. -/
theorem eval_neg_one_coeffSpacePoly_of_odd {N s : ℕ} (hodd : Odd (N - s)) (γ : Fin s → ℝ) :
    (coeffSpacePoly N s γ).eval (-1) = 0 :=
  eval_neg_one_antisymmetricReciprocalPoly_of_odd hodd (coeffExt s γ)

/-- When `s ≤ N` and `N - s` is even, `(coeffSpacePoly N s γ).eval (-1) = 2 * (1 + ∑ i, γ i)`. -/
theorem eval_neg_one_coeffSpacePoly_of_even {N s : ℕ} (hs : s ≤ N) (heven : Even (N - s))
    (γ : Fin s → ℝ) :
    (coeffSpacePoly N s γ).eval (-1) = 2 * (1 + ∑ i : Fin s, γ i) := by
  rw [coeffSpacePoly_eq_antisymmetricReciprocalPoly,
    eval_neg_one_antisymmetricReciprocalPoly_of_even hs heven (coeffExt_zero s γ),
    sum_Icc_one_coeffExt_eq s γ (fun _ x ↦ x)]

private lemma coeff_derivative_antisymmetricReciprocalPoly {N s : ℕ} (hs : s ≤ N) {γ : ℕ → ℝ}
    (hγ0 : γ 0 = 1) (k : ℕ) :
    (antisymmetricReciprocalPoly N s γ).derivative.coeff k =
      if k < s then (-1 : ℝ) ^ (k + 1) * γ (k + 1) * ((k + 1 : ℕ) : ℝ)
      else if N ≤ k ∧ k < N + s then
        -((-1 : ℝ) ^ (N + s - k) * γ (N + s - k) * ((k + 1 : ℕ) : ℝ))
      else if k = N + s then -((N + s + 1 : ℕ) : ℝ)
      else 0 := by
  rw [derivative_antisymmetricReciprocalPoly N s hγ0, neg_mul, Polynomial.coeff_add,
    Polynomial.coeff_neg, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, coeff_finset_sum_real]
  have hterm : ∀ j : ℕ,
      (Polynomial.C ((-1 : ℝ) ^ j * γ j) *
        (Polynomial.C (j : ℝ) * Polynomial.X ^ (j - 1) -
          Polynomial.C ((N + s + 1 - j : ℕ) : ℝ) * Polynomial.X ^ (N + s - j))).coeff k =
        ((-1 : ℝ) ^ j * γ j) *
          ((j : ℝ) * (if k = j - 1 then 1 else 0) -
            ((N + s + 1 - j : ℕ) : ℝ) * (if k = N + s - j then 1 else 0)) := fun j ↦ by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
  simp_rw [hterm]
  by_cases h1 : k < s
  · rw [ite_eq_left h1, ite_eq_right (by omega : k ≠ N + s), mul_zero, neg_zero, zero_add,
      Finset.sum_eq_single (k + 1)]
    · rw [Nat.add_sub_cancel, ite_eq_left rfl, ite_eq_right (by omega)]; ring
    · intro j hj hjk
      rw [Finset.mem_Icc] at hj
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring
    · intro hk'; exfalso; apply hk'; rw [Finset.mem_Icc]; omega
  · rw [ite_eq_right h1]
    by_cases h2 : N ≤ k ∧ k < N + s
    · rw [ite_eq_left h2, ite_eq_right (by omega : k ≠ N + s), mul_zero, neg_zero, zero_add,
        Finset.sum_eq_single (N + s - k)]
      · rw [ite_eq_right (by omega), show N + s - (N + s - k) = k by omega, ite_eq_left rfl,
          show N + s + 1 - (N + s - k) = k + 1 by omega]
        ring
      · intro j hj hjk
        rw [Finset.mem_Icc] at hj
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring
      · intro hk'; exfalso; apply hk'; rw [Finset.mem_Icc]; omega
    · rw [ite_eq_right h2]
      by_cases h3 : k = N + s
      · subst h3
        rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, Finset.sum_eq_zero]
        · ring
        · intro j hj
          rw [Finset.mem_Icc] at hj
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring
      · rw [ite_eq_right h3, ite_eq_right h3, mul_zero, neg_zero, zero_add]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring

/-- Exact degree `N + s` of `(antisymmetricReciprocalPoly N s γ).derivative` when `γ 0 = 1`. -/
theorem natDegree_derivative_antisymmetricReciprocalPoly (N s : ℕ) {γ : ℕ → ℝ} (hγ0 : γ 0 = 1) :
    (antisymmetricReciprocalPoly N s γ).derivative.natDegree = N + s := by
  let P := antisymmetricReciprocalPoly N s γ
  have hdegP : P.natDegree = N + s + 1 := natDegree_antisymmetricReciprocalPoly N s hγ0
  refine le_antisymm ?_ ?_
  · exact (Polynomial.natDegree_derivative_le P).trans (by omega)
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_derivative, ← hdegP, Polynomial.coeff_natDegree,
      leadingCoeff_antisymmetricReciprocalPoly N s hγ0]
    exact mul_ne_zero (by norm_num) (by positivity)

/-- Leading coefficient `-((N + s + 1 : ℕ) : ℝ)` of `(antisymmetricReciprocalPoly N s γ).derivative`
when `γ 0 = 1`. -/
theorem leadingCoeff_derivative_antisymmetricReciprocalPoly (N s : ℕ) {γ : ℕ → ℝ}
    (hγ0 : γ 0 = 1) :
    (antisymmetricReciprocalPoly N s γ).derivative.leadingCoeff = -((N + s + 1 : ℕ) : ℝ) := by
  have htop : (antisymmetricReciprocalPoly N s γ).coeff (N + s + 1) = -1 := by
    rw [← natDegree_antisymmetricReciprocalPoly N s hγ0, Polynomial.coeff_natDegree,
      leadingCoeff_antisymmetricReciprocalPoly N s hγ0]
  rw [Polynomial.leadingCoeff, natDegree_derivative_antisymmetricReciprocalPoly N s hγ0,
    Polynomial.coeff_derivative, htop]
  push_cast; ring

/-- Exact $\ell^1$ sum of the non-leading coefficients of
`(antisymmetricReciprocalPoly N s γ).derivative` when `s ≤ N` and `γ 0 = 1`:
$\sum_{k=0}^{N+s-1} |[z^k] P'(z)| = (N + s + 1) \sum_{j=1}^s |\gamma_j|$. -/
theorem sum_abs_coeff_derivative_antisymmetricReciprocalPoly {N s : ℕ} (hs : s ≤ N) {γ : ℕ → ℝ}
    (hγ0 : γ 0 = 1) :
    ∑ k ∈ Finset.range (N + s), |(antisymmetricReciprocalPoly N s γ).derivative.coeff k| =
      ((N + s + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.Icc 1 s, |γ j| := by
  let Q := (antisymmetricReciprocalPoly N s γ).derivative
  have hpart : Finset.range (N + s) =
      Finset.range s ∪ Finset.Ico s N ∪ Finset.Ico N (N + s) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hd12 : Disjoint (Finset.range s) (Finset.Ico s N) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
  have hd123 : Disjoint (Finset.range s ∪ Finset.Ico s N) (Finset.Ico N (N + s)) :=
    Finset.disjoint_left.mpr fun k hk12 hk3 ↦ by
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hk12 hk3; omega
  change ∑ k ∈ Finset.range (N + s), |Q.coeff k| = _
  rw [hpart, Finset.sum_union hd123, Finset.sum_union hd12]
  have hlow : ∑ k ∈ Finset.range s, |Q.coeff k| =
      ∑ j ∈ Finset.Icc 1 s, |γ j| * (j : ℝ) := by
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 1, by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega,
        by rw [Finset.mem_Icc] at hj; omega⟩)
      (fun k hk ↦ ?_)
    rw [Finset.mem_range] at hk
    dsimp only [Q]
    rw [coeff_derivative_antisymmetricReciprocalPoly hs hγ0 k, ite_eq_left hk, abs_mul, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul,
      show |((k + 1 : ℕ) : ℝ)| = ((k + 1 : ℕ) : ℝ) from abs_of_nonneg (by positivity)]
  have hmid : ∑ k ∈ Finset.Ico s N, |Q.coeff k| = 0 := Finset.sum_eq_zero fun k hk ↦ by
    rw [Finset.mem_Ico] at hk
    dsimp only [Q]
    rw [coeff_derivative_antisymmetricReciprocalPoly hs hγ0 k, ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), abs_zero]
  have hhigh : ∑ k ∈ Finset.Ico N (N + s), |Q.coeff k| =
      ∑ j ∈ Finset.Icc 1 s, |γ j| * ((N + s + 1 - j : ℕ) : ℝ) := by
    refine Finset.sum_bij (fun k _ ↦ N + s - k)
      (fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨N + s - j, by rw [Finset.mem_Icc] at hj; rw [Finset.mem_Ico]; omega,
        by rw [Finset.mem_Icc] at hj; omega⟩)
      (fun k hk ↦ ?_)
    rw [Finset.mem_Ico] at hk
    dsimp only [Q]
    rw [coeff_derivative_antisymmetricReciprocalPoly hs hγ0 k, ite_eq_right (by omega),
      ite_eq_left ⟨hk.1, hk.2⟩, abs_neg, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, show |((k + 1 : ℕ) : ℝ)| = ((k + 1 : ℕ) : ℝ) from abs_of_nonneg (by positivity),
      show N + s + 1 - (N + s - k) = k + 1 by omega]
  rw [hlow, hmid, add_zero, hhigh, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  rw [Nat.cast_sub (by omega : j ≤ N + s + 1)]
  push_cast; ring

/-- Sufficient $\ell^1$ condition for unit-circle roots: if `s ≤ N`, `γ 0 = 1`, and
`∑ j ∈ Finset.Icc 1 s, |γ j| ≤ 1`, then all complex zeros of `antisymmetricReciprocalPoly N s γ`
lie on the unit circle. -/
theorem allRootsOnUnitCircle_of_sum_abs_le_one {N s : ℕ} (hs : s ≤ N) {γ : ℕ → ℝ}
    (hγ0 : γ 0 = 1) (hsum : ∑ j ∈ Finset.Icc 1 s, |γ j| ≤ 1) :
    AllRootsOnUnitCircle (antisymmetricReciprocalPoly N s γ) := by
  by_cases hNs : N + s = 0
  · have hN0 : N = 0 := by omega
    have hs0 : s = 0 := by omega
    subst hN0 hs0
    have heq : antisymmetricReciprocalPoly 0 0 γ = (1 - Polynomial.X) ^ 1 := by
      rw [antisymmetricReciprocalPoly_def, Finset.sum_range_one, pow_zero, one_mul, hγ0,
        Polynomial.C_1, one_mul, pow_zero, Nat.sub_zero, pow_one, pow_one]
    rw [heq]
    exact allRootsOnUnitCircle_one_sub_X_pow 1
  · let P := antisymmetricReciprocalPoly N s γ
    have hdegP : 1 ≤ P.natDegree := by
      rw [natDegree_antisymmetricReciprocalPoly N s hγ0]; omega
    rw [allRootsOnUnitCircle_iff_isReciprocal_and_derivative_closedUnitDisk hdegP]
    refine ⟨(isAntisymmetricReciprocal_antisymmetricReciprocalPoly N s hγ0).isReciprocal, ?_⟩
    have hdegD : P.derivative.natDegree = N + s :=
      natDegree_derivative_antisymmetricReciprocalPoly N s hγ0
    apply hasRootsInClosedUnitDisk_of_sum_abs_coeff_le (by omega : 1 ≤ P.derivative.natDegree)
    rw [hdegD, sum_abs_coeff_derivative_antisymmetricReciprocalPoly hs hγ0,
      leadingCoeff_derivative_antisymmetricReciprocalPoly N s hγ0, abs_neg,
      abs_of_nonneg (by positivity)]
    calc ((N + s + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.Icc 1 s, |γ j|
      _ ≤ ((N + s + 1 : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ((N + s + 1 : ℕ) : ℝ) := mul_one _

/-- Vector-form sufficient $\ell^1$ condition for unit-circle roots: if `s ≤ N` and
`∑ i : Fin s, |γ i| ≤ 1`, then all complex zeros of `coeffSpacePoly N s γ` lie on the unit
circle. -/
theorem allRootsOnUnitCircle_coeffSpacePoly_of_sum_abs_le_one {N s : ℕ} (hs : s ≤ N)
    {γ : Fin s → ℝ} (hsum : ∑ i : Fin s, |γ i| ≤ 1) :
    AllRootsOnUnitCircle (coeffSpacePoly N s γ) := by
  rw [coeffSpacePoly_eq_antisymmetricReciprocalPoly]
  refine allRootsOnUnitCircle_of_sum_abs_le_one hs (coeffExt_zero s γ) ?_
  rwa [sum_Icc_one_coeffExt_eq s γ (fun _ x ↦ |x|)]

/-! ### Section 2: Iterated Derivatives, Gauss-Lucas, Vieta Bounds, and Extremal Inequalities -/

private lemma iterate_derivative_add (k : ℕ) (P Q : ℝ[X]) :
    Polynomial.derivative^[k] (P + Q) =
      Polynomial.derivative^[k] P + Polynomial.derivative^[k] Q := by
  induction k generalizing P Q with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Polynomial.derivative_add, ih,
      ← Function.iterate_succ_apply, ← Function.iterate_succ_apply]

private lemma iterate_derivative_sub (k : ℕ) (P Q : ℝ[X]) :
    Polynomial.derivative^[k] (P - Q) =
      Polynomial.derivative^[k] P - Polynomial.derivative^[k] Q := by
  induction k generalizing P Q with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Polynomial.derivative_sub, ih,
      ← Function.iterate_succ_apply, ← Function.iterate_succ_apply]

private lemma iterate_derivative_C_mul (k : ℕ) (c : ℝ) (P : ℝ[X]) :
    Polynomial.derivative^[k] (Polynomial.C c * P) =
      Polynomial.C c * Polynomial.derivative^[k] P := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Polynomial.derivative_C_mul, ih,
      ← Function.iterate_succ_apply]

private lemma iterate_derivative_finset_sum {ι : Type*} (k : ℕ) (S : Finset ι) (F : ι → ℝ[X]) :
    Polynomial.derivative^[k] (∑ i ∈ S, F i) = ∑ i ∈ S, Polynomial.derivative^[k] (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    induction k with
    | zero => simp
    | succ k ih => simp [Function.iterate_succ_apply']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, iterate_derivative_add, ih, Finset.sum_insert ha]

private lemma iterate_derivative_X_pow_eq_zero {k m : ℕ} (hmk : m < k) :
    Polynomial.derivative^[k] (Polynomial.X ^ m : ℝ[X]) = 0 := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    cases m with
    | zero =>
      rw [pow_zero, Function.iterate_succ_apply, Polynomial.derivative_one]
      have h0 : ∀ n : ℕ, Polynomial.derivative^[n] (0 : ℝ[X]) = 0 := fun n ↦ by
        induction n with
        | zero => rfl
        | succ n ihn => rw [Function.iterate_succ_apply', ihn, Polynomial.derivative_zero]
      exact h0 k
    | succ n =>
      rw [Function.iterate_succ_apply, Polynomial.derivative_X_pow, Nat.add_sub_cancel,
        iterate_derivative_C_mul, ih (by omega : n < k), mul_zero]

private lemma iterate_derivative_X_pow_of_le {k m : ℕ} (hkm : k ≤ m) :
    Polynomial.derivative^[k] (Polynomial.X ^ m : ℝ[X]) =
      Polynomial.C (((m ! : ℕ) : ℝ) / (((m - k)! : ℕ) : ℝ)) * Polynomial.X ^ (m - k) := by
  induction k generalizing m with
  | zero =>
    simp [div_self (cast_fac_ne_zero' m)]
  | succ k ih =>
    cases m with
    | zero => omega
    | succ n =>
      have hkn : k ≤ n := by omega
      rw [Function.iterate_succ_apply, Polynomial.derivative_X_pow, Nat.add_sub_cancel,
        iterate_derivative_C_mul, ih hkn, ← mul_assoc, ← Polynomial.C_mul,
        Nat.succ_sub_succ_eq_sub, Nat.factorial_succ n]
      congr 2
      push_cast
      ring

/-- Unfactored `(s + 1)`-st formal derivative of `antisymmetricReciprocalPoly N s γ` (`s ≤ N`),
eliminating all lower-half powers `X ^ j` (`j ≤ s`). -/
theorem iterate_derivative_succ_antisymmetricReciprocalPoly_eq_neg_sum {N s : ℕ} (hs : s ≤ N)
    (γ : ℕ → ℝ) :
    Polynomial.derivative^[s + 1] (antisymmetricReciprocalPoly N s γ) =
      -∑ j ∈ Finset.range (s + 1),
        Polynomial.C ((-1 : ℝ) ^ j * γ j *
            ((((N + s + 1 - j)! : ℕ) : ℝ) / (((N - j)! : ℕ) : ℝ))) *
          Polynomial.X ^ (N - j) := by
  rw [antisymmetricReciprocalPoly_def, iterate_derivative_finset_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [iterate_derivative_C_mul, iterate_derivative_sub,
    iterate_derivative_X_pow_eq_zero (by omega : j < s + 1),
    iterate_derivative_X_pow_of_le (by omega : s + 1 ≤ N + s + 1 - j),
    show N + s + 1 - j - (s + 1) = N - j by omega, zero_sub, mul_neg, ← mul_assoc,
    ← Polynomial.C_mul]

/-- Factored `(s + 1)`-st formal derivative of `antisymmetricReciprocalPoly N s γ` (`s ≤ N`):
$$P^{(s + 1)}(z) = -\frac{(N + s + 1)!}{N!} z^{N - s}
  \sum_{j = 0}^s (-1)^j \gamma_j \frac{N!}{(N + s + 1)!}
    \frac{(N + s + 1 - j)!}{(N - j)!} z^{s - j}.$$ -/
theorem iterate_derivative_succ_antisymmetricReciprocalPoly {N s : ℕ} (hs : s ≤ N) (γ : ℕ → ℝ) :
    Polynomial.derivative^[s + 1] (antisymmetricReciprocalPoly N s γ) =
      -Polynomial.C ((((N + s + 1)! : ℕ) : ℝ) / (N ! : ℝ)) * Polynomial.X ^ (N - s) *
        ∑ j ∈ Finset.range (s + 1),
          Polynomial.C ((-1 : ℝ) ^ j * γ j * ((N ! : ℝ) / (((N + s + 1)! : ℕ) : ℝ)) *
              ((((N + s + 1 - j)! : ℕ) : ℝ) / (((N - j)! : ℕ) : ℝ))) *
            Polynomial.X ^ (s - j) := by
  rw [iterate_derivative_succ_antisymmetricReciprocalPoly_eq_neg_sum hs γ, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hpow : (Polynomial.X : ℝ[X]) ^ (N - s) * Polynomial.X ^ (s - j) =
      Polynomial.X ^ (N - j) := by
    rw [← pow_add, show N - s + (s - j) = N - j by omega]
  have hcoeff : -((((N + s + 1)! : ℕ) : ℝ) / (N ! : ℝ)) *
      ((-1 : ℝ) ^ j * γ j * ((N ! : ℝ) / (((N + s + 1)! : ℕ) : ℝ)) *
        ((((N + s + 1 - j)! : ℕ) : ℝ) / (((N - j)! : ℕ) : ℝ))) =
      -((-1 : ℝ) ^ j * γ j * ((((N + s + 1 - j)! : ℕ) : ℝ) / (((N - j)! : ℕ) : ℝ))) := by
    field_simp [cast_fac_ne_zero' N, cast_fac_ne_zero' (N + s + 1)]
  calc -(Polynomial.C ((-1 : ℝ) ^ j * γ j *
        ((((N + s + 1 - j)! : ℕ) : ℝ) / (((N - j)! : ℕ) : ℝ))) * Polynomial.X ^ (N - j))
    _ = Polynomial.C (-((-1 : ℝ) ^ j * γ j *
          ((((N + s + 1 - j)! : ℕ) : ℝ) / (((N - j)! : ℕ) : ℝ)))) *
        (Polynomial.X ^ (N - s) * Polynomial.X ^ (s - j)) := by
        rw [hpow, Polynomial.C_neg, neg_mul]
    _ = -Polynomial.C ((((N + s + 1)! : ℕ) : ℝ) / (N ! : ℝ)) * Polynomial.X ^ (N - s) *
        (Polynomial.C ((-1 : ℝ) ^ j * γ j * ((N ! : ℝ) / (((N + s + 1)! : ℕ) : ℝ)) *
            ((((N + s + 1 - j)! : ℕ) : ℝ) / (((N - j)! : ℕ) : ℝ))) *
          Polynomial.X ^ (s - j)) := by
        rw [← hcoeff, Polynomial.C_mul, Polynomial.C_neg]; ring

private lemma derivative_natDegree_eq_sub_one_and_ne_zero {Q : ℝ[X]} (hdeg : 1 ≤ Q.natDegree) :
    Q.derivative.natDegree = Q.natDegree - 1 ∧ Q.derivative ≠ 0 := by
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hdeg
  have hcoeff : Q.derivative.coeff (Q.natDegree - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative, show Q.natDegree - 1 + 1 = Q.natDegree by omega,
      Polynomial.coeff_natDegree]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ0) (by positivity)
  exact ⟨le_antisymm (Polynomial.natDegree_derivative_le Q)
    (Polynomial.le_natDegree_of_ne_zero hcoeff), fun h0 ↦ hcoeff (by simp [h0])⟩

/-- Gauss-Lucas disk invariance: if `1 ≤ Q.natDegree` and all complex roots of `Q : ℝ[X]` lie in
the closed unit disk, then all complex roots of `Q.derivative` lie in the closed unit disk. -/
theorem hasRootsInClosedUnitDisk_derivative {Q : ℝ[X]} (hdeg : 1 ≤ Q.natDegree)
    (hQ : Q.HasRootsInClosedUnitDisk) : Q.derivative.HasRootsInClosedUnitDisk := by
  intro z hz
  let Q_C : ℂ[X] := Q.map (algebraMap ℝ ℂ)
  have hdeg_pos : 0 < Q_C.degree := by
    rw [← Polynomial.natDegree_pos_iff_degree_pos,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
    omega
  have hDmap : Q_C.derivative = Q.derivative.map (algebraMap ℝ ℂ) :=
    Polynomial.derivative_map Q (algebraMap ℝ ℂ)
  have hz_mem : z ∈ Q_C.derivative.rootSet ℂ := by
    rw [Polynomial.mem_rootSet]
    refine ⟨hDmap ▸ Polynomial.map_ne_zero (derivative_natDegree_eq_sub_one_and_ne_zero hdeg).2,
      ?_⟩
    rwa [Polynomial.coe_aeval_eq_eval, hDmap, Polynomial.eval_map_algebraMap]
  have hsub : Q_C.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 := fun w hw ↦ by
    rw [Polynomial.mem_rootSet, Polynomial.coe_aeval_eq_eval, Polynomial.eval_map_algebraMap] at hw
    simpa [Metric.mem_closedBall, dist_zero_right] using hQ w hw.2
  simpa [Metric.mem_closedBall, dist_zero_right] using
    (convexHull_min hsub (convex_closedBall (0 : ℂ) 1))
      (Polynomial.rootSet_derivative_subset_convexHull_rootSet hdeg_pos hz_mem)

/-- Iterated Gauss-Lucas disk invariance: if `k ≤ Q.natDegree` and all complex roots of `Q : ℝ[X]`
lie in the closed unit disk, then all complex roots of `Polynomial.derivative^[k] Q` lie in the
closed unit disk. -/
theorem hasRootsInClosedUnitDisk_iterate_derivative {Q : ℝ[X]} {k : ℕ} (hk : k ≤ Q.natDegree)
    (hQ : Q.HasRootsInClosedUnitDisk) :
    (Polynomial.derivative^[k] Q).HasRootsInClosedUnitDisk := by
  induction k generalizing Q with
  | zero => exact hQ
  | succ k ih =>
    have hdeg1 : 1 ≤ Q.natDegree := by omega
    have hdegD : Q.derivative.natDegree = Q.natDegree - 1 :=
      (derivative_natDegree_eq_sub_one_and_ne_zero hdeg1).1
    rw [Function.iterate_succ_apply]
    exact ih (by omega : k ≤ Q.derivative.natDegree)
      (hasRootsInClosedUnitDisk_derivative hdeg1 hQ)

/-- If all complex roots of `P : ℝ[X]` lie on the unit circle and `k ≤ P.natDegree`, then all
complex roots of `Polynomial.derivative^[k] P` lie in the closed unit disk. -/
theorem AllRootsOnUnitCircle.iterate_derivative_hasRootsInClosedUnitDisk {P : ℝ[X]} {k : ℕ}
    (hk : k ≤ P.natDegree) (hP : AllRootsOnUnitCircle P) :
    (Polynomial.derivative^[k] P).HasRootsInClosedUnitDisk :=
  hasRootsInClosedUnitDisk_iterate_derivative hk hP.hasRootsInClosedUnitDisk

/-- Vieta closed-unit-disk coefficient bound: for any multiset `m : Multiset ℂ` of elements with
`‖ζ‖ ≤ 1`, every coefficient of `∏_{ζ ∈ m} (X - C ζ)` satisfies
`‖coeff k‖ ≤ (m.card.choose k : ℝ)`. -/
theorem norm_coeff_multiset_prod_X_sub_C_le_choose (m : Multiset ℂ)
    (hm : ∀ ζ ∈ m, ‖ζ‖ ≤ 1) (k : ℕ) :
    ‖((m.map (Polynomial.X - Polynomial.C ·)).prod).coeff k‖ ≤ (m.card.choose k : ℝ) := by
  induction m using Multiset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k => simp [Polynomial.coeff_one]
  | cons ζ s ih =>
    have hζ : ‖ζ‖ ≤ 1 := hm ζ (Multiset.mem_cons_self ζ s)
    have hs : ∀ ξ ∈ s, ‖ξ‖ ≤ 1 := fun ξ hξ ↦ hm ξ (Multiset.mem_cons_of_mem hξ)
    let Q : ℂ[X] := (s.map (Polynomial.X - Polynomial.C ·)).prod
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    change ‖((Polynomial.X - Polynomial.C ζ) * Q).coeff k‖ ≤ ((s.card + 1).choose k : ℝ)
    rw [sub_mul]
    cases k with
    | zero =>
      rw [Polynomial.coeff_sub, mul_comm Polynomial.X Q, Polynomial.coeff_mul_X_zero,
        Polynomial.coeff_C_mul, zero_sub, norm_neg, norm_mul, Nat.choose_zero_right, Nat.cast_one]
      have h0 := ih hs 0
      rw [Nat.choose_zero_right, Nat.cast_one] at h0
      calc ‖ζ‖ * ‖Q.coeff 0‖
        _ ≤ 1 * ‖Q.coeff 0‖ := mul_le_mul_of_nonneg_right hζ (norm_nonneg _)
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left h0 zero_le_one
        _ = 1 := one_mul 1
    | succ n =>
      rw [Polynomial.coeff_sub, mul_comm Polynomial.X Q, Polynomial.coeff_mul_X,
        Polynomial.coeff_C_mul, Nat.choose_succ_succ, Nat.cast_add]
      calc ‖Q.coeff n - ζ * Q.coeff (n + 1)‖
        _ ≤ ‖Q.coeff n‖ + ‖ζ * Q.coeff (n + 1)‖ := norm_sub_le _ _
        _ = ‖Q.coeff n‖ + ‖ζ‖ * ‖Q.coeff (n + 1)‖ := by rw [norm_mul]
        _ ≤ (s.card.choose n : ℝ) + 1 * (s.card.choose (n + 1) : ℝ) :=
            add_le_add (ih hs n)
              (mul_le_mul hζ (ih hs (n + 1)) (norm_nonneg _) zero_le_one)
        _ = (s.card.choose n : ℝ) + (s.card.choose (n + 1) : ℝ) := by ring

/-- Complementary-index Vieta closed-unit-disk coefficient bound: for any `m : Multiset ℂ` with
`∀ ζ ∈ m, ‖ζ‖ ≤ 1` and any `j ≤ m.card`,
`‖((m.map (X - C ·)).prod).coeff (m.card - j)‖ ≤ (m.card.choose j : ℝ)`. -/
theorem norm_coeff_sub_multiset_prod_X_sub_C_le_choose (m : Multiset ℂ)
    (hm : ∀ ζ ∈ m, ‖ζ‖ ≤ 1) {j : ℕ} (hj : j ≤ m.card) :
    ‖((m.map (Polynomial.X - Polynomial.C ·)).prod).coeff (m.card - j)‖ ≤
      (m.card.choose j : ℝ) := by
  simpa [Nat.choose_symm hj] using norm_coeff_multiset_prod_X_sub_C_le_choose m hm (m.card - j)

/-- Factorial-form necessary coefficient bound for unit-circle roots (`s ≤ N`, `γ 0 = 1`, `j ≤ s`):
$$|\gamma_j| \frac{N!}{(N + s + 1)!} \frac{(N + s + 1 - j)!}{(N - j)!} \le \binom{s}{s - j}.$$ -/
theorem abs_gamma_mul_factorial_le_choose_of_allRootsOnUnitCircle {N s : ℕ} (hs : s ≤ N)
    {γ : ℕ → ℝ} (hγ0 : γ 0 = 1) (hP : AllRootsOnUnitCircle (antisymmetricReciprocalPoly N s γ))
    {j : ℕ} (hj : j ≤ s) :
    |γ j| * ((N ! : ℝ) / (((N + s + 1)! : ℕ) : ℝ)) *
        ((((N + s + 1 - j)! : ℕ) : ℝ) / (((N - j)! : ℕ) : ℝ)) ≤
      (s.choose (s - j) : ℝ) := by
  let P := antisymmetricReciprocalPoly N s γ
  have hdegP : P.natDegree = N + s + 1 := natDegree_antisymmetricReciprocalPoly N s hγ0
  have hdisk_iter : (Polynomial.derivative^[s + 1] P).HasRootsInClosedUnitDisk :=
    hP.iterate_derivative_hasRootsInClosedUnitDisk (by omega : s + 1 ≤ P.natDegree)
  let c : ℕ → ℝ := fun i ↦ (-1 : ℝ) ^ i * γ i * ((N ! : ℝ) / (((N + s + 1)! : ℕ) : ℝ)) *
    ((((N + s + 1 - i)! : ℕ) : ℝ) / (((N - i)! : ℕ) : ℝ))
  let R : ℝ[X] := ∑ i ∈ Finset.range (s + 1), Polynomial.C (c i) * Polynomial.X ^ (s - i)
  have hiter_eq : Polynomial.derivative^[s + 1] P =
      -Polynomial.C ((((N + s + 1)! : ℕ) : ℝ) / (N ! : ℝ)) * Polynomial.X ^ (N - s) * R :=
    iterate_derivative_succ_antisymmetricReciprocalPoly hs γ
  have hdiskR : R.HasRootsInClosedUnitDisk := fun z hz ↦ hdisk_iter z <| by
    rw [hiter_eq, map_mul, hz, mul_zero]
  have hcoeffR : ∀ i ≤ s, R.coeff (s - i) = c i := fun i hi ↦ by
    dsimp only [R]
    rw [coeff_finset_sum_real, Finset.sum_eq_single i]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
    · intro l hl hli
      rw [Finset.mem_range] at hl
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]
    · intro hi'; rw [Finset.mem_range] at hi'; omega
  have hc0 : c 0 = 1 := by
    dsimp only [c]
    rw [pow_zero, one_mul, hγ0, one_mul, Nat.sub_zero, Nat.sub_zero]
    field_simp [cast_fac_ne_zero' N, cast_fac_ne_zero' (N + s + 1)]
  have hRs : R.coeff s = 1 := by simpa [hc0] using hcoeffR 0 (Nat.zero_le s)
  have hdegR : R.natDegree = s := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (hRs ▸ one_ne_zero))
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    dsimp only [R]
    rw [coeff_finset_sum_real]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]
  have hlcR : R.leadingCoeff = 1 := by rw [Polynomial.leadingCoeff, hdegR, hRs]
  let R_C : ℂ[X] := R.map (algebraMap ℝ ℂ)
  have hinj : Function.Injective (algebraMap ℝ ℂ) := (algebraMap ℝ ℂ).injective
  have hdegRC : R_C.natDegree = s := by
    rw [Polynomial.natDegree_map_eq_of_injective hinj, hdegR]
  have hlcRC : R_C.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff_map_of_injective hinj, hlcR, map_one]
  have hRC0 : R_C ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (hlcRC ▸ one_ne_zero)
  have hsplit : R_C.Splits := IsAlgClosed.splits R_C
  have hprod : R_C = (R_C.roots.map (Polynomial.X - Polynomial.C ·)).prod := by
    have h := hsplit.eq_prod_roots
    rwa [hlcRC, Polynomial.C_1, one_mul] at h
  have hcard : R_C.roots.card = s := by
    rw [← hsplit.natDegree_eq_card_roots, hdegRC]
  have hroots_disk : ∀ ζ ∈ R_C.roots, ‖ζ‖ ≤ 1 := fun ζ hζ ↦ hdiskR ζ <| by
    have hr := (Polynomial.mem_roots hRC0).mp hζ
    simpa [R_C, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] using hr
  have hvieta := norm_coeff_multiset_prod_X_sub_C_le_choose R_C.roots hroots_disk (s - j)
  rw [← hprod, hcard] at hvieta
  have hnorm_eq : ‖R_C.coeff (s - j)‖ =
      |γ j| * ((N ! : ℝ) / (((N + s + 1)! : ℕ) : ℝ)) *
        ((((N + s + 1 - j)! : ℕ) : ℝ) / (((N - j)! : ℕ) : ℝ)) := by
    rw [Polynomial.coeff_map, hcoeffR j hj, Complex.coe_algebraMap, Complex.norm_real,
      Real.norm_eq_abs]
    dsimp only [c]
    have hf1 : 0 ≤ (N ! : ℝ) / (((N + s + 1)! : ℕ) : ℝ) := by positivity
    have hf2 : 0 ≤ ((((N + s + 1 - j)! : ℕ) : ℝ) / (((N - j)! : ℕ) : ℝ)) := by positivity
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hf1, abs_of_nonneg hf2]
  rwa [← hnorm_eq]

/-- **Necessary Extremal Coefficient Bound**: if `s ≤ N`, `γ 0 = 1`, and all complex zeros of
`antisymmetricReciprocalPoly N s γ` lie on the unit circle, then `|γ j| ≤ extremalGamma N s j` for
every `j ≤ s`. -/
theorem abs_gamma_le_extremalGamma_of_allRootsOnUnitCircle {N s : ℕ} (hs : s ≤ N) {γ : ℕ → ℝ}
    (hγ0 : γ 0 = 1) (hP : AllRootsOnUnitCircle (antisymmetricReciprocalPoly N s γ))
    {j : ℕ} (hj : j ≤ s) : |γ j| ≤ extremalGamma N s j := by
  have hfac := abs_gamma_mul_factorial_le_choose_of_allRootsOnUnitCircle hs hγ0 hP hj
  rw [Nat.choose_symm hj] at hfac
  have hcN : (N.choose j : ℝ) * (j ! : ℝ) * (((N - j)! : ℕ) : ℝ) = (N ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (hj.trans hs)
  have hcM : ((N + s + 1).choose j : ℝ) * (j ! : ℝ) * (((N + s + 1 - j)! : ℕ) : ℝ) =
      (((N + s + 1)! : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ N + s + 1)
  have hNj_pos : 0 < (N.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hj.trans hs))
  have hMj_pos : 0 < ((N + s + 1).choose j : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega : j ≤ N + s + 1))
  have hratio : ((N ! : ℝ) / (((N + s + 1)! : ℕ) : ℝ)) *
      ((((N + s + 1 - j)! : ℕ) : ℝ) / (((N - j)! : ℕ) : ℝ)) =
      (N.choose j : ℝ) / ((N + s + 1).choose j : ℝ) := by
    field_simp [cast_fac_ne_zero' (N + s + 1), cast_fac_ne_zero' (N - j), hMj_pos.ne']
    rw [← hcN, ← hcM]
    ring
  rw [mul_assoc, hratio] at hfac
  rw [extremalGamma_def, le_div_iff₀ hNj_pos]
  have hmul := mul_le_mul_of_nonneg_right hfac hMj_pos.le
  have hcancel : |γ j| * ((N.choose j : ℝ) / ((N + s + 1).choose j : ℝ)) *
      ((N + s + 1).choose j : ℝ) = |γ j| * (N.choose j : ℝ) := by
    field_simp [hMj_pos.ne']
  rwa [hcancel] at hmul

/-- Explicit binomial-ratio form of the necessary extremal bound for `j ∈ Finset.Icc 1 s`:
$|\gamma_j| \le \binom{s}{j} \binom{N + s + 1}{j} \binom{N}{j}^{-1}$. -/
theorem abs_gamma_le_choose_of_allRootsOnUnitCircle {N s : ℕ} (hs : s ≤ N) {γ : ℕ → ℝ}
    (hγ0 : γ 0 = 1) (hP : AllRootsOnUnitCircle (antisymmetricReciprocalPoly N s γ))
    {j : ℕ} (hj : j ∈ Finset.Icc 1 s) :
    |γ j| ≤ (s.choose j : ℝ) * ((N + s + 1).choose j : ℝ) / (N.choose j : ℝ) :=
  abs_gamma_le_extremalGamma_of_allRootsOnUnitCircle hs hγ0 hP (Finset.mem_Icc.mp hj).2

/-- Vector-form necessary extremal coefficient bound: if `s ≤ N` and all complex zeros of
`coeffSpacePoly N s γ` lie on the unit circle, then `|γ i| ≤ extremalGamma N s (i.val + 1)` for
every `i : Fin s`. -/
theorem abs_apply_le_extremalGamma_of_allRootsOnUnitCircle {N s : ℕ} (hs : s ≤ N)
    {γ : Fin s → ℝ} (hP : AllRootsOnUnitCircle (coeffSpacePoly N s γ)) (i : Fin s) :
    |γ i| ≤ extremalGamma N s (i.val + 1) := by
  have h := abs_gamma_le_extremalGamma_of_allRootsOnUnitCircle hs (coeffExt_zero s γ) hP
    (by omega : i.val + 1 ≤ s)
  rwa [coeffExt_succ] at h

/-! ### Section 3: Coefficient Sets $\mathcal{U}_{N,s}, \hat{\Pi}, \tilde{\Pi}$ and Box Sharpness -/

/-- The unit-circle coefficient locus
$\mathcal{U}_{N,s}$ of $\gamma \in \mathbb{R}^s$ with all zeros on $S^1$. -/
def unitCircleCoeffSet (N s : ℕ) : Set (Fin s → ℝ) :=
  {γ | AllRootsOnUnitCircle (coeffSpacePoly N s γ)}

/-- Definitional unfolding of `unitCircleCoeffSet`. -/
theorem unitCircleCoeffSet_def (N s : ℕ) :
    unitCircleCoeffSet N s = {γ | AllRootsOnUnitCircle (coeffSpacePoly N s γ)} := rfl

/-- Membership characterization for `unitCircleCoeffSet`. -/
@[simp, grind =]
theorem mem_unitCircleCoeffSet_iff (N s : ℕ) (γ : Fin s → ℝ) :
    γ ∈ unitCircleCoeffSet N s ↔ AllRootsOnUnitCircle (coeffSpacePoly N s γ) := Iff.rfl

/-- The outer bounding parallelepiped
$\hat{\Pi} = \{\gamma \in \mathbb{R}^s :
  |\gamma_j| \le \binom{s}{j}\binom{N+s+1}{j}\binom{N}{j}^{-1},\ j = 1, \dots, s\}$. -/
def outerParallelepiped (N s : ℕ) : Set (Fin s → ℝ) :=
  {γ | ∀ i : Fin s, |γ i| ≤ extremalGamma N s (i.val + 1)}

/-- Definitional unfolding of `outerParallelepiped`. -/
theorem outerParallelepiped_def (N s : ℕ) :
    outerParallelepiped N s = {γ | ∀ i : Fin s, |γ i| ≤ extremalGamma N s (i.val + 1)} := rfl

/-- Membership characterization for `outerParallelepiped`. -/
@[simp, grind =]
theorem mem_outerParallelepiped_iff (N s : ℕ) (γ : Fin s → ℝ) :
    γ ∈ outerParallelepiped N s ↔ ∀ i : Fin s, |γ i| ≤ extremalGamma N s (i.val + 1) := Iff.rfl

/-- The inner $\ell^1$ cross-polytope (cube)
$\tilde{\Pi} = \{\gamma \in \mathbb{R}^s : \sum_{j=1}^s |\gamma_j| \le 1\}$. -/
def innerL1Cube (s : ℕ) : Set (Fin s → ℝ) :=
  {γ | ∑ i : Fin s, |γ i| ≤ 1}

/-- Definitional unfolding of `innerL1Cube`. -/
theorem innerL1Cube_def (s : ℕ) :
    innerL1Cube s = {γ | ∑ i : Fin s, |γ i| ≤ 1} := rfl

/-- Membership characterization for `innerL1Cube`. -/
@[simp, grind =]
theorem mem_innerL1Cube_iff (s : ℕ) (γ : Fin s → ℝ) :
    γ ∈ innerL1Cube s ↔ ∑ i : Fin s, |γ i| ≤ 1 := Iff.rfl

/-- Inner inclusion $\tilde{\Pi} \subseteq \mathcal{U}_{N,s}$ for `s ≤ N`. -/
theorem innerL1Cube_subset_unitCircleCoeffSet {N s : ℕ} (hs : s ≤ N) :
    innerL1Cube s ⊆ unitCircleCoeffSet N s :=
  fun _ hγ ↦ allRootsOnUnitCircle_coeffSpacePoly_of_sum_abs_le_one hs hγ

/-- Outer inclusion $\mathcal{U}_{N,s} \subseteq \hat{\Pi}$ for `s ≤ N`. -/
theorem unitCircleCoeffSet_subset_outerParallelepiped {N s : ℕ} (hs : s ≤ N) :
    unitCircleCoeffSet N s ⊆ outerParallelepiped N s :=
  fun _ hγ i ↦ abs_apply_le_extremalGamma_of_allRootsOnUnitCircle hs hγ i

/-- Transitive inclusion $\tilde{\Pi} \subseteq \hat{\Pi}$ for `s ≤ N`. -/
theorem innerL1Cube_subset_outerParallelepiped {N s : ℕ} (hs : s ≤ N) :
    innerL1Cube s ⊆ outerParallelepiped N s :=
  (innerL1Cube_subset_unitCircleCoeffSet hs).trans
    (unitCircleCoeffSet_subset_outerParallelepiped hs)

/-- Strictly positive extremal coefficients: for `j ≤ s ≤ N`, `0 < extremalGamma N s j`. -/
theorem extremalGamma_pos {N s j : ℕ} (hs : s ≤ N) (hj : j ≤ s) : 0 < extremalGamma N s j := by
  rw [extremalGamma_def]
  have h1 : 0 < (s.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj)
  have h2 : 0 < ((N + s + 1).choose j : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega : j ≤ N + s + 1))
  have h3 : 0 < (N.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hj.trans hs))
  exact div_pos (mul_pos h1 h2) h3

/-- The extremal coefficient vector $\gamma^{\mathrm{ext}} \in \mathbb{R}^s$ given by
$\gamma^{\mathrm{ext}}_i = \binom{s}{i+1}\binom{N+s+1}{i+1}\binom{N}{i+1}^{-1}$. -/
def extremalCoeffVec (N s : ℕ) (i : Fin s) : ℝ :=
  extremalGamma N s (i.val + 1)

/-- Definitional unfolding of `extremalCoeffVec`. -/
theorem extremalCoeffVec_def (N s : ℕ) :
    extremalCoeffVec N s = fun i : Fin s ↦ extremalGamma N s (i.val + 1) := rfl

/-- Coordinate evaluation of `extremalCoeffVec`. -/
@[simp, grind =]
theorem extremalCoeffVec_apply (N s : ℕ) (i : Fin s) :
    extremalCoeffVec N s i = extremalGamma N s (i.val + 1) := rfl

/-- `coeffSpacePoly N s (extremalCoeffVec N s)` coincides with `extremalAntisymmetricPoly N s`. -/
theorem coeffSpacePoly_extremalCoeffVec (N s : ℕ) :
    coeffSpacePoly N s (extremalCoeffVec N s) = extremalAntisymmetricPoly N s := by
  rw [coeffSpacePoly_eq_antisymmetricReciprocalPoly, extremalAntisymmetricPoly_def]
  congr 1
  ext j
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · by_cases hjs : j ≤ s
    · let i : Fin s := ⟨j - 1, by omega⟩
      have hij : j = i.val + 1 := by simp [i]; omega
      rw [hij, coeffExt_succ, extremalCoeffVec_apply]
    · rw [coeffExt_of_gt (by omega : s < j), extremalGamma_def,
        Nat.choose_eq_zero_of_lt (by omega : s < j), Nat.cast_zero, zero_mul, zero_div]

/-- For `s ≤ N`, the extremal corner `extremalCoeffVec N s` belongs to `unitCircleCoeffSet N s`. -/
theorem extremalCoeffVec_mem_unitCircleCoeffSet {N s : ℕ} (hs : s ≤ N) :
    extremalCoeffVec N s ∈ unitCircleCoeffSet N s := by
  rw [mem_unitCircleCoeffSet_iff, coeffSpacePoly_extremalCoeffVec]
  exact allRootsOnUnitCircle_extremalAntisymmetricPoly hs

/-- For `s ≤ N`, `extremalCoeffVec N s` belongs to `outerParallelepiped N s` and attains every
coordinate bound simultaneously with equality. -/
theorem extremalCoeffVec_mem_outerParallelepiped {N s : ℕ} (hs : s ≤ N) :
    extremalCoeffVec N s ∈ outerParallelepiped N s ∧
      ∀ i : Fin s, |extremalCoeffVec N s i| = extremalGamma N s (i.val + 1) := by
  have heq : ∀ i : Fin s, |extremalCoeffVec N s i| = extremalGamma N s (i.val + 1) := fun i ↦
    abs_of_pos (extremalGamma_pos hs (by omega : i.val + 1 ≤ s))
  exact ⟨fun i ↦ (heq i).le, heq⟩

/-- Minimality of `outerParallelepiped N s`: any symmetric coordinate box containing
`unitCircleCoeffSet N s` (`s ≤ N`) contains `outerParallelepiped N s`. -/
theorem outerParallelepiped_minimal {N s : ℕ} (hs : s ≤ N) {B : Fin s → ℝ}
    (hsub : unitCircleCoeffSet N s ⊆ {γ | ∀ i : Fin s, |γ i| ≤ B i}) :
    (∀ i : Fin s, extremalGamma N s (i.val + 1) ≤ B i) ∧
      outerParallelepiped N s ⊆ {γ | ∀ i : Fin s, |γ i| ≤ B i} := by
  have hB : ∀ i : Fin s, extremalGamma N s (i.val + 1) ≤ B i := fun i ↦ by
    have hmem := hsub (extremalCoeffVec_mem_unitCircleCoeffSet hs) i
    rwa [(extremalCoeffVec_mem_outerParallelepiped hs).2 i] at hmem
  exact ⟨hB, fun γ hγ i ↦ (hγ i).trans (hB i)⟩

/-- Unimprovability of the sides of $\hat{\Pi}$: for `s ≤ N`, no symmetric box
`{γ | ∀ i, |γ i| ≤ B i}` with `B i < extremalGamma N s (i.val + 1)` for at least one coordinate
`i` can contain `unitCircleCoeffSet N s`. -/
theorem not_unitCircleCoeffSet_subset_of_lt_extremalGamma {N s : ℕ} (hs : s ≤ N) {B : Fin s → ℝ}
    (hlt : ∃ i : Fin s, B i < extremalGamma N s (i.val + 1)) :
    ¬ (unitCircleCoeffSet N s ⊆ {γ | ∀ i : Fin s, |γ i| ≤ B i}) := by
  intro hsub
  obtain ⟨i, hi⟩ := hlt
  exact hi.not_ge ((outerParallelepiped_minimal hs hsub).1 i)

/-! ### Section 4: Sharpness of $\tilde{\Pi}$ and Complete Analysis of the Sparse $s = 2$ Family -/

private lemma eval_neg_one_nonneg_of_allRootsOnUnitCircle {Q : ℝ[X]} (hodd : Odd Q.natDegree)
    (hlc : Q.leadingCoeff = -1) (hQ : AllRootsOnUnitCircle Q) : 0 ≤ Q.eval (-1) := by
  by_contra hneg
  rw [not_le] at hneg
  let d := Q.natDegree
  have hd1 : 1 ≤ d := by obtain ⟨k, hk⟩ := hodd; omega
  let S : ℝ := ∑ k ∈ Finset.range d, |Q.coeff k|
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let M : ℝ := max 2 (S + 1)
  have hM2 : 2 ≤ M := le_max_left 2 (S + 1)
  have hMS : S + 1 ≤ M := le_max_right 2 (S + 1)
  have hM1 : 1 ≤ M := by linarith
  have hexp : Q.eval (-M) = M ^ d + ∑ k ∈ Finset.range d, Q.coeff k * (-M) ^ k := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree, hlc,
      hodd.neg_pow]
    ring
  have hlow_abs : |∑ k ∈ Finset.range d, Q.coeff k * (-M) ^ k| ≤ S * M ^ (d - 1) := by
    calc |∑ k ∈ Finset.range d, Q.coeff k * (-M) ^ k|
      _ ≤ ∑ k ∈ Finset.range d, |Q.coeff k * (-M) ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range d, |Q.coeff k| * M ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, abs_pow, abs_neg, show |M| = M from abs_of_nonneg (by linarith)]
      _ ≤ ∑ k ∈ Finset.range d, |Q.coeff k| * M ^ (d - 1) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hM1 (by rw [Finset.mem_range] at hk; omega)) (abs_nonneg _)
      _ = S * M ^ (d - 1) := by rw [← Finset.sum_mul]
  have hMd : (S + 1) * M ^ (d - 1) ≤ M ^ d := by
    have hp : M * M ^ (d - 1) = M ^ d := by
      rw [← pow_succ', show d - 1 + 1 = d by omega]
    rw [← hp]
    exact mul_le_mul_of_nonneg_right hMS (pow_nonneg (by linarith) _)
  have hMpow_pos : 0 < M ^ (d - 1) := pow_pos (by linarith) _
  have hevM_pos : 0 < Q.eval (-M) := by
    have hlow_ge : -(S * M ^ (d - 1)) ≤ ∑ k ∈ Finset.range d, Q.coeff k * (-M) ^ k :=
      neg_le_of_abs_le hlow_abs
    linarith
  have hivt : (0 : ℝ) ∈ Set.Icc (Q.eval (-1)) (Q.eval (-M)) := ⟨hneg.le, hevM_pos.le⟩
  obtain ⟨r, hr_mem, hr_eval⟩ := intermediate_value_Icc' (by linarith : -M ≤ -1)
    Q.continuous.continuousOn hivt
  have hr_lt : r < -1 := lt_of_le_of_ne hr_mem.2 fun hr1 ↦ by
    rw [hr1] at hr_eval; linarith
  have haeval : Polynomial.aeval (r : ℂ) Q = 0 := by
    change Q.eval r = 0 at hr_eval
    rw [Polynomial.aeval_def, ← Complex.coe_algebraMap, Polynomial.eval₂_hom, hr_eval, map_zero]
  have hnorm : |r| = 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hQ (r : ℂ) haeval
  rw [abs_of_neg (by linarith)] at hnorm
  linarith

/-- Unimprovability of the $\ell^1$ radius of $\tilde{\Pi}$ when `1 ≤ s ≤ N` and `Even (N - s)`:
for every `1 < r`, the enlarged $\ell^1$ ball `{γ | ∑ i, |γ i| ≤ r}` is not contained in
`unitCircleCoeffSet N s`. -/
theorem not_l1Ball_subset_unitCircleCoeffSet_of_one_lt {N s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ N)
    (heven : Even (N - s)) {r : ℝ} (hr : 1 < r) :
    ¬ ({γ : Fin s → ℝ | ∑ i : Fin s, |γ i| ≤ r} ⊆ unitCircleCoeffSet N s) := by
  intro hsub
  let i₀ : Fin s := ⟨0, hs1⟩
  let γ : Fin s → ℝ := fun i ↦ if i = i₀ then -r else 0
  have hsum_abs : ∑ i : Fin s, |γ i| ≤ r := by
    rw [Finset.sum_eq_single i₀]
    · simp [γ, abs_of_pos (by linarith : 0 < r)]
    · intro i _ hi; simp [γ, hi]
    · simp
  have hcircle : AllRootsOnUnitCircle (coeffSpacePoly N s γ) := hsub hsum_abs
  obtain ⟨m, hm⟩ := heven
  have hodd_deg : Odd (coeffSpacePoly N s γ).natDegree := by
    rw [natDegree_coeffSpacePoly]
    exact ⟨m + s, by omega⟩
  have hnonneg := eval_neg_one_nonneg_of_allRootsOnUnitCircle hodd_deg
    (leadingCoeff_coeffSpacePoly N s γ) hcircle
  have heval : (coeffSpacePoly N s γ).eval (-1) = 2 * (1 - r) := by
    rw [eval_neg_one_coeffSpacePoly_of_even hs ⟨m, hm⟩, Finset.sum_eq_single i₀]
    · simp [γ]; ring
    · intro i _ hi; simp [γ, hi]
    · simp
  linarith

/-- `AllRootsOnUnitCircle` is invariant under negation of the indeterminate `X ↦ -X`. -/
@[grind =]
theorem allRootsOnUnitCircle_comp_neg_X_iff {P : ℝ[X]} :
    AllRootsOnUnitCircle (P.comp (-Polynomial.X)) ↔ AllRootsOnUnitCircle P := by
  constructor
  · intro h z hz
    have hcomp : Polynomial.aeval (-z) (P.comp (-Polynomial.X)) = 0 := by
      rw [Polynomial.aeval_comp, map_neg, Polynomial.aeval_X, neg_neg, hz]
    simpa [norm_neg] using h (-z) hcomp
  · intro h z hz
    rw [Polynomial.aeval_comp, map_neg, Polynomial.aeval_X] at hz
    simpa [norm_neg] using h (-z) hz

private lemma exists_sq_eq_complex (w : ℂ) : ∃ z : ℂ, z ^ 2 = w := by
  let Q : ℂ[X] := Polynomial.X ^ 2 - Polynomial.C w
  have hdeg : Q.degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by decide : 0 < 2)]
    decide
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root Q hdeg
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hz
  exact ⟨z, hz⟩

/-- `AllRootsOnUnitCircle` is invariant under quadratic substitution `X ↦ X ^ 2`. -/
@[grind =]
theorem allRootsOnUnitCircle_comp_X_sq_iff {Q : ℝ[X]} :
    AllRootsOnUnitCircle (Q.comp (Polynomial.X ^ 2)) ↔ AllRootsOnUnitCircle Q := by
  constructor
  · intro h w hw
    obtain ⟨z, rfl⟩ := exists_sq_eq_complex w
    have hcomp : Polynomial.aeval z (Q.comp (Polynomial.X ^ 2)) = 0 := by
      rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, hw]
    rw [norm_pow, h z hcomp, one_pow]
  · intro h z hz
    rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X] at hz
    have hsq : ‖z‖ ^ 2 = 1 := by rw [← norm_pow]; exact h (z ^ 2) hz
    have h1 := sq_eq_one_iff.mp hsq
    exact h1.resolve_right (by linarith [norm_nonneg z])

/-- The sparse $s = 2$ antisymmetric reciprocal quadrinomial
$P(z) = (1 - z^{N + 3}) + \gamma_2 (z^2 - z^{N + 1})$. -/
def sparseGamma2Poly (N : ℕ) (γ₂ : ℝ) : ℝ[X] :=
  (1 - Polynomial.X ^ (N + 3)) + Polynomial.C γ₂ * (Polynomial.X ^ 2 - Polynomial.X ^ (N + 1))

/-- Definitional unfolding of `sparseGamma2Poly`. -/
theorem sparseGamma2Poly_def (N : ℕ) (γ₂ : ℝ) :
    sparseGamma2Poly N γ₂ =
      (1 - Polynomial.X ^ (N + 3)) +
        Polynomial.C γ₂ * (Polynomial.X ^ 2 - Polynomial.X ^ (N + 1)) := rfl

/-- Connection between `sparseGamma2Poly N γ₂` and `coeffSpacePoly N 2 ![0, γ₂]`. -/
theorem coeffSpacePoly_two_zero_cons_eq_sparseGamma2Poly (N : ℕ) (γ₂ : ℝ) :
    coeffSpacePoly N 2 ![0, γ₂] = sparseGamma2Poly N γ₂ := by
  rw [coeffSpacePoly_eq_antisymmetricReciprocalPoly, antisymmetricReciprocalPoly_def,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, sparseGamma2Poly_def]
  have h1 : coeffExt 2 ![0, γ₂] 1 = 0 := rfl
  have h2 : coeffExt 2 ![0, γ₂] 2 = γ₂ := rfl
  rw [coeffExt_zero, h1, h2]
  simp only [pow_zero, pow_one, neg_one_sq, mul_one, mul_zero, one_mul, Polynomial.C_1,
    Polynomial.C_0, zero_mul, add_zero, Nat.sub_zero]
  rw [show N + 2 + 1 = N + 3 from rfl, show N + 3 - 2 = N + 1 from rfl]

/-- For `2 ≤ N` and `|γ₂| ≤ 1`, all complex zeros of `sparseGamma2Poly N γ₂` lie on the unit
circle. -/
theorem allRootsOnUnitCircle_sparseGamma2Poly_of_abs_le_one {N : ℕ} (hN : 2 ≤ N) {γ₂ : ℝ}
    (hγ₂ : |γ₂| ≤ 1) : AllRootsOnUnitCircle (sparseGamma2Poly N γ₂) := by
  rw [← coeffSpacePoly_two_zero_cons_eq_sparseGamma2Poly]
  refine allRootsOnUnitCircle_coeffSpacePoly_of_sum_abs_le_one hN ?_
  simpa [Fin.sum_univ_two] using hγ₂

private lemma natDegree_and_leadingCoeff_sparseGamma2Poly (N : ℕ) (γ₂ : ℝ) :
    (sparseGamma2Poly N γ₂).natDegree = N + 3 ∧ (sparseGamma2Poly N γ₂).leadingCoeff = -1 := by
  have hc_gt : ∀ k > N + 3, (sparseGamma2Poly N γ₂).coeff k = 0 := fun k hk ↦ by
    simp only [sparseGamma2Poly_def, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    ring
  have hc_top : (sparseGamma2Poly N γ₂).coeff (N + 3) = -1 := by
    simp only [sparseGamma2Poly_def, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    ring
  have hdeg : (sparseGamma2Poly N γ₂).natDegree = N + 3 :=
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hc_gt)
      (Polynomial.le_natDegree_of_ne_zero (hc_top ▸ by norm_num))
  exact ⟨hdeg, by rw [Polynomial.leadingCoeff, hdeg, hc_top]⟩

/-- For even `N`, if all complex zeros of `sparseGamma2Poly N γ₂` lie on the unit circle, then
`-1 ≤ γ₂`. -/
theorem neg_one_le_of_allRootsOnUnitCircle_sparseGamma2Poly_even {N : ℕ} (hN : Even N) {γ₂ : ℝ}
    (h : AllRootsOnUnitCircle (sparseGamma2Poly N γ₂)) : -1 ≤ γ₂ := by
  obtain ⟨m, rfl⟩ := hN
  obtain ⟨hdeg, hlc⟩ := natDegree_and_leadingCoeff_sparseGamma2Poly (m + m) γ₂
  have hodd : Odd (sparseGamma2Poly (m + m) γ₂).natDegree := by
    rw [hdeg]; exact ⟨m + 1, by omega⟩
  have hnonneg := eval_neg_one_nonneg_of_allRootsOnUnitCircle hodd hlc h
  have hpow3 : (-1 : ℝ) ^ (m + m + 3) = -1 := Odd.neg_one_pow ⟨m + 1, by omega⟩
  have hpow1 : (-1 : ℝ) ^ (m + m + 1) = -1 := Odd.neg_one_pow ⟨m, by omega⟩
  have heval : (sparseGamma2Poly (m + m) γ₂).eval (-1) = 2 * (1 + γ₂) := by
    simp only [sparseGamma2Poly_def, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C, neg_one_sq, hpow3, hpow1]
    ring
  linarith

/-- Attainment of the lower bound `γ₂ = -1` for every `N : ℕ`: all complex zeros of
`sparseGamma2Poly N (-1) = (1 - X ^ 2) * (1 + X ^ (N + 1))` lie on the unit circle. -/
theorem allRootsOnUnitCircle_sparseGamma2Poly_neg_one (N : ℕ) :
    AllRootsOnUnitCircle (sparseGamma2Poly N (-1)) := by
  have hfac : sparseGamma2Poly N (-1) =
      (1 - Polynomial.X) * (1 + Polynomial.X) * (1 + Polynomial.X ^ (N + 1)) := by
    rw [sparseGamma2Poly_def, Polynomial.C_neg, Polynomial.C_1]; ring
  rw [hfac]
  have h1 : AllRootsOnUnitCircle (1 - Polynomial.X) := by
    simpa using allRootsOnUnitCircle_one_sub_X_pow 1
  have h2 : AllRootsOnUnitCircle (1 + Polynomial.X) := by
    simpa using allRootsOnUnitCircle_one_add_X_pow 1
  have h3 : AllRootsOnUnitCircle (1 + Polynomial.X ^ (N + 1)) := by
    intro z hz
    rw [map_add, map_one, map_pow, Polynomial.aeval_X] at hz
    have hzm : z ^ (N + 1) = -1 := by linear_combination hz
    have hnorm_pow : ‖z‖ ^ (N + 1) = 1 := by
      rw [← norm_pow, hzm, norm_neg, norm_one]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt1 : ‖z‖ ^ (N + 1) < 1 ^ (N + 1) :=
        pow_lt_pow_left₀ hlt (norm_nonneg z) (Nat.succ_ne_zero N)
      rw [one_pow] at hlt1; linarith
    · have hgt1 : 1 ^ (N + 1) < ‖z‖ ^ (N + 1) :=
        pow_lt_pow_left₀ hgt zero_le_one (Nat.succ_ne_zero N)
      rw [one_pow] at hgt1; linarith
  exact (h1.mul h2).mul h3

/-- Composition identity for odd `N = 2 * m + 3`:
`sparseGamma2Poly (2 * m + 3) γ₂ = (quadrinomialQ (m + 3) γ₂).comp (X ^ 2)`. -/
theorem sparseGamma2Poly_two_mul_add_three_eq_comp_X_sq (m : ℕ) (γ₂ : ℝ) :
    sparseGamma2Poly (2 * m + 3) γ₂ = (quadrinomialQ (m + 3) γ₂).comp (Polynomial.X ^ 2) := by
  rw [quadrinomialQ_def, show m + 3 - 1 = m + 2 from rfl, Polynomial.sub_comp, Polynomial.add_comp,
    Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp,
    Polynomial.X_comp, Polynomial.X_pow_comp, Polynomial.X_pow_comp, ← pow_mul, ← pow_mul,
    show 2 * (m + 2) = 2 * m + 3 + 1 by omega, show 2 * (m + 3) = 2 * m + 3 + 3 by omega,
    sparseGamma2Poly_def]
  ring

/-- Unit-circle root equivalence for odd `N = 2 * m + 3` via `quadrinomialQ (m + 3) γ₂`. -/
theorem allRootsOnUnitCircle_sparseGamma2Poly_two_mul_add_three_iff (m : ℕ) (γ₂ : ℝ) :
    AllRootsOnUnitCircle (sparseGamma2Poly (2 * m + 3) γ₂) ↔
      AllRootsOnUnitCircle (quadrinomialQ (m + 3) γ₂) := by
  rw [sparseGamma2Poly_two_mul_add_three_eq_comp_X_sq, allRootsOnUnitCircle_comp_X_sq_iff]

/-- Explicit factorization at `N = 5` (`N ≡ 1 (mod 4)`) and `γ₂ = 2`:
`sparseGamma2Poly 5 2 = (1 - X ^ 2) * (1 + X ^ 2) ^ 3`. -/
theorem sparseGamma2Poly_five_two :
    sparseGamma2Poly 5 2 = (1 - Polynomial.X ^ 2) * (1 + Polynomial.X ^ 2) ^ 3 := by
  rw [sparseGamma2Poly_def, Polynomial.C_ofNat]; ring

/-- Concrete odd-`N` counterexample (`N = 5`, `s = 2 ≤ 5`, `γ₂ = 2 > 1`) whose zeros all lie on the
unit circle, refuting the unqualified `γ₂ ≤ 1` bound for odd `N`. -/
theorem allRootsOnUnitCircle_sparseGamma2Poly_five_two :
    AllRootsOnUnitCircle (sparseGamma2Poly 5 2) := by
  rw [sparseGamma2Poly_five_two,
    show (1 - Polynomial.X ^ 2 : ℝ[X]) = (1 - Polynomial.X) * (1 + Polynomial.X) by ring]
  have h1 : AllRootsOnUnitCircle (1 - Polynomial.X) := by
    simpa using allRootsOnUnitCircle_one_sub_X_pow 1
  have h2 : AllRootsOnUnitCircle (1 + Polynomial.X) := by
    simpa using allRootsOnUnitCircle_one_add_X_pow 1
  have hq : AllRootsOnUnitCircle (1 + Polynomial.X ^ 2) := by
    have heq : (1 + Polynomial.X ^ 2 : ℝ[X]) =
        Polynomial.X ^ 2 + Polynomial.C (2 * (0 : ℝ)) * Polynomial.X + 1 := by
      simp [ add_comm]
    rw [heq]
    exact allRootsOnUnitCircle_quadratic (by norm_num)
  exact (h1.mul h2).mul (hq.pow 3)

/-- Refutation of the unqualified odd-`N` statement `∀ N ≥ 2, Odd N → AllRootsOnUnitCircle ... →
γ₂ ≤ 1`, witnessed by `N = 5` and `γ₂ = 2`. -/
theorem not_forall_odd_le_one_of_allRootsOnUnitCircle_sparseGamma2Poly :
    ¬ (∀ N : ℕ, 2 ≤ N → Odd N → ∀ γ₂ : ℝ,
      AllRootsOnUnitCircle (sparseGamma2Poly N γ₂) → γ₂ ≤ 1) := by
  intro hall
  have h := hall 5 (by omega) (by decide) 2 allRootsOnUnitCircle_sparseGamma2Poly_five_two
  linarith

/-- Sharp repaired upper bound for `N ≡ 3 (mod 4)` (`N = 4 * m + 3`): if all complex zeros of
`sparseGamma2Poly (4 * m + 3) γ₂` lie on the unit circle, then `γ₂ ≤ 1`. -/
theorem le_one_of_allRootsOnUnitCircle_sparseGamma2Poly_four_mul_add_three (m : ℕ) {γ₂ : ℝ}
    (h : AllRootsOnUnitCircle (sparseGamma2Poly (4 * m + 3) γ₂)) : γ₂ ≤ 1 := by
  rw [show 4 * m + 3 = 2 * (2 * m) + 3 by omega,
    allRootsOnUnitCircle_sparseGamma2Poly_two_mul_add_three_iff] at h
  let Q := quadrinomialQ (2 * m + 3) γ₂
  have hdeg : Q.natDegree = 2 * m + 3 := natDegree_quadrinomialQ (by omega) γ₂
  have hodd : Odd Q.natDegree := by rw [hdeg]; exact ⟨m + 1, by omega⟩
  have hlc : Q.leadingCoeff = -1 := by
    rw [Polynomial.leadingCoeff, hdeg]
    simp only [Q, quadrinomialQ_def, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow,
      ite_true]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    ring
  have hnonneg := eval_neg_one_nonneg_of_allRootsOnUnitCircle hodd hlc h
  have hpow_even : (-1 : ℝ) ^ (2 * m + 2) = 1 := Even.neg_one_pow ⟨m + 1, by omega⟩
  have hpow_odd : (-1 : ℝ) ^ (2 * m + 3) = -1 := Odd.neg_one_pow ⟨m + 1, by omega⟩
  have heval : Q.eval (-1) = 2 * (1 - γ₂) := by
    simp only [Q, quadrinomialQ_def, show 2 * m + 3 - 1 = 2 * m + 2 from rfl,
      Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, hpow_even, hpow_odd]
    ring
  linarith

/-- Attainment of `γ₂ = 1` for `N = 4 * m + 3`: all complex zeros of
`sparseGamma2Poly (4 * m + 3) 1` lie on the unit circle. -/
theorem allRootsOnUnitCircle_sparseGamma2Poly_four_mul_add_three_one (m : ℕ) :
    AllRootsOnUnitCircle (sparseGamma2Poly (4 * m + 3) 1) :=
  allRootsOnUnitCircle_sparseGamma2Poly_of_abs_le_one (by omega) (by norm_num)

/-- Sharp two-sided bound for `N ≡ 1 (mod 4)` (`N = 4 * m + 1`, `1 ≤ m`): if all complex zeros of
`sparseGamma2Poly (4 * m + 1) γ₂` lie on the unit circle, then
`|γ₂| ≤ ((4 * m + 1 + 3 : ℕ) : ℝ) / ((4 * m + 1 - 1 : ℕ) : ℝ) = (m + 1 : ℝ) / (m : ℝ)`. -/
theorem abs_le_of_allRootsOnUnitCircle_sparseGamma2Poly_four_mul_add_one {m : ℕ} (hm : 1 ≤ m)
    {γ₂ : ℝ} (h : AllRootsOnUnitCircle (sparseGamma2Poly (4 * m + 1) γ₂)) :
    |γ₂| ≤ ((4 * m + 1 + 3 : ℕ) : ℝ) / ((4 * m + 1 - 1 : ℕ) : ℝ) ∧
      ((4 * m + 1 + 3 : ℕ) : ℝ) / ((4 * m + 1 - 1 : ℕ) : ℝ) = ((m + 1 : ℝ) / (m : ℝ)) := by
  have hratio :
      ((4 * m + 1 + 3 : ℕ) : ℝ) / ((4 * m + 1 - 1 : ℕ) : ℝ) = ((m + 1 : ℝ) / (m : ℝ)) := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show 4 * m + 1 + 3 = 4 * (m + 1) by omega, show 4 * m + 1 - 1 = 4 * m by omega]
    push_cast
    field_simp [hm0]
  refine ⟨?_, hratio⟩
  rw [hratio]
  rw [show 4 * m + 1 = 2 * (2 * m - 1) + 3 by omega,
    allRootsOnUnitCircle_sparseGamma2Poly_two_mul_add_three_iff,
    show 2 * m - 1 + 3 = 2 * m + 2 by omega,
    quadrinomialQ_add_two_eq_antisymmetricReciprocalPoly] at h
  have hbound := abs_gamma_le_extremalGamma_of_allRootsOnUnitCircle (by omega : 1 ≤ 2 * m)
    (by simp) h (le_refl 1)
  simp only [one_ne_zero, ↓reduceIte, abs_neg, extremalGamma_def, Nat.choose_self,
    Nat.choose_one_right, Nat.cast_one, one_mul] at hbound
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2m : ((2 * m + 1 + 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) = (m + 1 : ℝ) / (m : ℝ) := by
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
    push_cast
    field_simp [hm0]
  rwa [h2m] at hbound

/-- Attainment of the upper bound `γ₂ = (m + 1 : ℝ) / (m : ℝ) > 1` for every `N = 4 * m + 1`
(`1 ≤ m`): all complex zeros of `sparseGamma2Poly (4 * m + 1) ((m + 1 : ℝ) / (m : ℝ))` lie on the
unit circle. -/
theorem allRootsOnUnitCircle_sparseGamma2Poly_four_mul_add_one_extremal {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) < (m + 1 : ℝ) / (m : ℝ) ∧
      AllRootsOnUnitCircle (sparseGamma2Poly (4 * m + 1) ((m + 1 : ℝ) / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨(one_lt_div hm_pos).mpr (by linarith), ?_⟩
  rw [show 4 * m + 1 = 2 * (2 * m - 1) + 3 by omega,
    allRootsOnUnitCircle_sparseGamma2Poly_two_mul_add_three_iff,
    show 2 * m - 1 + 3 = 2 * m + 2 by omega]
  let κ : ℝ := (m + 1 : ℝ) / (m : ℝ)
  have hcomp_neg : (quadrinomialQ (2 * m + 2) (-κ)).comp (-Polynomial.X) =
      quadrinomialQ (2 * m + 2) κ := by
    have hp1 : (-Polynomial.X : ℝ[X]) ^ (2 * m + 1) = -Polynomial.X ^ (2 * m + 1) :=
      Odd.neg_pow ⟨m, rfl⟩ Polynomial.X
    have hp2 : (-Polynomial.X : ℝ[X]) ^ (2 * m + 2) = Polynomial.X ^ (2 * m + 2) :=
      Even.neg_pow ⟨m + 1, by omega⟩ Polynomial.X
    rw [quadrinomialQ_def, quadrinomialQ_def, show 2 * m + 2 - 1 = 2 * m + 1 from rfl,
      Polynomial.sub_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.X_pow_comp,
      Polynomial.X_pow_comp, hp1, hp2, Polynomial.C_neg]
    ring
  change AllRootsOnUnitCircle (quadrinomialQ (2 * m + 2) κ)
  rw [← hcomp_neg, allRootsOnUnitCircle_comp_neg_X_iff,
    quadrinomialQ_add_two_eq_antisymmetricReciprocalPoly]
  have hext : antisymmetricReciprocalPoly (2 * m) 1 (fun j : ℕ ↦ if j = 0 then (1 : ℝ) else -(-κ)) =
      extremalAntisymmetricPoly (2 * m) 1 := by
    rw [extremalAntisymmetricPoly_def, antisymmetricReciprocalPoly_def,
      antisymmetricReciprocalPoly_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · have hj1 : j = 1 := by omega
      subst hj1
      congr 2
      simp only [one_ne_zero, ↓reduceIte, neg_neg, extremalGamma_def, Nat.choose_self,
        Nat.choose_one_right, Nat.cast_one, one_mul, κ]
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
      push_cast
      field_simp [hm_pos.ne']
  rw [hext]
  exact allRootsOnUnitCircle_extremalAntisymmetricPoly (by omega)

/-! ### Section 5: Positive-Coefficient Reflected Extremal Polynomials and Joint Witness -/

/-- When `s ≤ N` and `Even (N - s)`, substituting `-X` into `antisymmetricReciprocalPoly N s γ`
produces the positive-sign reciprocal expansion
$P(-z) = \sum_{j = 0}^s \gamma_j (z^j + z^{N + s + 1 - j})$. -/
theorem comp_neg_X_antisymmetricReciprocalPoly_of_even {N s : ℕ} (hs : s ≤ N)
    (heven : Even (N - s)) (γ : ℕ → ℝ) :
    (antisymmetricReciprocalPoly N s γ).comp (-Polynomial.X) =
      ∑ j ∈ Finset.range (s + 1),
        Polynomial.C (γ j) * (Polynomial.X ^ j + Polynomial.X ^ (N + s + 1 - j)) := by
  obtain ⟨m, hm⟩ := heven
  have hodd_deg : Odd (N + s + 1) := ⟨m + s, by omega⟩
  rw [antisymmetricReciprocalPoly_def, Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hnegX : ∀ k : ℕ,
      (-Polynomial.X : ℝ[X]) ^ k = Polynomial.C ((-1 : ℝ) ^ k) * Polynomial.X ^ k :=
    fun k ↦ by
      rw [show (-Polynomial.X : ℝ[X]) = Polynomial.C (-1 : ℝ) * Polynomial.X by simp, mul_pow,
        ← Polynomial.C_pow]
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.X_pow_comp,
    Polynomial.X_pow_comp, hnegX j, hnegX (N + s + 1 - j), mul_sub, ← mul_assoc, ← mul_assoc,
    ← Polynomial.C_mul, ← Polynomial.C_mul]
  have h1 : (-1 : ℝ) ^ j * γ j * (-1 : ℝ) ^ j = γ j := by
    have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
      rw [← pow_add, ← two_mul, (even_two_mul j).neg_one_pow]
    linear_combination γ j * hsq
  have h2 : (-1 : ℝ) ^ j * γ j * (-1 : ℝ) ^ (N + s + 1 - j) = -γ j := by
    have hprod : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (N + s + 1 - j) = -1 := by
      rw [← pow_add, show j + (N + s + 1 - j) = N + s + 1 by omega, hodd_deg.neg_one_pow]
    linear_combination γ j * hprod
  rw [h1, h2, Polynomial.C_neg]
  ring

/-- Complete piecewise coefficient formula for `(antisymmetricReciprocalPoly N s γ).comp (-X)`
when `s ≤ N` and `Even (N - s)`. -/
theorem coeff_comp_neg_X_antisymmetricReciprocalPoly_of_even {N s : ℕ} (hs : s ≤ N)
    (heven : Even (N - s)) (γ : ℕ → ℝ) (k : ℕ) :
    ((antisymmetricReciprocalPoly N s γ).comp (-Polynomial.X)).coeff k =
      if k ≤ s then γ k
      else if N + 1 ≤ k ∧ k ≤ N + s + 1 then γ (N + s + 1 - k)
      else 0 := by
  rw [comp_neg_X_antisymmetricReciprocalPoly_of_even hs heven γ, coeff_finset_sum_real]
  have hterm : ∀ j : ℕ,
      (Polynomial.C (γ j) * (Polynomial.X ^ j + Polynomial.X ^ (N + s + 1 - j))).coeff k =
        γ j * ((if k = j then 1 else 0) + (if k = N + s + 1 - j then 1 else 0)) := fun j ↦ by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_X_pow]
  simp_rw [hterm]
  split_ifs with h1 h2
  · rw [Finset.sum_eq_single k]
    · rw [ite_eq_left rfl, ite_eq_right (by omega), add_zero, mul_one]
    · intro j hj hjk
      rw [Finset.mem_range] at hj
      rw [ite_eq_right hjk.symm, ite_eq_right (by omega), add_zero, mul_zero]
    · intro hk'; rw [Finset.mem_range] at hk'; omega
  · rw [Finset.sum_eq_single (N + s + 1 - k)]
    · rw [ite_eq_right (by omega), show N + s + 1 - (N + s + 1 - k) = k by omega,
        ite_eq_left rfl, zero_add, mul_one]
    · intro j hj hjk
      rw [Finset.mem_range] at hj
      rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, mul_zero]
    · intro hk'; rw [Finset.mem_range] at hk'; omega
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, mul_zero]

/-- All complex zeros of the reflected extremal polynomial
`(extremalAntisymmetricPoly N s).comp (-X)` (`s ≤ N`) lie on the unit circle. -/
theorem allRootsOnUnitCircle_comp_neg_X_extremalAntisymmetricPoly {N s : ℕ} (hs : s ≤ N) :
    AllRootsOnUnitCircle ((extremalAntisymmetricPoly N s).comp (-Polynomial.X)) :=
  allRootsOnUnitCircle_comp_neg_X_iff.mpr (allRootsOnUnitCircle_extremalAntisymmetricPoly hs)

/-- Every power-basis coefficient of `(extremalAntisymmetricPoly N s).comp (-X)` is nonnegative
when `s ≤ N` and `Even (N - s)`. -/
theorem coeff_nonneg_comp_neg_X_extremalAntisymmetricPoly {N s : ℕ} (hs : s ≤ N)
    (heven : Even (N - s)) (k : ℕ) :
    0 ≤ ((extremalAntisymmetricPoly N s).comp (-Polynomial.X)).coeff k := by
  rw [extremalAntisymmetricPoly_def,
    coeff_comp_neg_X_antisymmetricReciprocalPoly_of_even hs heven]
  split_ifs with h1 h2
  · exact (extremalGamma_pos hs h1).le
  · exact (extremalGamma_pos hs (by omega : N + s + 1 - k ≤ s)).le
  · exact le_rfl

/-- Lower-half coefficients (`k ≤ s`) of `(extremalAntisymmetricPoly N s).comp (-X)` are strictly
positive when `s ≤ N` and `Even (N - s)`. -/
theorem coeff_pos_comp_neg_X_extremalAntisymmetricPoly_of_le {N s k : ℕ} (hs : s ≤ N)
    (heven : Even (N - s)) (hk : k ≤ s) :
    0 < ((extremalAntisymmetricPoly N s).comp (-Polynomial.X)).coeff k := by
  rw [extremalAntisymmetricPoly_def,
    coeff_comp_neg_X_antisymmetricReciprocalPoly_of_even hs heven, ite_eq_left hk]
  exact extremalGamma_pos hs hk

/-- Upper-half coefficients (`N + 1 ≤ k ≤ N + s + 1`) of
`(extremalAntisymmetricPoly N s).comp (-X)` are strictly positive for `s ≤ N`, `Even (N - s)`. -/
theorem coeff_pos_comp_neg_X_extremalAntisymmetricPoly_of_high {N s k : ℕ} (hs : s ≤ N)
    (heven : Even (N - s)) (hk1 : N + 1 ≤ k) (hk2 : k ≤ N + s + 1) :
    0 < ((extremalAntisymmetricPoly N s).comp (-Polynomial.X)).coeff k := by
  rw [extremalAntisymmetricPoly_def,
    coeff_comp_neg_X_antisymmetricReciprocalPoly_of_even hs heven,
    ite_eq_right (by omega : ¬ k ≤ s), ite_eq_left ⟨hk1, hk2⟩]
  exact extremalGamma_pos hs (by omega : N + s + 1 - k ≤ s)

/-- At `s = N`, every power-basis coefficient `k ≤ 2 * N + 1` of
`(extremalAntisymmetricPoly N N).comp (-X)` is strictly positive. -/
theorem coeff_pos_comp_neg_X_extremalAntisymmetricPoly_self {N k : ℕ} (hk : k ≤ 2 * N + 1) :
    0 < ((extremalAntisymmetricPoly N N).comp (-Polynomial.X)).coeff k := by
  have heven : Even (N - N) := by simp
  by_cases hks : k ≤ N
  · exact coeff_pos_comp_neg_X_extremalAntisymmetricPoly_of_le (le_refl N) heven hks
  · exact coeff_pos_comp_neg_X_extremalAntisymmetricPoly_of_high (le_refl N) heven
      (by omega) (by omega)

/-- Non-degenerate intended-domain joint witness at `N = 6, s = 2` (`2 ≤ 6`, `Even (6 - 2)`),
simultaneously instantiating the strict set inclusions
$\tilde{\Pi} \subsetneq \mathcal{U}_{6,2} \subsetneq \hat{\Pi}$, the explicit extremal corner
`extremalCoeffVec 6 2 = ![3, 12 / 5]`, box and $\ell^1$ sharpness, and the unit-circle root and
positive-coefficient properties of the reflected extremal polynomial of degree `9`. -/
theorem extremalBounds_intended_domain_witness_six_two :
    2 ≤ 6 ∧ Even (6 - 2) ∧
      innerL1Cube 2 ⊆ unitCircleCoeffSet 6 2 ∧
      unitCircleCoeffSet 6 2 ⊆ outerParallelepiped 6 2 ∧
      extremalCoeffVec 6 2 = ![(3 : ℝ), 12 / 5] ∧
      extremalCoeffVec 6 2 ∈ unitCircleCoeffSet 6 2 ∧
      extremalCoeffVec 6 2 ∉ innerL1Cube 2 ∧
      ![(0 : ℝ), -2] ∈ outerParallelepiped 6 2 ∧
      ![(0 : ℝ), -2] ∉ unitCircleCoeffSet 6 2 ∧
      AllRootsOnUnitCircle ((extremalAntisymmetricPoly 6 2).comp (-Polynomial.X)) ∧
      (∀ k : ℕ, 0 ≤ ((extremalAntisymmetricPoly 6 2).comp (-Polynomial.X)).coeff k) ∧
      (∀ k ≤ 2, 0 < ((extremalAntisymmetricPoly 6 2).comp (-Polynomial.X)).coeff k) ∧
      (∀ k, 7 ≤ k → k ≤ 9 →
        0 < ((extremalAntisymmetricPoly 6 2).comp (-Polynomial.X)).coeff k) := by
  have hs : 2 ≤ 6 := by omega
  have heven : Even (6 - 2) := ⟨2, by omega⟩
  have hvec : extremalCoeffVec 6 2 = ![(3 : ℝ), 12 / 5] := by
    ext i
    fin_cases i
    · simp [extremalCoeffVec, extremalGamma_def]; norm_num [Nat.choose]
    · simp [extremalCoeffVec, extremalGamma_def]; norm_num [Nat.choose]
  have hnot_inner : extremalCoeffVec 6 2 ∉ innerL1Cube 2 := by
    rw [mem_innerL1Cube_iff, hvec, Fin.sum_univ_two]
    norm_num
  have hout_mem : ![(0 : ℝ), -2] ∈ outerParallelepiped 6 2 := by
    intro i
    have hv := congr_fun hvec i
    rw [← extremalCoeffVec_apply, hv]
    fin_cases i <;> norm_num
  have hout_not_unit : ![(0 : ℝ), -2] ∉ unitCircleCoeffSet 6 2 := by
    rw [mem_unitCircleCoeffSet_iff, coeffSpacePoly_two_zero_cons_eq_sparseGamma2Poly]
    intro h
    have hge := neg_one_le_of_allRootsOnUnitCircle_sparseGamma2Poly_even ⟨3, rfl⟩ h
    linarith
  exact ⟨hs, heven, innerL1Cube_subset_unitCircleCoeffSet hs,
    unitCircleCoeffSet_subset_outerParallelepiped hs, hvec,
    extremalCoeffVec_mem_unitCircleCoeffSet hs, hnot_inner, hout_mem, hout_not_unit,
    allRootsOnUnitCircle_comp_neg_X_extremalAntisymmetricPoly hs,
    coeff_nonneg_comp_neg_X_extremalAntisymmetricPoly hs heven,
    fun _ hk ↦ coeff_pos_comp_neg_X_extremalAntisymmetricPoly_of_le hs heven hk,
    fun _ hk1 hk2 ↦ coeff_pos_comp_neg_X_extremalAntisymmetricPoly_of_high hs heven hk1
      (by omega)⟩

/-- Direct refutation of the Abstract coefficient-bound misprint (`main.tex` line 38,
$|\gamma_j| \le \binom{s}{j}\binom{N + s + 1}{j}^{-1}$): at `N = 1, s = 1`,
`γ := coeffExt 1 ![3]` has `γ 0 = 1`, `AllRootsOnUnitCircle (antisymmetricReciprocalPoly 1 1 γ)`,
and `|γ 1| = 3 > 1 / 3`. -/
theorem abstract_coeff_bound_refutation :
    let γ : ℕ → ℝ := coeffExt 1 ![3]
    γ 0 = 1 ∧
      AllRootsOnUnitCircle (antisymmetricReciprocalPoly 1 1 γ) ∧
      (Nat.choose 1 1 : ℝ) * ((Nat.choose (1 + 1 + 1) 1 : ℝ)⁻¹) < |γ 1| ∧
      ¬ (∀ (N s : ℕ), s ≤ N → ∀ (δ : ℕ → ℝ), δ 0 = 1 →
        AllRootsOnUnitCircle (antisymmetricReciprocalPoly N s δ) →
        ∀ j ∈ Finset.Icc 1 s,
          |δ j| ≤ (Nat.choose s j : ℝ) * ((Nat.choose (N + s + 1) j : ℝ)⁻¹)) := by
  intro γ
  have hvec : extremalCoeffVec 1 1 = ![(3 : ℝ)] := by
    ext i; fin_cases i; simp [extremalCoeffVec_apply, extremalGamma_def]
  have hcircle : AllRootsOnUnitCircle (antisymmetricReciprocalPoly 1 1 γ) := by
    rw [← coeffSpacePoly_eq_antisymmetricReciprocalPoly, ← hvec]
    exact extremalCoeffVec_mem_unitCircleCoeffSet (le_refl 1)
  have hg1 : γ 1 = 3 := coeffExt_succ 1 ![3] ⟨0, Nat.zero_lt_one⟩
  have hlt : (Nat.choose 1 1 : ℝ) * ((Nat.choose (1 + 1 + 1) 1 : ℝ)⁻¹) < |γ 1| := by
    rw [hg1]
    norm_num [Nat.choose]
  refine ⟨rfl, hcircle, hlt, fun hall ↦ ?_⟩
  have hle := hall 1 1 (le_refl 1) γ rfl hcircle 1 (by simp)
  linarith

end

end Papers.arxiv_2602_19132
