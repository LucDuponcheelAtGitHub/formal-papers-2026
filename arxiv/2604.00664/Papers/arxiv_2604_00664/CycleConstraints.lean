module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabor Riccardi, Ambrogio Maria Bernardelli,
   Stefano Gualandi, "Theoretical Perspectives on Jabr-Type Convex Relaxations for AC Optimal
   Power Flow", arXiv:2604.00664 (v2), https://arxiv.org/abs/2604.00664. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Section 3.1: Cycle-Based Constraints and Sum-to-Product Identities for Jabr ACOPF Relaxations

Formalization of Section 3.1 (Cycle-based constraints) of Gabor Riccardi, Ambrogio Maria
Bernardelli, and Stefano Gualandi, *Theoretical Perspectives on Jabr-Type Convex Relaxations for
AC Optimal Power Flow*, `arXiv:2604.00664v2`.

## Main declarations

- Generalized sum-to-product identities:
  `Papers.arxiv_2604_00664.sin_sum_eq_sum_powersetCard`,
  `Papers.arxiv_2604_00664.cos_sum_eq_sum_powersetCard`.
- Repaired general cycle polynomial, explicit 3- and 4-cycle expansions, modulo-`2π`
  characterization, and bounded-angle real-sum specializations:
  `Papers.arxiv_2604_00664.cycSucc`, `Papers.arxiv_2604_00664.cycleCosPoly`,
  `Papers.arxiv_2604_00664.cycleCosPoly_three`, `Papers.arxiv_2604_00664.cycleCosPoly_four`,
  `Papers.arxiv_2604_00664.cycleCosPoly_eq_prod_sq_mul_cos_sum`,
  `Papers.arxiv_2604_00664.cycleCosPoly_eq_prod_sq_iff_sum_coe_eq_zero`,
  `Papers.arxiv_2604_00664.cycleCosPoly_eq_prod_sq_iff_sum_neg_coe_eq_zero`,
  `Papers.arxiv_2604_00664.sum_eq_zero_of_coe_addCircle_eq_zero_of_abs_lt`,
  `Papers.arxiv_2604_00664.threeCycle_sum_coe_eq_zero_iff_sum_eq_zero`,
  `Papers.arxiv_2604_00664.fourCycle_sum_coe_eq_zero_iff_sum_eq_zero`,
  `Papers.arxiv_2604_00664.cycleCosPoly_three_eq_prod_sq_iff_sum_eq_zero`,
  `Papers.arxiv_2604_00664.cycleCosPoly_four_eq_prod_sq_iff_sum_eq_zero`.
- Literal `k = 1` cycle polynomial and statement-discrepancy counterexamples:
  `Papers.arxiv_2604_00664.literalCycleCosPoly`,
  `Papers.arxiv_2604_00664.cycleCosPoly_eq_prod_add_literalCycleCosPoly`,
  `Papers.arxiv_2604_00664.exists_threeCycle_literalCycleCosPoly_not_zero_mod_twoPi`,
  `Papers.arxiv_2604_00664.literalCycleCosPoly_three_zero_angles_ne`.

## Source correspondence

- `\label{sum-to-product}` (`\label{sin1}`, `main.tex` lines 444–466):
  `Papers.arxiv_2604_00664.sin_sum_eq_sum_powersetCard`,
  `Papers.arxiv_2604_00664.cos_sum_eq_sum_powersetCard`.
- `\label{obs: cycle constraint}`, `\label{eq: cycle constraint}` (`main.tex` lines 470–475):
  `Papers.arxiv_2604_00664.cycleCosPoly_eq_prod_sq_iff_sum_coe_eq_zero`,
  `Papers.arxiv_2604_00664.cycleCosPoly_eq_prod_sq_iff_sum_neg_coe_eq_zero`,
  `Papers.arxiv_2604_00664.cycleCosPoly_three_eq_prod_sq_iff_sum_eq_zero`,
  `Papers.arxiv_2604_00664.cycleCosPoly_four_eq_prod_sq_iff_sum_eq_zero`,
  `Papers.arxiv_2604_00664.exists_threeCycle_literalCycleCosPoly_not_zero_mod_twoPi`,
  `Papers.arxiv_2604_00664.literalCycleCosPoly_three_zero_angles_ne`.

## Formalization Notes

In `arXiv:2604.00664v2`, equation `\eqref{eq: cycle constraint}` inside Observation 3
(`\label{obs: cycle constraint}`, `main.tex` line 473) writes the outer summation lower bound as
`k = 1` instead of `k = 0`, omitting the `A = ∅` product term `\prod_{h=1}^n c_{k_h k_{h+1}}` (note
that the explicit 3- and 4-cycle specializations `\eqref{eq: 3 cycle constraint}` and
`\eqref{eq: 4 cycle constraint}` on lines 506 and 512–514 include this `k = 0` term). With `k = 1`
literally, `Papers.arxiv_2604_00664.exists_threeCycle_literalCycleCosPoly_not_zero_mod_twoPi`
constructs a unit-voltage 3-cycle satisfying the literal equation whose angle sum is nonzero modulo
`2π`, and `Papers.arxiv_2604_00664.literalCycleCosPoly_three_zero_angles_ne` shows that the
zero-angle unit-voltage 3-cycle violates the literal equation (`0 ≠ 1`). Restoring `k = 0` in
`Papers.arxiv_2604_00664.cycleCosPoly` yields the exact characterization
`Papers.arxiv_2604_00664.cycleCosPoly_eq_prod_sq_iff_sum_coe_eq_zero`.
-/

public section

namespace Papers.arxiv_2604_00664

/-! ### Section 3.1: Generalized Sum-to-Product Identities -/

section SumToProduct

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ m : ℕ, ∑ k ∈ Finset.range (2 * m), f k = ∑ ℓ ∈ Finset.range m, (f (2 * ℓ) + f (2 * ℓ + 1))
  | 0 => by simp
  | m + 1 => by
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, sum_range_two_mul f m,
      Finset.sum_range_succ, add_assoc]

private lemma complex_prod_add_I_eq (n : ℕ) (c s : Fin n → ℝ) :
    ∏ j : Fin n, ((c j : ℂ) + (s j : ℂ) * Complex.I) =
      ((∑ ℓ ∈ Finset.Iic (n / 2), ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard (2 * ℓ),
          (-1 : ℝ) ^ ℓ * (∏ h ∈ A, s h) * (∏ h ∈ Aᶜ, c h) : ℝ) : ℂ) +
      ((∑ ℓ ∈ Finset.Iic (n / 2), ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard (2 * ℓ + 1),
          (-1 : ℝ) ^ ℓ * (∏ h ∈ A, s h) * (∏ h ∈ Aᶜ, c h) : ℝ) : ℂ) * Complex.I := by
  let S : ℕ → ℝ := fun k ↦
    ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (∏ h ∈ A, s h) * (∏ h ∈ Aᶜ, c h)
  have hprod : ∏ j : Fin n, ((c j : ℂ) + (s j : ℂ) * Complex.I) =
      ∑ k ∈ Finset.range (n + 1), Complex.I ^ k * (S k : ℂ) := by
    calc ∏ j : Fin n, ((c j : ℂ) + (s j : ℂ) * Complex.I)
        = ∏ j ∈ (Finset.univ : Finset (Fin n)), ((s j : ℂ) * Complex.I + (c j : ℂ)) :=
          Finset.prod_congr rfl fun _ _ ↦ by ring
      _ = ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
            (∏ h ∈ A, ((s h : ℂ) * Complex.I)) * (∏ h ∈ Finset.univ \ A, (c h : ℂ)) :=
          Finset.prod_add (fun h ↦ (s h : ℂ) * Complex.I) (fun h ↦ (c h : ℂ)) Finset.univ
      _ = ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
            Complex.I ^ A.card * (((∏ h ∈ A, s h) * (∏ h ∈ Aᶜ, c h) : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun A _ ↦ by
            rw [Finset.prod_mul_distrib, Finset.prod_const, ← Finset.compl_eq_univ_sdiff,
              Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod]; ring
      _ = ∑ k ∈ Finset.range ((Finset.univ : Finset (Fin n)).card + 1),
            ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              Complex.I ^ A.card * (((∏ h ∈ A, s h) * (∏ h ∈ Aᶜ, c h) : ℝ) : ℂ) := by
          rw [Finset.powerset_card_biUnion,
            Finset.sum_biUnion ((Finset.univ.pairwise_disjoint_powersetCard).set_pairwise _)]
      _ = ∑ k ∈ Finset.range (n + 1), Complex.I ^ k * (S k : ℂ) := by
          rw [Finset.card_fin]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [S, Complex.ofReal_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_powersetCard.mp hA).2]
  have hext : ∑ k ∈ Finset.range (n + 1), Complex.I ^ k * (S k : ℂ) =
      ∑ k ∈ Finset.range (2 * (n / 2 + 1)), Complex.I ^ k * (S k : ℂ) := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
    have hgt : (Finset.univ : Finset (Fin n)).card < k := by
      rw [Finset.card_fin]; simp only [Finset.mem_range, not_lt] at hk; omega
    simp [S, Finset.powersetCard_eq_empty.mpr hgt]
  have hI_even (ℓ : ℕ) : Complex.I ^ (2 * ℓ) = ((-1 : ℝ) ^ ℓ : ℂ) := by
    rw [pow_mul, Complex.I_sq]; norm_cast
  have hI_odd (ℓ : ℕ) : Complex.I ^ (2 * ℓ + 1) = ((-1 : ℝ) ^ ℓ : ℂ) * Complex.I := by
    rw [pow_succ, hI_even]
  have hrange : Finset.range (n / 2 + 1) = Finset.Iic (n / 2) := by ext ℓ; simp
  rw [hprod, hext, sum_range_two_mul, hrange]; simp only [hI_even, hI_odd, S]; push_cast
  rw [Finset.sum_add_distrib, Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun ℓ _ ↦ ?_ <;>
    simp only [Finset.mul_sum, Finset.sum_mul] <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma complex_prod_add_I_re (n : ℕ) (c s : Fin n → ℝ) :
    (∏ j : Fin n, ((c j : ℂ) + (s j : ℂ) * Complex.I)).re =
      ∑ ℓ ∈ Finset.Iic (n / 2), ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard (2 * ℓ),
        (-1 : ℝ) ^ ℓ * (∏ h ∈ A, s h) * (∏ h ∈ Aᶜ, c h) := by
  have h := congr_arg Complex.re (complex_prod_add_I_eq n c s)
  rwa [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    add_zero] at h

private lemma complex_prod_add_I_im (n : ℕ) (c s : Fin n → ℝ) :
    (∏ j : Fin n, ((c j : ℂ) + (s j : ℂ) * Complex.I)).im =
      ∑ ℓ ∈ Finset.Iic (n / 2), ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard (2 * ℓ + 1),
        (-1 : ℝ) ^ ℓ * (∏ h ∈ A, s h) * (∏ h ∈ Aᶜ, c h) := by
  have h := congr_arg Complex.im (complex_prod_add_I_eq n c s)
  rwa [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at h

private lemma complex_exp_sum_eq (n : ℕ) (θ : Fin n → ℝ) :
    Complex.exp ((∑ i : Fin n, θ i : ℝ) * Complex.I) =
      ∏ i : Fin n, ((Real.cos (θ i) : ℂ) + (Real.sin (θ i) : ℂ) * Complex.I) := by
  rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Generalized sum-to-product formula for sine over `θ : Fin n → ℝ`, expanding
`Real.sin (∑ i, θ i)` over odd-cardinality subsets `A ⊆ Fin n` of size `2 * ℓ + 1`. -/
theorem sin_sum_eq_sum_powersetCard (n : ℕ) (θ : Fin n → ℝ) :
    Real.sin (∑ i : Fin n, θ i) =
      ∑ ℓ ∈ Finset.Iic (n / 2), ∑ A ∈ Finset.univ.powersetCard (2 * ℓ + 1),
        (-1 : ℝ) ^ ℓ * (∏ h ∈ A, Real.sin (θ h)) * (∏ h ∈ Aᶜ, Real.cos (θ h)) := by
  rw [← Complex.exp_ofReal_mul_I_im, complex_exp_sum_eq, complex_prod_add_I_im]

/-- Generalized sum-to-product formula for cosine over `θ : Fin n → ℝ`, expanding
`Real.cos (∑ i, θ i)` over even-cardinality subsets `A ⊆ Fin n` of size `2 * ℓ`. -/
theorem cos_sum_eq_sum_powersetCard (n : ℕ) (θ : Fin n → ℝ) :
    Real.cos (∑ i : Fin n, θ i) =
      ∑ ℓ ∈ Finset.Iic (n / 2), ∑ A ∈ Finset.univ.powersetCard (2 * ℓ),
        (-1 : ℝ) ^ ℓ * (∏ h ∈ A, Real.sin (θ h)) * (∏ h ∈ Aᶜ, Real.cos (θ h)) := by
  rw [← Complex.exp_ofReal_mul_I_re, complex_exp_sum_eq, complex_prod_add_I_re]

end SumToProduct

/-! ### Section 3.1: Cycle Polynomials, Modulo-`2π` Characterization, and `k = 1` Discrepancy -/

section CycleConstraint

/-- Cyclic successor `(h + 1) mod n` on `Fin n` for `n ≠ 0`, indexing the head bus of the `h`-th
directed edge along an `n`-cycle. -/
def cycSucc {n : ℕ} [NeZero n] (h : Fin n) : Fin n :=
  ⟨(h.1 + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- Definitional unfolding of `Papers.arxiv_2604_00664.cycSucc`. -/
theorem cycSucc_def {n : ℕ} [NeZero n] (h : Fin n) :
    cycSucc h = ⟨(h.1 + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
  rfl

@[simp, grind =]
theorem val_cycSucc {n : ℕ} [NeZero n] (h : Fin n) : (cycSucc h).1 = (h.1 + 1) % n := by
  rfl

/-- `cycSucc` is a bijection of `Fin n`. -/
theorem cycSucc_bijective {n : ℕ} [NeZero n] : Function.Bijective (cycSucc (n := n)) := by
  refine Finite.injective_iff_bijective.mp fun i j hij ↦ ?_
  have hval : (i.1 + 1) % n = (j.1 + 1) % n := by
    simpa only [val_cycSucc] using congr_arg Fin.val hij
  have hi := i.2; have hj := j.2
  ext
  by_cases hi1 : i.1 + 1 = n <;> by_cases hj1 : j.1 + 1 = n
  · omega
  · rw [hi1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
  · rw [hj1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega

private lemma prod_mul_cycSucc {n : ℕ} [NeZero n] (v : Fin n → ℝ) :
    ∏ h : Fin n, (v h * v (cycSucc h)) = ∏ i : Fin n, (v i) ^ 2 := by
  have hcomp : ∏ h : Fin n, v (cycSucc h) = ∏ i : Fin n, v i :=
    Equiv.prod_comp (Equiv.ofBijective cycSucc cycSucc_bijective) v
  rw [Finset.prod_mul_distrib, hcomp, ← sq, Finset.prod_pow]

/-- General `n`-cycle cosine polynomial in edge variables `c, s : Fin n → ℝ`, summing over all even
cardinalities `2 * ℓ` from `ℓ = 0` to `n / 2`. -/
def cycleCosPoly (n : ℕ) (c s : Fin n → ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.Iic (n / 2), ∑ A ∈ Finset.univ.powersetCard (2 * ℓ),
    (-1 : ℝ) ^ ℓ * (∏ h ∈ A, s h) * (∏ h ∈ Aᶜ, c h)

/-- Definitional unfolding of `Papers.arxiv_2604_00664.cycleCosPoly`. -/
theorem cycleCosPoly_def (n : ℕ) (c s : Fin n → ℝ) :
    cycleCosPoly n c s =
      ∑ ℓ ∈ Finset.Iic (n / 2), ∑ A ∈ Finset.univ.powersetCard (2 * ℓ),
        (-1 : ℝ) ^ ℓ * (∏ h ∈ A, s h) * (∏ h ∈ Aᶜ, c h) := by
  rfl

@[simp, grind =]
theorem cycleCosPoly_zero (c s : Fin 0 → ℝ) : cycleCosPoly 0 c s = 1 := by
  have h0 : Finset.Iic (0 / 2) = {0} := rfl
  rw [cycleCosPoly_def, h0, Finset.sum_singleton, Nat.mul_zero, Finset.powersetCard_zero]
  simp

/-- Explicit expansion of `cycleCosPoly 3 c s` in edge variables `c, s : Fin 3 → ℝ`. -/
theorem cycleCosPoly_three (c s : Fin 3 → ℝ) :
    cycleCosPoly 3 c s =
      c 0 * (c 1 * c 2 - s 1 * s 2) - s 0 * (s 1 * c 2 + c 1 * s 2) := by
  rw [cycleCosPoly_def, ← complex_prod_add_I_re, Fin.prod_univ_three]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Explicit expansion of `cycleCosPoly 4 c s` in edge variables `c, s : Fin 4 → ℝ`. -/
theorem cycleCosPoly_four (c s : Fin 4 → ℝ) :
    cycleCosPoly 4 c s =
      (c 0 * c 2 - s 0 * s 2) * (c 1 * c 3 - s 1 * s 3) -
        (s 0 * c 2 + c 0 * s 2) * (s 1 * c 3 + c 1 * s 3) := by
  rw [cycleCosPoly_def, ← complex_prod_add_I_re, Fin.prod_univ_four]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- On polar edge variables `c h = v h * v (cycSucc h) * cos (θ h)` and
`s h = v h * v (cycSucc h) * sin (θ h)` around an `n`-cycle, `cycleCosPoly n c s` factors as
`(∏ i, (v i) ^ 2) * cos (∑ h, θ h)`. -/
theorem cycleCosPoly_eq_prod_sq_mul_cos_sum {n : ℕ} [NeZero n] (v θ : Fin n → ℝ) :
    cycleCosPoly n (fun h ↦ v h * v (cycSucc h) * Real.cos (θ h))
        (fun h ↦ v h * v (cycSucc h) * Real.sin (θ h)) =
      (∏ i : Fin n, (v i) ^ 2) * Real.cos (∑ h : Fin n, θ h) := by
  rw [cycleCosPoly_def, cos_sum_eq_sum_powersetCard, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ ↦ ?_
  have hw : (∏ x ∈ A, v x) * (∏ x ∈ A, v (cycSucc x)) *
      ((∏ x ∈ Aᶜ, v x) * (∏ x ∈ Aᶜ, v (cycSucc x))) = ∏ i : Fin n, (v i) ^ 2 := by
    calc (∏ x ∈ A, v x) * (∏ x ∈ A, v (cycSucc x)) *
          ((∏ x ∈ Aᶜ, v x) * (∏ x ∈ Aᶜ, v (cycSucc x)))
        = (∏ x ∈ A, (v x * v (cycSucc x))) * (∏ x ∈ Aᶜ, (v x * v (cycSucc x))) := by
          simp only [Finset.prod_mul_distrib]
      _ = ∏ i : Fin n, (v i) ^ 2 := by rw [Finset.prod_mul_prod_compl, prod_mul_cycSucc]
  simp only [Finset.prod_mul_distrib]
  calc (-1 : ℝ) ^ ℓ * (((∏ x ∈ A, v x) * ∏ x ∈ A, v (cycSucc x)) * ∏ x ∈ A, Real.sin (θ x)) *
        (((∏ x ∈ Aᶜ, v x) * ∏ x ∈ Aᶜ, v (cycSucc x)) * ∏ x ∈ Aᶜ, Real.cos (θ x))
      = ((∏ x ∈ A, v x) * (∏ x ∈ A, v (cycSucc x)) *
          ((∏ x ∈ Aᶜ, v x) * (∏ x ∈ Aᶜ, v (cycSucc x)))) *
        ((-1 : ℝ) ^ ℓ * (∏ x ∈ A, Real.sin (θ x)) * ∏ x ∈ Aᶜ, Real.cos (θ x)) := by ring
    _ = (∏ i : Fin n, (v i) ^ 2) *
        ((-1 : ℝ) ^ ℓ * (∏ x ∈ A, Real.sin (θ x)) * ∏ x ∈ Aᶜ, Real.cos (θ x)) := by rw [hw]

private lemma cos_eq_one_iff_coe_addCircle_eq_zero (x : ℝ) :
    Real.cos x = 1 ↔ (x : AddCircle (2 * Real.pi)) = 0 := by
  rw [Real.cos_eq_one_iff, AddCircle.coe_eq_zero_iff]; simp_rw [zsmul_eq_mul]

/-- Repaired cycle-constraint characterization: for nonzero bus voltages `v : Fin n → ℝ` around an
`n`-cycle (`n ≠ 0`) and polar edge variables `c h = v h * v (cycSucc h) * cos (θ h)` and
`s h = v h * v (cycSucc h) * sin (θ h)`, `cycleCosPoly n c s = ∏ i, (v i) ^ 2` holds if and only if
the cycle angle sum vanishes in `AddCircle (2 * π)`. -/
theorem cycleCosPoly_eq_prod_sq_iff_sum_coe_eq_zero {n : ℕ} [NeZero n]
    {v : Fin n → ℝ} (hv : ∀ i, v i ≠ 0) (θ : Fin n → ℝ) :
    cycleCosPoly n (fun h ↦ v h * v (cycSucc h) * Real.cos (θ h))
        (fun h ↦ v h * v (cycSucc h) * Real.sin (θ h)) =
      ∏ i : Fin n, (v i) ^ 2 ↔ ((∑ h : Fin n, θ h : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
  rw [cycleCosPoly_eq_prod_sq_mul_cos_sum,
    mul_eq_left₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero 2 (hv i)),
    cos_eq_one_iff_coe_addCircle_eq_zero]

/-- Reversed-orientation form of the repaired cycle-constraint characterization, matching
`θ_{k_{i+1} k_i} = -θ_{k_i k_{i+1}}`: for nonzero bus voltages `v`, `cycleCosPoly n c s = ∏ i,
(v i) ^ 2` holds if and only if `∑ h, (-θ h)` vanishes in `AddCircle (2 * π)`. -/
theorem cycleCosPoly_eq_prod_sq_iff_sum_neg_coe_eq_zero {n : ℕ} [NeZero n]
    {v : Fin n → ℝ} (hv : ∀ i, v i ≠ 0) (θ : Fin n → ℝ) :
    cycleCosPoly n (fun h ↦ v h * v (cycSucc h) * Real.cos (θ h))
        (fun h ↦ v h * v (cycSucc h) * Real.sin (θ h)) =
      ∏ i : Fin n, (v i) ^ 2 ↔
      ((∑ h : Fin n, (-θ h) : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
  rw [cycleCosPoly_eq_prod_sq_iff_sum_coe_eq_zero hv θ, Finset.sum_neg_distrib,
    QuotientAddGroup.mk_neg, neg_eq_zero]

/-- Any real scalar `s` with `|s| < 2 * π` whose projection to `AddCircle (2 * π)` vanishes must
equal `0` in `ℝ`. -/
theorem sum_eq_zero_of_coe_addCircle_eq_zero_of_abs_lt {s : ℝ}
    (hcoe : (s : AddCircle (2 * Real.pi)) = 0) (hs : |s| < 2 * Real.pi) :
    s = 0 := by
  rw [AddCircle.coe_eq_zero_iff] at hcoe
  obtain ⟨k, hk⟩ := hcoe
  rw [zsmul_eq_mul] at hk
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [abs_lt] at hs
  have hk_gt : -1 < k := by
    by_contra hle
    push Not at hle
    have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast hle
    nlinarith [hs.1, hk]
  have hk_lt : k < 1 := by
    by_contra hge
    push Not at hge
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hge
    nlinarith [hs.2, hk]
  have hk0 : k = 0 := by omega
  simp [hk0] at hk
  exact hk.symm

/-- Under phase-angle difference bounds `∀ h : Fin 3, |θ h| < π / 2`, vanishing of the 3-cycle
angle sum modulo `2π` is equivalent to exact real vanishing `∑ h, θ h = 0`. -/
theorem threeCycle_sum_coe_eq_zero_iff_sum_eq_zero {θ : Fin 3 → ℝ}
    (hθ : ∀ h, |θ h| < Real.pi / 2) :
    ((∑ h : Fin 3, θ h : ℝ) : AddCircle (2 * Real.pi)) = 0 ↔ ∑ h : Fin 3, θ h = 0 := by
  refine ⟨fun hcoe ↦ sum_eq_zero_of_coe_addCircle_eq_zero_of_abs_lt hcoe ?_, fun h0 ↦ by simp [h0]⟩
  have h0 := abs_lt.mp (hθ 0); have h1 := abs_lt.mp (hθ 1); have h2 := abs_lt.mp (hθ 2)
  rw [Fin.sum_univ_three, abs_lt]
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Under phase-angle difference bounds `∀ h : Fin 4, |θ h| < π / 2`, vanishing of the 4-cycle
angle sum modulo `2π` is equivalent to exact real vanishing `∑ h, θ h = 0`. -/
theorem fourCycle_sum_coe_eq_zero_iff_sum_eq_zero {θ : Fin 4 → ℝ}
    (hθ : ∀ h, |θ h| < Real.pi / 2) :
    ((∑ h : Fin 4, θ h : ℝ) : AddCircle (2 * Real.pi)) = 0 ↔ ∑ h : Fin 4, θ h = 0 := by
  refine ⟨fun hcoe ↦ sum_eq_zero_of_coe_addCircle_eq_zero_of_abs_lt hcoe ?_, fun h0 ↦ by simp [h0]⟩
  have h0 := abs_lt.mp (hθ 0); have h1 := abs_lt.mp (hθ 1)
  have h2 := abs_lt.mp (hθ 2); have h3 := abs_lt.mp (hθ 3)
  rw [Fin.sum_univ_four, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- For nonzero bus voltages `v : Fin 3 → ℝ` and edge angles satisfying `∀ h, |θ h| < π / 2`, the
3-cycle polynomial constraint holds if and only if `∑ h, θ h = 0` in `ℝ`. -/
theorem cycleCosPoly_three_eq_prod_sq_iff_sum_eq_zero {v θ : Fin 3 → ℝ}
    (hv : ∀ i, v i ≠ 0) (hθ : ∀ h, |θ h| < Real.pi / 2) :
    cycleCosPoly 3 (fun h ↦ v h * v (cycSucc h) * Real.cos (θ h))
        (fun h ↦ v h * v (cycSucc h) * Real.sin (θ h)) =
      ∏ i : Fin 3, (v i) ^ 2 ↔ ∑ h : Fin 3, θ h = 0 :=
  (cycleCosPoly_eq_prod_sq_iff_sum_coe_eq_zero hv θ).trans
    (threeCycle_sum_coe_eq_zero_iff_sum_eq_zero hθ)

/-- For nonzero bus voltages `v : Fin 4 → ℝ` and edge angles satisfying `∀ h, |θ h| < π / 2`, the
4-cycle polynomial constraint holds if and only if `∑ h, θ h = 0` in `ℝ`. -/
theorem cycleCosPoly_four_eq_prod_sq_iff_sum_eq_zero {v θ : Fin 4 → ℝ}
    (hv : ∀ i, v i ≠ 0) (hθ : ∀ h, |θ h| < Real.pi / 2) :
    cycleCosPoly 4 (fun h ↦ v h * v (cycSucc h) * Real.cos (θ h))
        (fun h ↦ v h * v (cycSucc h) * Real.sin (θ h)) =
      ∏ i : Fin 4, (v i) ^ 2 ↔ ∑ h : Fin 4, θ h = 0 :=
  (cycleCosPoly_eq_prod_sq_iff_sum_coe_eq_zero hv θ).trans
    (fourCycle_sum_coe_eq_zero_iff_sum_eq_zero hθ)

/-- Truncated `n`-cycle cosine polynomial starting the outer summation at `ℓ = 1` instead of
`ℓ = 0`, omitting the `A = ∅` product `∏ h, c h`. -/
def literalCycleCosPoly (n : ℕ) (c s : Fin n → ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc 1 (n / 2), ∑ A ∈ Finset.univ.powersetCard (2 * ℓ),
    (-1 : ℝ) ^ ℓ * (∏ h ∈ A, s h) * (∏ h ∈ Aᶜ, c h)

/-- Definitional unfolding of `Papers.arxiv_2604_00664.literalCycleCosPoly`. -/
theorem literalCycleCosPoly_def (n : ℕ) (c s : Fin n → ℝ) :
    literalCycleCosPoly n c s =
      ∑ ℓ ∈ Finset.Icc 1 (n / 2), ∑ A ∈ Finset.univ.powersetCard (2 * ℓ),
        (-1 : ℝ) ^ ℓ * (∏ h ∈ A, s h) * (∏ h ∈ Aᶜ, c h) := by
  rfl

@[simp, grind =]
theorem literalCycleCosPoly_zero (c s : Fin 0 → ℝ) : literalCycleCosPoly 0 c s = 0 := by
  simp [literalCycleCosPoly_def]

/-- `cycleCosPoly` equals the `ℓ = 0` cosine product `∏ h, c h` plus `literalCycleCosPoly`. -/
theorem cycleCosPoly_eq_prod_add_literalCycleCosPoly (n : ℕ) (c s : Fin n → ℝ) :
    cycleCosPoly n c s = (∏ h : Fin n, c h) + literalCycleCosPoly n c s := by
  have hIic : Finset.Iic (n / 2) = insert 0 (Finset.Icc 1 (n / 2)) := by
    ext ℓ; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [cycleCosPoly_def, literalCycleCosPoly_def, hIic,
    Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 (n / 2))]
  congr 1; simp [Finset.powersetCard_zero]

private lemma literalCycleCosPoly_three_const (φ : ℝ) :
    literalCycleCosPoly 3 (fun _ : Fin 3 ↦ (1 : ℝ) * 1 * Real.cos φ)
        (fun _ : Fin 3 ↦ (1 : ℝ) * 1 * Real.sin φ) =
      3 * Real.cos φ ^ 3 - 3 * Real.cos φ := by
  let c : Fin 3 → ℝ := fun _ ↦ (1 : ℝ) * 1 * Real.cos φ
  let s : Fin 3 → ℝ := fun _ ↦ (1 : ℝ) * 1 * Real.sin φ
  have hsum := cycleCosPoly_eq_prod_add_literalCycleCosPoly 3 c s
  have hcyc : cycleCosPoly 3 c s = Real.cos (3 * φ) := by
    have h := cycleCosPoly_eq_prod_sq_mul_cos_sum (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ ↦ φ)
    simpa [c, s, Fin.sum_univ_three, two_mul, add_mul] using h
  have hprod : ∏ h : Fin 3, c h = Real.cos φ ^ 3 := by simp [c, pow_three]
  rw [hcyc, hprod, Real.cos_three_mul] at hsum; linarith

/-- There exist unit voltages `v = 1` (`v i ≠ 0`) and real edge angles `θ : Fin 3 → ℝ` around a
3-cycle satisfying `literalCycleCosPoly 3 c s = ∏ i, (v i) ^ 2` while neither `∑ h, θ h` nor
`∑ h, (-θ h)` vanishes in `AddCircle (2 * π)`. -/
theorem exists_threeCycle_literalCycleCosPoly_not_zero_mod_twoPi :
    ∃ (v θ : Fin 3 → ℝ), (∀ i, v i = 1) ∧ (∀ i, v i ≠ 0) ∧
      literalCycleCosPoly 3 (fun h ↦ v h * v (cycSucc h) * Real.cos (θ h))
          (fun h ↦ v h * v (cycSucc h) * Real.sin (θ h)) = ∏ i : Fin 3, (v i) ^ 2 ∧
      ((∑ h : Fin 3, θ h : ℝ) : AddCircle (2 * Real.pi)) ≠ 0 ∧
      ((∑ h : Fin 3, (-θ h) : ℝ) : AddCircle (2 * Real.pi)) ≠ 0 := by
  have hf_cont : ContinuousOn (fun x : ℝ ↦ 3 * x ^ 3 - 3 * x) (Set.Icc (-1 / 2 : ℝ) 0) := by
    fun_prop
  have hmem :
      (1 : ℝ) ∈ Set.Icc (3 * (0 : ℝ) ^ 3 - 3 * 0) (3 * (-1 / 2 : ℝ) ^ 3 - 3 * (-1 / 2)) := by
    simp only [Set.mem_Icc]; norm_num
  obtain ⟨x, hxIcc, hfx⟩ := intermediate_value_Icc' (by norm_num : (-1 / 2 : ℝ) ≤ 0) hf_cont hmem
  dsimp only at hfx
  let φ : ℝ := Real.arccos x
  have hcos : Real.cos φ = x := Real.cos_arccos (by linarith [hxIcc.1]) (by linarith [hxIcc.2])
  have hne_zero : ((∑ _h : Fin 3, φ : ℝ) : AddCircle (2 * Real.pi)) ≠ 0 := by
    intro hzero
    have hcyc_eq : cycleCosPoly 3 (fun _ : Fin 3 ↦ (1 : ℝ) * 1 * Real.cos φ)
        (fun _ : Fin 3 ↦ (1 : ℝ) * 1 * Real.sin φ) = 1 := by
      simpa using (cycleCosPoly_eq_prod_sq_iff_sum_coe_eq_zero (n := 3)
        (v := fun _ ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero) (fun _ ↦ φ)).mpr hzero
    have hsplit := cycleCosPoly_eq_prod_add_literalCycleCosPoly 3
      (fun _ : Fin 3 ↦ (1 : ℝ) * 1 * Real.cos φ) (fun _ : Fin 3 ↦ (1 : ℝ) * 1 * Real.sin φ)
    have hprod : ∏ _h : Fin 3, ((1 : ℝ) * 1 * Real.cos φ) = x ^ 3 := by simp [hcos, pow_three]
    rw [hcyc_eq, hprod, literalCycleCosPoly_three_const, hcos, hfx] at hsplit
    have hx3 : x ^ 3 = 0 := by linarith
    have hx : 3 * x = -1 := by linarith
    have hcontra : x ^ 3 = -1 / 27 := by linear_combination (9 * x ^ 2 - 3 * x + 1) * hx / 27
    linarith
  refine ⟨fun _ ↦ 1, fun _ ↦ φ, fun _ ↦ rfl, fun _ ↦ one_ne_zero, ?_, hne_zero, fun hneg ↦ ?_⟩
  · rw [literalCycleCosPoly_three_const, hcos]
    simp only [one_pow, Finset.prod_const_one]; exact hfx
  · rw [Finset.sum_neg_distrib, QuotientAddGroup.mk_neg, neg_eq_zero] at hneg
    exact hne_zero hneg

/-- On the zero-angle unit-voltage 3-cycle (`v = 1 > 0`, `θ = 0`, `c = 1 > 0`, `∑ θ = 0`),
`literalCycleCosPoly 3 c s = 0`, whereas `∏ i, (v i) ^ 2 = 1`. -/
theorem literalCycleCosPoly_three_zero_angles_ne :
    let v : Fin 3 → ℝ := fun _ ↦ 1
    let θ : Fin 3 → ℝ := fun _ ↦ 0
    let c : Fin 3 → ℝ := fun h ↦ v h * v (cycSucc h) * Real.cos (θ h)
    let s : Fin 3 → ℝ := fun h ↦ v h * v (cycSucc h) * Real.sin (θ h)
    (∀ i, 0 < v i) ∧ (∀ h, 0 < c h) ∧
      ((∑ h : Fin 3, θ h : ℝ) : AddCircle (2 * Real.pi)) = 0 ∧
      literalCycleCosPoly 3 c s = 0 ∧ literalCycleCosPoly 3 c s ≠ ∏ i : Fin 3, (v i) ^ 2 := by
  refine ⟨fun _ ↦ one_pos, fun _ ↦ by simp, by simp, ?_, ?_⟩
  · simpa using literalCycleCosPoly_three_const 0
  · rw [literalCycleCosPoly_three_const 0]; norm_num

end CycleConstraint

end Papers.arxiv_2604_00664
