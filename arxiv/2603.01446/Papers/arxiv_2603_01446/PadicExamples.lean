module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
"Non-Archimedean Tarski-Maligranda Inequalities", arXiv:2603.01446v2 (2026-05-11 e-print),
https://arxiv.org/abs/2603.01446v1. Original paper copyright (c) 2026 K. Mahesh Krishna,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
public import Papers.arxiv_2603_01446.NonArchimedean

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# p-adic Specializations and Separation Phenomena for Tarski-Maligranda Inequalities

Formalization of the 2-adic and odd-prime $p$-adic specializations of the non-Archimedean
Tarski-Maligranda inequalities from Section 2 of K. Mahesh Krishna,
*Non-Archimedean Tarski-Maligranda Inequalities* (`arXiv:2603.01446v2`), together with
infinite-dimensional non-Archimedean Banach space witnesses on $C(\mathbb{Z}_p, \mathbb{Q}_p)$,
the universal separation between Maligranda's Archimedean inequality and non-Archimedean normed
spaces (Abstract), and characteristic-$2$ sharpness on $\mathbb{F}_2$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2603_01446`:

* 2-adic specialization (`ℚ_[2]`):
  * `norm_two_padic_two`, `two_div_norm_two_padic_two`:
    `‖(2 : ℚ_[2])‖ = 1 / 2` and `2 / ‖(2 : ℚ_[2])‖ = 4`.
  * `abs_norm_sub_norm_le_four_mul_max`, `abs_norm_sub_norm_le_add_sub_four_mul`,
    `tarski_maligranda_padic_two`: 2-adic non-Archimedean Tarski-Maligranda bounds and full
    evaluation chain.
* Odd-prime $p$-adic specialization (`ℚ_[p]` for primes `p > 2`):
  * `norm_two_eq_one_of_two_lt`, `two_div_norm_two_eq_two_of_two_lt`:
    `‖(2 : ℚ_[p])‖ = 1` and `2 / ‖(2 : ℚ_[p])‖ = 2` for `2 < p`.
  * `abs_norm_sub_norm_le_two_mul_max_of_two_lt`,
    `abs_norm_sub_norm_eq_two_mul_max_of_two_lt`,
    `abs_norm_sub_norm_le_add_sub_two_mul_of_two_lt`,
    `tarski_maligranda_padic_of_two_lt`: odd-prime $p$-adic Tarski-Maligranda bounds, sharp
    collapsed equality, and full evaluation chain.
* Infinite-dimensional $p$-adic Banach space witnesses:
  * `padic_not_finite_continuousMap`: `C(ℤ_[p], ℚ_[p])` is not finitely generated over `ℚ_[p]`.
  * `exists_witness_continuousMap_two`: linearly independent non-constant functions in the
    complete ultrametric Banach space `C(ℤ_[2], ℚ_[2])` realizing the 2-adic Tarski-Maligranda
    inequalities with explicit nonzero norm evaluations, sharp upper-bound attainment, and strict
    secondary bounds.
  * `exists_witness_continuousMap_three`: linearly independent non-constant functions in the
    complete ultrametric Banach space `C(ℤ_[3], ℚ_[3])` realizing the 3-adic Tarski-Maligranda
    collapsed equality and strict lower bound with explicit nonzero norm evaluations.
* Archimedean-vs-non-Archimedean separation and characteristic-$2$ sharpness:
  * `not_forall_archimedean_maligranda`: Maligranda's Archimedean inequality fails in every
    nontrivial non-Archimedean normed space.
  * `trivialNonarchimedeanNormedFieldTwo`, `trivialNonarchimedeanNormedFieldTwo_norm_def`,
    `isUltrametricDist_trivialNonarchimedeanNormedFieldTwo`, `ringChar_two_and_norm_two_eq_zero`:
    trivial non-Archimedean valuation on `ZMod 2` witnessing `ringChar (ZMod 2) = 2`, vanishing of
    `2` and its valuation, and failure of the upper non-Archimedean Tarski-Maligranda bound for
    every real constant `C`, showing sharpness of the `ringChar K ≠ 2` hypothesis.

## Source correspondence

* `arXiv:2603.01446v2` (`MALIGRANDA.tex`, Abstract line 84 and Section 2, lines 210–234):
  * Example 2.2 (2-adic case, lines 210–221):
    `Papers.arxiv_2603_01446.norm_two_padic_two`,
    `Papers.arxiv_2603_01446.two_div_norm_two_padic_two`,
    `Papers.arxiv_2603_01446.abs_norm_sub_norm_le_four_mul_max`,
    `Papers.arxiv_2603_01446.abs_norm_sub_norm_le_add_sub_four_mul`,
    `Papers.arxiv_2603_01446.tarski_maligranda_padic_two`,
    `Papers.arxiv_2603_01446.exists_witness_continuousMap_two`.
  * Example 2.3 (odd-prime $p$-adic case, lines 222–233):
    `Papers.arxiv_2603_01446.norm_two_eq_one_of_two_lt`,
    `Papers.arxiv_2603_01446.two_div_norm_two_eq_two_of_two_lt`,
    `Papers.arxiv_2603_01446.abs_norm_sub_norm_le_two_mul_max_of_two_lt`,
    `Papers.arxiv_2603_01446.abs_norm_sub_norm_eq_two_mul_max_of_two_lt`,
    `Papers.arxiv_2603_01446.abs_norm_sub_norm_le_add_sub_two_mul_of_two_lt`,
    `Papers.arxiv_2603_01446.tarski_maligranda_padic_of_two_lt`,
    `Papers.arxiv_2603_01446.padic_not_finite_continuousMap`,
    `Papers.arxiv_2603_01446.exists_witness_continuousMap_three`.
  * Separation from Archimedean Tarski-Maligranda inequalities (Abstract, line 84) and sharpness of
    $\mathrm{char}(\mathbb{K}) \neq 2$ (Theorem 2.1, line 141):
    `Papers.arxiv_2603_01446.not_forall_archimedean_maligranda`,
    `Papers.arxiv_2603_01446.trivialNonarchimedeanNormedFieldTwo`,
    `Papers.arxiv_2603_01446.trivialNonarchimedeanNormedFieldTwo_norm_def`,
    `Papers.arxiv_2603_01446.isUltrametricDist_trivialNonarchimedeanNormedFieldTwo`,
    `Papers.arxiv_2603_01446.ringChar_two_and_norm_two_eq_zero`.
-/

public section

namespace Papers.arxiv_2603_01446

/-! ### 2-adic specialization -/

private lemma ringChar_padic_ne_two (p : ℕ) [Fact p.Prime] : ringChar ℚ_[p] ≠ 2 := by
  rw [ringChar.eq_zero]
  exact Nat.zero_ne_add_one 1

/-- In the field `ℚ_[2]` of 2-adic numbers, the 2-adic norm of `2` equals `1 / 2`. -/
theorem norm_two_padic_two : ‖(2 : ℚ_[2])‖ = 1 / 2 := by
  simpa [one_div] using (Padic.norm_p (p := 2))

/-- In the field `ℚ_[2]` of 2-adic numbers, the scaling factor `2 / ‖(2 : ℚ_[2])‖` equals `4`. -/
theorem two_div_norm_two_padic_two : 2 / ‖(2 : ℚ_[2])‖ = 4 := by
  rw [norm_two_padic_two]
  norm_num

/-- In any ultrametric seminormed vector space over `ℚ_[2]`,
`|‖x‖ - ‖y‖| ≤ 4 * max ‖x - y‖ ‖x + y‖ - (‖x‖ + ‖y‖)`. -/
theorem abs_norm_sub_norm_le_four_mul_max {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℚ_[2] X] [IsUltrametricDist X] (x y : X) :
    |‖x‖ - ‖y‖| ≤ 4 * max ‖x - y‖ ‖x + y‖ - (‖x‖ + ‖y‖) := by
  have h := abs_norm_sub_norm_le_div_norm_two_mul_max (ringChar_padic_ne_two 2) x y
  rwa [two_div_norm_two_padic_two] at h

/-- In any seminormed vector space over `ℚ_[2]`,
`|‖x‖ - ‖y‖| ≤ ‖x‖ + ‖y‖ - 4 * |‖x + y‖ - ‖x - y‖|`. -/
theorem abs_norm_sub_norm_le_add_sub_four_mul {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℚ_[2] X] (x y : X) :
    |‖x‖ - ‖y‖| ≤ ‖x‖ + ‖y‖ - 4 * |‖x + y‖ - ‖x - y‖| := by
  have h := abs_norm_sub_norm_le_add_sub_div_norm_two (ringChar_padic_ne_two 2) x y
  rwa [two_div_norm_two_padic_two] at h

/-- Full 2-adic non-Archimedean Tarski-Maligranda inequalities and scaling-factor evaluations in an
ultrametric seminormed vector space over `ℚ_[2]`. -/
theorem tarski_maligranda_padic_two {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℚ_[2] X] [IsUltrametricDist X] (x y : X) :
    (2 / ‖(2 : ℚ_[2])‖ * max ‖x - y‖ ‖x + y‖ - (‖x‖ + ‖y‖) =
        4 * max ‖x - y‖ ‖x + y‖ - (‖x‖ + ‖y‖) ∧
      |‖x‖ - ‖y‖| ≤ 4 * max ‖x - y‖ ‖x + y‖ - (‖x‖ + ‖y‖) ∧
      4 * max ‖x - y‖ ‖x + y‖ - (‖x‖ + ‖y‖) ≤ 4 * max ‖x‖ ‖y‖ - (‖x‖ + ‖y‖)) ∧
    (‖x‖ + ‖y‖ - 2 / ‖(2 : ℚ_[2])‖ * |‖x + y‖ - ‖x - y‖| =
        ‖x‖ + ‖y‖ - 4 * |‖x + y‖ - ‖x - y‖| ∧
      |‖x‖ - ‖y‖| ≤ ‖x‖ + ‖y‖ - 4 * |‖x + y‖ - ‖x - y‖|) := by
  have htm := nonarchimedean_tarski_maligranda (K := ℚ_[2]) (ringChar_padic_ne_two 2) x y
  rw [two_div_norm_two_padic_two] at htm ⊢
  exact ⟨⟨rfl, htm.1.1, htm.1.2⟩, ⟨rfl, htm.2⟩⟩

/-! ### Odd-prime p-adic specialization -/

/-- For any odd prime `p > 2`, the `p`-adic norm of `2` in `ℚ_[p]` equals `1`. -/
theorem norm_two_eq_one_of_two_lt {p : ℕ} [hp_prime : Fact p.Prime] (hp : 2 < p) :
    ‖(2 : ℚ_[p])‖ = 1 := by
  have hcop : p.Coprime 2 :=
    (hp_prime.out.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt Nat.zero_lt_two hp)
  simpa using (Padic.norm_natCast_eq_one_iff (p := p) (n := 2)).mpr hcop

/-- For any odd prime `p > 2`, the scaling factor `2 / ‖(2 : ℚ_[p])‖` equals `2`. -/
theorem two_div_norm_two_eq_two_of_two_lt {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    2 / ‖(2 : ℚ_[p])‖ = 2 := by
  rw [norm_two_eq_one_of_two_lt hp, div_one]

/-- In any ultrametric seminormed vector space over `ℚ_[p]` with `p > 2`,
`|‖x‖ - ‖y‖| ≤ 2 * max ‖x - y‖ ‖x + y‖ - (‖x‖ + ‖y‖)`. -/
theorem abs_norm_sub_norm_le_two_mul_max_of_two_lt {p : ℕ} [Fact p.Prime] {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℚ_[p] X] [IsUltrametricDist X] (hp : 2 < p)
    (x y : X) :
    |‖x‖ - ‖y‖| ≤ 2 * max ‖x - y‖ ‖x + y‖ - (‖x‖ + ‖y‖) :=
  (nonarchimedean_tarski_maligranda_of_norm_two_eq_one (norm_two_eq_one_of_two_lt hp) x y).1.1

/-- In any ultrametric seminormed vector space over `ℚ_[p]` with `p > 2`, the upper
Tarski-Maligranda bound collapses to the exact identity
`|‖x‖ - ‖y‖| = 2 * max ‖x - y‖ ‖x + y‖ - (‖x‖ + ‖y‖)`. -/
theorem abs_norm_sub_norm_eq_two_mul_max_of_two_lt {p : ℕ} [Fact p.Prime] {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℚ_[p] X] [IsUltrametricDist X] (hp : 2 < p)
    (x y : X) :
    |‖x‖ - ‖y‖| = 2 * max ‖x - y‖ ‖x + y‖ - (‖x‖ + ‖y‖) :=
  abs_norm_sub_norm_eq_of_norm_two_eq_one (norm_two_eq_one_of_two_lt hp) x y

/-- In any seminormed vector space over `ℚ_[p]` with `p > 2`,
`|‖x‖ - ‖y‖| ≤ ‖x‖ + ‖y‖ - 2 * |‖x + y‖ - ‖x - y‖|`. -/
theorem abs_norm_sub_norm_le_add_sub_two_mul_of_two_lt {p : ℕ} [Fact p.Prime] {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℚ_[p] X] (hp : 2 < p) (x y : X) :
    |‖x‖ - ‖y‖| ≤ ‖x‖ + ‖y‖ - 2 * |‖x + y‖ - ‖x - y‖| := by
  have h := abs_norm_sub_norm_le_add_sub_div_norm_two (ringChar_padic_ne_two p) x y
  rwa [two_div_norm_two_eq_two_of_two_lt hp] at h

/-- Full odd-prime $p$-adic non-Archimedean Tarski-Maligranda inequalities and scaling-factor
evaluations in an ultrametric seminormed vector space over `ℚ_[p]` for `p > 2`. -/
theorem tarski_maligranda_padic_of_two_lt {p : ℕ} [Fact p.Prime] {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℚ_[p] X] [IsUltrametricDist X] (hp : 2 < p)
    (x y : X) :
    (2 / ‖(2 : ℚ_[p])‖ * max ‖x - y‖ ‖x + y‖ - (‖x‖ + ‖y‖) =
        2 * max ‖x - y‖ ‖x + y‖ - (‖x‖ + ‖y‖) ∧
      |‖x‖ - ‖y‖| ≤ 2 * max ‖x - y‖ ‖x + y‖ - (‖x‖ + ‖y‖) ∧
      2 * max ‖x - y‖ ‖x + y‖ - (‖x‖ + ‖y‖) ≤ 2 * max ‖x‖ ‖y‖ - (‖x‖ + ‖y‖)) ∧
    (‖x‖ + ‖y‖ - 2 / ‖(2 : ℚ_[p])‖ * |‖x + y‖ - ‖x - y‖| =
        ‖x‖ + ‖y‖ - 2 * |‖x + y‖ - ‖x - y‖| ∧
      |‖x‖ - ‖y‖| ≤ ‖x‖ + ‖y‖ - 2 * |‖x + y‖ - ‖x - y‖|) := by
  have htm := nonarchimedean_tarski_maligranda_of_norm_two_eq_one
    (norm_two_eq_one_of_two_lt hp) x y
  rw [two_div_norm_two_eq_two_of_two_lt hp]
  exact ⟨⟨rfl, htm.1.1, htm.1.2⟩, ⟨rfl, htm.2⟩⟩

/-! ### Infinite-dimensional p-adic Banach spaces and concrete witnesses -/

private noncomputable def coeContinuousMap (p : ℕ) [Fact p.Prime] : C(ℤ_[p], ℚ_[p]) where
  toFun z := (z : ℚ_[p])
  continuous_toFun := continuous_subtype_val

@[simp]
private lemma coeContinuousMap_apply (p : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    coeContinuousMap p z = (z : ℚ_[p]) :=
  rfl

private lemma linearIndependent_monomial_continuousMap (p : ℕ) [Fact p.Prime] :
    LinearIndependent ℚ_[p] (fun n : ℕ ↦ (coeContinuousMap p) ^ n) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hgi
  let P : Polynomial ℚ_[p] := ∑ j ∈ s, Polynomial.monomial j (g j)
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff : P.coeff i = g i := by
      have hcoeff_val : ∀ t : Finset ℕ,
          (∑ j ∈ t, Polynomial.monomial j (g j)).coeff i = if i ∈ t then g i else 0 := by
        intro t
        refine Finset.induction_on t ?_ ?_
        · simp
        · intro a u ha ih
          rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Polynomial.coeff_monomial]
          by_cases hai : a = i
          · subst hai
            simp [ha]
          · simp [Ne.symm hai]
      dsimp only [P]
      rw [hcoeff_val s, ite_eq_left hi]
    exact hgi (by simpa [h0] using hcoeff.symm)
  have heval : ∀ m : ℕ, P.eval (m : ℚ_[p]) = 0 := fun m ↦ by
    have hm := DFunLike.congr_fun hg (m : ℤ_[p])
    have h1 : P.eval (m : ℚ_[p]) = ∑ j ∈ s, g j * (m : ℚ_[p]) ^ j := by
      have heval_sum : ∀ t : Finset ℕ,
          (∑ j ∈ t, Polynomial.monomial j (g j)).eval (m : ℚ_[p]) =
            ∑ j ∈ t, (Polynomial.monomial j (g j)).eval (m : ℚ_[p]) := by
        intro t
        refine Finset.induction_on t ?_ ?_
        · rw [Finset.sum_empty, Finset.sum_empty, Polynomial.eval_zero]
        · intro a u ha ih
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]
      dsimp only [P]
      rw [heval_sum s]
      simp only [Polynomial.eval_monomial]
    have h2 : (∑ j ∈ s, g j • coeContinuousMap p ^ j) (m : ℤ_[p]) =
        ∑ j ∈ s, g j * (m : ℚ_[p]) ^ j := by
      have h2' : ∀ t : Finset ℕ,
          (∑ j ∈ t, g j • coeContinuousMap p ^ j) (m : ℤ_[p]) =
            ∑ j ∈ t, g j * (m : ℚ_[p]) ^ j := by
        intro t
        refine Finset.induction_on t ?_ ?_
        · rw [Finset.sum_empty, ContinuousMap.zero_apply, Finset.sum_empty]
        · intro a u ha ih
          rw [Finset.sum_insert ha, ContinuousMap.add_apply, ContinuousMap.smul_apply,
            ContinuousMap.pow_apply, coeContinuousMap_apply, smul_eq_mul,
            Finset.sum_insert ha, ih]
          simp
      exact h2' s
    rw [h1, ← h2]
    simpa using hm
  have hinj : Function.Injective (fun m : ℕ ↦ (m : ℚ_[p])) := Nat.cast_injective
  have hsub : (Finset.range (P.roots.toFinset.card + 1)).image (fun m : ℕ ↦ (m : ℚ_[p])) ⊆
      P.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr (heval m))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
  omega

/-- For every prime `p`, the non-Archimedean Banach space `C(ℤ_[p], ℚ_[p])` of continuous
`ℚ_[p]`-valued functions on the compact `p`-adic integers `ℤ_[p]` is infinite-dimensional over
`ℚ_[p]`. -/
theorem padic_not_finite_continuousMap (p : ℕ) [Fact p.Prime] :
    ¬ Module.Finite ℚ_[p] C(ℤ_[p], ℚ_[p]) := by
  intro hfin
  exact Module.Finite.not_linearIndependent_of_infinite
    (R := ℚ_[p]) (M := C(ℤ_[p], ℚ_[p]))
    (fun n : ℕ ↦ (coeContinuousMap p) ^ n)
    (linearIndependent_monomial_continuousMap p)

private lemma norm_coeContinuousMap (p : ℕ) [Fact p.Prime] :
    ‖coeContinuousMap p‖ = 1 := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ zero_le_one]
    intro z
    exact z.norm_le_one
  · have h1 := (coeContinuousMap p).norm_coe_le_norm 1
    simpa using h1

private lemma norm_sq_coeContinuousMap (p : ℕ) [Fact p.Prime] :
    ‖(coeContinuousMap p) ^ 2‖ = 1 := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ zero_le_one]
    intro z
    calc ‖((coeContinuousMap p) ^ 2) z‖
        = ‖(z : ℚ_[p])‖ ^ 2 := by simp [norm_pow]
      _ ≤ 1 ^ 2 := sq_le_sq' (by linarith [norm_nonneg (z : ℚ_[p])]) z.norm_le_one
      _ = 1 := one_pow 2
  · have h1 := ((coeContinuousMap p) ^ 2).norm_coe_le_norm 1
    simpa using h1

/-- In the complete infinite-dimensional non-Archimedean Banach space `C(ℤ_[2], ℚ_[2])`, there
exist linearly independent non-constant functions `f, g` with `‖f‖ = 1`, `‖g‖ = 1`,
`‖f - g‖ = 1 / 2`, and `‖f + g‖ = 1 / 2` that satisfy the 2-adic Tarski-Maligranda inequalities
and attain exact equality in the upper bound `|‖f‖ - ‖g‖| = 4 * max ‖f - g‖ ‖f + g‖ - (‖f‖ + ‖g‖)`
with strict inequality `4 * max ‖f - g‖ ‖f + g‖ - (‖f‖ + ‖g‖) < 4 * max ‖f‖ ‖g‖ - (‖f‖ + ‖g‖)`
and strict inequality `|‖f‖ - ‖g‖| < ‖f‖ + ‖g‖ - 4 * |‖f + g‖ - ‖f - g‖|`. -/
theorem exists_witness_continuousMap_two :
    CompleteSpace C(ℤ_[2], ℚ_[2]) ∧
    IsUltrametricDist C(ℤ_[2], ℚ_[2]) ∧
    ¬ Module.Finite ℚ_[2] C(ℤ_[2], ℚ_[2]) ∧
    ∃ f g : C(ℤ_[2], ℚ_[2]),
      LinearIndependent ℚ_[2] ![f, g] ∧
      f 0 ≠ f 1 ∧ g 0 ≠ g 1 ∧
      ‖f‖ = 1 ∧ ‖g‖ = 1 ∧ ‖f - g‖ = 1 / 2 ∧ ‖f + g‖ = 1 / 2 ∧
      |‖f‖ - ‖g‖| = 4 * max ‖f - g‖ ‖f + g‖ - (‖f‖ + ‖g‖) ∧
      4 * max ‖f - g‖ ‖f + g‖ - (‖f‖ + ‖g‖) < 4 * max ‖f‖ ‖g‖ - (‖f‖ + ‖g‖) ∧
      |‖f‖ - ‖g‖| < ‖f‖ + ‖g‖ - 4 * |‖f + g‖ - ‖f - g‖| := by
  refine ⟨inferInstance, inferInstance, padic_not_finite_continuousMap 2, ?_⟩
  let f : C(ℤ_[2], ℚ_[2]) := coeContinuousMap 2
  let g : C(ℤ_[2], ℚ_[2]) := coeContinuousMap 2 + ContinuousMap.const ℤ_[2] (2 : ℚ_[2])
  have hli : LinearIndependent ℚ_[2] ![f, g] := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    rw [Fin.sum_univ_two] at hc
    have hz0 := DFunLike.congr_fun hc 0
    have hz1 := DFunLike.congr_fun hc 1
    simp only [f, g, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.zero_apply,
      ContinuousMap.const_apply, Matrix.cons_val_zero, Matrix.cons_val_one, coeContinuousMap_apply,
      PadicInt.coe_zero, PadicInt.coe_one, smul_eq_mul, mul_zero, zero_add, mul_one]
      at hz0 hz1
    have h2_ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
    have hc1 : c 1 = 0 := (mul_eq_zero.mp hz0).resolve_right h2_ne
    have hc0 : c 0 = 0 := by simpa [hc1] using hz1
    exact Fin.forall_fin_two.mpr ⟨hc0, hc1⟩
  have hf_nc : f 0 ≠ f 1 := by simp [f]
  have hg_nc : g 0 ≠ g 1 := by
    simp only [g, ContinuousMap.add_apply, ContinuousMap.const_apply, coeContinuousMap_apply,
      PadicInt.coe_zero, PadicInt.coe_one, zero_add]
    norm_num
  have hf_norm : ‖f‖ = 1 := norm_coeContinuousMap 2
  have hg_norm : ‖g‖ = 1 := by
    apply le_antisymm
    · rw [ContinuousMap.norm_le _ zero_le_one]
      intro z
      calc ‖g z‖ = ‖(z : ℚ_[2]) + 2‖ := rfl
        _ ≤ max ‖(z : ℚ_[2])‖ ‖(2 : ℚ_[2])‖ := Padic.nonarchimedean _ _
        _ ≤ 1 := max_le z.norm_le_one (by rw [norm_two_padic_two]; norm_num)
    · have h1g : ‖g 1‖ = 1 := by
        have hne : ‖(1 : ℚ_[2])‖ ≠ ‖(2 : ℚ_[2])‖ := by
          rw [norm_one, norm_two_padic_two]
          norm_num
        calc ‖g 1‖ = ‖(1 : ℚ_[2]) + 2‖ := rfl
          _ = max ‖(1 : ℚ_[2])‖ ‖(2 : ℚ_[2])‖ := Padic.add_eq_max_of_ne hne
          _ = 1 := by rw [norm_one, norm_two_padic_two]; norm_num
      exact h1g ▸ g.norm_coe_le_norm 1
  have hsub_eq : f - g = -ContinuousMap.const ℤ_[2] (2 : ℚ_[2]) := by
    ext z
    simp [f, g]
  have hsub_norm : ‖f - g‖ = 1 / 2 := by
    rw [hsub_eq, norm_neg]
    apply le_antisymm
    · rw [ContinuousMap.norm_le _ (by positivity)]
      intro _
      simp [norm_two_padic_two]
    · have h0 := (ContinuousMap.const ℤ_[2] (2 : ℚ_[2])).norm_coe_le_norm 0
      simpa [norm_two_padic_two] using h0
  have hadd_norm : ‖f + g‖ = 1 / 2 := by
    have hadd_eq : f + g = (2 : ℚ_[2]) • (coeContinuousMap 2 + ContinuousMap.const ℤ_[2] 1) := by
      ext z
      simp [f, g]
      ring
    have hone : ‖coeContinuousMap 2 + ContinuousMap.const ℤ_[2] (1 : ℚ_[2])‖ = 1 := by
      apply le_antisymm
      · rw [ContinuousMap.norm_le _ zero_le_one]
        intro z
        exact (Padic.nonarchimedean (z : ℚ_[2]) 1).trans (max_le z.norm_le_one norm_one.le)
      · have h0 := (coeContinuousMap 2 + ContinuousMap.const ℤ_[2] (1 : ℚ_[2])).norm_coe_le_norm 0
        simpa using h0
    rw [hadd_eq, norm_smul, norm_two_padic_two, hone, mul_one]
  refine ⟨f, g, hli, hf_nc, hg_nc, hf_norm, hg_norm, hsub_norm, hadd_norm, ?_, ?_, ?_⟩
  · rw [hf_norm, hg_norm, hsub_norm, hadd_norm]
    norm_num
  · rw [hf_norm, hg_norm, hsub_norm, hadd_norm]
    norm_num
  · rw [hf_norm, hg_norm, hsub_norm, hadd_norm]
    norm_num

/-- In the complete infinite-dimensional non-Archimedean Banach space `C(ℤ_[3], ℚ_[3])`, there
exist linearly independent non-constant functions `f, g` with `‖f‖ = 1`, `‖g‖ = 1 / 3`,
`‖f - g‖ = 1`, and `‖f + g‖ = 1` realizing the 3-adic Tarski-Maligranda collapsed equality
`|‖f‖ - ‖g‖| = 2 * max ‖f - g‖ ‖f + g‖ - (‖f‖ + ‖g‖)` and strict inequality in the lower bound
`|‖f‖ - ‖g‖| < ‖f‖ + ‖g‖ - 2 * |‖f + g‖ - ‖f - g‖|` with nonzero norm difference. -/
theorem exists_witness_continuousMap_three :
    CompleteSpace C(ℤ_[3], ℚ_[3]) ∧
    IsUltrametricDist C(ℤ_[3], ℚ_[3]) ∧
    ¬ Module.Finite ℚ_[3] C(ℤ_[3], ℚ_[3]) ∧
    ∃ f g : C(ℤ_[3], ℚ_[3]),
      LinearIndependent ℚ_[3] ![f, g] ∧
      f 0 ≠ f 1 ∧ g 0 ≠ g 1 ∧
      ‖f‖ = 1 ∧ ‖g‖ = 1 / 3 ∧ ‖f - g‖ = 1 ∧ ‖f + g‖ = 1 ∧
      |‖f‖ - ‖g‖| = 2 * max ‖f - g‖ ‖f + g‖ - (‖f‖ + ‖g‖) ∧
      |‖f‖ - ‖g‖| < ‖f‖ + ‖g‖ - 2 * |‖f + g‖ - ‖f - g‖| := by
  refine ⟨inferInstance, inferInstance, padic_not_finite_continuousMap 3, ?_⟩
  let f : C(ℤ_[3], ℚ_[3]) := coeContinuousMap 3
  let g : C(ℤ_[3], ℚ_[3]) := (3 : ℚ_[3]) • (coeContinuousMap 3) ^ 2
  have hli : LinearIndependent ℚ_[3] ![f, g] := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    rw [Fin.sum_univ_two] at hc
    have hz1 := DFunLike.congr_fun hc 1
    have hz2 := DFunLike.congr_fun hc (-1)
    simp only [f, g, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.pow_apply,
      ContinuousMap.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, coeContinuousMap_apply,
      PadicInt.coe_one, PadicInt.coe_neg, smul_eq_mul, one_pow, mul_one, even_two, Even.neg_pow]
      at hz1 hz2
    have hadd : (2 : ℚ_[3]) * ((3 : ℚ_[3]) * c 1) = 0 := by linear_combination hz1 + hz2
    have h2_ne : (2 : ℚ_[3]) ≠ 0 := by norm_num
    have h3_ne : (3 : ℚ_[3]) ≠ 0 := by norm_num
    have hc1 : c 1 = 0 := by
      rcases mul_eq_zero.mp hadd with h2 | h3c
      · exact absurd h2 h2_ne
      · exact (mul_eq_zero.mp h3c).resolve_left h3_ne
    have hc0 : c 0 = 0 := by simpa [hc1] using hz1
    exact Fin.forall_fin_two.mpr ⟨hc0, hc1⟩
  have hf_nc : f 0 ≠ f 1 := by simp [f]
  have hg_nc : g 0 ≠ g 1 := by
    simp only [g, ContinuousMap.smul_apply, ContinuousMap.pow_apply, coeContinuousMap_apply,
      PadicInt.coe_zero, PadicInt.coe_one, ne_eq, smul_eq_mul, one_pow, mul_one]
    norm_num
  have hf_norm : ‖f‖ = 1 := norm_coeContinuousMap 3
  have h3_norm : ‖(3 : ℚ_[3])‖ = 1 / 3 := by
    simpa [one_div] using (Padic.norm_p (p := 3))
  have hg_norm : ‖g‖ = 1 / 3 := by
    rw [norm_smul, h3_norm, norm_sq_coeContinuousMap 3, mul_one]
  have hadd_norm : ‖f + g‖ = 1 := by
    have hle : ‖f + g‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max f g).trans (by rw [hf_norm, hg_norm]; norm_num)
    have hge : 1 ≤ ‖f + g‖ := by
      have h1 : ‖(f + g) 1‖ = 1 := by
        have h1f : ‖f 1‖ = 1 := by simp [f]
        have h1g : ‖g 1‖ = 1 / 3 := by
          simp [g, h3_norm]
        have hne1 : ‖f 1‖ ≠ ‖g 1‖ := by rw [h1f, h1g]; norm_num
        rw [ContinuousMap.add_apply, Padic.add_eq_max_of_ne hne1, h1f, h1g]
        norm_num
      exact h1 ▸ (f + g).norm_coe_le_norm 1
    exact le_antisymm hle hge
  have hsub_norm : ‖f - g‖ = 1 := by
    have hle : ‖f - g‖ ≤ 1 := by
      have hsub := IsUltrametricDist.norm_add_le_max f (-g)
      rw [← sub_eq_add_neg, norm_neg, hf_norm, hg_norm] at hsub
      exact hsub.trans (by norm_num)
    have hge : 1 ≤ ‖f - g‖ := by
      have h1 : ‖(f - g) 1‖ = 1 := by
        have h1f : ‖f 1‖ = 1 := by simp [f]
        have h1g : ‖-(g 1)‖ = 1 / 3 := by
          rw [norm_neg]
          simp [g, h3_norm]
        have hne1 : ‖f 1‖ ≠ ‖-(g 1)‖ := by rw [h1f, h1g]; norm_num
        rw [ContinuousMap.sub_apply, sub_eq_add_neg, Padic.add_eq_max_of_ne hne1, h1f, h1g]
        norm_num
      exact h1 ▸ (f - g).norm_coe_le_norm 1
    exact le_antisymm hle hge
  refine ⟨f, g, hli, hf_nc, hg_nc, hf_norm, hg_norm, hsub_norm, hadd_norm, ?_, ?_⟩
  · exact abs_norm_sub_norm_eq_two_mul_max_of_two_lt (by decide : 2 < 3) f g
  · rw [hf_norm, hg_norm, hsub_norm, hadd_norm]
    norm_num

/-! ### Universal failure of the Archimedean Maligranda inequality in ultrametric spaces -/

/-- Maligranda's Archimedean inequality `|‖x‖ - ‖y‖| ≤ ‖x + y‖ + ‖x - y‖ - (‖x‖ + ‖y‖)` fails in
every nontrivial non-Archimedean normed vector space `X` over any normed field `K` (witnessed on
nonzero vectors by `y = x`, where `‖x + x‖ = ‖(2 : K)‖ * ‖x‖ ≤ ‖x‖ < 2 * ‖x‖`). -/
theorem not_forall_archimedean_maligranda (K X : Type*) [NormedField K] [NormedAddCommGroup X]
    [NormedSpace K X] [IsUltrametricDist X] [Nontrivial X] :
    ¬ ∀ x y : X, x ≠ 0 → y ≠ 0 → |‖x‖ - ‖y‖| ≤ ‖x + y‖ + ‖x - y‖ - (‖x‖ + ‖y‖) := by
  intro h
  have _ : IsUltrametricDist K := isUltrametricDist_of_nontrivial_normedSpace K X
  have h2 : ‖(2 : K)‖ ≤ 1 := isUltrametricDist_norm_two_le_one K
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hxx := h x x hx hx
  have h2x : ‖x + x‖ ≤ ‖x‖ := by
    calc ‖x + x‖ = ‖(2 : K) • x‖ := by rw [two_smul]
      _ = ‖(2 : K)‖ * ‖x‖ := norm_smul (2 : K) x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right h2 hx_pos.le
      _ = ‖x‖ := one_mul ‖x‖
  rw [sub_self, abs_zero, sub_self, norm_zero, add_zero] at hxx
  linarith

/-! ### Characteristic-2 sharpness of the non-Archimedean Tarski-Maligranda theorem -/

private lemma trivialVal_zero : (fun a : ZMod 2 ↦ if a = 0 then (0 : ℝ) else 1) 0 = 0 := by
  simp

private lemma trivialVal_nonneg (a : ZMod 2) :
    0 ≤ (if a = 0 then (0 : ℝ) else 1) := by
  split_ifs <;> positivity

private lemma trivialVal_eq_zero (a : ZMod 2)
    (ha : (if a = 0 then (0 : ℝ) else 1) = 0) : a = 0 := by
  by_contra hne
  simp [hne] at ha

private lemma trivialVal_mul (a b : ZMod 2) :
    (if a * b = 0 then (0 : ℝ) else 1) =
      (if a = 0 then (0 : ℝ) else 1) * (if b = 0 then (0 : ℝ) else 1) := by
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · simp [ha, hb, mul_ne_zero ha hb]

private lemma trivialVal_add (a b : ZMod 2) :
    (if a + b = 0 then (0 : ℝ) else 1) ≤
      max (if a = 0 then (0 : ℝ) else 1) (if b = 0 then (0 : ℝ) else 1) := by
  by_cases ha : a = 0
  · by_cases hb : b = 0 <;> simp [ha, hb]
  · simp [ha]
    split_ifs <;> norm_num

/-- The field `ZMod 2` equipped with the trivial non-Archimedean valuation sending `0` to `0` and
`1` to `1` via `normedField_ofNonarchimedeanValuation`. -/
@[instance_reducible]
noncomputable def trivialNonarchimedeanNormedFieldTwo : NormedField (ZMod 2) :=
  normedField_ofNonarchimedeanValuation
    (fun a : ZMod 2 ↦ if a = 0 then 0 else 1)
    trivialVal_zero trivialVal_nonneg trivialVal_eq_zero trivialVal_mul trivialVal_add

/-- Evaluation of the norm induced by `trivialNonarchimedeanNormedFieldTwo`. -/
theorem trivialNonarchimedeanNormedFieldTwo_norm_def (a : ZMod 2) :
    @norm (ZMod 2) trivialNonarchimedeanNormedFieldTwo.toNorm a =
      if a = 0 then 0 else 1 :=
  normedField_ofNonarchimedeanValuation_norm_def
    (fun b : ZMod 2 ↦ if b = 0 then 0 else 1)
    trivialVal_zero trivialVal_nonneg trivialVal_eq_zero trivialVal_mul trivialVal_add a

/-- The trivial non-Archimedean valuation on `ZMod 2` induces an ultrametric distance. -/
theorem isUltrametricDist_trivialNonarchimedeanNormedFieldTwo :
    @IsUltrametricDist (ZMod 2) trivialNonarchimedeanNormedFieldTwo.toDist :=
  isUltrametricDist_ofNonarchimedeanValuation
    (fun a : ZMod 2 ↦ if a = 0 then 0 else 1)
    trivialVal_zero trivialVal_nonneg trivialVal_eq_zero trivialVal_mul trivialVal_add

/-- Over `ZMod 2` equipped with its trivial non-Archimedean valuation, `ringChar (ZMod 2) = 2`,
`(2 : ZMod 2) = 0`, the valuation of `2` vanishes, and no real constant `C` satisfies the upper
non-Archimedean Tarski-Maligranda inequality for all `x, y : ZMod 2`, showing that the
`ringChar K ≠ 2` hypothesis cannot be omitted. -/
theorem ringChar_two_and_norm_two_eq_zero :
    let nf := trivialNonarchimedeanNormedFieldTwo
    ringChar (ZMod 2) = 2 ∧
    (2 : ZMod 2) = 0 ∧
    @norm (ZMod 2) nf.toNorm (2 : ZMod 2) = 0 ∧
    ∀ C : ℝ, ∃ x y : ZMod 2,
      C * max (@norm (ZMod 2) nf.toNorm (x - y)) (@norm (ZMod 2) nf.toNorm (x + y)) -
        (@norm (ZMod 2) nf.toNorm x + @norm (ZMod 2) nf.toNorm y) <
        |@norm (ZMod 2) nf.toNorm x - @norm (ZMod 2) nf.toNorm y| := by
  let nf := trivialNonarchimedeanNormedFieldTwo
  have hchar : ringChar (ZMod 2) = 2 := ZMod.ringChar_zmod_n 2
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hnorm2 : @norm (ZMod 2) nf.toNorm (2 : ZMod 2) = 0 := by
    rw [trivialNonarchimedeanNormedFieldTwo_norm_def, ite_eq_left h2]
  refine ⟨hchar, h2, hnorm2, fun C ↦ ⟨1, 1, ?_⟩⟩
  have hnorm0 : @norm (ZMod 2) nf.toNorm (0 : ZMod 2) = 0 := by
    rw [trivialNonarchimedeanNormedFieldTwo_norm_def, ite_eq_left rfl]
  have hnorm1 : @norm (ZMod 2) nf.toNorm (1 : ZMod 2) = 1 := by
    rw [trivialNonarchimedeanNormedFieldTwo_norm_def, ite_eq_right one_ne_zero]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h1sub1 : (1 : ZMod 2) - 1 = 0 := sub_self 1
  rw [h1sub1, h11, hnorm0, hnorm1, max_self, mul_zero]
  norm_num

end Papers.arxiv_2603_01446

end
