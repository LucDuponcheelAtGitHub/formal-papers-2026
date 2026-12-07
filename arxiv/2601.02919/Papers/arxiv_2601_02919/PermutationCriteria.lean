module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajesh P. Singh, Dinesh Kumar, Jitendra
   Prakash, "Inverses of six classes of permutation polynomials of the form
   $x+γ\mathrm{Tr}_q^{q^2}(h(x))$ over finite fields of even characteristic", arXiv:2601.02919,
   https://arxiv.org/abs/2601.02919. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.PermutationPolynomial
public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Trace.Defs
public import Papers.arxiv_2601_02919.LinearizedBasis

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.Norm.Defs
import Mathlib.Tactic.LinearCombination
import TauCeti.FieldTheory.Finite.Four

/-!
# Permutation Polynomial Criteria for the Six Classes in `arxiv-2601.02919`

This module proves, under standard Lean axioms, all six necessary and sufficient permutation
polynomial criteria in Section 1 of Singh, Kumar, and Prakash (`arXiv:2601.02919v2`), over a
quadratic extension $L / K$ of finite fields with $|K| = q = 2^m$ and $\dim_K L = 2$:

1. **Trace-fiber reduction criterion**: `bijective_add_mul_algebraMap_trace_iff` reduces the
   bijectivity of $x \mapsto x + \gamma P(\mathrm{Tr}_q^{q^2}(x))$ on $L$ to
   $k \mapsto k + \mathrm{Tr}_q^{q^2}(\gamma) P(k)$ on $K$.
2. **First four criteria**: `isPermutation_permF1_iff`, `isPermutation_permF2_iff`,
   `isPermutation_permF3_iff` (`_of_even`, `_of_odd`), and `isPermutation_permF4_iff`
   (`_of_even`, `_of_odd`).
3. **Fifth and sixth criteria (`permF6`, `permF5`)**: `eval_permF6_add_one`,
   `isPermutation_permF6_iff_permF5`, $m = 1$ identity collapse (`eval_permF6_two_pow_one`,
   `eval_permF5_two_pow_one`, `isPermutation_permF6_two_pow_one`,
   `isPermutation_permF5_two_pow_one`), and odd-degree criteria
   `isPermutation_permF6_iff_of_odd_of_one_lt`, `isPermutation_permF6_iff_of_odd`,
   `isPermutation_permF5_iff_of_odd_of_one_lt`, and `isPermutation_permF5_iff_of_odd`.

## Main declarations

* `Papers.arxiv_2601_02919.bijective_add_mul_algebraMap_trace_iff`
* `Papers.arxiv_2601_02919.isPermutation_permF1_iff`, `isPermutation_permF2_iff`
* `Papers.arxiv_2601_02919.isPermutation_permF3_iff`, `isPermutation_permF4_iff`
* `Papers.arxiv_2601_02919.isPermutation_permF6_iff_of_odd_of_one_lt`
* `Papers.arxiv_2601_02919.isPermutation_permF5_iff_of_odd_of_one_lt`

## Source correspondence

* `inverse.tex` (`arXiv:2601.02919v2`):
  * First four criteria (`inverse.tex:80-118`): `isPermutation_permF1_iff`..`permF4_iff`.
  * Fifth and sixth criteria (`inverse.tex:120-127`): `isPermutation_permF6_iff_of_odd_of_one_lt`,
    `isPermutation_permF6_iff_of_odd`, `isPermutation_permF5_iff_of_odd_of_one_lt`,
    `isPermutation_permF5_iff_of_odd`.

## Formalization Notes

* `inverse.tex:120-127`: for $m = 1$ ($q = 2$, $L \cong \mathbb{F}_4$), every $x \in L$ satisfies
  $x^4 = x$, so $x + x^{q+2} = 0$ and $\mathrm{Tr}_2^4(x^2 + x^4) = 0$, making `permF6` and
  `permF5` induce the identity map on $L$ for all $\gamma \in L$ (including $\gamma = 1$). The
  exclusion $\gamma \neq 1$ holds for odd $m > 1$; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_02919

open Polynomial

/-! ### 1. Trace-Fiber Reduction Criterion and Frobenius Squaring on `K` -/

section TraceFiberReduction

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem bijective_iff_injective_self {α : Type*} [Finite α] {f : α → α} :
    Function.Bijective f ↔ Function.Injective f :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, Finite.injective_iff_surjective.mp h⟩⟩

private theorem bijective_of_shift_eq {R : Type*} [Ring R] [CharP R 2] {f g : R → R} {a c : R}
    (h : ∀ x : R, f (x + a) = g x + c) : Function.Bijective f ↔ Function.Bijective g := by
  let sa : R ≃ R := ⟨fun x ↦ x + a, fun x ↦ x + a,
    fun x ↦ by dsimp; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero],
    fun x ↦ by dsimp; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩
  let sc : R ≃ R := ⟨fun x ↦ x + c, fun x ↦ x + c,
    fun x ↦ by dsimp; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero],
    fun x ↦ by dsimp; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩
  rw [← sa.bijective.of_comp_iff f, show f ∘ sa = sc ∘ g from funext h,
    sc.bijective.of_comp_iff' g]

private theorem sq_injective_of_natCard_eq_two_pow {m : ℕ} (hK : Nat.card K = 2 ^ m) :
    Function.Injective (fun u : K ↦ u ^ 2) := by
  have _ : CharP K 2 := charP_two_of_natCard_eq_two_pow hK
  intro u v huv; dsimp only at huv
  have h0 : (u + v) * (u + v) = 0 := by rw [← sq, add_pow_char, huv, CharTwo.add_self_eq_zero]
  exact CharTwo.add_eq_zero.mp (mul_self_eq_zero.mp h0)

private theorem sq_surjective_of_natCard_eq_two_pow {m : ℕ} (hK : Nat.card K = 2 ^ m) :
    Function.Surjective (fun u : K ↦ u ^ 2) := by
  have _ : Finite K := finite_of_natCard_eq_two_pow hK
  exact Finite.surjective_of_injective (sq_injective_of_natCard_eq_two_pow hK)

private theorem trace_add_mul_algebraMap (γ x : L) (c : K) :
    Algebra.trace K L (x + γ * algebraMap K L c) =
      Algebra.trace K L x + Algebra.trace K L γ * c := by
  rw [show γ * algebraMap K L c = c • γ by rw [Algebra.smul_def, mul_comm],
    map_add, map_smul, smul_eq_mul, mul_comm]

/-- Trace-fiber bijectivity criterion over a characteristic-2 quadratic extension `L / K`:
for any map `P : K → K` and `γ : L`, `x ↦ x + γ * algebraMap K L (P (trace x))` is bijective on
`L` if and only if `k ↦ k + trace γ * P k` is bijective on `K`. -/
theorem bijective_add_mul_algebraMap_trace_iff {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (γ : L) (P : K → K) :
    Function.Bijective (fun x : L ↦ x + γ * algebraMap K L (P (Algebra.trace K L x))) ↔
      Function.Bijective (fun k : K ↦ k + Algebra.trace K L γ * P k) := by
  have _ : Finite K := finite_of_natCard_eq_two_pow hK
  have _ : Finite L := finite_of_finrank_eq_two hK hfin
  have _ : CharP K 2 := charP_two_of_natCard_eq_two_pow hK
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  rw [bijective_iff_injective_self, bijective_iff_injective_self]
  set F : L → L := fun x ↦ x + γ * algebraMap K L (P (Algebra.trace K L x))
  set barF : K → K := fun k ↦ k + Algebra.trace K L γ * P k
  refine ⟨fun hinjF k₁ k₂ hk ↦ ?_, fun hinjBar x₁ x₂ hFx ↦ ?_⟩
  · obtain ⟨x, hx⟩ := FiniteField.trace_surjective (K := K) (L := L) k₁
    have hdiff : Algebra.trace K L γ * (P k₁ + P k₂) = k₁ + k₂ := by
      apply CharTwo.add_eq_zero.mp
      rw [show Algebra.trace K L γ * (P k₁ + P k₂) + (k₁ + k₂) = barF k₁ + barF k₂ by
        dsimp [barF]; ring, hk, CharTwo.add_self_eq_zero]
    let y : L := x + γ * algebraMap K L (P k₁ + P k₂)
    have hy_tr : Algebra.trace K L y = k₂ := by
      dsimp [y]
      rw [trace_add_mul_algebraMap, hx, hdiff, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    have hFy : F y = F x := by
      dsimp [F, y]
      rw [hy_tr, hx, map_add, mul_add, add_assoc, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [← hx, ← hy_tr, hinjF hFy]
  · have htr : Algebra.trace K L x₁ = Algebra.trace K L x₂ :=
      hinjBar ((trace_add_mul_algebraMap γ x₁ _).symm.trans
        ((congrArg (Algebra.trace K L) hFx).trans (trace_add_mul_algebraMap γ x₂ _)))
    dsimp [F] at hFx; rw [htr] at hFx; exact add_right_cancel hFx

end TraceFiberReduction

/-! ### 2. Permutation Criteria for the First Four Families (`permF1` to `permF4`) -/

section FirstFourFamilies

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem bijective_add_mul_cube_iff {m : ℕ} (hK : Nat.card K = 2 ^ m) (c : K) :
    Function.Bijective (fun u : K ↦ u + c * u ^ 3) ↔ c = 0 := by
  have _ : Finite K := finite_of_natCard_eq_two_pow hK
  have _ : CharP K 2 := charP_two_of_natCard_eq_two_pow hK
  rw [bijective_iff_injective_self]
  refine ⟨fun hinj ↦ ?_, fun hc u v huv ↦ by subst hc; simpa using huv⟩
  by_contra hc
  obtain ⟨u, hu2⟩ := sq_surjective_of_natCard_eq_two_pow hK c⁻¹
  dsimp only at hu2
  have hu0 : u ≠ 0 := fun h0 ↦ inv_ne_zero hc (by rw [← hu2, h0, zero_pow two_ne_zero])
  have heval : u + c * u ^ 3 = (0 : K) + c * 0 ^ 3 := by
    rw [show u + c * u ^ 3 = u * (1 + c * u ^ 2) by ring, hu2, mul_inv_cancel₀ hc,
      CharTwo.add_self_eq_zero, mul_zero]; simp
  exact hu0 (hinj heval)

/-- First permutation criterion: `permF1 (2 ^ m) γ` permutes `L` iff
`γ ∈ Set.range (algebraMap K L)`. -/
theorem isPermutation_permF1_iff {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (γ : L) :
    (permF1 (2 ^ m) γ).IsPermutation ↔ γ ∈ Set.range (algebraMap K L) := by
  have hfun : (fun x : L ↦ (permF1 (2 ^ m) γ).eval x) =
      fun x : L ↦ x + γ * algebraMap K L ((Algebra.trace K L x) ^ 3) := funext fun x ↦ by
    rw [eval_permF1, eval_tracePoly_cube_add_pow_add_two hK hfin,
      ← algebraMap_trace_eq_eval_tracePoly hK hfin, map_pow]
  rw [Polynomial.isPermutation_iff, hfun,
    bijective_add_mul_algebraMap_trace_iff hK hfin γ (fun k ↦ k ^ 3),
    bijective_add_mul_cube_iff hK, trace_eq_zero_iff_mem_range hK hfin]

private theorem bijective_add_mul_add_sq_add_cube_iff {m : ℕ} (hK : Nat.card K = 2 ^ m) (c : K) :
    Function.Bijective (fun u : K ↦ u + c * (u + u ^ 2 + u ^ 3)) ↔ c = 0 := by
  have _ : CharP K 2 := charP_two_of_natCard_eq_two_pow hK
  have hshift : ∀ v : K, (v + 1) + c * ((v + 1) + (v + 1) ^ 2 + (v + 1) ^ 3) =
      (v + c * v ^ 3) + (1 + c) := fun v ↦ by
    rw [show (v + 1) + (v + 1) ^ 2 + (v + 1) ^ 3 = v ^ 3 + 1 by
      linear_combination (2 * v ^ 2 + 3 * v + 1) * (CharTwo.two_eq_zero : (2 : K) = 0)]; ring
  exact (bijective_of_shift_eq hshift).trans (bijective_add_mul_cube_iff hK c)

/-- Second permutation criterion: `permF2 (2 ^ m) γ` permutes `L` iff
`γ ∈ Set.range (algebraMap K L)`. -/
theorem isPermutation_permF2_iff {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (γ : L) :
    (permF2 (2 ^ m) γ).IsPermutation ↔ γ ∈ Set.range (algebraMap K L) := by
  have hfun : (fun x : L ↦ (permF2 (2 ^ m) γ).eval x) = fun x : L ↦ x + γ * algebraMap K L
      (Algebra.trace K L x + (Algebra.trace K L x) ^ 2 + (Algebra.trace K L x) ^ 3) :=
    funext fun x ↦ by
      rw [eval_permF2, show x + x ^ 2 + x ^ 3 + x ^ (2 ^ m + 2) =
          (x + x ^ 2) + (x ^ 3 + x ^ (2 ^ m + 2)) by ring, eval_tracePoly_add hK,
        eval_tracePoly_add hK, eval_tracePoly_sq hK, eval_tracePoly_cube_add_pow_add_two hK hfin,
        ← algebraMap_trace_eq_eval_tracePoly hK hfin, map_add, map_add, map_pow, map_pow]
  rw [Polynomial.isPermutation_iff, hfun,
    bijective_add_mul_algebraMap_trace_iff hK hfin γ (fun k ↦ k + k ^ 2 + k ^ 3),
    bijective_add_mul_add_sq_add_cube_iff hK, trace_eq_zero_iff_mem_range hK hfin]

private theorem bijective_add_mul_add_cube_iff {m : ℕ} (hK : Nat.card K = 2 ^ m) (c : K) :
    Function.Bijective (fun u : K ↦ u + c * (u + u ^ 3)) ↔ c = 0 ∨ (c = 1 ∧ Odd m) := by
  have _ : Finite K := finite_of_natCard_eq_two_pow hK
  have _ : CharP K 2 := charP_two_of_natCard_eq_two_pow hK
  rcases eq_or_ne c 0 with rfl | hc0
  · simp only [zero_mul, add_zero, true_or, iff_true]; exact Function.bijective_id
  rcases eq_or_ne c 1 with rfl | hc1
  · have hfun : (fun u : K ↦ u + (1 : K) * (u + u ^ 3)) = fun u : K ↦ (X ^ 3 : K[X]).eval u :=
      funext fun u ↦ by rw [one_mul, ← add_assoc, CharTwo.add_self_eq_zero, zero_add,
        eval_pow, eval_X]
    rw [hfun, ← Polynomial.isPermutation_iff, isPermutation_X_cube_iff_odd hK]; simp [one_ne_zero]
  · simp only [hc0, hc1, false_and, or_false, iff_false, bijective_iff_injective_self]
    intro hinj
    have h1c : 1 + c ≠ 0 := fun h0 ↦ hc1 (CharTwo.add_eq_zero.mp h0).symm
    have hprod : (1 + c) * c⁻¹ ≠ 0 := mul_ne_zero h1c (inv_ne_zero hc0)
    obtain ⟨u, hu2⟩ := sq_surjective_of_natCard_eq_two_pow hK ((1 + c) * c⁻¹)
    dsimp only at hu2
    have hu0 : u ≠ 0 := fun h0 ↦ hprod (by rw [← hu2, h0, zero_pow two_ne_zero])
    have heval : u + c * (u + u ^ 3) = (0 : K) + c * (0 + 0 ^ 3) := by
      have hcu2 : c * u ^ 2 = 1 + c := by rw [hu2, mul_left_comm, mul_inv_cancel₀ hc0, mul_one]
      rw [show u + c * (u + u ^ 3) = u * ((1 + c) + c * u ^ 2) by ring,
        hcu2, CharTwo.add_self_eq_zero, mul_zero]; simp
    exact hu0 (hinj heval)

private theorem trace_cond_iff_even_or_odd {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (γ : L) :
    (Algebra.trace K L γ = 0 ∨ (Algebra.trace K L γ = 1 ∧ Odd m)) ↔
      (Even m ∧ γ ∈ Set.range (algebraMap K L)) ∨
        (Odd m ∧ Algebra.trace K L (γ + γ ^ 2) = 0) := by
  rw [trace_eq_zero_iff_mem_range hK hfin, trace_add_sq_eq_zero_iff hK hfin]
  rcases Nat.even_or_odd m with hm | hm
  · simp [hm, Nat.not_odd_iff_even.mpr hm]
  · simp [hm, Nat.not_even_iff_odd.mpr hm]

/-- Third permutation criterion: `permF3 (2 ^ m) γ` permutes `L` iff either `Even m` and
`γ ∈ Set.range (algebraMap K L)`, or `Odd m` and `Algebra.trace K L (γ + γ ^ 2) = 0`. -/
theorem isPermutation_permF3_iff {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (γ : L) :
    (permF3 (2 ^ m) γ).IsPermutation ↔
      (Even m ∧ γ ∈ Set.range (algebraMap K L)) ∨
        (Odd m ∧ Algebra.trace K L (γ + γ ^ 2) = 0) := by
  have hfun : (fun x : L ↦ (permF3 (2 ^ m) γ).eval x) = fun x : L ↦ x + γ * algebraMap K L
      (Algebra.trace K L x + (Algebra.trace K L x) ^ 3) := funext fun x ↦ by
    rw [eval_permF3, show x + x ^ 3 + x ^ (2 ^ m + 2) = x + (x ^ 3 + x ^ (2 ^ m + 2)) by ring,
      eval_tracePoly_add hK, eval_tracePoly_cube_add_pow_add_two hK hfin,
      ← algebraMap_trace_eq_eval_tracePoly hK hfin, map_add, map_pow]
  rw [Polynomial.isPermutation_iff, hfun,
    bijective_add_mul_algebraMap_trace_iff hK hfin γ (fun k ↦ k + k ^ 3),
    bijective_add_mul_add_cube_iff hK, trace_cond_iff_even_or_odd hK hfin]

/-- Even-degree branch of the third permutation criterion. -/
theorem isPermutation_permF3_iff_of_even {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (hm : Even m) (γ : L) :
    (permF3 (2 ^ m) γ).IsPermutation ↔ γ ∈ Set.range (algebraMap K L) := by
  simpa [hm, Nat.not_odd_iff_even.mpr hm] using isPermutation_permF3_iff hK hfin γ

/-- Odd-degree branch of the third permutation criterion. -/
theorem isPermutation_permF3_iff_of_odd {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (hm : Odd m) (γ : L) :
    (permF3 (2 ^ m) γ).IsPermutation ↔ Algebra.trace K L (γ + γ ^ 2) = 0 := by
  simpa [hm, Nat.not_even_iff_odd.mpr hm] using isPermutation_permF3_iff hK hfin γ

private theorem bijective_add_mul_sq_add_cube_iff {m : ℕ} (hK : Nat.card K = 2 ^ m) (c : K) :
    Function.Bijective (fun u : K ↦ u + c * (u ^ 2 + u ^ 3)) ↔ c = 0 ∨ (c = 1 ∧ Odd m) := by
  have _ : CharP K 2 := charP_two_of_natCard_eq_two_pow hK
  have hshift : ∀ v : K, (v + 1) + c * ((v + 1) ^ 2 + (v + 1) ^ 3) =
      (v + c * (v + v ^ 3)) + 1 := fun v ↦ by
    rw [show (v + 1) ^ 2 + (v + 1) ^ 3 = v + v ^ 3 by
      linear_combination (2 * v ^ 2 + 2 * v + 1) * (CharTwo.two_eq_zero : (2 : K) = 0)]; ring
  exact (bijective_of_shift_eq hshift).trans (bijective_add_mul_add_cube_iff hK c)

/-- Fourth permutation criterion: `permF4 (2 ^ m) γ` permutes `L` iff either `Even m` and
`γ ∈ Set.range (algebraMap K L)`, or `Odd m` and `Algebra.trace K L (γ + γ ^ 2) = 0`. -/
theorem isPermutation_permF4_iff {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (γ : L) :
    (permF4 (2 ^ m) γ).IsPermutation ↔
      (Even m ∧ γ ∈ Set.range (algebraMap K L)) ∨
        (Odd m ∧ Algebra.trace K L (γ + γ ^ 2) = 0) := by
  have hfun : (fun x : L ↦ (permF4 (2 ^ m) γ).eval x) = fun x : L ↦ x + γ * algebraMap K L
      ((Algebra.trace K L x) ^ 2 + (Algebra.trace K L x) ^ 3) := funext fun x ↦ by
    rw [eval_permF4, show x ^ 2 + x ^ 3 + x ^ (2 ^ m + 2) =
        x ^ 2 + (x ^ 3 + x ^ (2 ^ m + 2)) by ring, eval_tracePoly_add hK, eval_tracePoly_sq hK,
      eval_tracePoly_cube_add_pow_add_two hK hfin,
      ← algebraMap_trace_eq_eval_tracePoly hK hfin, map_add, map_pow, map_pow]
  rw [Polynomial.isPermutation_iff, hfun,
    bijective_add_mul_algebraMap_trace_iff hK hfin γ (fun k ↦ k ^ 2 + k ^ 3),
    bijective_add_mul_sq_add_cube_iff hK, trace_cond_iff_even_or_odd hK hfin]

/-- Even-degree branch of the fourth permutation criterion. -/
theorem isPermutation_permF4_iff_of_even {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (hm : Even m) (γ : L) :
    (permF4 (2 ^ m) γ).IsPermutation ↔ γ ∈ Set.range (algebraMap K L) := by
  simpa [hm, Nat.not_odd_iff_even.mpr hm] using isPermutation_permF4_iff hK hfin γ

/-- Odd-degree branch of the fourth permutation criterion. -/
theorem isPermutation_permF4_iff_of_odd {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (hm : Odd m) (γ : L) :
    (permF4 (2 ^ m) γ).IsPermutation ↔ Algebra.trace K L (γ + γ ^ 2) = 0 := by
  simpa [hm, Nat.not_even_iff_odd.mpr hm] using isPermutation_permF4_iff hK hfin γ

end FirstFourFamilies

/-! ### 3. Affine-Shift Equivalence and `m = 1` Identity Collapse for `permF6` and `permF5` -/

section AffineShiftAndBoundary

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Affine-shift conjugation relating `permF6` and `permF5`:
`(permF6 (2 ^ m) γ).eval (x + 1) = (permF5 (2 ^ m) γ).eval x + 1`. -/
theorem eval_permF6_add_one {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (γ x : L) :
    (permF6 (2 ^ m) γ).eval (x + 1) = (permF5 (2 ^ m) γ).eval x + 1 := by
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  have h2 : (2 : L) = 0 := CharTwo.two_eq_zero
  have hpow : (x + 1) ^ (2 ^ m + 2) = x ^ (2 ^ m + 2) + x ^ (2 ^ m) + x ^ 2 + 1 := by
    rw [pow_add, add_pow_two_pow hK, one_pow, pow_add x]
    linear_combination (x ^ (2 ^ m) * x + x) * h2
  rw [eval_permF6, show (x + 1) + (x + 1) ^ (2 ^ m + 2) =
      (x ^ 2 + x ^ (2 ^ m + 2)) + (tracePoly L (2 ^ m)).eval x by
    rw [hpow, eval_tracePoly]; linear_combination h2, eval_tracePoly_add hK,
    eval_tracePoly_eval_tracePoly hK hfin, add_zero, eval_permF5]
  ring

/-- `permF6 (2 ^ m) γ` permutes `L` if and only if `permF5 (2 ^ m) γ` permutes `L`. -/
theorem isPermutation_permF6_iff_permF5 {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (γ : L) :
    (permF6 (2 ^ m) γ).IsPermutation ↔ (permF5 (2 ^ m) γ).IsPermutation := by
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  rw [Polynomial.isPermutation_iff, Polynomial.isPermutation_iff]
  exact bijective_of_shift_eq (eval_permF6_add_one hK hfin γ)

/-- When `m = 1` (`|K| = 2`, `|L| = 4`), `permF6 (2 ^ 1) γ` evaluates to `x` for all `γ : L`. -/
theorem eval_permF6_two_pow_one (hK : Nat.card K = 2 ^ 1) (hfin : Module.finrank K L = 2)
    (γ x : L) : (permF6 (2 ^ 1) γ).eval x = x := by
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  have hx4 : x ^ (2 ^ 1 + 2) = x := by simpa using pow_sq_two_pow_eq_self hK hfin x
  rw [eval_permF6, hx4, CharTwo.add_self_eq_zero, eval_tracePoly_two_pow_zero, mul_zero, add_zero]

/-- When `m = 1` (`|K| = 2`, `|L| = 4`), `permF5 (2 ^ 1) γ` evaluates to `x` for all `γ : L`. -/
theorem eval_permF5_two_pow_one (hK : Nat.card K = 2 ^ 1) (hfin : Module.finrank K L = 2)
    (γ x : L) : (permF5 (2 ^ 1) γ).eval x = x := by
  have h6 := eval_permF6_add_one hK hfin γ x
  rw [eval_permF6_two_pow_one hK hfin γ (x + 1)] at h6
  exact add_right_cancel h6.symm

/-- When `m = 1` (`|K| = 2`, `|L| = 4`), `permF6 (2 ^ 1) γ` permutes `L` for every `γ : L`. -/
theorem isPermutation_permF6_two_pow_one (hK : Nat.card K = 2 ^ 1)
    (hfin : Module.finrank K L = 2) (γ : L) : (permF6 (2 ^ 1) γ).IsPermutation := by
  rw [Polynomial.isPermutation_iff, funext (eval_permF6_two_pow_one hK hfin γ)]
  exact Function.bijective_id

/-- When `m = 1` (`|K| = 2`, `|L| = 4`), `permF5 (2 ^ 1) γ` permutes `L` for every `γ : L`. -/
theorem isPermutation_permF5_two_pow_one (hK : Nat.card K = 2 ^ 1)
    (hfin : Module.finrank K L = 2) (γ : L) : (permF5 (2 ^ 1) γ).IsPermutation :=
  (isPermutation_permF6_iff_permF5 hK hfin γ).mp (isPermutation_permF6_two_pow_one hK hfin γ)

end AffineShiftAndBoundary

/-! ### 4. Odd-Degree Criteria for the Fifth and Sixth Families (`permF6` and `permF5`) -/

section OddDegreeFifthSixth

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private noncomputable def omegaCoordEquiv {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (hm : Odd m) {ω : L} (hω : ω ^ 2 + ω + 1 = 0) :
    K × K ≃ L := by
  have hωtr := (pow_two_pow_of_sq_add_self_add_one hK hm hω).2
  let ofC : K × K → L := fun p ↦ algebraMap K L p.1 + algebraMap K L p.2 * ω
  let toC : L → K × K := fun x ↦ (Algebra.trace K L ((1 + ω) * x), Algebra.trace K L x)
  have hright : ∀ x : L, ofC (toC x) = x := fun x ↦ by
    dsimp [ofC, toC]
    rw [algebraMap_trace_eq_eval_tracePoly hK hfin, algebraMap_trace_eq_eval_tracePoly hK hfin,
      mul_comm _ ω, eval_tracePoly_one_add_mul_add_mul hK hωtr x]
  have hinj : Function.Injective ofC := fun p q hpq ↦ by
    dsimp [ofC] at hpq; rw [mul_comm _ ω, mul_comm (algebraMap K L q.2) ω] at hpq
    obtain ⟨h1, h2⟩ := eq_of_add_mul_eq_add_mul hK hωtr (algebraMap_pow_two_pow hK p.1)
      (algebraMap_pow_two_pow hK p.2) (algebraMap_pow_two_pow hK q.1)
      (algebraMap_pow_two_pow hK q.2) hpq
    exact Prod.ext ((algebraMap K L).injective h1) ((algebraMap K L).injective h2)
  exact ⟨ofC, toC, fun p ↦ hinj (hright (ofC p)), hright⟩

private theorem omegaCoordEquiv_apply {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (hm : Odd m) {ω : L} (hω : ω ^ 2 + ω + 1 = 0) (p : K × K) :
    omegaCoordEquiv hK hfin hm hω p = algebraMap K L p.1 + algebraMap K L p.2 * ω := rfl

private theorem pow_two_pow_add_one_omegaCoord {m : ℕ} (hK : Nat.card K = 2 ^ m) (hm : Odd m)
    {ω : L} (hω : ω ^ 2 + ω + 1 = 0) (a b : K) :
    (algebraMap K L a + algebraMap K L b * ω) ^ (2 ^ m + 1) =
      algebraMap K L (a ^ 2 + a * b + b ^ 2) := by
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  have hωq : ω ^ (2 ^ m) = ω + 1 := (pow_two_pow_of_sq_add_self_add_one hK hm hω).1
  set A := algebraMap K L a; set B := algebraMap K L b
  have hpow : (A + B * ω) ^ (2 ^ m) = A + B * (ω + 1) := by
    rw [add_pow_two_pow hK, mul_pow, algebraMap_pow_two_pow hK a,
      algebraMap_pow_two_pow hK b, hωq]
  rw [pow_add, pow_one, hpow, map_add, map_add, map_pow, map_mul, map_pow]
  linear_combination B ^ 2 * hω + (A * B * ω - B ^ 2) * (CharTwo.two_eq_zero : (2 : L) = 0)

private theorem norm_omegaCoord {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (hm : Odd m) {ω : L} (hω : ω ^ 2 + ω + 1 = 0) (a b : K) :
    Algebra.norm K (algebraMap K L a + algebraMap K L b * ω) = a ^ 2 + a * b + b ^ 2 := by
  have _ : Finite K := finite_of_natCard_eq_two_pow hK
  have _ : Finite L := finite_of_finrank_eq_two hK hfin
  apply (algebraMap K L).injective
  rw [FiniteField.algebraMap_norm_eq_prod_pow, hfin, hK]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, pow_one]
  rw [← pow_succ', pow_two_pow_add_one_omegaCoord hK hm hω a b]

private theorem eval_tracePoly_add_pow_add_two_omegaCoord {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hm : Odd m) {ω : L} (hω : ω ^ 2 + ω + 1 = 0) (a b : K) :
    let x := algebraMap K L a + algebraMap K L b * ω
    (tracePoly L (2 ^ m)).eval (x + x ^ (2 ^ m + 2)) =
      algebraMap K L (b * (1 + a ^ 2 + a * b + b ^ 2)) := by
  dsimp only; set x := algebraMap K L a + algebraMap K L b * ω
  have hωtr := (pow_two_pow_of_sq_add_self_add_one hK hm hω).2
  have hx_pow : x ^ (2 ^ m + 2) = algebraMap K L (a ^ 2 + a * b + b ^ 2) * x := by
    rw [show 2 ^ m + 2 = (2 ^ m + 1) + 1 by omega, pow_add, pow_one,
      pow_two_pow_add_one_omegaCoord hK hm hω a b]
  have hx_sum : x + x ^ (2 ^ m + 2) = algebraMap K L (1 + a ^ 2 + a * b + b ^ 2) * x := by
    simp only [hx_pow, map_add, map_one]; ring
  have hx_tr : (tracePoly L (2 ^ m)).eval x = algebraMap K L b := by
    dsimp [x]
    rw [eval_tracePoly_add hK, eval_tracePoly_of_pow_eq hK (algebraMap_pow_two_pow hK a),
      eval_tracePoly_mul_of_mem_range hK ⟨b, rfl⟩ ω, hωtr, mul_one, zero_add]
  rw [hx_sum, eval_tracePoly_mul_of_mem_range hK ⟨1 + a ^ 2 + a * b + b ^ 2, rfl⟩ x, hx_tr,
    ← map_mul, mul_comm]

private def permF6CoordMap (γ₀ γ₁ : K) (p : K × K) : K × K :=
  let s := 1 + p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2
  (p.1 + γ₀ * p.2 * s, p.2 * (1 + γ₁ * s))

private theorem eval_permF6_omegaCoord {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (hm : Odd m) {ω : L} (hω : ω ^ 2 + ω + 1 = 0)
    (γ₀ γ₁ : K) (p : K × K) :
    (permF6 (2 ^ m) (omegaCoordEquiv hK hfin hm hω (γ₀, γ₁))).eval
      (omegaCoordEquiv hK hfin hm hω p) =
      omegaCoordEquiv hK hfin hm hω (permF6CoordMap γ₀ γ₁ p) := by
  simp only [omegaCoordEquiv_apply, permF6CoordMap, eval_permF6,
    eval_tracePoly_add_pow_add_two_omegaCoord hK hm hω p.1 p.2, map_add, map_mul, map_one]; ring

private theorem isPermutation_permF6_of_mem_subfieldFour_ne_one {m : ℕ}
    (hK : Nat.card K = 2 ^ m) (hfin : Module.finrank K L = 2) (hm : Odd m) {γ : L}
    (hγ : γ ∈ subfieldFour L hK ∧ γ ≠ 1) : (permF6 (2 ^ m) γ).IsPermutation := by
  have _ : Finite L := finite_of_finrank_eq_two hK hfin
  have _ : CharP K 2 := charP_two_of_natCard_eq_two_pow hK
  have h2K : (2 : K) = 0 := CharTwo.two_eq_zero
  rcases (mem_subfieldFour_and_ne_one_iff hK).mp hγ with rfl | hγ_quad
  · rw [Polynomial.isPermutation_iff_injective]; intro x y hxy; simpa [eval_permF6] using hxy
  · let e := omegaCoordEquiv hK hfin hm hγ_quad
    have hγ_eq : e (0, 1) = γ := by simp [e, omegaCoordEquiv_apply]
    have hcube_inj : Function.Injective (fun u : K ↦ u ^ 3) := by
      simpa using (Polynomial.isPermutation_iff.mp ((isPermutation_X_cube_iff_odd hK).mpr hm)).1
    have hcoord_inj : Function.Injective (permF6CoordMap (0 : K) 1) := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hpq
      have h1 : a₁ = a₂ := by simpa [permF6CoordMap] using congrArg Prod.fst hpq
      subst h1
      have h2 : b₁ * (1 + 1 * (1 + a₁ ^ 2 + a₁ * b₁ + b₁ ^ 2)) =
          b₂ * (1 + 1 * (1 + a₁ ^ 2 + a₁ * b₂ + b₂ ^ 2)) := congrArg Prod.snd hpq
      rw [show b₁ * (1 + 1 * (1 + a₁ ^ 2 + a₁ * b₁ + b₁ ^ 2)) = (b₁ + a₁) ^ 3 + a₁ ^ 3 by
          linear_combination (b₁ - b₁ ^ 2 * a₁ - b₁ * a₁ ^ 2 - a₁ ^ 3) * h2K,
        show b₂ * (1 + 1 * (1 + a₁ ^ 2 + a₁ * b₂ + b₂ ^ 2)) = (b₂ + a₁) ^ 3 + a₁ ^ 3 by
          linear_combination (b₂ - b₂ ^ 2 * a₁ - b₂ * a₁ ^ 2 - a₁ ^ 3) * h2K] at h2
      exact Prod.ext rfl (add_right_cancel (hcube_inj (add_right_cancel h2)))
    rw [Polynomial.isPermutation_iff_injective]; intro x₁ x₂ hx; dsimp only at hx
    apply e.symm.injective; apply hcoord_inj; apply e.injective
    have he₁ := eval_permF6_omegaCoord hK hfin hm hγ_quad 0 1 (e.symm x₁)
    have he₂ := eval_permF6_omegaCoord hK hfin hm hγ_quad 0 1 (e.symm x₂)
    change (permF6 (2 ^ m) (e (0, 1))).eval (e (e.symm x₁)) = e (permF6CoordMap 0 1 (e.symm x₁))
      at he₁
    change (permF6 (2 ^ m) (e (0, 1))).eval (e (e.symm x₂)) = e (permF6CoordMap 0 1 (e.symm x₂))
      at he₂
    rw [hγ_eq, e.apply_symm_apply] at he₁ he₂; rw [← he₁, ← he₂, hx]

private theorem exists_norm_quad_avoiding_bad {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (hm : Odd m) (hm1 : 1 < m)
    {ω : L} (hω : ω ^ 2 + ω + 1 = 0) {A : K} (hA0 : A ≠ 0) :
    ∃ p : K × K, p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = A ∧ p.1 ≠ p.2 ∧ p.1 ≠ 1 ∧ p.2 ≠ 1 := by
  classical
  have _ : Finite K := finite_of_natCard_eq_two_pow hK
  have _ : Finite L := finite_of_finrank_eq_two hK hfin
  have _ : Fintype K := Fintype.ofFinite K
  have _ : CharP K 2 := charP_two_of_natCard_eq_two_pow hK
  let e := omegaCoordEquiv hK hfin hm hω
  let S : Finset (K × K) := Finset.univ.filter fun p ↦ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = A
  have hScard : S.card = 2 ^ m + 1 := by
    have heq_sub : {p : K × K // p ∈ S} ≃ {x : L // Algebra.norm K x = A} :=
      { toFun := fun ⟨p, hp⟩ ↦ ⟨e p, by
          rw [omegaCoordEquiv_apply, norm_omegaCoord hK hfin hm hω]
          exact (Finset.mem_filter.mp hp).2⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨e.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hnx : Algebra.norm K (e (e.symm x)) = A := by rwa [e.apply_symm_apply]
          rwa [omegaCoordEquiv_apply, norm_omegaCoord hK hfin hm hω] at hnx⟩⟩
        left_inv := fun ⟨p, _⟩ ↦ Subtype.ext (e.symm_apply_apply p)
        right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.apply_symm_apply x) }
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr heq_sub,
      FiniteField.natCard_norm_fiber_of_ne_zero (L := L) hA0, natCard_extension_eq_sq hK hfin, hK]
    set q := 2 ^ m
    have hq2 : 2 ≤ q :=
      le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hm1.le)
    have hq1 : 1 ≤ q := by omega
    have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by
      zify [hq1, Nat.one_le_pow 2 q hq1]; ring
    rw [hfac]; exact Nat.mul_div_left (q + 1) (by omega)
  have h9 : 9 ≤ S.card := by
    rw [hScard]; rcases hm with ⟨k, rfl⟩
    exact Nat.succ_le_succ
      (le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega)))
  let S₀ := S.filter fun p ↦ p.1 = p.2
  let S₁ := S.filter fun p ↦ p.1 = 1
  let S₂ := S.filter fun p ↦ p.2 = 1
  have hS₀ : S₀.card ≤ 1 := Finset.card_le_one.mpr fun p hp q hq ↦ by
    obtain ⟨hpS, hp12⟩ := Finset.mem_filter.mp hp; obtain ⟨hqS, hq12⟩ := Finset.mem_filter.mp hq
    have hpA : p.1 ^ 2 = A := by
      have h := (Finset.mem_filter.mp hpS).2
      rwa [← hp12, ← sq, add_assoc, CharTwo.add_self_eq_zero, add_zero] at h
    have hqA : q.1 ^ 2 = A := by
      have h := (Finset.mem_filter.mp hqS).2
      rwa [← hq12, ← sq, add_assoc, CharTwo.add_self_eq_zero, add_zero] at h
    have h1 := sq_injective_of_natCard_eq_two_pow hK (hpA.trans hqA.symm)
    exact Prod.ext h1 (hp12.symm.trans (h1.trans hq12))
  have hS₁ : S₁.card ≤ 2 := by
    rcases S₁.eq_empty_or_nonempty with hEmpty | ⟨p₀, hp₀⟩
    · simp [hEmpty]
    · obtain ⟨hp₀S, hp₀1⟩ := Finset.mem_filter.mp hp₀
      have hp₀A := (Finset.mem_filter.mp hp₀S).2; rw [hp₀1, one_pow, one_mul] at hp₀A
      have hsub : S₁ ⊆ {(1, p₀.2), (1, p₀.2 + 1)} := fun q hq ↦ by
        obtain ⟨hqS, hq1⟩ := Finset.mem_filter.mp hq
        have hqA := (Finset.mem_filter.mp hqS).2; rw [hq1, one_pow, one_mul] at hqA
        have hfac : (q.2 + p₀.2) * (q.2 + p₀.2 + 1) = 0 := by
          rw [show (q.2 + p₀.2) * (q.2 + p₀.2 + 1) =
              (1 + q.2 + q.2 ^ 2) + (1 + p₀.2 + p₀.2 ^ 2) by
            linear_combination (q.2 * p₀.2 - 1) * (CharTwo.two_eq_zero : (2 : K) = 0),
            hqA, hp₀A, CharTwo.add_self_eq_zero]
        rcases mul_eq_zero.mp hfac with h0 | h1
        · simp [show q = (1, p₀.2) from Prod.ext hq1 (CharTwo.add_eq_zero.mp h0)]
        · have hvu : q.2 + p₀.2 = 1 := CharTwo.add_eq_zero.mp h1
          have hq2 : q.2 = p₀.2 + 1 := by
            rw [← add_zero q.2, ← CharTwo.add_self_eq_zero p₀.2, ← add_assoc, hvu, add_comm]
          simp [show q = (1, p₀.2 + 1) from Prod.ext hq1 hq2]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hS₂ : S₂.card ≤ 2 := by
    refine (Finset.card_le_card_of_injOn Prod.swap (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)).trans hS₁
    obtain ⟨hpS, hp2⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hp2⟩
    dsimp [Prod.swap]; linear_combination (Finset.mem_filter.mp hpS).2
  by_contra! hall
  have hsub : S ⊆ S₀ ∪ (S₁ ∪ S₂) := fun p hp ↦ by
    by_cases h12 : p.1 = p.2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h12⟩)
    by_cases h1 : p.1 = 1
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩))
    exact Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hp, hall p (Finset.mem_filter.mp hp).2 h12 h1⟩))
  have hle := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  omega

private theorem not_injective_permF6CoordMap_one {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (hm : Odd m) (hm1 : 1 < m)
    {ω : L} (hω : ω ^ 2 + ω + 1 = 0) {γ₀ : K} (hγ₀0 : γ₀ ≠ 0) (hγ₀1 : γ₀ ≠ 1) :
    ¬ Function.Injective (permF6CoordMap γ₀ 1) := by
  have _ : CharP K 2 := charP_two_of_natCard_eq_two_pow hK
  have h2K : (2 : K) = 0 := CharTwo.two_eq_zero
  intro hinj
  set A : K := γ₀ ^ 2 + γ₀ with hA_def
  have hA0 : A ≠ 0 := by
    rw [show A = γ₀ * (γ₀ + 1) by rw [hA_def]; ring]
    exact mul_ne_zero hγ₀0 fun h0 ↦ hγ₀1 (CharTwo.add_eq_zero.mp h0)
  have hA1 : A + 1 ≠ 0 := by
    intro ht; rw [hA_def] at ht
    have htL : (algebraMap K L γ₀) ^ 2 + algebraMap K L γ₀ + 1 = 0 := by
      simpa using congrArg (algebraMap K L) ht
    have htr0 := eval_tracePoly_of_pow_eq (L := L) hK (algebraMap_pow_two_pow hK γ₀)
    exact zero_ne_one (htr0.symm.trans (pow_two_pow_of_sq_add_self_add_one (L := L) hK hm htL).2)
  obtain ⟨⟨z₁, z₂⟩, hzA, hz12, hz1, hz2⟩ := exists_norm_quad_avoiding_bad hK hfin hm hm1 hω hA0
  dsimp only at hzA hz12 hz1 hz2
  set w₁ : K := z₁ + 1; set w₂ : K := z₂ + 1
  have hw₁0 : w₁ ≠ 0 := fun h0 ↦ hz1 (CharTwo.add_eq_zero.mp h0)
  have hw₂0 : w₂ ≠ 0 := fun h0 ↦ hz2 (CharTwo.add_eq_zero.mp h0)
  have hw_id : w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2 + w₁ + w₂ = A + 1 := by
    dsimp [w₁, w₂]; linear_combination hzA + (2 * z₁ + 2 * z₂ + 2) * h2K
  set u₁ : K := (A + 1) * w₁⁻¹; set u₂ : K := (A + 1) * w₂⁻¹
  have hu12 : u₁ ≠ u₂ := fun hu ↦
    hz12 (add_right_cancel (inv_injective (mul_left_cancel₀ hA1 hu)))
  have hw1 : u₁ * w₁ = A + 1 := by dsimp [u₁]; rw [mul_assoc, inv_mul_cancel₀ hw₁0, mul_one]
  have hw2 : u₂ * w₂ = A + 1 := by dsimp [u₂]; rw [mul_assoc, inv_mul_cancel₀ hw₂0, mul_one]
  have hu_rel :
      (A + 1) * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2) + u₁ * u₂ ^ 2 + u₁ ^ 2 * u₂ = u₁ ^ 2 * u₂ ^ 2 := by
    apply mul_left_cancel₀ hA1
    calc
      (A + 1) * ((A + 1) * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2) + u₁ * u₂ ^ 2 + u₁ ^ 2 * u₂)
        = (u₂ * w₂) ^ 2 * u₁ ^ 2 + (u₁ * w₁) * (u₂ * w₂) * u₁ * u₂ + (u₁ * w₁) ^ 2 * u₂ ^ 2 +
            (u₁ * w₁) * u₁ * u₂ ^ 2 + (u₂ * w₂) * u₁ ^ 2 * u₂ := by rw [hw1, hw2]; ring
      _ = u₁ ^ 2 * u₂ ^ 2 * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2 + w₁ + w₂) := by ring
      _ = (A + 1) * (u₁ ^ 2 * u₂ ^ 2) := by rw [hw_id]; ring
  set t₁ : K := u₁ + γ₀; set t₂ : K := u₂ + γ₀
  have hs_eq : (t₁ ^ 2 + t₁ + 1) * u₂ ^ 3 = (t₂ ^ 2 + t₂ + 1) * u₁ ^ 3 := by
    have ht1 : t₁ ^ 2 + t₁ + 1 = u₁ ^ 2 + u₁ + A + 1 := by
      dsimp [t₁]; linear_combination -hA_def + u₁ * γ₀ * h2K
    have ht2 : t₂ ^ 2 + t₂ + 1 = u₂ ^ 2 + u₂ + A + 1 := by
      dsimp [t₂]; linear_combination -hA_def + u₂ * γ₀ * h2K
    rw [ht1, ht2]
    linear_combination (u₂ - u₁) * hu_rel + (u₁ ^ 2 * u₂ ^ 3 - u₁ ^ 3 * u₂ ^ 2) * h2K
  have hcol : permF6CoordMap γ₀ 1 (t₁ * u₂, u₂) = permF6CoordMap γ₀ 1 (t₂ * u₁, u₁) := by
    have hform : ∀ t b : K, permF6CoordMap γ₀ 1 (t * b, b) =
        ((t + γ₀) * b + γ₀ * ((t ^ 2 + t + 1) * b ^ 3), (t ^ 2 + t + 1) * b ^ 3) := fun t b ↦
      Prod.ext (by simp only [permF6CoordMap]; ring)
        (by simp only [permF6CoordMap]; linear_combination b * h2K)
    have hprod : (t₁ + γ₀) * u₂ = (t₂ + γ₀) * u₁ := by
      dsimp [t₁, t₂]
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero,
        add_assoc, CharTwo.add_self_eq_zero, add_zero, mul_comm]
    rw [hform t₁ u₂, hform t₂ u₁, hs_eq, hprod]
  exact hu12 (congrArg Prod.snd (hinj hcol)).symm

/-- Fifth permutation criterion for odd `m > 1`: `permF6 (2 ^ m) γ` permutes `L` if and only if
`γ ∈ subfieldFour L hK ∧ γ ≠ 1`. -/
theorem isPermutation_permF6_iff_of_odd_of_one_lt {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (hm : Odd m) (hm1 : 1 < m) (γ : L) :
    (permF6 (2 ^ m) γ).IsPermutation ↔ γ ∈ subfieldFour L hK ∧ γ ≠ 1 := by
  classical
  refine ⟨fun hperm ↦ ?_, isPermutation_permF6_of_mem_subfieldFour_ne_one hK hfin hm⟩
  have _ : Finite K := finite_of_natCard_eq_two_pow hK
  have _ : Fintype K := Fintype.ofFinite K
  have _ : CharP K 2 := charP_two_of_natCard_eq_two_pow hK
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  obtain ⟨ω, hω4, hω_not⟩ := exists_mem_subfieldFour_notMem_bot hK hfin
  have hω : ω ^ 2 + ω + 1 = 0 := (mem_subfieldFour_and_notMem_bot_iff hK).mp ⟨hω4, hω_not⟩
  let e := omegaCoordEquiv hK hfin hm hω
  set γ₀ := (e.symm γ).1; set γ₁ := (e.symm γ).2
  have hγ_eq : e (γ₀, γ₁) = γ := e.apply_symm_apply γ
  have hinjL := (Polynomial.isPermutation_iff.mp hperm).1
  have hinjC : Function.Injective (permF6CoordMap γ₀ γ₁) := fun p q hpq ↦ by
    apply e.injective; apply hinjL; dsimp only
    have hp := eval_permF6_omegaCoord hK hfin hm hω γ₀ γ₁ p
    have hq := eval_permF6_omegaCoord hK hfin hm hω γ₀ γ₁ q
    change (permF6 (2 ^ m) (e (γ₀, γ₁))).eval (e p) = e (permF6CoordMap γ₀ γ₁ p) at hp
    change (permF6 (2 ^ m) (e (γ₀, γ₁))).eval (e q) = e (permF6CoordMap γ₀ γ₁ q) at hq
    rw [hγ_eq] at hp hq; rw [hp, hq, hpq]
  have hγ₁_cases : γ₁ = 0 ∨ γ₁ = 1 := by
    by_contra! hne; rcases hne with ⟨hγ₁0, hγ₁1⟩
    have h1inv : 1 + γ₁⁻¹ ≠ 0 := fun h0 ↦ hγ₁1 (inv_eq_one.mp (CharTwo.add_eq_zero.mp h0).symm)
    obtain ⟨b, hb2⟩ := sq_surjective_of_natCard_eq_two_pow hK (1 + γ₁⁻¹); dsimp only at hb2
    have hb0 : b ≠ 0 := fun h0 ↦ h1inv (by rw [← hb2, h0, zero_pow two_ne_zero])
    have h1b2 : 1 + b ^ 2 = γ₁⁻¹ := by rw [hb2, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    let c := (permF6CoordMap γ₀ γ₁ (0, b)).1
    have hcol : permF6CoordMap γ₀ γ₁ (0, b) = permF6CoordMap γ₀ γ₁ (c, 0) :=
      Prod.ext (by simp [permF6CoordMap, c]) (by
        simp only [permF6CoordMap, zero_pow two_ne_zero, zero_mul, add_zero, zero_add, mul_zero]
        rw [h1b2, mul_inv_cancel₀ hγ₁0, CharTwo.add_self_eq_zero, mul_zero])
    exact hb0 (congrArg Prod.snd (hinjC hcol))
  rcases hγ₁_cases with hγ₁0 | hγ₁1
  · have hγ₀0 : γ₀ = 0 := by
      by_contra hγ₀_ne
      have hb_ex : ∃ b : K, b ≠ 0 ∧ 1 + γ₀ * b ^ 2 ≠ 0 := by
        rcases ne_or_eq γ₀ 1 with hne1 | hγ₀1
        · exact ⟨1, one_ne_zero, by
            rw [one_pow, mul_one]; exact fun h0 ↦ hne1 (CharTwo.add_eq_zero.mp h0).symm⟩
        · have hcard4 : 4 ≤ Fintype.card K := by
            rw [← Nat.card_eq_fintype_card, hK]
            exact le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hm1)
          have hex : ∃ b : K, b ∉ ({0, 1} : Finset K) := by
            by_contra! hall
            have hle : Fintype.card K ≤ 2 :=
              (Finset.card_le_card (s := Finset.univ) (fun b _ ↦ hall b)).trans Finset.card_le_two
            omega
          obtain ⟨b, hb_not⟩ := hex
          rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hb_not
          refine ⟨b, hb_not.1, fun h0 ↦ ?_⟩
          rw [hγ₀1, one_mul] at h0
          have hb1 : (1 + b) * (1 + b) = 0 := by rwa [← sq, add_pow_char, one_pow]
          exact hb_not.2 (CharTwo.add_eq_zero.mp (mul_self_eq_zero.mp hb1)).symm
      obtain ⟨b, hb0, hb1⟩ := hb_ex
      have hγb : γ₀ * b ≠ 0 := mul_ne_zero hγ₀_ne hb0
      let a : K := (γ₀ * b)⁻¹ * (1 + γ₀ * b ^ 2)
      have ha0 : a ≠ 0 := mul_ne_zero (inv_ne_zero hγb) hb1
      have hγba : γ₀ * b * a = 1 + γ₀ * b ^ 2 := by
        dsimp [a]; rw [← mul_assoc, mul_inv_cancel₀ hγb, one_mul]
      have hcol : permF6CoordMap γ₀ γ₁ (a, b) = permF6CoordMap γ₀ γ₁ (0, b) := by
        rw [hγ₁0]; refine Prod.ext ?_ (by simp [permF6CoordMap])
        simp only [permF6CoordMap]
        rw [show a + γ₀ * b * (1 + a ^ 2 + a * b + b ^ 2) =
            γ₀ * b * (1 + b ^ 2) + a * (1 + γ₀ * b * a + γ₀ * b ^ 2) by ring,
          hγba, ← add_assoc, CharTwo.add_self_eq_zero, zero_add,
          CharTwo.add_self_eq_zero, mul_zero, add_zero]; ring
      exact ha0 (congrArg Prod.fst (hinjC hcol))
    have hγ0 : γ = 0 := by rw [← hγ_eq, hγ₀0, hγ₁0]; simp [e, omegaCoordEquiv_apply]
    rw [hγ0]; exact ⟨(subfieldFour L hK).zero_mem, zero_ne_one⟩
  · have hγ₀_cases : γ₀ = 0 ∨ γ₀ = 1 := by
      by_contra! hne; rw [hγ₁1] at hinjC
      exact not_injective_permF6CoordMap_one hK hfin hm hm1 hω hne.1 hne.2 hinjC
    rw [mem_subfieldFour_and_ne_one_iff hK]; right
    rcases hγ₀_cases with hγ₀0 | hγ₀1
    · have hγ_ω : γ = ω := by rw [← hγ_eq, hγ₀0, hγ₁1]; simp [e, omegaCoordEquiv_apply]
      rwa [hγ_ω]
    · have hγ_ω1 : γ = 1 + ω := by rw [← hγ_eq, hγ₀1, hγ₁1]; simp [e, omegaCoordEquiv_apply]
      rw [hγ_ω1]; linear_combination hω + (ω + 1) * (CharTwo.two_eq_zero : (2 : L) = 0)

/-- Complete odd-degree characterization for `permF6 (2 ^ m) γ` across all odd `m`:
`permF6 (2 ^ m) γ` permutes `L` if and only if `m = 1` or `γ ∈ subfieldFour L hK ∧ γ ≠ 1`. -/
theorem isPermutation_permF6_iff_of_odd {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (hm : Odd m) (γ : L) :
    (permF6 (2 ^ m) γ).IsPermutation ↔ m = 1 ∨ (γ ∈ subfieldFour L hK ∧ γ ≠ 1) := by
  have hm0 : 0 < m := pos_of_natCard_eq_two_pow hK
  rcases eq_or_ne m 1 with rfl | hne1
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ isPermutation_permF6_two_pow_one hK hfin γ⟩
  · simp [hne1, isPermutation_permF6_iff_of_odd_of_one_lt hK hfin hm (by omega) γ]

/-- Sixth permutation criterion for odd `m > 1`: `permF5 (2 ^ m) γ` permutes `L` if and only if
`γ ∈ subfieldFour L hK ∧ γ ≠ 1`. -/
theorem isPermutation_permF5_iff_of_odd_of_one_lt {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (hm : Odd m) (hm1 : 1 < m) (γ : L) :
    (permF5 (2 ^ m) γ).IsPermutation ↔ γ ∈ subfieldFour L hK ∧ γ ≠ 1 := by
  rw [← isPermutation_permF6_iff_permF5 hK hfin γ,
    isPermutation_permF6_iff_of_odd_of_one_lt hK hfin hm hm1 γ]

/-- Complete odd-degree characterization for `permF5 (2 ^ m) γ` across all odd `m`:
`permF5 (2 ^ m) γ` permutes `L` if and only if `m = 1` or `γ ∈ subfieldFour L hK ∧ γ ≠ 1`. -/
theorem isPermutation_permF5_iff_of_odd {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (hm : Odd m) (γ : L) :
    (permF5 (2 ^ m) γ).IsPermutation ↔ m = 1 ∨ (γ ∈ subfieldFour L hK ∧ γ ≠ 1) := by
  rw [← isPermutation_permF6_iff_permF5 hK hfin γ, isPermutation_permF6_iff_of_odd hK hfin hm γ]

end OddDegreeFifthSixth

end Papers.arxiv_2601_02919
