module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Duaa Abdullah, "Analysis of
   the Density of Words under Morphism $\{a,b\}$", arXiv:2601.06150 (v2),
   https://arxiv.org/abs/2601.06150. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.List.Palindrome
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Papers.arxiv_2601_06150.DerivedWordsAndAlgebra

import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Noncommutative Fibonacci Word Invariants and Finite-Word Letter Densities

This module formalizes Section 4.6 of `Main.tex`
(`arXiv:2601.06150v2`, lines 752–893) over the canonical two-letter alphabet `TwoLetter` under
standard Lean axioms:

1. **Noncommutative word algebra $\mathbb{Z}\langle a, b \rangle$ and `fibWordPow`**: canonical
   monoid algebra `WordAlgebra := MonoidAlgebra ℤ (FreeMonoid TwoLetter)` with algebra isomorphism
   to `FreeAlgebra ℤ TwoLetter`, 1-indexed finite Fibonacci words `fibWordAB`, exact evaluation and
   strict injectivity of `fibWordPow` on $k \ge 2$, quantified refutations of the constancy claim
   (Theorem 4.3) and claimed value (Proposition 4.5) together with a standing-hypothesis
   non-vacuity witness at $k = 2$.
2. **Pirillo–Lothaire palindromic near-commutativity and free-group invariant**: for every
   $k \ge 1$, `fibWordAB (k + 1) * fibWordAB k` and `fibWordAB k * fibWordAB (k + 1)` share a
   palindromic prefix of length $F_{k+3} - 2$ and differ only by swapping the final two letters,
   yielding the index-independent signed commutator invariant
   $((F_k F_{k+1})^{-1} (F_{k+1} F_k))^{(-1)^k} = a^{-1} b^{-1} a b$ in `FreeGroup TwoLetter`.
3. **Finite-word letter counts and asymptotic $a$-density**: recurrences, sharp one-step shifted
   closed forms $|F_k|_a = F_k$, $|F_k|_b = F_{k-1}$, $|F_k| = F_{k+1}$, counterexamples to the
   unshifted formulas, and the asymptotic density limit $\lim_{k \to \infty} DF(F_k) = \varphi - 1$.

## Main declarations

* `Papers.arxiv_2601_06150.WordAlgebra`,
  `Papers.arxiv_2601_06150.freeAlgebraEquivWordAlgebra`,
  `Papers.arxiv_2601_06150.fibWordAB`, `Papers.arxiv_2601_06150.fibWordPowLeft`,
  `Papers.arxiv_2601_06150.fibWordPowRight`, `Papers.arxiv_2601_06150.fibWordPow`,
  `Papers.arxiv_2601_06150.paperPowValue`, `Papers.arxiv_2601_06150.fibWordPow_two`,
  `Papers.arxiv_2601_06150.fibWordPow_two_ne_paperValue`,
  `Papers.arxiv_2601_06150.fibWordPow_two_ne_three`,
  `Papers.arxiv_2601_06150.injOn_fibWordPow`,
  `Papers.arxiv_2601_06150.not_exists_const_fibWordPow`,
  `Papers.arxiv_2601_06150.fibWordPow_ne_paperValue`,
  `Papers.arxiv_2601_06150.not_forall_fibWordPow_eq_paperValue`,
  `Papers.arxiv_2601_06150.exists_ge_two_fibWordPow_disproof_witness`.
* `Papers.arxiv_2601_06150.exists_palindrome_fibWordAB_mul_near_comm`,
  `Papers.arxiv_2601_06150.fibWordFG`,
  `Papers.arxiv_2601_06150.fibWordFG_commutator_zpow_eq`,
  `Papers.arxiv_2601_06150.fibWordFG_commutator_zpow_const`.
* `Papers.arxiv_2601_06150.fibWordABDensityA`,
  `Papers.arxiv_2601_06150.count_a_fibWordAB_rec`,
  `Papers.arxiv_2601_06150.count_b_fibWordAB_rec`,
  `Papers.arxiv_2601_06150.count_a_fibWordAB_eq_fib`,
  `Papers.arxiv_2601_06150.count_b_fibWordAB_eq_fib`,
  `Papers.arxiv_2601_06150.length_fibWordAB_eq_fib`,
  `Papers.arxiv_2601_06150.fibWordABDensityA_eq_div_fib`,
  `Papers.arxiv_2601_06150.tendsto_fibWordABDensityA`.

## Source correspondence

Corresponds to Section 4.6 of `Main.tex`
(`arXiv:2601.06150v2`, lines 752–893):
* `\label{Power001Fibonacci}`, `\label{TheoremPOWERfIB}` (Theorem 4.3), `\label{prop:Pow-value}`
  (Proposition 4.5): `WordAlgebra`, `freeAlgebraEquivWordAlgebra`, `fibWordAB`, `fibWordPowLeft`,
  `fibWordPowRight`, `fibWordPow`, `paperPowValue`, `fibWordPow_two`,
  `fibWordPowRight_two_ne_thirteen`, `fibWordPow_two_ne_paperValue`, `fibWordPow_two_ne_three`,
  `support_fibWordPow`, `injOn_fibWordPow`, `not_exists_const_fibWordPow`,
  `fibWordPow_ne_paperValue`, `not_forall_fibWordPow_eq_paperValue`,
  `exists_ge_two_fibWordPow_disproof_witness`, `exists_palindrome_fibWordAB_mul_near_comm`,
  `fibWordFG`, `fibWordFG_commutator_zpow_eq`, `fibWordFG_commutator_zpow_const`.
* `\label{lem:densityFib}` (Lemma 4.4), `\label{TheoremPOWERfIBn1}` (Theorem 4.5):
  `fibWordABDensityA`, `count_a_fibWordAB_rec`, `count_b_fibWordAB_rec`, `count_a_fibWordAB_eq_fib`,
  `count_b_fibWordAB_eq_fib`, `length_fibWordAB_eq_fib`, `fibWordABDensityA_eq_div_fib`,
  `goldenRatio_sub_one_eq_one_div`, `tendsto_fibWordABDensityA`.

## Formalization Notes

Two compiled-source discrepancies in Section 4.6 of `Main.tex`
(`arXiv:2601.06150v2`) are recorded with formal disproofs and sharp results:
1. In `\label{TheoremPOWERfIB}` (`Main.tex:773–779`) and `\label{prop:Pow-value}`
   (`Main.tex:803–808`), $\mathrm{Pow}(F_k) = a F_k F_{k-1}^2 + ab F_k F_{k+1}^2$ in
   $\mathbb{Z}\langle a, b \rangle$ is a sum of two distinct positive monomials whose lengths grow
   strictly with $k$: `fibWordPow` is strictly injective on $k \ge 2$ (`injOn_fibWordPow`), so it
   is never constant (`not_exists_const_fibWordPow`) and never equals the claimed value
   $aabaa + abababaabaaba$ for any $k \ge 2$ (`fibWordPow_ne_paperValue`,
   `not_forall_fibWordPow_eq_paperValue`, witnessed at $k = 2$ by
   `exists_ge_two_fibWordPow_disproof_witness`). We also prove the index-independent signed
   commutator invariant $((F_k F_{k+1})^{-1} (F_{k+1} F_k))^{(-1)^k} = a^{-1} b^{-1} a b$ in
   `FreeGroup TwoLetter` for all $k \ge 1$.
2. In Lemma 4.4 and Theorem 4.5 (`\label{TheoremPOWERfIBn1}`,
   `Main.tex:845–890`), the recurrence and initial values $|F_1|_a = |F_2|_a = 1$, $|F_1|_b = 0$,
   $|F_2|_b = 1$ match $(F_n)_{n \ge 0}$ ($F_0 = 0, F_1 = 1, F_2 = 1, \dots$) with a one-step index
   shift $|F_k|_a = F_k$, $|F_k|_b = F_{k-1}$, and $|F_k| = F_{k+1}$ for $k \ge 1$ (at $k = 2$,
   $|F_2|_b = 1 \ne F_0$ and $|F_2| = 2 \ne F_2$), so $DF(F_k) = F_k / F_{k+1} \to \varphi - 1$.
-/

public section

namespace Papers.arxiv_2601_06150

/-! ### 1. Noncommutative word algebra $\mathbb{Z}\langle a, b \rangle$ and `fibWordPow` -/

/-- Decidable equality on `FreeMonoid TwoLetter` transferred from `List TwoLetter`. -/
instance instDecidableEqFreeMonoidTwoLetter : DecidableEq (FreeMonoid TwoLetter) :=
  fun x y ↦ decidable_of_iff (x.toList = y.toList) FreeMonoid.ext_iff.symm

/-- The ring $\mathbb{Z}\langle a, b \rangle$ of noncommutative integer polynomials over $\{a, b\}$,
modeled canonically as the monoid algebra `MonoidAlgebra ℤ (FreeMonoid TwoLetter)`. -/
abbrev WordAlgebra : Type := MonoidAlgebra ℤ (FreeMonoid TwoLetter)

/-- Canonical `ℤ`-algebra isomorphism between `FreeAlgebra ℤ TwoLetter` and `WordAlgebra`. -/
noncomputable def freeAlgebraEquivWordAlgebra : FreeAlgebra ℤ TwoLetter ≃ₐ[ℤ] WordAlgebra :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid

/-- The 1-indexed sequence of finite Fibonacci words $(F_k)_{k \ge 1}$ in `FreeMonoid TwoLetter`
(with $F_0 = 1$, $F_1 = a$, $F_2 = ab$, and $F_{k+3} = F_{k+2} F_{k+1}$). -/
@[expose] def fibWordAB : ℕ → FreeMonoid TwoLetter
  | 0 => 1
  | 1 => FreeMonoid.of .a
  | 2 => FreeMonoid.of .a * FreeMonoid.of .b
  | k + 3 => fibWordAB (k + 2) * fibWordAB (k + 1)

/-- Recursive unfolding equation for `fibWordAB`. -/
theorem fibWordAB_def (k : ℕ) :
    fibWordAB k = match k with
      | 0 => 1 | 1 => FreeMonoid.of .a | 2 => FreeMonoid.of .a * FreeMonoid.of .b
      | n + 3 => fibWordAB (n + 2) * fibWordAB (n + 1) := by
  rcases k with _ | _ | _ | n <;> rfl

/-- Initial convention `fibWordAB 0 = 1`. -/
@[simp, grind =] theorem fibWordAB_zero : fibWordAB 0 = 1 := rfl

/-- First finite Fibonacci word `fibWordAB 1 = FreeMonoid.of .a`. -/
@[simp, grind =] theorem fibWordAB_one : fibWordAB 1 = FreeMonoid.of .a := rfl

/-- Second finite Fibonacci word `fibWordAB 2 = FreeMonoid.of .a * FreeMonoid.of .b`. -/
@[simp, grind =] theorem fibWordAB_two : fibWordAB 2 = FreeMonoid.of .a * FreeMonoid.of .b := rfl

/-- Concatenation recurrence `fibWordAB (k + 3) = fibWordAB (k + 2) * fibWordAB (k + 1)`. -/
@[simp, grind =] theorem fibWordAB_add_three (k : ℕ) :
    fibWordAB (k + 3) = fibWordAB (k + 2) * fibWordAB (k + 1) := rfl

/-- Shifted concatenation recurrence `fibWordAB (k + 2) = fibWordAB (k + 1) * fibWordAB k` for
$k \ge 1$. -/
theorem fibWordAB_add_two_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    fibWordAB (k + 2) = fibWordAB (k + 1) * fibWordAB k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 1 + j + 2 = j + 3 by omega, show 1 + j + 1 = j + 2 by omega,
    show 1 + j = j + 1 by omega, fibWordAB_add_three]

/-- For every $k \ge 1$, the underlying list of `fibWordAB k` equals `fibLikeWordY (k - 1)`. -/
theorem toList_fibWordAB_eq_fibLikeWordY {k : ℕ} (hk : 1 ≤ k) :
    (fibWordAB k).toList = fibLikeWordY (k - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more m ih0 ih1 =>
    rw [show 1 + (m + 2) = m + 3 by omega, fibWordAB_add_three, FreeMonoid.toList_mul,
      show m + 3 - 1 = m + 2 by omega, fibLikeWordY_add_two,
      show (fibWordAB (m + 2)).toList = fibLikeWordY (m + 1) by
        simpa [show 1 + (m + 1) = m + 2 by omega] using ih1,
      show (fibWordAB (m + 1)).toList = fibLikeWordY m by
        simpa [show 1 + m = m + 1 by omega] using ih0]

/-- Length of `fibWordAB k`: for $k \ge 1$, `(fibWordAB k).toList.length = Nat.fib (k + 1)`. -/
theorem length_fibWordAB_eq_fib {k : ℕ} (hk : 1 ≤ k) :
    (fibWordAB k).toList.length = Nat.fib (k + 1) := by
  rw [toList_fibWordAB_eq_fibLikeWordY hk, length_fibLikeWordY, show k - 1 + 2 = k + 1 by omega]

/-- First constituent word $u_k = a F_k F_{k-1}^2$ of `fibWordPow k`. -/
@[expose] def fibWordPowLeft (k : ℕ) : FreeMonoid TwoLetter :=
  FreeMonoid.of .a * fibWordAB k * fibWordAB (k - 1) ^ 2

/-- Definitional unfolding of `fibWordPowLeft`. -/
theorem fibWordPowLeft_def (k : ℕ) :
    fibWordPowLeft k = FreeMonoid.of .a * fibWordAB k * fibWordAB (k - 1) ^ 2 := rfl

/-- Second constituent word $v_k = ab F_k F_{k+1}^2$ of `fibWordPow k`. -/
@[expose] def fibWordPowRight (k : ℕ) : FreeMonoid TwoLetter :=
  FreeMonoid.of .a * FreeMonoid.of .b * fibWordAB k * fibWordAB (k + 1) ^ 2

/-- Definitional unfolding of `fibWordPowRight`. -/
theorem fibWordPowRight_def (k : ℕ) :
    fibWordPowRight k =
      FreeMonoid.of .a * FreeMonoid.of .b * fibWordAB k * fibWordAB (k + 1) ^ 2 := rfl

/-- Noncommutative polynomial $\mathrm{Pow}(F_k) = a F_k F_{k-1}^2 + ab F_k F_{k+1}^2$ in
`WordAlgebra`. -/
noncomputable def fibWordPow (k : ℕ) : WordAlgebra :=
  MonoidAlgebra.single (FreeMonoid.of .a * fibWordAB k * fibWordAB (k - 1) ^ 2) (1 : ℤ) +
    MonoidAlgebra.single
      (FreeMonoid.of .a * FreeMonoid.of .b * fibWordAB k * fibWordAB (k + 1) ^ 2) (1 : ℤ)

/-- Definitional unfolding of `fibWordPow` in terms of `fibWordPowLeft` and `fibWordPowRight`. -/
theorem fibWordPow_def (k : ℕ) :
    fibWordPow k =
      MonoidAlgebra.single (fibWordPowLeft k) 1 + MonoidAlgebra.single (fibWordPowRight k) 1 := by
  rfl

/-- The claimed constant noncommutative polynomial $aabaa + abababaabaaba$ in `WordAlgebra`. -/
@[expose] noncomputable def paperPowValue : WordAlgebra :=
  MonoidAlgebra.single (FreeMonoid.ofList [.a, .a, .b, .a, .a]) 1 +
    MonoidAlgebra.single
      (FreeMonoid.ofList [.a, .b, .a, .b, .a, .b, .a, .a, .b, .a, .a, .b, .a]) 1

/-- Definitional unfolding of `paperPowValue`. -/
theorem paperPowValue_def :
    paperPowValue =
      MonoidAlgebra.single (FreeMonoid.ofList [.a, .a, .b, .a, .a]) 1 +
        MonoidAlgebra.single
          (FreeMonoid.ofList [.a, .b, .a, .b, .a, .b, .a, .a, .b, .a, .a, .b, .a]) 1 := rfl

/-- Exact evaluation of `fibWordPow 2`: the sum of `aabaa` (length 5) and `abababaaba`
(length 10). -/
theorem fibWordPow_two :
    fibWordPow 2 =
      MonoidAlgebra.single (FreeMonoid.ofList [.a, .a, .b, .a, .a]) 1 +
        MonoidAlgebra.single
          (FreeMonoid.ofList [.a, .b, .a, .b, .a, .b, .a, .a, .b, .a]) 1 := by
  have h1 : fibWordPowLeft 2 = FreeMonoid.ofList [.a, .a, .b, .a, .a] := by
    ext1; simp [fibWordPowLeft, sq]
  have h2 : fibWordPowRight 2 = FreeMonoid.ofList [.a, .b, .a, .b, .a, .b, .a, .a, .b, .a] := by
    ext1; simp [fibWordPowRight, fibWordAB_add_three, sq]
  rw [fibWordPow_def, h1, h2]

/-- The second monomial `abababaaba` of `fibWordPow 2` has length `10` and differs from the
13-letter string `abababaabaaba`. -/
theorem fibWordPowRight_two_ne_thirteen :
    fibWordPowRight 2 ≠
      FreeMonoid.ofList [.a, .b, .a, .b, .a, .b, .a, .a, .b, .a, .a, .b, .a] := fun h ↦ by
  have hlen := congrArg (fun w ↦ w.toList.length) h
  simp [fibWordPowRight, fibWordAB_add_three, sq] at hlen

/-- At index `2`, `fibWordPow 2` does not equal `aabaa + abababaabaaba` in `WordAlgebra`. -/
theorem fibWordPow_two_ne_paperValue :
    fibWordPow 2 ≠
      MonoidAlgebra.single (FreeMonoid.ofList [.a, .a, .b, .a, .a]) 1 +
        MonoidAlgebra.single
          (FreeMonoid.ofList [.a, .b, .a, .b, .a, .b, .a, .a, .b, .a, .a, .b, .a]) 1 := fun h ↦ by
  rw [fibWordPow_two] at h
  have hc := congrArg
    (fun x ↦ x.coeff (FreeMonoid.ofList [.a, .b, .a, .b, .a, .b, .a, .a, .b, .a])) h
  simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.add_apply,
    Finsupp.single_apply] at hc
  exact absurd hc (by decide)

/-- Exact length of the left monomial $u_k = a F_k F_{k-1}^2$ for $k \ge 2$:
$1 + F_{k+1} + 2 F_k$. -/
theorem length_fibWordPowLeft {k : ℕ} (hk : 2 ≤ k) :
    (fibWordPowLeft k).toList.length = 1 + Nat.fib (k + 1) + 2 * Nat.fib k := by
  simp only [fibWordPowLeft, sq, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
    List.length_singleton]
  rw [length_fibWordAB_eq_fib (by omega), length_fibWordAB_eq_fib (by omega),
    show k - 1 + 1 = k by omega]; omega

/-- Exact length of the right monomial $v_k = ab F_k F_{k+1}^2$ for $k \ge 1$:
$2 + F_{k+1} + 2 F_{k+2}$. -/
theorem length_fibWordPowRight {k : ℕ} (hk : 1 ≤ k) :
    (fibWordPowRight k).toList.length = 2 + Nat.fib (k + 1) + 2 * Nat.fib (k + 2) := by
  simp only [fibWordPowRight, sq, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
    List.length_singleton]
  rw [length_fibWordAB_eq_fib hk, length_fibWordAB_eq_fib (by omega),
    show k + 1 + 1 = k + 2 from rfl]; omega

/-- For every $k \ge 2$, `(fibWordPowLeft k).toList.length < (fibWordPowRight k).toList.length`. -/
theorem length_fibWordPowLeft_lt_right {k : ℕ} (hk : 2 ≤ k) :
    (fibWordPowLeft k).toList.length < (fibWordPowRight k).toList.length := by
  rw [length_fibWordPowLeft hk, length_fibWordPowRight (by omega)]
  have : Nat.fib k ≤ Nat.fib (k + 2) := Nat.fib_mono (by omega); omega

/-- For every $k \ge 2$, the two constituent words of `fibWordPow k` are distinct. -/
theorem fibWordPowLeft_ne_right {k : ℕ} (hk : 2 ≤ k) :
    fibWordPowLeft k ≠ fibWordPowRight k := fun h ↦
  (length_fibWordPowLeft_lt_right hk).ne (congrArg (fun w ↦ w.toList.length) h)

/-- For every $k \ge 2$, the coefficient support of `fibWordPow k` is the two-element set
`{fibWordPowLeft k, fibWordPowRight k}`. -/
theorem support_fibWordPow {k : ℕ} (hk : 2 ≤ k) :
    (fibWordPow k).coeff.support = {fibWordPowLeft k, fibWordPowRight k} := by
  have hne := fibWordPowLeft_ne_right hk
  ext w
  rw [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton, fibWordPow_def,
    MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
    Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h1 : fibWordPowLeft k = w
  · subst h1; simp [hne.symm]
  · by_cases h2 : fibWordPowRight k = w
    · subst h2; simp [h1, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- `fibWordPow` is strictly injective on $\{k \in \mathbb{N} \mid 2 \le k\}$. -/
theorem injOn_fibWordPow : Set.InjOn fibWordPow {k : ℕ | 2 ≤ k} := by
  intro k₁ hk₁ k₂ hk₂ heq
  rw [Set.mem_ofPred_eq] at hk₁ hk₂
  have hsup : ({fibWordPowLeft k₁, fibWordPowRight k₁} : Finset (FreeMonoid TwoLetter)) =
      {fibWordPowLeft k₂, fibWordPowRight k₂} := by
    rw [← support_fibWordPow hk₁, ← support_fibWordPow hk₂, heq]
  have hmem : fibWordPowRight k₁ ∈ ({fibWordPowLeft k₂, fibWordPowRight k₂} : Finset _) := by
    rw [← hsup]; simp
  have hmem' : fibWordPowRight k₂ ∈ ({fibWordPowLeft k₁, fibWordPowRight k₁} : Finset _) := by
    rw [hsup]; simp
  rw [Finset.mem_insert, Finset.mem_singleton] at hmem hmem'
  have hr_eq : fibWordPowRight k₁ = fibWordPowRight k₂ := by
    rcases hmem with hr1 | hr1
    · rcases hmem' with hr2 | hr2
      · exfalso
        have hlt1 := length_fibWordPowLeft_lt_right hk₁
        have hlt2 := length_fibWordPowLeft_lt_right hk₂
        rw [hr1] at hlt1; rw [hr2] at hlt2; omega
      · exact hr2.symm
    · exact hr1
  have hlen_eq : 2 + Nat.fib (k₁ + 1) + 2 * Nat.fib (k₁ + 2) =
      2 + Nat.fib (k₂ + 1) + 2 * Nat.fib (k₂ + 2) := by
    rw [← length_fibWordPowRight (by omega), ← length_fibWordPowRight (by omega), hr_eq]
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have : Nat.fib (k₁ + 1) ≤ Nat.fib (k₂ + 1) := Nat.fib_mono (by omega)
    have : Nat.fib (k₁ + 2) < Nat.fib (k₂ + 2) := Nat.fib_add_two_strictMono hlt
    omega
  · rfl
  · have : Nat.fib (k₂ + 1) ≤ Nat.fib (k₁ + 1) := Nat.fib_mono (by omega)
    have : Nat.fib (k₂ + 2) < Nat.fib (k₁ + 2) := Nat.fib_add_two_strictMono hgt
    omega

/-- Equivalence characterization `fibWordPow k₁ = fibWordPow k₂ ↔ k₁ = k₂` for $k_1, k_2 \ge 2$. -/
theorem fibWordPow_eq_iff {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂) :
    fibWordPow k₁ = fibWordPow k₂ ↔ k₁ = k₂ :=
  ⟨fun h ↦ injOn_fibWordPow hk₁ hk₂ h, fun h ↦ h ▸ rfl⟩

/-- Compiling counterexample to index-independence of `fibWordPow`:
`fibWordPow 2 ≠ fibWordPow 3`. -/
theorem fibWordPow_two_ne_three : fibWordPow 2 ≠ fibWordPow 3 := fun h ↦ by
  have := (fibWordPow_eq_iff (by omega) (by omega)).mp h; omega

/-- `fibWordPow` is not constant on $k \ge 2$. -/
theorem not_forall_fibWordPow_eq_succ : ¬ ∀ k ≥ 2, fibWordPow k = fibWordPow (k + 1) :=
  fun h ↦ fibWordPow_two_ne_three (h 2 le_rfl)

/-- There is no constant element of `WordAlgebra` equal to `fibWordPow k` for all $k \ge 2$. -/
theorem not_exists_const_fibWordPow : ¬ ∃ c : WordAlgebra, ∀ k ≥ 2, fibWordPow k = c := by
  rintro ⟨c, hc⟩
  exact fibWordPow_two_ne_three ((hc 2 le_rfl).trans (hc 3 (by omega)).symm)

/-- For every $k \ge 2$, `fibWordPow k` does not equal `paperPowValue`. -/
theorem fibWordPow_ne_paperValue {k : ℕ} (hk : 2 ≤ k) : fibWordPow k ≠ paperPowValue := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · exact fibWordPow_two_ne_paperValue
  · intro h
    have h5 : (FreeMonoid.ofList [.a, .a, .b, .a, .a] : FreeMonoid TwoLetter).toList.length = 5 :=
      rfl
    have hL_ge : 8 ≤ (fibWordPowLeft k).toList.length := by
      rw [length_fibWordPowLeft hk]
      have h1 : Nat.fib 4 ≤ Nat.fib (k + 1) := Nat.fib_mono (by omega)
      have h2 : Nat.fib 3 ≤ Nat.fib k := Nat.fib_mono (by omega)
      have h3 : Nat.fib 3 = 2 := rfl
      have h4 : Nat.fib 4 = 3 := rfl
      omega
    have hR_ge : 15 ≤ (fibWordPowRight k).toList.length := by
      rw [length_fibWordPowRight (by omega)]
      have h1 : Nat.fib 4 ≤ Nat.fib (k + 1) := Nat.fib_mono (by omega)
      have h2 : Nat.fib 5 ≤ Nat.fib (k + 2) := Nat.fib_mono (by omega)
      have h4 : Nat.fib 4 = 3 := rfl
      have h5' : Nat.fib 5 = 5 := rfl
      omega
    have hneL : fibWordPowLeft k ≠ FreeMonoid.ofList [.a, .a, .b, .a, .a] := fun heq ↦ by
      have := congrArg (fun w ↦ w.toList.length) heq; omega
    have hneR : fibWordPowRight k ≠ FreeMonoid.ofList [.a, .a, .b, .a, .a] := fun heq ↦ by
      have := congrArg (fun w ↦ w.toList.length) heq; omega
    have hne13 :
        (FreeMonoid.ofList [.a, .b, .a, .b, .a, .b, .a, .a, .b, .a, .a, .b, .a] :
          FreeMonoid TwoLetter) ≠ FreeMonoid.ofList [.a, .a, .b, .a, .a] := by decide
    have hc := congrArg (fun x ↦ x.coeff (FreeMonoid.ofList [.a, .a, .b, .a, .a])) h
    rw [fibWordPow_def, paperPowValue_def] at hc
    simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.add_apply,
      Finsupp.single_apply, hneL, hneR, hne13, ↓reduceIte] at hc
    omega

/-- The universal claim that `fibWordPow k = paperPowValue` for all $k \ge 2$ is false. -/
theorem not_forall_fibWordPow_eq_paperValue : ¬ ∀ k ≥ 2, fibWordPow k = paperPowValue :=
  fun h ↦ fibWordPow_ne_paperValue le_rfl (h 2 le_rfl)

/-- Standing-hypothesis non-vacuity witness for the refutation of the constancy and closed-form
value claims for `fibWordPow` at $k = 2$. -/
theorem exists_ge_two_fibWordPow_disproof_witness :
    ∃ k : ℕ, 2 ≤ k ∧ fibWordPow k ≠ fibWordPow (k + 1) ∧ fibWordPow k ≠ paperPowValue :=
  ⟨2, le_rfl, fibWordPow_two_ne_three, fibWordPow_ne_paperValue le_rfl⟩

/-! ### 2. Palindromic near-commutativity and free-group commutator invariant -/

private def fibCentralPalindrome : ℕ → List TwoLetter
  | 0 => [.a]
  | n + 1 => (fibWordAB (n + 2)).toList ++ fibCentralPalindrome n

private def fibSwapPair (n : ℕ) : List TwoLetter :=
  if Even n then [.a, .b] else [.b, .a]

private lemma fibSwapPair_add_two (n : ℕ) : fibSwapPair (n + 2) = fibSwapPair n := by
  dsimp [fibSwapPair]; have hev : Even (n + 2) ↔ Even n := by simp [Nat.even_add]
  by_cases h : Even n <;> simp [h, hev]

private lemma reverse_fibSwapPair (n : ℕ) : (fibSwapPair n).reverse = fibSwapPair (n + 1) := by
  dsimp [fibSwapPair]; by_cases h : Even n
  · have h1 : ¬ Even (n + 1) := by rw [Nat.even_add_one]; exact not_not.mpr h
    simp [h, h1]
  · have h1 : Even (n + 1) := by rwa [Nat.even_add_one]
    simp [h, h1]

private lemma fibWordAB_mul_near_comm_aux :
    ∀ n : ℕ,
      (fibWordAB (n + 2) * fibWordAB (n + 1)).toList =
        fibCentralPalindrome n ++ fibSwapPair (n + 1) ∧
      (fibWordAB (n + 1) * fibWordAB (n + 2)).toList =
        fibCentralPalindrome n ++ fibSwapPair n
  | 0 => ⟨by decide, by decide⟩
  | n + 1 => by
    obtain ⟨ihA, ihB⟩ := fibWordAB_mul_near_comm_aux n
    refine ⟨?_, ?_⟩
    · calc (fibWordAB (n + 3) * fibWordAB (n + 2)).toList
        _ = (fibWordAB (n + 2)).toList ++ ((fibWordAB (n + 1)).toList ++
              (fibWordAB (n + 2)).toList) := by
            rw [fibWordAB_add_three, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
              List.append_assoc]
        _ = (fibWordAB (n + 2)).toList ++ (fibCentralPalindrome n ++ fibSwapPair n) := by
            rw [← FreeMonoid.toList_mul (fibWordAB (n + 1)) (fibWordAB (n + 2)), ihB]
        _ = fibCentralPalindrome (n + 1) ++ fibSwapPair (n + 2) := by
            rw [← fibSwapPair_add_two n, ← List.append_assoc]; rfl
    · calc (fibWordAB (n + 2) * fibWordAB (n + 3)).toList
        _ = (fibWordAB (n + 2)).toList ++ ((fibWordAB (n + 2)).toList ++
              (fibWordAB (n + 1)).toList) := by
            rw [fibWordAB_add_three, FreeMonoid.toList_mul, FreeMonoid.toList_mul]
        _ = (fibWordAB (n + 2)).toList ++ (fibCentralPalindrome n ++ fibSwapPair (n + 1)) := by
            rw [← FreeMonoid.toList_mul (fibWordAB (n + 2)) (fibWordAB (n + 1)), ihA]
        _ = fibCentralPalindrome (n + 1) ++ fibSwapPair (n + 1) := by
            rw [← List.append_assoc]; rfl

private lemma toList_fibWordAB_add_three_eq (n : ℕ) :
    (fibWordAB (n + 3)).toList = fibCentralPalindrome n ++ fibSwapPair (n + 1) := by
  rw [fibWordAB_add_three, (fibWordAB_mul_near_comm_aux n).1]

private lemma fibCentralPalindrome_reverse (n : ℕ) :
    (fibCentralPalindrome n).reverse = fibCentralPalindrome n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k ih0 ih1 =>
    have hleft : fibCentralPalindrome (k + 2) =
        fibCentralPalindrome k ++ fibSwapPair (k + 1) ++ fibCentralPalindrome (k + 1) := by
      change (fibWordAB (k + 3)).toList ++ fibCentralPalindrome (k + 1) = _
      rw [toList_fibWordAB_add_three_eq k]
    have hright : fibCentralPalindrome (k + 2) =
        fibCentralPalindrome (k + 1) ++ fibSwapPair k ++ fibCentralPalindrome k := by
      change (fibWordAB (k + 3)).toList ++ ((fibWordAB (k + 2)).toList ++ fibCentralPalindrome k) =
        ((fibWordAB (k + 2)).toList ++ fibCentralPalindrome k) ++ fibSwapPair k ++
          fibCentralPalindrome k
      rw [← List.append_assoc, ← FreeMonoid.toList_mul (fibWordAB (k + 3)) (fibWordAB (k + 2)),
        (fibWordAB_mul_near_comm_aux (k + 1)).1, fibSwapPair_add_two]; rfl
    calc (fibCentralPalindrome (k + 2)).reverse
      _ = (fibCentralPalindrome (k + 1)).reverse ++ (fibSwapPair (k + 1)).reverse ++
            (fibCentralPalindrome k).reverse := by
          rw [hleft]; simp [List.reverse_append, List.append_assoc]
      _ = fibCentralPalindrome (k + 2) := by
          rw [ih1, ih0, reverse_fibSwapPair, fibSwapPair_add_two, ← hright]

private lemma length_fibCentralPalindrome (n : ℕ) :
    (fibCentralPalindrome n).length = Nat.fib (n + 4) - 2 := by
  have h := congrArg List.length (toList_fibWordAB_add_three_eq n)
  have hswap : (fibSwapPair (n + 1)).length = 2 := by dsimp [fibSwapPair]; split_ifs <;> rfl
  rw [length_fibWordAB_eq_fib (by omega), List.length_append, hswap,
    show n + 3 + 1 = n + 4 from rfl] at h; omega

/-- Pirillo–Lothaire palindromic near-commutativity of finite Fibonacci words: for every $k \ge 1$,
there exists a palindrome `p : List TwoLetter` of length $F_{k+3} - 2$ such that
`fibWordAB (k + 1) * fibWordAB k` and `fibWordAB k * fibWordAB (k + 1)` share the prefix `p` and
differ only by swapping the trailing pair `ab` / `ba` according to the parity of $k$. -/
theorem exists_palindrome_fibWordAB_mul_near_comm {k : ℕ} (hk : 1 ≤ k) :
    ∃ p : List TwoLetter,
      p.Palindrome ∧ p.length = Nat.fib (k + 3) - 2 ∧
      (if Even k then
        (fibWordAB (k + 1) * fibWordAB k).toList = p ++ [.a, .b] ∧
          (fibWordAB k * fibWordAB (k + 1)).toList = p ++ [.b, .a]
      else
        (fibWordAB (k + 1) * fibWordAB k).toList = p ++ [.b, .a] ∧
          (fibWordAB k * fibWordAB (k + 1)).toList = p ++ [.a, .b]) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  refine ⟨fibCentralPalindrome n, List.Palindrome.of_reverse_eq (fibCentralPalindrome_reverse n),
    by simpa [show 1 + n + 3 = n + 4 by omega] using length_fibCentralPalindrome n, ?_⟩
  obtain ⟨hA, hB⟩ := fibWordAB_mul_near_comm_aux n
  rw [show 1 + n + 1 = n + 2 by omega, show 1 + n = n + 1 by omega]
  by_cases hev : Even (n + 1)
  · have hn : ¬ Even n := fun h ↦ absurd hev (by rw [Nat.even_add_one]; exact not_not.mpr h)
    simp [hA, hB, fibSwapPair, hev, hn]
  · have hn : Even n := by rwa [Nat.even_add_one, not_not] at hev
    simp [hA, hB, fibSwapPair, hev, hn]

/-- Image of the $k$-th finite Fibonacci word `fibWordAB k` in `FreeGroup TwoLetter`. -/
@[expose] def fibWordFG (k : ℕ) : FreeGroup TwoLetter := FreeMonoid.lift FreeGroup.of (fibWordAB k)

/-- Definitional unfolding of `fibWordFG`. -/
theorem fibWordFG_def (k : ℕ) : fibWordFG k = FreeMonoid.lift FreeGroup.of (fibWordAB k) := rfl

/-- Genuine index-independent noncommutative Fibonacci word invariant in `FreeGroup TwoLetter`:
for every $k \ge 1$,
`((fibWordFG k * fibWordFG (k + 1))⁻¹ * (fibWordFG (k + 1) * fibWordFG k)) ^ ((-1 : ℤ) ^ k) =
(FreeGroup.of .a)⁻¹ * (FreeGroup.of .b)⁻¹ * FreeGroup.of .a * FreeGroup.of .b`. -/
theorem fibWordFG_commutator_zpow_eq {k : ℕ} (hk : 1 ≤ k) :
    ((fibWordFG k * fibWordFG (k + 1))⁻¹ * (fibWordFG (k + 1) * fibWordFG k)) ^
        ((-1 : ℤ) ^ k) =
      (FreeGroup.of .a)⁻¹ * (FreeGroup.of .b)⁻¹ * FreeGroup.of .a * FreeGroup.of .b := by
  obtain ⟨p, -, -, hp⟩ := exists_palindrome_fibWordAB_mul_near_comm hk
  let liftL (l : List TwoLetter) : FreeGroup TwoLetter := (l.map FreeGroup.of).prod
  have hmul1 : fibWordFG (k + 1) * fibWordFG k =
      liftL (fibWordAB (k + 1) * fibWordAB k).toList := by
    rw [fibWordFG_def, fibWordFG_def, ← map_mul, FreeMonoid.lift_apply]
  have hmul2 : fibWordFG k * fibWordFG (k + 1) =
      liftL (fibWordAB k * fibWordAB (k + 1)).toList := by
    rw [fibWordFG_def, fibWordFG_def, ← map_mul, FreeMonoid.lift_apply]
  have hlift_app (l₁ l₂ : List TwoLetter) : liftL (l₁ ++ l₂) = liftL l₁ * liftL l₂ := by
    dsimp [liftL]; rw [List.map_append, List.prod_append]
  have hlift_a : liftL [.a] = FreeGroup.of .a := by simp [liftL]
  have hlift_b : liftL [.b] = FreeGroup.of .b := by simp [liftL]
  by_cases hev : Even k
  · simp only [hev, ↓reduceIte] at hp
    rw [hmul1, hmul2, hp.1, hp.2, hlift_app, hlift_app,
      show ([.a, .b] : List TwoLetter) = [.a] ++ [.b] from rfl,
      show ([.b, .a] : List TwoLetter) = [.b] ++ [.a] from rfl,
      hlift_app, hlift_app, hlift_a, hlift_b, hev.neg_one_pow, zpow_one]; group
  · simp only [hev, ↓reduceIte] at hp
    rw [hmul1, hmul2, hp.1, hp.2, hlift_app, hlift_app,
      show ([.a, .b] : List TwoLetter) = [.a] ++ [.b] from rfl,
      show ([.b, .a] : List TwoLetter) = [.b] ++ [.a] from rfl, hlift_app, hlift_app, hlift_a,
      hlift_b, (Nat.not_even_iff_odd.mp hev).neg_one_pow, zpow_neg_one]; group

/-- Consequence of `fibWordFG_commutator_zpow_eq`: the signed commutator invariant takes the exact
same value in `FreeGroup TwoLetter` at $k$ and $k + 1$ for every $k \ge 1$. -/
theorem fibWordFG_commutator_zpow_const {k : ℕ} (hk : 1 ≤ k) :
    ((fibWordFG k * fibWordFG (k + 1))⁻¹ * (fibWordFG (k + 1) * fibWordFG k)) ^
        ((-1 : ℤ) ^ k) =
      ((fibWordFG (k + 1) * fibWordFG (k + 2))⁻¹ * (fibWordFG (k + 2) * fibWordFG (k + 1))) ^
        ((-1 : ℤ) ^ (k + 1)) := by
  rw [fibWordFG_commutator_zpow_eq hk, fibWordFG_commutator_zpow_eq (by omega)]

/-! ### 3. Letter counts and asymptotic $a$-density in finite Fibonacci words -/

/-- The `.a`-density $DF(F_k) = |F_k|_a / |F_k|$ of the $k$-th finite Fibonacci word
`fibWordAB k`. -/
noncomputable def fibWordABDensityA (k : ℕ) : ℝ :=
  ((fibWordAB k).toList.count .a : ℝ) / ((fibWordAB k).toList.length : ℝ)

/-- Definitional unfolding of `fibWordABDensityA`. -/
theorem fibWordABDensityA_def (k : ℕ) :
    fibWordABDensityA k =
      ((fibWordAB k).toList.count .a : ℝ) / ((fibWordAB k).toList.length : ℝ) := by rfl

/-- Initial `.a`-count $|F_1|_a = 1$. -/
theorem count_a_fibWordAB_one : (fibWordAB 1).toList.count .a = 1 := rfl

/-- Initial `.a`-count $|F_2|_a = 1$. -/
theorem count_a_fibWordAB_two : (fibWordAB 2).toList.count .a = 1 := rfl

/-- Recurrence $|F_k|_a = |F_{k-1}|_a + |F_{k-2}|_a$ for all $k \ge 3$. -/
theorem count_a_fibWordAB_rec {k : ℕ} (hk : 3 ≤ k) :
    (fibWordAB k).toList.count .a =
      (fibWordAB (k - 1)).toList.count .a + (fibWordAB (k - 2)).toList.count .a := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 3 + j = j + 3 by omega, fibWordAB_add_three, FreeMonoid.toList_mul, List.count_append,
    show j + 3 - 1 = j + 2 by omega, show j + 3 - 2 = j + 1 by omega]

/-- Initial `.b`-count $|F_1|_b = 0$. -/
theorem count_b_fibWordAB_one : (fibWordAB 1).toList.count .b = 0 := rfl

/-- Initial `.b`-count $|F_2|_b = 1$. -/
theorem count_b_fibWordAB_two : (fibWordAB 2).toList.count .b = 1 := rfl

/-- Recurrence $|F_k|_b = |F_{k-1}|_b + |F_{k-2}|_b$ for all $k \ge 3$. -/
theorem count_b_fibWordAB_rec {k : ℕ} (hk : 3 ≤ k) :
    (fibWordAB k).toList.count .b =
      (fibWordAB (k - 1)).toList.count .b + (fibWordAB (k - 2)).toList.count .b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 3 + j = j + 3 by omega, fibWordAB_add_three, FreeMonoid.toList_mul, List.count_append,
    show j + 3 - 1 = j + 2 by omega, show j + 3 - 2 = j + 1 by omega]

/-- Counterexample to the unshifted formula $|F_k|_b = F_{k-2}$ at $k = 2$:
$|F_2|_b = 1 \ne 0 = F_0$. -/
theorem count_b_fibWordAB_two_ne_fib_zero : (fibWordAB 2).toList.count .b ≠ Nat.fib 0 := by decide

/-- Counterexample to the unshifted formula $|F_k| = F_k$ at $k = 2$:
$|F_2| = 2 \ne 1 = F_2$. -/
theorem length_fibWordAB_two_ne_fib_two :
    (fibWordAB 2).toList.count .a + (fibWordAB 2).toList.count .b ≠ Nat.fib 2 ∧
      (fibWordAB 2).toList.length ≠ Nat.fib 2 := by decide

/-- Counterexample to the unshifted formula $|F_k|_a = F_{k-1}$ at $k = 3$:
$|F_3|_a = 2 \ne 1 = F_2$. -/
theorem count_a_fibWordAB_three_ne_fib_two : (fibWordAB 3).toList.count .a ≠ Nat.fib 2 := by decide

/-- Sharp closed form $|F_k|_a = F_k$ for all $k \ge 1$. -/
theorem count_a_fibWordAB_eq_fib {k : ℕ} (hk : 1 ≤ k) :
    (fibWordAB k).toList.count .a = Nat.fib k := by
  rw [toList_fibWordAB_eq_fibLikeWordY hk, count_a_fibLikeWordY, show k - 1 + 1 = k by omega]

/-- Sharp closed form $|F_k|_b = F_{k-1}$ for all $k \ge 1$. -/
theorem count_b_fibWordAB_eq_fib {k : ℕ} (hk : 1 ≤ k) :
    (fibWordAB k).toList.count .b = Nat.fib (k - 1) := by
  rw [toList_fibWordAB_eq_fibLikeWordY hk, count_b_fibLikeWordY]

/-- Sharp closed form $DF(F_k) = F_k / F_{k+1}$ for all $k \ge 1$. -/
theorem fibWordABDensityA_eq_div_fib {k : ℕ} (hk : 1 ≤ k) :
    fibWordABDensityA k = (Nat.fib k : ℝ) / (Nat.fib (k + 1) : ℝ) := by
  rw [fibWordABDensityA_def, count_a_fibWordAB_eq_fib hk, length_fibWordAB_eq_fib hk]

/-- Counterexample to the unshifted ratio formula $DF(F_k) = F_{k-1} / F_k$ at $k = 2$:
$DF(F_2) = 1/2 \ne 1 = F_1 / F_2$. -/
theorem fibWordABDensityA_two_ne_fib_one_div_fib_two :
    fibWordABDensityA 2 ≠ (Nat.fib 1 : ℝ) / (Nat.fib 2 : ℝ) := by
  rw [fibWordABDensityA_eq_div_fib (by omega)]; norm_num

/-- Golden-ratio identity $\varphi - 1 = 1 / \varphi$. -/
theorem goldenRatio_sub_one_eq_one_div : Real.goldenRatio - 1 = 1 / Real.goldenRatio := by
  rw [one_div, Real.inv_goldenRatio]; linarith [Real.goldenRatio_add_goldenConj]

/-- Asymptotic `.a`-density of the finite Fibonacci words:
$\lim_{k \to \infty} DF(F_k) = \varphi - 1$. -/
theorem tendsto_fibWordABDensityA :
    Filter.Tendsto fibWordABDensityA Filter.atTop (nhds (Real.goldenRatio - 1)) := by
  rw [goldenRatio_sub_one_eq_one_div]
  refine tendsto_fib_div_fib_succ.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  exact (fibWordABDensityA_eq_div_fib hk).symm

end Papers.arxiv_2601_06150
