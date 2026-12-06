module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Boza, "New Upper Bounds for the
   Classical Ramsey Numbers $R(4,4,4)$, $R(3,4,5)$ and $R(3,3,6)$", arXiv:2603.10851,
   https://arxiv.org/abs/2603.10851v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10851.MainCriterion

import PaperLib.Combinatorics.Ramsey.ExactBoundsPillars
import Mathlib.Tactic.FinCases

/-!
# Eleven-Color Ramsey Upper Bound $R(3, \dots, 3, 4) \le 608152553$

This module formalizes the eleven-color upper bound $R(3, \dots, 3, 4) \le 608152553$ (ten $3$s
and one $4$) and its two supporting inductive upper-bound chains from Luis Boza's paper
(`arXiv:2603.10851v1`). All step lemmas and modular deductions are proved under standard Lean
axioms, instantiated on the two allowlisted published computer-assisted Ramsey upper-bound pillars
`PaperLib.SimpleGraph.multicolorCliqueRamsey_four_three_le` ($R_4(3) \le 62$,
Fettes–Kramer–Radziszowski 2004) and
`PaperLib.SimpleGraph.multicolorCliqueRamsey_three_three_four_le` ($R(3, 3, 4) \le 30$,
Codish–Frank–Itzhakov–Miller 2016) from `PaperLib.Combinatorics.Ramsey.ExactBoundsPillars`:

1. **Multicolor triangle Ramsey chain ($R_5(3)$ through $R_{11}(3)$)**: propagates $R_4(3) \le 62$
   via the Greenwood–Gleason sum bound `ramseySumBound_const_three` to establish
   $R_5(3) \le 307$, $R_6(3) \le 1838$, $R_7(3) \le 12861$, $R_8(3) \le 102882$,
   $R_9(3) \le 925931$, $R_{10}(3) \le P_{10}(3) \le 9259302$, and
   $R_{11}(3) \le P_{11}(3) \le 101852313$.
2. **Mixed $(3^m, 4)$ Ramsey chain ($m = 3$ through $m = 9$, plus $P(3^{10}, 4)$)**: combines
   `ramseySumBound_snoc_const_three_four` with the even-parity refinement at $m = 3, 5, 7, 9$ to
   establish $R(3^3, 4) \le 149$, $R(3^4, 4) \le 900$, $R(3^5, 4) \le 6333$,
   $R(3^6, 4) \le 50854$, $R(3^7, 4) \le 458853$, $R(3^8, 4) \le 4596748$,
   $R(3^9, 4) \le 50630025$, and $P(3^{10}, 4) \le 608152554$.
3. **Modulo-three improvement at eleven colors**: applies
   `multicolorCliqueRamsey_le_ramseySumBound_sub_one_of_mod_three` at the last coordinate to
   improve $608152554$ strictly to $R(3^{10}, 4) \le 608152553$, stated on both
   `Fin.snoc (fun _ : Fin 10 ↦ 3) 4` and the explicit vector `![3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4]`.

## Main declarations

- `Papers.arxiv_2603_10851.multicolorCliqueRamsey_five_three_le` through
  `Papers.arxiv_2603_10851.multicolorCliqueRamsey_eleven_three_le` (and
  `ramseySumBound_ten_three_le`, `ramseySumBound_eleven_three_le`): upper bounds on $R_r(3)$ for
  $5 \le r \le 11$.
- `Papers.arxiv_2603_10851.multicolorCliqueRamsey_snoc_three_three_four_le` through
  `Papers.arxiv_2603_10851.multicolorCliqueRamsey_snoc_nine_three_four_le` (plus
  `multicolorCliqueRamsey_three_three_three_four_le` and
  `ramseySumBound_snoc_ten_three_four_le`): upper bounds on $R(3^m, 4)$ for $3 \le m \le 9$ and
  $P(3^{10}, 4)$.
- `Papers.arxiv_2603_10851.multicolorCliqueRamsey_ten_three_four_le`,
  `Papers.arxiv_2603_10851.multicolorCliqueRamsey_vec_ten_three_four_le`: eleven-color bound
  $R(3, \dots, 3, 4) \le 608152553$ on `Fin.snoc` and explicit `Fin 11` vector notation.

## Source correspondence

Corresponds to the eleven-color bound and supporting chains in Sections 1 and 2 of
`UpperBoundsClassicalRamsey.tex` (`arXiv:2603.10851v1`):
- Introductory and intermediate chain bounds (lines 98–100 & 241–252):
  `multicolorCliqueRamsey_seven_three_le`,
  `multicolorCliqueRamsey_eight_three_le`,
  `multicolorCliqueRamsey_nine_three_le`,
  `multicolorCliqueRamsey_ten_three_le`,
  `multicolorCliqueRamsey_eleven_three_le`,
  `multicolorCliqueRamsey_three_three_three_four_le`,
  `multicolorCliqueRamsey_snoc_four_three_four_le`,
  `multicolorCliqueRamsey_snoc_five_three_four_le`,
  `multicolorCliqueRamsey_snoc_six_three_four_le`,
  `multicolorCliqueRamsey_snoc_seven_three_four_le`,
  `multicolorCliqueRamsey_snoc_eight_three_four_le`,
  `multicolorCliqueRamsey_snoc_nine_three_four_le`,
  `ramseySumBound_snoc_ten_three_four_le`.
- `\label{t4}` (Theorem 2.5, lines 235–264):
  `multicolorCliqueRamsey_ten_three_four_le`,
  `multicolorCliqueRamsey_vec_ten_three_four_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_10851

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Inductive Step Lemmas for Constant-Three and `(3^m, 4)` Tuples -/

section StepLemmas

private lemma two_le_const_three (n : ℕ) : ∀ i : Fin n, 2 ≤ (fun _ : Fin n ↦ 3) i :=
  fun _ ↦ Nat.le_succ 2

private lemma two_le_snoc_const_three_four (n : ℕ) :
    ∀ i : Fin (n + 1), 2 ≤ Fin.snoc (α := fun _ ↦ ℕ) (fun _ : Fin n ↦ 3) 4 i := by
  intro i
  induction i using Fin.lastCases with
  | last => simp
  | cast j => simp

private lemma update_snoc_const_three_four_last_sub_one (n : ℕ) :
    Function.update (Fin.snoc (fun _ : Fin n ↦ 3) 4) (Fin.last n)
      (Fin.snoc (α := fun _ ↦ ℕ) (fun _ : Fin n ↦ 3) 4 (Fin.last n) - 1) =
      fun _ : Fin (n + 1) ↦ 3 := by
  rw [Fin.snoc_last (α := fun _ ↦ ℕ), show (4 - 1 : ℕ) = 3 by rfl, update_snoc_last]
  ext j
  induction j using Fin.lastCases <;> simp

private lemma update_snoc_const_three_four_last_sub_two (n : ℕ) :
    Function.update (Fin.snoc (fun _ : Fin n ↦ 3) 4) (Fin.last n)
      (Fin.snoc (α := fun _ ↦ ℕ) (fun _ : Fin n ↦ 3) 4 (Fin.last n) - 2) =
      Fin.snoc (α := fun _ ↦ ℕ) (fun _ : Fin n ↦ 3) 2 := by
  rw [Fin.snoc_last (α := fun _ ↦ ℕ), show (4 - 2 : ℕ) = 2 by rfl, update_snoc_last]

/-- Monotonicity of `ramseySumBound` on constant-three tuples: if `R_n(3) ≤ B`, then
`P_{n+1}(3) ≤ 1 + (n + 1) * B - n`. -/
theorem ramseySumBound_const_three_le {n B : ℕ}
    (hB : multicolorCliqueRamsey (fun _ : Fin n ↦ 3) ≤ B) :
    ramseySumBound (fun _ : Fin (n + 1) ↦ 3) ≤ 1 + (n + 1) * B - n := by
  rw [ramseySumBound_const_three]
  have hmul : (n + 1) * multicolorCliqueRamsey (fun _ : Fin n ↦ 3) ≤ (n + 1) * B :=
    Nat.mul_le_mul_left (n + 1) hB
  omega

/-- Inductive upper-bound step for multicolor triangle Ramsey numbers: if `R_n(3) ≤ B`, then
`R_{n+1}(3) ≤ 1 + (n + 1) * B - n`. -/
theorem multicolorCliqueRamsey_const_three_succ_le {n B : ℕ}
    (hB : multicolorCliqueRamsey (fun _ : Fin n ↦ 3) ≤ B) :
    multicolorCliqueRamsey (fun _ : Fin (n + 1) ↦ 3) ≤ 1 + (n + 1) * B - n :=
  (multicolorCliqueRamsey_le_ramseySumBound (two_le_const_three (n + 1))).trans
    (ramseySumBound_const_three_le hB)

/-- Monotonicity of `ramseySumBound` on `Fin.snoc (fun _ : Fin (n + 1) ↦ 3) 4`: if
`R(3^n, 4) ≤ A` and `R_{n+2}(3) ≤ B`, then `P(3^{n+1}, 4) ≤ (n + 1) * A + B - n`. -/
theorem ramseySumBound_snoc_const_three_four_le {n A B : ℕ}
    (hA : multicolorCliqueRamsey (Fin.snoc (fun _ : Fin n ↦ 3) 4) ≤ A)
    (hB : multicolorCliqueRamsey (fun _ : Fin (n + 2) ↦ 3) ≤ B) :
    ramseySumBound (Fin.snoc (fun _ : Fin (n + 1) ↦ 3) 4) ≤ (n + 1) * A + B - n := by
  rw [ramseySumBound_snoc_const_three_four]
  have hmul : (n + 1) * multicolorCliqueRamsey (Fin.snoc (fun _ : Fin n ↦ 3) 4) ≤ (n + 1) * A :=
    Nat.mul_le_mul_left (n + 1) hA
  omega

/-- Plain sum-bound inductive step for `R(3^{n+1}, 4)`: if `R(3^n, 4) ≤ A` and `R_{n+2}(3) ≤ B`,
then `R(3^{n+1}, 4) ≤ (n + 1) * A + B - n`. -/
theorem multicolorCliqueRamsey_snoc_const_three_four_le_of_plain {n A B : ℕ}
    (hA : multicolorCliqueRamsey (Fin.snoc (fun _ : Fin n ↦ 3) 4) ≤ A)
    (hB : multicolorCliqueRamsey (fun _ : Fin (n + 2) ↦ 3) ≤ B) :
    multicolorCliqueRamsey (Fin.snoc (fun _ : Fin (n + 1) ↦ 3) 4) ≤ (n + 1) * A + B - n :=
  (multicolorCliqueRamsey_le_ramseySumBound (two_le_snoc_const_three_four (n + 1))).trans
    (ramseySumBound_snoc_const_three_four_le hA hB)

/-- Even-parity inductive step for `R(3^{n+1}, 4)`: if `R(3^n, 4) ≤ A` with `1 ≤ A`,
`R_{n+2}(3) ≤ B` with `B` even, and `(n + 1) * A + B - n` is even, then
`R(3^{n+1}, 4) ≤ (n + 1) * A + B - n - 1`. -/
theorem multicolorCliqueRamsey_snoc_const_three_four_le_of_even {n A B : ℕ}
    (hA1 : 1 ≤ A)
    (hA : multicolorCliqueRamsey (Fin.snoc (fun _ : Fin n ↦ 3) 4) ≤ A)
    (hB : multicolorCliqueRamsey (fun _ : Fin (n + 2) ↦ 3) ≤ B)
    (hBeven : Even B) (hPeven : Even ((n + 1) * A + B - n)) :
    multicolorCliqueRamsey (Fin.snoc (fun _ : Fin (n + 1) ↦ 3) 4) ≤
      (n + 1) * A + B - n - 1 := by
  let k : Fin (n + 2) → ℕ := Fin.snoc (fun _ : Fin (n + 1) ↦ 3) 4
  have hk : ∀ i, 2 ≤ k i := two_le_snoc_const_three_four (n + 1)
  have hP_le : ramseySumBound k ≤ (n + 1) * A + B - n :=
    ramseySumBound_snoc_const_three_four_le hA hB
  by_cases hlt : ramseySumBound k ≤ (n + 1) * A + B - n - 1
  · exact (multicolorCliqueRamsey_le_ramseySumBound hk).trans hlt
  · have hP_eq : ramseySumBound k = (n + 1) * A + B - n := by omega
    have hR_eq : multicolorCliqueRamsey (fun _ : Fin (n + 2) ↦ 3) = B := by
      have hformula := ramseySumBound_snoc_const_three_four n
      change ramseySumBound k = _ at hformula
      have hmul :
          (n + 1) * multicolorCliqueRamsey (Fin.snoc (fun _ : Fin n ↦ 3) 4) ≤ (n + 1) * A :=
        Nat.mul_le_mul_left (n + 1) hA
      have hn_le : n ≤ (n + 1) * A := by
        calc
          n ≤ (n + 1) * 1 := by omega
          _ ≤ (n + 1) * A := Nat.mul_le_mul_left (n + 1) hA1
      omega
    have hle := multicolorCliqueRamsey_le_ramseySumBound_sub_one_of_even hk
      (hP_eq ▸ hPeven)
      ⟨Fin.last (n + 1), by
        change Even (multicolorCliqueRamsey
          (Function.update (Fin.snoc (fun _ : Fin (n + 1) ↦ 3) 4) (Fin.last (n + 1))
            (Fin.snoc (α := fun _ ↦ ℕ) (fun _ : Fin (n + 1) ↦ 3) 4 (Fin.last (n + 1)) - 1)))
        rw [update_snoc_const_three_four_last_sub_one (n + 1), hR_eq]
        exact hBeven⟩
    rwa [hP_eq] at hle

end StepLemmas

/-! ### 2. Chain 1: Upper Bounds on Multicolor Triangle Ramsey Numbers $R_5(3)$ to $R_{11}(3)$ -/

section TriangleChain

/-- Upper bound $R_5(3) \le 307$ deduced from $R_4(3) \le 62$. -/
theorem multicolorCliqueRamsey_five_three_le :
    multicolorCliqueRamsey (fun _ : Fin 5 ↦ 3) ≤ 307 :=
  (multicolorCliqueRamsey_const_three_succ_le multicolorCliqueRamsey_four_three_le).trans
    (by decide)

/-- Upper bound $R_6(3) \le 1838$ deduced from $R_5(3) \le 307$. -/
theorem multicolorCliqueRamsey_six_three_le :
    multicolorCliqueRamsey (fun _ : Fin 6 ↦ 3) ≤ 1838 :=
  (multicolorCliqueRamsey_const_three_succ_le multicolorCliqueRamsey_five_three_le).trans
    (by decide)

/-- Upper bound $R_7(3) \le 12861$ deduced from $R_6(3) \le 1838$. -/
theorem multicolorCliqueRamsey_seven_three_le :
    multicolorCliqueRamsey (fun _ : Fin 7 ↦ 3) ≤ 12861 :=
  (multicolorCliqueRamsey_const_three_succ_le multicolorCliqueRamsey_six_three_le).trans
    (by decide)

/-- Upper bound $R_8(3) \le 102882$ deduced from $R_7(3) \le 12861$. -/
theorem multicolorCliqueRamsey_eight_three_le :
    multicolorCliqueRamsey (fun _ : Fin 8 ↦ 3) ≤ 102882 :=
  (multicolorCliqueRamsey_const_three_succ_le multicolorCliqueRamsey_seven_three_le).trans
    (by decide)

/-- Upper bound $R_9(3) \le 925931$ deduced from $R_8(3) \le 102882$. -/
theorem multicolorCliqueRamsey_nine_three_le :
    multicolorCliqueRamsey (fun _ : Fin 9 ↦ 3) ≤ 925931 :=
  (multicolorCliqueRamsey_const_three_succ_le multicolorCliqueRamsey_eight_three_le).trans
    (by decide)

/-- Sum-bound inequality $P_{10}(3) \le 9259302$ deduced from $R_9(3) \le 925931$. -/
theorem ramseySumBound_ten_three_le :
    ramseySumBound (fun _ : Fin 10 ↦ 3) ≤ 9259302 :=
  (ramseySumBound_const_three_le multicolorCliqueRamsey_nine_three_le).trans (by decide)

/-- Upper bound $R_{10}(3) \le 9259302$ deduced from $P_{10}(3) \le 9259302$. -/
theorem multicolorCliqueRamsey_ten_three_le :
    multicolorCliqueRamsey (fun _ : Fin 10 ↦ 3) ≤ 9259302 :=
  (multicolorCliqueRamsey_le_ramseySumBound (two_le_const_three 10)).trans
    ramseySumBound_ten_three_le

/-- Sum-bound inequality $P_{11}(3) \le 101852313$ deduced from $R_{10}(3) \le 9259302$. -/
theorem ramseySumBound_eleven_three_le :
    ramseySumBound (fun _ : Fin 11 ↦ 3) ≤ 101852313 :=
  (ramseySumBound_const_three_le multicolorCliqueRamsey_ten_three_le).trans (by decide)

/-- Upper bound $R_{11}(3) \le 101852313$ deduced from $P_{11}(3) \le 101852313$. -/
theorem multicolorCliqueRamsey_eleven_three_le :
    multicolorCliqueRamsey (fun _ : Fin 11 ↦ 3) ≤ 101852313 :=
  (multicolorCliqueRamsey_le_ramseySumBound (two_le_const_three 11)).trans
    ramseySumBound_eleven_three_le

end TriangleChain

/-! ### 3. Chain 2: Upper Bounds on Mixed Ramsey Numbers $R(3^m, 4)$ for $3 \le m \le 9$ -/

section MixedChain

private lemma multicolorCliqueRamsey_snoc_two_three_four_le :
    multicolorCliqueRamsey (Fin.snoc (fun _ : Fin 2 ↦ 3) 4) ≤ 30 := by
  rw [snoc_const_three_four_two]
  exact multicolorCliqueRamsey_three_three_four_le

/-- Upper bound $R(3, 3, 3, 4) \le 149$ on `Fin.snoc (fun _ : Fin 3 ↦ 3) 4`, obtained via the
even-parity refinement from $R(3, 3, 4) \le 30$ and $R_4(3) \le 62$. -/
theorem multicolorCliqueRamsey_snoc_three_three_four_le :
    multicolorCliqueRamsey (Fin.snoc (fun _ : Fin 3 ↦ 3) 4) ≤ 149 :=
  (multicolorCliqueRamsey_snoc_const_three_four_le_of_even (by decide)
    multicolorCliqueRamsey_snoc_two_three_four_le multicolorCliqueRamsey_four_three_le
    (by decide) (by decide)).trans (by decide)

/-- Explicit vector form $R(3, 3, 3, 4) \le 149$. -/
theorem multicolorCliqueRamsey_three_three_three_four_le :
    multicolorCliqueRamsey ![3, 3, 3, 4] ≤ 149 := by
  rw [← snoc_const_three_four_three]
  exact multicolorCliqueRamsey_snoc_three_three_four_le

/-- Upper bound $R(3^4, 4) \le 900$ deduced from $R(3^3, 4) \le 149$ and $R_5(3) \le 307$. -/
theorem multicolorCliqueRamsey_snoc_four_three_four_le :
    multicolorCliqueRamsey (Fin.snoc (fun _ : Fin 4 ↦ 3) 4) ≤ 900 :=
  (multicolorCliqueRamsey_snoc_const_three_four_le_of_plain
    multicolorCliqueRamsey_snoc_three_three_four_le multicolorCliqueRamsey_five_three_le).trans
    (by decide)

/-- Upper bound $R(3^5, 4) \le 6333$ deduced via the even-parity refinement from
$R(3^4, 4) \le 900$ and $R_6(3) \le 1838$. -/
theorem multicolorCliqueRamsey_snoc_five_three_four_le :
    multicolorCliqueRamsey (Fin.snoc (fun _ : Fin 5 ↦ 3) 4) ≤ 6333 :=
  (multicolorCliqueRamsey_snoc_const_three_four_le_of_even (by decide)
    multicolorCliqueRamsey_snoc_four_three_four_le multicolorCliqueRamsey_six_three_le
    (by decide) (by decide)).trans (by decide)

/-- Upper bound $R(3^6, 4) \le 50854$ deduced from $R(3^5, 4) \le 6333$ and
$R_7(3) \le 12861$. -/
theorem multicolorCliqueRamsey_snoc_six_three_four_le :
    multicolorCliqueRamsey (Fin.snoc (fun _ : Fin 6 ↦ 3) 4) ≤ 50854 :=
  (multicolorCliqueRamsey_snoc_const_three_four_le_of_plain
    multicolorCliqueRamsey_snoc_five_three_four_le multicolorCliqueRamsey_seven_three_le).trans
    (by decide)

/-- Upper bound $R(3^7, 4) \le 458853$ deduced via the even-parity refinement from
$R(3^6, 4) \le 50854$ and $R_8(3) \le 102882$. -/
theorem multicolorCliqueRamsey_snoc_seven_three_four_le :
    multicolorCliqueRamsey (Fin.snoc (fun _ : Fin 7 ↦ 3) 4) ≤ 458853 :=
  (multicolorCliqueRamsey_snoc_const_three_four_le_of_even (by decide)
    multicolorCliqueRamsey_snoc_six_three_four_le multicolorCliqueRamsey_eight_three_le
    (by decide) (by decide)).trans (by decide)

/-- Upper bound $R(3^8, 4) \le 4596748$ deduced from $R(3^7, 4) \le 458853$ and
$R_9(3) \le 925931$. -/
theorem multicolorCliqueRamsey_snoc_eight_three_four_le :
    multicolorCliqueRamsey (Fin.snoc (fun _ : Fin 8 ↦ 3) 4) ≤ 4596748 :=
  (multicolorCliqueRamsey_snoc_const_three_four_le_of_plain
    multicolorCliqueRamsey_snoc_seven_three_four_le multicolorCliqueRamsey_nine_three_le).trans
    (by decide)

/-- Upper bound $R(3^9, 4) \le 50630025$ deduced via the even-parity refinement from
$R(3^8, 4) \le 4596748$ and $R_{10}(3) \le 9259302$. -/
theorem multicolorCliqueRamsey_snoc_nine_three_four_le :
    multicolorCliqueRamsey (Fin.snoc (fun _ : Fin 9 ↦ 3) 4) ≤ 50630025 :=
  (multicolorCliqueRamsey_snoc_const_three_four_le_of_even (by decide)
    multicolorCliqueRamsey_snoc_eight_three_four_le multicolorCliqueRamsey_ten_three_le
    (by decide) (by decide)).trans (by decide)

/-- Sum-bound inequality $P(3^{10}, 4) \le 608152554$ deduced from $R(3^9, 4) \le 50630025$ and
$R_{11}(3) \le 101852313$. -/
theorem ramseySumBound_snoc_ten_three_four_le :
    ramseySumBound (Fin.snoc (fun _ : Fin 10 ↦ 3) 4) ≤ 608152554 :=
  (ramseySumBound_snoc_const_three_four_le
    multicolorCliqueRamsey_snoc_nine_three_four_le multicolorCliqueRamsey_eleven_three_le).trans
    (by decide)

end MixedChain

/-! ### 4. Eleven-Color Modulo-Three Upper Bound $R(3^{10}, 4) \le 608152553$ -/

section ElevenColorTheorem

/-- Bridging lemma identifying `Fin.snoc (fun _ : Fin 10 ↦ 3) 4` with the explicit eleven-color
tuple `![3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4]`. -/
theorem snoc_const_three_four_ten :
    Fin.snoc (fun _ : Fin 10 ↦ 3) 4 = ![3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4] := by
  ext i
  fin_cases i <;> rfl

/-- Eleven-color Ramsey upper bound $R(3, \dots, 3, 4) \le 608152553$ (with ten $3$s and one $4$),
proved by applying the modulo-three criterion at the last color when
$P(3^{10}, 4) = 608152554$. -/
theorem multicolorCliqueRamsey_ten_three_four_le :
    multicolorCliqueRamsey (Fin.snoc (fun _ : Fin 10 ↦ 3) 4) ≤ 608152553 := by
  let k : Fin 11 → ℕ := Fin.snoc (fun _ : Fin 10 ↦ 3) 4
  have hk : ∀ i, 2 ≤ k i := two_le_snoc_const_three_four 10
  have hP_le : ramseySumBound k ≤ 608152554 := ramseySumBound_snoc_ten_three_four_le
  by_cases hlt : ramseySumBound k ≤ 608152553
  · exact (multicolorCliqueRamsey_le_ramseySumBound hk).trans hlt
  · have hP_eq : ramseySumBound k = 608152554 := by omega
    have hR9_le := multicolorCliqueRamsey_snoc_nine_three_four_le
    have hR10_le := multicolorCliqueRamsey_ten_three_le
    have hP11_le := ramseySumBound_eleven_three_le
    have hR11_le_P11 :
        multicolorCliqueRamsey (fun _ : Fin 11 ↦ 3) ≤ ramseySumBound (fun _ : Fin 11 ↦ 3) :=
      multicolorCliqueRamsey_le_ramseySumBound (two_le_const_three 11)
    have hP_formula :
        ramseySumBound k =
          10 * multicolorCliqueRamsey (Fin.snoc (fun _ : Fin 9 ↦ 3) 4) +
            multicolorCliqueRamsey (fun _ : Fin 11 ↦ 3) - 9 :=
      ramseySumBound_snoc_const_three_four 9
    have hR11_eq : multicolorCliqueRamsey (fun _ : Fin 11 ↦ 3) = 101852313 := by omega
    have hP11_eq : ramseySumBound (fun _ : Fin 11 ↦ 3) = 101852313 := by omega
    have hP11_formula :
        ramseySumBound (fun _ : Fin 11 ↦ 3) =
          1 + 11 * multicolorCliqueRamsey (fun _ : Fin 10 ↦ 3) - 10 :=
      ramseySumBound_const_three 10
    have hR10_eq : multicolorCliqueRamsey (fun _ : Fin 10 ↦ 3) = 9259302 := by omega
    have hle := multicolorCliqueRamsey_le_ramseySumBound_sub_one_of_mod_three hk
      (by rw [hP_eq]; decide)
      ⟨Fin.last 10,
        by rw [show k (Fin.last 10) = 4 from Fin.snoc_last (α := fun _ ↦ ℕ) 4 _],
        by
          change multicolorCliqueRamsey (Function.update (Fin.snoc _ 4) (Fin.last 10) _) =
            ramseySumBound (Function.update (Fin.snoc _ 4) (Fin.last 10) _)
          rw [update_snoc_const_three_four_last_sub_one 10, hR11_eq, hP11_eq],
        by
          change ¬ ramseySumBound (Function.update (Fin.snoc _ 4) (Fin.last 10) _) ≡ 1 [MOD 3]
          rw [update_snoc_const_three_four_last_sub_one 10, hP11_eq]
          decide,
        by
          change ¬ multicolorCliqueRamsey
            (Function.update (Fin.snoc _ 4) (Fin.last 10) _) ≡ 1 [MOD 3]
          rw [update_snoc_const_three_four_last_sub_two 10, multicolorCliqueRamsey_snoc_two,
            hR10_eq]
          decide⟩
    rwa [hP_eq] at hle

/-- Explicit `Fin 11` vector form of the eleven-color Ramsey upper bound:
`multicolorCliqueRamsey ![3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4] ≤ 608152553`. -/
theorem multicolorCliqueRamsey_vec_ten_three_four_le :
    multicolorCliqueRamsey ![3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4] ≤ 608152553 := by
  rw [← snoc_const_three_four_ten]
  exact multicolorCliqueRamsey_ten_three_four_le

end ElevenColorTheorem

end Papers.arxiv_2603_10851
