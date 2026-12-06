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
import PaperLib.Combinatorics.Ramsey.TriangleSixBound
import Mathlib.Tactic.FinCases

/-!
# Three-Color Ramsey Upper Bounds for $R(4,4,4)$, $R(3,4,5)$, and $R(3,3,6)$

This module formalizes the three-color Ramsey upper bounds $R_3(4) \le 229$, $R(3,4,5) \le 157$,
and $R(3,3,6) \le 91$ from Luis Boza's paper (`arXiv:2603.10851v1`), together with the
supporting intermediate bounds $R(3,4,4) \le 77$ and $R(3,3,5) \le 57$. All deductions and the
two-color upper bound $R(3,6) \le 18$ (`SimpleGraph.cliqueRamsey_three_six_le`) run under
standard Lean axioms, while using the published computer-assisted bounds
`PaperLib.SimpleGraph.cliqueRamsey_four_five_le` ($R(4,5) \le 25$, McKay–Radziszowski 1995) and
`PaperLib.SimpleGraph.multicolorCliqueRamsey_three_three_four_le` ($R(3,3,4) \le 30$,
Codish–Frank–Itzhakov–Miller 2016) from `PaperLib.Combinatorics.Ramsey.ExactBoundsPillars`:

1. **Intermediate three-color bounds**: evaluates `ramseySumBound ![3, 4, 4]` and
   `ramseySumBound ![3, 3, 5]` to obtain `multicolorCliqueRamsey ![3, 4, 4] ≤ 77` and
   `multicolorCliqueRamsey ![3, 3, 5] ≤ 57`.
2. **Symmetric bound $R_3(4) \le 229$**: establishes `ramseySumBound (fun _ : Fin 3 ↦ 4) ≤ 230`
   and applies `multicolorCliqueRamsey_le_ramseySumBound_sub_one_of_mod_three` at `i₀ = 0` when
   `ramseySumBound = 230` (on both `fun _ : Fin 3 ↦ 4` and `![4, 4, 4]`).
3. **Asymmetric bound $R(3,4,5) \le 157$**: establishes `ramseySumBound ![3, 4, 5] ≤ 158` and
   applies `multicolorCliqueRamsey_le_ramseySumBound_sub_one_of_mod_three` at `i₀ = 1` when
   `ramseySumBound = 158`.
4. **Triangle-six bound $R(3,3,6) \le 91$**: combines `SimpleGraph.cliqueRamsey_three_six_le`
   ($R(3,6) \le 18$) with $R(3,3,5) \le 57$ to get `ramseySumBound ![3, 3, 6] ≤ 92`, then
   applies `multicolorCliqueRamsey_le_ramseySumBound_sub_one_of_mod_three` at `i₀ = 2` when
   `ramseySumBound = 92`.

## Main declarations

- `Papers.arxiv_2603_10851.ramseySumBound_three_four_four_eq`,
  `Papers.arxiv_2603_10851.multicolorCliqueRamsey_three_four_four_le`: evaluation of
  $P(3, 4, 4)$ and bound $R(3, 4, 4) \le 77$.
- `Papers.arxiv_2603_10851.ramseySumBound_three_three_five_eq`,
  `Papers.arxiv_2603_10851.multicolorCliqueRamsey_three_three_five_le`: evaluation of
  $P(3, 3, 5)$ and bound $R(3, 3, 5) \le 57$.
- `Papers.arxiv_2603_10851.multicolorCliqueRamsey_four_four_four_le`,
  `Papers.arxiv_2603_10851.multicolorCliqueRamsey_vec_four_four_four_le`: upper bound
  $R_3(4) = R(4, 4, 4) \le 229$.
- `Papers.arxiv_2603_10851.multicolorCliqueRamsey_three_four_five_le`: upper bound
  $R(3, 4, 5) \le 157$.
- `Papers.arxiv_2603_10851.multicolorCliqueRamsey_three_three_six_le`: upper bound
  $R(3, 3, 6) \le 91$.

## Source correspondence

Corresponds to the three-color intermediate and main results in Sections 1 and 2 of
`UpperBoundsClassicalRamsey.tex` (`arXiv:2603.10851v1`):
- Introductory upper bounds (lines 98–100):
  `multicolorCliqueRamsey_three_four_four_le`,
  `multicolorCliqueRamsey_three_three_five_le`,
  `ramseySumBound_four_four_four_le`.
- `\label{t1}` (Theorem 2.2, lines 196–205):
  `multicolorCliqueRamsey_four_four_four_le`,
  `multicolorCliqueRamsey_vec_four_four_four_le`.
- `\label{t2}` (Theorem 2.3, lines 207–219):
  `multicolorCliqueRamsey_three_four_five_le`.
- `\label{t3}` (Theorem 2.4, lines 221–233):
  `multicolorCliqueRamsey_three_three_six_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_10851

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Intermediate Three-Color Bounds $R(3,4,4) \le 77$ and $R(3,3,5) \le 57$ -/

section IntermediateBounds

private lemma two_le_fin3 {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    ∀ i : Fin 3, 2 ≤ ![a, b, c] i := by
  intro i
  fin_cases i <;> assumption

private lemma one_le_multicolor_three_four_four :
    1 ≤ multicolorCliqueRamsey ![3, 4, 4] :=
  one_le_multicolorCliqueRamsey fun i ↦ by fin_cases i <;> decide

private lemma one_le_multicolor_three_three_five :
    1 ≤ multicolorCliqueRamsey ![3, 3, 5] :=
  one_le_multicolorCliqueRamsey fun i ↦ by fin_cases i <;> decide

private lemma ramsey_two_four_four_eq : multicolorCliqueRamsey ![2, 4, 4] = 18 := by
  rw [multicolorCliqueRamsey_fin_three_two_left, cliqueRamsey_four_four]

private lemma ramsey_two_three_five_eq : multicolorCliqueRamsey ![2, 3, 5] = 14 := by
  rw [multicolorCliqueRamsey_fin_three_two_left, cliqueRamsey_three_five]

private lemma ramsey_three_two_five_eq : multicolorCliqueRamsey ![3, 2, 5] = 14 := by
  rw [multicolorCliqueRamsey_fin_three_two_mid, cliqueRamsey_three_five]

private lemma ramsey_two_four_five_le : multicolorCliqueRamsey ![2, 4, 5] ≤ 25 := by
  rw [multicolorCliqueRamsey_fin_three_two_left]
  exact cliqueRamsey_four_five_le

private lemma ramsey_two_three_six_le : multicolorCliqueRamsey ![2, 3, 6] ≤ 18 := by
  rw [multicolorCliqueRamsey_fin_three_two_left]
  exact cliqueRamsey_three_six_le

private lemma ramsey_three_two_six_le : multicolorCliqueRamsey ![3, 2, 6] ≤ 18 := by
  rw [multicolorCliqueRamsey_fin_three_two_mid]
  exact cliqueRamsey_three_six_le

/-- Exact formula for $P(3, 4, 4)$: `ramseySumBound ![3, 4, 4] = 17 + 2 * R(3, 3, 4)`. -/
theorem ramseySumBound_three_four_four_eq :
    ramseySumBound ![3, 4, 4] = 17 + 2 * multicolorCliqueRamsey ![3, 3, 4] := by
  rw [ramseySumBound_fin_three]
  have h1 : multicolorCliqueRamsey ![3 - 1, 4, 4] = 18 := by
    simpa using ramsey_two_four_four_eq
  have h2 : multicolorCliqueRamsey ![3, 4 - 1, 4] = multicolorCliqueRamsey ![3, 3, 4] := rfl
  have h3 : multicolorCliqueRamsey ![3, 4, 4 - 1] = multicolorCliqueRamsey ![3, 3, 4] :=
    (multicolorCliqueRamsey_fin_three_swap_one_two 3 3 4).symm
  rw [h1, h2, h3]
  omega

/-- Upper bound $R(3, 4, 4) \le 77$ via `ramseySumBound ![3, 4, 4] ≤ 77`. -/
theorem multicolorCliqueRamsey_three_four_four_le :
    multicolorCliqueRamsey ![3, 4, 4] ≤ 77 := by
  have hP : ramseySumBound ![3, 4, 4] ≤ 77 := by
    rw [ramseySumBound_three_four_four_eq]
    have h334 := multicolorCliqueRamsey_three_three_four_le
    omega
  have hk₃ : ∀ i : Fin 3, 2 ≤ ![3, 4, 4] i := two_le_fin3 (by omega) (by omega) (by omega)
  exact (multicolorCliqueRamsey_le_ramseySumBound hk₃).trans hP

/-- Symmetry variant $R(4, 3, 4) \le 77$. -/
theorem multicolorCliqueRamsey_four_three_four_le :
    multicolorCliqueRamsey ![4, 3, 4] ≤ 77 := by
  rw [multicolorCliqueRamsey_fin_three_swap_zero_one]
  exact multicolorCliqueRamsey_three_four_four_le

/-- Symmetry variant $R(4, 4, 3) \le 77$. -/
theorem multicolorCliqueRamsey_four_four_three_le :
    multicolorCliqueRamsey ![4, 4, 3] ≤ 77 := by
  rw [multicolorCliqueRamsey_fin_three_swap_zero_two]
  exact multicolorCliqueRamsey_three_four_four_le

/-- Exact formula for $P(3, 3, 5)$: `ramseySumBound ![3, 3, 5] = 27 + R(3, 3, 4)`. -/
theorem ramseySumBound_three_three_five_eq :
    ramseySumBound ![3, 3, 5] = 27 + multicolorCliqueRamsey ![3, 3, 4] := by
  rw [ramseySumBound_fin_three]
  have h1 : multicolorCliqueRamsey ![3 - 1, 3, 5] = 14 := by
    simpa using ramsey_two_three_five_eq
  have h2 : multicolorCliqueRamsey ![3, 3 - 1, 5] = 14 := by
    simpa using ramsey_three_two_five_eq
  have h3 : multicolorCliqueRamsey ![3, 3, 5 - 1] = multicolorCliqueRamsey ![3, 3, 4] := rfl
  rw [h1, h2, h3]
  omega

/-- Upper bound $R(3, 3, 5) \le 57$ via `ramseySumBound ![3, 3, 5] ≤ 57`. -/
theorem multicolorCliqueRamsey_three_three_five_le :
    multicolorCliqueRamsey ![3, 3, 5] ≤ 57 := by
  have hP : ramseySumBound ![3, 3, 5] ≤ 57 := by
    rw [ramseySumBound_three_three_five_eq]
    have h334 := multicolorCliqueRamsey_three_three_four_le
    omega
  have hk₃ : ∀ i : Fin 3, 2 ≤ ![3, 3, 5] i := two_le_fin3 (by omega) (by omega) (by omega)
  exact (multicolorCliqueRamsey_le_ramseySumBound hk₃).trans hP

end IntermediateBounds

/-! ### 2. Three-Color Upper Bound $R_3(4) \le 229$ -/

section BoundFourFourFour

/-- Sum bound $P_3(4) \le 230$ on `fun _ : Fin 3 ↦ 4`. -/
theorem ramseySumBound_four_four_four_le :
    ramseySumBound (fun _ : Fin 3 ↦ 4) ≤ 230 := by
  have hconst := ramseySumBound_const 2 4
  have hcons : Fin.cons (4 - 1) (fun _ : Fin 2 ↦ 4) = ![3, 4, 4] := by
    ext i
    fin_cases i <;> rfl
  rw [hconst, hcons]
  have h344 := multicolorCliqueRamsey_three_four_four_le
  omega

/-- Symmetric three-color Ramsey upper bound $R_3(4) \le 229$ on `fun _ : Fin 3 ↦ 4`, proved by
applying the modulo-three criterion at `i₀ = 0` when $P_3(4) = 230$. -/
theorem multicolorCliqueRamsey_four_four_four_le :
    multicolorCliqueRamsey (fun _ : Fin 3 ↦ 4) ≤ 229 := by
  let k : Fin 3 → ℕ := fun _ ↦ 4
  have hk : ∀ i, 2 ≤ k i := fun _ ↦ by decide
  have hconst : ramseySumBound k = 3 * multicolorCliqueRamsey ![3, 4, 4] - 1 := by
    have hc := ramseySumBound_const 2 4
    have hcons : Fin.cons (4 - 1) (fun _ : Fin 2 ↦ 4) = ![3, 4, 4] := by
      ext i; fin_cases i <;> rfl
    have h1 := one_le_multicolor_three_four_four
    change ramseySumBound k =
        1 + 3 * multicolorCliqueRamsey (Fin.cons (4 - 1) (fun _ : Fin 2 ↦ 4)) - 2 at hc
    rw [hcons] at hc
    omega
  have h344_le := multicolorCliqueRamsey_three_four_four_le
  have h334_le := multicolorCliqueRamsey_three_three_four_le
  by_cases hlt : ramseySumBound k ≤ 229
  · exact (multicolorCliqueRamsey_le_ramseySumBound hk).trans hlt
  · have hP_eq : ramseySumBound k = 230 := by omega
    have h344_eq : multicolorCliqueRamsey ![3, 4, 4] = 77 := by omega
    have hR_le_P : multicolorCliqueRamsey ![3, 4, 4] ≤ ramseySumBound ![3, 4, 4] :=
      multicolorCliqueRamsey_le_ramseySumBound (two_le_fin3 (by omega) (by omega) (by omega))
    have hP344_le : ramseySumBound ![3, 4, 4] ≤ 77 := by
      rw [ramseySumBound_three_four_four_eq]; omega
    have hP344_eq : ramseySumBound ![3, 4, 4] = 77 := by omega
    have hu1 : Function.update k 0 (k 0 - 1) = ![3, 4, 4] := by
      ext i; fin_cases i <;> rfl
    have hu2 : Function.update k 0 (k 0 - 2) = ![2, 4, 4] := by
      ext i; fin_cases i <;> rfl
    have hle := multicolorCliqueRamsey_le_ramseySumBound_sub_one_of_mod_three hk
      (by rw [hP_eq]; decide)
      ⟨0, by decide,
        by rw [hu1, h344_eq, hP344_eq],
        by rw [hu1, hP344_eq]; decide,
        by rw [hu2, ramsey_two_four_four_eq]; decide⟩
    rwa [hP_eq] at hle

/-- Explicit `Fin 3` vector form of the upper bound $R(4, 4, 4) \le 229$. -/
theorem multicolorCliqueRamsey_vec_four_four_four_le :
    multicolorCliqueRamsey ![4, 4, 4] ≤ 229 := by
  have hfun : (![4, 4, 4] : Fin 3 → ℕ) = fun _ : Fin 3 ↦ 4 := by
    ext i; fin_cases i <;> rfl
  rw [hfun]
  exact multicolorCliqueRamsey_four_four_four_le

end BoundFourFourFour

/-! ### 3. Three-Color Upper Bound $R(3,4,5) \le 157$ -/

section BoundThreeFourFive

/-- Sum-bound inequality $P(3, 4, 5) \le 158$. -/
theorem ramseySumBound_three_four_five_le :
    ramseySumBound ![3, 4, 5] ≤ 158 := by
  rw [ramseySumBound_fin_three]
  have h1 : multicolorCliqueRamsey ![3 - 1, 4, 5] ≤ 25 := by simpa using ramsey_two_four_five_le
  have h2 : multicolorCliqueRamsey ![3, 4 - 1, 5] ≤ 57 := by
    simpa using multicolorCliqueRamsey_three_three_five_le
  have h3 : multicolorCliqueRamsey ![3, 4, 5 - 1] ≤ 77 := by
    simpa using multicolorCliqueRamsey_three_four_four_le
  omega

/-- Asymmetric three-color Ramsey upper bound $R(3, 4, 5) \le 157$, proved by applying the
modulo-three criterion at the middle coordinate `i₀ = 1` when $P(3, 4, 5) = 158$. -/
theorem multicolorCliqueRamsey_three_four_five_le :
    multicolorCliqueRamsey ![3, 4, 5] ≤ 157 := by
  let k : Fin 3 → ℕ := ![3, 4, 5]
  have hk : ∀ i, 2 ≤ k i := two_le_fin3 (by omega) (by omega) (by omega)
  have hP_le : ramseySumBound k ≤ 158 := ramseySumBound_three_four_five_le
  by_cases hlt : ramseySumBound k ≤ 157
  · exact (multicolorCliqueRamsey_le_ramseySumBound hk).trans hlt
  · have hP_eq : ramseySumBound k = 158 := by omega
    have hP_formula : ramseySumBound k =
        multicolorCliqueRamsey ![2, 4, 5] + multicolorCliqueRamsey ![3, 3, 5] +
          multicolorCliqueRamsey ![3, 4, 4] - 1 := by
      simp [k]
    have h245_le := ramsey_two_four_five_le
    have h335_le := multicolorCliqueRamsey_three_three_five_le
    have h344_le := multicolorCliqueRamsey_three_four_four_le
    have h335_eq : multicolorCliqueRamsey ![3, 3, 5] = 57 := by omega
    have hR_le_P : multicolorCliqueRamsey ![3, 3, 5] ≤ ramseySumBound ![3, 3, 5] :=
      multicolorCliqueRamsey_le_ramseySumBound (two_le_fin3 (by omega) (by omega) (by omega))
    have h334_le := multicolorCliqueRamsey_three_three_four_le
    have hP335_le : ramseySumBound ![3, 3, 5] ≤ 57 := by
      rw [ramseySumBound_three_three_five_eq]; omega
    have hP335_eq : ramseySumBound ![3, 3, 5] = 57 := by omega
    have hu1 : Function.update k 1 (k 1 - 1) = ![3, 3, 5] := by
      ext i; fin_cases i <;> rfl
    have hu2 : Function.update k 1 (k 1 - 2) = ![3, 2, 5] := by
      ext i; fin_cases i <;> rfl
    have hle := multicolorCliqueRamsey_le_ramseySumBound_sub_one_of_mod_three hk
      (by rw [hP_eq]; decide)
      ⟨1, by decide,
        by rw [hu1, h335_eq, hP335_eq],
        by rw [hu1, hP335_eq]; decide,
        by rw [hu2, ramsey_three_two_five_eq]; decide⟩
    rwa [hP_eq] at hle

end BoundThreeFourFive

/-! ### 4. Three-Color Upper Bound $R(3,3,6) \le 91$ -/

section BoundThreeThreeSix

/-- Sum-bound inequality $P(3, 3, 6) \le 92$ derived from $R(3, 6) \le 18$ and
$R(3, 3, 5) \le 57$. -/
theorem ramseySumBound_three_three_six_le :
    ramseySumBound ![3, 3, 6] ≤ 92 := by
  rw [ramseySumBound_fin_three]
  have h1 : multicolorCliqueRamsey ![3 - 1, 3, 6] ≤ 18 := by simpa using ramsey_two_three_six_le
  have h2 : multicolorCliqueRamsey ![3, 3 - 1, 6] ≤ 18 := by simpa using ramsey_three_two_six_le
  have h3 : multicolorCliqueRamsey ![3, 3, 6 - 1] ≤ 57 := by
    simpa using multicolorCliqueRamsey_three_three_five_le
  omega

/-- Asymmetric three-color Ramsey upper bound $R(3, 3, 6) \le 91$, proved by applying the
modulo-three criterion at `i₀ = 2` when $P(3, 3, 6) = 92$. -/
theorem multicolorCliqueRamsey_three_three_six_le :
    multicolorCliqueRamsey ![3, 3, 6] ≤ 91 := by
  let k : Fin 3 → ℕ := ![3, 3, 6]
  have hk : ∀ i, 2 ≤ k i := two_le_fin3 (by omega) (by omega) (by omega)
  have hP_le : ramseySumBound k ≤ 92 := ramseySumBound_three_three_six_le
  by_cases hlt : ramseySumBound k ≤ 91
  · exact (multicolorCliqueRamsey_le_ramseySumBound hk).trans hlt
  · have hP_eq : ramseySumBound k = 92 := by omega
    have hP_formula : ramseySumBound k =
        multicolorCliqueRamsey ![2, 3, 6] + multicolorCliqueRamsey ![3, 2, 6] +
          multicolorCliqueRamsey ![3, 3, 5] - 1 := by
      simp [k]
    have h236_le := ramsey_two_three_six_le
    have h326_le := ramsey_three_two_six_le
    have h335_le := multicolorCliqueRamsey_three_three_five_le
    have h335_eq : multicolorCliqueRamsey ![3, 3, 5] = 57 := by omega
    have hR_le_P : multicolorCliqueRamsey ![3, 3, 5] ≤ ramseySumBound ![3, 3, 5] :=
      multicolorCliqueRamsey_le_ramseySumBound (two_le_fin3 (by omega) (by omega) (by omega))
    have h334_le := multicolorCliqueRamsey_three_three_four_le
    have hP335_le : ramseySumBound ![3, 3, 5] ≤ 57 := by
      rw [ramseySumBound_three_three_five_eq]; omega
    have hP335_eq : ramseySumBound ![3, 3, 5] = 57 := by omega
    have h334_eq : multicolorCliqueRamsey ![3, 3, 4] = 30 := by
      rw [ramseySumBound_three_three_five_eq] at hP335_eq; omega
    have hu1 : Function.update k 2 (k 2 - 1) = ![3, 3, 5] := by
      ext i; fin_cases i <;> rfl
    have hu2 : Function.update k 2 (k 2 - 2) = ![3, 3, 4] := by
      ext i; fin_cases i <;> rfl
    have hle := multicolorCliqueRamsey_le_ramseySumBound_sub_one_of_mod_three hk
      (by rw [hP_eq]; decide)
      ⟨2, by decide,
        by rw [hu1, h335_eq, hP335_eq],
        by rw [hu1, hP335_eq]; decide,
        by rw [hu2, h334_eq]; decide⟩
    rwa [hP_eq] at hle

end BoundThreeThreeSix

end Papers.arxiv_2603_10851
