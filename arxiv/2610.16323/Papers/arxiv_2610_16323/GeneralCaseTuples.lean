module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "A Lean formalisation of the
   disproof of Ramaekers's conjecture", arXiv:2610.16323 (v1), https://arxiv.org/abs/2610.16323v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2610_16323.Prerequisites.NumberTheory.UnitEquation.NConjecture.Conjectures
public import Papers.arxiv_2610_16323.VWPair

/-!
# General-Arity Tuple Construction and Forbidden-Factor Avoidance ($n \ge 6$)

This module formalizes the tuple parameters, algebraic zero-sum identity, and forbidden-factor
avoidance from Section 4.2 of Jeremy Tan, *A Lean formalisation of the
disproof of Ramaekers's conjecture* (`arXiv:2610.16323v1`), using
$(100 y - 2) y^5 = (x^2 + 10 y^3)^2 + (10 y - 1) x^4 + (x - y)^5 - (x + y)^5$ at
$y = 33330 \prod_{f \in F \setminus \{0\}} f$ and $x = (y + 1)^{h!}$.

## Main declarations

* `Papers.arxiv_2610_16323.GeneralCase.Y`, `Papers.arxiv_2610_16323.GeneralCase.X`,
  `Papers.arxiv_2610_16323.GeneralCase.U`, `Papers.arxiv_2610_16323.GeneralCase.VW`,
  `Papers.arxiv_2610_16323.GeneralCase.tup`, `Papers.arxiv_2610_16323.GeneralCase.sum_tup`:
  tuple parameters and zero-sum $(n + 6)$-tuple family.
* `Papers.arxiv_2610_16323.GeneralCase.le_Y`, `Papers.arxiv_2610_16323.GeneralCase.not_dvd_tup`:
  a priori bound $33330 \le Y(F)$ and avoidance of all forbidden divisors in $F$ disjoint from
  $\{0, 1, 2\}$.

## Source correspondence

* Section 4.2 (`\label{generalcase}`, lines 511–546 and 580–585 of
  `main.tex`, `arXiv:2610.16323v1`):
  * Definitions of `Y`, `X`, `U`, `VW`, and `tup` (lines 513–546):
    `Papers.arxiv_2610_16323.GeneralCase.Y`, `Papers.arxiv_2610_16323.GeneralCase.le_Y`,
    `Papers.arxiv_2610_16323.GeneralCase.X`, `Papers.arxiv_2610_16323.GeneralCase.U`,
    `Papers.arxiv_2610_16323.GeneralCase.VW`, `Papers.arxiv_2610_16323.GeneralCase.tup`,
    `Papers.arxiv_2610_16323.GeneralCase.sum_tup`.
  * Forbidden-factor avoidance (lines 580–585):
    `Papers.arxiv_2610_16323.GeneralCase.not_dvd_tup`.

## Formalization Notes

None.
-/

public section

open DiophantineQuality UniqueFactorizationMonoid

namespace Papers.arxiv_2610_16323

namespace GeneralCase

/-! ### 1. Parameters and the Zero-Sum $(n + 6)$-Tuple Family -/

/-- Auxiliary parameter $y = 33330 \prod_{f \in F \setminus \{0\}} f$, divisible by
$2, 3, 5, 11, 101$ and by every nonzero element of $F$. -/
def Y (F : Finset ℕ) : ℕ :=
  33330 * (F.erase 0).prod id

/-- Definitional unfolding of `Papers.arxiv_2610_16323.GeneralCase.Y`. -/
theorem Y_def (F : Finset ℕ) : Y F = 33330 * (F.erase 0).prod id := by
  rfl

/-- For every finset $F$, $33330 \le Y(F)$. -/
theorem le_Y (F : Finset ℕ) : 33330 ≤ Y F := by
  rw [Y_def]
  exact Nat.le_mul_of_pos_right 33330
    (Finset.prod_pos fun _ hx ↦ Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hx))

/-- `2` divides `Y F`. -/
theorem two_dvd_Y (F : Finset ℕ) : 2 ∣ Y F := by
  rw [Y_def]
  exact dvd_mul_of_dvd_left (by decide) _

/-- `3` divides `Y F`. -/
theorem three_dvd_Y (F : Finset ℕ) : 3 ∣ Y F := by
  rw [Y_def]
  exact dvd_mul_of_dvd_left (by decide) _

/-- `10` divides `Y F`. -/
theorem ten_dvd_Y (F : Finset ℕ) : 10 ∣ Y F := by
  rw [Y_def]
  exact dvd_mul_of_dvd_left (by decide) _

/-- `11` divides `Y F`. -/
theorem eleven_dvd_Y (F : Finset ℕ) : 11 ∣ Y F := by
  rw [Y_def]
  exact dvd_mul_of_dvd_left (by decide) _

/-- `101` divides `Y F`. -/
theorem oneZeroOne_dvd_Y (F : Finset ℕ) : 101 ∣ Y F := by
  rw [Y_def]
  exact dvd_mul_of_dvd_left (by decide) _

/-- Every nonzero element `f ∈ F` divides `Y F`. -/
theorem dvd_Y_of_mem {F : Finset ℕ} {f : ℕ} (hf : f ∈ F) (hf0 : f ≠ 0) : f ∣ Y F := by
  rw [Y_def]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨hf0, hf⟩)) 33330

/-- Sequence evaluation parameter $x_h = (Y(F) + 1)^{h!}$. -/
def X (F : Finset ℕ) (h : ℕ) : ℕ :=
  (Y F + 1) ^ h.factorial

/-- Definitional unfolding of `Papers.arxiv_2610_16323.GeneralCase.X`. -/
theorem X_def (F : Finset ℕ) (h : ℕ) : X F h = (Y F + 1) ^ h.factorial := by
  rfl

/-- Strict inequality `Y F < X F h`. -/
theorem Y_lt_X (F : Finset ℕ) (h : ℕ) : Y F < X F h := by
  rw [X_def]
  have h1 : Y F + 1 = (Y F + 1) ^ 1 := (pow_one _).symm
  have hle : (Y F + 1) ^ 1 ≤ (Y F + 1) ^ h.factorial :=
    Nat.pow_le_pow_right (by omega) (Nat.factorial_pos h)
  omega

/-- Positivity `0 < X F h`. -/
theorem X_pos (F : Finset ℕ) (h : ℕ) : 0 < X F h :=
  lt_of_le_of_lt (Nat.zero_le _) (Y_lt_X F h)

/-- Strict inequality `h < X F h`. -/
theorem lt_X (F : Finset ℕ) (h : ℕ) : h < X F h := by
  have hle_fac : h ≤ h.factorial := Nat.self_le_factorial h
  have hlt_two : h.factorial < 2 ^ h.factorial := Nat.lt_two_pow_self
  have htwo_le : 2 ^ h.factorial ≤ X F h := by
    rw [X_def]
    exact Nat.pow_le_pow_left (by have := le_Y F; omega) h.factorial
  omega

/-- Parity: `X F h` is odd for all `F` and `h`. -/
theorem odd_X (F : Finset ℕ) (h : ℕ) : Odd (X F h) := by
  rw [X_def]
  have hodd_base : Odd (Y F + 1) := by
    obtain ⟨k, hk⟩ := two_dvd_Y F
    exact ⟨k, by omega⟩
  exact hodd_base.pow

/-- Coprimality of `X F h` and `Y F` in `ℕ`. -/
theorem coprime_X_Y (F : Finset ℕ) (h : ℕ) : (X F h).Coprime (Y F) := by
  rw [X_def]
  exact Nat.Coprime.pow_left h.factorial (by simp [Nat.coprime_self_add_left])

/-- Coprimality of `(X F h : ℤ)` and `(Y F : ℤ)` in `ℤ`. -/
theorem isCoprime_X_Y (F : Finset ℕ) (h : ℕ) : IsCoprime (X F h : ℤ) (Y F : ℤ) :=
  (coprime_X_Y F h).isCoprime

/-- Sum of `tup n F h` over all coordinates outside the `VW` splitting pair, i.e.,
$u = (100 Y(F) - 2) Y(F)^5 + \sum_{i < n} p_i$ with seed $100 Y(F)^6$. -/
def U (n : ℕ) (F : Finset ℕ) : ℕ :=
  (100 * Y F - 2) * Y F ^ 5 + ∑ i ∈ Finset.range n, primeChain (100 * Y F ^ 6) i

/-- Definitional unfolding of `Papers.arxiv_2610_16323.GeneralCase.U`. -/
theorem U_def (n : ℕ) (F : Finset ℕ) :
    U n F = (100 * Y F - 2) * Y F ^ 5 + ∑ i ∈ Finset.range n, primeChain (100 * Y F ^ 6) i := by
  rfl

/-- Positivity of `(100 * Y F - 2) * Y F ^ 5`. -/
theorem headConst_pos (F : Finset ℕ) : 0 < (100 * Y F - 2) * Y F ^ 5 := by
  have hY := le_Y F
  exact Nat.mul_pos (by omega) (pow_pos (by omega) 5)

/-- Upper bound `(100 * Y F - 2) * Y F ^ 5 ≤ 100 * Y F ^ 6`. -/
theorem headConst_le_seed (F : Finset ℕ) : (100 * Y F - 2) * Y F ^ 5 ≤ 100 * Y F ^ 6 :=
  calc (100 * Y F - 2) * Y F ^ 5
      ≤ (100 * Y F) * Y F ^ 5 := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = 100 * Y F ^ 6 := by ring

/-- Positivity `0 < U n F`. -/
theorem U_pos (n : ℕ) (F : Finset ℕ) : 0 < U n F := by
  rw [U_def]
  exact lt_of_lt_of_le (headConst_pos F) (Nat.le_add_right _ _)

/-- The `VWPair` constructed from `u = m = U n F`. -/
def VW (n : ℕ) (F : Finset ℕ) : VWPair (U n F) (U n F) :=
  VWPair.of _ _

/-- Definitional unfolding of `Papers.arxiv_2610_16323.GeneralCase.VW`. -/
theorem VW_def (n : ℕ) (F : Finset ℕ) : VW n F = VWPair.of (U n F) (U n F) := by
  rfl

/-- The $(n + 6)$-tuple family whose tail lies in `DiophantineQuality.factorFreeTuples F (n + 6)`
and has asymptotic quality at least $5 / 4$. -/
def tup (n : ℕ) (F : Finset ℕ) (h : ℕ) (i : Fin (n + 6)) : ℤ :=
  i.addCases (fun j ↦ (primeChain (100 * Y F ^ 6) j.1 : ℤ)) fun
    | 0 => (VW n F).v
    | 1 => -((VW n F).w : ℤ)
    | 2 => ((X F h : ℤ) ^ 2 + 10 * (Y F : ℤ) ^ 3) ^ 2
    | 3 => (10 * (Y F : ℤ) - 1) * (X F h : ℤ) ^ 4
    | 4 => ((X F h : ℤ) - Y F) ^ 5
    | 5 => -((X F h : ℤ) + Y F) ^ 5

/-- Definitional unfolding of `Papers.arxiv_2610_16323.GeneralCase.tup`. -/
theorem tup_def (n : ℕ) (F : Finset ℕ) (h : ℕ) (i : Fin (n + 6)) :
    tup n F h i =
      i.addCases (fun j ↦ (primeChain (100 * Y F ^ 6) j.1 : ℤ)) fun
        | 0 => (VW n F).v
        | 1 => -((VW n F).w : ℤ)
        | 2 => ((X F h : ℤ) ^ 2 + 10 * (Y F : ℤ) ^ 3) ^ 2
        | 3 => (10 * (Y F : ℤ) - 1) * (X F h : ℤ) ^ 4
        | 4 => ((X F h : ℤ) - Y F) ^ 5
        | 5 => -((X F h : ℤ) + Y F) ^ 5 := by
  rfl

@[simp]
theorem tup_castAdd (n : ℕ) (F : Finset ℕ) (h : ℕ) (j : Fin n) :
    tup n F h (Fin.castAdd 6 j) = (primeChain (100 * Y F ^ 6) j.1 : ℤ) := by
  simp [tup_def]

@[simp]
theorem tup_natAdd_zero (n : ℕ) (F : Finset ℕ) (h : ℕ) :
    tup n F h (Fin.natAdd n 0) = (VW n F).v := by
  simp [tup_def]

@[simp]
theorem tup_natAdd_one (n : ℕ) (F : Finset ℕ) (h : ℕ) :
    tup n F h (Fin.natAdd n 1) = -((VW n F).w : ℤ) := by
  simp [tup_def]

@[simp]
theorem tup_natAdd_two (n : ℕ) (F : Finset ℕ) (h : ℕ) :
    tup n F h (Fin.natAdd n 2) = ((X F h : ℤ) ^ 2 + 10 * (Y F : ℤ) ^ 3) ^ 2 := by
  simp [tup_def]

@[simp]
theorem tup_natAdd_three (n : ℕ) (F : Finset ℕ) (h : ℕ) :
    tup n F h (Fin.natAdd n 3) = (10 * (Y F : ℤ) - 1) * (X F h : ℤ) ^ 4 := by
  simp [tup_def]

@[simp]
theorem tup_natAdd_four (n : ℕ) (F : Finset ℕ) (h : ℕ) :
    tup n F h (Fin.natAdd n 4) = ((X F h : ℤ) - Y F) ^ 5 := by
  simp [tup_def]

@[simp]
theorem tup_natAdd_five (n : ℕ) (F : Finset ℕ) (h : ℕ) :
    tup n F h (Fin.natAdd n 5) = -((X F h : ℤ) + Y F) ^ 5 := by
  simp [tup_def]

private lemma poly_head_sum_eq (x y : ℤ) :
    (x ^ 2 + 10 * y ^ 3) ^ 2 + (10 * y - 1) * x ^ 4 + (x - y) ^ 5 + -(x + y) ^ 5 =
      (100 * y - 2) * y ^ 5 := by
  ring

/-- Cast identity `(((100 * Y F - 2) * Y F ^ 5 : ℕ) : ℤ) = (100 * (Y F : ℤ) - 2) * (Y F : ℤ) ^ 5`.
-/
theorem headConst_cast (F : Finset ℕ) :
    (((100 * Y F - 2) * Y F ^ 5 : ℕ) : ℤ) = (100 * (Y F : ℤ) - 2) * (Y F : ℤ) ^ 5 := by
  have hY := le_Y F
  have h2 : 2 ≤ 100 * Y F := by omega
  rw [Nat.cast_mul, Nat.cast_sub h2]
  push_cast
  rfl

/-- Every tuple `tup n F h` has vanishing coordinate sum. -/
@[simp]
theorem sum_tup (n : ℕ) (F : Finset ℕ) (h : ℕ) :
    ∑ i, tup n F h i = 0 := by
  rw [Fin.sum_univ_add, Fin.sum_univ_six]
  simp only [tup_castAdd, tup_natAdd_zero, tup_natAdd_one, tup_natAdd_two, tup_natAdd_three,
    tup_natAdd_four, tup_natAdd_five]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (primeChain (100 * Y F ^ 6) k : ℤ)) n]
  have hvw : ((VW n F).v : ℤ) - (VW n F).w = -(U n F : ℤ) := (VW n F).sub_eq
  have hU : (U n F : ℤ) = (100 * (Y F : ℤ) - 2) * (Y F : ℤ) ^ 5 +
      ∑ i ∈ Finset.range n, (primeChain (100 * Y F ^ 6) i : ℤ) := by
    rw [U_def, Nat.cast_add, headConst_cast F]
    push_cast
    rfl
  have hpoly := poly_head_sum_eq (X F h : ℤ) (Y F : ℤ)
  linarith

/-! ### 2. Forbidden-Factor Avoidance -/

private lemma fin6_cases (r : Fin 6) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by
  rcases r with ⟨_ | _ | _ | _ | _ | _ | r, hr⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · omega

/-- Whenever $F$ is disjoint from $\{0, 1, 2\}$, no element $f \in F$ divides any coordinate of
`tup n F h` for any $h \in \mathbb{N}$. -/
theorem not_dvd_tup {n : ℕ} {F : Finset ℕ} (hF : Disjoint F {0, 1, 2}) (h : ℕ) {f : ℕ}
    (hf : f ∈ F) (i : Fin (n + 6)) : ¬(f : ℤ) ∣ tup n F h i := by
  have hf_not : f ∉ ({0, 1, 2} : Finset ℕ) := Finset.disjoint_left.mp hF hf
  have hf3 : 3 ≤ f := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hf_not
    omega
  have hY := le_Y F
  have hY_pos : 0 < Y F := by omega
  have hf_dvd_Y : f ∣ Y F := dvd_Y_of_mem hf (by omega)
  have hf_le_Y : f ≤ Y F := Nat.le_of_dvd hY_pos hf_dvd_Y
  have hy_mod : (Y F : ℤ) ≡ 0 [ZMOD (f : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hf_dvd_Y)
  have hx_mod : (X F h : ℤ) ≡ 1 [ZMOD (f : ℤ)] := by
    have hbase : (Y F : ℤ) + 1 ≡ 1 [ZMOD (f : ℤ)] := by simpa using hy_mod.add_right 1
    simpa [X_def] using hbase.pow h.factorial
  have hnot_one : ¬(f : ℤ) ∣ 1 := fun hdvd ↦ by
    have hle : f ≤ 1 := Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp hdvd)
    omega
  have hnot_neg_one : ¬(f : ℤ) ∣ (-1 : ℤ) := fun hdvd ↦ hnot_one (dvd_neg.mp hdvd)
  have hf_le_U : f ≤ U n F := by
    rw [U_def]
    have hY5 : 1 ≤ Y F ^ 5 := Nat.one_le_pow 5 (Y F) hY_pos
    have hsub : 99 * Y F ≤ 100 * Y F - 2 := by omega
    have hY_le : Y F ≤ (100 * Y F - 2) * Y F ^ 5 := by nlinarith
    exact hf_le_Y.trans (hY_le.trans (Nat.le_add_right _ _))
  refine Fin.addCases (fun j ↦ ?_) (fun r ↦ ?_) i
  · simp only [tup_castAdd, Int.natCast_dvd_natCast]
    intro hfp
    have hp_gt : 100 * Y F ^ 6 < primeChain (100 * Y F ^ 6) j.1 := lt_primeChain _ j.1
    have hf_lt_p : f < primeChain (100 * Y F ^ 6) j.1 := by
      have hY5 : 1 ≤ Y F ^ 5 := Nat.one_le_pow 5 (Y F) hY_pos
      have hpow : Y F ^ 6 = Y F * Y F ^ 5 := by ring
      nlinarith
    rcases (prime_primeChain _ j.1).eq_one_or_self_of_dvd f hfp with rfl | heq <;> omega
  · rcases fin6_cases r with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [tup_natAdd_zero]
      exact (VW n F).not_dvd_int_v hf3 hf_le_U
    · simp only [tup_natAdd_one]
      exact (VW n F).not_dvd_int_neg_w hf3 hf_le_U
    · simp only [tup_natAdd_two]
      have hcongr : ((X F h : ℤ) ^ 2 + 10 * (Y F : ℤ) ^ 3) ^ 2 ≡ 1 [ZMOD (f : ℤ)] := by
        simpa using ((hx_mod.pow 2).add ((hy_mod.pow 3).mul_left 10)).pow 2
      rwa [hcongr.dvd_iff]
    · simp only [tup_natAdd_three]
      have hcongr : (10 * (Y F : ℤ) - 1) * (X F h : ℤ) ^ 4 ≡ -1 [ZMOD (f : ℤ)] := by
        simpa using ((hy_mod.mul_left 10).sub_right 1).mul (hx_mod.pow 4)
      rwa [hcongr.dvd_iff]
    · simp only [tup_natAdd_four]
      have hcongr : ((X F h : ℤ) - Y F) ^ 5 ≡ 1 [ZMOD (f : ℤ)] := by
        simpa using (hx_mod.sub hy_mod).pow 5
      rwa [hcongr.dvd_iff]
    · simp only [tup_natAdd_five]
      have hcongr : -((X F h : ℤ) + Y F) ^ 5 ≡ -1 [ZMOD (f : ℤ)] := by
        simpa using ((hx_mod.add hy_mod).pow 5).neg
      rwa [hcongr.dvd_iff]

end GeneralCase

end Papers.arxiv_2610_16323
