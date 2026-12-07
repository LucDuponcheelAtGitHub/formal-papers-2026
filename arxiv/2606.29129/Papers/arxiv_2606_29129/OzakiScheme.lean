module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shota Kawakami, Daisuke Takahashi,
   "Improved Scaling for Fast Mode of Ozaki Scheme II", arXiv:2606.29129 (v2),
   https://arxiv.org/abs/2606.29129. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29129.Basic
public import Mathlib.Data.Nat.GCD.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ozaki Scheme II: Chinese Remainder Recovery, Accurate Mode, and Fast Mode

This module formalizes Section 2.2 and Section 2.3 of Kawakami and Takahashi, *Improved Scaling for
Fast Mode of Ozaki Scheme II* (`arXiv:2606.29129v2`), covering the Chinese remainder theorem
reconstruction, Steps 1–4 of Ozaki Scheme II, the CRT uniqueness condition, accurate mode scaling
via auxiliary INT8 matrix multiplication, and fast mode scaling via the Cauchy–Schwarz inequality.

## Main declarations

- `Papers.arxiv_2606_29129.os2ModulusProduct`, `Papers.arxiv_2606_29129.os2Cofactor`,
  `Papers.arxiv_2606_29129.os2ModularInverse`,
  `Papers.arxiv_2606_29129.chinese_remainder_theorem`.
- `Papers.arxiv_2606_29129.os2ScaleLeft`, `Papers.arxiv_2606_29129.os2ScaleRight`,
  `Papers.arxiv_2606_29129.os2Condition`, `Papers.arxiv_2606_29129.os2CPrime`,
  `Papers.arxiv_2606_29129.os2CDoublePrime`, `Papers.arxiv_2606_29129.os2Rescale`,
  `Papers.arxiv_2606_29129.os2CDoublePrime_eq_mul_of_os2Condition`.
- `Papers.arxiv_2606_29129.accuInt8Left`, `Papers.arxiv_2606_29129.accuInt8Right`,
  `Papers.arxiv_2606_29129.accuInt8Left_bounds`, `Papers.arxiv_2606_29129.accuMu`,
  `Papers.arxiv_2606_29129.accuNu`, `Papers.arxiv_2606_29129.accuMode_os2Condition`,
  `Papers.arxiv_2606_29129.accuMode_eqs8_9_literal_sign_counterexample`.
- `Papers.arxiv_2606_29129.pPrimeFast`, `Papers.arxiv_2606_29129.fastModeMu`,
  `Papers.arxiv_2606_29129.fastModeNu`, `Papers.arxiv_2606_29129.algFastModeExp`,
  `Papers.arxiv_2606_29129.algFastModeExp_eq_fastModeExp_of_mul_eq`,
  `Papers.arxiv_2606_29129.two_mul_sum_abs_mul_le_cauchySchwarz`.

## Source correspondence

- Section 2.2:
  - Theorem 1 (Chinese remainder theorem): `chinese_remainder_theorem`.
  - Steps 1–4, Equations (1)–(3):
    `os2ScaleLeft`, `os2ScaleRight`, `os2Condition`, `os2CPrime`, `os2CDoublePrime`, `os2Rescale`,
    `os2CDoublePrime_eq_mul_of_os2Condition`.
- Section 2.3:
  - Accurate mode (Equations (4)–(9)): `accuPrimeLeft`,
    `accuPrimeRight`, `accuInt8Left`, `accuInt8Right`, `accuInt8Left_bounds`, `accuMu`, `accuNu`,
    `accuMode_os2Condition`, `accuMode_eqs8_9_literal_sign_counterexample`.
  - Fast mode (Equations (10)–(12), Algorithm 1): `pPrimeFast`, `fastModeMu`,
    `fastModeNu`, `algFastModeExp`, `algFastModeExp_eq_fastModeExp_of_mul_eq`,
    `two_mul_sum_abs_mul_le_cauchySchwarz`.
-/

public section

namespace Papers.arxiv_2606_29129

open FloatingPoint Function Matrix

private lemma intModEq_sum {α : Type*} (s : Finset α) (f g : α → ℤ) (m : ℤ)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-! ### Chinese Remainder Theorem and Ozaki Scheme II Steps 1–4 -/

section ChineseRemainder

variable {ι : Type*} [Fintype ι]

/-- Product of moduli `P := ∏ i, p_i`. -/
@[expose] def os2ModulusProduct (p : ι → ℕ) : ℕ := ∏ i : ι, p i

theorem os2ModulusProduct_def (p : ι → ℕ) : os2ModulusProduct p = ∏ i : ι, p i := by rfl

theorem os2ModulusProduct_pos {p : ι → ℕ} (hp : ∀ i, 2 ≤ p i) : 0 < os2ModulusProduct p :=
  Finset.prod_pos (fun i _ ↦ by have := hp i; omega)

theorem two_le_os2ModulusProduct [Nonempty ι] {p : ι → ℕ} (hp : ∀ i, 2 ≤ p i) :
    2 ≤ os2ModulusProduct p := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hsplit : os2ModulusProduct p = p i₀ * ∏ j ∈ Finset.univ.erase i₀, p j :=
    (Finset.mul_prod_erase Finset.univ p (Finset.mem_univ i₀)).symm
  have hrest : 1 ≤ ∏ j ∈ Finset.univ.erase i₀, p j :=
    Finset.one_le_prod (fun j _ ↦ by have := hp j; omega)
  have hi₀ := hp i₀
  nlinarith

/-- Cofactor `P_i := P / p_i`. -/
def os2Cofactor (p : ι → ℕ) (i : ι) : ℕ := os2ModulusProduct p / p i

theorem os2Cofactor_def (p : ι → ℕ) (i : ι) : os2Cofactor p i = os2ModulusProduct p / p i := by rfl

theorem os2Cofactor_eq_prod_erase [DecidableEq ι] {p : ι → ℕ} (hp : ∀ i, 2 ≤ p i) (i : ι) :
    os2Cofactor p i = ∏ j ∈ Finset.univ.erase i, p j := by
  have hipos : 0 < p i := by have := hp i; omega
  have hsplit : os2ModulusProduct p = p i * ∏ j ∈ Finset.univ.erase i, p j :=
    (Finset.mul_prod_erase Finset.univ p (Finset.mem_univ i)).symm
  rw [os2Cofactor_def, hsplit, Nat.mul_div_cancel_left _ hipos]

theorem os2Cofactor_mul_modulus {p : ι → ℕ} (hp : ∀ i, 2 ≤ p i) (i : ι) :
    os2Cofactor p i * p i = os2ModulusProduct p := by
  classical
  rw [os2Cofactor_eq_prod_erase hp i, mul_comm]
  exact Finset.mul_prod_erase Finset.univ p (Finset.mem_univ i)

theorem os2Cofactor_coprime_modulus {p : ι → ℕ} (hp : ∀ i, 2 ≤ p i)
    (hcop : Pairwise (Nat.Coprime on p)) (i : ι) :
    Nat.Coprime (os2Cofactor p i) (p i) := by
  classical
  rw [os2Cofactor_eq_prod_erase hp i]
  exact Nat.Coprime.prod_left (fun j hj ↦ hcop (Finset.ne_of_mem_erase hj))

/-- Constructive modular inverse `q_i := P_i⁻¹ mod p_i` via Bézout's identity. -/
def os2ModularInverse (p : ι → ℕ) (i : ι) : ℤ :=
  Nat.gcdA (os2Cofactor p i) (p i)

theorem os2ModularInverse_def (p : ι → ℕ) (i : ι) :
    os2ModularInverse p i = Nat.gcdA (os2Cofactor p i) (p i) := by rfl

theorem os2Cofactor_mul_modularInverse_modEq {p : ι → ℕ} (hp : ∀ i, 2 ≤ p i)
    (hcop : Pairwise (Nat.Coprime on p)) (i : ι) :
    (os2Cofactor p i : ℤ) * os2ModularInverse p i ≡ 1 [ZMOD (p i : ℤ)] := by
  have hg : Nat.gcd (os2Cofactor p i) (p i) = 1 := os2Cofactor_coprime_modulus hp hcop i
  have hbez := Nat.gcd_eq_gcd_ab (os2Cofactor p i) (p i)
  rw [hg, Nat.cast_one] at hbez
  rw [os2ModularInverse_def, Int.modEq_iff_dvd]
  exact ⟨Nat.gcdB (os2Cofactor p i) (p i), by linarith⟩

/-- **Chinese Remainder Theorem** (Theorem 1 in `main.tex`): for pairwise coprime moduli
`p_1, …, p_N ≥ 2` with `P = ∏ p_i`, `P_i = P / p_i`, and `P_i q_i ≡ 1 (mod p_i)`, every `x : ℤ`
satisfies `x ≡ ∑ i, P_i q_i (x mod p_i) (mod P)`. -/
theorem chinese_remainder_theorem {p : ι → ℕ} (hp : ∀ i, 2 ≤ p i)
    (hcop : Pairwise (Nat.Coprime on p)) {q : ι → ℤ}
    (hq : ∀ i, (os2Cofactor p i : ℤ) * q i ≡ 1 [ZMOD (p i : ℤ)]) (x : ℤ) :
    x ≡ ∑ i : ι, (os2Cofactor p i : ℤ) * q i * (x % (p i : ℤ))
      [ZMOD (os2ModulusProduct p : ℤ)] := by
  classical
  rw [Int.modEq_iff_dvd]
  have hprod_cast : ((os2ModulusProduct p : ℕ) : ℤ) = ∏ j : ι, (p j : ℤ) := by
    rw [os2ModulusProduct_def, Nat.cast_prod]
  rw [hprod_cast]
  refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ ?_) (fun j _ ↦ ?_)
  · exact Nat.isCoprime_iff_coprime.mpr (hcop hij)
  · rw [← Int.modEq_iff_dvd]
    have hsum_mod : (∑ i : ι, (os2Cofactor p i : ℤ) * q i * (x % (p i : ℤ))) ≡
        (os2Cofactor p j : ℤ) * q j * (x % (p j : ℤ)) [ZMOD (p j : ℤ)] := by
      have hsingle : (os2Cofactor p j : ℤ) * q j * (x % (p j : ℤ)) =
          ∑ i : ι, if i = j then (os2Cofactor p i : ℤ) * q i * (x % (p i : ℤ)) else 0 := by
        simp
      rw [hsingle]
      refine intModEq_sum Finset.univ _ _ (p j : ℤ) fun i _ ↦ ?_
      split_ifs with hij
      · subst hij; rfl
      · rw [Int.modEq_zero_iff_dvd]
        have hdvd_nat : p j ∣ os2Cofactor p i := by
          rw [os2Cofactor_eq_prod_erase hp i]
          exact Finset.dvd_prod_of_mem p (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hdvd_nat) _) _
    have hterm_mod : (os2Cofactor p j : ℤ) * q j * (x % (p j : ℤ)) ≡ x [ZMOD (p j : ℤ)] := by
      calc (os2Cofactor p j : ℤ) * q j * (x % (p j : ℤ))
          ≡ 1 * (x % (p j : ℤ)) [ZMOD (p j : ℤ)] := (hq j).mul_right _
        _ = x % (p j : ℤ) := one_mul _
        _ ≡ x [ZMOD (p j : ℤ)] := Int.mod_modEq x (p j : ℤ)
    exact (hsum_mod.trans hterm_mod).symm

end ChineseRemainder

/-! ### Ozaki Scheme II Matrix Scaling, CRT Condition, and Exact Recovery -/

section OzakiSteps

variable {ι m k n : Type*}

/-- Step 2 left integer scaling: `A'_{i,h} := trunc(μ_i * A_{i,h})`. -/
noncomputable def os2ScaleLeft (μ : m → ℝ) (A : Matrix m k ℝ) : Matrix m k ℤ :=
  Matrix.of fun i h ↦ truncTowardZero (μ i * A i h)

theorem os2ScaleLeft_def (μ : m → ℝ) (A : Matrix m k ℝ) :
    os2ScaleLeft μ A = Matrix.of fun i h ↦ truncTowardZero (μ i * A i h) := by rfl

@[simp, grind =] theorem os2ScaleLeft_apply (μ : m → ℝ) (A : Matrix m k ℝ) (i : m) (h : k) :
    os2ScaleLeft μ A i h = truncTowardZero (μ i * A i h) := by rfl

/-- Step 2 right integer scaling: `B'_{h,j} := trunc(ν_j * B_{h,j})`. -/
noncomputable def os2ScaleRight (ν : n → ℝ) (B : Matrix k n ℝ) : Matrix k n ℤ :=
  Matrix.of fun h j ↦ truncTowardZero (ν j * B h j)

theorem os2ScaleRight_def (ν : n → ℝ) (B : Matrix k n ℝ) :
    os2ScaleRight ν B = Matrix.of fun h j ↦ truncTowardZero (ν j * B h j) := by rfl

@[simp, grind =] theorem os2ScaleRight_apply (ν : n → ℝ) (B : Matrix k n ℝ) (h : k) (j : n) :
    os2ScaleRight ν B h j = truncTowardZero (ν j * B h j) := by rfl

/-- CRT uniqueness condition (Equation (1), `main.tex:162`):
`∑_h |A'_{i,h}| |B'_{h,j}| < P / 2` for all `i, j`, written integer-exactly as
`2 * ∑_h |A'_{i,h}| |B'_{h,j}| < P`. -/
@[expose] def os2Condition [Fintype k] (P : ℕ) (A' : Matrix m k ℤ) (B' : Matrix k n ℤ) : Prop :=
  ∀ i j, 2 * ∑ h : k, |A' i h| * |B' h j| < (P : ℤ)

theorem os2Condition_def [Fintype k] (P : ℕ) (A' : Matrix m k ℤ) (B' : Matrix k n ℤ) :
    os2Condition P A' B' = ∀ i j, 2 * ∑ h : k, |A' i h| * |B' h j| < (P : ℤ) := by rfl

/-- Step 3 accumulated modular product (Equation (2), `main.tex:167`):
`C' := ∑_i P_i q_i • (rmod(A', p_i) * rmod(B', p_i))`. -/
noncomputable def os2CPrime [Fintype ι] [Fintype k]
    (p : ι → ℕ) (q : ι → ℤ) (A' : Matrix m k ℤ) (B' : Matrix k n ℤ) : Matrix m n ℤ :=
  ∑ i : ι, ((os2Cofactor p i : ℤ) * q i) •
    (rmodMatrix A' (p i : ℤ) * rmodMatrix B' (p i : ℤ))

theorem os2CPrime_def [Fintype ι] [Fintype k]
    (p : ι → ℕ) (q : ι → ℤ) (A' : Matrix m k ℤ) (B' : Matrix k n ℤ) :
    os2CPrime p q A' B' = ∑ i : ι, ((os2Cofactor p i : ℤ) * q i) •
      (rmodMatrix A' (p i : ℤ) * rmodMatrix B' (p i : ℤ)) := by rfl

/-- Step 3 final CRT reconstruction (Equation (3), `main.tex:168`): `C'' := rmod(C', P)`. -/
noncomputable def os2CDoublePrime [Fintype ι] [Fintype k]
    (p : ι → ℕ) (q : ι → ℤ) (A' : Matrix m k ℤ) (B' : Matrix k n ℤ) : Matrix m n ℤ :=
  rmodMatrix (os2CPrime p q A' B') (os2ModulusProduct p : ℤ)

theorem os2CDoublePrime_def [Fintype ι] [Fintype k]
    (p : ι → ℕ) (q : ι → ℤ) (A' : Matrix m k ℤ) (B' : Matrix k n ℤ) :
    os2CDoublePrime p q A' B' = rmodMatrix (os2CPrime p q A' B') (os2ModulusProduct p : ℤ) := by rfl

/-- Step 4 rescaling: `C := diag(μ)⁻¹ * C'' * diag(ν)⁻¹`. -/
noncomputable def os2Rescale [Fintype ι] [Fintype m] [Fintype k] [Fintype n]
    (p : ι → ℕ) (q : ι → ℤ) (μ : m → ℝ) (ν : n → ℝ)
    (A : Matrix m k ℝ) (B : Matrix k n ℝ) : Matrix m n ℝ := by
  classical
  exact Matrix.diagonal (fun i ↦ (μ i)⁻¹) *
    ((os2CDoublePrime p q (os2ScaleLeft μ A) (os2ScaleRight ν B)).map Int.cast) *
    Matrix.diagonal (fun j ↦ (ν j)⁻¹)

theorem os2Rescale_def [Fintype ι] [Fintype m] [Fintype k] [Fintype n]
    (p : ι → ℕ) (q : ι → ℤ) (μ : m → ℝ) (ν : n → ℝ)
    (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    os2Rescale p q μ ν A B = @Matrix.diagonal m ℝ (Classical.decEq m) _ (fun i ↦ (μ i)⁻¹) *
      ((os2CDoublePrime p q (os2ScaleLeft μ A) (os2ScaleRight ν B)).map Int.cast) *
      @Matrix.diagonal n ℝ (Classical.decEq n) _ (fun j ↦ (ν j)⁻¹) := by rfl

/-- Each entry of `C'` is congruent to `(A' * B')_{i,j}` modulo `P`. -/
theorem os2CPrime_entry_modEq [Fintype ι] [Fintype k]
    {p : ι → ℕ} (hp : ∀ i, 2 ≤ p i)
    (hcop : Pairwise (Nat.Coprime on p)) {q : ι → ℤ}
    (hq : ∀ i, (os2Cofactor p i : ℤ) * q i ≡ 1 [ZMOD (p i : ℤ)])
    (A' : Matrix m k ℤ) (B' : Matrix k n ℤ) (r : m) (c : n) :
    os2CPrime p q A' B' r c ≡ (A' * B') r c [ZMOD (os2ModulusProduct p : ℤ)] := by
  have hcrt := chinese_remainder_theorem hp hcop hq ((A' * B') r c)
  have hcong : ∑ i : ι, (os2Cofactor p i : ℤ) * q i * (((A' * B') r c) % (p i : ℤ)) ≡
      os2CPrime p q A' B' r c [ZMOD (os2ModulusProduct p : ℤ)] := by
    rw [os2CPrime_def, Matrix.sum_apply]
    refine intModEq_sum Finset.univ _ _ (os2ModulusProduct p : ℤ) fun i _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, rmodMatrix_apply]
    have hprod_mod : ((A' * B') r c) % (p i : ℤ) ≡
        ∑ h : k, rmod (A' r h) (p i : ℤ) * rmod (B' h c) (p i : ℤ) [ZMOD (p i : ℤ)] := by
      calc ((A' * B') r c) % (p i : ℤ)
          ≡ (A' * B') r c [ZMOD (p i : ℤ)] := Int.mod_modEq _ _
        _ = ∑ h : k, A' r h * B' h c := Matrix.mul_apply
        _ ≡ ∑ h : k, rmod (A' r h) (p i : ℤ) * rmod (B' h c) (p i : ℤ) [ZMOD (p i : ℤ)] :=
          intModEq_sum Finset.univ _ _ (p i : ℤ) fun h _ ↦
            (rmod_modEq (A' r h) (p i : ℤ)).symm.mul (rmod_modEq (B' h c) (p i : ℤ)).symm
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hprod_mod
    rw [Int.modEq_iff_dvd]
    refine ⟨q i * t, ?_⟩
    have hmul_cof : (os2Cofactor p i : ℤ) * (p i : ℤ) = (os2ModulusProduct p : ℤ) := by
      exact_mod_cast os2Cofactor_mul_modulus hp i
    calc (os2Cofactor p i : ℤ) * q i *
          (∑ h : k, rmod (A' r h) (p i : ℤ) * rmod (B' h c) (p i : ℤ)) -
          (os2Cofactor p i : ℤ) * q i * (((A' * B') r c) % (p i : ℤ))
        = (os2Cofactor p i : ℤ) * q i *
          ((∑ h : k, rmod (A' r h) (p i : ℤ) * rmod (B' h c) (p i : ℤ)) -
            (((A' * B') r c) % (p i : ℤ))) := by ring
      _ = (os2Cofactor p i : ℤ) * q i * ((p i : ℤ) * t) := by rw [ht]
      _ = ((os2Cofactor p i : ℤ) * (p i : ℤ)) * (q i * t) := by ring
      _ = (os2ModulusProduct p : ℤ) * (q i * t) := by rw [hmul_cof]
  exact (hcrt.trans hcong).symm

/-- **Exact CRT Recovery** (`main.tex` line 179): whenever `A'` and `B'` satisfy
`os2Condition P A' B'`, `os2CDoublePrime` recovers `A' * B'` identically. -/
theorem os2CDoublePrime_eq_mul_of_os2Condition [Fintype ι] [Fintype k]
    {p : ι → ℕ} (hp : ∀ i, 2 ≤ p i)
    (hcop : Pairwise (Nat.Coprime on p)) {q : ι → ℤ}
    (hq : ∀ i, (os2Cofactor p i : ℤ) * q i ≡ 1 [ZMOD (p i : ℤ)])
    {A' : Matrix m k ℤ} {B' : Matrix k n ℤ}
    (hcond : os2Condition (os2ModulusProduct p) A' B') :
    os2CDoublePrime p q A' B' = A' * B' := by
  ext r c
  rw [os2CDoublePrime_def, rmodMatrix_apply]
  have hPpos : (0 : ℤ) < (os2ModulusProduct p : ℤ) :=
    Int.ofNat_lt.mpr (os2ModulusProduct_pos hp)
  have hcong := os2CPrime_entry_modEq hp hcop hq A' B' r c
  have habs_le : |(A' * B') r c| ≤ ∑ h : k, |A' r h| * |B' h c| := by
    rw [Matrix.mul_apply]
    calc |∑ h : k, A' r h * B' h c|
        ≤ ∑ h : k, |A' r h * B' h c| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ h : k, |A' r h| * |B' h c| := by simp [abs_mul]
  have hlt : 2 * |(A' * B') r c| < (os2ModulusProduct p : ℤ) := by
    linarith [hcond r c]
  exact rmod_eq_of_modEq_of_two_mul_abs_lt hPpos hcong hlt

/-- Rescaled Step 4 matrix entries under exact CRT recovery. -/
theorem os2Rescale_entry_eq_of_os2Condition [Fintype ι]
    [Fintype m] [Fintype k] [Fintype n]
    {p : ι → ℕ} (hp : ∀ i, 2 ≤ p i)
    (hcop : Pairwise (Nat.Coprime on p)) {q : ι → ℤ}
    (hq : ∀ i, (os2Cofactor p i : ℤ) * q i ≡ 1 [ZMOD (p i : ℤ)])
    {μ : m → ℝ} {ν : n → ℝ} {A : Matrix m k ℝ} {B : Matrix k n ℝ}
    (hcond : os2Condition (os2ModulusProduct p) (os2ScaleLeft μ A) (os2ScaleRight ν B))
    (r : m) (c : n) :
    os2Rescale p q μ ν A B r c =
      (μ r)⁻¹ * (((os2ScaleLeft μ A * os2ScaleRight ν B) r c : ℤ) : ℝ) * (ν c)⁻¹ := by
  rw [os2Rescale_def, os2CDoublePrime_eq_mul_of_os2Condition hp hcop hq hcond]
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal]

end OzakiSteps

/-! ### Accurate Mode Scaling (Section 2.3) -/

section AccurateMode

variable {m k n : Type*}

/-- Pre-scaling factor `μ'_i := 2 ^ (5 - ⌊log₂ max_h |A_{i,h}|⌋)` for accurate mode. -/
noncomputable def accuPrimeLeft [Fintype k] (A : Matrix m k ℝ) (i : m) : ℝ :=
  (2 : ℝ) ^ (5 - binadeExponent (rowMaxAbs A i))

theorem accuPrimeLeft_def [Fintype k] (A : Matrix m k ℝ) (i : m) :
    accuPrimeLeft A i = (2 : ℝ) ^ (5 - binadeExponent (rowMaxAbs A i)) := by rfl

theorem accuPrimeLeft_pos [Fintype k] (A : Matrix m k ℝ) (i : m) : 0 < accuPrimeLeft A i := by
  rw [accuPrimeLeft_def]; positivity

/-- Pre-scaling factor `ν'_j := 2 ^ (5 - ⌊log₂ max_h |B_{h,j}|⌋)` for accurate mode. -/
noncomputable def accuPrimeRight [Fintype k] (B : Matrix k n ℝ) (j : n) : ℝ :=
  (2 : ℝ) ^ (5 - binadeExponent (colMaxAbs B j))

theorem accuPrimeRight_def [Fintype k] (B : Matrix k n ℝ) (j : n) :
    accuPrimeRight B j = (2 : ℝ) ^ (5 - binadeExponent (colMaxAbs B j)) := by rfl

theorem accuPrimeRight_pos [Fintype k] (B : Matrix k n ℝ) (j : n) : 0 < accuPrimeRight B j := by
  rw [accuPrimeRight_def]; positivity

/-- Auxiliary INT8 matrix `Ā_{i,h} := ⌈μ'_i |A_{i,h}|⌉` in accurate mode. -/
noncomputable def accuInt8Left [Fintype k] (A : Matrix m k ℝ) : Matrix m k ℤ :=
  Matrix.of fun i h ↦ ⌈accuPrimeLeft A i * |A i h|⌉

theorem accuInt8Left_def [Fintype k] (A : Matrix m k ℝ) :
    accuInt8Left A = Matrix.of fun i h ↦ ⌈accuPrimeLeft A i * |A i h|⌉ := by rfl

/-- Auxiliary INT8 matrix `B̄_{h,j} := ⌈ν'_j |B_{h,j}|⌉` in accurate mode. -/
noncomputable def accuInt8Right [Fintype k] (B : Matrix k n ℝ) : Matrix k n ℤ :=
  Matrix.of fun h j ↦ ⌈accuPrimeRight B j * |B h j|⌉

theorem accuInt8Right_def [Fintype k] (B : Matrix k n ℝ) :
    accuInt8Right B = Matrix.of fun h j ↦ ⌈accuPrimeRight B j * |B h j|⌉ := by rfl

/-- Each entry of `Ā` lies in `[0, 2^7 - 1]` (fits in signed INT8). -/
theorem accuInt8Left_bounds [Fintype k] (A : Matrix m k ℝ) (i : m) (h : k) :
    0 ≤ accuInt8Left A i h ∧ accuInt8Left A i h ≤ 2 ^ 7 - 1 := by
  rw [accuInt8Left_def, Matrix.of_apply]
  refine ⟨Int.ceil_nonneg (mul_nonneg (accuPrimeLeft_pos A i).le (abs_nonneg _)), ?_⟩
  rw [Int.ceil_le]
  rcases eq_or_lt_of_le (rowMaxAbs_nonneg A i) with hzero | hpos
  · have haih : A i h = 0 := by
      have := abs_entry_le_rowMaxAbs A i h
      rw [← hzero] at this
      exact abs_nonpos_iff.mp this
    simp [haih]
  · have hlt : rowMaxAbs A i < (2 : ℝ) ^ (binadeExponent (rowMaxAbs A i) + 1) := by
      simpa [abs_of_pos hpos] using abs_lt_zpow_binadeExponent_add_one hpos.ne'
    have hprod : accuPrimeLeft A i * |A i h| ≤ (2 : ℝ) ^ (6 : ℤ) := by
      calc accuPrimeLeft A i * |A i h|
          ≤ accuPrimeLeft A i * rowMaxAbs A i :=
            mul_le_mul_of_nonneg_left (abs_entry_le_rowMaxAbs A i h) (accuPrimeLeft_pos A i).le
        _ ≤ (2 : ℝ) ^ (5 - binadeExponent (rowMaxAbs A i)) *
            (2 : ℝ) ^ (binadeExponent (rowMaxAbs A i) + 1) :=
            mul_le_mul_of_nonneg_left hlt.le (accuPrimeLeft_pos A i).le
        _ = (2 : ℝ) ^ (6 : ℤ) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
    have h64 : ((2 : ℝ) ^ (6 : ℤ)) ≤ (((2 ^ 7 - 1 : ℤ) : ℝ)) := by norm_num
    exact hprod.trans h64

/-- Each entry of `B̄` lies in `[0, 2^7 - 1]` (fits in signed INT8). -/
theorem accuInt8Right_bounds [Fintype k] (B : Matrix k n ℝ) (h : k) (j : n) :
    0 ≤ accuInt8Right B h j ∧ accuInt8Right B h j ≤ 2 ^ 7 - 1 := by
  have h1 := accuInt8Left_bounds Bᵀ j h
  simpa [accuInt8Right_def, accuInt8Left_def, accuPrimeRight_def, accuPrimeLeft_def,
    colMaxAbs_def] using h1

/-- Precomputed constant `P'_{accu} := single_▽(log₂(P - 1) / 2 - 0.5)`. -/
noncomputable def pPrimeAccu (P : ℕ) : ℝ :=
  singleDown (Real.logb 2 ((P : ℝ) - 1) / 2 - 0.5)

theorem pPrimeAccu_def (P : ℕ) :
    pPrimeAccu P = singleDown (Real.logb 2 ((P : ℝ) - 1) / 2 - 0.5) := by rfl

/-- Accurate mode row scaling factor `μ_i` (Equations (4) and (8), `main.tex:206, 231`,
using the canceling factor `μ'_i` from Equation (4) rather than the sign typo `μ'ᵢ⁻¹` in
Equation (8)). -/
noncomputable def accuMu [Fintype k] [Fintype n]
    (log2f : ℝ → ℝ) (P : ℕ) (A : Matrix m k ℝ) (B : Matrix k n ℝ) (i : m) : ℝ :=
  let cBar : Matrix m n ℤ := accuInt8Left A * accuInt8Right B
  let rowMaxC : ℝ := rowMaxAbs (cBar.map Int.cast) i
  accuPrimeLeft A i *
    (2 : ℝ) ^ Int.floor (pPrimeAccu P - deltaConst * flog2 log2f rowMaxC)

theorem accuMu_def [Fintype k] [Fintype n]
    (log2f : ℝ → ℝ) (P : ℕ) (A : Matrix m k ℝ) (B : Matrix k n ℝ) (i : m) :
    accuMu log2f P A B i =
      accuPrimeLeft A i *
        (2 : ℝ) ^ Int.floor (pPrimeAccu P - deltaConst *
          flog2 log2f (rowMaxAbs ((accuInt8Left A * accuInt8Right B).map Int.cast) i)) := by rfl

theorem accuMu_pos [Fintype k] [Fintype n]
    (log2f : ℝ → ℝ) (P : ℕ) (A : Matrix m k ℝ) (B : Matrix k n ℝ) (i : m) :
    0 < accuMu log2f P A B i := by
  rw [accuMu_def]
  exact mul_pos (accuPrimeLeft_pos A i) (by positivity)

/-- Accurate mode column scaling factor `ν_j` (Equations (5) and (9), `main.tex:207, 232`,
using the canceling factor `ν'_j` from Equation (5) rather than the sign typo `ν'ⱼ⁻¹` in
Equation (9)). -/
noncomputable def accuNu [Fintype m] [Fintype k]
    (log2f : ℝ → ℝ) (P : ℕ) (A : Matrix m k ℝ) (B : Matrix k n ℝ) (j : n) : ℝ :=
  let cBar : Matrix m n ℤ := accuInt8Left A * accuInt8Right B
  let colMaxC : ℝ := colMaxAbs (cBar.map Int.cast) j
  accuPrimeRight B j *
    (2 : ℝ) ^ Int.floor (pPrimeAccu P - deltaConst * flog2 log2f colMaxC)

theorem accuNu_def [Fintype m] [Fintype k]
    (log2f : ℝ → ℝ) (P : ℕ) (A : Matrix m k ℝ) (B : Matrix k n ℝ) (j : n) :
    accuNu log2f P A B j =
      accuPrimeRight B j *
        (2 : ℝ) ^ Int.floor (pPrimeAccu P - deltaConst *
          flog2 log2f (colMaxAbs ((accuInt8Left A * accuInt8Right B).map Int.cast) j)) := by rfl

theorem accuNu_pos [Fintype m] [Fintype k]
    (log2f : ℝ → ℝ) (P : ℕ) (A : Matrix m k ℝ) (B : Matrix k n ℝ) (j : n) :
    0 < accuNu log2f P A B j := by
  rw [accuNu_def]
  exact mul_pos (accuPrimeRight_pos B j) (by positivity)

private lemma zpow_le_rpow_of_floor_le {b x : ℝ} (hb : 1 ≤ b) {z : ℤ} (h : (z : ℝ) ≤ x) :
    b ^ z ≤ b ^ x := by
  rw [← Real.rpow_intCast]
  exact Real.rpow_le_rpow_of_exponent_le hb h

/-- Accurate mode CRT bound (`main.tex:236-239`): when the conservative logarithm estimate bounds
`0.5 * log₂(C̄_{i,j})` from above, the scaled integer matrices satisfy `os2Condition P A' B'`
for all matrices `A, B` (with no magnitude restriction on `μ'_i` or `ν'_j`). -/
theorem accuMode_os2Condition [Fintype m] [Fintype k] [Fintype n]
    {log2f : ℝ → ℝ} {P : ℕ} (hP : 2 ≤ P)
    (A : Matrix m k ℝ) (B : Matrix k n ℝ)
    (hest : ∀ i j,
      let cBar : Matrix m n ℤ := accuInt8Left A * accuInt8Right B
      0 < cBar i j →
      0.5 * Real.logb 2 (cBar i j : ℝ) ≤
        deltaConst * flog2 log2f (rowMaxAbs (cBar.map Int.cast) i) ∧
      0.5 * Real.logb 2 (cBar i j : ℝ) ≤
        deltaConst * flog2 log2f (colMaxAbs (cBar.map Int.cast) j)) :
    os2Condition P (os2ScaleLeft (accuMu log2f P A B) A)
      (os2ScaleRight (accuNu log2f P A B) B) := by
  intro i j
  have hP1_pos : (0 : ℝ) < (P : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    linarith
  have hμ_pos : 0 < accuMu log2f P A B i := accuMu_pos log2f P A B i
  have hν_pos : 0 < accuNu log2f P A B j := accuNu_pos log2f P A B j
  set cBar : Matrix m n ℤ := accuInt8Left A * accuInt8Right B
  have hsum_bound : ((2 * ∑ h : k, |os2ScaleLeft (accuMu log2f P A B) A i h| *
      |os2ScaleRight (accuNu log2f P A B) B h j| : ℤ) : ℝ) ≤
      2 * accuMu log2f P A B i * (accuPrimeLeft A i)⁻¹ * (cBar i j : ℝ) *
      accuNu log2f P A B j * (accuPrimeRight B j)⁻¹ := by
    push_cast
    have hterm : ∀ h : k,
        |(os2ScaleLeft (accuMu log2f P A B) A i h : ℝ)| *
          |(os2ScaleRight (accuNu log2f P A B) B h j : ℝ)| ≤
        accuMu log2f P A B i * (accuPrimeLeft A i)⁻¹ *
          ((accuInt8Left A i h : ℝ) * (accuInt8Right B h j : ℝ)) *
          accuNu log2f P A B j * (accuPrimeRight B j)⁻¹ := by
      intro h
      have ha_trunc : |(os2ScaleLeft (accuMu log2f P A B) A i h : ℝ)| ≤
          accuMu log2f P A B i * |A i h| := by
        simpa [os2ScaleLeft_apply, abs_mul, abs_of_pos hμ_pos] using
          abs_truncTowardZero_le (accuMu log2f P A B i * A i h)
      have hb_trunc : |(os2ScaleRight (accuNu log2f P A B) B h j : ℝ)| ≤
          accuNu log2f P A B j * |B h j| := by
        simpa [os2ScaleRight_apply, abs_mul, abs_of_pos hν_pos] using
          abs_truncTowardZero_le (accuNu log2f P A B j * B h j)
      have ha_bar : |A i h| ≤ (accuPrimeLeft A i)⁻¹ * (accuInt8Left A i h : ℝ) := by
        have hceil : accuPrimeLeft A i * |A i h| ≤ (accuInt8Left A i h : ℝ) := by
          simpa [accuInt8Left_def] using Int.le_ceil (accuPrimeLeft A i * |A i h|)
        calc |A i h| = (accuPrimeLeft A i)⁻¹ * (accuPrimeLeft A i * |A i h|) := by
              rw [inv_mul_cancel_left₀ (accuPrimeLeft_pos A i).ne']
          _ ≤ (accuPrimeLeft A i)⁻¹ * (accuInt8Left A i h : ℝ) :=
              mul_le_mul_of_nonneg_left hceil (inv_nonneg.mpr (accuPrimeLeft_pos A i).le)
      have hb_bar : |B h j| ≤ (accuPrimeRight B j)⁻¹ * (accuInt8Right B h j : ℝ) := by
        have hceil : accuPrimeRight B j * |B h j| ≤ (accuInt8Right B h j : ℝ) := by
          simpa [accuInt8Right_def] using Int.le_ceil (accuPrimeRight B j * |B h j|)
        calc |B h j| = (accuPrimeRight B j)⁻¹ * (accuPrimeRight B j * |B h j|) := by
              rw [inv_mul_cancel_left₀ (accuPrimeRight_pos B j).ne']
          _ ≤ (accuPrimeRight B j)⁻¹ * (accuInt8Right B h j : ℝ) :=
              mul_le_mul_of_nonneg_left hceil (inv_nonneg.mpr (accuPrimeRight_pos B j).le)
      have h1 := mul_le_mul ha_trunc hb_trunc (abs_nonneg _)
        (mul_nonneg hμ_pos.le (abs_nonneg _))
      have h2 := mul_le_mul ha_bar hb_bar (abs_nonneg _)
        (mul_nonneg (inv_nonneg.mpr (accuPrimeLeft_pos A i).le)
          (by exact_mod_cast (accuInt8Left_bounds A i h).1))
      calc |(os2ScaleLeft (accuMu log2f P A B) A i h : ℝ)| *
            |(os2ScaleRight (accuNu log2f P A B) B h j : ℝ)|
          ≤ (accuMu log2f P A B i * |A i h|) * (accuNu log2f P A B j * |B h j|) := h1
        _ = accuMu log2f P A B i * accuNu log2f P A B j * (|A i h| * |B h j|) := by ring
        _ ≤ accuMu log2f P A B i * accuNu log2f P A B j *
              (((accuPrimeLeft A i)⁻¹ * (accuInt8Left A i h : ℝ)) *
                ((accuPrimeRight B j)⁻¹ * (accuInt8Right B h j : ℝ))) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hμ_pos.le hν_pos.le)
        _ = accuMu log2f P A B i * (accuPrimeLeft A i)⁻¹ *
              ((accuInt8Left A i h : ℝ) * (accuInt8Right B h j : ℝ)) *
              accuNu log2f P A B j * (accuPrimeRight B j)⁻¹ := by ring
    have hsum := Finset.univ.sum_le_sum (fun h _ ↦ hterm h)
    have hcBar_cast : (cBar i j : ℝ) =
        ∑ h : k, (accuInt8Left A i h : ℝ) * (accuInt8Right B h j : ℝ) := by
      simp [cBar, Matrix.mul_apply]
    calc 2 * ∑ h : k, |(os2ScaleLeft (accuMu log2f P A B) A i h : ℝ)| *
          |(os2ScaleRight (accuNu log2f P A B) B h j : ℝ)|
        ≤ 2 * ∑ h : k, accuMu log2f P A B i * (accuPrimeLeft A i)⁻¹ *
            ((accuInt8Left A i h : ℝ) * (accuInt8Right B h j : ℝ)) *
            accuNu log2f P A B j * (accuPrimeRight B j)⁻¹ := by linarith
      _ = 2 * accuMu log2f P A B i * (accuPrimeLeft A i)⁻¹ * (cBar i j : ℝ) *
            accuNu log2f P A B j * (accuPrimeRight B j)⁻¹ := by
          rw [hcBar_cast]
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun h _ ↦ by ring
  have hcBar_nonneg : 0 ≤ cBar i j := by
    simp only [cBar, Matrix.mul_apply]
    exact Finset.sum_nonneg fun h _ ↦
      mul_nonneg (accuInt8Left_bounds A i h).1 (accuInt8Right_bounds B h j).1
  have hreal_lt : ((2 * ∑ h : k, |os2ScaleLeft (accuMu log2f P A B) A i h| *
      |os2ScaleRight (accuNu log2f P A B) B h j| : ℤ) : ℝ) < (P : ℝ) := by
    rcases eq_or_lt_of_le hcBar_nonneg with hc0 | hcpos
    · have hc0' : (cBar i j : ℝ) = 0 := by exact_mod_cast hc0.symm
      have hle0 : ((2 * ∑ h : k, |os2ScaleLeft (accuMu log2f P A B) A i h| *
          |os2ScaleRight (accuNu log2f P A B) B h j| : ℤ) : ℝ) ≤ 0 := by
        linarith [show 2 * accuMu log2f P A B i * (accuPrimeLeft A i)⁻¹ * (cBar i j : ℝ) *
          accuNu log2f P A B j * (accuPrimeRight B j)⁻¹ = 0 by rw [hc0']; ring]
      linarith
    · obtain ⟨hestL, hestR⟩ := hest i j hcpos
      have hcpos_r : (0 : ℝ) < (cBar i j : ℝ) := Int.cast_pos.mpr hcpos
      have hp_le : pPrimeAccu P ≤ Real.logb 2 ((P : ℝ) - 1) / 2 - 0.5 := singleDown_le _
      have hexpL : pPrimeAccu P - deltaConst * flog2 log2f (rowMaxAbs (cBar.map Int.cast) i) ≤
          Real.logb 2 ((P : ℝ) - 1) / 2 - 0.5 - 0.5 * Real.logb 2 (cBar i j : ℝ) := by
        linarith
      have hexpR : pPrimeAccu P - deltaConst * flog2 log2f (colMaxAbs (cBar.map Int.cast) j) ≤
          Real.logb 2 ((P : ℝ) - 1) / 2 - 0.5 - 0.5 * Real.logb 2 (cBar i j : ℝ) := by
        linarith
      have hbase2 : (1 : ℝ) ≤ 2 := by norm_num
      have hμ_cancel : accuMu log2f P A B i * (accuPrimeLeft A i)⁻¹ ≤
          (2 : ℝ) ^ (Real.logb 2 ((P : ℝ) - 1) / 2 - 0.5 - 0.5 * Real.logb 2 (cBar i j : ℝ)) := by
        have hmul_eq : accuMu log2f P A B i * (accuPrimeLeft A i)⁻¹ =
            (2 : ℝ) ^ Int.floor (pPrimeAccu P - deltaConst *
              flog2 log2f (rowMaxAbs (cBar.map Int.cast) i)) := by
          dsimp only [accuMu]
          rw [mul_comm (accuPrimeLeft A i) _, mul_assoc,
            mul_inv_cancel₀ (accuPrimeLeft_pos A i).ne', mul_one]
        rw [hmul_eq]
        exact zpow_le_rpow_of_floor_le hbase2 (le_trans (Int.floor_le _) hexpL)
      have hν_cancel : accuNu log2f P A B j * (accuPrimeRight B j)⁻¹ ≤
          (2 : ℝ) ^ (Real.logb 2 ((P : ℝ) - 1) / 2 - 0.5 - 0.5 * Real.logb 2 (cBar i j : ℝ)) := by
        have hmul_eq : accuNu log2f P A B j * (accuPrimeRight B j)⁻¹ =
            (2 : ℝ) ^ Int.floor (pPrimeAccu P - deltaConst *
              flog2 log2f (colMaxAbs (cBar.map Int.cast) j)) := by
          dsimp only [accuNu]
          rw [mul_comm (accuPrimeRight B j) _, mul_assoc,
            mul_inv_cancel₀ (accuPrimeRight_pos B j).ne', mul_one]
        rw [hmul_eq]
        exact zpow_le_rpow_of_floor_le hbase2 (le_trans (Int.floor_le _) hexpR)
      have hprod_le : (accuMu log2f P A B i * (accuPrimeLeft A i)⁻¹) *
          (accuNu log2f P A B j * (accuPrimeRight B j)⁻¹) ≤
          ((P : ℝ) - 1) / (2 * (cBar i j : ℝ)) := by
        have hmul := mul_le_mul hμ_cancel hν_cancel
          (mul_nonneg hν_pos.le (inv_nonneg.mpr (accuPrimeRight_pos B j).le))
          (Real.rpow_nonneg (by norm_num) _)
        have hpow_combine :
            (2 : ℝ) ^ (Real.logb 2 ((P : ℝ) - 1) / 2 - 0.5 - 0.5 * Real.logb 2 (cBar i j : ℝ)) *
            (2 : ℝ) ^ (Real.logb 2 ((P : ℝ) - 1) / 2 - 0.5 - 0.5 * Real.logb 2 (cBar i j : ℝ)) =
            ((P : ℝ) - 1) / (2 * (cBar i j : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          have hexp_eq : (Real.logb 2 ((P : ℝ) - 1) / 2 - 0.5 - 0.5 * Real.logb 2 (cBar i j : ℝ)) +
              (Real.logb 2 ((P : ℝ) - 1) / 2 - 0.5 - 0.5 * Real.logb 2 (cBar i j : ℝ)) =
              Real.logb 2 ((P : ℝ) - 1) - 1 - Real.logb 2 (cBar i j : ℝ) := by ring
          rw [hexp_eq, Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
            Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
            Real.rpow_logb (by norm_num) (by norm_num) hP1_pos,
            Real.rpow_logb (by norm_num) (by norm_num) hcpos_r, Real.rpow_one, div_div]
        exact hmul.trans_eq hpow_combine
      have hcpos_ne : 2 * (cBar i j : ℝ) ≠ 0 := by linarith
      have hfinal : 2 * accuMu log2f P A B i * (accuPrimeLeft A i)⁻¹ * (cBar i j : ℝ) *
          accuNu log2f P A B j * (accuPrimeRight B j)⁻¹ ≤ (P : ℝ) - 1 := by
        calc 2 * accuMu log2f P A B i * (accuPrimeLeft A i)⁻¹ * (cBar i j : ℝ) *
              accuNu log2f P A B j * (accuPrimeRight B j)⁻¹
            = (2 * (cBar i j : ℝ)) * ((accuMu log2f P A B i * (accuPrimeLeft A i)⁻¹) *
                (accuNu log2f P A B j * (accuPrimeRight B j)⁻¹)) := by ring
          _ ≤ (2 * (cBar i j : ℝ)) * (((P : ℝ) - 1) / (2 * (cBar i j : ℝ))) :=
              mul_le_mul_of_nonneg_left hprod_le (by positivity)
          _ = (P : ℝ) - 1 := mul_div_cancel₀ _ hcpos_ne
      linarith
  exact_mod_cast hreal_lt

/-- **Counterexample to the sign typo in Equations (8)–(9)** (`main.tex:231-232`): using
`(μ'_i)⁻¹` and `(ν'_j)⁻¹` instead of the canceling factors `μ'_i` and `ν'_j` from Equations
(4)–(5) (`main.tex:206-207`) violates `os2Condition` when `μ'_i < 1, ν'_j < 1` (entries `≥ 64`),
whereas the corrected `accuMu` and `accuNu` satisfy `os2Condition` on the same matrices. -/
theorem accuMode_eqs8_9_literal_sign_counterexample :
    let P : ℕ := 6
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (2 : ℝ) ^ (10 : ℤ)
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (2 : ℝ) ^ (10 : ℤ)
    let cBar : Matrix (Fin 1) (Fin 1) ℤ := accuInt8Left A * accuInt8Right B
    let μLit : Fin 1 → ℝ := fun i ↦ (accuPrimeLeft A i)⁻¹ *
      (2 : ℝ) ^ Int.floor (pPrimeAccu P - deltaConst *
        flog2 (Real.logb 2) (rowMaxAbs (cBar.map Int.cast) i))
    let νLit : Fin 1 → ℝ := fun j ↦ (accuPrimeRight B j)⁻¹ *
      (2 : ℝ) ^ Int.floor (pPrimeAccu P - deltaConst *
        flog2 (Real.logb 2) (colMaxAbs (cBar.map Int.cast) j))
    accuPrimeLeft A 0 < 1 ∧ accuPrimeRight B 0 < 1 ∧
      ¬ os2Condition P (os2ScaleLeft μLit A) (os2ScaleRight νLit B) ∧
      os2Condition P (os2ScaleLeft (accuMu (Real.logb 2) P A B) A)
        (os2ScaleRight (accuNu (Real.logb 2) P A B) B) := by
  intro P A B cBar μLit νLit
  have hrowMax : rowMaxAbs A 0 = (2 : ℝ) ^ (10 : ℤ) := by
    rw [rowMaxAbs_def]
    simp [A]
  have hcolMax : colMaxAbs B 0 = (2 : ℝ) ^ (10 : ℤ) := by
    rw [colMaxAbs_def, rowMaxAbs_def]
    simp [B]
  have hprimeL : accuPrimeLeft A 0 = (2 : ℝ) ^ (-5 : ℤ) := by
    rw [accuPrimeLeft_def, hrowMax, binadeExponent_zpow_two]
    norm_num
  have hprimeR : accuPrimeRight B 0 = (2 : ℝ) ^ (-5 : ℤ) := by
    rw [accuPrimeRight_def, hcolMax, binadeExponent_zpow_two]
    norm_num
  have hcBar_eq : cBar 0 0 = 1024 := by
    have ha0 : accuInt8Left A 0 0 = 32 := by
      rw [accuInt8Left_def, Matrix.of_apply, hprimeL]
      have hval : (2 : ℝ) ^ (-5 : ℤ) * |(2 : ℝ) ^ (10 : ℤ)| = (32 : ℝ) := by norm_num
      rw [show A 0 0 = (2 : ℝ) ^ (10 : ℤ) from rfl, hval]
      exact_mod_cast Int.ceil_intCast (32 : ℤ)
    have hb0 : accuInt8Right B 0 0 = 32 := by
      rw [accuInt8Right_def, Matrix.of_apply, hprimeR]
      have hval : (2 : ℝ) ^ (-5 : ℤ) * |(2 : ℝ) ^ (10 : ℤ)| = (32 : ℝ) := by norm_num
      rw [show B 0 0 = (2 : ℝ) ^ (10 : ℤ) from rfl, hval]
      exact_mod_cast Int.ceil_intCast (32 : ℤ)
    simp [cBar, Matrix.mul_apply, ha0, hb0]
  have hrowMaxC : rowMaxAbs (cBar.map Int.cast) 0 = (2 : ℝ) ^ (10 : ℤ) := by
    rw [rowMaxAbs_def]
    simp [hcBar_eq]
    norm_num
  have hcolMaxC : colMaxAbs (cBar.map Int.cast) 0 = (2 : ℝ) ^ (10 : ℤ) := by
    rw [colMaxAbs_def, rowMaxAbs_def]
    simp [hcBar_eq]
    norm_num
  have hbin10 : IsBinaryFloat 24 10 := by
    rw [isBinaryFloat_iff]
    right
    refine ⟨3, 5 * 2 ^ 21, by decide, by decide, by norm_num⟩
  have hflog10 : flog2 (Real.logb 2) ((2 : ℝ) ^ (10 : ℤ)) = 10 := by
    rw [flog2_def, binadeExponent_zpow_two, div_self (by positivity), Real.logb_one, zero_add,
      singleUp_def]
    exact ruBinade_eq_self_of_isBinaryFloat (by norm_num) hbin10
  have hdelta_le_one : deltaConst ≤ 1 := by
    have hx_pos : (0 : ℝ) < 0.5 / (1 - 4 * u32) := by
      have := four_mul_u32_lt_one; positivity
    have hx_lt_one : 0.5 / (1 - 4 * u32) < 1 := by
      rw [u32_eq_zpow]; norm_num
    have hx_ge_half : (2 : ℝ) ^ (-1 : ℤ) ≤ 0.5 / (1 - 4 * u32) := by
      rw [u32_eq_zpow]; norm_num
    have hexp_neg1 : binadeExponent (0.5 / (1 - 4 * u32)) = -1 := by
      rw [binadeExponent_eq_iff hx_pos.ne', abs_of_pos hx_pos]
      exact ⟨hx_ge_half, by simpa using hx_lt_one⟩
    have hulp : binadeUlp 24 (0.5 / (1 - 4 * u32)) = (2 : ℝ) ^ (-24 : ℤ) := by
      rw [binadeUlp_of_ne_zero 24 hx_pos.ne', hexp_neg1]
      norm_num
    rw [deltaConst_def, singleUp_def, ruBinade_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hx_pos.ne'), hulp]
    have hdiv_le : (0.5 / (1 - 4 * u32)) / (2 : ℝ) ^ (-24 : ℤ) ≤ ((2 ^ 24 : ℤ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      calc 0.5 / (1 - 4 * u32) ≤ 1 := hx_lt_one.le
        _ = ((2 ^ 24 : ℤ) : ℝ) * (2 : ℝ) ^ (-24 : ℤ) := by norm_num
    have hceil_le : (⌈(0.5 / (1 - 4 * u32)) / (2 : ℝ) ^ (-24 : ℤ)⌉ : ℝ) ≤ ((2 ^ 24 : ℤ) : ℝ) := by
      exact_mod_cast Int.ceil_le.mpr hdiv_le
    calc (⌈(0.5 / (1 - 4 * u32)) / (2 : ℝ) ^ (-24 : ℤ)⌉ : ℝ) * (2 : ℝ) ^ (-24 : ℤ)
        ≤ ((2 ^ 24 : ℤ) : ℝ) * (2 : ℝ) ^ (-24 : ℤ) :=
          mul_le_mul_of_nonneg_right hceil_le (by positivity)
      _ = 1 := by norm_num
  have hp_nonneg : (0 : ℝ) ≤ pPrimeAccu P := by
    set L : ℝ := Real.logb 2 ((P : ℝ) - 1)
    have hlog_ge : (2 : ℝ) ≤ L := by
      rw [show L = Real.logb 2 ((P : ℝ) - 1) from rfl,
        Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by dsimp [P]; norm_num)]
      dsimp [P]; norm_num
    have h1 : (2 : ℝ) ^ (-1 : ℤ) ≤ L / 2 - 0.5 := by
      have hL : (1 : ℝ) ≤ L / 2 := by linarith
      norm_num
      linarith
    have h2 : (2 : ℝ) ^ (-1 : ℤ) ≤ pPrimeAccu P :=
      le_singleDown_of_isBinaryFloat (isBinaryFloat_zpow_two (by norm_num) (-1))
        (by positivity) h1
    linarith [show (0 : ℝ) < (2 : ℝ) ^ (-1 : ℤ) by positivity]
  have hfl_ge : (-10 : ℤ) ≤ Int.floor (pPrimeAccu P - deltaConst * 10) := by
    rw [Int.le_floor]
    push_cast
    linarith
  have hhalf_le_delta : (0.5 : ℝ) ≤ deltaConst := by
    have h1 := half_le_deltaConst_mul
    have hu : 0 < 4 * u32 := by have := u32_pos; positivity
    nlinarith [deltaConst_pos]
  refine ⟨by rw [hprimeL]; norm_num, by rw [hprimeR]; norm_num, ?_, ?_⟩
  · intro hcond
    have h00 := hcond 0 0
    have hμ_ge : (2 : ℝ) ^ (-5 : ℤ) ≤ μLit 0 := by
      dsimp only [μLit]
      rw [hrowMaxC, hflog10, hprimeL]
      have hzpow : (2 : ℝ) ^ (-10 : ℤ) ≤ (2 : ℝ) ^ Int.floor (pPrimeAccu P - deltaConst * 10) :=
        zpow_le_zpow_right₀ (by norm_num) hfl_ge
      calc (2 : ℝ) ^ (-5 : ℤ) = ((2 : ℝ) ^ (-5 : ℤ))⁻¹ * (2 : ℝ) ^ (-10 : ℤ) := by norm_num
        _ ≤ ((2 : ℝ) ^ (-5 : ℤ))⁻¹ * (2 : ℝ) ^ Int.floor (pPrimeAccu P - deltaConst * 10) :=
            mul_le_mul_of_nonneg_left hzpow (by positivity)
    have hν_ge : (2 : ℝ) ^ (-5 : ℤ) ≤ νLit 0 := by
      dsimp only [νLit]
      rw [hcolMaxC, hflog10, hprimeR]
      have hzpow : (2 : ℝ) ^ (-10 : ℤ) ≤ (2 : ℝ) ^ Int.floor (pPrimeAccu P - deltaConst * 10) :=
        zpow_le_zpow_right₀ (by norm_num) hfl_ge
      calc (2 : ℝ) ^ (-5 : ℤ) = ((2 : ℝ) ^ (-5 : ℤ))⁻¹ * (2 : ℝ) ^ (-10 : ℤ) := by norm_num
        _ ≤ ((2 : ℝ) ^ (-5 : ℤ))⁻¹ * (2 : ℝ) ^ Int.floor (pPrimeAccu P - deltaConst * 10) :=
            mul_le_mul_of_nonneg_left hzpow (by positivity)
    have hA'_ge : (32 : ℤ) ≤ os2ScaleLeft μLit A 0 0 := by
      rw [os2ScaleLeft_apply]
      have harg_ge : (32 : ℝ) ≤ μLit 0 * A 0 0 := by
        have hA0 : A 0 0 = (2 : ℝ) ^ (10 : ℤ) := by rfl
        rw [hA0]
        calc (32 : ℝ) = (2 : ℝ) ^ (-5 : ℤ) * (2 : ℝ) ^ (10 : ℤ) := by norm_num
          _ ≤ μLit 0 * (2 : ℝ) ^ (10 : ℤ) := mul_le_mul_of_nonneg_right hμ_ge (by positivity)
      rw [truncTowardZero_eq_floor_of_nonneg (by linarith)]
      exact Int.le_floor.mpr (by exact_mod_cast harg_ge)
    have hB'_ge : (32 : ℤ) ≤ os2ScaleRight νLit B 0 0 := by
      rw [os2ScaleRight_apply]
      have harg_ge : (32 : ℝ) ≤ νLit 0 * B 0 0 := by
        have hB0 : B 0 0 = (2 : ℝ) ^ (10 : ℤ) := by rfl
        rw [hB0]
        calc (32 : ℝ) = (2 : ℝ) ^ (-5 : ℤ) * (2 : ℝ) ^ (10 : ℤ) := by norm_num
          _ ≤ νLit 0 * (2 : ℝ) ^ (10 : ℤ) := mul_le_mul_of_nonneg_right hν_ge (by positivity)
      rw [truncTowardZero_eq_floor_of_nonneg (by linarith)]
      exact Int.le_floor.mpr (by exact_mod_cast harg_ge)
    have hprod_ge : (32 : ℤ) * 32 ≤ |os2ScaleLeft μLit A 0 0| * |os2ScaleRight νLit B 0 0| :=
      mul_le_mul (le_trans hA'_ge (le_abs_self _)) (le_trans hB'_ge (le_abs_self _))
        (by norm_num) (abs_nonneg _)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h00
    simp only [os2ScaleLeft_apply, os2ScaleRight_apply] at hprod_ge h00
    dsimp [P] at h00
    omega
  · refine accuMode_os2Condition (by norm_num : 2 ≤ P) A B ?_
    intro i j _ _
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj
    have hlog10 : Real.logb 2 (cBar 0 0 : ℝ) = 10 := by
      rw [hcBar_eq]
      have hcast : ((1024 : ℤ) : ℝ) = (2 : ℝ) ^ (10 : ℝ) := by norm_num
      rw [hcast, Real.logb_rpow (by norm_num) (by norm_num)]
    rw [hrowMaxC, hcolMaxC, hflog10, hlog10]
    exact ⟨by linarith, by linarith⟩

end AccurateMode

/-! ### Fast Mode Scaling and Algorithm 1 (Section 2.3) -/

section FastMode

variable {m k n : Type*}

/-- Precomputed constant `P'_{fast} := single_▽(log₂(P - 1) / 2 - 1.5)` (`main.tex` line 255). -/
noncomputable def pPrimeFast (P : ℕ) : ℝ :=
  singleDown (Real.logb 2 ((P : ℝ) - 1) / 2 - 1.5)

theorem pPrimeFast_def (P : ℕ) :
    pPrimeFast P = singleDown (Real.logb 2 ((P : ℝ) - 1) / 2 - 1.5) := by rfl

/-- Exponent of `μ_i` in original fast mode (Equation (11), `main.tex:250`):
`⌊P'_{fast} - max(1, δ * flog2(aNorm))⌋ - ⌊log₂(aMax)⌋`. -/
noncomputable def fastModeExp (log2f : ℝ → ℝ) (P : ℕ) (aNorm aMax : ℝ) : ℤ :=
  ⌊pPrimeFast P - max 1 (deltaConst * flog2 log2f aNorm)⌋ - binadeExponent aMax

theorem fastModeExp_def (log2f : ℝ → ℝ) (P : ℕ) (aNorm aMax : ℝ) :
    fastModeExp log2f P aNorm aMax =
      ⌊pPrimeFast P - max 1 (deltaConst * flog2 log2f aNorm)⌋ - binadeExponent aMax := by rfl

/-- Original fast mode row scaling factor `μ_i` (Equation (11), `main.tex:250`). -/
noncomputable def fastModeMu [Fintype k] (log2f : ℝ → ℝ) (P : ℕ) (A : Matrix m k ℝ) (i : m) : ℝ :=
  (2 : ℝ) ^ fastModeExp log2f P (rowSqNorm A i) (rowMaxAbs A i)

theorem fastModeMu_def [Fintype k] (log2f : ℝ → ℝ) (P : ℕ) (A : Matrix m k ℝ) (i : m) :
    fastModeMu log2f P A i =
      (2 : ℝ) ^ fastModeExp log2f P (rowSqNorm A i) (rowMaxAbs A i) := by rfl

theorem fastModeMu_pos [Fintype k] (log2f : ℝ → ℝ) (P : ℕ) (A : Matrix m k ℝ) (i : m) :
    0 < fastModeMu log2f P A i := by
  rw [fastModeMu_def]; positivity

/-- Original fast mode column scaling factor `ν_j` (Equation (12), `main.tex:251`). -/
noncomputable def fastModeNu [Fintype k] (log2f : ℝ → ℝ) (P : ℕ) (B : Matrix k n ℝ) (j : n) : ℝ :=
  (2 : ℝ) ^ fastModeExp log2f P (colSqNorm B j) (colMaxAbs B j)

theorem fastModeNu_def [Fintype k] (log2f : ℝ → ℝ) (P : ℕ) (B : Matrix k n ℝ) (j : n) :
    fastModeNu log2f P B j =
      (2 : ℝ) ^ fastModeExp log2f P (colSqNorm B j) (colMaxAbs B j) := by rfl

theorem fastModeNu_pos [Fintype k] (log2f : ℝ → ℝ) (P : ℕ) (B : Matrix k n ℝ) (j : n) :
    0 < fastModeNu log2f P B j := by
  rw [fastModeNu_def]; positivity

/-- **Algorithm 1** (`main.tex:258-271`): step-by-step computation of `log₂(μ_i) ∈ ℤ`
in fast mode given `a_norm` and `a_max`. -/
noncomputable def algFastModeExp (log2f : ℝ → ℝ) (P : ℕ) (aNorm aMax : ℝ) : ℤ :=
  let s : ℤ := binadeExponent aNorm
  let t : ℝ := singleUp (deltaConst * (log2f (aNorm / (2 : ℝ) ^ s) + (s : ℝ)))
  ⌊pPrimeFast P - max (1.0 : ℝ) t⌋ - binadeExponent aMax

theorem algFastModeExp_def (log2f : ℝ → ℝ) (P : ℕ) (aNorm aMax : ℝ) :
    algFastModeExp log2f P aNorm aMax =
      let s : ℤ := binadeExponent aNorm
      let t : ℝ := singleUp (deltaConst * (log2f (aNorm / (2 : ℝ) ^ s) + (s : ℝ)))
      ⌊pPrimeFast P - max (1.0 : ℝ) t⌋ - binadeExponent aMax := by rfl

/-- Algorithm 1 (`main.tex:258-271`) computes the exact integer exponent of `μ_i` in
Equation (11) (`main.tex:250`) up to evaluating `δ * flog2(a_norm)`. -/
theorem algFastModeExp_eq_fastModeExp_of_mul_eq (log2f : ℝ → ℝ) (P : ℕ) (aNorm aMax : ℝ)
    (hmul : singleUp (deltaConst *
        (log2f (aNorm / (2 : ℝ) ^ binadeExponent aNorm) + (binadeExponent aNorm : ℝ))) =
      deltaConst * flog2 log2f aNorm) :
    algFastModeExp log2f P aNorm aMax = fastModeExp log2f P aNorm aMax := by
  rw [algFastModeExp_def, fastModeExp_def]
  dsimp only
  rw [hmul]
  norm_num

/-- Cauchy–Schwarz upper bound (Equation (10), `main.tex:246`):
`2 ∑_h |A'_{i,h}| |B'_{h,j}| ≤ 2 μ_i ‖a_{i,:}‖₂ ‖b_{:,j}‖₂ ν_j` for all non-negative `μ, ν`. -/
theorem two_mul_sum_abs_mul_le_cauchySchwarz [Fintype k] {μ : m → ℝ} {ν : n → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) (A : Matrix m k ℝ) (B : Matrix k n ℝ)
    (i : m) (j : n) :
    ((2 * ∑ h : k, |os2ScaleLeft μ A i h| * |os2ScaleRight ν B h j| : ℤ) : ℝ) ≤
      2 * μ i * Real.sqrt (rowSqNorm A i) * Real.sqrt (colSqNorm B j) * ν j := by
  push_cast
  have hsum_abs : ∑ h : k, |(os2ScaleLeft μ A i h : ℝ)| * |(os2ScaleRight ν B h j : ℝ)| ≤
      μ i * ν j * ∑ h : k, |A i h| * |B h j| := by
    calc ∑ h : k, |(os2ScaleLeft μ A i h : ℝ)| * |(os2ScaleRight ν B h j : ℝ)|
        ≤ ∑ h : k, (μ i * |A i h|) * (ν j * |B h j|) := by
          refine Finset.univ.sum_le_sum fun h _ ↦ ?_
          have ha : |(os2ScaleLeft μ A i h : ℝ)| ≤ μ i * |A i h| := by
            simpa [os2ScaleLeft_apply, abs_mul, abs_of_nonneg (hμ i)] using
              abs_truncTowardZero_le (μ i * A i h)
          have hb : |(os2ScaleRight ν B h j : ℝ)| ≤ ν j * |B h j| := by
            simpa [os2ScaleRight_apply, abs_mul, abs_of_nonneg (hν j)] using
              abs_truncTowardZero_le (ν j * B h j)
          exact mul_le_mul ha hb (abs_nonneg _) (mul_nonneg (hμ i) (abs_nonneg _))
      _ = μ i * ν j * ∑ h : k, |A i h| * |B h j| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ ↦ by ring
  have hcs_sq : (∑ h : k, |A i h| * |B h j|) ^ 2 ≤ rowSqNorm A i * colSqNorm B j := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun h : k ↦ |A i h|) (fun h : k ↦ |B h j|)
    simpa [rowSqNorm_def, colSqNorm_def, sq_abs] using hcs
  have hcs : ∑ h : k, |A i h| * |B h j| ≤
      Real.sqrt (rowSqNorm A i) * Real.sqrt (colSqNorm B j) := by
    have hnonneg : 0 ≤ ∑ h : k, |A i h| * |B h j| :=
      Finset.sum_nonneg fun h _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [← Real.sqrt_mul (rowSqNorm_nonneg A i)]
    exact Real.le_sqrt_of_sq_le hcs_sq
  calc 2 * ∑ h : k, |(os2ScaleLeft μ A i h : ℝ)| * |(os2ScaleRight ν B h j : ℝ)|
      ≤ 2 * (μ i * ν j * ∑ h : k, |A i h| * |B h j|) := by linarith
    _ ≤ 2 * (μ i * ν j * (Real.sqrt (rowSqNorm A i) * Real.sqrt (colSqNorm B j))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcs (mul_nonneg (hμ i) (hν j))) (by norm_num)
    _ = 2 * μ i * Real.sqrt (rowSqNorm A i) * Real.sqrt (colSqNorm B j) * ν j := by ring

end FastMode

end Papers.arxiv_2606_29129
