module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Bagnasacco, Daniel Burgarth,
   Vittorio Giovannetti, Kazuya Yuasa, "Fer expansion of driven spins: closed-form recursion and
   no-go theorems for termination", arXiv:2610.27979 (v2), https://arxiv.org/abs/2610.27979.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.FerExpansion
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2610_27979.ClosedFormMap
public import Papers.arxiv_2610_27979.Rigidity
public import Papers.arxiv_2610_27979.Su2Algebra

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Arbitrary-Spin Representations, Unitary Propagator Factorization, and Sharpness Witnesses

This module constructs concrete physical representations and sharpness witnesses for the
closed-form $\mathfrak{su}(2)$ Fer recursion and no-go theorems in Bagnasacco, Burgarth,
Giovannetti, and Yuasa (`arXiv:2610.27979v2`):

1. **Arbitrary-spin $\mathfrak{su}(2)$ representations (`spinGenerators`)**: for every
   $n \in \mathbb{N}$ (corresponding to spin $s = (n + 1)/2$ in Hilbert-space dimension
   $d = n + 2 \ge 2$), we construct twice the spin-$s$ angular-momentum matrices
   `spinGenerators n : Fin 3 → Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ`, prove that they form a
   nontrivial Hermitian $\mathfrak{su}(2)$ representation (`instIsSu2RepresentationSpin`),
   identify the $n = 0$ case with `pauliGenerators` (`spinGenerators_zero_eq_pauli`), and
   establish unitary Fer prefix-product factorization as well as commuting termination and
   non-commuting non-vanishing on arbitrary spin-$s$ systems.
2. **Sharpness of the order condition $1 < j$ for precessing termination**: we prove that the
   unit-amplitude Rabi rotating field `rabiUnitDrive` is globally real-analytic on $\mathbb{R}$,
   belongs to the precessing family $\widetilde{\mathcal{A}}$ at order $j = 1$
   (`ferDrive_rabiUnitDrive_one_mem_inFamilyATilde`), and neither belongs to
   $\widetilde{\mathcal{A}}$ nor vanishes at any higher order $1 < j$
   (`not_inFamilyATilde_ferDrive_rabiUnitDrive`, `ferDrive_rabiUnitDrive_ne_zero`).
3. **Sharpness of real-analyticity for self-commuting termination**: using smooth compactly
   supported bump functions built from `Real.smoothTransition` (`smoothBumpUnit`), we construct
   a globally $C^\infty$ drive `smoothNonAnalyticDrive` whose second Fer drive vanishes
   identically (`ferDrive_smoothNonAnalyticDrive_two_eq_zero`, hence lies in $\mathcal{A}$ at
   order $j = 2 > 1$), while `smoothNonAnalyticDrive` itself does not belong to $\mathcal{A}$
   (`not_inFamilyA_smoothNonAnalyticDrive`) and is therefore not globally real-analytic.

## Main declarations

* `Papers.arxiv_2610_27979.spinWeight`, `Papers.arxiv_2610_27979.spinGenerators`,
  `Papers.arxiv_2610_27979.instIsSu2RepresentationSpin`, and
  `Papers.arxiv_2610_27979.spinGenerators_zero_eq_pauli`: spin-$(n + 1)/2$ matrix realization
  of $\mathfrak{su}(2)$ in dimension $n + 2$ and its $n = 0$ identification with the Pauli
  matrices.
* `Papers.arxiv_2610_27979.ferPrefixProduct_spinGenerators_mem_unitaryGroup`,
  `Papers.arxiv_2610_27979.fer_dysonSeriesLeft_spinGenerators_factorization`,
  `Papers.arxiv_2610_27979.ferHamiltonian_spinGenerators_linearXZDrive_ne_zero`, and
  `Papers.arxiv_2610_27979.ferHamiltonian_spinGenerators_staticZDrive_eq_zero`: unitary Fer
  propagator factorization and benchmark separation on arbitrary spin-$s$ systems.
* `Papers.arxiv_2610_27979.analyticOnNhd_precessingVec`,
  `Papers.arxiv_2610_27979.analyticOnNhd_rabiUnitDrive`,
  `Papers.arxiv_2610_27979.ferDrive_rabiUnitDrive_one_mem_inFamilyATilde`,
  `Papers.arxiv_2610_27979.not_inFamilyATilde_ferDrive_rabiUnitDrive`, and
  `Papers.arxiv_2610_27979.ferDrive_rabiUnitDrive_ne_zero`: sharpness of the order threshold
  $1 < j$ in the precessing no-go theorem.
* `Papers.arxiv_2610_27979.smoothBumpUnit`,
  `Papers.arxiv_2610_27979.smoothNonAnalyticDrive`,
  `Papers.arxiv_2610_27979.contDiff_smoothNonAnalyticDrive`,
  `Papers.arxiv_2610_27979.ferDrive_smoothNonAnalyticDrive_two_eq_zero`,
  `Papers.arxiv_2610_27979.not_inFamilyA_smoothNonAnalyticDrive`, and
  `Papers.arxiv_2610_27979.not_analyticOnNhd_smoothNonAnalyticDrive`: $C^\infty$ non-analytic
  counterexample showing that real-analyticity cannot be relaxed to $C^\infty$ smoothness in
  the self-commuting rigidity theorem.

## Source correspondence

* Section I & Section IV, Eq.: `spinWeight`, `spinGenerators`,
  `instIsSu2RepresentationSpin`, `spinGenerators_zero_eq_pauli` (realizing $\mathfrak{su}(2)$
  for a spin of any size in arbitrary dimension $d = n + 2 \ge 2$).
* Section II, Eq., & Section III.B,
  Eq.: `ferPrefixProduct_spinGenerators_mem_unitaryGroup`,
  `fer_dysonSeriesLeft_spinGenerators_factorization`,
  `ferHamiltonian_spinGenerators_linearXZDrive_ne_zero`,
  `ferHamiltonian_spinGenerators_staticZDrive_eq_zero`.
* Section V.A, Theorem 1: `smoothBumpUnit`,
  `smoothNonAnalyticDrive`, `contDiff_smoothNonAnalyticDrive`,
  `ferDrive_smoothNonAnalyticDrive_two_eq_zero`,
  `ferDrive_smoothNonAnalyticDrive_eq_zero_of_one_lt`, `not_inFamilyA_smoothNonAnalyticDrive`,
  `not_analyticOnNhd_smoothNonAnalyticDrive`,
  `ferHamiltonian_spinGenerators_smoothNonAnalyticDrive_eq_zero`,
  `not_operatorInFamilyA_spinGenerators_smoothNonAnalyticDrive`.
* Section V.B, Eq. and Theorem 2: `analyticOnNhd_precessingVec`,
  `analyticOnNhd_rabiUnitDrive`, `ferDrive_rabiUnitDrive_one_mem_inFamilyATilde`,
  `not_inFamilyATilde_ferDrive_rabiUnitDrive`, `ferDrive_rabiUnitDrive_ne_zero`,
  `ferHamiltonian_spinGenerators_rabiUnitDrive_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_27979

open Filter MeasureTheory intervalIntegral
open scoped Topology Nat

/-! ### Arbitrary-Spin $\mathfrak{su}(2)$ Representations -/

section SpinRepresentations

private lemma ite_of_true {α : Sort*} {c : Prop} [Decidable c] (hc : c) (a b : α) :
    (if c then a else b) = a := by
  split_ifs
  rfl

private lemma ite_of_false {α : Sort*} {c : Prop} [Decidable c] (hc : ¬c) (a b : α) :
    (if c then a else b) = b := by
  split_ifs
  rfl

private lemma dite_of_true {α : Sort*} {c : Prop} [Decidable c] (hc : c)
    (a : c → α) (b : ¬c → α) : (if h : c then a h else b h) = a hc := by
  split_ifs
  rfl

private lemma dite_of_false {α : Sort*} {c : Prop} [Decidable c] (hc : ¬c)
    (a : c → α) (b : ¬c → α) : (if h : c then a h else b h) = b hc := by
  split_ifs
  rfl

/-- Off-diagonal coupling weight `√((k + 1) * (n + 1 - k))` for the spin-`(n + 1) / 2`
angular-momentum matrices in dimension `n + 2`. -/
def spinWeight (n k : ℕ) : ℝ :=
  Real.sqrt (((k + 1) * (n + 1 - k) : ℕ) : ℝ)

/-- Definitional expansion of `spinWeight`. -/
theorem spinWeight_def (n k : ℕ) :
    spinWeight n k = Real.sqrt (((k + 1) * (n + 1 - k) : ℕ) : ℝ) :=
  rfl

private lemma spinWeight_sq_of_le (n k : ℕ) (hk : k ≤ n) :
    ((spinWeight n k : ℝ) : ℂ) ^ 2 = ((k : ℂ) + 1) * ((n : ℂ) + 1 - (k : ℂ)) := by
  have hreal : spinWeight n k ^ 2 = ((k : ℝ) + 1) * ((n : ℝ) + 1 - (k : ℝ)) := by
    rw [spinWeight_def, Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [← Complex.ofReal_pow, hreal]
  push_cast
  ring

/-- Twice the spin-`s` angular-momentum matrices (`2s = n + 1`) in dimension `n + 2 ≥ 2`. -/
def spinGenerators (n : ℕ) : Fin 3 → Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ :=
  ![Matrix.of fun i j ↦
      if j.1 = i.1 + 1 then ((spinWeight n i.1 : ℝ) : ℂ)
      else if i.1 = j.1 + 1 then ((spinWeight n j.1 : ℝ) : ℂ)
      else 0,
    Matrix.of fun i j ↦
      if j.1 = i.1 + 1 then -(Complex.I * ((spinWeight n i.1 : ℝ) : ℂ))
      else if i.1 = j.1 + 1 then Complex.I * ((spinWeight n j.1 : ℝ) : ℂ)
      else 0,
    Matrix.of fun i j ↦
      if i = j then (n : ℂ) + 1 - 2 * (i.1 : ℂ)
      else 0]

/-- Definitional expansion of `spinGenerators`. -/
theorem spinGenerators_def (n : ℕ) :
    spinGenerators n =
      ![Matrix.of fun i j ↦
          if j.1 = i.1 + 1 then ((spinWeight n i.1 : ℝ) : ℂ)
          else if i.1 = j.1 + 1 then ((spinWeight n j.1 : ℝ) : ℂ)
          else 0,
        Matrix.of fun i j ↦
          if j.1 = i.1 + 1 then -(Complex.I * ((spinWeight n i.1 : ℝ) : ℂ))
          else if i.1 = j.1 + 1 then Complex.I * ((spinWeight n j.1 : ℝ) : ℂ)
          else 0,
        Matrix.of fun i j ↦
          if i = j then (n : ℂ) + 1 - 2 * (i.1 : ℂ)
          else 0] :=
  rfl

/-- Entrywise evaluation of `spinGenerators n 0`. -/
@[simp, grind =]
theorem spinGenerators_zero_apply (n : ℕ) (i j : Fin (n + 2)) :
    spinGenerators n 0 i j =
      if j.1 = i.1 + 1 then ((spinWeight n i.1 : ℝ) : ℂ)
      else if i.1 = j.1 + 1 then ((spinWeight n j.1 : ℝ) : ℂ)
      else 0 :=
  rfl

/-- Entrywise evaluation of `spinGenerators n 1`. -/
@[simp, grind =]
theorem spinGenerators_one_apply (n : ℕ) (i j : Fin (n + 2)) :
    spinGenerators n 1 i j =
      if j.1 = i.1 + 1 then -(Complex.I * ((spinWeight n i.1 : ℝ) : ℂ))
      else if i.1 = j.1 + 1 then Complex.I * ((spinWeight n j.1 : ℝ) : ℂ)
      else 0 :=
  rfl

/-- Entrywise evaluation of `spinGenerators n 2`. -/
@[simp, grind =]
theorem spinGenerators_two_apply (n : ℕ) (i j : Fin (n + 2)) :
    spinGenerators n 2 i j =
      if i = j then (n : ℂ) + 1 - 2 * (i.1 : ℂ)
      else 0 :=
  rfl

private lemma sum_fin_tridiag {n : ℕ} (i : Fin (n + 2)) (f : Fin (n + 2) → ℂ)
    (hf : ∀ k : Fin (n + 2), k.1 ≠ i.1 + 1 → i.1 ≠ k.1 + 1 → f k = 0) :
    (∑ k : Fin (n + 2), f k) =
      (if hup : i.1 + 1 < n + 2 then f ⟨i.1 + 1, hup⟩ else 0) +
      (if hdn : 0 < i.1 then f ⟨i.1 - 1, by omega⟩ else 0) := by
  classical
  have hsplit : ∀ k : Fin (n + 2),
      f k = (if hup : i.1 + 1 < n + 2 then (if k = ⟨i.1 + 1, hup⟩ then f ⟨i.1 + 1, hup⟩ else 0)
              else 0) +
            (if hdn : 0 < i.1 then (if k = ⟨i.1 - 1, by omega⟩ then f ⟨i.1 - 1, by omega⟩ else 0)
              else 0) := by
    intro k
    have hA : (if hup : i.1 + 1 < n + 2 then
        (if k = ⟨i.1 + 1, hup⟩ then f ⟨i.1 + 1, hup⟩ else 0) else 0) =
        if k.1 = i.1 + 1 then f k else 0 := by
      by_cases h1 : k.1 = i.1 + 1
      · have hup : i.1 + 1 < n + 2 := by omega
        have hk : k = ⟨i.1 + 1, hup⟩ := Fin.ext h1
        rw [dite_of_true hup, ite_of_true hk, ← hk, ite_of_true h1]
      · by_cases hup : i.1 + 1 < n + 2
        · have hk : k ≠ ⟨i.1 + 1, hup⟩ := fun h ↦ h1 (congrArg Fin.val h)
          rw [dite_of_true hup, ite_of_false hk, ite_of_false h1]
        · rw [dite_of_false hup, ite_of_false h1]
    have hB : (if hdn : 0 < i.1 then
        (if k = ⟨i.1 - 1, by omega⟩ then f ⟨i.1 - 1, by omega⟩ else 0) else 0) =
        if i.1 = k.1 + 1 then f k else 0 := by
      by_cases h2 : i.1 = k.1 + 1
      · have hdn : 0 < i.1 := by omega
        have hk_val : k.1 = i.1 - 1 := Nat.eq_sub_of_add_eq h2.symm
        have hk : k = ⟨i.1 - 1, by omega⟩ := Fin.ext hk_val
        rw [dite_of_true hdn, ite_of_true hk, ← hk, ite_of_true h2]
      · by_cases hdn : 0 < i.1
        · have hk : k ≠ ⟨i.1 - 1, by omega⟩ := fun h ↦ h2 (by
            have hv : k.1 = i.1 - 1 := congrArg Fin.val h
            omega)
          rw [dite_of_true hdn, ite_of_false hk, ite_of_false h2]
        · rw [dite_of_false hdn, ite_of_false h2]
    rw [hA, hB]
    by_cases h1 : k.1 = i.1 + 1
    · have h2 : i.1 ≠ k.1 + 1 := by omega
      rw [ite_of_true h1, ite_of_false h2, add_zero]
    · by_cases h2 : i.1 = k.1 + 1
      · rw [ite_of_false h1, ite_of_true h2, zero_add]
      · rw [ite_of_false h1, ite_of_false h2, add_zero, hf k h1 h2]
  rw [Finset.sum_congr rfl (fun k _ ↦ hsplit k), Finset.sum_add_distrib]
  congr 1
  · split_ifs with hup <;> simp
  · split_ifs with hdn <;> simp

private lemma spinGenerators_hermitian (n : ℕ) (a : Fin 3) :
    star (spinGenerators n a) = spinGenerators n a := by
  rw [Matrix.star_eq_conjTranspose]
  ext i j
  rw [Matrix.conjTranspose_apply]
  fin_cases a
  · change star (spinGenerators n 0 j i) = spinGenerators n 0 i j
    rw [spinGenerators_zero_apply, spinGenerators_zero_apply]
    by_cases h1 : j.1 = i.1 + 1
    · have h2 : i.1 ≠ j.1 + 1 := by omega
      rw [ite_of_false h2, ite_of_true h1, ite_of_true h1]
      simp
    · by_cases h2 : i.1 = j.1 + 1
      · rw [ite_of_true h2, ite_of_false h1, ite_of_true h2]
        simp
      · rw [ite_of_false h2, ite_of_false h1, ite_of_false h1, ite_of_false h2]
        simp
  · change star (spinGenerators n 1 j i) = spinGenerators n 1 i j
    rw [spinGenerators_one_apply, spinGenerators_one_apply]
    by_cases h1 : j.1 = i.1 + 1
    · have h2 : i.1 ≠ j.1 + 1 := by omega
      rw [ite_of_false h2, ite_of_true h1, ite_of_true h1]
      simp
    · by_cases h2 : i.1 = j.1 + 1
      · rw [ite_of_true h2, ite_of_false h1, ite_of_true h2]
        simp
      · rw [ite_of_false h2, ite_of_false h1, ite_of_false h1, ite_of_false h2]
        simp
  · change star (spinGenerators n 2 j i) = spinGenerators n 2 i j
    rw [spinGenerators_two_apply, spinGenerators_two_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · have hji : j ≠ i := Ne.symm hij
      rw [ite_of_false hji, ite_of_false hij]
      simp

private lemma spinGenerators_comm_01 (n : ℕ) :
    spinGenerators n 0 * spinGenerators n 1 - spinGenerators n 1 * spinGenerators n 0 =
      (2 * Complex.I) • spinGenerators n 2 := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib]
  let g : Fin (n + 2) → ℂ := fun k ↦
    spinGenerators n 0 i k * spinGenerators n 1 k j -
      spinGenerators n 1 i k * spinGenerators n 0 k j
  have hg_zero : ∀ k : Fin (n + 2), k.1 ≠ i.1 + 1 → i.1 ≠ k.1 + 1 → g k = 0 := by
    intro k h1 h2
    dsimp only [g]
    rw [spinGenerators_zero_apply, spinGenerators_one_apply, spinGenerators_one_apply,
      spinGenerators_zero_apply, ite_of_false h1, ite_of_false h2, ite_of_false h1,
      ite_of_false h2, zero_mul, zero_mul, sub_self]
  change (∑ k : Fin (n + 2), g k) = 2 * Complex.I * spinGenerators n 2 i j
  rw [sum_fin_tridiag i g hg_zero]
  have hup_val :
      (if hup : i.1 + 1 < n + 2 then g ⟨i.1 + 1, hup⟩ else 0) =
        if i = j then 2 * Complex.I * (((i.1 : ℂ) + 1) * ((n : ℂ) + 1 - (i.1 : ℂ))) else 0 := by
    split_ifs with hup hij
    · subst hij
      have hne : i.1 ≠ i.1 + 1 + 1 := by omega
      dsimp only [g]
      rw [spinGenerators_zero_apply, spinGenerators_one_apply, spinGenerators_one_apply,
        spinGenerators_zero_apply]
      dsimp only
      rw [ite_of_true rfl, ite_of_false hne, ite_of_true rfl, ite_of_true rfl,
        ite_of_false hne, ite_of_true rfl]
      have hsq := spinWeight_sq_of_le n i.1 (by omega)
      calc
        ((spinWeight n i.1 : ℝ) : ℂ) * (Complex.I * ((spinWeight n i.1 : ℝ) : ℂ)) -
            -(Complex.I * ((spinWeight n i.1 : ℝ) : ℂ)) * ((spinWeight n i.1 : ℝ) : ℂ)
          = 2 * Complex.I * ((spinWeight n i.1 : ℝ) : ℂ) ^ 2 := by ring
        _ = 2 * Complex.I * (((i.1 : ℂ) + 1) * ((n : ℂ) + 1 - (i.1 : ℂ))) := by rw [hsq]
    · dsimp only [g]
      rw [spinGenerators_zero_apply, spinGenerators_one_apply, spinGenerators_one_apply,
        spinGenerators_zero_apply]
      dsimp only
      have hne1 : i.1 + 1 ≠ j.1 + 1 := fun h ↦ hij (Fin.ext (by omega))
      by_cases h2 : j.1 = i.1 + 1 + 1
      · rw [ite_of_true rfl, ite_of_true h2, ite_of_true rfl, ite_of_true h2]
        ring
      · rw [ite_of_true rfl, ite_of_false h2, ite_of_false hne1, ite_of_true rfl,
          ite_of_false h2, ite_of_false hne1, mul_zero, mul_zero, sub_self]
    · have hi_eq : i.1 = n + 1 := by omega
      simp [hi_eq]
    · rfl
  have hdn_val :
      (if hdn : 0 < i.1 then g ⟨i.1 - 1, by omega⟩ else 0) =
        if i = j then -(2 * Complex.I * ((i.1 : ℂ) * ((n : ℂ) + 2 - (i.1 : ℂ)))) else 0 := by
    split_ifs with hdn hij
    · subst hij
      have hne1 : i.1 - 1 ≠ i.1 + 1 := by omega
      have hsucc : i.1 = i.1 - 1 + 1 := by omega
      dsimp only [g]
      rw [spinGenerators_zero_apply, spinGenerators_one_apply, spinGenerators_one_apply,
        spinGenerators_zero_apply]
      dsimp only
      rw [ite_of_false hne1, ite_of_true hsucc, ite_of_true hsucc,
        ite_of_false hne1, ite_of_true hsucc, ite_of_true hsucc]
      have hsq := spinWeight_sq_of_le n (i.1 - 1) (by omega)
      have hcast : ((i.1 - 1 : ℕ) : ℂ) = (i.1 : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast] at hsq
      calc
        ((spinWeight n (i.1 - 1) : ℝ) : ℂ) * -(Complex.I * ((spinWeight n (i.1 - 1) : ℝ) : ℂ)) -
            Complex.I * ((spinWeight n (i.1 - 1) : ℝ) : ℂ) * ((spinWeight n (i.1 - 1) : ℝ) : ℂ)
          = -(2 * Complex.I * ((spinWeight n (i.1 - 1) : ℝ) : ℂ) ^ 2) := by ring
        _ = -(2 * Complex.I * (((i.1 : ℂ) - 1 + 1) * ((n : ℂ) + 1 - ((i.1 : ℂ) - 1)))) := by
            rw [hsq]
        _ = -(2 * Complex.I * ((i.1 : ℂ) * ((n : ℂ) + 2 - (i.1 : ℂ)))) := by ring
    · dsimp only [g]
      rw [spinGenerators_zero_apply, spinGenerators_one_apply, spinGenerators_one_apply,
        spinGenerators_zero_apply]
      dsimp only
      have hne1 : i.1 - 1 ≠ i.1 + 1 := by omega
      have hsucc : i.1 = i.1 - 1 + 1 := by omega
      have hne2 : j.1 ≠ i.1 - 1 + 1 := fun h ↦ hij (Fin.ext (by omega))
      by_cases h2 : i.1 - 1 = j.1 + 1
      · rw [ite_of_false hne1, ite_of_true hsucc, ite_of_false hne2, ite_of_true h2,
          ite_of_false hne1, ite_of_true hsucc, ite_of_false hne2, ite_of_true h2]
        ring
      · rw [ite_of_false hne1, ite_of_true hsucc, ite_of_false hne2, ite_of_false h2,
          ite_of_false hne1, ite_of_true hsucc, ite_of_false hne2, ite_of_false h2,
          mul_zero, mul_zero, sub_self]
    · have hi0 : i.1 = 0 := by omega
      simp [hi0]
    · rfl
  rw [hup_val, hdn_val, spinGenerators_two_apply]
  by_cases hij : i = j
  · rw [ite_of_true hij, ite_of_true hij, ite_of_true hij]
    ring
  · rw [ite_of_false hij, ite_of_false hij, ite_of_false hij, add_zero, mul_zero]

private lemma spinGenerators_comm_12 (n : ℕ) :
    spinGenerators n 1 * spinGenerators n 2 - spinGenerators n 2 * spinGenerators n 1 =
      (2 * Complex.I) • spinGenerators n 0 := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 :
      (∑ k : Fin (n + 2), spinGenerators n 1 i k * spinGenerators n 2 k j) =
        spinGenerators n 1 i j * spinGenerators n 2 j j := by
    refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun hj ↦ (hj (Finset.mem_univ j)).elim)
    rw [spinGenerators_two_apply, ite_of_false hkj, mul_zero]
  have h2 :
      (∑ k : Fin (n + 2), spinGenerators n 2 i k * spinGenerators n 1 k j) =
        spinGenerators n 2 i i * spinGenerators n 1 i j := by
    refine Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim)
    rw [spinGenerators_two_apply, ite_of_false hki.symm, zero_mul]
  rw [h1, h2, spinGenerators_one_apply, spinGenerators_two_apply, spinGenerators_two_apply,
    spinGenerators_zero_apply, ite_of_true rfl, ite_of_true rfl]
  by_cases hij1 : j.1 = i.1 + 1
  · have hj_cast : (j.1 : ℂ) = (i.1 : ℂ) + 1 := by
      rw [hij1, Nat.cast_add, Nat.cast_one]
    rw [ite_of_true hij1, ite_of_true hij1, hj_cast]
    ring
  · by_cases hji1 : i.1 = j.1 + 1
    · have hi_cast : (i.1 : ℂ) = (j.1 : ℂ) + 1 := by
        rw [hji1, Nat.cast_add, Nat.cast_one]
      rw [ite_of_false hij1, ite_of_true hji1, ite_of_false hij1, ite_of_true hji1, hi_cast]
      ring
    · rw [ite_of_false hij1, ite_of_false hji1, ite_of_false hij1, ite_of_false hji1,
        zero_mul, mul_zero, sub_self, mul_zero]

private lemma spinGenerators_comm_20 (n : ℕ) :
    spinGenerators n 2 * spinGenerators n 0 - spinGenerators n 0 * spinGenerators n 2 =
      (2 * Complex.I) • spinGenerators n 1 := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 :
      (∑ k : Fin (n + 2), spinGenerators n 2 i k * spinGenerators n 0 k j) =
        spinGenerators n 2 i i * spinGenerators n 0 i j := by
    refine Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim)
    rw [spinGenerators_two_apply, ite_of_false hki.symm, zero_mul]
  have h2 :
      (∑ k : Fin (n + 2), spinGenerators n 0 i k * spinGenerators n 2 k j) =
        spinGenerators n 0 i j * spinGenerators n 2 j j := by
    refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun hj ↦ (hj (Finset.mem_univ j)).elim)
    rw [spinGenerators_two_apply, ite_of_false hkj, mul_zero]
  rw [h1, h2, spinGenerators_zero_apply, spinGenerators_two_apply, spinGenerators_two_apply,
    spinGenerators_one_apply, ite_of_true rfl, ite_of_true rfl]
  by_cases hij1 : j.1 = i.1 + 1
  · have hj_cast : (j.1 : ℂ) = (i.1 : ℂ) + 1 := by
      rw [hij1, Nat.cast_add, Nat.cast_one]
    rw [ite_of_true hij1, ite_of_true hij1, hj_cast]
    ring_nf
    simp only [Complex.I_sq]
    ring
  · by_cases hji1 : i.1 = j.1 + 1
    · have hi_cast : (i.1 : ℂ) = (j.1 : ℂ) + 1 := by
        rw [hji1, Nat.cast_add, Nat.cast_one]
      rw [ite_of_false hij1, ite_of_true hji1, ite_of_false hij1, ite_of_true hji1, hi_cast]
      ring_nf
      simp only [Complex.I_sq]
      ring
    · rw [ite_of_false hij1, ite_of_false hji1, ite_of_false hij1, ite_of_false hji1,
        mul_zero, zero_mul, sub_self, mul_zero]

/-- For every `n : ℕ`, the spin-`(n + 1) / 2` generators form a nontrivial Hermitian
representation of $\mathfrak{su}(2)$ in `Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ`. -/
instance instIsSu2RepresentationSpin (n : ℕ) : IsSu2Representation (spinGenerators n) where
  hermitian := spinGenerators_hermitian n
  comm_01 := spinGenerators_comm_01 n
  comm_12 := spinGenerators_comm_12 n
  comm_20 := spinGenerators_comm_20 n
  nontrivial := by
    refine ⟨2, fun h ↦ ?_⟩
    have h00 := congrFun (congrFun h 0) 0
    simp only [spinGenerators_two_apply, ↓reduceIte, Fin.val_zero, CharP.cast_eq_zero, mul_zero,
      sub_zero, Matrix.zero_apply] at h00
    exact Nat.cast_add_one_ne_zero n h00

/-- For `n = 0` (spin `1 / 2`, dimension `2`), `spinGenerators 0` coincides with the standard
Pauli matrices `pauliGenerators`. -/
theorem spinGenerators_zero_eq_pauli : spinGenerators 0 = pauliGenerators := by
  ext a i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [spinGenerators_zero_apply, spinGenerators_one_apply, spinGenerators_two_apply,
      spinWeight_def]
  norm_num

end SpinRepresentations

/-! ### Unitary Propagator Factorization and Benchmarks on Arbitrary Spins -/

section SpinFerWitnesses

open scoped Matrix Matrix.Norms.Operator

/-- Unitarity of every Fer exponential prefix product generated by an arbitrary spin-`(n + 1)/2`
Hamiltonian `t ↦ su2Comb (spinGenerators n) (h t)`. -/
theorem ferPrefixProduct_spinGenerators_mem_unitaryGroup (n : ℕ)
    {h : ℝ → EuclideanSpace ℝ (Fin 3)} (hh : Continuous h) (j : ℕ) (t : ℝ) :
    TauCeti.ferPrefixProduct (fun s ↦ su2Comb (spinGenerators n) (h s)) j t ∈
      Matrix.unitaryGroup (Fin (n + 2)) ℂ := by
  refine Matrix.ferPrefixProduct_mem_unitaryGroup
    ((continuous_su2Comb (spinGenerators n)).comp hh) (fun s ↦ ?_) j t
  rw [← Matrix.star_eq_conjTranspose]
  exact star_su2Comb (spinGenerators n) (h s)

/-- Exact `j`-step Fer factorization of the left Dyson propagator for any continuous drive in an
arbitrary spin-`(n + 1)/2` representation. -/
theorem fer_dysonSeriesLeft_spinGenerators_factorization (n : ℕ)
    {h : ℝ → EuclideanSpace ℝ (Fin 3)} (hh : Continuous h) (j : ℕ) (t : ℝ) :
    TauCeti.dysonSeriesLeft (fun s ↦ (-Complex.I) • su2Comb (spinGenerators n) (h s)) t =
      TauCeti.ferPrefixProduct (fun s ↦ su2Comb (spinGenerators n) (h s)) j t *
        TauCeti.dysonSeriesLeft
          (fun s ↦ (-Complex.I) •
            TauCeti.ferHamiltonian (fun r ↦ su2Comb (spinGenerators n) (h r)) j s) t :=
  TauCeti.fer_dysonSeriesLeft_factorization ((continuous_su2Comb (spinGenerators n)).comp hh) j t

/-- On the non-commuting linear drive `linearXZDrive`, the first Fer remainder Hamiltonian
`ferHamiltonian · 1` is nonzero at `t = 1 / 2` in every spin-`(n + 1)/2` representation. -/
theorem ferHamiltonian_spinGenerators_linearXZDrive_ne_zero (n : ℕ) :
    TauCeti.ferHamiltonian (fun t ↦ su2Comb (spinGenerators n) (linearXZDrive t)) 1 (1 / 2) ≠
      0 := by
  rw [ferHamiltonian_su2Comb_eq (spinGenerators n) analyticOnNhd_linearXZDrive.continuous 1 (1 / 2),
    ne_eq, su2Comb_eq_zero_iff (spinGenerators n)]
  exact su2FerMap_noncomm_ne_zero

/-- On the static commuting drive `staticZDrive`, every higher-order Fer remainder Hamiltonian
(`1 < j`) vanishes identically in every spin-`(n + 1)/2` representation. -/
theorem ferHamiltonian_spinGenerators_staticZDrive_eq_zero (n : ℕ) {j : ℕ} (hj : 1 < j)
    (t : ℝ) :
    TauCeti.ferHamiltonian (fun s ↦ su2Comb (spinGenerators n) (staticZDrive s)) (j - 1) t =
      0 :=
  congrFun
    (ferHamiltonian_ferDrive_eq_zero_of_inFamilyA (spinGenerators n) continuous_const
      inFamilyA_staticZDrive hj) t

end SpinFerWitnesses

/-! ### Sharpness of `1 < j` in the Precessing No-Go Theorem -/

section PrecessingSharpness

private lemma analyticAt_real_cos (x : ℝ) : AnalyticAt ℝ Real.cos x :=
  (Complex.contDiff_cos.real_of_complex.contDiffAt (x := x)).analyticAt

private lemma analyticAt_real_sin (x : ℝ) : AnalyticAt ℝ Real.sin x :=
  (Complex.contDiff_sin.real_of_complex.contDiffAt (x := x)).analyticAt

/-- Every uniformly precessing drive `precessingVec h₀ n ω` is globally real-analytic on `ℝ`. -/
theorem analyticOnNhd_precessingVec (h₀ n : EuclideanSpace ℝ (Fin 3)) (ω : ℝ) :
    AnalyticOnNhd ℝ (precessingVec h₀ n ω) Set.univ := by
  intro t _
  have harg : AnalyticAt ℝ (fun s : ℝ ↦ ω * s) t :=
    analyticAt_const.mul analyticAt_id
  have hcos : AnalyticAt ℝ (fun s : ℝ ↦ Real.cos (ω * s)) t :=
    (analyticAt_real_cos (ω * t)).comp harg
  have hsin : AnalyticAt ℝ (fun s : ℝ ↦ Real.sin (ω * s)) t :=
    (analyticAt_real_sin (ω * t)).comp harg
  have hterm1 : AnalyticAt ℝ (fun s : ℝ ↦ Real.cos (ω * s) • h₀) t :=
    hcos.smul analyticAt_const
  have hterm2 : AnalyticAt ℝ (fun s : ℝ ↦ Real.sin (ω * s) • cross3 h₀ n) t :=
    hsin.smul analyticAt_const
  have hterm3 :
      AnalyticAt ℝ (fun s : ℝ ↦ ((1 - Real.cos (ω * s)) * inner ℝ n h₀) • n) t :=
    ((analyticAt_const.sub hcos).mul analyticAt_const).smul analyticAt_const
  exact (hterm1.add hterm2).add hterm3

/-- The unit-amplitude Rabi rotating field `rabiUnitDrive` is globally real-analytic on `ℝ`. -/
theorem analyticOnNhd_rabiUnitDrive : AnalyticOnNhd ℝ rabiUnitDrive Set.univ :=
  analyticOnNhd_precessingVec (EuclideanSpace.single 0 1) (EuclideanSpace.single 2 1) 1

/-- At order `j = 1`, `ferDrive rabiUnitDrive 1` belongs to `InFamilyATilde`, showing that the
strict inequality `1 < j` in the precessing no-go theorem is sharp. -/
theorem ferDrive_rabiUnitDrive_one_mem_inFamilyATilde :
    InFamilyATilde (ferDrive rabiUnitDrive 1) := by
  rw [ferDrive_one]
  exact inFamilyATilde_rabiUnitDrive

/-- At every higher order `1 < j`, `ferDrive rabiUnitDrive j` fails to belong to
`InFamilyATilde`. -/
theorem not_inFamilyATilde_ferDrive_rabiUnitDrive {j : ℕ} (hj : 1 < j) :
    ¬InFamilyATilde (ferDrive rabiUnitDrive j) := by
  intro hAtilde
  exact not_inFamilyA_rabiUnitDrive
    (su2_precessing_rigidity analyticOnNhd_rabiUnitDrive hj hAtilde).2

/-- For every `1 ≤ j`, the `j`-th Fer drive `ferDrive rabiUnitDrive j` of the Rabi rotating
field is not identically zero. -/
theorem ferDrive_rabiUnitDrive_ne_zero {j : ℕ} (hj : 1 ≤ j) :
    ferDrive rabiUnitDrive j ≠ fun _ ↦ 0 := by
  rcases eq_or_lt_of_le hj with rfl | hj_gt
  · intro hzero
    have h0 : rabiUnitDrive 0 0 = 0 := by
      have := congrFun hzero 0
      rw [ferDrive_one] at this
      exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) this
    simp [rabiUnitDrive_def, EuclideanSpace.single] at h0
  · intro hzero
    have hA : InFamilyA (ferDrive rabiUnitDrive j) := by
      rw [hzero]
      exact zero_mem_inFamilyA
    exact not_inFamilyA_rabiUnitDrive (su2_rigidity analyticOnNhd_rabiUnitDrive hj_gt hA).2

/-- At order `j = 2`, `ferDrive rabiUnitDrive 2` is not identically zero. -/
theorem ferDrive_rabiUnitDrive_two_ne_zero :
    ferDrive rabiUnitDrive 2 ≠ fun _ ↦ 0 :=
  ferDrive_rabiUnitDrive_ne_zero (by decide)

section SpinRabiWitness

open scoped Matrix Matrix.Norms.Operator

/-- In every spin-`(n + 1)/2` representation, the `(j - 1)`-th Fer Hamiltonian of
`rabiUnitDrive` is not identically zero for any `1 ≤ j`. -/
theorem ferHamiltonian_spinGenerators_rabiUnitDrive_ne_zero (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    TauCeti.ferHamiltonian (fun t ↦ su2Comb (spinGenerators n) (rabiUnitDrive t)) (j - 1) ≠
      fun _ ↦ 0 := by
  intro hzero
  apply ferDrive_rabiUnitDrive_ne_zero hj
  refine funext fun t ↦ ?_
  have ht := congrFun hzero t
  rw [ferHamiltonian_ferDrive_eq (spinGenerators n) analyticOnNhd_rabiUnitDrive.continuous j t,
    su2Comb_eq_zero_iff (spinGenerators n)] at ht
  exact ht

end SpinRabiWitness

end PrecessingSharpness

/-! ### Sharpness of Real-Analyticity ($C^\infty$ Non-Analytic Counterexample) -/

section SmoothCounterexample

/-- Smooth compactly supported bump function on `[a, b]` built from `Real.smoothTransition`. -/
def smoothBumpUnit (a b t : ℝ) : ℝ :=
  Real.smoothTransition (t - a) * Real.smoothTransition (b - t)

/-- Definitional expansion of `smoothBumpUnit`. -/
theorem smoothBumpUnit_def (a b t : ℝ) :
    smoothBumpUnit a b t = Real.smoothTransition (t - a) * Real.smoothTransition (b - t) :=
  rfl

/-- Every `smoothBumpUnit a b` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_smoothBumpUnit (a b : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smoothBumpUnit a b) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Real.smoothTransition (t - a)) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Real.smoothTransition (b - t)) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.sub contDiff_id)
  exact h1.mul h2

/-- Every `smoothBumpUnit a b` is differentiable on `ℝ`. -/
theorem differentiable_smoothBumpUnit (a b : ℝ) : Differentiable ℝ (smoothBumpUnit a b) :=
  (contDiff_smoothBumpUnit a b).differentiable (by simp)

/-- The derivative `deriv (smoothBumpUnit a b)` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_deriv_smoothBumpUnit (a b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv (smoothBumpUnit a b)) :=
  (contDiff_infty_iff_deriv.mp (contDiff_smoothBumpUnit a b)).2

/-- `smoothBumpUnit a b` vanishes on `(-∞, a]`. -/
theorem smoothBumpUnit_eq_zero_of_le_left {a b t : ℝ} (ht : t ≤ a) :
    smoothBumpUnit a b t = 0 := by
  rw [smoothBumpUnit_def, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht), zero_mul]

/-- `smoothBumpUnit a b` vanishes on `[b, ∞)`. -/
theorem smoothBumpUnit_eq_zero_of_ge_right {a b t : ℝ} (ht : b ≤ t) :
    smoothBumpUnit a b t = 0 := by
  rw [smoothBumpUnit_def, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht), mul_zero]

private lemma deriv_smoothBumpUnit_eq_zero_of_lt_left {a b t : ℝ} (ht : t < a) :
    deriv (smoothBumpUnit a b) t = 0 := by
  have hev : smoothBumpUnit a b =ᶠ[𝓝 t] fun _ ↦ 0 := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact smoothBumpUnit_eq_zero_of_le_left (le_of_lt hs)
  rw [hev.deriv_eq, deriv_const]

private lemma deriv_smoothBumpUnit_eq_zero_of_gt_right {a b t : ℝ} (ht : b < t) :
    deriv (smoothBumpUnit a b) t = 0 := by
  have hev : smoothBumpUnit a b =ᶠ[𝓝 t] fun _ ↦ 0 := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact smoothBumpUnit_eq_zero_of_ge_right (le_of_lt hs)
  rw [hev.deriv_eq, deriv_const]

/-- `deriv (smoothBumpUnit a b)` vanishes on `(-∞, a]`. -/
theorem deriv_smoothBumpUnit_eq_zero_of_le_left {a b t : ℝ} (ht : t ≤ a) :
    deriv (smoothBumpUnit a b) t = 0 := by
  rcases lt_or_eq_of_le ht with hlt | heq
  · exact deriv_smoothBumpUnit_eq_zero_of_lt_left hlt
  · subst heq
    let u : ℕ → ℝ := fun n ↦ t - 1 / ((n : ℝ) + 1)
    have hu_lim : Tendsto u atTop (𝓝 t) := by
      simpa [u] using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hcont : Continuous (deriv (smoothBumpUnit t b)) :=
      (contDiff_deriv_smoothBumpUnit t b).continuous
    have hlim1 : Tendsto (fun n : ℕ ↦ deriv (smoothBumpUnit t b) (u n)) atTop
        (𝓝 (deriv (smoothBumpUnit t b) t)) :=
      (hcont.tendsto t).comp hu_lim
    have hconst : (fun n : ℕ ↦ deriv (smoothBumpUnit t b) (u n)) = fun _ ↦ 0 := by
      ext n
      apply deriv_smoothBumpUnit_eq_zero_of_lt_left
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      dsimp only [u]
      linarith
    rw [hconst] at hlim1
    exact tendsto_nhds_unique hlim1 tendsto_const_nhds

/-- `deriv (smoothBumpUnit a b)` vanishes on `[b, ∞)`. -/
theorem deriv_smoothBumpUnit_eq_zero_of_ge_right {a b t : ℝ} (ht : b ≤ t) :
    deriv (smoothBumpUnit a b) t = 0 := by
  rcases lt_or_eq_of_le ht with hlt | heq
  · exact deriv_smoothBumpUnit_eq_zero_of_gt_right hlt
  · subst heq
    let u : ℕ → ℝ := fun n ↦ b + 1 / ((n : ℝ) + 1)
    have hu_lim : Tendsto u atTop (𝓝 b) := by
      simpa [u] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hcont : Continuous (deriv (smoothBumpUnit a b)) :=
      (contDiff_deriv_smoothBumpUnit a b).continuous
    have hlim1 : Tendsto (fun n : ℕ ↦ deriv (smoothBumpUnit a b) (u n)) atTop
        (𝓝 (deriv (smoothBumpUnit a b) b)) :=
      (hcont.tendsto b).comp hu_lim
    have hconst : (fun n : ℕ ↦ deriv (smoothBumpUnit a b) (u n)) = fun _ ↦ 0 := by
      ext n
      apply deriv_smoothBumpUnit_eq_zero_of_gt_right
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      dsimp only [u]
      linarith
    rw [hconst] at hlim1
    exact tendsto_nhds_unique hlim1 tendsto_const_nhds

/-- Smooth ($C^\infty$) non-analytic drive consisting of two disjointly supported pulses along
`e₀` on `[1, 2]` and `e₁` on `[3, 4]`. -/
def smoothNonAnalyticDrive (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  deriv (smoothBumpUnit 1 2) t • EuclideanSpace.single 0 1 +
    deriv (smoothBumpUnit 3 4) t • EuclideanSpace.single 1 1

/-- Definitional expansion of `smoothNonAnalyticDrive`. -/
theorem smoothNonAnalyticDrive_def (t : ℝ) :
    smoothNonAnalyticDrive t =
      deriv (smoothBumpUnit 1 2) t • EuclideanSpace.single 0 1 +
        deriv (smoothBumpUnit 3 4) t • EuclideanSpace.single 1 1 :=
  rfl

/-- `smoothNonAnalyticDrive` is infinitely differentiable (`C^∞`) on all of `ℝ`. -/
theorem contDiff_smoothNonAnalyticDrive :
    ContDiff ℝ (⊤ : ℕ∞) smoothNonAnalyticDrive :=
  ((contDiff_deriv_smoothBumpUnit 1 2).smul contDiff_const).add
    ((contDiff_deriv_smoothBumpUnit 3 4).smul contDiff_const)

private lemma ferPrimitive_smoothNonAnalyticDrive (t : ℝ) :
    ferPrimitive smoothNonAnalyticDrive t =
      smoothBumpUnit 1 2 t • EuclideanSpace.single 0 1 +
        smoothBumpUnit 3 4 t • EuclideanSpace.single 1 1 := by
  let F : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
    smoothBumpUnit 1 2 s • EuclideanSpace.single 0 1 +
      smoothBumpUnit 3 4 s • EuclideanSpace.single 1 1
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt F (smoothNonAnalyticDrive s) s := by
    intro s _
    have h1 : HasDerivAt (smoothBumpUnit 1 2) (deriv (smoothBumpUnit 1 2) s) s :=
      (differentiable_smoothBumpUnit 1 2 s).hasDerivAt
    have h2 : HasDerivAt (smoothBumpUnit 3 4) (deriv (smoothBumpUnit 3 4) s) s :=
      (differentiable_smoothBumpUnit 3 4 s).hasDerivAt
    exact (h1.smul_const (EuclideanSpace.single 0 1)).add
      (h2.smul_const (EuclideanSpace.single 1 1))
  have hint : IntervalIntegrable smoothNonAnalyticDrive volume 0 t :=
    contDiff_smoothNonAnalyticDrive.continuous.intervalIntegrable 0 t
  rw [ferPrimitive_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hF0 : F 0 = 0 := by
    simp only [F, smoothBumpUnit_eq_zero_of_le_left (by norm_num : (0 : ℝ) ≤ 1),
      smoothBumpUnit_eq_zero_of_le_left (by norm_num : (0 : ℝ) ≤ 3), zero_smul, add_zero]
  rw [hF0, sub_zero]

private lemma cross3_ferPrimitive_smoothNonAnalyticDrive (t : ℝ) :
    cross3 (ferPrimitive smoothNonAnalyticDrive t) (smoothNonAnalyticDrive t) = 0 := by
  rw [ferPrimitive_smoothNonAnalyticDrive t, smoothNonAnalyticDrive_def t]
  rcases le_or_gt t 2 with ht | ht
  · have ht3 : t ≤ 3 := by linarith
    rw [smoothBumpUnit_eq_zero_of_le_left ht3, deriv_smoothBumpUnit_eq_zero_of_le_left ht3,
      zero_smul, add_zero, add_zero]
    simp only [map_smul, smul_apply, cross3_self, smul_zero]
  · have ht2 : 2 ≤ t := le_of_lt ht
    rw [smoothBumpUnit_eq_zero_of_ge_right ht2, deriv_smoothBumpUnit_eq_zero_of_ge_right ht2,
      zero_smul, zero_add, zero_add]
    simp only [map_smul, smul_apply, cross3_self, smul_zero]

/-- For the smooth non-analytic drive `smoothNonAnalyticDrive`, the second Fer drive
`ferDrive smoothNonAnalyticDrive 2` vanishes identically. -/
theorem ferDrive_smoothNonAnalyticDrive_two_eq_zero :
    ferDrive smoothNonAnalyticDrive 2 = fun _ ↦ 0 := by
  refine funext fun t ↦ ?_
  exact su2FerMap_eq_zero_of_cross3_eq_zero (cross3_ferPrimitive_smoothNonAnalyticDrive t)

/-- Consequently, `ferDrive smoothNonAnalyticDrive 2` belongs to `InFamilyA` at order
`j = 2 > 1`. -/
theorem inFamilyA_ferDrive_smoothNonAnalyticDrive_two :
    InFamilyA (ferDrive smoothNonAnalyticDrive 2) := by
  rw [ferDrive_smoothNonAnalyticDrive_two_eq_zero]
  exact zero_mem_inFamilyA

/-- By the Mean Value Theorem on `[1, 3 / 2]` and `[3, 7 / 2]`, `smoothNonAnalyticDrive` takes
nonzero values along two orthogonal axes `e₀` and `e₁` and therefore does not belong to
`InFamilyA`. -/
theorem not_inFamilyA_smoothNonAnalyticDrive : ¬InFamilyA smoothNonAnalyticDrive := by
  obtain ⟨t₁, ht₁, hslope₁⟩ := exists_deriv_eq_slope (smoothBumpUnit 1 2)
    (by norm_num : (1 : ℝ) < 3 / 2)
    (contDiff_smoothBumpUnit 1 2).continuous.continuousOn
    (differentiable_smoothBumpUnit 1 2).differentiableOn
  obtain ⟨t₂, ht₂, hslope₂⟩ := exists_deriv_eq_slope (smoothBumpUnit 3 4)
    (by norm_num : (3 : ℝ) < 7 / 2)
    (contDiff_smoothBumpUnit 3 4).continuous.continuousOn
    (differentiable_smoothBumpUnit 3 4).differentiableOn
  have hpos_half : 0 < Real.smoothTransition (1 / 2) :=
    Real.smoothTransition.pos_of_pos (by norm_num)
  have hd₁_pos : 0 < deriv (smoothBumpUnit 1 2) t₁ := by
    rw [hslope₁, smoothBumpUnit_eq_zero_of_le_left le_rfl, sub_zero]
    have hb₁ : 0 < smoothBumpUnit 1 2 (3 / 2) := by
      rw [smoothBumpUnit_def, show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num,
        show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num]
      exact mul_pos hpos_half hpos_half
    exact div_pos hb₁ (by norm_num)
  have hd₂_pos : 0 < deriv (smoothBumpUnit 3 4) t₂ := by
    rw [hslope₂, smoothBumpUnit_eq_zero_of_le_left le_rfl, sub_zero]
    have hb₂ : 0 < smoothBumpUnit 3 4 (7 / 2) := by
      rw [smoothBumpUnit_def, show (7 : ℝ) / 2 - 3 = 1 / 2 by norm_num,
        show (4 : ℝ) - 7 / 2 = 1 / 2 by norm_num]
      exact mul_pos hpos_half hpos_half
    exact div_pos hb₂ (by norm_num)
  have ht₁_lt3 : t₁ ≤ 3 := by linarith [ht₁.2]
  have ht₂_gt2 : 2 ≤ t₂ := by linarith [ht₂.1]
  have ht_ne : t₁ ≠ t₂ := by linarith [ht₁.2, ht₂.1]
  intro hA
  have hcross := hA t₁ t₂ ht_ne
  have hcross2 : cross3 (smoothNonAnalyticDrive t₁) (smoothNonAnalyticDrive t₂) 2 = 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hcross
  rw [cross3_apply_two] at hcross2
  have hv₁ : smoothNonAnalyticDrive t₁ =
      deriv (smoothBumpUnit 1 2) t₁ • EuclideanSpace.single 0 1 := by
    rw [smoothNonAnalyticDrive_def, deriv_smoothBumpUnit_eq_zero_of_le_left ht₁_lt3,
      zero_smul, add_zero]
  have hv₂ : smoothNonAnalyticDrive t₂ =
      deriv (smoothBumpUnit 3 4) t₂ • EuclideanSpace.single 1 1 := by
    rw [smoothNonAnalyticDrive_def, deriv_smoothBumpUnit_eq_zero_of_ge_right ht₂_gt2,
      zero_smul, zero_add]
  have he00 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 0 = 1 := by
    simp [EuclideanSpace.single]
  have he01 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
    simp [EuclideanSpace.single]
  have he10 : (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by
    simp [EuclideanSpace.single]
  have he11 : (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 1 = 1 := by
    simp [EuclideanSpace.single]
  rw [hv₁, hv₂, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply,
    he00, he01, he10, he11, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_one, mul_zero, zero_mul, sub_zero] at hcross2
  rcases mul_eq_zero.mp hcross2 with h0 | h0
  · linarith
  · linarith

/-- As a corollary of `su2_rigidity`, `smoothNonAnalyticDrive` is not globally real-analytic on
`ℝ` (separating `ContDiff ℝ (⊤ : ℕ∞)` from `AnalyticOnNhd ℝ · Set.univ`). -/
theorem not_analyticOnNhd_smoothNonAnalyticDrive :
    ¬AnalyticOnNhd ℝ smoothNonAnalyticDrive Set.univ := by
  intro han
  exact not_inFamilyA_smoothNonAnalyticDrive
    (su2_rigidity han (by decide : 1 < 2) inFamilyA_ferDrive_smoothNonAnalyticDrive_two).2

/-- For every `1 < j`, the `j`-th Fer drive `ferDrive smoothNonAnalyticDrive j` vanishes
identically. -/
theorem ferDrive_smoothNonAnalyticDrive_eq_zero_of_one_lt {j : ℕ} (hj : 1 < j) :
    ferDrive smoothNonAnalyticDrive j = fun _ ↦ 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 2 := ⟨j - 2, by omega⟩
  induction k with
  | zero => exact ferDrive_smoothNonAnalyticDrive_two_eq_zero
  | succ m ih =>
    refine funext fun t ↦ ?_
    have hstep : ferDrive smoothNonAnalyticDrive (m + 3) t =
        su2FerMap (ferDrive smoothNonAnalyticDrive (m + 2)) t := rfl
    rw [hstep, ih (by omega)]
    exact su2FerMap_const 0 t

section SpinSmoothWitness

open scoped Matrix Matrix.Norms.Operator

/-- In every spin-`(n + 1)/2` representation, the `(j - 1)`-th Fer Hamiltonian of
`smoothNonAnalyticDrive` vanishes identically for every `1 < j`. -/
theorem ferHamiltonian_spinGenerators_smoothNonAnalyticDrive_eq_zero (n : ℕ) {j : ℕ} (hj : 1 < j)
    (t : ℝ) :
    TauCeti.ferHamiltonian (fun s ↦ su2Comb (spinGenerators n) (smoothNonAnalyticDrive s))
      (j - 1) t = 0 := by
  rw [ferHamiltonian_ferDrive_eq (spinGenerators n)
    contDiff_smoothNonAnalyticDrive.continuous j t,
    congrFun (ferDrive_smoothNonAnalyticDrive_eq_zero_of_one_lt hj) t, su2Comb_zero]

/-- In every spin-`(n + 1)/2` representation, the initial Hamiltonian
`t ↦ su2Comb (spinGenerators n) (smoothNonAnalyticDrive t)` does not commute with itself at all
times. -/
theorem not_operatorInFamilyA_spinGenerators_smoothNonAnalyticDrive (n : ℕ) :
    ¬OperatorInFamilyA (fun t ↦ su2Comb (spinGenerators n) (smoothNonAnalyticDrive t)) := by
  rw [operatorInFamilyA_su2Comb_iff (spinGenerators n)]
  exact not_inFamilyA_smoothNonAnalyticDrive

end SpinSmoothWitness

end SmoothCounterexample

end Papers.arxiv_2610_27979

end
