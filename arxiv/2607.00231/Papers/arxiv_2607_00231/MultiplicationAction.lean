module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roozbeh Gharakhloo, Nicholas S. Witte, "The
   $2j-k$ and $j-2k$ Bi-orthogonal Polynomials on the Unit Circle: Further Properties and
   Riemann-Hilbert Characterizations", arXiv:2607.00231, https://arxiv.org/abs/2607.00231.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00231.PairingsAndTransforms
public import Papers.arxiv_2607_00231.RecurrenceDefs

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Action of the Multiplication Operator in the Polynomial Basis

Monic polynomial basis inversion formulas, multiplication-by-$z$ and multiplication-by-$z^2$
identities in arbitrary monic polynomial bases and for the $2j-k$ bi-orthogonal families `polyP`
and `polyQ`, together with shift relations for the mixed moment integral `mixedMomentIntegral`,
following Gharakhloo and Witte (`arXiv:2607.00231v1`, Section 3). All results in this module are
proved under standard Lean axioms.

## Main declarations

* `X_pow_eq_monic_poly_zero`, `X_pow_eq_monic_poly_one`, `X_pow_eq_monic_poly_two`,
  `X_pow_eq_monic_poly_three`: monomial inversion expansions Eq. (116)--`L1514`.
* `z_mul_monic_poly`, `z_sq_mul_monic_poly`: general multiplication-by-$z$ and -$z^2$ formulas
  in any monic polynomial basis.
* `X_mul_polyP_eq`, `X_mul_polyQ_eq`, `X_sq_mul_polyP_eq`, `X_sq_mul_polyQ_eq`: specializations
  to `polyP` and `polyQ` (Eq. (104), Eq. (108), Eq. (128), Eq. (132)).
* `slantedPairingPQ_sub_add_one`, `slantedPairingPQ_sub_add_two`,
  `slantedPairingPQ_sub_sub_two`, `mixedMomentIntegral_succ_k_eq`,
  `mixedMomentIntegral_add_two_k_eq`, `mixedMomentIntegral_sub_two_k_eq` (and exact-truncation
  corollaries): shift identities for Eq. (103).

## Source correspondence

* Section 3 monomial inversion formulas: `X_pow_eq_monic_poly_zero`--`X_pow_eq_monic_poly_three`.
* Section 3 Lemma 6: `z_mul_monic_poly`, `X_mul_polyP_eq`, `X_mul_polyQ_eq`.
* Section 3 Lemma 7: `z_sq_mul_monic_poly`, `X_sq_mul_polyP_eq`, `X_sq_mul_polyQ_eq`.
* Section 3 Eq. (103): `mixedMomentIntegral_succ_k_eq`, `mixedMomentIntegral_add_two_k_eq`,
  `mixedMomentIntegral_sub_two_k_eq`.
-/

public section

namespace Papers.arxiv_2607_00231

/-! ### Monomial Inversion and General Multiplication Action -/

section MonicBasis

private lemma rem_add {K : Type*} [Semiring K] {m d : ℕ} {π₁ π₂ : Polynomial K}
    (h₁ : (m < d → π₁ = 0) ∧ (d ≤ m → π₁.natDegree ≤ m - d))
    (h₂ : (m < d → π₂ = 0) ∧ (d ≤ m → π₂.natDegree ≤ m - d)) :
    (m < d → π₁ + π₂ = 0) ∧ (d ≤ m → (π₁ + π₂).natDegree ≤ m - d) :=
  ⟨fun hm ↦ by rw [h₁.1 hm, h₂.1 hm, add_zero],
   fun hm ↦ (Polynomial.natDegree_add_le π₁ π₂).trans (max_le (h₁.2 hm) (h₂.2 hm))⟩

private lemma rem_C_sub {K : Type*} [Ring K] {m : ℕ} (d₁ k : ℕ) (hd : 1 ≤ d₁) (c : K)
    {π : Polynomial K} (h : (m - k < d₁ → π = 0) ∧ (d₁ ≤ m - k → π.natDegree ≤ m - k - d₁)) :
    (m < d₁ + k → Polynomial.C c * π = 0) ∧
      (d₁ + k ≤ m → (Polynomial.C c * π).natDegree ≤ m - (d₁ + k)) :=
  ⟨fun hm ↦ by rw [h.1 (by omega), mul_zero],
   fun hm ↦ (Polynomial.natDegree_C_mul_le _ _).trans ((h.2 (by omega)).trans (by omega))⟩

private lemma rem_X_sub {K : Type*} [Ring K] {m : ℕ} (d : ℕ) {π : Polynomial K}
    (h : (m < d + 1 → π = 0) ∧ (d + 1 ≤ m → π.natDegree ≤ m - (d + 1))) :
    (m < d → Polynomial.X * π = 0) ∧ (d ≤ m → (Polynomial.X * π).natDegree ≤ m - d) := by
  refine ⟨fun hm ↦ by rw [h.1 (by omega), mul_zero], fun hm ↦ ?_⟩
  rcases eq_or_lt_of_le hm with rfl | hm1
  · rw [h.1 (by omega), mul_zero]; simp
  · exact Polynomial.natDegree_mul_le.trans (by
      have := Polynomial.natDegree_X_le (R := K); have := h.2 hm1; omega)

private lemma rem_mono {K : Type*} [Semiring K] {m : ℕ} (d₁ d₂ : ℕ) (hd : d₁ ≤ d₂)
    {π : Polynomial K} (h : (m < d₂ → π = 0) ∧ (d₂ ≤ m → π.natDegree ≤ m - d₂)) :
    (m < d₁ → π = 0) ∧ (d₁ ≤ m → π.natDegree ≤ m - d₁) := by
  refine ⟨fun hm ↦ h.1 (lt_of_lt_of_le hm hd), fun hm ↦ ?_⟩
  by_cases hm2 : m < d₂
  · rw [h.1 hm2, Polynomial.natDegree_zero]; exact Nat.zero_le _
  · exact (h.2 (Nat.le_of_not_lt hm2)).trans (by omega)

private lemma subTerm_rem {K : Type*} [Field K] (P : ℕ → Polynomial K) (m d j : ℕ) (hjd : d ≤ j) :
    (m < d → Polynomial.C (seqSubLead P m j) * Polynomial.X ^ (m - j) = 0) ∧
      (d ≤ m → (Polynomial.C (seqSubLead P m j) * Polynomial.X ^ (m - j)).natDegree ≤ m - d) :=
  ⟨fun hm ↦ by rw [seqSubLead_of_gt P (by omega), map_zero, zero_mul],
   fun hm ↦ (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)⟩

private lemma coeff_of_monic_eq {K : Type*} [Field K] {P : ℕ → Polynomial K} {k : ℕ}
    (hk : (P k).Monic ∧ (P k).natDegree = k) :
    (P k).coeff k = 1 ∧ (∀ j, k < j → (P k).coeff j = 0) := by
  have hc : (P k).coeff k = 1 := by
    have h := hk.1.leadingCoeff; rwa [← Polynomial.coeff_natDegree, hk.2] at h
  exact ⟨hc, fun j hj ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hk.2]; exact hj)⟩

private lemma monic_top4_expansion {K : Type*} [Field K] (P : ℕ → Polynomial K) (m : ℕ)
    (hm : (P m).Monic ∧ (P m).natDegree = m) :
    ∃ π : Polynomial K, (m < 4 → π = 0) ∧ (4 ≤ m → π.natDegree ≤ m - 4) ∧
      P m = Polynomial.X ^ m +
        Polynomial.C (seqSubLead P m 1) * Polynomial.X ^ (m - 1) +
        Polynomial.C (seqSubLead P m 2) * Polynomial.X ^ (m - 2) +
        Polynomial.C (seqSubLead P m 3) * Polynomial.X ^ (m - 3) + π := by
  let S : Polynomial K := Polynomial.X ^ m +
    Polynomial.C (seqSubLead P m 1) * Polynomial.X ^ (m - 1) +
    Polynomial.C (seqSubLead P m 2) * Polynomial.X ^ (m - 2) +
    Polynomial.C (seqSubLead P m 3) * Polynomial.X ^ (m - 3)
  have hcoeff : ∀ k : ℕ, m < k ∨ k = m ∨ (1 ≤ m ∧ k = m - 1) ∨
      (2 ≤ m ∧ k = m - 2) ∨ (3 ≤ m ∧ k = m - 3) → S.coeff k = (P m).coeff k := by
    intro k hk
    have hc := coeff_of_monic_eq hm
    have hterm : ∀ j : ℕ, (if k = m - j then seqSubLead P m j else 0) =
        if j ≤ m ∧ k = m - j then (P m).coeff k else 0 := fun j ↦ by
      by_cases hjm : j ≤ m
      · by_cases hkm : k = m - j <;> simp [hjm, hkm]
      · simp [hjm, seqSubLead_of_gt P (Nat.lt_of_not_ge hjm)]
    simp only [S, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
      hterm 1, hterm 2, hterm 3]
    rcases hk with hkgt | hkm | ⟨hm1, hkm⟩ | ⟨hm2, hkm⟩ | ⟨hm3, hkm⟩
    · rw [hc.2 k hkgt]; simp [show k ≠ m by omega, show ¬(1 ≤ m ∧ k = m - 1) by omega,
        show ¬(2 ≤ m ∧ k = m - 2) by omega, show ¬(3 ≤ m ∧ k = m - 3) by omega]
    · rw [hkm, hc.1]; simp [show ¬(1 ≤ m ∧ m = m - 1) by omega,
        show ¬(2 ≤ m ∧ m = m - 2) by omega, show ¬(3 ≤ m ∧ m = m - 3) by omega]
    · rw [hkm]; simp [hm1, show m - 1 ≠ m by omega, show ¬(2 ≤ m ∧ m - 1 = m - 2) by omega,
        show ¬(3 ≤ m ∧ m - 1 = m - 3) by omega]
    · rw [hkm]; simp [hm2, show m - 2 ≠ m by omega, show ¬(1 ≤ m ∧ m - 2 = m - 1) by omega,
        show ¬(3 ≤ m ∧ m - 2 = m - 3) by omega]
    · rw [hkm]; simp [hm3, show m - 3 ≠ m by omega, show ¬(1 ≤ m ∧ m - 3 = m - 1) by omega,
        show ¬(2 ≤ m ∧ m - 3 = m - 2) by omega]
  refine ⟨P m - S, fun hm4 ↦ ?_, fun hm4 ↦ ?_, by ring⟩
  · ext k; rw [Polynomial.coeff_sub, Polynomial.coeff_zero, hcoeff k (by omega), sub_self]
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [Polynomial.coeff_sub, hcoeff k (by omega), sub_self]

/-- Monomial inversion Eq. (116) at zero subleading order:
$z^m = P_m(z) + \pi_{m-1}(z)$. -/
theorem X_pow_eq_monic_poly_zero {K : Type*} [Field K] (P : ℕ → Polynomial K) (m : ℕ)
    (hm : (P m).Monic ∧ (P m).natDegree = m) :
    ∃ π : Polynomial K, (m < 1 → π = 0) ∧ (1 ≤ m → π.natDegree ≤ m - 1) ∧
      Polynomial.X ^ m = P m + π := by
  obtain ⟨π₀, hπ0, hπd, hP⟩ := monic_top4_expansion P m hm
  have hrem := rem_add
    (rem_add (subTerm_rem P m 1 1 (by omega)) (subTerm_rem P m 1 2 (by omega)))
    (rem_add (subTerm_rem P m 1 3 (by omega)) (rem_mono 1 4 (by omega) ⟨hπ0, hπd⟩))
  refine ⟨-(Polynomial.C (seqSubLead P m 1) * Polynomial.X ^ (m - 1) +
    Polynomial.C (seqSubLead P m 2) * Polynomial.X ^ (m - 2) +
    (Polynomial.C (seqSubLead P m 3) * Polynomial.X ^ (m - 3) + π₀)),
    fun hm1 ↦ by rw [hrem.1 hm1, neg_zero],
    fun hm1 ↦ by rw [Polynomial.natDegree_neg]; exact hrem.2 hm1, ?_⟩
  linear_combination -hP

/-- Monomial inversion Eq. (117) at first subleading order:
$z^m = P_m(z) - p_{m,1} P_{m-1}(z) + \pi_{m-2}(z)$. -/
theorem X_pow_eq_monic_poly_one {K : Type*} [Field K] (P : ℕ → Polynomial K) (m : ℕ)
    (hm : ∀ k ≤ m, (P k).Monic ∧ (P k).natDegree = k) :
    ∃ π : Polynomial K, (m < 2 → π = 0) ∧ (2 ≤ m → π.natDegree ≤ m - 2) ∧
      Polynomial.X ^ m = P m - Polynomial.C (seqSubLead P m 1) * P (m - 1) + π := by
  obtain ⟨π₀, hπ0, hπd, hP⟩ := monic_top4_expansion P m (hm m le_rfl)
  obtain ⟨π₁, hπ10, hπ1d, hX1⟩ := X_pow_eq_monic_poly_zero P (m - 1) (hm (m - 1) (Nat.sub_le m 1))
  have hrem := rem_add
    (rem_add (rem_C_sub 1 1 (by omega) (seqSubLead P m 1) ⟨hπ10, hπ1d⟩)
      (subTerm_rem P m 2 2 (by omega)))
    (rem_add (subTerm_rem P m 2 3 (by omega)) (rem_mono 2 4 (by omega) ⟨hπ0, hπd⟩))
  refine ⟨-(Polynomial.C (seqSubLead P m 1) * π₁ +
    Polynomial.C (seqSubLead P m 2) * Polynomial.X ^ (m - 2) +
    (Polynomial.C (seqSubLead P m 3) * Polynomial.X ^ (m - 3) + π₀)),
    fun hm2 ↦ by rw [hrem.1 hm2, neg_zero],
    fun hm2 ↦ by rw [Polynomial.natDegree_neg]; exact hrem.2 hm2, ?_⟩
  linear_combination -hP - Polynomial.C (seqSubLead P m 1) * hX1

/-- Monomial inversion Eq. (118) at second subleading order. -/
theorem X_pow_eq_monic_poly_two {K : Type*} [Field K] (P : ℕ → Polynomial K) (m : ℕ)
    (hm : ∀ k ≤ m, (P k).Monic ∧ (P k).natDegree = k) :
    ∃ π : Polynomial K, (m < 3 → π = 0) ∧ (3 ≤ m → π.natDegree ≤ m - 3) ∧
      Polynomial.X ^ m =
        P m - Polynomial.C (seqSubLead P m 1) * P (m - 1) +
          Polynomial.C (seqSubLead P m 1 * seqSubLead P (m - 1) 1 -
            seqSubLead P m 2) * P (m - 2) + π := by
  obtain ⟨π₀, hπ0, hπd, hP⟩ := monic_top4_expansion P m (hm m le_rfl)
  obtain ⟨π₁, hπ10, hπ1d, hX1⟩ :=
    X_pow_eq_monic_poly_one P (m - 1) fun k hk ↦ hm k (hk.trans (Nat.sub_le m 1))
  obtain ⟨π₂, hπ20, hπ2d, hX2⟩ := X_pow_eq_monic_poly_zero P (m - 2) (hm (m - 2) (Nat.sub_le m 2))
  have hrem := rem_add
    (rem_add (rem_C_sub 2 1 (by omega) (seqSubLead P m 1) ⟨hπ10, hπ1d⟩)
      (rem_C_sub 1 2 (by omega) (seqSubLead P m 2) ⟨hπ20, hπ2d⟩))
    (rem_add (subTerm_rem P m 3 3 (by omega)) (rem_mono 3 4 (by omega) ⟨hπ0, hπd⟩))
  refine ⟨-(Polynomial.C (seqSubLead P m 1) * π₁ + Polynomial.C (seqSubLead P m 2) * π₂ +
    (Polynomial.C (seqSubLead P m 3) * Polynomial.X ^ (m - 3) + π₀)),
    fun hm3 ↦ by rw [hrem.1 hm3, neg_zero],
    fun hm3 ↦ by rw [Polynomial.natDegree_neg]; exact hrem.2 hm3, ?_⟩
  simp only [map_sub, map_mul]
  linear_combination -hP - Polynomial.C (seqSubLead P m 1) * hX1 -
    Polynomial.C (seqSubLead P m 2) * hX2

/-- Monomial inversion at third subleading order (`GW2.tex` L1511--1514). -/
theorem X_pow_eq_monic_poly_three {K : Type*} [Field K] (P : ℕ → Polynomial K) (m : ℕ)
    (hm : ∀ k ≤ m, (P k).Monic ∧ (P k).natDegree = k) :
    ∃ π : Polynomial K, (m < 4 → π = 0) ∧ (4 ≤ m → π.natDegree ≤ m - 4) ∧
      Polynomial.X ^ m =
        P m - Polynomial.C (seqSubLead P m 1) * P (m - 1) +
          Polynomial.C (seqSubLead P m 1 * seqSubLead P (m - 1) 1 -
            seqSubLead P m 2) * P (m - 2) +
          Polynomial.C (seqSubLead P m 2 * seqSubLead P (m - 2) 1 -
            seqSubLead P m 1 * (seqSubLead P (m - 1) 1 * seqSubLead P (m - 2) 1 -
              seqSubLead P (m - 1) 2) -
            seqSubLead P m 3) * P (m - 3) + π := by
  obtain ⟨π₀, hπ0, hπd, hP⟩ := monic_top4_expansion P m (hm m le_rfl)
  obtain ⟨π₁, hπ10, hπ1d, hX1⟩ :=
    X_pow_eq_monic_poly_two P (m - 1) fun k hk ↦ hm k (hk.trans (Nat.sub_le m 1))
  obtain ⟨π₂, hπ20, hπ2d, hX2⟩ :=
    X_pow_eq_monic_poly_one P (m - 2) fun k hk ↦ hm k (hk.trans (Nat.sub_le m 2))
  obtain ⟨π₃, hπ30, hπ3d, hX3⟩ := X_pow_eq_monic_poly_zero P (m - 3) (hm (m - 3) (Nat.sub_le m 3))
  have hrem := rem_add
    (rem_add (rem_C_sub 3 1 (by omega) (seqSubLead P m 1) ⟨hπ10, hπ1d⟩)
      (rem_C_sub 2 2 (by omega) (seqSubLead P m 2) ⟨hπ20, hπ2d⟩))
    (rem_add (rem_C_sub 1 3 (by omega) (seqSubLead P m 3) ⟨hπ30, hπ3d⟩) ⟨hπ0, hπd⟩)
  refine ⟨-(Polynomial.C (seqSubLead P m 1) * π₁ + Polynomial.C (seqSubLead P m 2) * π₂ +
    (Polynomial.C (seqSubLead P m 3) * π₃ + π₀)),
    fun hm4 ↦ by rw [hrem.1 hm4, neg_zero],
    fun hm4 ↦ by rw [Polynomial.natDegree_neg]; exact hrem.2 hm4, ?_⟩
  rw [show m - 1 - 1 = m - 2 by omega] at hX1
  simp only [map_sub, map_mul] at hX1 hX2 ⊢
  linear_combination -hP - Polynomial.C (seqSubLead P m 1) * hX1 -
    Polynomial.C (seqSubLead P m 2) * hX2 - Polynomial.C (seqSubLead P m 3) * hX3

/-- General multiplication-by-$z$ identity Eqs. (104)--(107) in any monic polynomial
basis `{P k}` of exact degree `k`. -/
theorem z_mul_monic_poly {K : Type*} [Field K] (P : ℕ → Polynomial K) (n : ℕ)
    (hmonic : ∀ k ≤ n + 1, (P k).Monic ∧ (P k).natDegree = k) :
    ∃ π : Polynomial K, (n < 3 → π = 0) ∧ (3 ≤ n → π.natDegree ≤ n - 3) ∧
      Polynomial.X * P n =
        P (n + 1) + Polynomial.C (seqMultA0 P n) * P n +
          Polynomial.C (seqMultA1 P n) * P (n - 1) +
          Polynomial.C (seqMultA2 P n) * P (n - 2) + π := by
  obtain ⟨π₁, hπ10, hπ1d, hP1⟩ := monic_top4_expansion P (n + 1) (hmonic (n + 1) le_rfl)
  obtain ⟨π₂, hπ20, hπ2d, hP0⟩ := monic_top4_expansion P n (hmonic n (Nat.le_succ n))
  obtain ⟨πa, hπa0, hπad, hXa⟩ :=
    X_pow_eq_monic_poly_two P n fun k hk ↦ hmonic k (hk.trans (Nat.le_succ n))
  obtain ⟨πb, hπb0, hπbd, hXb⟩ :=
    X_pow_eq_monic_poly_one P (n - 1) fun k hk ↦ hmonic k (hk.trans (by omega))
  obtain ⟨πc, hπc0, hπcd, hXc⟩ :=
    X_pow_eq_monic_poly_zero P (n - 2) (hmonic (n - 2) (by omega))
  have hπ1' : (n < 3 → -π₁ = 0) ∧ (3 ≤ n → (-π₁).natDegree ≤ n - 3) :=
    ⟨fun hn3 ↦ by rw [hπ10 (by omega), neg_zero],
     fun hn3 ↦ by rw [Polynomial.natDegree_neg]; exact (hπ1d (by omega)).trans (by omega)⟩
  have hrem := rem_add (rem_add (rem_X_sub 3 ⟨hπ20, hπ2d⟩) hπ1')
    (rem_add (rem_C_sub 3 0 (by omega) (seqSubLead P n 1 - seqSubLead P (n + 1) 1) ⟨hπa0, hπad⟩)
      (rem_add (rem_C_sub 2 1 (by omega) (seqSubLead P n 2 - seqSubLead P (n + 1) 2) ⟨hπb0, hπbd⟩)
        (rem_C_sub 1 2 (by omega) (seqSubLead P n 3 - seqSubLead P (n + 1) 3) ⟨hπc0, hπcd⟩)))
  refine ⟨Polynomial.X * π₂ + -π₁ +
    (Polynomial.C (seqSubLead P n 1 - seqSubLead P (n + 1) 1) * πa +
      (Polynomial.C (seqSubLead P n 2 - seqSubLead P (n + 1) 2) * πb +
        Polynomial.C (seqSubLead P n 3 - seqSubLead P (n + 1) 3) * πc)),
    hrem.1, hrem.2, ?_⟩
  have hXmul : ∀ j : ℕ, 1 ≤ j →
      Polynomial.C (seqSubLead P n j) * (Polynomial.X * Polynomial.X ^ (n - j)) =
        Polynomial.C (seqSubLead P n j) * Polynomial.X ^ (n + 1 - j) := fun j hj ↦ by
    by_cases hjn : j ≤ n
    · rw [show n + 1 - j = n - j + 1 by omega]; ring
    · simp [seqSubLead_of_gt P (Nat.lt_of_not_ge hjn)]
  have hX1 := hXmul 1 (by omega); have hX2 := hXmul 2 (by omega); have hX3 := hXmul 3 (by omega)
  rw [show n + 1 - 1 = n by omega] at hX1 hP1; rw [show n + 1 - 2 = n - 1 by omega] at hX2 hP1
  rw [show n + 1 - 3 = n - 2 by omega] at hX3 hP1; rw [show n - 1 - 1 = n - 2 by omega] at hXb
  rw [seqMultA0_def, seqMultA1_def, seqMultA2_def]
  simp only [map_sub, map_add, map_mul, map_pow] at hXa hXb hXc ⊢
  have hXp1 := (pow_succ' (Polynomial.X : Polynomial K) n).symm
  linear_combination Polynomial.X * hP0 - hP1 + hXp1 + hX1 + hX2 + hX3 +
    (Polynomial.C (seqSubLead P n 1) - Polynomial.C (seqSubLead P (n + 1) 1)) * hXa +
    (Polynomial.C (seqSubLead P n 2) - Polynomial.C (seqSubLead P (n + 1) 2)) * hXb +
    (Polynomial.C (seqSubLead P n 3) - Polynomial.C (seqSubLead P (n + 1) 3)) * hXc

private lemma seqMultA_base {K : Type*} [Field K] (P : ℕ → Polynomial K) :
    seqMultA1 P 0 = 0 ∧ seqMultA2 P 0 = 0 ∧ seqMultA2 P 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [seqMultA1_def, seqMultA2_def]

private lemma seqMultC_eq_A {K : Type*} [Field K] (P : ℕ → Polynomial K) {n : ℕ} (hn : 1 ≤ n) :
    seqMultC0 P n = seqMultA0 P (n + 1) + seqMultA0 P n ∧
    seqMultC1 P n = seqMultA1 P (n + 1) + seqMultA0 P n * seqMultA0 P n + seqMultA1 P n ∧
    seqMultC2 P n = seqMultA2 P (n + 1) + seqMultA0 P n * seqMultA1 P n +
      seqMultA1 P n * seqMultA0 P (n - 1) + seqMultA2 P n := by
  rw [seqMultC0_def, seqMultC1_def, seqMultC2_def, seqMultA0_def, seqMultA0_def,
    seqMultA0_def, seqMultA1_def, seqMultA1_def, seqMultA2_def, seqMultA2_def,
    show n + 1 - 1 = n by omega, show n - 1 + 1 = n by omega]
  exact ⟨by ring, by ring, by ring⟩

private lemma natDegree_C_mul_rem_le {K : Type*} [Ring K] {n m d : ℕ} (c : K)
    {π : Polynomial K} (h0 : n < d → π = 0) (hd : d ≤ n → π.natDegree ≤ n - d)
    (hnm : n ≤ m + d) : (Polynomial.C c * π).natDegree ≤ m :=
  (Polynomial.natDegree_C_mul_le _ _).trans <| if h : n < d then by
    rw [h0 h, Polynomial.natDegree_zero]; exact Nat.zero_le _
  else (hd (Nat.le_of_not_lt h)).trans (by omega)

private lemma natDegree_add_le_of_le {K : Type*} [Semiring K] {p q : Polynomial K} {m : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ m) : (p + q).natDegree ≤ m :=
  (Polynomial.natDegree_add_le p q).trans (max_le hp hq)

private lemma ring_sq_mul_step {R : Type*} [CommRing R]
    (X P4 P3 P2 P1 P0 Pm1 Pm2 π₀ π₁ πm1 πm2 a0 a1 a2 b0 b1 b2 d0 d1 d2 e0 e1 e2 : R)
    (hX0 : X * P2 = P3 + a0 * P2 + a1 * P1 + a2 * P0 + π₀)
    (hX1 : X * P3 = P4 + b0 * P3 + b1 * P2 + b2 * P1 + π₁)
    (hXm1 : X * P1 = P2 + d0 * P1 + d1 * P0 + d2 * Pm1 + πm1)
    (hXm2 : X * P0 = P1 + e0 * P0 + e1 * Pm1 + e2 * Pm2 + πm2) :
    X ^ 2 * P2 =
      P4 + (b0 + a0) * P3 +
        (b1 + a0 * a0 + a1) * P2 +
        (b2 + a0 * a1 + a1 * d0 + a2) * P1 +
        (X * π₀ + π₁ +
          (a0 * π₀ + (a1 * πm1 + a2 * πm2)) +
          ((a0 * a2 + a1 * d1 + a2 * e0) * P0 +
            ((a1 * d2 + a2 * e1) * Pm1 +
              (a2 * e2) * Pm2))) := by
  linear_combination X * hX0 + hX1 + a0 * hX0 + a1 * hXm1 + a2 * hXm2

private lemma poly_sq_mul_step {K : Type*} [CommRing K]
    (X P4 P3 P2 P1 P0 Pm1 Pm2 π₀ π₁ πm1 πm2 : Polynomial K)
    (a0 a1 a2 b0 b1 b2 d0 d1 d2 e0 e1 e2 : K)
    (hX0 : X * P2 = P3 + Polynomial.C a0 * P2 + Polynomial.C a1 * P1 + Polynomial.C a2 * P0 + π₀)
    (hX1 : X * P3 = P4 + Polynomial.C b0 * P3 + Polynomial.C b1 * P2 + Polynomial.C b2 * P1 + π₁)
    (hXm1 : X * P1 =
      P2 + Polynomial.C d0 * P1 + Polynomial.C d1 * P0 + Polynomial.C d2 * Pm1 + πm1)
    (hXm2 : X * P0 =
      P1 + Polynomial.C e0 * P0 + Polynomial.C e1 * Pm1 + Polynomial.C e2 * Pm2 + πm2) :
    X ^ 2 * P2 =
      P4 + Polynomial.C (b0 + a0) * P3 +
        Polynomial.C (b1 + a0 * a0 + a1) * P2 +
        Polynomial.C (b2 + a0 * a1 + a1 * d0 + a2) * P1 +
        (X * π₀ + π₁ +
          (Polynomial.C a0 * π₀ + (Polynomial.C a1 * πm1 + Polynomial.C a2 * πm2)) +
          (Polynomial.C (a0 * a2 + a1 * d1 + a2 * e0) * P0 +
            (Polynomial.C (a1 * d2 + a2 * e1) * Pm1 +
              Polynomial.C (a2 * e2) * Pm2))) := by
  simp only [map_add, map_mul]
  exact ring_sq_mul_step X P4 P3 P2 P1 P0 Pm1 Pm2 π₀ π₁ πm1 πm2
    (Polynomial.C a0) (Polynomial.C a1) (Polynomial.C a2)
    (Polynomial.C b0) (Polynomial.C b1) (Polynomial.C b2)
    (Polynomial.C d0) (Polynomial.C d1) (Polynomial.C d2)
    (Polynomial.C e0) (Polynomial.C e1) (Polynomial.C e2)
    hX0 hX1 hXm1 hXm2

/-- General multiplication-by-$z^2$ identity Eqs. (128)--(131) in any monic polynomial
basis `{P k}` of exact degree `k`. -/
theorem z_sq_mul_monic_poly {K : Type*} [Field K] (P : ℕ → Polynomial K) (n : ℕ)
    (hmonic : ∀ k ≤ n + 2, (P k).Monic ∧ (P k).natDegree = k) :
    ∃ π : Polynomial K, (n < 2 → π = 0) ∧ (2 ≤ n → π.natDegree ≤ n - 2) ∧
      Polynomial.X ^ 2 * P n =
        P (n + 2) + Polynomial.C (seqMultC0 P n) * P (n + 1) +
          Polynomial.C (seqMultC1 P n) * P n +
          Polynomial.C (seqMultC2 P n) * P (n - 1) + π := by
  obtain ⟨π₀, hπ00, hπ0d, hX0⟩ :=
    z_mul_monic_poly P n fun k hk ↦ hmonic k (hk.trans (by omega))
  obtain ⟨π₁, hπ10, hπ1d, hX1⟩ := z_mul_monic_poly P (n + 1) hmonic
  have hXπ0 := rem_X_sub 2 ⟨hπ00, hπ0d⟩
  have hπ1' : (n < 2 → π₁ = 0) ∧ (2 ≤ n → π₁.natDegree ≤ n - 2) :=
    ⟨fun hn2 ↦ hπ10 (by omega), fun hn2 ↦ (hπ1d (by omega)).trans (by omega)⟩
  have hπ0' := rem_C_sub 2 0 (by omega) (seqMultA0 P n) (rem_mono 2 3 (by omega) ⟨hπ00, hπ0d⟩)
  obtain ⟨hA10, hA20, hA21⟩ := seqMultA_base P
  rcases n with _ | _ | m
  · refine ⟨Polynomial.X * π₀ + π₁ + Polynomial.C (seqMultA0 P 0) * π₀,
      fun _ ↦ by rw [hXπ0.1 (by omega), hπ1'.1 (by omega), hπ0'.1 (by omega), zero_add, add_zero],
      fun h ↦ by omega, ?_⟩
    have hC0 : seqMultC0 P 0 = seqMultA0 P 1 + seqMultA0 P 0 := by
      rw [seqMultC0_def, seqMultA0_def, seqMultA0_def]; ring
    have hC1 : seqMultC1 P 0 = seqMultA1 P 1 + seqMultA0 P 0 * seqMultA0 P 0 := by
      simp only [seqMultC1_def, seqMultA1_def, seqMultA0_def, Nat.zero_add,
        seqSubLead_of_gt P Nat.zero_lt_one, seqSubLead_of_gt P Nat.zero_lt_two,
        seqSubLead_of_gt P Nat.one_lt_two]
      ring
    have hC2 : seqMultC2 P 0 = 0 := by simp [seqMultC2_def]
    rw [hA10, hA20] at hX0; rw [hA21] at hX1; rw [hC0, hC1, hC2]
    simp only [Nat.zero_sub, Nat.zero_add, map_zero, zero_mul, add_zero, map_add, map_mul]
      at hX0 hX1 ⊢
    linear_combination Polynomial.X * hX0 + hX1 + Polynomial.C (seqMultA0 P 0) * hX0
  · refine ⟨Polynomial.X * π₀ + π₁ + Polynomial.C (seqMultA0 P 1) * π₀,
      fun _ ↦ by rw [hXπ0.1 (by omega), hπ1'.1 (by omega), hπ0'.1 (by omega), zero_add, add_zero],
      fun h ↦ by omega, ?_⟩
    obtain ⟨πm1, hπm10, _, hXm1⟩ := z_mul_monic_poly P 0 fun k hk ↦ hmonic k (hk.trans (by omega))
    obtain ⟨hC0, hC1, hC2⟩ := seqMultC_eq_A P (n := 1) le_rfl
    rw [hA21] at hX0 hC2; rw [hA10, hA20, hπm10 (by omega)] at hXm1; rw [hC0, hC1, hC2]
    simp only [Nat.sub_self, map_zero, zero_mul, add_zero, map_add, map_mul] at hX0 hX1 hXm1 ⊢
    linear_combination Polynomial.X * hX0 + hX1 + Polynomial.C (seqMultA0 P 1) * hX0 +
      Polynomial.C (seqMultA1 P 1) * hXm1
  · obtain ⟨πm1, hπm10, hπm1d, hXm1⟩ :=
      z_mul_monic_poly P (m + 1) fun k hk ↦ hmonic k (hk.trans (by omega))
    obtain ⟨πm2, hπm20, hπm2d, hXm2⟩ :=
      z_mul_monic_poly P m fun k hk ↦ hmonic k (hk.trans (by omega))
    have hdP : ∀ j ≤ m, ∀ c : K, (Polynomial.C c * P j).natDegree ≤ m := fun j hj c ↦
      (Polynomial.natDegree_C_mul_le c (P j)).trans (by rw [(hmonic j (by omega)).2]; exact hj)
    let a0 := seqMultA0 P (m + 2)
    let a1 := seqMultA1 P (m + 2)
    let a2 := seqMultA2 P (m + 2)
    let d1 := seqMultA1 P (m + 1)
    let d2 := seqMultA2 P (m + 1)
    let e0 := seqMultA0 P m
    let e1 := seqMultA1 P m
    let e2 := seqMultA2 P m
    let π : Polynomial K :=
      Polynomial.X * π₀ + π₁ +
        (Polynomial.C a0 * π₀ + (Polynomial.C a1 * πm1 + Polynomial.C a2 * πm2)) +
        (Polynomial.C (a0 * a2 + a1 * d1 + a2 * e0) * P m +
          (Polynomial.C (a1 * d2 + a2 * e1) * P (m - 1) +
            Polynomial.C (a2 * e2) * P (m - 2)))
    have hrem : π.natDegree ≤ m :=
      natDegree_add_le_of_le
        (natDegree_add_le_of_le
          (natDegree_add_le_of_le (hXπ0.2 (by omega)) (hπ1'.2 (by omega)))
          (natDegree_add_le_of_le (hπ0'.2 (by omega))
            (natDegree_add_le_of_le
              (natDegree_C_mul_rem_le (m := m) a1 hπm10 hπm1d (by omega))
              (natDegree_C_mul_rem_le (m := m) a2 hπm20 hπm2d (by omega)))))
        (natDegree_add_le_of_le (hdP m le_rfl (a0 * a2 + a1 * d1 + a2 * e0))
          (natDegree_add_le_of_le (hdP (m - 1) (Nat.sub_le m 1) (a1 * d2 + a2 * e1))
            (hdP (m - 2) (Nat.sub_le m 2) (a2 * e2))))
    refine ⟨π, fun h ↦ by omega, fun _ ↦ hrem, ?_⟩
    obtain ⟨hC0, hC1, hC2⟩ := seqMultC_eq_A P (n := m + 2) (by omega)
    rw [hC0, hC1, hC2]
    exact poly_sq_mul_step Polynomial.X (P (m + 4)) (P (m + 3)) (P (m + 2)) (P (m + 1)) (P m)
      (P (m - 1)) (P (m - 2)) π₀ π₁ πm1 πm2
      a0 a1 a2 (seqMultA0 P (m + 3)) (seqMultA1 P (m + 3)) (seqMultA2 P (m + 3))
      (seqMultA0 P (m + 1)) d1 d2 e0 e1 e2 hX0 hX1 hXm1 hXm2

end MonicBasis

/-! ### Specialization to `polyP` and `polyQ` -/

section PQSpecialization

private noncomputable def subMatP {R : Type*} (w : ℤ → R) (r : ℤ) {n : ℕ} (j : Fin (n + 1)) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i' k' ↦ w (2 * (i' : ℤ) - (j.succAbove k' : ℤ) + r)

private lemma unnormPolyP_expansion {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ) (n : ℕ) :
    unnormPolyP w r n = ∑ j : Fin (n + 1),
      Polynomial.C ((-1 : R) ^ (n + (j : ℕ)) * (subMatP w r j).det) * Polynomial.X ^ (j : ℕ) := by
  rw [unnormPolyP_def, Matrix.det_succ_row (unnormMatP w r n) (Fin.last n)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrow : unnormMatP w r n (Fin.last n) j = Polynomial.X ^ (j : ℕ) := by simp [unnormMatP_apply]
  have hsub : (unnormMatP w r n).submatrix (Fin.last n).succAbove j.succAbove =
      Polynomial.C.mapMatrix (subMatP w r j) := by
    ext i' k'; simp [subMatP, Fin.succAbove_last, i'.isLt]
  rw [hrow, hsub, ← RingHom.map_det Polynomial.C (subMatP w r j)]
  simp only [Fin.val_last, map_mul, map_pow, map_neg, map_one]; ring

private lemma unnormPolyP_deg_coeff {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ) (n : ℕ) :
    (unnormPolyP w r n).natDegree ≤ n ∧ (unnormPolyP w r n).coeff n = detD w r n := by
  rw [unnormPolyP_expansion]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ j.isLt), ?_⟩
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (Fin.last n)]
  · rw [Fin.val_last, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      show (-1 : R) ^ (n + n) = 1 by rw [show n + n = 2 * n by ring, pow_mul]; norm_num,
      one_mul, show subMatP w r (Fin.last n) = momentMatD w r n by ext i' k'; simp [subMatP],
      detD_def]
  · intro j _ hj
    exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by simpa using h.symm)) hj
  · intro h; exact absurd (Finset.mem_univ _) h

private noncomputable def subMatQ {R : Type*} (w : ℤ → R) (r : ℤ) {n : ℕ} (i : Fin (n + 1)) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j' k' ↦ w (2 * (i.succAbove j' : ℤ) - (k' : ℤ) + r)

private lemma unnormPolyQ_expansion {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ) (n : ℕ) :
    unnormPolyQ w r n = ∑ i : Fin (n + 1),
      Polynomial.C ((-1 : R) ^ ((i : ℕ) + n) * (subMatQ w r i).det) * Polynomial.X ^ (i : ℕ) := by
  rw [unnormPolyQ_def, Matrix.det_succ_column (unnormMatQ w r n) (Fin.last n)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol : unnormMatQ w r n i (Fin.last n) = Polynomial.X ^ (i : ℕ) := by simp [unnormMatQ_apply]
  have hsub : (unnormMatQ w r n).submatrix i.succAbove (Fin.last n).succAbove =
      Polynomial.C.mapMatrix (subMatQ w r i) := by
    ext j' k'; simp [subMatQ, Fin.succAbove_last, k'.isLt]
  rw [hcol, hsub, ← RingHom.map_det Polynomial.C (subMatQ w r i)]
  simp only [Fin.val_last, map_mul, map_pow, map_neg, map_one]; ring

private lemma unnormPolyQ_deg_coeff {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ) (n : ℕ) :
    (unnormPolyQ w r n).natDegree ≤ n ∧ (unnormPolyQ w r n).coeff n = detD w r n := by
  rw [unnormPolyQ_expansion]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt), ?_⟩
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (Fin.last n)]
  · rw [Fin.val_last, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      show (-1 : R) ^ (n + n) = 1 by rw [show n + n = 2 * n by ring, pow_mul]; norm_num,
      one_mul, show subMatQ w r (Fin.last n) = momentMatD w r n by ext j' k'; simp [subMatQ],
      detD_def]
  · intro i _ hi
    exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by simpa using h.symm)) hi
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma monic_natDegree_of_inv_smul {K : Type*} [Field K] {f : Polynomial K} {n : ℕ}
    {d : K} (hd : d ≠ 0) (hle : f.natDegree ≤ n) (hc : f.coeff n = d) :
    (d⁻¹ • f).Monic ∧ (d⁻¹ • f).natDegree = n := by
  have hle' : (d⁻¹ • f).natDegree ≤ n := by
    rw [Polynomial.smul_eq_C_mul]; exact (Polynomial.natDegree_C_mul_le _ _).trans hle
  have hc' : (d⁻¹ • f).coeff n = 1 := by
    rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, hc, inv_mul_cancel₀ hd]
  exact ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one n hle' hc',
    le_antisymm hle' (Polynomial.le_natDegree_of_ne_zero (by rw [hc']; exact one_ne_zero))⟩

private lemma polyP_monic_natDegree {K : Type*} [Field K] (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hD : detD w r n ≠ 0) : (polyP w r n).Monic ∧ (polyP w r n).natDegree = n := by
  rw [polyP_def]
  exact monic_natDegree_of_inv_smul hD
    (unnormPolyP_deg_coeff w r n).1 (unnormPolyP_deg_coeff w r n).2

private lemma polyQ_monic_natDegree {K : Type*} [Field K] (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hD : detD w r n ≠ 0) : (polyQ w r n).Monic ∧ (polyQ w r n).natDegree = n := by
  rw [polyQ_def]
  exact monic_natDegree_of_inv_smul hD
    (unnormPolyQ_deg_coeff w r n).1 (unnormPolyQ_deg_coeff w r n).2

/-- Action of multiplication by $z$ on `polyP` (Eqs. (104)--(107)). -/
theorem X_mul_polyP_eq {K : Type*} [Field K] (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hD : ∀ k ≤ n + 1, detD w r k ≠ 0) :
    ∃ π : Polynomial K, (n < 3 → π = 0) ∧ (3 ≤ n → π.natDegree ≤ n - 3) ∧
      Polynomial.X * polyP w r n =
        polyP w r (n + 1) + Polynomial.C (multCoeffA0 w r n) * polyP w r n +
          Polynomial.C (multCoeffA1 w r n) * polyP w r (n - 1) +
          Polynomial.C (multCoeffA2 w r n) * polyP w r (n - 2) + π := by
  simpa only [← multCoeffA0_def, ← multCoeffA1_def, ← multCoeffA2_def] using
    z_mul_monic_poly (polyP w r) n fun k hk ↦ polyP_monic_natDegree w r k (hD k hk)

/-- Action of multiplication by $z$ on `polyQ` (Eqs. (108)--(111)). -/
theorem X_mul_polyQ_eq {K : Type*} [Field K] (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hD : ∀ k ≤ n + 1, detD w r k ≠ 0) :
    ∃ π : Polynomial K, (n < 3 → π = 0) ∧ (3 ≤ n → π.natDegree ≤ n - 3) ∧
      Polynomial.X * polyQ w r n =
        polyQ w r (n + 1) + Polynomial.C (multCoeffB0 w r n) * polyQ w r n +
          Polynomial.C (multCoeffB1 w r n) * polyQ w r (n - 1) +
          Polynomial.C (multCoeffB2 w r n) * polyQ w r (n - 2) + π := by
  simpa only [← multCoeffB0_def, ← multCoeffB1_def, ← multCoeffB2_def] using
    z_mul_monic_poly (polyQ w r) n fun k hk ↦ polyQ_monic_natDegree w r k (hD k hk)

/-- Action of multiplication by $z^2$ on `polyP` (Eqs. (128)--(131)). -/
theorem X_sq_mul_polyP_eq {K : Type*} [Field K] (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hD : ∀ k ≤ n + 2, detD w r k ≠ 0) :
    ∃ π : Polynomial K, (n < 2 → π = 0) ∧ (2 ≤ n → π.natDegree ≤ n - 2) ∧
      Polynomial.X ^ 2 * polyP w r n =
        polyP w r (n + 2) + Polynomial.C (multCoeffC0 w r n) * polyP w r (n + 1) +
          Polynomial.C (multCoeffC1 w r n) * polyP w r n +
          Polynomial.C (multCoeffC2 w r n) * polyP w r (n - 1) + π := by
  simpa only [← multCoeffC0_def, ← multCoeffC1_def, ← multCoeffC2_def] using
    z_sq_mul_monic_poly (polyP w r) n fun k hk ↦ polyP_monic_natDegree w r k (hD k hk)

/-- Action of multiplication by $z^2$ on `polyQ` (Eqs. (132)--(135)). -/
theorem X_sq_mul_polyQ_eq {K : Type*} [Field K] (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hD : ∀ k ≤ n + 2, detD w r k ≠ 0) :
    ∃ π : Polynomial K, (n < 2 → π = 0) ∧ (2 ≤ n → π.natDegree ≤ n - 2) ∧
      Polynomial.X ^ 2 * polyQ w r n =
        polyQ w r (n + 2) + Polynomial.C (multCoeffD0 w r n) * polyQ w r (n + 1) +
          Polynomial.C (multCoeffD1 w r n) * polyQ w r n +
          Polynomial.C (multCoeffD2 w r n) * polyQ w r (n - 1) + π := by
  simpa only [← multCoeffD0_def, ← multCoeffD1_def, ← multCoeffD2_def] using
    z_sq_mul_monic_poly (polyQ w r) n fun k hk ↦ polyQ_monic_natDegree w r k (hD k hk)

end PQSpecialization

/-! ### Mixed Moment Integral Shift Identities -/

section MixedMomentRelations

/-- Algebraic shift identity on `slantedPairingPQ` increasing `k` by `1` via left multiplication
by `Polynomial.X`. -/
theorem slantedPairingPQ_sub_add_one {R : Type*} [CommRing R] (w : ℤ → R) (r k : ℤ)
    (f g : Polynomial R) :
    slantedPairingPQ w (r - (k + 1)) f g =
      slantedPairingPQ w (r - k) (Polynomial.X * f) g := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [mul_add, slantedPairingPQ_add_left, ihp, ihq]
  | monomial j a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, mul_smul_comm,
      slantedPairingPQ_smul_left, slantedPairingPQ_smul_left]
    congr 1
    induction g using Polynomial.induction_on' with
    | add p q ihp ihq => simp only [slantedPairingPQ_add_right, ihp, ihq]
    | monomial i b =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul,
        slantedPairingPQ_smul_right, ← pow_succ', slantedPairingPQ_X_pow]
      congr 2; push_cast; ring

/-- Algebraic shift identity on `slantedPairingPQ` increasing `k` by `2` via left multiplication
by `Polynomial.X ^ 2`. -/
theorem slantedPairingPQ_sub_add_two {R : Type*} [CommRing R] (w : ℤ → R) (r k : ℤ)
    (f g : Polynomial R) :
    slantedPairingPQ w (r - (k + 2)) f g =
      slantedPairingPQ w (r - k) (Polynomial.X ^ 2 * f) g := by
  rw [show r - (k + 2) = r - ((k + 1) + 1) by ring, slantedPairingPQ_sub_add_one,
    slantedPairingPQ_sub_add_one, ← mul_assoc, ← sq]

/-- Algebraic shift identity on `slantedPairingPQ` decreasing `k` by `2` via right
multiplication by `Polynomial.X`. -/
theorem slantedPairingPQ_sub_sub_two {R : Type*} [CommRing R] (w : ℤ → R) (r k : ℤ)
    (f g : Polynomial R) :
    slantedPairingPQ w (r - (k - 2)) f g =
      slantedPairingPQ w (r - k) f (Polynomial.X * g) := by
  induction g using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [mul_add, slantedPairingPQ_add_right, ihp, ihq]
  | monomial i b =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, mul_smul_comm,
      slantedPairingPQ_smul_right, slantedPairingPQ_smul_right]
    congr 1
    induction f using Polynomial.induction_on' with
    | add p q ihp ihq => simp only [slantedPairingPQ_add_left, ihp, ihq]
    | monomial j a =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul,
        slantedPairingPQ_smul_left, ← pow_succ', slantedPairingPQ_X_pow]
      congr 2; push_cast; ring

private lemma slantedPairingPQ_sum_left {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (w : ℤ → R) (r : ℤ) (f : ι → Polynomial R) (g : Polynomial R) :
    slantedPairingPQ w r (∑ i ∈ s, f i) g = ∑ i ∈ s, slantedPairingPQ w r (f i) g := by
  classical
  exact Finset.induction_on s (by simp) fun i s hi ih ↦ by
    rw [Finset.sum_insert hi, slantedPairingPQ_add_left, ih, Finset.sum_insert hi]

private lemma slantedPairingPQ_sum_right {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (w : ℤ → R) (r : ℤ) (f : Polynomial R) (g : ι → Polynomial R) :
    slantedPairingPQ w r f (∑ i ∈ s, g i) = ∑ i ∈ s, slantedPairingPQ w r f (g i) := by
  classical
  exact Finset.induction_on s (by simp) fun i s hi ih ↦ by
    rw [Finset.sum_insert hi, slantedPairingPQ_add_right, ih, Finset.sum_insert hi]

private lemma slantedPairingPQ_polyP_X_pow_zero {K : Type*} [Field K] (w : ℤ → K) (r : ℤ)
    {n ℓ : ℕ} (hℓ : ℓ < n) :
    slantedPairingPQ w r (polyP w r n) (Polynomial.X ^ ℓ) = 0 := by
  rw [polyP_def, slantedPairingPQ_smul_left, unnormPolyP_expansion, slantedPairingPQ_sum_left]
  simp_rw [← Polynomial.smul_eq_C_mul, slantedPairingPQ_smul_left, slantedPairingPQ_X_pow]
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun i j : Fin (n + 1) ↦
    if (i : ℕ) < n then w (2 * (i : ℤ) - (j : ℤ) + r) else w (2 * (ℓ : ℤ) - (j : ℤ) + r)
  have hdet : (∑ j : Fin (n + 1),
      (-1 : K) ^ (n + (j : ℕ)) * (subMatP w r j).det * w (2 * (ℓ : ℤ) - (j : ℤ) + r)) =
      M.det := by
    rw [Matrix.det_succ_row M (Fin.last n)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show M (Fin.last n) j = w (2 * (ℓ : ℤ) - (j : ℤ) + r) by simp [M],
      show M.submatrix (Fin.last n).succAbove j.succAbove = subMatP w r j by
        ext i' k'; simp [M, subMatP, Fin.succAbove_last, i'.isLt], Fin.val_last]
    ring
  rw [hdet, Matrix.det_zero_of_row_eq (i := ⟨ℓ, Nat.lt_succ_of_lt hℓ⟩) (j := Fin.last n)
    (fun h ↦ absurd (congr_arg Fin.val h) (by simp [hℓ.ne])) (by ext j; simp [M, hℓ]), mul_zero]

private lemma slantedPairingPQ_X_pow_polyQ_zero {K : Type*} [Field K] (w : ℤ → K) (r : ℤ)
    {m ℓ : ℕ} (hℓ : ℓ < m) :
    slantedPairingPQ w r (Polynomial.X ^ ℓ) (polyQ w r m) = 0 := by
  rw [polyQ_def, slantedPairingPQ_smul_right, unnormPolyQ_expansion, slantedPairingPQ_sum_right]
  simp_rw [← Polynomial.smul_eq_C_mul, slantedPairingPQ_smul_right, slantedPairingPQ_X_pow]
  let N : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun i j : Fin (m + 1) ↦
    if (j : ℕ) < m then w (2 * (i : ℤ) - (j : ℤ) + r) else w (2 * (i : ℤ) - (ℓ : ℤ) + r)
  have hdet : (∑ i : Fin (m + 1),
      (-1 : K) ^ ((i : ℕ) + m) * (subMatQ w r i).det * w (2 * (i : ℤ) - (ℓ : ℤ) + r)) =
      N.det := by
    rw [Matrix.det_succ_column N (Fin.last m)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show N i (Fin.last m) = w (2 * (i : ℤ) - (ℓ : ℤ) + r) by simp [N],
      show N.submatrix i.succAbove (Fin.last m).succAbove = subMatQ w r i by
        ext j' k'; simp [N, subMatQ, Fin.succAbove_last, k'.isLt], Fin.val_last]
    ring
  rw [hdet, Matrix.det_zero_of_column_eq (i := ⟨ℓ, Nat.lt_succ_of_lt hℓ⟩) (j := Fin.last m)
    (fun h ↦ absurd (congr_arg Fin.val h) (by simp [hℓ.ne])) (fun i ↦ by simp [N, hℓ]), mul_zero]

private lemma slantedPairingPQ_sub_nat_X_pow {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ)
    (t j : ℕ) (g : Polynomial R) :
    slantedPairingPQ w (r - (t : ℤ)) (Polynomial.X ^ j) g =
      slantedPairingPQ w r (Polynomial.X ^ (j + t)) g := by
  induction t generalizing j with
  | zero => simp
  | succ t ih => rw [Nat.cast_succ, slantedPairingPQ_sub_add_one, ← pow_succ', ih (j + 1)]; ring_nf

private lemma slantedPairingPQ_sub_neg_even_X_pow {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ)
    (f : Polynomial R) (t j : ℕ) :
    slantedPairingPQ w (r - (-2 * (t : ℤ))) f (Polynomial.X ^ j) =
      slantedPairingPQ w r f (Polynomial.X ^ (j + t)) := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_succ, show r - (-2 * ((t : ℤ) + 1)) = r - ((-2 * (t : ℤ)) - 2) by ring,
      slantedPairingPQ_sub_sub_two, ← pow_succ', ih (j + 1)]
    ring_nf

private lemma slantedPairingPQ_rem_polyQ_zero {K : Type*} [Field K] (w : ℤ → K) (r k : ℤ)
    {n m d : ℕ} (π : Polynomial K) (hπ0 : n < d → π = 0) (hπd : d ≤ n → π.natDegree ≤ n - d)
    (hcond : n < d ∨ (0 ≤ k ∧ (n : ℤ) + k < (m : ℤ) + d)) :
    slantedPairingPQ w (r - k) π (polyQ w r m) = 0 := by
  by_cases hnd : n < d
  · rw [hπ0 hnd, slantedPairingPQ_zero_left]
  · rcases hcond with hlt | ⟨hk0, hnm⟩
    · exact absurd hlt hnd
    · obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
      have hdeg := hπd (Nat.le_of_not_lt hnd)
      rw [Polynomial.as_sum_range' π (π.natDegree + 1) (Nat.lt_succ_self _),
        slantedPairingPQ_sum_left]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul,
        slantedPairingPQ_smul_left, slantedPairingPQ_sub_nat_X_pow,
        slantedPairingPQ_X_pow_polyQ_zero w r (by have := Finset.mem_range.mp hj; omega), mul_zero]

private lemma slantedPairingPQ_polyP_sub_neg_even_right_zero {K : Type*} [Field K] (w : ℤ → K)
    (r : ℤ) {t n d : ℕ} (π : Polynomial K) (hπ : π.natDegree ≤ d) (hdn : d + t < n) :
    slantedPairingPQ w (r - (-2 * (t : ℤ))) (polyP w r n) π = 0 := by
  rw [Polynomial.as_sum_range' π (π.natDegree + 1) (Nat.lt_succ_self _),
    slantedPairingPQ_sum_right]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, slantedPairingPQ_smul_right,
    slantedPairingPQ_sub_neg_even_X_pow,
    slantedPairingPQ_polyP_X_pow_zero w r (by have := Finset.mem_range.mp hj; omega), mul_zero]

/-- Mixed moment integral Eq. (103) shift by $k \mapsto k + 1$ with remainder polynomial of
degree at most $n - 3$. -/
theorem mixedMomentIntegral_succ_k_eq {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (r k : ℤ) (n m : ℕ) (hD : ∀ j ≤ n + 1, detD (circleMoment w) r j ≠ 0) :
    ∃ π : Polynomial ℂ, (n < 3 → π = 0) ∧ (3 ≤ n → π.natDegree ≤ n - 3) ∧
      mixedMomentIntegral w r (k + 1) n m =
        mixedMomentIntegral w r k (n + 1) m +
          multCoeffA0 (circleMoment w) r n * mixedMomentIntegral w r k n m +
          multCoeffA1 (circleMoment w) r n * mixedMomentIntegral w r k (n - 1) m +
          multCoeffA2 (circleMoment w) r n * mixedMomentIntegral w r k (n - 2) m +
          slantedPairingPQ (circleMoment w) (r - k) π (polyQ (circleMoment w) r m) := by
  obtain ⟨π, hπ0, hπd, hP⟩ := X_mul_polyP_eq (circleMoment w) r n hD
  refine ⟨π, hπ0, hπd, ?_⟩
  simp only [mixedMomentIntegral_eq_circleSlantedPairingPQ,
    circleSlantedPairingPQ_eq_slantedPairingPQ hw]
  rw [slantedPairingPQ_sub_add_one, hP]
  simp only [slantedPairingPQ_add_left, ← Polynomial.smul_eq_C_mul, slantedPairingPQ_smul_left]

/-- Exact 4-term mixed moment integral shift $k \mapsto k + 1$ when either $n < 3$ or
$0 \le k$ and $n + k \le m + 2$. -/
theorem mixedMomentIntegral_succ_k_exact {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (r k : ℤ) (n m : ℕ) (hD : ∀ j ≤ n + 1, detD (circleMoment w) r j ≠ 0)
    (hcond : n < 3 ∨ (0 ≤ k ∧ (n : ℤ) + k ≤ (m : ℤ) + 2)) :
    mixedMomentIntegral w r (k + 1) n m =
      mixedMomentIntegral w r k (n + 1) m +
        multCoeffA0 (circleMoment w) r n * mixedMomentIntegral w r k n m +
        multCoeffA1 (circleMoment w) r n * mixedMomentIntegral w r k (n - 1) m +
        multCoeffA2 (circleMoment w) r n * mixedMomentIntegral w r k (n - 2) m := by
  obtain ⟨π, hπ0, hπd, heq⟩ := mixedMomentIntegral_succ_k_eq hw r k n m hD
  rw [heq, slantedPairingPQ_rem_polyQ_zero (circleMoment w) r k π hπ0 hπd
    (hcond.imp_right fun ⟨hk, hnm⟩ ↦ ⟨hk, by omega⟩), add_zero]

/-- Exact 4-term specialization of `mixedMomentIntegral` at $k = 1$ when $n \le m + 2$. -/
theorem mixedMomentIntegral_one_eq {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (r : ℤ) (n m : ℕ) (hD : ∀ j ≤ n + 1, detD (circleMoment w) r j ≠ 0) (hnm : n ≤ m + 2) :
    mixedMomentIntegral w r 1 n m =
      mixedMomentIntegral w r 0 (n + 1) m +
        multCoeffA0 (circleMoment w) r n * mixedMomentIntegral w r 0 n m +
        multCoeffA1 (circleMoment w) r n * mixedMomentIntegral w r 0 (n - 1) m +
        multCoeffA2 (circleMoment w) r n * mixedMomentIntegral w r 0 (n - 2) m := by
  simpa using mixedMomentIntegral_succ_k_exact hw r 0 n m hD (Or.inr ⟨le_rfl, by omega⟩)

/-- Mixed moment integral Eq. (103) shift by $k \mapsto k + 2$ with remainder polynomial of
degree at most $n - 2$. -/
theorem mixedMomentIntegral_add_two_k_eq {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (r k : ℤ) (n m : ℕ) (hD : ∀ j ≤ n + 2, detD (circleMoment w) r j ≠ 0) :
    ∃ π : Polynomial ℂ, (n < 2 → π = 0) ∧ (2 ≤ n → π.natDegree ≤ n - 2) ∧
      mixedMomentIntegral w r (k + 2) n m =
        mixedMomentIntegral w r k (n + 2) m +
          multCoeffC0 (circleMoment w) r n * mixedMomentIntegral w r k (n + 1) m +
          multCoeffC1 (circleMoment w) r n * mixedMomentIntegral w r k n m +
          multCoeffC2 (circleMoment w) r n * mixedMomentIntegral w r k (n - 1) m +
          slantedPairingPQ (circleMoment w) (r - k) π (polyQ (circleMoment w) r m) := by
  obtain ⟨π, hπ0, hπd, hP⟩ := X_sq_mul_polyP_eq (circleMoment w) r n hD
  refine ⟨π, hπ0, hπd, ?_⟩
  simp only [mixedMomentIntegral_eq_circleSlantedPairingPQ,
    circleSlantedPairingPQ_eq_slantedPairingPQ hw]
  rw [slantedPairingPQ_sub_add_two, hP]
  simp only [slantedPairingPQ_add_left, ← Polynomial.smul_eq_C_mul, slantedPairingPQ_smul_left]

/-- Exact 4-term mixed moment integral shift $k \mapsto k + 2$ when either $n < 2$ or
$0 \le k$ and $n + k \le m + 1$. -/
theorem mixedMomentIntegral_add_two_k_exact {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (r k : ℤ) (n m : ℕ) (hD : ∀ j ≤ n + 2, detD (circleMoment w) r j ≠ 0)
    (hcond : n < 2 ∨ (0 ≤ k ∧ (n : ℤ) + k ≤ (m : ℤ) + 1)) :
    mixedMomentIntegral w r (k + 2) n m =
      mixedMomentIntegral w r k (n + 2) m +
        multCoeffC0 (circleMoment w) r n * mixedMomentIntegral w r k (n + 1) m +
        multCoeffC1 (circleMoment w) r n * mixedMomentIntegral w r k n m +
        multCoeffC2 (circleMoment w) r n * mixedMomentIntegral w r k (n - 1) m := by
  obtain ⟨π, hπ0, hπd, heq⟩ := mixedMomentIntegral_add_two_k_eq hw r k n m hD
  rw [heq, slantedPairingPQ_rem_polyQ_zero (circleMoment w) r k π hπ0 hπd
    (hcond.imp_right fun ⟨hk, hnm⟩ ↦ ⟨hk, by omega⟩), add_zero]

/-- Exact 4-term specialization of `mixedMomentIntegral` at $k = 2$ when $n \le m + 1$. -/
theorem mixedMomentIntegral_two_eq {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (r : ℤ) (n m : ℕ) (hD : ∀ j ≤ n + 2, detD (circleMoment w) r j ≠ 0) (hnm : n ≤ m + 1) :
    mixedMomentIntegral w r 2 n m =
      mixedMomentIntegral w r 0 (n + 2) m +
        multCoeffC0 (circleMoment w) r n * mixedMomentIntegral w r 0 (n + 1) m +
        multCoeffC1 (circleMoment w) r n * mixedMomentIntegral w r 0 n m +
        multCoeffC2 (circleMoment w) r n * mixedMomentIntegral w r 0 (n - 1) m := by
  simpa using mixedMomentIntegral_add_two_k_exact hw r 0 n m hD (Or.inr ⟨le_rfl, by omega⟩)

/-- Mixed moment integral Eq. (103) shift by $k \mapsto k - 2$ with remainder polynomial of
degree at most $m - 3$. -/
theorem mixedMomentIntegral_sub_two_k_eq {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (r k : ℤ) (n m : ℕ) (hD : ∀ j ≤ m + 1, detD (circleMoment w) r j ≠ 0) :
    ∃ π : Polynomial ℂ, (m < 3 → π = 0) ∧ (3 ≤ m → π.natDegree ≤ m - 3) ∧
      mixedMomentIntegral w r (k - 2) n m =
        mixedMomentIntegral w r k n (m + 1) +
          multCoeffB0 (circleMoment w) r m * mixedMomentIntegral w r k n m +
          multCoeffB1 (circleMoment w) r m * mixedMomentIntegral w r k n (m - 1) +
          multCoeffB2 (circleMoment w) r m * mixedMomentIntegral w r k n (m - 2) +
          slantedPairingPQ (circleMoment w) (r - k) (polyP (circleMoment w) r n) π := by
  obtain ⟨π, hπ0, hπd, hQ⟩ := X_mul_polyQ_eq (circleMoment w) r m hD
  refine ⟨π, hπ0, hπd, ?_⟩
  simp only [mixedMomentIntegral_eq_circleSlantedPairingPQ,
    circleSlantedPairingPQ_eq_slantedPairingPQ hw]
  rw [slantedPairingPQ_sub_sub_two, hQ]
  simp only [slantedPairingPQ_add_right, ← Polynomial.smul_eq_C_mul, slantedPairingPQ_smul_right]

/-- Exact 4-term mixed moment integral shift $k \mapsto k - 2$ when either $m < 3$ or
$k = -2t$ ($t \in \mathbb{N}$) and $m + t \le n + 2$. -/
theorem mixedMomentIntegral_sub_two_k_exact {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (r k : ℤ) (n m : ℕ) (hD : ∀ j ≤ m + 1, detD (circleMoment w) r j ≠ 0)
    (hcond : m < 3 ∨ ∃ t : ℕ, k = -2 * (t : ℤ) ∧ m + t ≤ n + 2) :
    mixedMomentIntegral w r (k - 2) n m =
      mixedMomentIntegral w r k n (m + 1) +
        multCoeffB0 (circleMoment w) r m * mixedMomentIntegral w r k n m +
        multCoeffB1 (circleMoment w) r m * mixedMomentIntegral w r k n (m - 1) +
        multCoeffB2 (circleMoment w) r m * mixedMomentIntegral w r k n (m - 2) := by
  obtain ⟨π, hπ0, hπd, heq⟩ := mixedMomentIntegral_sub_two_k_eq hw r k n m hD
  rw [heq]; by_cases hm3 : m < 3
  · rw [hπ0 hm3, slantedPairingPQ_zero_right, add_zero]
  · rcases hcond with hlt | ⟨t, rfl, hmn⟩
    · exact absurd hlt hm3
    · rw [slantedPairingPQ_polyP_sub_neg_even_right_zero (circleMoment w) r π
        (hπd (Nat.le_of_not_lt hm3)) (by omega), add_zero]

/-- Exact 4-term specialization of `mixedMomentIntegral` at $k = -2$ when $m \le n + 2$. -/
theorem mixedMomentIntegral_neg_two_eq {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (r : ℤ) (n m : ℕ) (hD : ∀ j ≤ m + 1, detD (circleMoment w) r j ≠ 0) (hmn : m ≤ n + 2) :
    mixedMomentIntegral w r (-2) n m =
      mixedMomentIntegral w r 0 n (m + 1) +
        multCoeffB0 (circleMoment w) r m * mixedMomentIntegral w r 0 n m +
        multCoeffB1 (circleMoment w) r m * mixedMomentIntegral w r 0 n (m - 1) +
        multCoeffB2 (circleMoment w) r m * mixedMomentIntegral w r 0 n (m - 2) := by
  simpa using mixedMomentIntegral_sub_two_k_exact hw r 0 n m hD (Or.inr ⟨0, by simp, by omega⟩)

end MixedMomentRelations

end Papers.arxiv_2607_00231
