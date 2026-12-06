module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anakin Dey and Zeyu Guo, "Debordering Closure
   Results in Determinantal and Pfaffian Ideals", lipics-itcs-2026-49, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2026.49. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.MvPolynomial.DeterminantalIdeal
public import Papers.lipics_itcs_2026_49.ABP
public import Papers.lipics_itcs_2026_49.IsolateCanonical
public import Papers.lipics_itcs_2026_49.MahajanVinay
public import Papers.lipics_itcs_2026_49.OracleCircuit
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Debordering Closure Results for Determinantal Ideals (Main Theorems)

This file combines Lemma 43, Lemma 44, Theorem 42, and the Mahajan–Vinay determinant ABP to
prove the main results of Section 3.3 and Section 1.1:
* `padMatrixToRect` and `aeval_bideterminant_canonical_padMatrixToRect`: padding an `r × r`
  matrix `A` with unit leading principal minors `< r` to an `n × m` matrix evaluates
  `(K_σ | K_σ)(A_{pad})` to `det(A)^t`, where `1 ≤ t ≤ |σ| ≤ d`.
* `theorem_45_abp_oracle_circuit`: for `f ∈ I_{n, m, r}^{det}` nonzero of degree `d` over `F`
  with `|F| ≥ 100 * (d + 1)^3 * ((n + 1)^3 + (m + 1)^3)` and any layered ABP `P` on `≤ r` vertices,
  a depth-3 `f`-oracle circuit with top addition gate and size
  `O(n m d^4 ℓ r (n^3 + m^3))` computes `P.computePoly` (in characteristic `0` or `> d`) or
  `P.computePoly^{p^k}` with `k ≤ ⌊log_p d⌋` (in characteristic `p > 0`).
* `corollary_46_det_oracle_circuit` and `theorem_6_debordering_det`: instantiating `P` with
  `mahajanVinayABP F t ht` (`1 ≤ t`, `max 2 (t ^ 3) ≤ r`, so `t = Θ(r^{1/3})`) yields a
  depth-3 `f`-oracle circuit of size `O(n m d^4 r^{5/3} (n^3 + m^3))` computing the `t × t`
  determinant in characteristic `0` or `> d` (and its `p^k`-th power in general char `p > 0`),
  as well as joint non-vacuity witnesses over `ℚ` and `ZMod 1000003`.
-/

public section

namespace Papers.lipics_itcs_2026_49

open Finset MvPolynomial Matrix Polynomial

/-! ### Padding `r × r` matrices to `n × m` and evaluating canonical bideterminants -/

/-- Extend an `r × r` matrix `A` to an `n × m` matrix (`r ≤ n`, `r ≤ m`) by placing `1`s on
diagonal entries `[r, min n m)` and `0`s elsewhere. -/
@[expose] noncomputable def padMatrixToRect {R : Type*} [Zero R] [One R] {r n m : ℕ}
    (_hrn : r ≤ n) (_hrm : r ≤ m) (A : Matrix (Fin r) (Fin r) R) : Matrix (Fin n) (Fin m) R :=
  Matrix.of fun i j ↦
    if hi : i.val < r then if hj : j.val < r then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if i.val = j.val then 1 else 0

theorem isAffinePoly_padMatrixToRect {F : Type*} [CommSemiring F] {r n m ℓ : ℕ}
    (hrn : r ≤ n) (hrm : r ≤ m) {A : Matrix (Fin r) (Fin r) (MvPolynomial (Fin ℓ) F)}
    (hA : ∀ i j, LayeredABP.IsAffinePoly (A i j)) :
    ∀ i j, LayeredABP.IsAffinePoly (padMatrixToRect hrn hrm A i j) := by
  intro i j
  simp only [padMatrixToRect, Matrix.of_apply]
  split_ifs
  · exact hA _ _
  · exact LayeredABP.isAffinePoly_zero
  · exact LayeredABP.isAffinePoly_one
  · exact LayeredABP.isAffinePoly_zero

theorem det_submatrix_padMatrixToRect_lt {R : Type*} [CommRing R] {r n m : ℕ}
    (hrn : r ≤ n) (hrm : r ≤ m) (A : Matrix (Fin r) (Fin r) R)
    {k : ℕ} (hkr : k < r) (hkn : k ≤ n) (hkm : k ≤ m) :
    ((padMatrixToRect hrn hrm A).submatrix (Fin.castLE hkn) (Fin.castLE hkm)).det =
      (A.submatrix (Fin.castLE hkr.le) (Fin.castLE hkr.le)).det := by
  congr 1
  apply Matrix.ext; intro i j
  simp only [Matrix.submatrix_apply, padMatrixToRect, Matrix.of_apply, Fin.val_castLE]
  have hi : i.val < r := lt_of_lt_of_le i.isLt hkr.le
  have hj : j.val < r := lt_of_lt_of_le j.isLt hkr.le
  simp [hi, hj]
  rfl

theorem det_submatrix_padMatrixToRect_ge {R : Type*} [CommRing R] {r n m : ℕ}
    (hrn : r ≤ n) (hrm : r ≤ m) (A : Matrix (Fin r) (Fin r) R)
    {k : ℕ} (hrk : r ≤ k) (hkn : k ≤ n) (hkm : k ≤ m) :
    ((padMatrixToRect hrn hrm A).submatrix (Fin.castLE hkn) (Fin.castLE hkm)).det = A.det := by
  have hrk' : r + (k - r) = k := by omega
  let e : Fin r ⊕ Fin (k - r) ≃ Fin k := finSumFinEquiv.trans (finCongr hrk')
  have hsub :
      ((padMatrixToRect hrn hrm A).submatrix (Fin.castLE hkn) (Fin.castLE hkm)).submatrix e e =
      Matrix.fromBlocks A 0 0 (1 : Matrix (Fin (k - r)) (Fin (k - r)) R) := by
    apply Matrix.ext; intro a b
    rcases a with a | a <;> rcases b with b | b
    · have ha : (e (Sum.inl a)).val = a.val := by simp [e]
      have hb : (e (Sum.inl b)).val = b.val := by simp [e]
      simp [padMatrixToRect, ha, hb, a.isLt, b.isLt]
    · have ha : (e (Sum.inl a)).val = a.val := by simp [e]
      have hb : (e (Sum.inr b)).val = r + b.val := by simp [e]
      simp [padMatrixToRect, ha, hb, a.isLt]
    · have ha : (e (Sum.inr a)).val = r + a.val := by simp [e]
      have hb : (e (Sum.inl b)).val = b.val := by simp [e]
      have hne : r + a.val ≠ b.val := by omega
      simp [padMatrixToRect, ha, hb, hne]
    · have ha : (e (Sum.inr a)).val = r + a.val := by simp [e]
      have hb : (e (Sum.inr b)).val = r + b.val := by simp [e]
      simp [padMatrixToRect, ha, hb, Matrix.one_apply, Fin.ext_iff]
  rw [← Matrix.det_submatrix_equiv_self e, hsub, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one]

theorem aeval_bideterminant_canonical_padMatrixToRect (F : Type*) [CommRing F]
    {R : Type*} [CommRing R] [Algebra F R]
    {r n m : ℕ} (σ : YoungDiagram) (hn : σ.rowLen 0 ≤ n) (hm : σ.rowLen 0 ≤ m)
    (hrσ : r ≤ σ.rowLen 0) (_hr1 : 1 ≤ r) (A : Matrix (Fin r) (Fin r) R)
    (hlead : ∀ (k : ℕ) (hk : k < r),
      (A.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det = 1) :
    let t := ((Finset.range (σ.colLen 0)).filter (fun i ↦ r ≤ σ.rowLen i)).card
    1 ≤ t ∧ t ≤ σ.card ∧
    MvPolynomial.aeval (R := F)
      (fun ij : Fin n × Fin m ↦ padMatrixToRect (hrσ.trans hn) (hrσ.trans hm) A ij.1 ij.2)
      (bideterminant F (canonicalTableau σ n hn) (canonicalTableau σ m hm)) = A.det ^ t := by
  intro t
  have h0_mem : 0 < σ.colLen 0 := by
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
    omega
  have ht1 : 1 ≤ t := by
    refine Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 h0_mem, hrσ⟩⟩
  have hcol_le_card : σ.colLen 0 ≤ σ.card := by
    have hinj : ∀ a ∈ Finset.range (σ.colLen 0), (a, 0) ∈ σ.cells := fun a ha ↦ by
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen]
      exact Finset.mem_range.1 ha
    calc σ.colLen 0 = (Finset.range (σ.colLen 0)).card := (Finset.card_range _).symm
      _ = ((Finset.range (σ.colLen 0)).image (fun a ↦ (a, 0))).card :=
          (Finset.card_image_of_injective _ fun a b hab ↦ (Prod.mk.inj hab).1).symm
      _ ≤ σ.cells.card := Finset.card_le_card fun p hp ↦ by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
          exact hinj a ha
      _ = σ.card := rfl
  have ht_card : t ≤ σ.card :=
    (Finset.card_filter_le _ _).trans (by rw [Finset.card_range]; exact hcol_le_card)
  refine ⟨ht1, ht_card, ?_⟩
  rw [aeval_bideterminant]
  have hfac : ∀ i : ℕ,
      ((padMatrixToRect (hrσ.trans hn) (hrσ.trans hm) A).submatrix
        ((canonicalTableau σ n hn).row i) ((canonicalTableau σ m hm).row i)).det =
      if r ≤ σ.rowLen i then A.det else 1 := by
    intro i
    change ((padMatrixToRect (hrσ.trans hn) (hrσ.trans hm) A).submatrix
      (Fin.castLE ((σ.rowLen_anti 0 i (Nat.zero_le i)).trans hn))
      (Fin.castLE ((σ.rowLen_anti 0 i (Nat.zero_le i)).trans hm))).det = _
    split_ifs with hri
    · exact det_submatrix_padMatrixToRect_ge (hrσ.trans hn) (hrσ.trans hm) A hri _ _
    · have hlt : σ.rowLen i < r := Nat.lt_of_not_ge hri
      rw [det_submatrix_padMatrixToRect_lt (hrσ.trans hn) (hrσ.trans hm) A hlt]
      exact hlead (σ.rowLen i) hlt
  simp_rw [hfac, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rfl

/-! ### Algebraic helpers for homogenization and characteristic `p` extraction -/

private lemma exists_prime_pow_mul_not_dvd {p : ℕ} (hp : Nat.Prime p) :
    ∀ t : ℕ, 0 < t → ∃ k b : ℕ, 0 < b ∧ ¬ p ∣ b ∧ t = p ^ k * b := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    by_cases hdvd : p ∣ t
    · obtain ⟨q, hq⟩ := hdvd
      have hq_pos : 0 < q := by
        rcases eq_or_ne q 0 with rfl | hne
        · simp at hq; omega
        · exact Nat.pos_of_ne_zero hne
      have hq_lt : q < t := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      obtain ⟨k, b, hb_pos, hnb, rfl⟩ := ih q hq_lt hq_pos
      refine ⟨k + 1, b, hb_pos, hnb, ?_⟩
      rw [hq, pow_succ']
      ring
    · exact ⟨0, t, ht, hdvd, by simp⟩

private lemma add_pow_prime_pow {A : Type*} [CommRing A] {p : ℕ} (hp : Nat.Prime p)
    [CharP A p] (k : ℕ) (x y : A) :
    (x + y) ^ (p ^ k) = x ^ (p ^ k) + y ^ (p ^ k) := by
  have : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul]

private lemma coeff_one_add_C_mul_X_pow_pow_charZero {F R : Type*} [Field F] [CharZero F]
    [CommRing R] [Algebra F R] (g : R) {D t : ℕ} (hD : 1 ≤ D) (ht : 1 ≤ t) :
    (t : F) ≠ 0 ∧
      ((1 + Polynomial.C g * Polynomial.X ^ D : Polynomial R) ^ t).coeff D =
        (t : F) • g := by
  refine ⟨Nat.cast_ne_zero.2 (by omega), ?_⟩
  have hterm : ∀ j : ℕ,
      (Polynomial.C g * Polynomial.X ^ D : Polynomial R) ^ j * (1 : Polynomial R) ^ (t - j) *
          (t.choose j : Polynomial R) =
        Polynomial.C ((t.choose j : ℕ) • g ^ j) * Polynomial.X ^ (j * D) := by
    intro j
    rw [one_pow, mul_one, mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_comm D j]
    have hnat : (t.choose j : Polynomial R) = Polynomial.C (t.choose j : R) := by simp
    rw [hnat]
    simp [nsmul_eq_mul, mul_comm, mul_left_comm]
  have hfin : (∑ j ∈ Finset.range (t + 1),
      ((Polynomial.C g * Polynomial.X ^ D : Polynomial R) ^ j * (1 : Polynomial R) ^ (t - j) *
        (t.choose j : Polynomial R))).coeff D =
      ∑ j ∈ Finset.range (t + 1),
        (Polynomial.C ((t.choose j : ℕ) • g ^ j) * Polynomial.X ^ (j * D)).coeff D := by
    have hs : ∀ (s : Finset ℕ) (φ : ℕ → Polynomial R),
        (∑ j ∈ s, φ j).coeff D = ∑ j ∈ s, (φ j).coeff D := by
      intro s φ
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
    rw [hs]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (·.coeff D) (hterm j)
  rw [add_comm (1 : Polynomial R), add_pow, hfin, Finset.sum_eq_single 1]
  · simp only [Nat.choose_one_right, one_mul, pow_one]
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.2 fun h ↦ absurd rfl h, nsmul_eq_mul,
      Algebra.smul_def, map_natCast]
  · intro j _ hj
    rw [Polynomial.coeff_C_mul_X_pow]
    have hne : j * D ≠ D := by
      intro h
      have : j * D = 1 * D := by simpa using h
      exact hj (Nat.eq_of_mul_eq_mul_right hD this)
    exact ite_eq_right_iff.2 fun h ↦ absurd h.symm hne
  · intro hnot
    exact absurd (Finset.mem_range.2 (by omega)) hnot

private lemma coeff_one_add_C_mul_X_pow_pow_prime {F R : Type*} [Field F] {p : ℕ}
    (hp : Nat.Prime p) [CharP F p] [CommRing R] [Nontrivial R] [Algebra F R]
    (g : R) {D t : ℕ} (hD : 1 ≤ D) (ht : 1 ≤ t) :
    ∃ k b : ℕ, 0 < b ∧ (b : F) ≠ 0 ∧ p ^ k ≤ t ∧
      ((1 + Polynomial.C g * Polynomial.X ^ D : Polynomial R) ^ t).coeff (D * p ^ k) =
        (b : F) • g ^ (p ^ k) := by
  obtain ⟨k, b, hb_pos, hnb, hteq⟩ := exists_prime_pow_mul_not_dvd hp t ht
  have hbnz : (b : F) ≠ 0 := by
    intro h0
    exact hnb ((CharP.cast_eq_zero_iff F p b).1 h0)
  have hpk_le : p ^ k ≤ t := by
    calc p ^ k = p ^ k * 1 := (mul_one _).symm
      _ ≤ p ^ k * b := Nat.mul_le_mul_left _ hb_pos
      _ = t := hteq.symm
  refine ⟨k, b, hb_pos, hbnz, hpk_le, ?_⟩
  have : CharP R p := charP_of_injective_algebraMap (algebraMap F R).injective p
  have hpow : (1 + Polynomial.C g * Polynomial.X ^ D : Polynomial R) ^ t =
      (1 + Polynomial.C (g ^ (p ^ k)) * Polynomial.X ^ (D * p ^ k)) ^ b := by
    rw [hteq, pow_mul, add_pow_prime_pow hp k, one_pow, mul_pow, ← Polynomial.C_pow, ← pow_mul]
  rw [hpow, add_comm (1 : Polynomial R), add_pow]
  have hDpk : 1 ≤ D * p ^ k := Nat.mul_pos hD (pow_pos hp.pos k)
  have hs : ∀ (s : Finset ℕ) (φ : ℕ → Polynomial R),
      (∑ j ∈ s, φ j).coeff (D * p ^ k) = ∑ j ∈ s, (φ j).coeff (D * p ^ k) := by
    intro s φ
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
  rw [hs, Finset.sum_eq_single 1]
  · simp only [one_pow, mul_one, pow_one, Nat.choose_one_right]
    have hnat : (b : Polynomial R) = Polynomial.C (b : R) := by simp
    rw [hnat, mul_comm _ (Polynomial.C (b : R)), ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow]
    simp [Algebra.smul_def, mul_comm (b : R)]
  · intro j _ hj
    rw [one_pow, mul_one, mul_pow, ← Polynomial.C_pow, ← pow_mul (Polynomial.X : Polynomial R)]
    have hnat : (b.choose j : Polynomial R) = Polynomial.C (b.choose j : R) := by simp
    rw [hnat, mul_comm _ (Polynomial.C (b.choose j : R)), ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow]
    have hne : j * (D * p ^ k) ≠ D * p ^ k := by
      intro h
      have : j * (D * p ^ k) = 1 * (D * p ^ k) := by simpa using h
      exact hj (Nat.eq_of_mul_eq_mul_right hDpk this)
    have hm : D * p ^ k * j ≠ D * p ^ k := by rw [mul_comm]; exact hne
    exact ite_eq_right_iff.2 fun h ↦ absurd h.symm hm
  · intro hnot
    exact absurd (Finset.mem_range.2 (by omega)) hnot

private lemma scale_eval_homog {F : Type*} [CommRing F] {ℓ D : ℕ}
    (g : MvPolynomial (Fin (ℓ + 1)) F) (hg : g.IsHomogeneous D) :
    MvPolynomial.aeval (R := F)
      (Fin.snoc (fun k : Fin ℓ ↦ Polynomial.C (MvPolynomial.X k) * Polynomial.X) Polynomial.X) g =
      Polynomial.C
        (MvPolynomial.aeval (R := F) (Fin.snoc (MvPolynomial.X : Fin ℓ → MvPolynomial (Fin ℓ) F) 1)
          g) *
        Polynomial.X ^ D := by
  classical
  conv_lhs => rw [g.as_sum, map_sum]
  conv_rhs => rw [g.as_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hdeg : ∑ i ∈ e.support, e i = D :=
    (hg.degree_eq_sum_deg_support he).symm
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
    IsScalarTower.algebraMap_apply F (MvPolynomial (Fin ℓ) F) (Polynomial (MvPolynomial (Fin ℓ) F)),
    Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
  have hprodL :
      (MvPolynomial.aeval (R := F)
        (Fin.snoc (fun k : Fin ℓ ↦ Polynomial.C (MvPolynomial.X k : MvPolynomial (Fin ℓ) F) *
          Polynomial.X) Polynomial.X : Fin (ℓ + 1) → Polynomial (MvPolynomial (Fin ℓ) F)))
        (e.prod fun n k ↦ (MvPolynomial.X n : MvPolynomial (Fin (ℓ + 1)) F) ^ k) =
      (∏ x : Fin ℓ, (Polynomial.C (MvPolynomial.X x) * Polynomial.X) ^ e x.castSucc) *
        Polynomial.X ^ e (Fin.last ℓ) := by
    rw [Finsupp.prod_of_support_subset e (Finset.subset_univ _)
      (fun n k ↦ (MvPolynomial.X n : MvPolynomial (Fin (ℓ + 1)) F) ^ k) (fun _ _ ↦ by simp),
      map_prod, Fin.prod_univ_succAbove _ (Fin.last ℓ)]
    simp only [map_pow, MvPolynomial.aeval_X, Fin.snoc_last, Fin.succAbove_last, Fin.snoc_castSucc]
    exact mul_comm _ _
  have hprodR :
      (MvPolynomial.aeval (R := F)
        (Fin.snoc (MvPolynomial.X : Fin ℓ → MvPolynomial (Fin ℓ) F) 1))
        (e.prod fun n k ↦ (MvPolynomial.X n : MvPolynomial (Fin (ℓ + 1)) F) ^ k) =
      ∏ x : Fin ℓ, (MvPolynomial.X x : MvPolynomial (Fin ℓ) F) ^ e x.castSucc := by
    rw [Finsupp.prod_of_support_subset e (Finset.subset_univ _)
      (fun n k ↦ (MvPolynomial.X n : MvPolynomial (Fin (ℓ + 1)) F) ^ k) (fun _ _ ↦ by simp),
      map_prod, Fin.prod_univ_succAbove _ (Fin.last ℓ)]
    simp
  have hprod_mul :
      (∏ x : Fin ℓ, (Polynomial.C (MvPolynomial.X x) * Polynomial.X) ^ e x.castSucc) =
      Polynomial.C (∏ x : Fin ℓ, (MvPolynomial.X x : MvPolynomial (Fin ℓ) F) ^ e x.castSucc) *
        Polynomial.X ^ ∑ x : Fin ℓ, e x.castSucc := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← map_pow, ← map_prod]
  have hsum : (∑ x : Fin ℓ, e x.castSucc) + e (Fin.last ℓ) = D := by
    rw [← Fin.sum_univ_castSucc]
    have heq : ∑ i : Fin (ℓ + 1), e i = ∑ i ∈ e.support, e i :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
        Finsupp.notMem_support_iff.1 hi).symm
    rw [heq, hdeg]
  rw [hprodL, hprodR, hprod_mul, Polynomial.C_mul]
  calc Polynomial.C (MvPolynomial.C (g.coeff e)) *
        (Polynomial.C (∏ x : Fin ℓ, (MvPolynomial.X x : MvPolynomial (Fin ℓ) F) ^ e x.castSucc) *
          Polynomial.X ^ (∑ x : Fin ℓ, e x.castSucc) * Polynomial.X ^ e (Fin.last ℓ))
      = (Polynomial.C (MvPolynomial.C (g.coeff e)) *
          Polynomial.C (∏ x : Fin ℓ, (MvPolynomial.X x : MvPolynomial (Fin ℓ) F) ^ e x.castSucc)) *
          (Polynomial.X ^ (∑ x : Fin ℓ, e x.castSucc) * Polynomial.X ^ e (Fin.last ℓ)) := by ring
    _ = _ := by rw [← pow_add, hsum]

private lemma abp_homogenized_matrix {F : Type*} [Field F] {r ℓ : ℕ}
    (hr1 : 1 ≤ r) (P : LayeredABP F ℓ) (hP : P.numVertices ≤ r) :
    ∃ (D : ℕ) (g_hat : MvPolynomial (Fin (ℓ + 1)) F)
      (A : Matrix (Fin r) (Fin r) (MvPolynomial (Fin (ℓ + 1)) F)),
      1 ≤ D ∧ D ≤ r ∧ g_hat.IsHomogeneous D ∧
      MvPolynomial.aeval (R := F) (Fin.snoc (MvPolynomial.X : Fin ℓ → MvPolynomial (Fin ℓ) F) 1)
        g_hat = P.computePoly ∧
      (∀ i j, LayeredABP.IsAffinePoly (A i j)) ∧
      A.det = 1 + g_hat ∧
      (∀ (k : ℕ) (hk : k < r),
        (A.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det = 1) := by
  by_cases hd0 : P.depth = 0
  · have hcomp : P.computePoly = 1 := by
      rw [LayeredABP.computePoly_eq]
      generalize_proofs h
      revert h
      have hlast : Fin.last P.depth = 0 := Fin.ext (by simp [hd0])
      rw [hlast]
      intro h
      exact P.pathPoly_zero ⟨0, h⟩
    let g_hat : MvPolynomial (Fin (ℓ + 1)) F := MvPolynomial.X (Fin.last ℓ)
    let A : Matrix (Fin r) (Fin r) (MvPolynomial (Fin (ℓ + 1)) F) :=
      Matrix.diagonal fun i : Fin r ↦ if i.val + 1 = r then 1 + g_hat else 1
    refine ⟨1, g_hat, A, le_rfl, hr1, MvPolynomial.isHomogeneous_X _ _, ?_, ?_, ?_, ?_⟩
    · simp [g_hat, hcomp]
    · intro i j
      by_cases hij : i = j
      · subst hij
        simp only [A, Matrix.diagonal_apply_eq]
        split_ifs
        · exact LayeredABP.isAffinePoly_add LayeredABP.isAffinePoly_one
            ⟨0, Pi.single (Fin.last ℓ) 1, by simp [g_hat, Pi.single_apply]⟩
        · exact LayeredABP.isAffinePoly_one
      · simp [A, Matrix.diagonal_apply_ne _ hij, LayeredABP.isAffinePoly_zero]
    · rw [Matrix.det_diagonal]
      have hlast : (⟨r - 1, by omega⟩ : Fin r) ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ _
      rw [Finset.prod_eq_single ⟨r - 1, by omega⟩]
      · simp [Nat.sub_add_cancel hr1]
      · intro b _ hb
        have hne : b.val + 1 ≠ r := by
          intro heq
          apply hb
          apply Fin.ext
          change b.val = r - 1
          omega
        simp [hne]
      · intro hnot; exact absurd hlast hnot
    · intro k hk
      have hsub : A.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le) = 1 := by
        apply Matrix.ext; intro i j
        simp only [Matrix.submatrix_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij
          simp [A, Matrix.diagonal_apply_eq, show ¬ i.val + 1 = r by omega]
        · simp [A, hij]
      rw [hsub, Matrix.det_one]
  · obtain ⟨Q, hQ_num, _, hQ_lt, hQ_hom, hQ_eval⟩ := P.lemma_44_homogenize
    by_cases hQd : Q.depth = 0
    · have hQcomp : Q.computePoly = 1 := by
        rw [LayeredABP.computePoly_eq]
        generalize_proofs h
        revert h
        have hlast : Fin.last Q.depth = 0 := Fin.ext (by simp [hQd])
        rw [hlast]
        intro h
        exact Q.pathPoly_zero ⟨0, h⟩
      have hcomp : P.computePoly = 1 := by
        rw [← hQ_eval, hQcomp, map_one]
      let g_hat : MvPolynomial (Fin (ℓ + 1)) F := MvPolynomial.X (Fin.last ℓ)
      let A : Matrix (Fin r) (Fin r) (MvPolynomial (Fin (ℓ + 1)) F) :=
        Matrix.diagonal fun i : Fin r ↦ if i.val + 1 = r then 1 + g_hat else 1
      refine ⟨1, g_hat, A, le_rfl, hr1, MvPolynomial.isHomogeneous_X _ _, ?_, ?_, ?_, ?_⟩
      · simp [g_hat, hcomp]
      · intro i j
        by_cases hij : i = j
        · subst hij
          simp only [A, Matrix.diagonal_apply_eq]
          split_ifs
          · exact LayeredABP.isAffinePoly_add LayeredABP.isAffinePoly_one
              ⟨0, Pi.single (Fin.last ℓ) 1, by simp [g_hat, Pi.single_apply]⟩
          · exact LayeredABP.isAffinePoly_one
        · simp [A, Matrix.diagonal_apply_ne _ hij, LayeredABP.isAffinePoly_zero]
      · rw [Matrix.det_diagonal]
        have hlast : (⟨r - 1, by omega⟩ : Fin r) ∈ (Finset.univ : Finset (Fin r)) :=
          Finset.mem_univ _
        rw [Finset.prod_eq_single ⟨r - 1, by omega⟩]
        · simp [Nat.sub_add_cancel hr1]
        · intro b _ hb
          have hne : b.val + 1 ≠ r := by
            intro heq; apply hb; apply Fin.ext; change b.val = r - 1; omega
          simp [hne]
        · intro hnot; exact absurd hlast hnot
      · intro k hk
        have hsub : A.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le) = 1 := by
          apply Matrix.ext; intro i j
          simp only [Matrix.submatrix_apply, Matrix.one_apply]
          by_cases hij : i = j
          · subst hij
            simp [A, Matrix.diagonal_apply_eq, show ¬ i.val + 1 = r by omega]
          · simp [A, hij]
        rw [hsub, Matrix.det_one]
    · obtain ⟨A, hA_aff, hA_det, hA_lead⟩ :=
        Q.lemma_43_abp_to_det_matrix (hQ_num.trans hP) hr1
      exact ⟨Q.depth, Q.computePoly, A, Nat.pos_of_ne_zero hQd,
        (hQ_lt.trans_le (hQ_num.trans hP)).le, hQ_hom, hQ_eval, hA_aff, hA_det, hA_lead⟩

/-! ### Theorem 45, Corollary 46, and Theorem 6 -/

/-- **Theorem 45**: let `f ∈ I_{n, m, r}^{det}` (`r ≥ 1`) be a nonzero polynomial of degree `d`
over a field `F` with `|F| ≥ 100 * (d + 1)^3 * ((n + 1)^3 + (m + 1)^3)`. For any layered ABP `P`
in `ℓ` variables on at most `r` vertices:
* there exists an `f`-oracle circuit `Φ` of depth `≤ 3`, with top addition gate, and total size at
  most `4 * (d * r + 1) * ((isoWdegBound n m d + 1) * (n * m * ℓ + 2 * n * m + 2) + 1) + 2`
  (which is `O(n m d^4 ℓ r (n^3 + m^3))`);
* if `ringChar F = 0`, `Φ` computes `P.computePoly` exactly;
* if `ringChar F = p > 0`, `Φ` computes `P.computePoly ^ (p ^ k)` for some `k ≤ Nat.log p d` with
  `p ^ k ≤ d` (so in particular `Φ` computes `P.computePoly` whenever `d < p`). -/
theorem theorem_45_abp_oracle_circuit (F : Type*) [Field F] {n m r ℓ : ℕ}
    (hr1 : 1 ≤ r) (P : LayeredABP F ℓ) (hP : P.numVertices ≤ r)
    {f : MvPolynomial (Fin n × Fin m) F} (hf0 : f ≠ 0)
    (hfI : f ∈ MvPolynomial.determinantalIdeal F (Fin n) (Fin m) (Fin r))
    (hF : ((100 * (f.totalDegree + 1) ^ 3 * ((n + 1) ^ 3 + (m + 1) ^ 3) : ℕ) : ℕ∞) ≤
      ENat.card F) :
    let f_flat : MvPolynomial (Fin (n * m)) F := f.rename finProdFinEquiv
    ∃ Φ : OracleCircuit F (n * m) ℓ,
      Φ.depth ≤ 3 ∧
      Φ.TopGateIsAdd ∧
      Φ.totalSize ≤ 4 * (f.totalDegree * r + 1) *
        ((isoWdegBound n m f.totalDegree + 1) * (n * m * ℓ + 2 * (n * m) + 2) + 1) + 2 ∧
      (if ringChar F = 0 then Φ.computePoly f_flat = P.computePoly
       else ∃ k : ℕ, k ≤ Nat.log (ringChar F) f.totalDegree ∧
         (ringChar F) ^ k ≤ f.totalDegree ∧
         Φ.computePoly f_flat = P.computePoly ^ ((ringChar F) ^ k)) := by
  classical
  intro f_flat
  obtain ⟨N, topWeights, coeffs, consts, σ, hn, hm, hrσ, hcardσ, rfl, hC42,
      _, _, _, _⟩ :=
    theorem_42_isolate_canonical_bideterminant F hf0 hfI hF
  obtain ⟨D, g_hat, A, hD1, hDr, hg_hom, hg_eval, hA_aff, hA_det, hA_lead⟩ :=
    abp_homogenized_matrix hr1 P hP
  let hrn : r ≤ n := hrσ.trans hn
  let hrm : r ≤ m := hrσ.trans hm
  let Apad := padMatrixToRect hrn hrm A
  have hApad_aff := isAffinePoly_padMatrixToRect hrn hrm hA_aff
  choose subConst subCoeff hsub_eq using
    fun u : Fin (n * m) ↦
      hApad_aff (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2
  let t : ℕ := ((Finset.range (σ.colLen 0)).filter (fun i ↦ r ≤ σ.rowLen i)).card
  have hbid_aeval :=
    aeval_bideterminant_canonical_padMatrixToRect F σ hn hm hrσ hr1 A hA_lead
  change 1 ≤ t ∧ t ≤ σ.card ∧ _ at hbid_aeval
  obtain ⟨ht1, ht_card, hbid_eq⟩ := hbid_aeval
  have ht_d : t ≤ f.totalDegree := ht_card.trans hcardσ
  rw [hA_det] at hbid_eq
  -- Compose the Theorem 42 circuit with affine entries of `Apad` to compute `(1 + g_hat)^t`.
  let coeffs₁ : Fin (isoWdegBound n m f.totalDegree + 1) →
      Fin (n * m) → Fin (ℓ + 1) → F :=
    fun a j k ↦ ∑ i : Fin (n * m), coeffs a j i * subCoeff i k
  let consts₁ : Fin (isoWdegBound n m f.totalDegree + 1) → Fin (n * m) → F :=
    fun a j ↦ consts a j + ∑ i : Fin (n * m), coeffs a j i * subConst i
  have hC1_eq : (depth3AffineOracleCircuit topWeights coeffs₁ consts₁).computePoly f_flat =
      (1 + g_hat) ^ t := by
    rw [← aeval_affine_depth3AffineOracleCircuit f_flat topWeights coeffs consts subCoeff subConst,
      hC42]
    change (MvPolynomial.aeval (R := F) (fun u ↦ MvPolynomial.C (subConst u) +
        ∑ k : Fin (ℓ + 1), MvPolynomial.C (subCoeff u k) * MvPolynomial.X k))
      ((bideterminant F (canonicalTableau σ n hn) (canonicalTableau σ m hm)).rename
        finProdFinEquiv) = _
    rw [MvPolynomial.aeval_rename]
    have hfn : ((fun u : Fin (n * m) ↦ MvPolynomial.C (subConst u) +
          ∑ k : Fin (ℓ + 1), MvPolynomial.C (subCoeff u k) * MvPolynomial.X k) ∘
          finProdFinEquiv) =
        fun ij : Fin n × Fin m ↦ Apad ij.1 ij.2 := by
      funext ij
      simpa using (hsub_eq (finProdFinEquiv ij)).symm
    rw [hfn]
    exact hbid_eq
  -- Define `evδ(q) = q(δ ȳ, δ) ∈ (F[ȳ])[δ]`, and specialize at `δ = α : F`.
  let evδ : MvPolynomial (Fin (ℓ + 1)) F →ₐ[F] Polynomial (MvPolynomial (Fin ℓ) F) :=
    MvPolynomial.aeval (R := F)
      (Fin.snoc (fun k : Fin ℓ ↦ Polynomial.C (MvPolynomial.X k) * Polynomial.X) Polynomial.X)
  let h_poly : Polynomial (MvPolynomial (Fin ℓ) F) := (1 + Polynomial.C P.computePoly *
    Polynomial.X ^ D) ^ t
  have hevδ_eq : evδ ((1 + g_hat) ^ t) = h_poly := by
    rw [map_pow, map_add, map_one, scale_eval_homog g_hat hg_hom, hg_eval]
  have hh_deg : h_poly.natDegree ≤ f.totalDegree * r := by
    refine (Polynomial.natDegree_pow_le).trans ?_
    have hdeg1 : (1 + Polynomial.C P.computePoly * Polynomial.X ^ D :
        Polynomial (MvPolynomial (Fin ℓ) F)).natDegree ≤ D := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans le_rfl
    calc t * (1 + Polynomial.C P.computePoly * Polynomial.X ^ D :
          Polynomial (MvPolynomial (Fin ℓ) F)).natDegree
        ≤ t * D := Nat.mul_le_mul_left _ hdeg1
      _ ≤ f.totalDegree * r := Nat.mul_le_mul ht_d hDr
  have hF_deg : ((f.totalDegree * r + 1 : ℕ) : ℕ∞) ≤ ENat.card F := by
    have hrn_le : f.totalDegree * r + 1 ≤
        100 * (f.totalDegree + 1) ^ 3 * ((n + 1) ^ 3 + (m + 1) ^ 3) := by
      have h1 : f.totalDegree ≤ f.totalDegree + 1 := Nat.le_succ _
      have h2 : r ≤ n + 1 := hrn.trans (Nat.le_succ n)
      have hpow1 : f.totalDegree + 1 ≤ (f.totalDegree + 1) ^ 3 := by
        calc f.totalDegree + 1 = (f.totalDegree + 1) * 1 := (mul_one _).symm
          _ ≤ (f.totalDegree + 1) * (f.totalDegree + 1) ^ 2 :=
              Nat.mul_le_mul_left _ (Nat.one_le_pow 2 _ (Nat.succ_pos _))
          _ = (f.totalDegree + 1) ^ 3 := by ring
      have hpow2 : n + 1 ≤ (n + 1) ^ 3 + (m + 1) ^ 3 := by
        calc n + 1 = (n + 1) * 1 := (mul_one _).symm
          _ ≤ (n + 1) * (n + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow 2 _ (Nat.succ_pos _))
          _ = (n + 1) ^ 3 := by ring
          _ ≤ (n + 1) ^ 3 + (m + 1) ^ 3 := Nat.le_add_right _ _
      have hprod : f.totalDegree * r ≤ (f.totalDegree + 1) ^ 3 * ((n + 1) ^ 3 + (m + 1) ^ 3) :=
        Nat.mul_le_mul (h1.trans hpow1) (h2.trans hpow2)
      have hpos : 1 ≤ (f.totalDegree + 1) ^ 3 * ((n + 1) ^ 3 + (m + 1) ^ 3) := by
        exact Nat.mul_pos (Nat.one_le_pow 3 _ (Nat.succ_pos _)) (Nat.add_pos_left
          (Nat.one_le_pow 3 _ (Nat.succ_pos _)) _)
      nlinarith
    exact le_trans (by exact_mod_cast hrn_le) hF
  have hC_α : ∀ α : F, ∃ C : OracleCircuit F (n * m) ℓ,
      C.computePoly f_flat = h_poly.eval (MvPolynomial.C α) ∧
      C.totalSize ≤ (isoWdegBound n m f.totalDegree + 1) *
        (n * m * ℓ + 2 * (n * m) + 2) + 1 ∧
      C.depth ≤ 3 ∧
      C.TopGateIsAdd := by
    intro α
    let scCoeff : Fin (ℓ + 1) → Fin ℓ → F :=
      Fin.snoc (fun i j ↦ if i = j then α else 0) (fun _ ↦ 0)
    let scConst : Fin (ℓ + 1) → F := Fin.snoc (fun _ ↦ 0) α
    let coeffs₂ : Fin (isoWdegBound n m f.totalDegree + 1) → Fin (n * m) → Fin ℓ → F :=
      fun a j k ↦ ∑ i : Fin (ℓ + 1), coeffs₁ a j i * scCoeff i k
    let consts₂ : Fin (isoWdegBound n m f.totalDegree + 1) → Fin (n * m) → F :=
      fun a j ↦ consts₁ a j + ∑ i : Fin (ℓ + 1), coeffs₁ a j i * scConst i
    let Cα := depth3AffineOracleCircuit topWeights coeffs₂ consts₂
    refine ⟨Cα, ?_, ?_, depth_depth3AffineOracleCircuit _ _ _,
      topGateIsAdd_depth3AffineOracleCircuit _ _ _⟩
    · rw [← aeval_affine_depth3AffineOracleCircuit f_flat topWeights coeffs₁ consts₁
          scCoeff scConst, hC1_eq, ← hevδ_eq]
      have hhom :
          (Polynomial.evalRingHom (MvPolynomial.C α)).comp (evδ :
            MvPolynomial (Fin (ℓ + 1)) F →+* Polynomial (MvPolynomial (Fin ℓ) F)) =
          (MvPolynomial.aeval (R := F) (fun i : Fin (ℓ + 1) ↦ MvPolynomial.C (scConst i) +
              ∑ k : Fin ℓ, MvPolynomial.C (scCoeff i k) * MvPolynomial.X k)).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp [evδ, MvPolynomial.algebraMap_eq]
        · intro i
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · simp [evδ, scConst, scCoeff]
          · simp only [evδ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              Polynomial.coe_evalRingHom, MvPolynomial.aeval_X,
              Fin.snoc_castSucc, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
              scConst, scCoeff, map_zero, zero_add]
            rw [Finset.sum_eq_single i'
              (fun b _ hb ↦ by simp [Ne.symm hb])
              (fun h ↦ absurd (Finset.mem_univ i') h)]
            simp only [ite_true, mul_comm]
      exact (congrFun (congrArg DFunLike.coe hhom) ((1 + g_hat) ^ t)).symm
    · exact (totalSize_depth3AffineOracleCircuit _ _ _).le
  -- Now split on `ringChar F = 0` vs `ringChar F = p > 0`.
  by_cases hp0 : ringChar F = 0
  · have : CharP F 0 := hp0 ▸ ringChar.charP F
    have : CharZero F := CharP.charP_to_charZero F
    obtain ⟨htnz, hcoeff_D⟩ := coeff_one_add_C_mul_X_pow_pow_charZero (F := F) P.computePoly hD1 ht1
    obtain ⟨Cint, hCint_eval, hCint_dep, hCint_add, hCint_sz⟩ :=
      lemma_26_coeff_extraction_topAdd f_flat h_poly hh_deg hF_deg hC_α D
    obtain ⟨Φ, hΦ_eval, hΦ_dep, hΦ_add, hΦ_sz, hΦ_wc⟩ :=
      exists_scale_topAdd ((t : F)⁻¹) Cint hCint_add
    refine ⟨Φ, hΦ_dep.trans hCint_dep, hΦ_add, ?_, ?_⟩
    · have hCint_pos : 1 ≤ Cint.size := by
        obtain ⟨j, _, _, _, _, _⟩ := hCint_add
        exact Fin.pos j
      have htot : Φ.totalSize ≤ 2 * Cint.totalSize := by
        simp only [OracleCircuit.totalSize_eq, hΦ_sz]
        omega
      calc Φ.totalSize ≤ 2 * Cint.totalSize := htot
        _ ≤ 2 * (2 * (f.totalDegree * r + 1) *
              ((isoWdegBound n m f.totalDegree + 1) * (n * m * ℓ + 2 * (n * m) + 2) + 1) + 1) :=
            Nat.mul_le_mul_left 2 hCint_sz
        _ = 4 * (f.totalDegree * r + 1) *
              ((isoWdegBound n m f.totalDegree + 1) * (n * m * ℓ + 2 * (n * m) + 2) + 1) + 2 := by
            ring
    · rw [ite_eq_left_iff.2 fun h ↦ absurd hp0 h]
      rw [hΦ_eval, hCint_eval, coeffPoly_eq, hcoeff_D, Algebra.smul_def, MvPolynomial.algebraMap_eq,
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ htnz, map_one, one_mul]
  · set p := ringChar F
    have hp_prime : Nat.Prime p := (CharP.char_is_prime_or_zero F p).resolve_right hp0
    have : CharP F p := ringChar.charP F
    obtain ⟨k, b, hb_pos, hbnz, hpk_le_t, hcoeff_Dpk⟩ :=
      coeff_one_add_C_mul_X_pow_pow_prime (F := F) hp_prime P.computePoly hD1 ht1
    have hpk_le_d : p ^ k ≤ f.totalDegree := hpk_le_t.trans ht_d
    have hk_log : k ≤ Nat.log p f.totalDegree :=
      Nat.le_log_of_pow_le hp_prime.one_lt hpk_le_d
    obtain ⟨Cint, hCint_eval, hCint_dep, hCint_add, hCint_sz⟩ :=
      lemma_26_coeff_extraction_topAdd f_flat h_poly hh_deg hF_deg hC_α (D * p ^ k)
    obtain ⟨Φ, hΦ_eval, hΦ_dep, hΦ_add, hΦ_sz, hΦ_wc⟩ :=
      exists_scale_topAdd ((b : F)⁻¹) Cint hCint_add
    refine ⟨Φ, hΦ_dep.trans hCint_dep, hΦ_add, ?_, ?_⟩
    · have hCint_pos : 1 ≤ Cint.size := by
        obtain ⟨j, _, _, _, _, _⟩ := hCint_add
        exact Fin.pos j
      have htot : Φ.totalSize ≤ 2 * Cint.totalSize := by
        simp only [OracleCircuit.totalSize_eq, hΦ_sz]
        omega
      calc Φ.totalSize ≤ 2 * Cint.totalSize := htot
        _ ≤ 2 * (2 * (f.totalDegree * r + 1) *
              ((isoWdegBound n m f.totalDegree + 1) * (n * m * ℓ + 2 * (n * m) + 2) + 1) + 1) :=
            Nat.mul_le_mul_left 2 hCint_sz
        _ = 4 * (f.totalDegree * r + 1) *
              ((isoWdegBound n m f.totalDegree + 1) * (n * m * ℓ + 2 * (n * m) + 2) + 1) + 2 := by
            ring
    · rw [ite_eq_right_iff.2 fun h ↦ absurd h hp0]
      refine ⟨k, hk_log, hpk_le_d, ?_⟩
      rw [hΦ_eval, hCint_eval, coeffPoly_eq, hcoeff_Dpk, Algebra.smul_def,
        MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hbnz, map_one,
        one_mul]

/-- **Corollary 46 (and Theorem 6)**: for any nonzero `f ∈ I_{n, m, r}^{det}` of degree `d` over a
field `F` with `|F| ≥ 100 * (d + 1)^3 * ((n + 1)^3 + (m + 1)^3)` and any `t ≥ 1` satisfying
`max 2 (t ^ 3) ≤ r` (so `t = Θ(r^{1/3})`), there is a depth-3 `f`-oracle circuit `Φ` with top
addition gate and size `O(n m d^4 r^{5/3} (n^3 + m^3))` computing the `t × t` determinant (in
characteristic `0` or `> d`) or its `p^k`-th power with `k ≤ ⌊log_p d⌋` (in characteristic `p > 0`).
-/
theorem corollary_46_det_oracle_circuit (F : Type*) [Field F] {n m r t : ℕ}
    (ht1 : 1 ≤ t) (htr : max 2 (t ^ 3) ≤ r)
    {f : MvPolynomial (Fin n × Fin m) F} (hf0 : f ≠ 0)
    (hfI : f ∈ MvPolynomial.determinantalIdeal F (Fin n) (Fin m) (Fin r))
    (hF : ((100 * (f.totalDegree + 1) ^ 3 * ((n + 1) ^ 3 + (m + 1) ^ 3) : ℕ) : ℕ∞) ≤
      ENat.card F) :
    let f_flat : MvPolynomial (Fin (n * m)) F := f.rename finProdFinEquiv
    ∃ Φ : OracleCircuit F (n * m) (t * t),
      Φ.depth ≤ 3 ∧
      Φ.TopGateIsAdd ∧
      Φ.totalSize ≤ 4 * (f.totalDegree * r + 1) *
        ((isoWdegBound n m f.totalDegree + 1) * (n * m * (t * t) + 2 * (n * m) + 2) + 1) + 2 ∧
      (if ringChar F = 0 then Φ.computePoly f_flat = (genericDetMatrix F t).det
       else ∃ k : ℕ, k ≤ Nat.log (ringChar F) f.totalDegree ∧
         (ringChar F) ^ k ≤ f.totalDegree ∧
         Φ.computePoly f_flat = (genericDetMatrix F t).det ^ ((ringChar F) ^ k)) := by
  have hr1 : 1 ≤ r := le_trans (by omega : 1 ≤ max 2 (t ^ 3)) htr
  have hmv : (mahajanVinayABP F t ht1).numVertices ≤ r :=
    (numVertices_mahajanVinayABP_le F t ht1).trans htr
  simpa only [computePoly_mahajanVinayABP F t ht1] using
    theorem_45_abp_oracle_circuit F hr1 (mahajanVinayABP F t ht1) hmv hf0 hfI hF

/-- **Theorem 6 (Exact debordering of Andrews–Forbes determinantal closure)**: if
`ringChar F = 0 ∨ f.totalDegree < ringChar F` and `|F| ≥ 100 * (d + 1)^3 * ((n + 1)^3 + (m + 1)^3)`,
then `Φ` computes `(genericDetMatrix F t).det` **exactly** (with zero power exponent). -/
theorem theorem_6_debordering_det (F : Type*) [Field F] {n m r t : ℕ}
    (ht1 : 1 ≤ t) (htr : max 2 (t ^ 3) ≤ r)
    {f : MvPolynomial (Fin n × Fin m) F} (hf0 : f ≠ 0)
    (hfI : f ∈ MvPolynomial.determinantalIdeal F (Fin n) (Fin m) (Fin r))
    (hchar : ringChar F = 0 ∨ f.totalDegree < ringChar F)
    (hF : ((100 * (f.totalDegree + 1) ^ 3 * ((n + 1) ^ 3 + (m + 1) ^ 3) : ℕ) : ℕ∞) ≤
      ENat.card F) :
    let f_flat : MvPolynomial (Fin (n * m)) F := f.rename finProdFinEquiv
    ∃ Φ : OracleCircuit F (n * m) (t * t),
      Φ.depth ≤ 3 ∧
      Φ.TopGateIsAdd ∧
      Φ.totalSize ≤ 4 * (f.totalDegree * r + 1) *
        ((isoWdegBound n m f.totalDegree + 1) * (n * m * (t * t) + 2 * (n * m) + 2) + 1) + 2 ∧
      Φ.computePoly f_flat = (genericDetMatrix F t).det := by
  intro f_flat
  obtain ⟨Φ, hdep, hadd, hsz, hcomp⟩ :=
    corollary_46_det_oracle_circuit F ht1 htr hf0 hfI hF
  refine ⟨Φ, hdep, hadd, hsz, ?_⟩
  rcases hchar with hp0 | hlt
  · simpa [hp0] using hcomp
  · by_cases hp0 : ringChar F = 0
    · simpa [hp0] using hcomp
    · rw [ite_eq_right_iff.2 fun h ↦ absurd h hp0] at hcomp
      obtain ⟨k, _, hpk, heq⟩ := hcomp
      have hp_prime : Nat.Prime (ringChar F) :=
        (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right hp0
      have hk0 : k = 0 := by
        by_contra hne
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hne
        have hle : ringChar F ≤ (ringChar F) ^ k := by
          calc ringChar F = (ringChar F) ^ 1 := (pow_one _).symm
            _ ≤ (ringChar F) ^ k := Nat.pow_le_pow_right hp_prime.pos hk1
        omega
      simpa [hk0] using heq

/-! ### Link to approximate (border) computation (Definition 1) -/

/-- Exact computation by a depth-3 oracle circuit (`theorem_6_debordering_det`) implies border
computation in the sense of Definition 1: base-changing `Φ` along `RatFunc.C : F →+* RatFunc F`
gives a depth-3 `f`-oracle circuit over `F(ε)` of the same size that approximately computes
`det_t(Y)`. -/
theorem debordering_approx_determinantal (F : Type*) [Field F] {n m r t : ℕ}
    (ht1 : 1 ≤ t) (htr : max 2 (t ^ 3) ≤ r)
    {f : MvPolynomial (Fin n × Fin m) F} (hf0 : f ≠ 0)
    (hfI : f ∈ MvPolynomial.determinantalIdeal F (Fin n) (Fin m) (Fin r))
    (hchar : ringChar F = 0 ∨ f.totalDegree < ringChar F)
    (hF : ((100 * (f.totalDegree + 1) ^ 3 * ((n + 1) ^ 3 + (m + 1) ^ 3) : ℕ) : ℕ∞) ≤
      ENat.card F) :
    ∃ Φ : OracleCircuit (RatFunc F) (n * m) (t * t),
      Φ.depth ≤ 3 ∧ Φ.TopGateIsAdd ∧
      Φ.totalSize ≤ 4 * (f.totalDegree * r + 1) *
        ((isoWdegBound n m f.totalDegree + 1) * (n * m * (t * t) + 2 * (n * m) + 2) + 1) + 2 ∧
      Φ.ApproxComputes (f.rename finProdFinEquiv) (genericDetMatrix F t).det := by
  obtain ⟨Φ, hdep, hadd, hsz, hcomp⟩ :=
    theorem_6_debordering_det F ht1 htr hf0 hfI hchar hF
  refine ⟨Φ.map RatFunc.C, ?_, ?_, ?_, ?_⟩
  · simpa [OracleCircuit.depth_map] using hdep
  · exact OracleCircuit.topGateIsAdd_map RatFunc.C Φ hadd
  · simpa [OracleCircuit.totalSize_map] using hsz
  · simpa [hcomp] using OracleCircuit.approxComputes_map Φ (f.rename finProdFinEquiv)

/-! ### Joint non-vacuity witnesses (`ℚ` and `ZMod 1000003`) -/

private lemma minor2_ne_zero (F : Type*) [Field F] :
    Matrix.mvPolynomialMinor F (id : Fin 2 → Fin 2) (id : Fin 2 → Fin 2) ≠ 0 := by
  intro h0
  have heval := congrArg (MvPolynomial.aeval (R := F)
    (fun ij : Fin 2 × Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) F) ij.1 ij.2)) h0
  rw [map_zero, Matrix.aeval_mvPolynomialMinor, Matrix.submatrix_id_id, Matrix.det_one] at heval
  exact one_ne_zero heval

private lemma minor2_totalDegree_le (F : Type*) [CommRing F] [Nontrivial F] :
    (Matrix.mvPolynomialMinor F (id : Fin 2 → Fin 2) (id : Fin 2 → Fin 2)).totalDegree ≤ 2 := by
  rw [Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.submatrix_id_id, Matrix.det_fin_two]
  simp only [Matrix.mvPolynomialX, Matrix.of_apply]
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (MvPolynomial.totalDegree_X _).le (MvPolynomial.totalDegree_X _).le)

/-- Joint non-vacuity witness for `theorem_6_debordering_det` over `ℚ`
(`n = m = r = 2`, `t = 1`). -/
theorem witness_theorem_6_rat :
    let f : MvPolynomial (Fin 2 × Fin 2) ℚ := Matrix.mvPolynomialMinor ℚ id id
    ∃ Φ : OracleCircuit ℚ (2 * 2) (1 * 1),
      Φ.depth ≤ 3 ∧
      Φ.TopGateIsAdd ∧
      Φ.totalSize ≤ 4 * (f.totalDegree * 2 + 1) *
        ((isoWdegBound 2 2 f.totalDegree + 1) * (2 * 2 * (1 * 1) + 2 * (2 * 2) + 2) + 1) + 2 ∧
      Φ.computePoly (f.rename finProdFinEquiv) = (genericDetMatrix ℚ 1).det := by
  intro f
  refine theorem_6_debordering_det ℚ le_rfl (by omega) (minor2_ne_zero ℚ)
    (MvPolynomial.mvPolynomialMinor_mem_determinantalIdeal id id) (Or.inl ringChar.eq_zero) ?_
  rw [ENat.card_eq_top_of_infinite]
  exact le_top

private lemma witness_theorem_6_of_prime_field (F : Type*) [Field F]
    (hrc : ringChar F = 1000003) (hcard : ENat.card F = (1000003 : ℕ)) :
    let f : MvPolynomial (Fin 2 × Fin 2) F := Matrix.mvPolynomialMinor F id id
    ∃ Φ : OracleCircuit F (2 * 2) (1 * 1),
      Φ.depth ≤ 3 ∧
      Φ.TopGateIsAdd ∧
      Φ.totalSize ≤ 4 * (f.totalDegree * 2 + 1) *
        ((isoWdegBound 2 2 f.totalDegree + 1) * (2 * 2 * (1 * 1) + 2 * (2 * 2) + 2) + 1) + 2 ∧
      Φ.computePoly (f.rename finProdFinEquiv) = (genericDetMatrix F 1).det := by
  intro f
  have hdeg : f.totalDegree ≤ 2 := minor2_totalDegree_le F
  refine theorem_6_debordering_det F le_rfl (by omega) (minor2_ne_zero F)
    (MvPolynomial.mvPolynomialMinor_mem_determinantalIdeal id id)
    (Or.inr (hrc ▸ lt_of_le_of_lt hdeg (by norm_num))) ?_
  rw [hcard]
  have hbound : 100 * (f.totalDegree + 1) ^ 3 * ((2 + 1) ^ 3 + (2 + 1) ^ 3) ≤
      100 * (2 + 1) ^ 3 * ((2 + 1) ^ 3 + (2 + 1) ^ 3) := by
    gcongr
  exact_mod_cast le_trans hbound (by norm_num)

/-- Joint non-vacuity witness for `theorem_6_debordering_det` over `ZMod 1000003` (`n = m = r = 2`,
`t = 1`), exercising the positive-characteristic branch `f.totalDegree < ringChar F`. -/
theorem witness_theorem_6_zmod :
    let F := ZMod 1000003
    let f : MvPolynomial (Fin 2 × Fin 2) F := Matrix.mvPolynomialMinor F id id
    ∃ Φ : OracleCircuit F (2 * 2) (1 * 1),
      Φ.depth ≤ 3 ∧
      Φ.TopGateIsAdd ∧
      Φ.totalSize ≤ 4 * (f.totalDegree * 2 + 1) *
        ((isoWdegBound 2 2 f.totalDegree + 1) * (2 * 2 * (1 * 1) + 2 * (2 * 2) + 2) + 1) + 2 ∧
      Φ.computePoly (f.rename finProdFinEquiv) = (genericDetMatrix F 1).det :=
  @witness_theorem_6_of_prime_field (ZMod 1000003) (@ZMod.instField 1000003 ⟨by norm_num⟩)
    (ZMod.ringChar_zmod_n 1000003) (by rw [ENat.card_eq_coe_natCard, Nat.card_zmod])

attribute [nolint defsWithUnderscore] padMatrixToRect

end Papers.lipics_itcs_2026_49
