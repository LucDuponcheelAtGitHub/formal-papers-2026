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

public import PaperLib.Probability.RandomMatrix.CircularMorris
public import Papers.arxiv_2607_00231.MultipleIntegrals
public import Papers.arxiv_2607_00231.PureRecurrences

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Shifted Vandermonde Determinants and Christoffel--Darboux Identities

Shifted Vandermonde determinant identities over commutative rings, the gap-two $2\times 2$
determinantal identity for $P_{n+1}$ and $P_{n-1}$, the direct algebraic proof of the mixed
$P$--$Q$ Christoffel--Darboux identity, and the $3\times 3$ determinantal Christoffel--Darboux
formula for `reproducingKernel`, following Gharakhloo and Witte (`arXiv:2607.00231v1`, Sections 1
and 5). All results in this module are proved under standard Lean axioms.

## Main declarations

* `det_shiftedVandermonde_pow`, `det_shiftedVandermonde`, `det_shiftedVandermonde_polyP`,
  `det_shiftedVandermonde_polyQ`: Section 5 shifted Vandermonde determinant identity
  (Eq. (168)) and its specializations to `polyP` and `polyQ`.
* `polyP_shift_two_gap_pair`: Lemma 12
  (Eq. (175)) for $1 \le n$.
* `reproducingKernel_mixed_identity`: Proposition 1 (Eq. (51)), proved
  algebraically over any field for all $n \in \mathbb{N}$.
* `reproducingKernel_det_polyP`: Theorem 7 (Eq. (49)) expressing `reproducingKernel` as a
  $3\times 3$ determinant of `polyP` evaluations.

## Source correspondence

* Section 1 Theorem 7 (Eq. (49)), Proposition 1 (Eq. (51)).
* Section 5 Lemma 11, Lemma 12, and lines 2044--2175.
-/

public section

namespace Papers.arxiv_2607_00231

open MeasureTheory ProbabilityTheory Matrix Polynomial

/-! ### Section 5 Shifted Vandermonde Lemma -/

section ShiftedVandermonde

private lemma det_vandermonde_snoc {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) (z : R) :
    (Matrix.vandermonde (Fin.snoc v z)).det =
      (∏ j : Fin n, (z - v j)) * (Matrix.vandermonde v).det := by
  let w : Fin (n + 1) → R := Fin.snoc v z
  change (Matrix.vandermonde w).det = _
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde, Fin.prod_univ_castSucc]
  have hlast : Finset.Ioi (Fin.last n) = ∅ := by ext k; simp [Fin.le_last k]
  rw [hlast, Finset.prod_empty, mul_one]
  have hterm (j : Fin n) :
      (∏ k ∈ Finset.Ioi j.castSucc, (w k - w j.castSucc)) =
        (z - v j) * ∏ k ∈ Finset.Ioi j, (v k - v j) := by
    have hfi : Finset.Ioi j.castSucc = Finset.univ.filter (j.castSucc < ·) := by ext k; simp
    have hfj : Finset.Ioi j = Finset.univ.filter (j < ·) := by ext k; simp
    rw [hfi, hfj, Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_castSucc]
    simp only [w, Fin.castSucc_lt_last, ↓reduceIte, Fin.snoc_last, Fin.snoc_castSucc,
      Fin.castSucc_lt_castSucc_iff]
    ring
  simp_rw [hterm, Finset.prod_mul_distrib]

private lemma prod_X_sub_C_coeff_card {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (a : ι → R) :
    (∏ m ∈ s, (Polynomial.X - Polynomial.C (a m))).natDegree ≤ s.card ∧
      (∏ m ∈ s, (Polynomial.X - Polynomial.C (a m))).coeff s.card = 1 ∧
      (Polynomial.X * ∏ m ∈ s, (Polynomial.X - Polynomial.C (a m))).coeff s.card =
        - ∑ m ∈ s, a m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert m s hm ih =>
    have hmul : ∏ i ∈ insert m s, (Polynomial.X - Polynomial.C (a i)) =
        (Polynomial.X - Polynomial.C (a m)) * ∏ i ∈ s, (Polynomial.X - Polynomial.C (a i)) :=
      Finset.prod_insert hm
    refine ⟨?_, ?_, ?_⟩
    · rw [hmul, Finset.card_insert_of_notMem hm]
      have h1 : (Polynomial.X - Polynomial.C (a m) : Polynomial R).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
      exact Polynomial.natDegree_mul_le.trans (by omega)
    · rw [hmul, Finset.card_insert_of_notMem hm, sub_mul, Polynomial.coeff_sub,
        Polynomial.coeff_X_mul, ih.2.1, Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (ih.1.trans_lt (Nat.lt_succ_self _)),
        mul_zero, sub_zero]
    · rw [hmul, Finset.card_insert_of_notMem hm, Polynomial.coeff_X_mul, sub_mul,
        Polynomial.coeff_sub, Polynomial.coeff_C_mul, ih.2.1, Finset.sum_insert hm]
      linear_combination ih.2.2

/-- Monomial shifted Vandermonde identity over any commutative ring (`1 ≤ n`). -/
theorem det_shiftedVandermonde_pow {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (ζ : Fin n → R) :
    (Matrix.of fun j k : Fin n ↦
        (ζ j) ^ (if (k : ℕ) < n - 1 then (k : ℕ) else n)).det =
      (∑ j : Fin n, ζ j) *
        ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·), (ζ k - ζ j) := by
  let v : Fin (n + 1) → Polynomial R := Fin.snoc (fun j : Fin n ↦ Polynomial.C (ζ j)) Polynomial.X
  have hv_det := det_vandermonde_snoc (fun j : Fin n ↦ Polynomial.C (ζ j)) Polynomial.X
  have hvanC : (Matrix.vandermonde (fun j : Fin n ↦ Polynomial.C (ζ j))).det =
      Polynomial.C (Matrix.vandermonde ζ).det := by
    rw [show Matrix.vandermonde (fun j : Fin n ↦ Polynomial.C (ζ j)) =
        Polynomial.C.mapMatrix (Matrix.vandermonde ζ) from by
      ext j k; simp [RingHom.mapMatrix_apply],
      RingHom.map_det]
  rw [Matrix.det_succ_row (Matrix.vandermonde v) (Fin.last n), hvanC] at hv_det
  simp only [Fin.val_last] at hv_det
  have hcoeff := congrArg (fun p : Polynomial R ↦ p.coeff (n - 1)) hv_det
  let k₀ : Fin (n + 1) := ⟨n - 1, by omega⟩
  have hterm_eq (k : Fin (n + 1)) (c : R) :
      ((-1 : Polynomial R) ^ (n + (k : ℕ)) * Polynomial.X ^ (k : ℕ) * Polynomial.C c).coeff
        (n - 1) = if (k : ℕ) = n - 1 then (-1 : R) ^ (n + (n - 1)) * c else 0 := by
    rw [show (-1 : Polynomial R) ^ (n + (k : ℕ)) * Polynomial.X ^ (k : ℕ) * Polynomial.C c =
        Polynomial.C ((-1 : R) ^ (n + (k : ℕ)) * c) * Polynomial.X ^ (k : ℕ) by
      simp only [map_mul, map_pow, map_neg, map_one]; ring,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hk : (k : ℕ) = n - 1
    · simp [hk]
    · have hk' : n - 1 ≠ (k : ℕ) := Ne.symm hk
      simp [hk, hk']
  have hL : (∑ k : Fin (n + 1), (-1 : Polynomial R) ^ (n + (k : ℕ)) *
      Matrix.vandermonde v (Fin.last n) k *
      ((Matrix.vandermonde v).submatrix (Fin.last n).succAbove k.succAbove).det).coeff (n - 1) =
      -(Matrix.of fun j m : Fin n ↦
        (ζ j) ^ (if (m : ℕ) < n - 1 then (m : ℕ) else n)).det := by
    rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single k₀]
    · have hsub : ((Matrix.vandermonde v).submatrix (Fin.last n).succAbove k₀.succAbove).det =
          Polynomial.C (Matrix.of fun j m : Fin n ↦
            (ζ j) ^ (if (m : ℕ) < n - 1 then (m : ℕ) else n)).det := by
        rw [show (Matrix.vandermonde v).submatrix (Fin.last n).succAbove k₀.succAbove =
            Polynomial.C.mapMatrix (Matrix.of fun j m : Fin n ↦
              (ζ j) ^ (if (m : ℕ) < n - 1 then (m : ℕ) else n)) from ?_,
          RingHom.map_det]
        refine Matrix.ext fun j m ↦ ?_
        simp only [Matrix.submatrix_apply, Matrix.vandermonde_apply, RingHom.mapMatrix_apply,
          Matrix.map_apply, Matrix.of_apply, Fin.succAbove_last, v, Fin.snoc_castSucc, ← map_pow]
        refine congrArg Polynomial.C (congrArg ((ζ j) ^ ·) ?_)
        by_cases hm : (m : ℕ) < n - 1
        · rw [ite_eq_left_iff.mpr (fun hn' ↦ absurd hm hn'),
            Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr hm), Fin.val_castSucc]
        · have hm_lt := m.isLt
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
            Fin.succAbove_of_le_castSucc _ _ (Fin.mk_le_mk.mpr (Nat.not_lt.mp hm)), Fin.val_succ]
          omega
      have hsign : (-1 : R) ^ (n + (n - 1)) = -1 := by
        rw [show n + (n - 1) = 2 * (n - 1) + 1 by omega, pow_add, pow_mul]; norm_num
      simp only [Polynomial.lcoeff_apply, Matrix.vandermonde_apply, v, Fin.snoc_last, hsub]
      rw [hterm_eq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hsign, neg_one_mul]
    · intro k _ hk
      have hkval : (k : ℕ) ≠ n - 1 := fun h ↦ hk (Fin.ext (by simp [k₀, h]))
      have hsub : ((Matrix.vandermonde v).submatrix (Fin.last n).succAbove k.succAbove).det =
          Polynomial.C (Matrix.of fun j m : Fin n ↦ (ζ j) ^ (k.succAbove m : ℕ)).det := by
        rw [show (Matrix.vandermonde v).submatrix (Fin.last n).succAbove k.succAbove =
            Polynomial.C.mapMatrix (Matrix.of fun j m : Fin n ↦ (ζ j) ^ (k.succAbove m : ℕ))
            from by
          ext j m; simp [RingHom.mapMatrix_apply, v, ← map_pow],
          RingHom.map_det]
      simp only [Polynomial.lcoeff_apply, Matrix.vandermonde_apply, v, Fin.snoc_last, hsub]
      rw [hterm_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hkval)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hR : ((∏ j : Fin n, (Polynomial.X - Polynomial.C (ζ j))) *
      Polynomial.C (Matrix.vandermonde ζ).det).coeff (n - 1) =
      -(∑ j : Fin n, ζ j) *
        ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·), (ζ k - ζ j) := by
    have hvieta := (prod_X_sub_C_coeff_card (Finset.univ : Finset (Fin n)) ζ).2.2
    rw [Finset.card_univ, Fintype.card_fin] at hvieta
    have hvieta2 :
        (Polynomial.X * ∏ j : Fin n, (Polynomial.X - Polynomial.C (ζ j))).coeff ((n - 1) + 1) =
          - ∑ j : Fin n, ζ j := by
      convert hvieta using 2; omega
    rw [Polynomial.coeff_X_mul] at hvieta2
    rw [Polynomial.coeff_mul_C, hvieta2, Matrix.det_vandermonde]
    simp_rw [show ∀ j : Fin n, Finset.Ioi j = Finset.univ.filter (j < ·) from fun j ↦ by
      ext k; simp]
  rw [hL, hR] at hcoeff
  linear_combination -hcoeff

/-- Section 5 Shifted Vandermonde Lemma (Eq. (168), `GW2.tex:1983--2036`) over any
commutative ring for `1 ≤ n`. -/
theorem det_shiftedVandermonde {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    {P : ℕ → Polynomial R}
    (hdeg : ∀ j, j < n - 1 ∨ j = n → (P j).natDegree ≤ j)
    (hcoeff : ∀ j, j < n - 1 ∨ j = n → (P j).coeff j = 1) (ζ : Fin n → R) :
    (Matrix.of fun j k : Fin n ↦
        (if (k : ℕ) < n - 1 then P (k : ℕ) else P n).eval (ζ j)).det =
      ((P n).coeff (n - 1) + ∑ j : Fin n, ζ j) *
        ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·), (ζ k - ζ j) := by
  let idx : Fin n → ℕ := fun k ↦ if (k : ℕ) < n - 1 then (k : ℕ) else n
  let V : Matrix (Fin n) (Fin n) R := Matrix.of fun j k ↦ (ζ j) ^ (idx k)
  let W : Matrix (Fin n) (Fin n) R := Matrix.of fun j k ↦
    if (k : ℕ) < n - 1 then (ζ j) ^ (k : ℕ) else (ζ j) ^ n + (P n).coeff (n - 1) * (ζ j) ^ (n - 1)
  let U : Matrix (Fin n) (Fin n) R := Matrix.of fun l k ↦
    if l = k then 1 else if (l : ℕ) < (k : ℕ) then (P (idx k)).coeff (l : ℕ) else 0
  have hU_ut : U.IsUpperTriangular := fun l k hkl ↦ by
    have h1 : l ≠ k := ne_of_gt hkl
    have h2 : ¬ l < k := not_lt.mpr hkl.le
    simp [U, h1, h2]
  have hU_det : U.det = 1 :=
    (Matrix.det_of_isUpperTriangular hU_ut).trans (Finset.prod_eq_one fun k _ ↦ by simp [U])
  have hWU : W * U =
      Matrix.of fun j k : Fin n ↦ (if (k : ℕ) < n - 1 then P (k : ℕ) else P n).eval (ζ j) := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [show (if (k : ℕ) < n - 1 then P (k : ℕ) else P n) = P (idx k) from by
      dsimp only [idx]; split_ifs <;> rfl]
    by_cases hk : (k : ℕ) < n - 1
    · have hk_idx : idx k = k := ite_eq_left_iff.mpr (fun h ↦ absurd hk h)
      have hterm (l : Fin n) : W j l * U l k = (P (k : ℕ)).coeff (l : ℕ) * (ζ j) ^ (l : ℕ) := by
        simp only [W, U, Matrix.of_apply, hk_idx]
        rcases lt_trichotomy (l : ℕ) (k : ℕ) with hlk | heq | hkl
        · have hl' : (l : ℕ) < n - 1 := hlk.trans hk
          have hne : l ≠ k := fun h ↦ by subst h; exact hlk.false
          simp only [hl', ↓reduceIte, hne, hlk]; ring
        · have hlk : l = k := Fin.ext heq
          subst hlk
          simp only [hk, ↓reduceIte, mul_one, hcoeff (l : ℕ) (Or.inl hk), one_mul]
        · have hne : l ≠ k := fun h ↦ by subst h; exact hkl.false
          have hzero : (P (k : ℕ)).coeff (l : ℕ) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt
              ((hdeg (k : ℕ) (Or.inl hk)).trans_lt hkl)
          simp only [hne, ↓reduceIte, show ¬ (l : ℕ) < (k : ℕ) by omega, mul_zero, hzero,
            zero_mul]
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range (fun l ↦ (P (k : ℕ)).coeff l * (ζ j) ^ l),
        ← Polynomial.eval_eq_sum_range' ((hdeg (k : ℕ) (Or.inl hk)).trans_lt k.isLt), hk_idx]
    · have hk_val : (k : ℕ) = n - 1 := by omega
      have hk_idx : idx k = n := ite_eq_right_iff.mpr (fun h ↦ absurd h hk)
      have hterm (l : Fin n) : W j l * U l k =
          (if l = k then (ζ j) ^ n else 0) + (P n).coeff (l : ℕ) * (ζ j) ^ (l : ℕ) := by
        simp only [W, U, Matrix.of_apply, hk_idx]
        by_cases hl : l = k
        · subst hl
          have hl_val : (l : ℕ) = n - 1 := by omega
          simp only [hl_val, lt_self_iff_false, ↓reduceIte, mul_one]
        · have hl_lt : (l : ℕ) < (k : ℕ) := lt_of_le_of_ne (by omega)
            (fun h ↦ hl (Fin.ext (by omega)))
          have hl' : (l : ℕ) < n - 1 := by omega
          simp only [hl', ↓reduceIte, hl, hl_lt, zero_add]; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Fin.sum_univ_eq_sum_range (fun l ↦ (P n).coeff l * (ζ j) ^ l)]
      have heval := Polynomial.eval_eq_sum_range' (x := ζ j)
        ((hdeg n (Or.inr rfl)).trans_lt (Nat.lt_succ_self n))
      rw [Finset.sum_range_succ, hcoeff n (Or.inr rfl), one_mul] at heval
      rw [hk_idx]
      linear_combination -heval
  let k₀ : Fin n := ⟨n - 1, by omega⟩
  have hW_upd : W = V.updateCol k₀
      ((fun j : Fin n ↦ (ζ j) ^ n) + (P n).coeff (n - 1) • (fun j : Fin n ↦ (ζ j) ^ (n - 1))) := by
    ext j k
    by_cases hkk : k = k₀
    · subst hkk; simp [W, k₀]
    · have hkn : (k : ℕ) < n - 1 := lt_of_le_of_ne (by omega)
        (fun h ↦ hkk (Fin.ext (by simp [k₀, h])))
      simp [W, V, idx, hkk, hkn]
  have hV1 : V.updateCol k₀ (fun j : Fin n ↦ (ζ j) ^ n) = V := by
    ext j k; by_cases hkk : k = k₀
    · subst hkk; simp [V, idx, k₀]
    · simp [hkk]
  have hV2 : V.updateCol k₀ (fun j : Fin n ↦ (ζ j) ^ (n - 1)) = Matrix.vandermonde ζ := by
    ext j k; by_cases hkk : k = k₀
    · subst hkk; simp [k₀]
    · have hkn : (k : ℕ) < n - 1 := lt_of_le_of_ne (by omega)
        (fun h ↦ hkk (Fin.ext (by simp [k₀, h])))
      simp [V, idx, hkk, hkn]
  rw [← hWU, Matrix.det_mul, hU_det, mul_one, hW_upd, Matrix.det_updateCol_add,
    Matrix.det_updateCol_smul, hV1, hV2, det_shiftedVandermonde_pow hn ζ, Matrix.det_vandermonde]
  simp_rw [show ∀ j : Fin n, Finset.Ioi j = Finset.univ.filter (j < ·) from fun j ↦ by
    ext k; simp]
  ring

/-- Shifted Vandermonde specialization to `polyP w r`. -/
theorem det_shiftedVandermonde_polyP {K : Type*} [Field K] (w : ℤ → K) (r : ℤ) {n : ℕ}
    (hn : 1 ≤ n) (hD : ∀ j ≤ n, detD w r j ≠ 0) (ζ : Fin n → K) :
    (Matrix.of fun j k : Fin n ↦
        (if (k : ℕ) < n - 1 then polyP w r (k : ℕ) else polyP w r n).eval (ζ j)).det =
      (subLeadP w r n 1 + ∑ j : Fin n, ζ j) *
        ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·), (ζ k - ζ j) := by
  have h := det_shiftedVandermonde hn (P := polyP w r)
    (fun j _ ↦ polyP_natDegree_le w r j)
    (fun j hj ↦ polyP_coeff_self (hD j (by omega))) ζ
  rwa [← subLeadP_of_le w r hn] at h

/-- Shifted Vandermonde specialization to `polyQ w r` (`GW2.tex:2126`). -/
theorem det_shiftedVandermonde_polyQ {K : Type*} [Field K] (w : ℤ → K) (r : ℤ) {n : ℕ}
    (hn : 1 ≤ n) (hD : ∀ j ≤ n, detD w r j ≠ 0) (ζ : Fin n → K) :
    (Matrix.of fun j k : Fin n ↦
        (if (k : ℕ) < n - 1 then polyQ w r (k : ℕ) else polyQ w r n).eval (ζ j)).det =
      (subLeadQ w r n 1 + ∑ j : Fin n, ζ j) *
        ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·), (ζ k - ζ j) := by
  have h := det_shiftedVandermonde hn (P := polyQ w r)
    (fun j _ ↦ polyQ_natDegree_le w r j)
    (fun j hj ↦ polyQ_coeff_self (hD j (by omega))) ζ
  rwa [← subLeadQ_of_le w r hn] at h

end ShiftedVandermonde

/-! ### Lemma 12 (`GW2.tex:2074--2146`) -/

section GapDeterminant

private lemma det_lowerBlock_fin_add_two' {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (hzero : ∀ j k : Fin (n + 2), (j : ℕ) < n → (j : ℕ) < (k : ℕ) → M j k = 0) :
    M.det = (∏ j : Fin n, M (Fin.castAdd 2 j) (Fin.castAdd 2 j)) *
      (M (Fin.natAdd n 0) (Fin.natAdd n 0) * M (Fin.natAdd n 1) (Fin.natAdd n 1) -
        M (Fin.natAdd n 0) (Fin.natAdd n 1) * M (Fin.natAdd n 1) (Fin.natAdd n 0)) := by
  rw [← Matrix.det_reindex_self finSumFinEquiv.symm M]
  let A : Matrix (Fin n) (Fin n) R := Matrix.of fun j k ↦ M (Fin.castAdd 2 j) (Fin.castAdd 2 k)
  let C : Matrix (Fin 2) (Fin n) R := Matrix.of fun j k ↦ M (Fin.natAdd n j) (Fin.castAdd 2 k)
  let D : Matrix (Fin 2) (Fin 2) R := Matrix.of fun j k ↦ M (Fin.natAdd n j) (Fin.natAdd n k)
  have hblk : M.reindex finSumFinEquiv.symm finSumFinEquiv.symm = Matrix.fromBlocks A 0 C D := by
    ext j k; rcases j with j | j <;> rcases k with k | k
    · simp [A]
    · simp [hzero (Fin.castAdd 2 j) (Fin.natAdd n k) j.isLt (by simp; omega)]
    · simp [C]
    · simp [D]
  have hAlt : A.IsLowerTriangular := fun j k hkj ↦ hzero (Fin.castAdd 2 j) (Fin.castAdd 2 k)
    j.isLt (by simpa using hkj)
  rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_of_isLowerTriangular A hAlt,
    Matrix.det_fin_two]
  simp [A, D]

private lemma circleSlantedPairingPQ_eq_integral_zeroTwoPi {w : ℂ → ℂ} (r : ℤ)
    (f g : Polynomial ℂ) :
    circleSlantedPairingPQ w r f g = ∫ t : ℝ,
      (w (Complex.exp (Complex.I * (t : ℂ))) * (Complex.exp (Complex.I * (t : ℂ))) ^ (-r) *
        g.eval ((Complex.exp (Complex.I * (t : ℂ))) ^ (-2 : ℤ))) *
        f.eval (Complex.exp (Complex.I * (t : ℂ))) ∂zeroTwoPiProbMeasure := by
  rw [circleSlantedPairingPQ_def, Complex.circleFourierCoeff_def, integral_zeroTwoPiProbMeasure]
  simp only [neg_zero, zpow_zero, mul_one]
  congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_; ring

private lemma continuous_poly_eval_comp {α : Type*} [TopologicalSpace α]
    (p : Polynomial ℂ) {f : α → ℂ} (hf : Continuous f) :
    Continuous (fun a ↦ p.eval (f a)) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [Polynomial.eval_add]; exact ihp.add ihq
  | monomial n a => simp only [Polynomial.eval_monomial]; exact continuous_const.mul (hf.pow n)

private lemma integrable_circle_factor_zeroTwoPi {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (r : ℤ) (f g : Polynomial ℂ) :
    Integrable (fun t : ℝ ↦
      (w (Complex.exp (Complex.I * (t : ℂ))) * (Complex.exp (Complex.I * (t : ℂ))) ^ (-r) *
        g.eval ((Complex.exp (Complex.I * (t : ℂ))) ^ (-2 : ℤ))) *
        f.eval (Complex.exp (Complex.I * (t : ℂ)))) zeroTwoPiProbMeasure := by
  rw [integrable_zeroTwoPiProbMeasure_iff]
  have hw' : IntervalIntegrable (fun t : ℝ ↦ w (Complex.exp (Complex.I * (t : ℂ))))
      volume 0 (2 * Real.pi) :=
    ((circleIntegrable_def w 0 1).mp hw).congr fun t _ ↦ by simp [circleMap, mul_comm]
  have hc_exp : Continuous (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hc : Continuous (fun t : ℝ ↦ (Complex.exp (Complex.I * (t : ℂ))) ^ (-r) *
      g.eval ((Complex.exp (Complex.I * (t : ℂ))) ^ (-2 : ℤ)) *
      f.eval (Complex.exp (Complex.I * (t : ℂ)))) :=
    ((hc_exp.zpow₀ _ fun t ↦ Or.inl (Complex.exp_ne_zero _)).mul
      (continuous_poly_eval_comp g (hc_exp.zpow₀ _ fun t ↦ Or.inl (Complex.exp_ne_zero _)))).mul
      (continuous_poly_eval_comp f hc_exp)
  exact (hw'.mul_continuousOn hc.continuousOn).congr fun t _ ↦ by ring

private lemma det_integral_rows_add_two {n : ℕ} {μ : Measure ℝ} [SigmaFinite μ]
    (h : Fin (n + 2) → ℝ → ℂ) (g : Fin n → ℝ → ℂ) (u v : Fin (n + 2) → ℂ)
    (hint : ∀ (j : Fin n) (k : Fin (n + 2)), Integrable (fun t ↦ g j t * h k t) μ) :
    (Matrix.of fun i k : Fin (n + 2) ↦
      if hi : (i : ℕ) < n then ∫ t, g ⟨i, hi⟩ t * h k t ∂μ
      else if (i : ℕ) = n then u k else v k).det =
      ∫ θ : Fin n → ℝ, (∏ j : Fin n, g j (θ j)) *
        (Matrix.of fun i k : Fin (n + 2) ↦
          if hi : (i : ℕ) < n then h k (θ ⟨i, hi⟩)
          else if (i : ℕ) = n then u k else v k).det ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  let μn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := Matrix.of fun i k : Fin (n + 2) ↦
    if hi : (i : ℕ) < n then ∫ t, g ⟨i, hi⟩ t * h k t ∂μ
    else if (i : ℕ) = n then u k else v k
  let A : (Fin n → ℝ) → Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := fun θ ↦
    Matrix.of fun i k : Fin (n + 2) ↦
      if hi : (i : ℕ) < n then h k (θ ⟨i, hi⟩) else if (i : ℕ) = n then u k else v k
  have hprod_split (F : Fin (n + 2) → ℂ) :
      ∏ i : Fin (n + 2), F i =
        (∏ j : Fin n, F (Fin.castAdd 2 j)) * F (Fin.natAdd n 0) * F (Fin.natAdd n 1) := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have h1 : ∀ j : Fin n, j.castSucc.castSucc = Fin.castAdd 2 j := fun j ↦ Fin.ext rfl
    have h2 : Fin.castSucc (Fin.last n) = Fin.natAdd n (0 : Fin 2) := Fin.ext (by simp)
    have h3 : Fin.last (n + 1) = Fin.natAdd n (1 : Fin 2) := Fin.ext (by simp)
    simp_rw [h1, h2, h3]
  have hint_perm (σ : Equiv.Perm (Fin (n + 2))) :
      Integrable (fun θ : Fin n → ℝ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((∏ j : Fin n, g j (θ j) * h (σ (Fin.castAdd 2 j)) (θ j)) *
          u (σ (Fin.natAdd n 0)) * v (σ (Fin.natAdd n 1)))) μn := by
    have h0 := (Integrable.fintype_prod (μ := fun _ : Fin n ↦ μ)
      fun j ↦ hint j (σ (Fin.castAdd 2 j)))
    exact ((h0.mul_const _).mul_const _).const_mul _
  have hLHS : M.det = ∑ σ : Equiv.Perm (Fin (n + 2)),
      ∫ θ : Fin n → ℝ, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((∏ j : Fin n, g j (θ j) * h (σ (Fin.castAdd 2 j)) (θ j)) *
          u (σ (Fin.natAdd n 0)) * v (σ (Fin.natAdd n 1))) ∂μn := by
    rw [← Matrix.det_transpose M, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply]
    rw [hprod_split fun i ↦ M i (σ i)]
    have hrow_lt (j : Fin n) : M (Fin.castAdd 2 j) (σ (Fin.castAdd 2 j)) =
        ∫ t, g j t * h (σ (Fin.castAdd 2 j)) t ∂μ := by
      simp [M, j.isLt]
    have hrow_n : M (Fin.natAdd n 0) (σ (Fin.natAdd n 0)) = u (σ (Fin.natAdd n 0)) := by
      simp [M]
    have hrow_n1 : M (Fin.natAdd n 1) (σ (Fin.natAdd n 1)) = v (σ (Fin.natAdd n 1)) := by
      simp [M]
    simp_rw [hrow_lt, hrow_n, hrow_n1]
    rw [← MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin n ↦ μ)
      (f := fun j t ↦ g j t * h (σ (Fin.castAdd 2 j)) t),
      ← integral_mul_const, ← integral_mul_const, ← integral_const_mul]
  have hRHS : ∫ θ : Fin n → ℝ, (∏ j : Fin n, g j (θ j)) * (A θ).det ∂μn =
      ∑ σ : Equiv.Perm (Fin (n + 2)),
        ∫ θ : Fin n → ℝ, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ((∏ j : Fin n, g j (θ j) * h (σ (Fin.castAdd 2 j)) (θ j)) *
            u (σ (Fin.natAdd n 0)) * v (σ (Fin.natAdd n 1))) ∂μn := by
    rw [← integral_finsetSum Finset.univ fun σ _ ↦ hint_perm σ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    rw [← Matrix.det_transpose (A θ), Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply]
    rw [hprod_split fun i ↦ A θ i (σ i)]
    have hrow_lt (j : Fin n) : A θ (Fin.castAdd 2 j) (σ (Fin.castAdd 2 j)) =
        h (σ (Fin.castAdd 2 j)) (θ j) := by simp [A, j.isLt]
    have hrow_n : A θ (Fin.natAdd n 0) (σ (Fin.natAdd n 0)) = u (σ (Fin.natAdd n 0)) := by
      simp [A]
    have hrow_n1 : A θ (Fin.natAdd n 1) (σ (Fin.natAdd n 1)) = v (σ (Fin.natAdd n 1)) := by
      simp [A]
    simp_rw [hrow_lt, hrow_n, hrow_n1, Finset.prod_mul_distrib]; ring
  exact hLHS.trans hRHS.symm

private lemma integral_symmetrize_first_rows {n : ℕ} (W : ℝ → ℂ) (q : Fin n → ℝ → ℂ)
    (A : (Fin n → ℝ) → Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)
    (hA_perm : ∀ (σ : Equiv.Perm (Fin n)) (θ : Fin n → ℝ),
      let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ
      (A (e θ)).det = ((Equiv.Perm.sign σ : ℤ) : ℂ) * (A θ).det)
    (hint : ∀ σ : Equiv.Perm (Fin n),
      Integrable (fun θ : Fin n → ℝ ↦
        (∏ j : Fin n, W (θ j)) *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin n, q (σ j) (θ j)) * (A θ).det)
        (Measure.pi fun _ : Fin n ↦ zeroTwoPiProbMeasure)) :
    ∫ θ : Fin n → ℝ, (∏ j : Fin n, W (θ j) * q j (θ j)) * (A θ).det
        ∂(Measure.pi fun _ : Fin n ↦ zeroTwoPiProbMeasure) =
      (n.factorial : ℂ)⁻¹ * ∫ θ : Fin n → ℝ, (∏ j : Fin n, W (θ j)) *
        (Matrix.of fun j k : Fin n ↦ q k (θ j)).det * (A θ).det
        ∂(Measure.pi fun _ : Fin n ↦ zeroTwoPiProbMeasure) := by
  let μn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ zeroTwoPiProbMeasure
  have hterm (σ : Equiv.Perm (Fin n)) :
      ∫ θ : Fin n → ℝ, (∏ j : Fin n, W (θ j) * q j (θ j)) * (A θ).det ∂μn =
        ∫ θ : Fin n → ℝ, (∏ j : Fin n, W (θ j)) *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin n, q (σ j) (θ j)) * (A θ).det ∂μn := by
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ
    have hmp := MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin n ↦ zeroTwoPiProbMeasure) σ
    rw [← hmp.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    have he_app (j : Fin n) : (e θ) (σ j) = θ j :=
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n ↦ ℝ) σ θ j
    have hW : ∏ j : Fin n, W ((e θ) j) = ∏ j : Fin n, W (θ j) :=
      (Fintype.prod_equiv σ (fun j ↦ W (θ j)) (fun j ↦ W ((e θ) j)) fun j ↦
        by simp [he_app j]).symm
    have hq : ∏ j : Fin n, q j ((e θ) j) = ∏ j : Fin n, q (σ j) (θ j) :=
      (Fintype.prod_equiv σ (fun j ↦ q (σ j) (θ j)) (fun j ↦ q j ((e θ) j)) fun j ↦
        by simp [he_app j]).symm
    rw [Finset.prod_mul_distrib, hW, hq, hA_perm σ θ]; ring
  have hsum : (n.factorial : ℂ) *
      ∫ θ : Fin n → ℝ, (∏ j : Fin n, W (θ j) * q j (θ j)) * (A θ).det ∂μn =
      ∑ σ : Equiv.Perm (Fin n),
        ∫ θ : Fin n → ℝ, (∏ j : Fin n, W (θ j)) *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin n, q (σ j) (θ j)) * (A θ).det ∂μn := by
    rw [Finset.sum_congr rfl fun σ _ ↦ (hterm σ).symm, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← integral_finsetSum Finset.univ fun σ _ ↦ hint σ] at hsum
  have heq : (fun θ : Fin n → ℝ ↦ ∑ σ : Equiv.Perm (Fin n),
      (∏ j : Fin n, W (θ j)) * (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin n, q (σ j) (θ j)) *
        (A θ).det) =
      fun θ : Fin n → ℝ ↦ (∏ j : Fin n, W (θ j)) *
        (Matrix.of fun j k : Fin n ↦ q k (θ j)).det * (A θ).det := by
    ext θ
    have hdet : (Matrix.of fun j k : Fin n ↦ q k (θ j)).det =
        ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin n, q (σ j) (θ j) := by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, Matrix.of_apply]
    rw [hdet, Finset.mul_sum, Finset.sum_mul]
  rw [heq] at hsum
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact eq_inv_mul_iff_mul_eq₀ hfac |>.mpr hsum

/-- **Lemma 12** (Eq. (175),
`GW2.tex:2074--2146`) for `1 ≤ n`. -/
theorem polyP_shift_two_gap_pair {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) (r : ℤ)
    {n : ℕ} (hn : 1 ≤ n)
    (hDr : ∀ j ≤ n + 1, detD (circleMoment w) r j ≠ 0)
    (hDp2 : ∀ j ≤ n + 1, detD (circleMoment w) (r + 2) j ≠ 0)
    {z : ℂ} (hz : z ≠ 0) :
    (polyP (circleMoment w) (r + 2) (n + 1)).eval z⁻¹ *
        (polyP (circleMoment w) (r + 2) (n - 1)).eval (-z⁻¹) -
      (polyP (circleMoment w) (r + 2) (n + 1)).eval (-z⁻¹) *
        (polyP (circleMoment w) (r + 2) (n - 1)).eval z⁻¹ =
      (normH (circleMoment w) (r + 2) (n - 1) * detD (circleMoment w) r n /
        (normH (circleMoment w) (r + 2) n * detD (circleMoment w) (r + 2) n)) *
        (2 * z ^ (-2 * (n : ℤ) - 1)) *
        ((z ^ 2 + subLeadQ (circleMoment w) r (n + 1) 1 -
            subLeadQ (circleMoment w) (r + 2) n 1) *
          (polyQ (circleMoment w) r n).eval (z ^ 2) -
          (polyQ (circleMoment w) r (n + 1)).eval (z ^ 2)) := by
  let wm := circleMoment w
  let P : ℕ → Polynomial ℂ := polyP wm (r + 2)
  let Q : ℕ → Polynomial ℂ := polyQ wm (r + 2)
  let q : Fin n → Polynomial ℂ := fun j ↦ if (j : ℕ) < n - 1 then Q (j : ℕ) else Q n
  let ζ : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ))
  let W : ℝ → ℂ := fun t ↦ w (ζ t) * (ζ t) ^ (-(r + 2))
  let qf : Fin n → ℝ → ℂ := fun j t ↦ (q j).eval ((ζ t) ^ (-2 : ℤ))
  let Pf : Fin (n + 2) → ℝ → ℂ := fun k t ↦ (P (k : ℕ)).eval (ζ t)
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := Matrix.of fun i k : Fin (n + 2) ↦
    if hi : (i : ℕ) < n then circleSlantedPairingPQ w (r + 2) (P (k : ℕ)) (q ⟨i, hi⟩)
    else if (i : ℕ) = n then (P (k : ℕ)).eval z⁻¹ else (P (k : ℕ)).eval (-z⁻¹)
  have hM_orth : M.det = (detD wm (r + 2) (n - 1) * normH wm (r + 2) n) *
      ((P (n + 1)).eval z⁻¹ * (P (n - 1)).eval (-z⁻¹) -
        (P (n + 1)).eval (-z⁻¹) * (P (n - 1)).eval z⁻¹) := by
    let k₀ : Fin (n + 2) := ⟨n - 1, by omega⟩
    let k₁ : Fin (n + 2) := ⟨n, by omega⟩
    have hk01 : k₀ ≠ k₁ := fun h ↦ by have := congrArg Fin.val h; simp [k₀, k₁] at this; omega
    let N : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := M.submatrix id (Equiv.swap k₀ k₁)
    have hMN : M.det = -N.det := by
      have hperm := Matrix.det_permute (Equiv.swap k₀ k₁) Mᵀ
      simp only [Matrix.det_transpose] at hperm
      have hNT : Nᵀ = Mᵀ.submatrix (Equiv.swap k₀ k₁) id := by ext a b; rfl
      rw [← Matrix.det_transpose N, hNT, hperm, Equiv.Perm.sign_swap hk01]
      simp
    have hN_row (j k : Fin (n + 2)) (hj : (j : ℕ) < n) :
        N j k = if (k : ℕ) = (j : ℕ) then
          (if (j : ℕ) < n - 1 then normH wm (r + 2) (j : ℕ) else normH wm (r + 2) n) else 0 := by
      simp only [N, Matrix.submatrix_apply, id_eq, M, Matrix.of_apply, hj, ↓reduceDIte]
      have hP_ne : detD wm (r + 2) (Equiv.swap k₀ k₁ k : ℕ) ≠ 0 :=
        hDp2 _ (Nat.lt_succ_iff.mp (Equiv.swap k₀ k₁ k).isLt)
      by_cases hj' : (j : ℕ) < n - 1
      · have hq : q ⟨(j : ℕ), hj⟩ = Q (j : ℕ) :=
          ite_eq_left_iff.mpr (fun h ↦ absurd hj' h)
        rw [hq, circleSlantedPairingPQ_polyP_polyQ hw hP_ne (hDp2 _ (by omega)),
          ite_eq_left_iff.mpr (fun h ↦ absurd hj' h)]
        by_cases hkj : (k : ℕ) = (j : ℕ)
        · have hk_ne0 : k ≠ k₀ := fun h ↦ by subst h; simp [k₀] at hkj; omega
          have hk_ne1 : k ≠ k₁ := fun h ↦ by subst h; simp [k₁] at hkj; omega
          rw [Equiv.swap_apply_of_ne_of_ne hk_ne0 hk_ne1, hkj,
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        · have hsw_ne : ((Equiv.swap k₀ k₁ k : Fin (n + 2)) : ℕ) ≠ (j : ℕ) := by
            intro h
            have heq : Equiv.swap k₀ k₁ k = ⟨(j : ℕ), by omega⟩ := Fin.ext h
            have hk_eq : k = Equiv.swap k₀ k₁ ⟨(j : ℕ), by omega⟩ := by
              rw [← heq, Equiv.swap_apply_self]
            have hj0 : (⟨(j : ℕ), by omega⟩ : Fin (n + 2)) ≠ k₀ := fun h0 ↦ by
              have := congrArg Fin.val h0; simp [k₀] at this; omega
            have hj1 : (⟨(j : ℕ), by omega⟩ : Fin (n + 2)) ≠ k₁ := fun h1 ↦ by
              have := congrArg Fin.val h1; simp [k₁] at this; omega
            rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1] at hk_eq
            exact hkj (by simp [hk_eq])
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsw_ne),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hkj)]
      · have hjval : (j : ℕ) = n - 1 := by omega
        have hq : q ⟨(j : ℕ), hj⟩ = Q n :=
          ite_eq_right_iff.mpr (fun h ↦ absurd h hj')
        rw [hq, circleSlantedPairingPQ_polyP_polyQ hw hP_ne (hDp2 _ (by omega)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hj')]
        by_cases hkj : (k : ℕ) = (j : ℕ)
        · have hkk0 : k = k₀ := Fin.ext (by simp [k₀, hkj, hjval])
          have hk₀_val : (k₀ : ℕ) = (j : ℕ) := by simp [k₀, hjval]
          rw [hkk0, Equiv.swap_apply_left, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hk₀_val h)]
        · have hsw_ne : ((Equiv.swap k₀ k₁ k : Fin (n + 2)) : ℕ) ≠ n := by
            intro h
            have heq : Equiv.swap k₀ k₁ k = k₁ := Fin.ext h
            have hkk0 : k = k₀ := (Equiv.swap_apply_eq_iff.mp (by simpa using heq)).trans
              (Equiv.swap_apply_right k₀ k₁)
            exact hkj (by simp [hkk0, k₀, hjval])
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsw_ne),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hkj)]
    have hN_det := det_lowerBlock_fin_add_two' N (fun j k hj hjk ↦ by
      rw [hN_row j k hj, ite_eq_right_iff.mpr (fun h ↦ absurd h hjk.ne')])
    have hdiag : (∏ j : Fin n, N (Fin.castAdd 2 j) (Fin.castAdd 2 j)) =
        detD wm (r + 2) (n - 1) * normH wm (r + 2) n := by
      have hterm (j : Fin n) : N (Fin.castAdd 2 j) (Fin.castAdd 2 j) =
          if (j : ℕ) < n - 1 then normH wm (r + 2) (j : ℕ) else normH wm (r + 2) n := by
        rw [hN_row _ _ (by simp [j.isLt]), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; simp
      simp_rw [hterm]
      rw [show n = (n - 1) + 1 by omega, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.isLt, ↓reduceIte, Fin.val_last, lt_self_iff_false,
        Nat.add_sub_cancel]
      rw [Fin.prod_univ_eq_prod_range (fun j ↦ normH wm (r + 2) j) (n - 1),
        ← detD_eq_prod_normH fun j hj ↦ hDp2 j (by omega)]
    rw [hMN, hN_det, hdiag]
    have h00 : N (Fin.natAdd n 0) (Fin.natAdd n 0) = (P (n - 1)).eval z⁻¹ := by
      have hk0_eq : Equiv.swap k₀ k₁ (Fin.natAdd n 0) = k₀ := by
        rw [show (Fin.natAdd n (0 : Fin 2) : Fin (n + 2)) = k₁ from Fin.ext (by simp [k₁]),
          Equiv.swap_apply_right]
      simp [N, Matrix.submatrix_apply, hk0_eq, M, Matrix.of_apply, k₀]
    have h01 : N (Fin.natAdd n 0) (Fin.natAdd n 1) = (P (n + 1)).eval z⁻¹ := by
      have hne0 : Fin.natAdd n (1 : Fin 2) ≠ k₀ := fun h ↦ by
        have := congrArg Fin.val h; simp [k₀] at this; omega
      have hne1 : Fin.natAdd n (1 : Fin 2) ≠ k₁ := fun h ↦ by
        have := congrArg Fin.val h; simp [k₁] at this
      simp [N, Matrix.submatrix_apply, Equiv.swap_apply_of_ne_of_ne hne0 hne1, M, Matrix.of_apply]
    have h10 : N (Fin.natAdd n 1) (Fin.natAdd n 0) = (P (n - 1)).eval (-z⁻¹) := by
      have hk0_eq : Equiv.swap k₀ k₁ (Fin.natAdd n 0) = k₀ := by
        rw [show (Fin.natAdd n (0 : Fin 2) : Fin (n + 2)) = k₁ from Fin.ext (by simp [k₁]),
          Equiv.swap_apply_right]
      simp [N, Matrix.submatrix_apply, hk0_eq, M, Matrix.of_apply, k₀]
    have h11 : N (Fin.natAdd n 1) (Fin.natAdd n 1) = (P (n + 1)).eval (-z⁻¹) := by
      have hne0 : Fin.natAdd n (1 : Fin 2) ≠ k₀ := fun h ↦ by
        have := congrArg Fin.val h; simp [k₀] at this; omega
      have hne1 : Fin.natAdd n (1 : Fin 2) ≠ k₁ := fun h ↦ by
        have := congrArg Fin.val h; simp [k₁] at this
      simp [N, Matrix.submatrix_apply, Equiv.swap_apply_of_ne_of_ne hne0 hne1, M, Matrix.of_apply]
    rw [h00, h01, h10, h11]; ring
  let μn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ zeroTwoPiProbMeasure
  let A : (Fin n → ℝ) → Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := fun θ ↦
    Matrix.of fun i k : Fin (n + 2) ↦
      if hi : (i : ℕ) < n then Pf k (θ ⟨i, hi⟩)
      else if (i : ℕ) = n then (P (k : ℕ)).eval z⁻¹ else (P (k : ℕ)).eval (-z⁻¹)
  have hM_int1 : M.det = ∫ θ : Fin n → ℝ, (∏ j : Fin n, W (θ j) * qf j (θ j)) * (A θ).det ∂μn := by
    have hM_eq : M = Matrix.of fun i k : Fin (n + 2) ↦
        if hi : (i : ℕ) < n then ∫ t, (W t * qf ⟨i, hi⟩ t) * Pf k t ∂zeroTwoPiProbMeasure
        else if (i : ℕ) = n then (P (k : ℕ)).eval z⁻¹ else (P (k : ℕ)).eval (-z⁻¹) := by
      ext i k
      by_cases hi : (i : ℕ) < n
      · simp only [M, hi, ↓reduceDIte, W, qf, Pf, Matrix.of_apply]
        exact circleSlantedPairingPQ_eq_integral_zeroTwoPi (r + 2) (P (k : ℕ)) (q ⟨i, hi⟩)
      · simp [M, hi]
    rw [hM_eq]
    exact det_integral_rows_add_two Pf (fun j t ↦ W t * qf j t)
      (fun k ↦ (P (k : ℕ)).eval z⁻¹) (fun k ↦ (P (k : ℕ)).eval (-z⁻¹)) fun j k ↦ by
      simpa only [W, qf, Pf, mul_assoc] using
        integrable_circle_factor_zeroTwoPi hw (r + 2) (P (k : ℕ)) (q j)
  have hA_det (θ : Fin n → ℝ) : (A θ).det = -(2 * z ^ (-2 * (n : ℤ) - 1)) *
      (∏ j : Fin n, (ζ (θ j)) ^ 2) * (∏ j : Fin n, (z ^ 2 - (ζ (θ j)) ^ (-2 : ℤ))) *
      ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·), (ζ (θ k) - ζ (θ j)) := by
    let ξ : Fin (n + 2) → ℂ := Fin.snoc (Fin.snoc (fun j : Fin n ↦ ζ (θ j)) z⁻¹) (-z⁻¹)
    have hP_eval (x : ℂ) (k : Fin (n + 2)) :
        ∑ l : Fin (n + 2), x ^ (l : ℕ) * (coeffMatP wm (r + 2) (n + 2))ᵀ l k =
          (P (k : ℕ)).eval x := by
      simp only [Matrix.transpose_apply, coeffMatP_apply]
      rw [Fin.sum_univ_eq_sum_range (fun l ↦ x ^ l * (P (k : ℕ)).coeff l)]
      simp_rw [mul_comm (x ^ _)]
      rw [← Polynomial.eval_eq_sum_range' ((polyP_natDegree_le wm (r + 2) k).trans_lt k.isLt)]
    have hfac : A θ = Matrix.vandermonde ξ * (coeffMatP wm (r + 2) (n + 2))ᵀ := by
      ext i k
      simp only [Matrix.mul_apply, Matrix.vandermonde_apply, A, Matrix.of_apply]
      by_cases hi : (i : ℕ) < n
      · have hξ : ξ i = ζ (θ ⟨i, hi⟩) := by
          have hξ_eq : ξ i = ξ ((⟨(i : ℕ), hi⟩ : Fin n).castSucc.castSucc) :=
            congrArg ξ (Fin.ext rfl)
          rw [hξ_eq]; dsimp only [ξ]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        simp only [hi, ↓reduceDIte, hξ, Pf]
        exact (hP_eval _ k).symm
      · by_cases hin : (i : ℕ) = n
        · have hξ : ξ i = z⁻¹ := by
            have hξ_eq : ξ i = ξ ((Fin.last n : Fin (n + 1)).castSucc) :=
              congrArg ξ (Fin.ext (by simp [hin]))
            rw [hξ_eq]; dsimp only [ξ]; rw [Fin.snoc_castSucc, Fin.snoc_last]
          simp only [hi, ↓reduceDIte]
          simp only [hin, ↓reduceIte, hξ]
          exact (hP_eval z⁻¹ k).symm
        · have hξ : ξ i = -z⁻¹ := by
            have hξ_eq : ξ i = ξ (Fin.last (n + 1)) :=
              congrArg ξ (Fin.ext (by simp; omega))
            rw [hξ_eq]; dsimp only [ξ]; rw [Fin.snoc_last]
          simp only [hi, ↓reduceDIte]
          simp only [hin, ↓reduceIte, hξ]
          exact (hP_eval (-z⁻¹) k).symm
    have hc_det : ((coeffMatP wm (r + 2) (n + 2))ᵀ).det = 1 := by
      rw [Matrix.det_transpose]; exact coeffMatP_det fun j hj ↦ hDp2 j (Nat.lt_succ_iff.mp hj)
    rw [hfac, Matrix.det_mul, hc_det, mul_one,
      det_vandermonde_snoc (Fin.snoc (fun j : Fin n ↦ ζ (θ j)) z⁻¹) (-z⁻¹),
      Fin.prod_univ_castSucc, Fin.snoc_last, det_vandermonde_snoc]
    simp only [Fin.snoc_castSucc]
    have hprod_pair : (∏ j : Fin n, (-z⁻¹ - ζ (θ j))) * (∏ j : Fin n, (z⁻¹ - ζ (θ j))) =
        (z ^ (-2 * (n : ℤ)) * ∏ j : Fin n, (ζ (θ j)) ^ 2) *
          ∏ j : Fin n, (z ^ 2 - (ζ (θ j)) ^ (-2 : ℤ)) := by
      rw [← Finset.prod_mul_distrib]
      have hz2 : z ^ (-2 * (n : ℤ)) = ∏ _ : Fin n, z ^ (-2 : ℤ) := by
        rw [_root_.zpow_mul, _root_.zpow_natCast, Finset.prod_const, Finset.card_fin]
      rw [hz2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hζ0 : ζ (θ j) ≠ 0 := Complex.exp_ne_zero _
      field_simp [hz, hζ0]; ring
    have h2z : (-z⁻¹ - z⁻¹) * z ^ (-2 * (n : ℤ)) = -(2 * z ^ (-2 * (n : ℤ) - 1)) := by
      have : z⁻¹ * z ^ (-2 * (n : ℤ)) = z ^ (-2 * (n : ℤ) - 1) := by
        rw [← _root_.zpow_neg_one, ← zpow_add₀ hz]; congr 1; ring
      linear_combination -2 * this
    rw [Matrix.det_vandermonde]
    simp_rw [show ∀ j : Fin n, Finset.Ioi j = Finset.univ.filter (j < ·) from fun j ↦ by
      ext k; simp]
    calc
      (∏ j : Fin n, (-z⁻¹ - ζ (θ j))) * (-z⁻¹ - z⁻¹) *
          ((∏ j : Fin n, (z⁻¹ - ζ (θ j))) *
            ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·), (ζ (θ k) - ζ (θ j))) =
        (-z⁻¹ - z⁻¹) * ((∏ j : Fin n, (-z⁻¹ - ζ (θ j))) * (∏ j : Fin n, (z⁻¹ - ζ (θ j)))) *
          ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·), (ζ (θ k) - ζ (θ j)) := by ring
      _ = _ := by
        rw [hprod_pair]
        calc
          (-z⁻¹ - z⁻¹) * ((z ^ (-2 * (n : ℤ)) * ∏ j : Fin n, (ζ (θ j)) ^ 2) *
              ∏ j : Fin n, (z ^ 2 - (ζ (θ j)) ^ (-2 : ℤ))) *
              ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·), (ζ (θ k) - ζ (θ j)) =
            ((-z⁻¹ - z⁻¹) * z ^ (-2 * (n : ℤ))) * (∏ j : Fin n, (ζ (θ j)) ^ 2) *
              (∏ j : Fin n, (z ^ 2 - (ζ (θ j)) ^ (-2 : ℤ))) *
              ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·), (ζ (θ k) - ζ (θ j)) := by ring
          _ = _ := by rw [h2z]
  have hA_perm (σ : Equiv.Perm (Fin n)) (θ : Fin n → ℝ) :
      let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ
      (A (e θ)).det = ((Equiv.Perm.sign σ : ℤ) : ℂ) * (A θ).det := by
    dsimp only
    let p : Fin (n + 2) → Prop := fun i ↦ (i : ℕ) < n
    let f : Fin n ≃ Subtype p :=
      ⟨fun j ↦ ⟨Fin.castAdd 2 j, by simp [p, j.isLt]⟩,
       fun i ↦ ⟨i.1, i.2⟩, fun j ↦ Fin.ext rfl, fun i ↦ Subtype.ext (Fin.ext rfl)⟩
    let τ : Equiv.Perm (Fin (n + 2)) := σ.extendDomain f
    have hsub : (A (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ θ)).submatrix τ id = A θ := by
      ext i k
      simp only [Matrix.submatrix_apply, id_eq]
      by_cases hi : (i : ℕ) < n
      · have hτ : τ i = Fin.castAdd 2 (σ ⟨i, hi⟩) := by
          have hi_eq : i = (f ⟨i, hi⟩).1 := Fin.ext rfl
          conv_lhs => rw [hi_eq]
          rw [Equiv.Perm.extendDomain_apply_image]
          rfl
        have heq : (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ θ) (σ ⟨i, hi⟩) =
            θ ⟨i, hi⟩ :=
          MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n ↦ ℝ) σ θ ⟨i, hi⟩
        simp only [A, Matrix.of_apply, hτ, Fin.val_castAdd, (σ ⟨i, hi⟩).isLt, ↓reduceDIte,
          hi, heq]
      · have hτ : τ i = i := Equiv.Perm.extendDomain_apply_not_subtype σ f hi
        simp [A, hτ, hi]
    have hdet := Matrix.det_permute τ (A (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ θ))
    rw [hsub, Equiv.Perm.sign_extendDomain] at hdet
    have hsq : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    calc
      (A (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ θ)).det =
          1 * (A (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ θ)).det := (one_mul _).symm
      _ = ((Equiv.Perm.sign σ : ℤ) : ℂ) * (((Equiv.Perm.sign σ : ℤ) : ℂ) *
            (A (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ θ)).det) := by
          rw [← mul_assoc, hsq]
      _ = ((Equiv.Perm.sign σ : ℤ) : ℂ) * (A θ).det := by rw [← hdet]
  have hint_perm (σ : Equiv.Perm (Fin n)) :
      Integrable (fun θ : Fin n → ℝ ↦
        (∏ j : Fin n, W (θ j)) *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin n, qf (σ j) (θ j)) * (A θ).det) μn := by
    have hdet_exp (θ : Fin n → ℝ) : (∏ j : Fin n, W (θ j)) *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin n, qf (σ j) (θ j)) * (A θ).det =
        ∑ ρ : Equiv.Perm (Fin (n + 2)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
            ((A θ (Fin.natAdd n 0) (ρ (Fin.natAdd n 0))) *
              (A θ (Fin.natAdd n 1) (ρ (Fin.natAdd n 1)))) *
            ∏ j : Fin n, (W (θ j) * qf (σ j) (θ j) * Pf (ρ (Fin.castAdd 2 j)) (θ j)) := by
      rw [← Matrix.det_transpose (A θ), Matrix.det_apply]
      simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      have hjc (j : Fin n) : j.castSucc.castSucc = Fin.castAdd 2 j := Fin.ext rfl
      have h1 (j : Fin n) : A θ (j.castSucc.castSucc) (ρ (j.castSucc.castSucc)) =
          Pf (ρ (Fin.castAdd 2 j)) (θ j) := by rw [hjc j]; simp [A, j.isLt]
      have hrow_n : A θ (Fin.castSucc (Fin.last n)) (ρ (Fin.castSucc (Fin.last n))) =
          A θ (Fin.natAdd n 0) (ρ (Fin.natAdd n 0)) := by
        rw [show Fin.castSucc (Fin.last n) = Fin.natAdd n (0 : Fin 2) from Fin.ext (by simp)]
      have hrow_n1 : A θ (Fin.last (n + 1)) (ρ (Fin.last (n + 1))) =
          A θ (Fin.natAdd n 1) (ρ (Fin.natAdd n 1)) := by
        rw [show Fin.last (n + 1) = Fin.natAdd n (1 : Fin 2) from Fin.ext (by simp)]
      simp_rw [h1, hrow_n, hrow_n1, Finset.prod_mul_distrib]; ring
    simp_rw [hdet_exp]
    refine integrable_finsetSum Finset.univ fun ρ _ ↦ ?_
    have hc_n : ∀ θ : Fin n → ℝ, A θ (Fin.natAdd n 0) (ρ (Fin.natAdd n 0)) =
        (P (ρ (Fin.natAdd n 0) : ℕ)).eval z⁻¹ := fun θ ↦ by simp [A]
    have hc_n1 : ∀ θ : Fin n → ℝ, A θ (Fin.natAdd n 1) (ρ (Fin.natAdd n 1)) =
        (P (ρ (Fin.natAdd n 1) : ℕ)).eval (-z⁻¹) := fun θ ↦ by simp [A]
    simp_rw [hc_n, hc_n1]
    refine (Integrable.fintype_prod (μ := fun _ : Fin n ↦ zeroTwoPiProbMeasure)
      (f := fun j t ↦ W t * qf (σ j) t * Pf (ρ (Fin.castAdd 2 j)) t) fun j ↦ ?_).const_mul _
    simpa only [W, qf, Pf, mul_assoc] using
      integrable_circle_factor_zeroTwoPi hw (r + 2) (P (ρ (Fin.castAdd 2 j) : ℕ)) (q (σ j))
  have hM_sym := hM_int1.trans (integral_symmetrize_first_rows W qf A hA_perm hint_perm)
  have hintegrand (θ : Fin n → ℝ) :
      (∏ j : Fin n, W (θ j)) * (Matrix.of fun j k : Fin n ↦ qf k (θ j)).det * (A θ).det =
        -(2 * z ^ (-2 * (n : ℤ) - 1)) *
          (subLeadQ wm (r + 2) n 1 *
            ((∏ j : Fin n, w (ζ (θ j)) * (ζ (θ j)) ^ (-r) * (z ^ 2 - (ζ (θ j)) ^ (-2 : ℤ))) *
              ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·),
                (ζ (θ k) - ζ (θ j)) * ((ζ (θ k)) ^ (-2 : ℤ) - (ζ (θ j)) ^ (-2 : ℤ))) +
          ((∏ j : Fin n, w (ζ (θ j)) * (ζ (θ j)) ^ (-r)) *
            (∑ l : Fin n, (ζ (θ l)) ^ (-2 : ℤ)) *
            (∏ m : Fin n, (z ^ 2 - (ζ (θ m)) ^ (-2 : ℤ))) *
            ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·),
              (ζ (θ k) - ζ (θ j)) * ((ζ (θ k)) ^ (-2 : ℤ) - (ζ (θ j)) ^ (-2 : ℤ)))) := by
    have hQ_det : (Matrix.of fun j k : Fin n ↦ qf k (θ j)).det =
        (subLeadQ wm (r + 2) n 1 + ∑ l : Fin n, (ζ (θ l)) ^ (-2 : ℤ)) *
          ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·),
            ((ζ (θ k)) ^ (-2 : ℤ) - (ζ (θ j)) ^ (-2 : ℤ)) :=
      det_shiftedVandermonde_polyQ wm (r + 2) hn (fun j hj ↦ hDp2 j (by omega))
        (fun j ↦ (ζ (θ j)) ^ (-2 : ℤ))
    have hW_pow : (∏ j : Fin n, W (θ j)) * (∏ j : Fin n, (ζ (θ j)) ^ 2) =
        ∏ j : Fin n, w (ζ (θ j)) * (ζ (θ j)) ^ (-r) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hζ0 : ζ (θ j) ≠ 0 := Complex.exp_ne_zero _
      have hp : (ζ (θ j)) ^ (-(r + 2)) * (ζ (θ j)) ^ 2 = (ζ (θ j)) ^ (-r) := by
        rw [← zpow_natCast (ζ (θ j)) 2, ← zpow_add₀ hζ0]; congr 1; ring
      dsimp only [W]; linear_combination (w (ζ (θ j))) * hp
    have hWZ : (∏ j : Fin n, w (ζ (θ j)) * (ζ (θ j)) ^ (-r)) *
        (∏ j : Fin n, (z ^ 2 - (ζ (θ j)) ^ (-2 : ℤ))) =
        ∏ j : Fin n, w (ζ (θ j)) * (ζ (θ j)) ^ (-r) * (z ^ 2 - (ζ (θ j)) ^ (-2 : ℤ)) :=
      Finset.prod_mul_distrib.symm
    have hV_prod : (∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·),
          ((ζ (θ k)) ^ (-2 : ℤ) - (ζ (θ j)) ^ (-2 : ℤ))) *
        (∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·), (ζ (θ k) - ζ (θ j))) =
        ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·),
          (ζ (θ k) - ζ (θ j)) * ((ζ (θ k)) ^ (-2 : ℤ) - (ζ (θ j)) ^ (-2 : ℤ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun k _ ↦ mul_comm _ _
    rw [hQ_det, hA_det θ]
    calc
      (∏ j : Fin n, W (θ j)) *
          ((subLeadQ wm (r + 2) n 1 + ∑ l : Fin n, (ζ (θ l)) ^ (-2 : ℤ)) *
            ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·),
              ((ζ (θ k)) ^ (-2 : ℤ) - (ζ (θ j)) ^ (-2 : ℤ))) *
          (-(2 * z ^ (-2 * (n : ℤ) - 1)) * (∏ j : Fin n, (ζ (θ j)) ^ 2) *
            (∏ j : Fin n, (z ^ 2 - (ζ (θ j)) ^ (-2 : ℤ))) *
            ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·), (ζ (θ k) - ζ (θ j))) =
        -(2 * z ^ (-2 * (n : ℤ) - 1)) *
          (subLeadQ wm (r + 2) n 1 *
              (((∏ j : Fin n, W (θ j)) * (∏ j : Fin n, (ζ (θ j)) ^ 2)) *
                (∏ j : Fin n, (z ^ 2 - (ζ (θ j)) ^ (-2 : ℤ)))) *
              ((∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·),
                  ((ζ (θ k)) ^ (-2 : ℤ) - (ζ (θ j)) ^ (-2 : ℤ))) *
                (∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·), (ζ (θ k) - ζ (θ j)))) +
            ((∏ j : Fin n, W (θ j)) * (∏ j : Fin n, (ζ (θ j)) ^ 2)) *
              (∑ l : Fin n, (ζ (θ l)) ^ (-2 : ℤ)) *
              (∏ j : Fin n, (z ^ 2 - (ζ (θ j)) ^ (-2 : ℤ))) *
              ((∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·),
                  ((ζ (θ k)) ^ (-2 : ℤ) - (ζ (θ j)) ^ (-2 : ℤ))) *
                (∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·), (ζ (θ k) - ζ (θ j))))) := by ring
      _ = _ := by rw [hW_pow, hWZ, hV_prod]; ring
  have hint_piece1 : Integrable (fun θ : Fin n → ℝ ↦
      subLeadQ wm (r + 2) n 1 *
        ((∏ j : Fin n, w (ζ (θ j)) * (ζ (θ j)) ^ (-r) * (z ^ 2 - (ζ (θ j)) ^ (-2 : ℤ))) *
          ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·),
            (ζ (θ k) - ζ (θ j)) * ((ζ (θ k)) ^ (-2 : ℤ) - (ζ (θ j)) ^ (-2 : ℤ)))) μn :=
    (integrable_slantedMultiInt (circleIntegrable_mul_zpow_sub_inv_sq hw r (z ^ 2)) n).const_mul _
  have hint_full : Integrable (fun θ : Fin n → ℝ ↦
      (∏ j : Fin n, W (θ j)) * (Matrix.of fun j k : Fin n ↦ qf k (θ j)).det * (A θ).det) μn := by
    have hdet_exp (θ : Fin n → ℝ) : (∏ j : Fin n, W (θ j)) *
          (Matrix.of fun j k : Fin n ↦ qf k (θ j)).det * (A θ).det =
        ∑ σ : Equiv.Perm (Fin n),
          (∏ j : Fin n, W (θ j)) *
            (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin n, qf (σ j) (θ j)) * (A θ).det := by
      have hdet : (Matrix.of fun j k : Fin n ↦ qf k (θ j)).det =
          ∑ σ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin n, qf (σ j) (θ j) := by
        rw [← Matrix.det_transpose, Matrix.det_apply]
        simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, Matrix.of_apply]
      rw [hdet, Finset.mul_sum, Finset.sum_mul]
    simp_rw [hdet_exp]
    exact integrable_finsetSum Finset.univ fun σ _ ↦ hint_perm σ
  have hpiece2_eq (θ : Fin n → ℝ) :
      ((∏ j : Fin n, w (ζ (θ j)) * (ζ (θ j)) ^ (-r)) * (∑ l : Fin n, (ζ (θ l)) ^ (-2 : ℤ)) *
        (∏ m : Fin n, (z ^ 2 - (ζ (θ m)) ^ (-2 : ℤ))) *
        ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·),
          (ζ (θ k) - ζ (θ j)) * ((ζ (θ k)) ^ (-2 : ℤ) - (ζ (θ j)) ^ (-2 : ℤ))) =
      (-(2 * z ^ (-2 * (n : ℤ) - 1)))⁻¹ *
        ((∏ j : Fin n, W (θ j)) * (Matrix.of fun j k : Fin n ↦ qf k (θ j)).det * (A θ).det) -
        subLeadQ wm (r + 2) n 1 *
          ((∏ j : Fin n, w (ζ (θ j)) * (ζ (θ j)) ^ (-r) * (z ^ 2 - (ζ (θ j)) ^ (-2 : ℤ))) *
            ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·),
              (ζ (θ k) - ζ (θ j)) * ((ζ (θ k)) ^ (-2 : ℤ) - (ζ (θ j)) ^ (-2 : ℤ))) := by
    have hcoeff_ne : -(2 * z ^ (-2 * (n : ℤ) - 1)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero two_ne_zero (zpow_ne_zero _ hz))
    rw [hintegrand θ, ← mul_assoc, inv_mul_cancel₀ hcoeff_ne, one_mul]; ring
  have hint_piece2 : Integrable (fun θ : Fin n → ℝ ↦
      (∏ j : Fin n, w (ζ (θ j)) * (ζ (θ j)) ^ (-r)) * (∑ l : Fin n, (ζ (θ l)) ^ (-2 : ℤ)) *
        (∏ m : Fin n, (z ^ 2 - (ζ (θ m)) ^ (-2 : ℤ))) *
        ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·),
          (ζ (θ k) - ζ (θ j)) * ((ζ (θ k)) ^ (-2 : ℤ) - (ζ (θ j)) ^ (-2 : ℤ))) μn := by
    simp_rw [hpiece2_eq]
    exact (hint_full.const_mul _).sub hint_piece1
  have hI1 : (n.factorial : ℂ)⁻¹ * ∫ θ : Fin n → ℝ,
      subLeadQ wm (r + 2) n 1 *
        ((∏ j : Fin n, w (ζ (θ j)) * (ζ (θ j)) ^ (-r) * (z ^ 2 - (ζ (θ j)) ^ (-2 : ℤ))) *
          ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·),
            (ζ (θ k) - ζ (θ j)) * ((ζ (θ k)) ^ (-2 : ℤ) - (ζ (θ j)) ^ (-2 : ℤ))) ∂μn =
      subLeadQ wm (r + 2) n 1 * (detD wm r n * (polyQ wm r n).eval (z ^ 2)) := by
    have hq := unnormPolyQ_eval_eq_slantedMultiInt hw r n (z ^ 2)
    rw [slantedMultiInt_def] at hq
    rw [integral_const_mul, mul_left_comm]
    dsimp only [ζ, μn, wm]
    rw [← hq, polyQ_eval, mul_inv_cancel_left₀ (hDr n (by omega))]
  have hI2 := slantedMultiInt_sum_inv_sq_mul hw hDr (z ^ 2)
  let I₁ : ℂ := ∫ θ : Fin n → ℝ,
    subLeadQ wm (r + 2) n 1 *
      ((∏ j : Fin n, w (ζ (θ j)) * (ζ (θ j)) ^ (-r) * (z ^ 2 - (ζ (θ j)) ^ (-2 : ℤ))) *
        ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·),
          (ζ (θ k) - ζ (θ j)) * ((ζ (θ k)) ^ (-2 : ℤ) - (ζ (θ j)) ^ (-2 : ℤ))) ∂μn
  let I₂ : ℂ := ∫ θ : Fin n → ℝ,
    (∏ j : Fin n, w (ζ (θ j)) * (ζ (θ j)) ^ (-r)) * (∑ l : Fin n, (ζ (θ l)) ^ (-2 : ℤ)) *
      (∏ m : Fin n, (z ^ 2 - (ζ (θ m)) ^ (-2 : ℤ))) *
      ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·),
        (ζ (θ k) - ζ (θ j)) * ((ζ (θ k)) ^ (-2 : ℤ) - (ζ (θ j)) ^ (-2 : ℤ)) ∂μn
  have hM_val : M.det = (2 * z ^ (-2 * (n : ℤ) - 1)) * detD wm r n *
      ((z ^ 2 + subLeadQ wm r (n + 1) 1 - subLeadQ wm (r + 2) n 1) *
        (polyQ wm r n).eval (z ^ 2) - (polyQ wm r (n + 1)).eval (z ^ 2)) := by
    rw [hM_sym]
    simp_rw [hintegrand]
    rw [integral_const_mul, integral_add hint_piece1 hint_piece2]
    have hI2' : (n.factorial : ℂ)⁻¹ * I₂ = -detD wm r n *
        ((z ^ 2 + subLeadQ wm r (n + 1) 1) * (polyQ wm r n).eval (z ^ 2) -
          (polyQ wm r (n + 1)).eval (z ^ 2)) := by
      simpa only [I₂, ζ, μn] using hI2
    calc
      (n.factorial : ℂ)⁻¹ * (-(2 * z ^ (-2 * (n : ℤ) - 1)) * (I₁ + I₂)) =
        -(2 * z ^ (-2 * (n : ℤ) - 1)) * ((n.factorial : ℂ)⁻¹ * I₁ + (n.factorial : ℂ)⁻¹ * I₂) :=
          by ring
      _ = -(2 * z ^ (-2 * (n : ℤ) - 1)) *
          (subLeadQ wm (r + 2) n 1 * (detD wm r n * (polyQ wm r n).eval (z ^ 2)) +
            (-detD wm r n * ((z ^ 2 + subLeadQ wm r (n + 1) 1) *
              (polyQ wm r n).eval (z ^ 2) - (polyQ wm r (n + 1)).eval (z ^ 2)))) := by
          rw [show (n.factorial : ℂ)⁻¹ * I₁ = subLeadQ wm (r + 2) n 1 *
            (detD wm r n * (polyQ wm r n).eval (z ^ 2)) from hI1, hI2']
      _ = _ := by ring
  rw [hM_orth] at hM_val
  have hDn : detD wm (r + 2) n ≠ 0 := hDp2 n (by omega)
  have hDnm : detD wm (r + 2) (n - 1) ≠ 0 := hDp2 (n - 1) (by omega)
  have hDn1 : detD wm (r + 2) (n + 1) ≠ 0 := hDp2 (n + 1) le_rfl
  dsimp only [wm, P] at hM_val hDn hDnm hDn1
  simp only [normH_def] at hM_val ⊢
  rw [Nat.sub_add_cancel hn]
  field_simp [hDn, hDnm, hDn1] at hM_val ⊢
  linear_combination hM_val

end GapDeterminant

/-! ### Proposition 1 and Theorem 7 (Eq. (49)) -/

section ChristoffelDarbouxIdentities

private lemma eq_zero_of_slantedPairingPQ_left' {K : Type*} [Field K] {w : ℤ → K} {r : ℤ} {n : ℕ}
    (hD : detD w r (n + 1) ≠ 0) {f : Polynomial K} (hf : f.natDegree ≤ n)
    (horth : ∀ k ≤ n, slantedPairingPQ w r f (Polynomial.X ^ k) = 0) : f = 0 := by
  let g : Polynomial K := polyP w r (n + 1) + f
  have hgdeg : g.natDegree ≤ n + 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (polyP_natDegree_le w r (n + 1)) (by omega))
  have hgcoeff : g.coeff (n + 1) = 1 := by
    rw [Polynomial.coeff_add, polyP_coeff_self hD,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), add_zero]
  have hgid : g = polyP w r (n + 1) := eq_polyP_of_orth hD
    (Polynomial.monic_of_natDegree_le_of_coeff_eq_one (n + 1) hgdeg hgcoeff)
    (le_antisymm hgdeg (Polynomial.le_natDegree_of_ne_zero (by rw [hgcoeff]; exact one_ne_zero)))
    fun k hk ↦ by
      rw [show g = polyP w r (n + 1) + f from rfl, slantedPairingPQ_add_left,
        slantedPairingPQ_polyP_X_pow hD (Nat.le_of_lt hk),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk.ne), horth k (Nat.lt_succ_iff.mp hk), add_zero]
  linear_combination hgid

private lemma slantedPairingPQ_sum_left' {R ι : Type*} [CommRing R] (w : ℤ → R) (r : ℤ)
    (s : Finset ι) (f : ι → Polynomial R) (g : Polynomial R) :
    slantedPairingPQ w r (∑ i ∈ s, f i) g = ∑ i ∈ s, slantedPairingPQ w r (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, slantedPairingPQ_add_left, ih]

private lemma slantedPairingPQ_sum_right' {R ι : Type*} [CommRing R] (w : ℤ → R) (r : ℤ)
    (s : Finset ι) (f : Polynomial R) (g : ι → Polynomial R) :
    slantedPairingPQ w r f (∑ i ∈ s, g i) = ∑ i ∈ s, slantedPairingPQ w r f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, slantedPairingPQ_add_right, ih]

private lemma slantedPairingPQ_X_mul_left' {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ)
    (f g : Polynomial R) :
    slantedPairingPQ w r (Polynomial.X * f) g = slantedPairingPQ w (r - 1) f g := by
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

private lemma slantedPairingPQ_X_mul_right' {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ)
    (f g : Polynomial R) :
    slantedPairingPQ w r f (Polynomial.X * g) = slantedPairingPQ w (r + 2) f g := by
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

/-- **Proposition 1** (Eq. (51), `GW2.tex:1101--1108`): direct algebraic
mixed $P$--$Q$ Christoffel--Darboux identity over any field for all `n : ℕ`. -/
theorem reproducingKernel_mixed_identity {K : Type*} [Field K] (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hDr : ∀ j ≤ n + 2, detD w r j ≠ 0)
    (hDp2 : ∀ j ≤ n + 2, detD w (r + 2) j ≠ 0) (z₁ z₂ : K) :
    (z₂ * z₁ ^ 2 - 1) * reproducingKernel w r n z₂ z₁ =
      (normH w (r + 2) n)⁻¹ * (polyP w (r + 2) n).eval z₁ * (polyQ w r (n + 1)).eval z₂ +
        (normH w r n)⁻¹ * z₂ * (polyP w (r + 2) (n + 2)).eval z₁ * (polyQ w r n).eval z₂ +
        (normH w (r + 2) (n + 1))⁻¹ * (polyP w (r + 2) (n + 1)).eval z₁ *
          ((polyQ w r (n + 2)).eval z₂ -
            (z₂ + subLeadQ w r (n + 2) 1 - subLeadQ w (r + 2) (n + 1) 1) *
              (polyQ w r (n + 1)).eval z₂) := by
  let KPoly : Polynomial K := ∑ j ∈ Finset.range (n + 1),
    ((normH w r j)⁻¹ * (polyQ w r j).eval z₂) • polyP w r j
  let L : Polynomial K := (Polynomial.C z₂ * Polynomial.X ^ 2 - 1) * KPoly
  let R : Polynomial K :=
    ((normH w (r + 2) n)⁻¹ * (polyQ w r (n + 1)).eval z₂) • polyP w (r + 2) n +
      ((normH w r n)⁻¹ * z₂ * (polyQ w r n).eval z₂) • polyP w (r + 2) (n + 2) +
      ((normH w (r + 2) (n + 1))⁻¹ * ((polyQ w r (n + 2)).eval z₂ -
        (z₂ + subLeadQ w r (n + 2) 1 - subLeadQ w (r + 2) (n + 1) 1) *
          (polyQ w r (n + 1)).eval z₂)) • polyP w (r + 2) (n + 1)
  have hnorm_r {j : ℕ} (hj : j ≤ n + 1) : normH w r j ≠ 0 := by
    rw [normH_def]; exact div_ne_zero (hDr (j + 1) (by omega)) (hDr j (by omega))
  have hnorm_p2 {j : ℕ} (hj : j ≤ n + 1) : normH w (r + 2) j ≠ 0 := by
    rw [normH_def]; exact div_ne_zero (hDp2 (j + 1) (by omega)) (hDp2 j (by omega))
  have hKdeg : KPoly.natDegree ≤ n :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦
      (Polynomial.natDegree_smul_le _ _).trans
        ((polyP_natDegree_le w r j).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  have hK_coeff_n : KPoly.coeff n = (normH w r n)⁻¹ * (polyQ w r n).eval z₂ := by
    rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_range_succ,
      Finset.sum_eq_zero fun j hj ↦ by
        simp only [Polynomial.lcoeff_apply, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          ((polyP_natDegree_le w r j).trans_lt (Finset.mem_range.mp hj)), mul_zero],
      zero_add, Polynomial.lcoeff_apply, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul,
      polyP_coeff_self (hDr n (by omega)), mul_one]
  have hLdeg : L.natDegree ≤ n + 2 := by
    have h2 : (Polynomial.C z₂ * Polynomial.X ^ 2 - 1 : Polynomial K).natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2)) (by simp))
    exact Polynomial.natDegree_mul_le.trans (by omega)
  have hRdeg : R.natDegree ≤ n + 2 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_smul_le _ _).trans ((polyP_natDegree_le w (r + 2) n).trans
          (by omega)))
        ((Polynomial.natDegree_smul_le _ _).trans (polyP_natDegree_le w (r + 2) (n + 2)))))
      ((Polynomial.natDegree_smul_le _ _).trans ((polyP_natDegree_le w (r + 2) (n + 1)).trans
        (by omega))))
  have hL_coeff : L.coeff (n + 2) = z₂ * (normH w r n)⁻¹ * (polyQ w r n).eval z₂ := by
    have hL_eq : L = Polynomial.C z₂ * (Polynomial.X ^ 2 * KPoly) - KPoly := by
      dsimp only [L]; ring
    rw [hL_eq, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt (hKdeg.trans_lt (by omega : n < n + 2)),
      sub_zero, hK_coeff_n]
    ring
  have hR_coeff : R.coeff (n + 2) = z₂ * (normH w r n)⁻¹ * (polyQ w r n).eval z₂ := by
    simp only [R, Polynomial.coeff_add, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt ((polyP_natDegree_le w (r + 2) n).trans_lt
        (by omega : n < n + 2)),
      Polynomial.coeff_eq_zero_of_natDegree_lt ((polyP_natDegree_le w (r + 2) (n + 1)).trans_lt
        (by omega : n + 1 < n + 2)),
      polyP_coeff_self (hDp2 (n + 2) le_rfl), mul_zero, zero_add, add_zero, mul_one]
    ring
  have hD_deg : (L - R).natDegree ≤ n + 1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
      rw [Polynomial.coeff_sub]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hgt
      · rw [hL_coeff, hR_coeff, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hLdeg.trans_lt hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hRdeg.trans_lt hgt), sub_zero]
  have hK_repro (q : Polynomial K) (hq : q.natDegree ≤ n) :
      slantedPairingPQ w r KPoly q = q.eval z₂ := by
    obtain ⟨c, rfl⟩ := exists_sum_polyQ_eq (fun j hj ↦ hDr j (by omega)) hq
    rw [slantedPairingPQ_sum_right', ← Polynomial.coe_evalRingHom, map_sum,
      Polynomial.coe_evalRingHom]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [slantedPairingPQ_smul_right, slantedPairingPQ_sum_left',
      Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
    have hsum_j : ∑ j ∈ Finset.range (n + 1),
        slantedPairingPQ w r (((normH w r j)⁻¹ * (polyQ w r j).eval z₂) • polyP w r j)
          (polyQ w r (l : ℕ)) = (polyQ w r (l : ℕ)).eval z₂ := by
      have hl : (l : ℕ) ≤ n + 1 := l.isLt.le
      rw [Finset.sum_eq_single (l : ℕ)
        (fun j hj hjl ↦ by
          have hj_le : j ≤ n + 1 := (Finset.mem_range.mp hj).le
          rw [slantedPairingPQ_smul_left, slantedPairingPQ_polyP_polyQ
            (hDr j (by omega)) (hDr l (by omega)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hjl), mul_zero])
        (fun hl' ↦ absurd (Finset.mem_range.mpr l.isLt) hl'),
        slantedPairingPQ_smul_left, slantedPairingPQ_polyP_polyQ
          (hDr l (by omega)) (hDr l (by omega)), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      rw [mul_right_comm, inv_mul_cancel₀ (hnorm_r hl), one_mul]
    rw [hsum_j]
  have hK_orth_gt (m : ℕ) (hm : n + 1 ≤ m) (hmd : detD w r m ≠ 0) :
      slantedPairingPQ w r KPoly (polyQ w r m) = 0 := by
    rw [slantedPairingPQ_sum_left']
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < n + 1 := Finset.mem_range.mp hj
    have hj' : j < m := hj_lt.trans_le hm
    rw [slantedPairingPQ_smul_left, slantedPairingPQ_polyP_polyQ (hDr j (by omega)) hmd,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hj'.ne), mul_zero]
  have hL_pair (g : Polynomial K) :
      slantedPairingPQ w (r + 2) L g =
        z₂ * slantedPairingPQ w r KPoly g - slantedPairingPQ w r KPoly (Polynomial.X * g) := by
    have hL_eq : L = (z₂ • (Polynomial.X * (Polynomial.X * KPoly))) - KPoly := by
      dsimp only [L]; rw [Polynomial.smul_eq_C_mul]; ring
    rw [hL_eq, sub_eq_add_neg, slantedPairingPQ_add_left, slantedPairingPQ_smul_left,
      slantedPairingPQ_X_mul_left', slantedPairingPQ_X_mul_left',
      show r + 2 - 1 - 1 = r by ring, ← neg_one_smul K KPoly, slantedPairingPQ_smul_left,
      ← slantedPairingPQ_X_mul_right' w r KPoly g]; ring
  have hLR_Q (k : ℕ) (hk : k ≤ n + 1) :
      slantedPairingPQ w (r + 2) (L - R) (polyQ w (r + 2) k) = 0 := by
    rw [sub_eq_add_neg, slantedPairingPQ_add_left, ← neg_one_smul K R, slantedPairingPQ_smul_left,
      neg_one_mul, ← sub_eq_add_neg]
    have hX_mul : Polynomial.X * polyQ w (r + 2) k =
        polyQ w r (k + 1) - Polynomial.C (recCoeffBeta w r k) * polyQ w r k := by
      linear_combination -(polyQ_succ_sub_X_mul_shift_two w r k (hDr (k + 1) (by omega))
        (hDr k (by omega)) (hDp2 k (by omega)))
    have hL_step : slantedPairingPQ w (r + 2) L (polyQ w (r + 2) k) =
        z₂ * slantedPairingPQ w r KPoly (polyQ w (r + 2) k) -
          (slantedPairingPQ w r KPoly (polyQ w r (k + 1)) -
            recCoeffBeta w r k * slantedPairingPQ w r KPoly (polyQ w r k)) := by
      rw [hL_pair, hX_mul, sub_eq_add_neg (polyQ w r (k + 1)), slantedPairingPQ_add_right,
        ← neg_one_smul K (Polynomial.C (recCoeffBeta w r k) * polyQ w r k),
        slantedPairingPQ_smul_right, ← Polynomial.smul_eq_C_mul, slantedPairingPQ_smul_right]
      ring
    have hR_pair : slantedPairingPQ w (r + 2) R (polyQ w (r + 2) k) =
        (if n = k then (polyQ w r (n + 1)).eval z₂ else 0) +
          (if n + 1 = k then ((polyQ w r (n + 2)).eval z₂ -
            (z₂ + subLeadQ w r (n + 2) 1 - subLeadQ w (r + 2) (n + 1) 1) *
              (polyQ w r (n + 1)).eval z₂) else 0) := by
      dsimp only [R]
      rw [slantedPairingPQ_add_left, slantedPairingPQ_add_left,
        slantedPairingPQ_smul_left, slantedPairingPQ_smul_left, slantedPairingPQ_smul_left,
        slantedPairingPQ_polyP_polyQ (hDp2 n (by omega)) (hDp2 k (by omega)),
        slantedPairingPQ_polyP_polyQ (hDp2 (n + 2) le_rfl) (hDp2 k (by omega)),
        slantedPairingPQ_polyP_polyQ (hDp2 (n + 1) (by omega)) (hDp2 k (by omega)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : n + 2 ≠ k))]
      simp only [mul_zero, add_zero]
      have hn0 : (normH w (r + 2) n)⁻¹ * (polyQ w r (n + 1)).eval z₂ *
          (if n = k then normH w (r + 2) k else 0) =
          if n = k then (polyQ w r (n + 1)).eval z₂ else 0 := by
        split_ifs with hnk
        · subst hnk; field_simp [hnorm_p2 (by omega)]
        · ring
      have hn1 : (normH w (r + 2) (n + 1))⁻¹ * ((polyQ w r (n + 2)).eval z₂ -
            (z₂ + subLeadQ w r (n + 2) 1 - subLeadQ w (r + 2) (n + 1) 1) *
              (polyQ w r (n + 1)).eval z₂) *
          (if n + 1 = k then normH w (r + 2) k else 0) =
          if n + 1 = k then ((polyQ w r (n + 2)).eval z₂ -
            (z₂ + subLeadQ w r (n + 2) 1 - subLeadQ w (r + 2) (n + 1) 1) *
              (polyQ w r (n + 1)).eval z₂) else 0 := by
        split_ifs with hnk
        · subst hnk; field_simp [hnorm_p2 le_rfl]
        · ring
      rw [hn0, hn1]
    rw [hL_step, hR_pair]
    have hshift := congrArg (Polynomial.eval z₂)
      (polyQ_succ_sub_X_mul_shift_two w r k (hDr (k + 1) (by omega))
        (hDr k (by omega)) (hDp2 k (by omega)))
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C] at hshift
    rcases lt_trichotomy k n with hlt | rfl | hgt
    · rw [hK_repro _ ((polyQ_natDegree_le w (r + 2) k).trans (by omega)),
        hK_repro _ ((polyQ_natDegree_le w r (k + 1)).trans (by omega)),
        hK_repro _ ((polyQ_natDegree_le w r k).trans (by omega)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.ne'),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : n + 1 ≠ k))]
      linear_combination -hshift
    · rw [hK_repro _ (polyQ_natDegree_le w (r + 2) k),
        hK_orth_gt (k + 1) le_rfl (hDr (k + 1) (by omega)),
        hK_repro _ (polyQ_natDegree_le w r k),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : k + 1 ≠ k))]
      linear_combination -hshift
    · have hk1 : k = n + 1 := by omega
      subst hk1
      have hdiff_deg : (polyQ w (r + 2) (n + 1) - polyQ w r (n + 1)).natDegree ≤ n :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
          rw [Polynomial.coeff_sub]
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hmgt
          · rw [polyQ_coeff_self (hDp2 (n + 1) (by omega)),
              polyQ_coeff_self (hDr (n + 1) (by omega)), sub_self]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((polyQ_natDegree_le w (r + 2)
                (n + 1)).trans_lt hmgt),
              Polynomial.coeff_eq_zero_of_natDegree_lt ((polyQ_natDegree_le w r (n + 1)).trans_lt
                hmgt), sub_zero]
      have hKp2 : slantedPairingPQ w r KPoly (polyQ w (r + 2) (n + 1)) =
          (polyQ w (r + 2) (n + 1)).eval z₂ - (polyQ w r (n + 1)).eval z₂ := by
        have hdecomp : polyQ w (r + 2) (n + 1) =
            (polyQ w (r + 2) (n + 1) - polyQ w r (n + 1)) + polyQ w r (n + 1) := by ring
        conv_lhs => rw [hdecomp]
        have h1 : slantedPairingPQ w r KPoly (polyQ w (r + 2) (n + 1) - polyQ w r (n + 1)) =
            (polyQ w (r + 2) (n + 1)).eval z₂ - (polyQ w r (n + 1)).eval z₂ := by
          simpa using hK_repro _ hdiff_deg
        rw [slantedPairingPQ_add_right, h1, hK_orth_gt (n + 1) le_rfl (hDr (n + 1) (by omega)),
          add_zero]
      have hsub := subLeadQ_succ_sub_shift_two w r (n + 1)
        (hDr (n + 2) le_rfl) (hDr (n + 1) (by omega)) (hDp2 (n + 1) (by omega))
      rw [← recCoeffBeta_def] at hsub
      rw [hKp2, hK_orth_gt (n + 2) (by omega) (hDr (n + 2) le_rfl),
        hK_orth_gt (n + 1) le_rfl (hDr (n + 1) (by omega)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : n ≠ n + 1)),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      linear_combination -hshift + (polyQ w r (n + 1)).eval z₂ * hsub
  have hzero : L - R = 0 := eq_zero_of_slantedPairingPQ_left' (hDp2 (n + 2) le_rfl) hD_deg
    fun m hm ↦ by
      obtain ⟨c, hcm⟩ := exists_sum_polyQ_eq (fun j hj ↦ hDp2 j (by omega))
        ((Polynomial.natDegree_X_pow_le m).trans hm)
      rw [hcm, slantedPairingPQ_sum_right']
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [slantedPairingPQ_smul_right, hLR_Q j (Nat.lt_succ_iff.mp j.isLt), mul_zero]
  have heval := congrArg (Polynomial.eval z₁) (sub_eq_zero.mp hzero)
  have hLe : L.eval z₁ = (z₂ * z₁ ^ 2 - 1) * reproducingKernel w r n z₂ z₁ := by
    dsimp only [L, KPoly]
    rw [reproducingKernel_def, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      ← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  have hRe : R.eval z₁ =
      (normH w (r + 2) n)⁻¹ * (polyP w (r + 2) n).eval z₁ * (polyQ w r (n + 1)).eval z₂ +
        (normH w r n)⁻¹ * z₂ * (polyP w (r + 2) (n + 2)).eval z₁ * (polyQ w r n).eval z₂ +
        (normH w (r + 2) (n + 1))⁻¹ * (polyP w (r + 2) (n + 1)).eval z₁ *
          ((polyQ w r (n + 2)).eval z₂ -
            (z₂ + subLeadQ w r (n + 2) 1 - subLeadQ w (r + 2) (n + 1) 1) *
              (polyQ w r (n + 1)).eval z₂) := by
    dsimp only [R]
    simp only [Polynomial.eval_add, Polynomial.smul_eq_C_mul, Polynomial.eval_mul,
      Polynomial.eval_C]
    ring
  rw [← hLe, ← hRe, heval]

/-- **Theorem 7 (Eq. (49))** (`GW2.tex:1083--1096`, `2044--2054`): $3\times 3$ determinantal
Christoffel--Darboux formula for `reproducingKernel` (valid for all `n : ℕ`), deduced from
`reproducingKernel_mixed_identity`, `polyQ_sq_eq_polyP_pair`, and `polyP_shift_two_gap_pair`. -/
theorem reproducingKernel_det_polyP {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) (r : ℤ) (n : ℕ)
    (hDr : ∀ j ≤ n + 2, detD (circleMoment w) r j ≠ 0)
    (hDp2 : ∀ j ≤ n + 2, detD (circleMoment w) (r + 2) j ≠ 0)
    {z₁ z₂ : ℂ} (hz2 : z₂ ≠ 0) (hden : z₁ ^ 2 - z₂ ^ (-2 : ℤ) ≠ 0) :
    reproducingKernel (circleMoment w) r n (z₂ ^ 2) z₁ =
      (2 : ℂ)⁻¹ * (detD (circleMoment w) (r + 2) n / detD (circleMoment w) r (n + 1)) *
        (z₂ ^ (2 * n + 1) / (z₁ ^ 2 - z₂ ^ (-2 : ℤ))) *
        (Matrix.of fun i j : Fin 3 ↦
          let x : ℂ := match i with | 0 => -z₂⁻¹ | 1 => z₂⁻¹ | 2 => z₁
          (polyP (circleMoment w) (r + 2) (n + j)).eval x).det := by
  let P : ℕ → Polynomial ℂ := polyP (circleMoment w) (r + 2)
  have hQ0 := polyQ_sq_eq_polyP_pair w (r := r) (n := n) (hDr n (by omega))
    (fun j hj ↦ hDp2 j (by omega)) hz2
  have hQ1 := polyQ_sq_eq_polyP_pair w (r := r) (n := n + 1) (hDr (n + 1) (by omega)) hDp2 hz2
  have hgap := polyP_shift_two_gap_pair hw r (show 1 ≤ n + 1 by omega) hDr hDp2 hz2
  simp only [Nat.add_sub_cancel] at hgap
  have hmix := reproducingKernel_mixed_identity (circleMoment w) r n hDr hDp2 z₁ (z₂ ^ 2)
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j : Fin 3 ↦
    let x : ℂ := match i with | 0 => -z₂⁻¹ | 1 => z₂⁻¹ | 2 => z₁
    (P (n + j)).eval x
  have hM_det : M.det =
      (P n).eval z₁ * ((P (n + 2)).eval z₂⁻¹ * (P (n + 1)).eval (-z₂⁻¹) -
        (P (n + 2)).eval (-z₂⁻¹) * (P (n + 1)).eval z₂⁻¹) +
      (P (n + 2)).eval z₁ * ((P (n + 1)).eval z₂⁻¹ * (P n).eval (-z₂⁻¹) -
        (P (n + 1)).eval (-z₂⁻¹) * (P n).eval z₂⁻¹) -
      (P (n + 1)).eval z₁ * ((P (n + 2)).eval z₂⁻¹ * (P n).eval (-z₂⁻¹) -
        (P (n + 2)).eval (-z₂⁻¹) * (P n).eval z₂⁻¹) := by
    rw [Matrix.det_fin_three]
    simp only [M, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero]
    ring
  dsimp only [P] at hM_det
  have hden2 : z₂ ^ 2 * z₁ ^ 2 - 1 ≠ 0 := by
    have hpow : z₂ ^ 2 * (z₁ ^ 2 - z₂ ^ (-2 : ℤ)) = z₂ ^ 2 * z₁ ^ 2 - 1 := by
      rw [mul_sub, ← zpow_natCast z₂ 2, ← zpow_add₀ hz2]; simp
    rw [← hpow]
    exact mul_ne_zero (pow_ne_zero 2 hz2) hden
  have hDr0 : detD (circleMoment w) r n ≠ 0 := hDr n (by omega)
  have hDr1 : detD (circleMoment w) r (n + 1) ≠ 0 := hDr (n + 1) (by omega)
  have hDp0 : detD (circleMoment w) (r + 2) n ≠ 0 := hDp2 n (by omega)
  have hDp1 : detD (circleMoment w) (r + 2) (n + 1) ≠ 0 := hDp2 (n + 1) (by omega)
  have hDp2_ne : detD (circleMoment w) (r + 2) (n + 2) ≠ 0 := hDp2 (n + 2) le_rfl
  have hhr0 : normH (circleMoment w) r n ≠ 0 := by
    rw [normH_def]; exact div_ne_zero hDr1 hDr0
  have hhp0 : normH (circleMoment w) (r + 2) n ≠ 0 := by
    rw [normH_def]; exact div_ne_zero hDp1 hDp0
  have hhp1 : normH (circleMoment w) (r + 2) (n + 1) ≠ 0 := by
    rw [normH_def]; exact div_ne_zero hDp2_ne hDp1
  have hzpow : z₂ ^ (2 * n + 1) = z₂ ^ (2 * (n : ℤ) + 1) := by norm_cast
  have hzpow2 : z₂ ^ (2 * (n + 1) + 1) = z₂ ^ (2 * (n : ℤ) + 1) * z₂ ^ 2 := by
    have he : ((2 * (n + 1) + 1 : ℕ) : ℤ) = (2 * (n : ℤ) + 1) + 2 := by push_cast; ring
    rw [← zpow_natCast z₂ (2 * (n + 1) + 1), he, zpow_add₀ hz2, zpow_two]; ring
  have hzpow_neg : z₂ ^ (-2 * ((n + 1 : ℕ) : ℤ) - 1) =
      (z₂ ^ (2 * (n : ℤ) + 1) * z₂ ^ 2)⁻¹ := by
    have he : -2 * ((n + 1 : ℕ) : ℤ) - 1 = -((2 * (n : ℤ) + 1) + 2) := by push_cast; ring
    rw [he, _root_.zpow_neg, zpow_add₀ hz2, zpow_two]; ring
  have hz2_pow : z₂ ^ (2 * (n : ℤ) + 1) ≠ 0 := zpow_ne_zero _ hz2
  have hbracket : (polyQ (circleMoment w) r (n + 2)).eval (z₂ ^ 2) -
      (z₂ ^ 2 + subLeadQ (circleMoment w) r (n + 2) 1 -
        subLeadQ (circleMoment w) (r + 2) (n + 1) 1) *
        (polyQ (circleMoment w) r (n + 1)).eval (z₂ ^ 2) =
      -(normH (circleMoment w) (r + 2) (n + 1) * detD (circleMoment w) (r + 2) (n + 1) /
        (normH (circleMoment w) (r + 2) n * detD (circleMoment w) r (n + 1))) *
        (z₂ ^ (2 * (n + 1) + 1) / 2) *
        ((P (n + 2)).eval z₂⁻¹ * (P n).eval (-z₂⁻¹) -
          (P (n + 2)).eval (-z₂⁻¹) * (P n).eval z₂⁻¹) := by
    dsimp only [P]
    rw [hzpow_neg] at hgap
    rw [hzpow2, hgap]
    field_simp [hz2, hz2_pow, hDr1, hDp1, hhp0, hhp1]
    ring
  dsimp only [P] at hbracket
  rw [hbracket, hQ0, hQ1] at hmix
  have hker : reproducingKernel (circleMoment w) r n (z₂ ^ 2) z₁ =
      ((normH (circleMoment w) (r + 2) n)⁻¹ * (P n).eval z₁ *
          (detD (circleMoment w) (r + 2) (n + 1) / detD (circleMoment w) r (n + 1) *
            (z₂ ^ (2 * (n + 1) + 1) / 2) *
            ((P (n + 2)).eval z₂⁻¹ * (P (n + 1)).eval (-z₂⁻¹) -
              (P (n + 2)).eval (-z₂⁻¹) * (P (n + 1)).eval z₂⁻¹)) +
        (normH (circleMoment w) r n)⁻¹ * z₂ ^ 2 * (P (n + 2)).eval z₁ *
          (detD (circleMoment w) (r + 2) n / detD (circleMoment w) r n *
            (z₂ ^ (2 * n + 1) / 2) *
            ((P (n + 1)).eval z₂⁻¹ * (P n).eval (-z₂⁻¹) -
              (P (n + 1)).eval (-z₂⁻¹) * (P n).eval z₂⁻¹)) +
        (normH (circleMoment w) (r + 2) (n + 1))⁻¹ * (P (n + 1)).eval z₁ *
          (-(normH (circleMoment w) (r + 2) (n + 1) * detD (circleMoment w) (r + 2) (n + 1) /
            (normH (circleMoment w) (r + 2) n * detD (circleMoment w) r (n + 1))) *
            (z₂ ^ (2 * (n + 1) + 1) / 2) *
            ((P (n + 2)).eval z₂⁻¹ * (P n).eval (-z₂⁻¹) -
              (P (n + 2)).eval (-z₂⁻¹) * (P n).eval z₂⁻¹))) / (z₂ ^ 2 * z₁ ^ 2 - 1) :=
    eq_div_of_mul_eq hden2 (by rw [mul_comm]; simpa only [P] using hmix)
  dsimp only [P] at hker
  rw [show ((Matrix.of fun i j : Fin 3 ↦
      let x : ℂ := match i with | 0 => -z₂⁻¹ | 1 => z₂⁻¹ | 2 => z₁
      (polyP (circleMoment w) (r + 2) (n + j)).eval x).det) = M.det from rfl, hM_det, hker]
  simp only [normH_def] at hhr0 hhp0 hhp1 ⊢
  rw [hzpow, hzpow2]
  have hdiv : z₁ ^ 2 - z₂ ^ (-2 : ℤ) = (z₂ ^ 2 * z₁ ^ 2 - 1) / z₂ ^ 2 := by
    field_simp [hz2]
  rw [hdiv]
  field_simp [hz2, hden2, hDr0, hDr1, hDp0, hDp1, hDp2_ne, hhr0, hhp0, hhp1, hz2_pow]
  ring

end ChristoffelDarbouxIdentities

end Papers.arxiv_2607_00231
