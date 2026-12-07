module

/- Source paper attribution (adapted work):
   Adapted from: Yufei Bai, "The irrationality measure of arctan(1/2) is at most 8.585166",
   arXiv:2608.19782 (v1), https://arxiv.org/abs/2608.19782v1. Copyright (c) 2026 Yufei Bai,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original author is implied.
-/

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Papers.arxiv_2608_19782.PartialFractions
public import Papers.arxiv_2608_19782.PrimeFactorSet

/-!
# Shifted Taylor Expansion at $-1 - 4i$, $2$-Adic Bounds, and Segment Integration

This module formalizes the Taylor expansion of the polynomial quotient $P_n(x) \in \mathbb{Z}[x]$
around the Gaussian-integer root $x = -1 - 4i$ of the numerator polynomial,
$$P_n(x) = \sum_{k=0}^{4n-2} B_k(n) (x + 1 + 4i)^k, \qquad B_k(n) \in \mathbb{Z}[i],$$
the partial-fraction Taylor formula expressing $B_k(n)$ in terms of $A_j(n)$ for $k < 2n$,
the $2$-adic Gaussian-integer divisibility bound $2^{-(3n-3)+2k} B_k(n) \in \mathbb{Z}[i]$,
and the vertical segment integration identity yielding
$2^{-3n} \mathrm{lcm}(1, 2, \dots, 4n) \cdot i \int_{-1-4i}^{-1+4i} P_n(x)\,dx \in \mathbb{Z}[i]$
from lines 280--329 of Yufei Bai, *The irrationality measure of $\arctan(1/2)$ is at most
$8.585166$* (`arXiv:2608.19782v1`).

## Main declarations

- `Papers.arxiv_2608_19782.shiftBase`, `Papers.arxiv_2608_19782.shiftedCoeffB`: Gaussian-integer
  expansion center $-1 - 4i$ and Taylor coefficients $B_k(n) \in \mathbb{Z}[i]$ of $P_n(x)$ around
  $-1 - 4i$ (`quotPoly_map_gaussianInt_eq_sum_shiftedCoeffB`, `quotPoly_eval_eq_sum_shiftedCoeffB`).
- `Papers.arxiv_2608_19782.shiftedCoeffB_eq_neg_sum_eval`,
  `Papers.arxiv_2608_19782.shiftedCoeffB_eq_neg_sum`: partial-fraction Taylor representations of
  $B_k(n)$ for $k < 2n$.
- `Papers.arxiv_2608_19782.two_pow_dvd_shiftedCoeffB`,
  `Papers.arxiv_2608_19782.exists_gaussianInt_two_zpow_mul_factors_mul_shiftedCoeffB`,
  `Papers.arxiv_2608_19782.exists_gaussianInt_two_zpow_mul_shiftedCoeffB`: $2$-adic
  Gaussian-integer divisibility of $B_k(n)$.
- `Papers.arxiv_2608_19782.segmentIntegral_shifted_pow`,
  `Papers.arxiv_2608_19782.mul_I_segmentIntegral_quotPoly_eq`,
  `Papers.arxiv_2608_19782.exists_gaussianInt_lcmFourN_mul_quotPoly_integral`: termwise vertical
  segment integration of $P_n(x)$ and Gaussian-integer integrality after scaling by
  $2^{-3n} \mathrm{lcm}(1, \dots, 4n)$.
- `Papers.arxiv_2608_19782.quotPoly_one`, `Papers.arxiv_2608_19782.shiftedCoeffB_one_zero`,
  `Papers.arxiv_2608_19782.shiftedCoeffB_one_one`,
  `Papers.arxiv_2608_19782.shiftedCoeffB_one_two`,
  `Papers.arxiv_2608_19782.eight_dvd_shiftedCoeffB_two_zero`: explicit evaluations at $n = 1$ and
  non-trivial $2^3$-divisibility check at $n = 2, k = 0$.

## Source correspondence

`main.tex` (`arXiv:2608.19782v1`):
- Shifted polynomial representation, lines 280--283, Eq. (22): `shiftBase`, `shiftedCoeffB`,
  `shiftedCoeffB_eq_zero_of_gt`, `quotPoly_map_gaussianInt_eq_sum_shiftedCoeffB`,
  `quotPoly_eval_eq_sum_shiftedCoeffB`.
- Partial-fraction Taylor formula at $x = -1 - 4i$, lines 292--303, Eqs. (24)--(26):
  `shiftedCoeffB_eq_neg_sum_eval`, `shiftedCoeffB_eq_neg_sum`.
- Lemma 4 $2$-adic Gaussian-integer bounds, lines 284--316, Eq. (23) & Eqs. (27)--(28):
  `two_pow_dvd_shiftedCoeffB`, `exists_gaussianInt_two_zpow_mul_factors_mul_shiftedCoeffB`,
  `exists_gaussianInt_two_zpow_mul_shiftedCoeffB`.
- Vertical segment integral of $P_n(x)$ and Lemma 5 first inclusion, lines 322--329, Eq. (29):
  `segmentIntegral_shifted_pow`, `mul_I_segmentIntegral_quotPoly_eq`,
  `exists_gaussianInt_lcmFourN_mul_quotPoly_integral`.

## Formalization Notes

- Index-range guard (`main.tex`, lines 282 and 286): at $n = 0$, the range $0 \le k \le 4n - 2$
  is empty (whereas `4 * 0 - 2 = 0` under truncated natural-number subtraction). Accordingly,
  `exists_gaussianInt_two_zpow_mul_shiftedCoeffB` explicitly assumes `1 ≤ n`, while at $n = 0$
  every coefficient vanishes (`shiftedCoeffB_zero_left`).
-/

public section

namespace Papers.arxiv_2608_19782

open Complex MeasureTheory Polynomial

/-! ### Shifted Taylor expansion of $P_n$ around $-1 - 4i$ -/

/-- The Gaussian-integer root $-1 - 4i$ around which the polynomial quotient $P_n$ is expanded. -/
@[expose]
def shiftBase : GaussianInt := ⟨-1, -4⟩

/-- Explicit coordinate formula for `shiftBase`. -/
theorem shiftBase_def : shiftBase = ⟨-1, -4⟩ := rfl

@[simp, grind =] theorem shiftBase_re : shiftBase.re = -1 := rfl
@[simp, grind =] theorem shiftBase_im : shiftBase.im = -4 := rfl

@[simp, grind =]
theorem toComplex_shiftBase : (shiftBase : ℂ) = -1 - 4 * Complex.I := by
  rw [shiftBase_def, GaussianInt.toComplex_def']; push_cast; ring

/-- The $k$-th Taylor coefficient $B_k(n) \in \mathbb{Z}[i]$ of $P_n(X)$ around $-1 - 4i$. -/
@[expose]
noncomputable def shiftedCoeffB (n k : ℕ) : GaussianInt :=
  (((quotPoly n).map (Int.castRingHom GaussianInt)).comp
    (Polynomial.X + Polynomial.C shiftBase)).coeff k

/-- Explicit polynomial-composition formula for `shiftedCoeffB`. -/
theorem shiftedCoeffB_def (n k : ℕ) :
    shiftedCoeffB n k =
      (((quotPoly n).map (Int.castRingHom GaussianInt)).comp
        (Polynomial.X + Polynomial.C shiftBase)).coeff k :=
  rfl

@[simp, grind =]
theorem shiftedCoeffB_zero_left (k : ℕ) : shiftedCoeffB 0 k = 0 := by
  rw [shiftedCoeffB_def, quotPoly_zero]; simp

/-- For every $k > 4n - 2$, the shifted Taylor coefficient $B_k(n)$ vanishes. -/
theorem shiftedCoeffB_eq_zero_of_gt {n k : ℕ} (hk : 4 * n - 2 < k) :
    shiftedCoeffB n k = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact shiftedCoeffB_zero_left k
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    rw [shiftedCoeffB_def]
    refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hk)
    calc (((quotPoly n).map (Int.castRingHom GaussianInt)).comp (X + C shiftBase)).natDegree
        ≤ ((quotPoly n).map (Int.castRingHom GaussianInt)).natDegree *
            (X + C shiftBase).natDegree := natDegree_comp_le
      _ ≤ (quotPoly n).natDegree * 1 := Nat.mul_le_mul natDegree_map_le (by compute_degree!)
      _ = 4 * n - 2 := by rw [mul_one, natDegree_quotPoly hn]

/-- Coercion of `shiftedCoeffB n k` to `ℂ` as the $k$-th shifted polynomial coefficient over `ℂ`. -/
theorem toComplex_shiftedCoeffB (n k : ℕ) :
    (shiftedCoeffB n k : ℂ) =
      (((quotPoly n).map (Int.castRingHom ℂ)).comp
        (Polynomial.X + Polynomial.C (-1 - 4 * Complex.I))).coeff k := by
  have hhom : GaussianInt.toComplex.comp (Int.castRingHom GaussianInt) = Int.castRingHom ℂ := by
    ext m; simp
  have hmap : (((quotPoly n).map (Int.castRingHom GaussianInt)).comp
        (X + C shiftBase)).map GaussianInt.toComplex =
      ((quotPoly n).map (Int.castRingHom ℂ)).comp (X + C (-1 - 4 * Complex.I)) := by
    rw [Polynomial.map_comp, Polynomial.map_map, hhom, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_C]
    simp only [← toComplex_shiftBase]
  rw [shiftedCoeffB_def, ← hmap, coeff_map]

/-- Polynomial expansion $P_n(X) = \sum_{k=0}^{4n-2} B_k(n) (X + 1 + 4i)^k$ in
$\mathbb{Z}[i][X]$. -/
theorem quotPoly_map_gaussianInt_eq_sum_shiftedCoeffB (n : ℕ) :
    (quotPoly n).map (Int.castRingHom GaussianInt) =
      ∑ k ∈ Finset.range (4 * n - 1),
        Polynomial.C (shiftedCoeffB n k) * (Polynomial.X - Polynomial.C shiftBase) ^ k := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [quotPoly_zero]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    set Pg : GaussianInt[X] := (quotPoly n).map (Int.castRingHom GaussianInt)
    set Qs : GaussianInt[X] := Pg.comp (X + C shiftBase)
    have hdeg : Qs.natDegree < 4 * n - 1 := by
      have hle : Qs.natDegree ≤ 4 * n - 2 := by
        calc Qs.natDegree
            ≤ Pg.natDegree * (X + C shiftBase).natDegree := natDegree_comp_le
          _ ≤ (quotPoly n).natDegree * 1 := Nat.mul_le_mul natDegree_map_le (by compute_degree!)
          _ = 4 * n - 2 := by rw [mul_one, natDegree_quotPoly hn]
      omega
    have hQs_sum : Qs = ∑ k ∈ Finset.range (4 * n - 1), C (shiftedCoeffB n k) * X ^ k :=
      (as_sum_range' Qs (4 * n - 1) hdeg).trans
        (Finset.sum_congr rfl fun k _ ↦ by rw [C_mul_X_pow_eq_monomial, shiftedCoeffB_def])
    have hcancel : Qs.comp (X - C shiftBase) = Pg := by
      rw [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
    rw [← hcancel, hQs_sum, sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [mul_comp, C_comp, pow_comp, X_comp]

/-- Pointwise Taylor expansion $P_n(z) = \sum_{k=0}^{4n-2} B_k(n) (z + 1 + 4i)^k$ on $\mathbb{C}$.
For $n = 0$, both sides vanish. -/
theorem quotPoly_eval_eq_sum_shiftedCoeffB (n : ℕ) (z : ℂ) :
    Polynomial.eval₂ (Int.castRingHom ℂ) z (quotPoly n) =
      ∑ k ∈ Finset.range (4 * n - 1),
        (shiftedCoeffB n k : ℂ) * (z + 1 + 4 * Complex.I) ^ k := by
  have hhom : Int.castRingHom ℂ = GaussianInt.toComplex.comp (Int.castRingHom GaussianInt) := by
    ext m; simp
  rw [hhom, ← eval₂_map, quotPoly_map_gaussianInt_eq_sum_shiftedCoeffB n,
    ← coe_eval₂RingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coe_eval₂RingHom]
  simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_sub, eval₂_X]
  change (shiftedCoeffB n k : ℂ) * (z - (shiftBase : ℂ)) ^ k = _
  rw [toComplex_shiftBase]; ring

/-! ### Truncated binomial series and partial-fraction formula for $B_k(n)$ -/

private noncomputable def truncInvSub (c : ℂ) (r M : ℕ) : ℂ[X] :=
  ∑ m ∈ Finset.range (M + 1), C (((r + m).choose m : ℂ) / c ^ (r + 1 + m)) * X ^ m

private lemma coeff_truncInvSub_of_le {c : ℂ} {r M m : ℕ} (hm : m ≤ M) :
    (truncInvSub c r M).coeff m = ((r + m).choose m : ℂ) / c ^ (r + 1 + m) := by
  unfold truncInvSub
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  have hmem : m ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_ite_eq (Finset.range (M + 1)) m]
  simp [hmem]

private lemma coeff_C_sub_X_mul_zero (c : ℂ) (P : ℂ[X]) :
    ((C c - X) * P).coeff 0 = c * P.coeff 0 := by
  have hX0 : (X * P).coeff 0 = 0 := by rw [mul_comm, coeff_mul_X_zero]
  rw [sub_mul, coeff_sub, coeff_C_mul, hX0, sub_zero]

private lemma coeff_C_sub_X_mul_succ (c : ℂ) (P : ℂ[X]) (k : ℕ) :
    ((C c - X) * P).coeff (k + 1) = c * P.coeff (k + 1) - P.coeff k := by
  have hXk : (X * P).coeff (k + 1) = P.coeff k := by rw [mul_comm, coeff_mul_X]
  rw [sub_mul, coeff_sub, coeff_C_mul, hXk]

private lemma X_pow_dvd_truncInvSub_step {c : ℂ} (hc : c ≠ 0) (r M : ℕ) :
    X ^ (M + 1) ∣ truncInvSub c r M - (C c - X) * truncInvSub c (r + 1) M := by
  rw [X_pow_dvd_iff]
  intro k hk
  rw [coeff_sub]
  rcases k with _ | k
  · rw [coeff_C_sub_X_mul_zero, coeff_truncInvSub_of_le (Nat.zero_le M),
      coeff_truncInvSub_of_le (Nat.zero_le M)]
    simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one]
    have hne : c ^ (r + 1) ≠ 0 := pow_ne_zero _ hc
    rw [pow_succ' c (r + 1)]
    field_simp [hc, hne]; ring
  · rw [coeff_C_sub_X_mul_succ, coeff_truncInvSub_of_le (by omega),
      coeff_truncInvSub_of_le (by omega), coeff_truncInvSub_of_le (by omega)]
    have hpas : (r + 1 + (k + 1)).choose (k + 1) =
        (r + 1 + k).choose k + (r + (k + 1)).choose (k + 1) := by
      rw [show r + 1 + (k + 1) = (r + k + 1) + 1 by omega, show r + 1 + k = r + k + 1 by omega,
        show r + (k + 1) = r + k + 1 by omega, Nat.choose_succ_succ]
    rw [hpas, show r + 1 + 1 + (k + 1) = (r + 1 + (k + 1)) + 1 by omega, pow_succ,
      show r + 1 + 1 + k = r + 1 + (k + 1) by omega]
    have hne : c ^ (r + 1 + (k + 1)) ≠ 0 := pow_ne_zero _ hc
    push_cast; field_simp [hc, hne]; ring

private lemma X_pow_dvd_one_sub_mul_truncInvSub {c : ℂ} (hc : c ≠ 0) (r M : ℕ) :
    X ^ (M + 1) ∣ 1 - (C c - X) ^ (r + 1) * truncInvSub c r M := by
  induction r with
  | zero =>
    rw [pow_one, X_pow_dvd_iff]
    intro k hk
    rw [coeff_sub]
    rcases k with _ | k
    · rw [coeff_C_sub_X_mul_zero, coeff_truncInvSub_of_le (Nat.zero_le M)]
      simp [hc]
    · rw [coeff_C_sub_X_mul_succ, coeff_truncInvSub_of_le (by omega),
        coeff_truncInvSub_of_le (by omega)]
      simp only [coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add,
        Nat.choose_self, Nat.cast_one]
      have hne : c ^ (1 + k) ≠ 0 := pow_ne_zero _ hc
      rw [show 1 + (k + 1) = (1 + k) + 1 by omega, pow_succ' c (1 + k)]
      field_simp [hc, hne]; ring
  | succ r ih =>
    rw [show 1 - (C c - X) ^ (r + 2) * truncInvSub c (r + 1) M =
      (1 - (C c - X) ^ (r + 1) * truncInvSub c r M) +
        (C c - X) ^ (r + 1) * (truncInvSub c r M - (C c - X) * truncInvSub c (r + 1) M) by ring]
    exact dvd_add ih (dvd_mul_of_dvd_right (X_pow_dvd_truncInvSub_step hc r M) _)

private noncomputable def truncInvAdd (c : ℂ) (r M : ℕ) : ℂ[X] :=
  (truncInvSub c r M).comp (-X)

private lemma coeff_truncInvAdd_of_le {c : ℂ} {r M m : ℕ} (hm : m ≤ M) :
    (truncInvAdd c r M).coeff m = (-1 : ℂ) ^ m * (((r + m).choose m : ℂ) / c ^ (r + 1 + m)) := by
  unfold truncInvAdd truncInvSub
  rw [sum_comp, finsetSum_coeff]
  simp only [mul_comp, C_comp, pow_comp, X_comp]
  have hnegX : ∀ i : ℕ, (-X : ℂ[X]) ^ i = C ((-1 : ℂ) ^ i) * X ^ i := fun i ↦ by
    rw [neg_eq_neg_one_mul, mul_pow, show (-1 : ℂ[X]) = C (-1 : ℂ) by simp, ← C_pow]
  simp_rw [hnegX, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  have hmem : m ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_ite_eq (Finset.range (M + 1)) m]
  simp [hmem, mul_comm]

private lemma X_pow_dvd_one_sub_mul_truncInvAdd {c : ℂ} (hc : c ≠ 0) (r M : ℕ) :
    X ^ (M + 1) ∣ 1 - (C c + X) ^ (r + 1) * truncInvAdd c r M := by
  obtain ⟨Q, hQ⟩ := X_pow_dvd_one_sub_mul_truncInvSub hc r M
  have hcomp := congrArg (fun p : ℂ[X] ↦ p.comp (-X)) hQ
  have hsub : (C c - X).comp (-X) = C c + X := by
    rw [sub_comp, C_comp, X_comp, sub_neg_eq_add]
  have hneg_pow : (-X : ℂ[X]) ^ (M + 1) = X ^ (M + 1) * C ((-1 : ℂ) ^ (M + 1)) := by
    rw [neg_eq_neg_one_mul, mul_pow, show (-1 : ℂ[X]) = C (-1 : ℂ) by simp, ← C_pow, mul_comm]
  rw [sub_comp, one_comp, mul_comp, pow_comp, hsub, mul_comp, pow_comp, X_comp, hneg_pow] at hcomp
  refine ⟨C ((-1 : ℂ) ^ (M + 1)) * Q.comp (-X), ?_⟩
  rw [truncInvAdd, hcomp]; ring

private lemma coeff_eq_of_X_pow_dvd_sub_complex {M k : ℕ} {A B : ℂ[X]}
    (hdvd : X ^ (M + 1) ∣ A - B) (hk : k ≤ M) : A.coeff k = B.coeff k :=
  sub_eq_zero.mp (coeff_sub A B k ▸ X_pow_dvd_iff.mp hdvd k (by omega))

private lemma coeff_mul_of_X_pow_dvd_one_sub_complex {M : ℕ} (P : ℂ[X]) {G : ℂ[X]}
    (hG : X ^ (M + 1) ∣ 1 - G) : (P * G).coeff M = P.coeff M := by
  have hd : X ^ (M + 1) ∣ P - P * G := by
    rw [show P - P * G = P * (1 - G) by ring]
    exact dvd_mul_of_dvd_right hG P
  exact (coeff_eq_of_X_pow_dvd_sub_complex hd le_rfl).symm

private lemma X_pow_dvd_pow_mul_inv_sub {M u v : ℕ} {P I₁ I₂ : ℂ[X]}
    (h1 : X ^ (M + 1) ∣ 1 - P ^ (u + v) * I₁) (h2 : X ^ (M + 1) ∣ 1 - P ^ v * I₂) :
    X ^ (M + 1) ∣ P ^ u * I₁ - I₂ := by
  have hmul : X ^ (M + 1) ∣ P ^ v * (P ^ u * I₁ - I₂) := by
    rw [show P ^ v * (P ^ u * I₁ - I₂) = (1 - P ^ v * I₂) - (1 - P ^ (u + v) * I₁) by
      rw [pow_add]; ring]
    exact dvd_sub h2 h1
  rw [show P ^ u * I₁ - I₂ = (P ^ u * I₁ - I₂) * (1 - P ^ v * I₂) +
      (P ^ v * (P ^ u * I₁ - I₂)) * I₂ by ring]
  exact dvd_add (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_left hmul _)

private lemma X_pow_dvd_shifted_numPoly (n : ℕ) :
    X ^ (2 * n) ∣
      ((numPoly n).map (Int.castRingHom ℂ)).comp (X + C (-1 - 4 * Complex.I)) := by
  have hmap := congrArg (fun p : ℂ[X] ↦ p.comp (X + C (-1 - 4 * Complex.I)))
    (map_numPoly_complex n)
  have hfac : (X + 1 + 4 * C Complex.I).comp (X + C (-1 - 4 * Complex.I)) = X := by
    change (X + C 1 + C 4 * C Complex.I).comp (X + C (-1 - 4 * Complex.I)) = X
    simp only [add_comp, C_comp, X_comp, ← C_mul]
    rw [add_assoc, add_assoc, ← C_add, ← C_add,
      show (-1 - 4 * Complex.I) + (1 + 4 * Complex.I) = 0 by ring, C_0, add_zero]
  rw [hmap]
  simp only [mul_comp, pow_comp, hfac]
  refine ⟨X.comp (X + C (-1 - 4 * Complex.I)) ^ (2 * n) *
    (X + 1 - 4 * C Complex.I).comp (X + C (-1 - 4 * Complex.I)) ^ (2 * n) *
    (X - 1 + 4 * C Complex.I).comp (X + C (-1 - 4 * Complex.I)) ^ (2 * n) *
    (X - 1 - 4 * C Complex.I).comp (X + C (-1 - 4 * Complex.I)) ^ (2 * n), by ring⟩

/-- Partial-fraction Taylor expansion of $B_k(n)$ for $k < 2n$ in terms of $4(4 - i)$ and
$2(4 - i)(2 + i)$. -/
theorem shiftedCoeffB_eq_neg_sum {n k : ℕ} (hk : k < 2 * n) :
    (shiftedCoeffB n k : ℂ) =
      -∑ j ∈ Finset.range (3 * n + 1),
        (((j + k).choose k : ℕ) : ℂ) *
          ((-1 : ℂ) ^ k * (coeffA n (j : ℤ) : ℂ) / (4 * (4 - Complex.I)) ^ (j + k + 1) +
            (coeffA n (j : ℤ) : ℂ) /
              (2 * (4 - Complex.I) * (2 + Complex.I)) ^ (j + k + 1)) := by
  set z₀ : ℂ := -1 - 4 * Complex.I
  set a : ℂ := 4 * (4 - Complex.I)
  set b : ℂ := 2 * (4 - Complex.I) * (2 + Complex.I)
  have ha : a ≠ 0 := by intro h; have := congrArg Complex.re h; simp [a] at this
  have hb : b ≠ 0 := by
    have hb_re : b = 18 + 4 * Complex.I := by simp only [b]; linear_combination -2 * Complex.I_sq
    intro h; have := congrArg Complex.re h; simp [hb_re] at this
  have hhom : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by ext m; simp
  have hpf_c : (numPoly n).map (Int.castRingHom ℂ) =
      (denPoly n).map (Int.castRingHom ℂ) * (quotPoly n).map (Int.castRingHom ℂ) +
        ∑ j ∈ Finset.range (3 * n + 1), C (coeffA n (j : ℤ) : ℂ) *
          ((17 - X) ^ (3 * n + 1) * (17 + X) ^ (3 * n - j) +
            (17 + X) ^ (3 * n + 1) * (17 - X) ^ (3 * n - j)) := by
    have h := congrArg (Polynomial.map (algebraMap ℚ ℂ)) (numPoly_map_rat_eq_partial_fractions n)
    simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sum, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_ofNat, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_map, hhom, eq_ratCast] using h
  have h17p : (17 + X : ℂ[X]).comp (X + C z₀) = C a + X := by
    change (C (17 : ℂ) + X).comp (X + C z₀) = C a + X
    rw [add_comp, C_comp, X_comp, add_comm (X : ℂ[X]), ← add_assoc, ← C_add,
      show (17 : ℂ) + z₀ = a by simp only [z₀, a]; ring]
  have h17m : (17 - X : ℂ[X]).comp (X + C z₀) = C b - X := by
    have hb_eq : (17 : ℂ) - z₀ = b := by simp only [z₀, b]; linear_combination 2 * Complex.I_sq
    change (C (17 : ℂ) - X).comp (X + C z₀) = C b - X
    rw [sub_comp, C_comp, X_comp, sub_add_eq_sub_sub, sub_right_comm, ← C_sub, hb_eq]
  set Ns : ℂ[X] := ((numPoly n).map (Int.castRingHom ℂ)).comp (X + C z₀)
  set Qs : ℂ[X] := ((quotPoly n).map (Int.castRingHom ℂ)).comp (X + C z₀)
  have hD_comp : ((denPoly n).map (Int.castRingHom ℂ)).comp (X + C z₀) =
      (C a + X) ^ (3 * n + 1) * (C b - X) ^ (3 * n + 1) := by
    rw [map_denPoly_complex, mul_comp, pow_comp, pow_comp, h17p, h17m]
  have hNs_eq : Ns = (C a + X) ^ (3 * n + 1) * (C b - X) ^ (3 * n + 1) * Qs +
      ∑ j ∈ Finset.range (3 * n + 1), C (coeffA n (j : ℤ) : ℂ) *
        ((C b - X) ^ (3 * n + 1) * (C a + X) ^ (3 * n - j) +
          (C a + X) ^ (3 * n + 1) * (C b - X) ^ (3 * n - j)) := by
    have hcomp := congrArg (fun p : ℂ[X] ↦ p.comp (X + C z₀)) hpf_c
    simpa only [Ns, Qs, add_comp, mul_comp, sum_comp, pow_comp, C_comp, hD_comp, h17p, h17m]
      using hcomp
  set Ga : ℂ[X] := truncInvAdd a (3 * n) k
  set Gb : ℂ[X] := truncInvSub b (3 * n) k
  have hdvd_Ga : X ^ (k + 1) ∣ 1 - (C a + X) ^ (3 * n + 1) * Ga :=
    X_pow_dvd_one_sub_mul_truncInvAdd ha (3 * n) k
  have hdvd_Gb : X ^ (k + 1) ∣ 1 - (C b - X) ^ (3 * n + 1) * Gb :=
    X_pow_dvd_one_sub_mul_truncInvSub hb (3 * n) k
  have hNs_zero : (Ns * (Ga * Gb)).coeff k = 0 := by
    have hdvd : X ^ (k + 1) ∣ Ns * (Ga * Gb) :=
      dvd_mul_of_dvd_left
        ((pow_dvd_pow X (by omega : k + 1 ≤ 2 * n)).trans (X_pow_dvd_shifted_numPoly n)) _
    exact X_pow_dvd_iff.mp hdvd k (by omega)
  have htermQ : ((C a + X) ^ (3 * n + 1) * (C b - X) ^ (3 * n + 1) * Qs *
      (Ga * Gb)).coeff k = Qs.coeff k := by
    rw [show (C a + X) ^ (3 * n + 1) * (C b - X) ^ (3 * n + 1) * Qs * (Ga * Gb) =
        (Qs * ((C a + X) ^ (3 * n + 1) * Ga)) * ((C b - X) ^ (3 * n + 1) * Gb) by ring,
      coeff_mul_of_X_pow_dvd_one_sub_complex _ hdvd_Gb,
      coeff_mul_of_X_pow_dvd_one_sub_complex _ hdvd_Ga]
  have htermJ : ∀ j ∈ Finset.range (3 * n + 1),
      (C (coeffA n (j : ℤ) : ℂ) *
        ((C b - X) ^ (3 * n + 1) * (C a + X) ^ (3 * n - j) +
          (C a + X) ^ (3 * n + 1) * (C b - X) ^ (3 * n - j)) * (Ga * Gb)).coeff k =
        (((j + k).choose k : ℕ) : ℂ) *
          ((-1 : ℂ) ^ k * (coeffA n (j : ℤ) : ℂ) / a ^ (j + k + 1) +
            (coeffA n (j : ℤ) : ℂ) / b ^ (j + k + 1)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hexp : (3 * n - j) + (j + 1) = 3 * n + 1 := by omega
    have hpartA : ((C b - X) ^ (3 * n + 1) * (C a + X) ^ (3 * n - j) * (Ga * Gb)).coeff k =
        (-1 : ℂ) ^ k * (((j + k).choose k : ℂ) / a ^ (j + k + 1)) := by
      have hdvd_diff := X_pow_dvd_pow_mul_inv_sub (u := 3 * n - j) (v := j + 1)
        (hexp.symm ▸ hdvd_Ga) (X_pow_dvd_one_sub_mul_truncInvAdd ha j k)
      rw [show (C b - X) ^ (3 * n + 1) * (C a + X) ^ (3 * n - j) * (Ga * Gb) =
          ((C a + X) ^ (3 * n - j) * Ga) * ((C b - X) ^ (3 * n + 1) * Gb) by ring,
        coeff_mul_of_X_pow_dvd_one_sub_complex _ hdvd_Gb,
        coeff_eq_of_X_pow_dvd_sub_complex hdvd_diff le_rfl,
        coeff_truncInvAdd_of_le le_rfl, show j + 1 + k = j + k + 1 by omega]
    have hpartB : ((C a + X) ^ (3 * n + 1) * (C b - X) ^ (3 * n - j) * (Ga * Gb)).coeff k =
        ((j + k).choose k : ℂ) / b ^ (j + k + 1) := by
      have hdvd_diff := X_pow_dvd_pow_mul_inv_sub (u := 3 * n - j) (v := j + 1)
        (hexp.symm ▸ hdvd_Gb) (X_pow_dvd_one_sub_mul_truncInvSub hb j k)
      rw [show (C a + X) ^ (3 * n + 1) * (C b - X) ^ (3 * n - j) * (Ga * Gb) =
          ((C b - X) ^ (3 * n - j) * Gb) * ((C a + X) ^ (3 * n + 1) * Ga) by ring,
        coeff_mul_of_X_pow_dvd_one_sub_complex _ hdvd_Ga,
        coeff_eq_of_X_pow_dvd_sub_complex hdvd_diff le_rfl,
        coeff_truncInvSub_of_le le_rfl, show j + 1 + k = j + k + 1 by omega]
    rw [show C (coeffA n (j : ℤ) : ℂ) *
        ((C b - X) ^ (3 * n + 1) * (C a + X) ^ (3 * n - j) +
          (C a + X) ^ (3 * n + 1) * (C b - X) ^ (3 * n - j)) * (Ga * Gb) =
      C (coeffA n (j : ℤ) : ℂ) *
        ((C b - X) ^ (3 * n + 1) * (C a + X) ^ (3 * n - j) * (Ga * Gb) +
          (C a + X) ^ (3 * n + 1) * (C b - X) ^ (3 * n - j) * (Ga * Gb)) by ring,
      coeff_C_mul, coeff_add, hpartA, hpartB]
    ring
  have hall := congrArg (fun p : ℂ[X] ↦ (p * (Ga * Gb)).coeff k) hNs_eq
  rw [hNs_zero, add_mul, coeff_add, htermQ, Finset.sum_mul, finsetSum_coeff,
    Finset.sum_congr rfl htermJ] at hall
  rw [toComplex_shiftedCoeffB]
  change Qs.coeff k = _
  linear_combination -hall

/-- Unfactored partial-fraction derivative evaluation of $B_k(n)$ at $z_0 = -1 - 4i$ for
$k < 2n$. -/
theorem shiftedCoeffB_eq_neg_sum_eval {n k : ℕ} (hk : k < 2 * n) :
    (shiftedCoeffB n k : ℂ) =
      -∑ j ∈ Finset.range (3 * n + 1),
        (((j + k).choose k : ℕ) : ℂ) *
          ((-1 : ℂ) ^ k * (coeffA n (j : ℤ) : ℂ) /
              (17 + (-1 - 4 * Complex.I)) ^ (j + k + 1) +
            (-1 : ℂ) ^ (j + 1 + k) * (coeffA n (j : ℤ) : ℂ) /
              ((-1 - 4 * Complex.I) - 17) ^ (j + k + 1)) := by
  rw [shiftedCoeffB_eq_neg_sum hk]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (17 + (-1 - 4 * Complex.I)) = 4 * (4 - Complex.I) := by ring
  have h2 : ((-1 - 4 * Complex.I) - 17) ^ (j + k + 1) =
      (-1 : ℂ) ^ (j + k + 1) * (2 * (4 - Complex.I) * (2 + Complex.I)) ^ (j + k + 1) := by
    rw [show ((-1 - 4 * Complex.I) - 17) =
      (-1 : ℂ) * (2 * (4 - Complex.I) * (2 + Complex.I)) by linear_combination -2 * Complex.I_sq,
      mul_pow]
  have hsign : (-1 : ℂ) ^ (j + 1 + k) = (-1 : ℂ) ^ (j + k + 1) := by
    rw [show j + 1 + k = j + k + 1 by omega]
  have hneg_ne : (-1 : ℂ) ^ (j + k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [h1, h2, hsign, mul_div_mul_left _ _ hneg_ne]

/-! ### $2$-adic Gaussian-integer divisibility of $B_k(n)$ -/

private def gauss4p : GaussianInt := ⟨4, 1⟩
private def gauss4m : GaussianInt := ⟨4, -1⟩
private def gauss2p : GaussianInt := ⟨2, 1⟩
private def gauss2m : GaussianInt := ⟨2, -1⟩

private lemma toComplex_gauss4m : (gauss4m : ℂ) = 4 - Complex.I := by
  rw [gauss4m, GaussianInt.toComplex_def']; push_cast; ring

private lemma toComplex_gauss2p : (gauss2p : ℂ) = 2 + Complex.I := by
  rw [gauss2p, GaussianInt.toComplex_def']; push_cast; ring

private lemma toComplex_gauss4p_mul_gauss4m : (gauss4p : ℂ) * (gauss4m : ℂ) = 17 := by
  rw [← GaussianInt.toComplex_mul, show gauss4p * gauss4m = (17 : GaussianInt) by decide]
  simp [GaussianInt.toComplex_def]

private lemma toComplex_gauss2p_mul_gauss2m : (gauss2p : ℂ) * (gauss2m : ℂ) = 5 := by
  rw [← GaussianInt.toComplex_mul, show gauss2p * gauss2m = (5 : GaussianInt) by decide]
  simp [GaussianInt.toComplex_def]

private lemma gauss4m_ne_zero : (gauss4m : ℂ) ≠ 0 :=
  mt GaussianInt.toComplex_eq_zero.mp (by decide)

private lemma gauss2p_ne_zero : (gauss2p : ℂ) ≠ 0 :=
  mt GaussianInt.toComplex_eq_zero.mp (by decide)

private lemma seventeen_mul_five_pow_mul_coeffA_complex {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ 3 * n) :
    ∃ c : ℤ, (17 : ℂ) * (5 : ℂ) ^ n * (coeffA n (j : ℤ) : ℂ) =
      (c : ℂ) * (2 : ℂ) ^ (3 * n + 2 * j - 1) * (5 : ℂ) ^ j * (17 : ℂ) ^ j := by
  obtain ⟨c, hc⟩ := exists_int_coeffA_scaled n hj
  refine ⟨c, ?_⟩
  set P : ℚ := (2 : ℚ) ^ (3 * (n : ℤ) + 2 * (j : ℤ) - 1) *
    (5 : ℚ) ^ (-(n : ℤ) + (j : ℤ)) * (17 : ℚ) ^ (-1 + (j : ℤ))
  have hP : P ≠ 0 := by positivity
  have hA : coeffA n (j : ℤ) = (c : ℚ) * P := by
    rw [hc]; field_simp [hP]
  have h2 : (2 : ℚ) ^ (3 * (n : ℤ) + 2 * (j : ℤ) - 1) = (2 : ℚ) ^ (3 * n + 2 * j - 1) := by
    rw [show 3 * (n : ℤ) + 2 * (j : ℤ) - 1 = ((3 * n + 2 * j - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  have h5 : (5 : ℚ) ^ n * (5 : ℚ) ^ (-(n : ℤ) + (j : ℤ)) = (5 : ℚ) ^ j := by
    rw [← zpow_natCast (5 : ℚ) n, ← zpow_add₀ (by norm_num : (5 : ℚ) ≠ 0),
      show (n : ℤ) + (-(n : ℤ) + (j : ℤ)) = (j : ℤ) by omega, zpow_natCast]
  have h17 : (17 : ℚ) * (17 : ℚ) ^ (-1 + (j : ℤ)) = (17 : ℚ) ^ j := by
    calc (17 : ℚ) * (17 : ℚ) ^ (-1 + (j : ℤ))
        = (17 : ℚ) ^ (1 : ℤ) * (17 : ℚ) ^ (-1 + (j : ℤ)) := by simp
      _ = (17 : ℚ) ^ j := by
        rw [← zpow_add₀ (by norm_num : (17 : ℚ) ≠ 0),
          show (1 : ℤ) + (-1 + (j : ℤ)) = (j : ℤ) by omega, zpow_natCast]
  have hrat : (17 : ℚ) * (5 : ℚ) ^ n * coeffA n (j : ℤ) =
      (c : ℚ) * (2 : ℚ) ^ (3 * n + 2 * j - 1) * (5 : ℚ) ^ j * (17 : ℚ) ^ j := by
    calc (17 : ℚ) * (5 : ℚ) ^ n * coeffA n (j : ℤ)
        = (c : ℚ) * (2 : ℚ) ^ (3 * (n : ℤ) + 2 * (j : ℤ) - 1) *
            ((5 : ℚ) ^ n * (5 : ℚ) ^ (-(n : ℤ) + (j : ℤ))) *
            ((17 : ℚ) * (17 : ℚ) ^ (-1 + (j : ℤ))) := by rw [hA]; simp only [P]; ring
      _ = (c : ℚ) * (2 : ℚ) ^ (3 * n + 2 * j - 1) * (5 : ℚ) ^ j * (17 : ℚ) ^ j := by
          rw [h2, h5, h17]
  simpa using congrArg (algebraMap ℚ ℂ) hrat

private lemma isCoprime_int_two_of_mod_two {a : ℤ} (ha : a % 2 = 1) : IsCoprime a (2 : ℤ) :=
  ⟨1, -(a / 2), by omega⟩

private lemma dvd_of_odd_norm_mul_dvd {M B : GaussianInt} {m : ℕ}
    (hcop : IsCoprime (Zsqrtd.norm M) (2 : ℤ)) (hdvd : (2 : GaussianInt) ^ m ∣ M * B) :
    (2 : GaussianInt) ^ m ∣ B := by
  obtain ⟨u, v, huv⟩ := hcop.pow_right (n := m)
  have huv_g : (u : GaussianInt) * (Zsqrtd.norm M : GaussianInt) +
      (v : GaussianInt) * (2 : GaussianInt) ^ m = 1 := by exact_mod_cast huv
  rw [Zsqrtd.norm_eq_mul_conj] at huv_g
  have hB : B = ((u : GaussianInt) * star M) * (M * B) +
      (2 : GaussianInt) ^ m * ((v : GaussianInt) * B) := by
    linear_combination -B * huv_g
  rw [hB]
  exact dvd_add (dvd_mul_of_dvd_right hdvd _) (dvd_mul_right _ _)

/-- Whenever $2k + 3 \le 3n$, the Gaussian integer $2^{3n - 3 - 2k}$ divides $B_k(n)$ in
$\mathbb{Z}[i]$. -/
theorem two_pow_dvd_shiftedCoeffB {n k : ℕ} (hsub : 2 * k + 3 ≤ 3 * n) :
    (2 : GaussianInt) ^ (3 * n - 3 - 2 * k) ∣ shiftedCoeffB n k := by
  set m : ℕ := 3 * n - 3 - 2 * k
  rcases eq_or_ne m 0 with hm0 | hm0
  · rw [hm0, pow_zero]; exact one_dvd _
  · have hn : 1 ≤ n := by omega
    have hk : k < 2 * n := by omega
    set M : GaussianInt := 17 * 5 ^ n * gauss4m ^ (k + 1) * gauss2p ^ (k + 1)
    have hcop_M : IsCoprime (Zsqrtd.norm M) (2 : ℤ) := by
      have hn17 : Zsqrtd.norm (17 : GaussianInt) = 289 := by decide
      have hn5 : Zsqrtd.norm (5 : GaussianInt) = 25 := by decide
      have hn4m : Zsqrtd.norm gauss4m = 17 := by decide
      have hn2p : Zsqrtd.norm gauss2p = 5 := by decide
      have hnorm_pow : ∀ (x : GaussianInt) (r : ℕ), Zsqrtd.norm (x ^ r) = (Zsqrtd.norm x) ^ r :=
        map_pow Zsqrtd.normMonoidHom
      simp only [M, Zsqrtd.norm_mul, hnorm_pow, hn17, hn5, hn4m, hn2p]
      exact (((isCoprime_int_two_of_mod_two (by omega : (289 : ℤ) % 2 = 1)).mul_left
        ((isCoprime_int_two_of_mod_two (by omega : (25 : ℤ) % 2 = 1)).pow_left)).mul_left
        ((isCoprime_int_two_of_mod_two (by omega : (17 : ℤ) % 2 = 1)).pow_left)).mul_left
        ((isCoprime_int_two_of_mod_two (by omega : (5 : ℤ) % 2 = 1)).pow_left)
    refine dvd_of_odd_norm_mul_dvd hcop_M ?_
    have hmem : (M : ℂ) * (shiftedCoeffB n k : ℂ) / (2 : ℂ) ^ m ∈ GaussianInt.toComplex.range := by
      rw [shiftedCoeffB_eq_neg_sum hk, mul_neg, neg_div, Finset.mul_sum, Finset.sum_div]
      refine Subring.neg_mem _ (Subring.sum_mem _ fun j hj ↦ ?_)
      rw [Finset.mem_range] at hj
      obtain ⟨c, hc⟩ := seventeen_mul_five_pow_mul_coeffA_complex hn (by omega : j ≤ 3 * n)
      set u : ℕ := j + k + 1
      refine ⟨((j + k).choose k : GaussianInt) * (c : GaussianInt) * gauss4p ^ j *
          ((-1 : GaussianInt) ^ k * 5 ^ j * gauss2p ^ (k + 1) +
            (2 : GaussianInt) ^ u * gauss2m ^ j), ?_⟩
      have hM_c : (M : ℂ) = ((17 : ℂ) * (5 : ℂ) ^ n) *
          (gauss4m : ℂ) ^ (k + 1) * (gauss2p : ℂ) ^ (k + 1) := by
        simp only [M, map_mul, map_pow, map_ofNat]
      have hexp2 : (2 : ℂ) ^ (3 * n + 2 * j - 1) =
          (2 : ℂ) ^ m * (2 : ℂ) ^ u * (2 : ℂ) ^ u := by
        rw [show 3 * n + 2 * j - 1 = m + u + u by omega, pow_add, pow_add]
      have h17_pow : (17 : ℂ) ^ j * (gauss4m : ℂ) ^ (k + 1) =
          (gauss4p : ℂ) ^ j * (gauss4m : ℂ) ^ u := by
        rw [← toComplex_gauss4p_mul_gauss4m, mul_pow, mul_assoc, ← pow_add,
          show j + (k + 1) = u by omega]
      have h5_pow : (5 : ℂ) ^ j * (gauss2p : ℂ) ^ (k + 1) =
          (gauss2m : ℂ) ^ j * (gauss2p : ℂ) ^ u := by
        rw [← toComplex_gauss2p_mul_gauss2m, mul_pow, mul_comm ((gauss2p : ℂ) ^ j), mul_assoc,
          ← pow_add, show j + (k + 1) = u by omega]
      have hd1_eq : (4 * (4 - Complex.I)) ^ u =
          (2 : ℂ) ^ u * (2 : ℂ) ^ u * (gauss4m : ℂ) ^ u := by
        rw [← toComplex_gauss4m, mul_pow, show (4 : ℂ) = 2 * 2 by norm_num, mul_pow, mul_assoc]
      have hd2_eq : (2 * (4 - Complex.I) * (2 + Complex.I)) ^ u =
          (2 : ℂ) ^ u * (gauss4m : ℂ) ^ u * (gauss2p : ℂ) ^ u := by
        rw [← toComplex_gauss4m, ← toComplex_gauss2p, mul_pow, mul_pow]
      have hd1_ne : (2 : ℂ) ^ u * (2 : ℂ) ^ u * (gauss4m : ℂ) ^ u ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
          (pow_ne_zero _ gauss4m_ne_zero)
      have hd2_ne : (2 : ℂ) ^ u * (gauss4m : ℂ) ^ u * (gauss2p : ℂ) ^ u ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ gauss4m_ne_zero))
          (pow_ne_zero _ gauss2p_ne_zero)
      have h2m_ne : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
      have hpart1 : ((17 : ℂ) * (5 : ℂ) ^ n * (coeffA n (j : ℤ) : ℂ)) *
            (gauss4m : ℂ) ^ (k + 1) * (gauss2p : ℂ) ^ (k + 1) * (-1 : ℂ) ^ k /
            ((2 : ℂ) ^ u * (2 : ℂ) ^ u * (gauss4m : ℂ) ^ u) =
          (2 : ℂ) ^ m * ((c : ℂ) * (gauss4p : ℂ) ^ j *
            ((-1 : ℂ) ^ k * (5 : ℂ) ^ j * (gauss2p : ℂ) ^ (k + 1))) := by
        rw [hc, hexp2, show (c : ℂ) * ((2 : ℂ) ^ m * (2 : ℂ) ^ u * (2 : ℂ) ^ u) * (5 : ℂ) ^ j *
              (17 : ℂ) ^ j * (gauss4m : ℂ) ^ (k + 1) * (gauss2p : ℂ) ^ (k + 1) * (-1 : ℂ) ^ k =
            ((2 : ℂ) ^ m * ((c : ℂ) * ((-1 : ℂ) ^ k * (5 : ℂ) ^ j * (gauss2p : ℂ) ^ (k + 1)) *
              ((17 : ℂ) ^ j * (gauss4m : ℂ) ^ (k + 1)))) * ((2 : ℂ) ^ u * (2 : ℂ) ^ u) by ring,
          h17_pow, show ((2 : ℂ) ^ m * ((c : ℂ) * ((-1 : ℂ) ^ k * (5 : ℂ) ^ j *
              (gauss2p : ℂ) ^ (k + 1)) * ((gauss4p : ℂ) ^ j * (gauss4m : ℂ) ^ u))) *
              ((2 : ℂ) ^ u * (2 : ℂ) ^ u) =
            ((2 : ℂ) ^ m * ((c : ℂ) * (gauss4p : ℂ) ^ j *
              ((-1 : ℂ) ^ k * (5 : ℂ) ^ j * (gauss2p : ℂ) ^ (k + 1)))) *
              ((2 : ℂ) ^ u * (2 : ℂ) ^ u * (gauss4m : ℂ) ^ u) by ring,
          mul_div_cancel_right₀ _ hd1_ne]
      have hpart2 : ((17 : ℂ) * (5 : ℂ) ^ n * (coeffA n (j : ℤ) : ℂ)) *
            (gauss4m : ℂ) ^ (k + 1) * (gauss2p : ℂ) ^ (k + 1) /
            ((2 : ℂ) ^ u * (gauss4m : ℂ) ^ u * (gauss2p : ℂ) ^ u) =
          (2 : ℂ) ^ m * ((c : ℂ) * (gauss4p : ℂ) ^ j *
            ((2 : ℂ) ^ u * (gauss2m : ℂ) ^ j)) := by
        rw [hc, hexp2, show (c : ℂ) * ((2 : ℂ) ^ m * (2 : ℂ) ^ u * (2 : ℂ) ^ u) * (5 : ℂ) ^ j *
              (17 : ℂ) ^ j * (gauss4m : ℂ) ^ (k + 1) * (gauss2p : ℂ) ^ (k + 1) =
            (2 : ℂ) ^ m * (c : ℂ) * (2 : ℂ) ^ u * ((17 : ℂ) ^ j * (gauss4m : ℂ) ^ (k + 1)) *
              ((5 : ℂ) ^ j * (gauss2p : ℂ) ^ (k + 1)) * (2 : ℂ) ^ u by ring,
          h17_pow, h5_pow, show (2 : ℂ) ^ m * (c : ℂ) * (2 : ℂ) ^ u *
              ((gauss4p : ℂ) ^ j * (gauss4m : ℂ) ^ u) *
              ((gauss2m : ℂ) ^ j * (gauss2p : ℂ) ^ u) * (2 : ℂ) ^ u =
            ((2 : ℂ) ^ m * ((c : ℂ) * (gauss4p : ℂ) ^ j * ((2 : ℂ) ^ u * (gauss2m : ℂ) ^ j))) *
              ((2 : ℂ) ^ u * (gauss4m : ℂ) ^ u * (gauss2p : ℂ) ^ u) by ring,
          mul_div_cancel_right₀ _ hd2_ne]
      change ((_ : GaussianInt) : ℂ) =
        (M : ℂ) * ((((j + k).choose k : ℕ) : ℂ) *
          ((-1 : ℂ) ^ k * (coeffA n (j : ℤ) : ℂ) / (4 * (4 - Complex.I)) ^ u +
            (coeffA n (j : ℤ) : ℂ) / (2 * (4 - Complex.I) * (2 + Complex.I)) ^ u)) / (2 : ℂ) ^ m
      rw [hM_c, hd1_eq, hd2_eq,
        show ((17 : ℂ) * (5 : ℂ) ^ n) * (gauss4m : ℂ) ^ (k + 1) * (gauss2p : ℂ) ^ (k + 1) *
            ((((j + k).choose k : ℕ) : ℂ) *
              ((-1 : ℂ) ^ k * (coeffA n (j : ℤ) : ℂ) /
                  ((2 : ℂ) ^ u * (2 : ℂ) ^ u * (gauss4m : ℂ) ^ u) +
                (coeffA n (j : ℤ) : ℂ) /
                  ((2 : ℂ) ^ u * (gauss4m : ℂ) ^ u * (gauss2p : ℂ) ^ u))) =
          (((j + k).choose k : ℕ) : ℂ) *
            ((((17 : ℂ) * (5 : ℂ) ^ n * (coeffA n (j : ℤ) : ℂ)) * (gauss4m : ℂ) ^ (k + 1) *
                (gauss2p : ℂ) ^ (k + 1) * (-1 : ℂ) ^ k /
                ((2 : ℂ) ^ u * (2 : ℂ) ^ u * (gauss4m : ℂ) ^ u)) +
              (((17 : ℂ) * (5 : ℂ) ^ n * (coeffA n (j : ℤ) : ℂ)) * (gauss4m : ℂ) ^ (k + 1) *
                (gauss2p : ℂ) ^ (k + 1) /
                ((2 : ℂ) ^ u * (gauss4m : ℂ) ^ u * (gauss2p : ℂ) ^ u))) by ring,
        hpart1, hpart2,
        show (((j + k).choose k : ℕ) : ℂ) *
            ((2 : ℂ) ^ m * ((c : ℂ) * (gauss4p : ℂ) ^ j *
              ((-1 : ℂ) ^ k * (5 : ℂ) ^ j * (gauss2p : ℂ) ^ (k + 1))) +
              (2 : ℂ) ^ m * ((c : ℂ) * (gauss4p : ℂ) ^ j *
                ((2 : ℂ) ^ u * (gauss2m : ℂ) ^ j))) =
          (((j + k).choose k : ℕ) : ℂ) * (c : ℂ) * (gauss4p : ℂ) ^ j *
            ((-1 : ℂ) ^ k * (5 : ℂ) ^ j * (gauss2p : ℂ) ^ (k + 1) +
              (2 : ℂ) ^ u * (gauss2m : ℂ) ^ j) * (2 : ℂ) ^ m by ring,
        mul_div_cancel_right₀ _ h2m_ne]
      simp only [map_mul, map_add, map_pow, map_neg, map_one, map_ofNat, map_intCast, map_natCast]
    obtain ⟨α, hα⟩ := hmem
    refine ⟨α, GaussianInt.toComplex_injective ?_⟩
    have h2m_ne : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    have hmul := congrArg ((2 : ℂ) ^ m * ·) hα
    rw [mul_div_cancel₀ _ h2m_ne] at hmul
    simpa only [map_mul, map_pow, map_ofNat] using hmul.symm

private lemma exists_gaussianInt_two_zpow_mul_shiftedCoeffB_of_mem_range {n k : ℕ}
    (hk_mem : k ∈ Finset.range (4 * n - 1)) :
    ∃ β : GaussianInt,
      (β : ℂ) = (2 : ℂ) ^ (-(3 * (n : ℤ) - 3) + 2 * (k : ℤ)) * (shiftedCoeffB n k : ℂ) := by
  rw [Finset.mem_range] at hk_mem
  have hn : 1 ≤ n := by omega
  by_cases hsub : 2 * k + 3 ≤ 3 * n
  · obtain ⟨β, hβ⟩ := two_pow_dvd_shiftedCoeffB hsub
    refine ⟨β, ?_⟩
    set m : ℕ := 3 * n - 3 - 2 * k
    have hexp : -(3 * (n : ℤ) - 3) + 2 * (k : ℤ) = -(m : ℤ) := by omega
    have hβ_c : (shiftedCoeffB n k : ℂ) = (2 : ℂ) ^ m * (β : ℂ) := by
      simpa only [map_mul, map_pow, map_ofNat] using congrArg GaussianInt.toComplex hβ
    have h2_ne : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hexp, zpow_neg, zpow_natCast, hβ_c, ← mul_assoc, inv_mul_cancel₀ h2_ne, one_mul]
  · set m : ℕ := 2 * k + 3 - 3 * n
    have hexp : -(3 * (n : ℤ) - 3) + 2 * (k : ℤ) = (m : ℤ) := by omega
    refine ⟨(2 : GaussianInt) ^ m * shiftedCoeffB n k, ?_⟩
    rw [hexp, zpow_natCast]
    simp only [GaussianInt.toComplex_mul, map_pow, map_ofNat]

/-- For every $n \ge 1$ and $0 \le k \le 4n - 2$, the scaled shifted Taylor coefficient
$2^{-(3n - 3) + 2k} B_k(n)$ belongs to $\mathbb{Z}[i]$. -/
theorem exists_gaussianInt_two_zpow_mul_shiftedCoeffB {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ 4 * n - 2) :
    ∃ β : GaussianInt,
      (β : ℂ) = (2 : ℂ) ^ (-(3 * (n : ℤ) - 3) + 2 * (k : ℤ)) * (shiftedCoeffB n k : ℂ) :=
  exists_gaussianInt_two_zpow_mul_shiftedCoeffB_of_mem_range
    (Finset.mem_range.mpr (by omega))

/-- Intermediate Gaussian-integer inclusion
$2^{-(3n-3)+2k} (4 - i)^{3n+k+1} (2 + i)^{3n+k+1} B_k(n) \in \mathbb{Z}[i]$ for $n \ge 1$ and
$0 \le k \le 4n - 2$. -/
theorem exists_gaussianInt_two_zpow_mul_factors_mul_shiftedCoeffB {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ 4 * n - 2) :
    ∃ α : GaussianInt,
      (α : ℂ) = (2 : ℂ) ^ (-(3 * (n : ℤ) - 3) + 2 * (k : ℤ)) *
        (4 - Complex.I) ^ (3 * n + k + 1) * (2 + Complex.I) ^ (3 * n + k + 1) *
        (shiftedCoeffB n k : ℂ) := by
  obtain ⟨β, hβ⟩ := exists_gaussianInt_two_zpow_mul_shiftedCoeffB hn hk
  refine ⟨gauss4m ^ (3 * n + k + 1) * gauss2p ^ (3 * n + k + 1) * β, ?_⟩
  simp only [GaussianInt.toComplex_mul, map_pow, toComplex_gauss4m, toComplex_gauss2p, hβ]
  ring

/-! ### Vertical segment integration of $P_n$ and scaled LCM integrality -/

/-- Exact evaluation of $\int_{-1-4i}^{-1+4i} (z + 1 + 4i)^k\,dz = \frac{(8i)^{k+1}}{k + 1}$. -/
theorem segmentIntegral_shifted_pow (k : ℕ) :
    segmentIntegral (fun z ↦ (z + 1 + 4 * Complex.I) ^ k)
      (-1 - 4 * Complex.I) (-1 + 4 * Complex.I) =
      (8 * Complex.I) ^ (k + 1) / ((k : ℂ) + 1) := by
  rw [segmentIntegral_def]
  have hk_ne : ((k : ℂ) + 1) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [add_re, natCast_re, one_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlin : (fun t : ℝ ↦ ((-1 + 4 * Complex.I) - (-1 - 4 * Complex.I)) *
        (((1 - (t : ℂ)) * (-1 - 4 * Complex.I) + (t : ℂ) * (-1 + 4 * Complex.I)) +
          1 + 4 * Complex.I) ^ k) =
      fun t : ℝ ↦ (8 * Complex.I) ^ (k + 1) * (t : ℂ) ^ k := by
    ext t
    rw [show ((1 - (t : ℂ)) * (-1 - 4 * Complex.I) + (t : ℂ) * (-1 + 4 * Complex.I)) +
          1 + 4 * Complex.I = (t : ℂ) * (8 * Complex.I) by ring,
      mul_pow, pow_succ]
    ring
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ ((u : ℂ) ^ (k + 1)) / ((k : ℂ) + 1)) ((t : ℂ) ^ k) t := by
    intro t _
    have hp := (hasDerivAt_pow (k + 1) (t : ℂ)).scomp t Complex.ofRealCLM.hasDerivAt
    have hdiv := hp.div_const ((k : ℂ) + 1)
    simp only [Complex.ofRealCLM_apply, ofReal_one, one_smul, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one] at hdiv
    exact (mul_div_cancel_left₀ ((t : ℂ) ^ k) hk_ne ▸ hdiv)
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ k) volume 0 1 :=
    (Complex.continuous_ofReal.pow k).intervalIntegrable 0 1
  rw [hlin, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  push_cast
  rw [one_pow, zero_pow (Nat.succ_ne_zero k), zero_div, sub_zero, mul_one_div]

/-- Termwise evaluation of $i \int_{-1-4i}^{-1+4i} P_n(z)\,dz$ in terms of the shifted Taylor
coefficients $B_k(n)$. -/
theorem mul_I_segmentIntegral_quotPoly_eq (n : ℕ) :
    Complex.I * segmentIntegral (fun z ↦ Polynomial.eval₂ (Int.castRingHom ℂ) z (quotPoly n))
      (-1 - 4 * Complex.I) (-1 + 4 * Complex.I) =
      -∑ k ∈ Finset.range (4 * n - 1),
        (2 : ℂ) ^ (3 * k + 3) * (shiftedCoeffB n k : ℂ) / ((k : ℂ) + 1) * Complex.I ^ k := by
  have hfun : (fun z : ℂ ↦ eval₂ (Int.castRingHom ℂ) z (quotPoly n)) =
      fun z : ℂ ↦ ∑ k ∈ Finset.range (4 * n - 1),
        (shiftedCoeffB n k : ℂ) * (z + 1 + 4 * Complex.I) ^ k :=
    funext (quotPoly_eval_eq_sum_shiftedCoeffB n)
  have hint : ∀ k ∈ Finset.range (4 * n - 1),
      IntervalIntegrable (fun t : ℝ ↦ (shiftedCoeffB n k : ℂ) *
        (((1 - (t : ℂ)) * (-1 - 4 * Complex.I) + (t : ℂ) * (-1 + 4 * Complex.I)) +
          1 + 4 * Complex.I) ^ k) volume 0 1 :=
    fun k _ ↦ (by fun_prop : Continuous _).intervalIntegrable 0 1
  rw [hfun, segmentIntegral_finset_sum _ _ hint, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [segmentIntegral_const_mul, segmentIntegral_shifted_pow, mul_pow,
    show (8 : ℂ) ^ (k + 1) = (2 : ℂ) ^ (3 * k + 3) by
      rw [show (8 : ℂ) = (2 : ℂ) ^ 3 by norm_num, ← pow_mul,
        show 3 * (k + 1) = 3 * k + 3 by omega],
    pow_succ' Complex.I k]
  linear_combination (2 : ℂ) ^ (3 * k + 3) * (shiftedCoeffB n k : ℂ) / ((k : ℂ) + 1) *
    Complex.I ^ k * Complex.I_sq

/-- First integrality inclusion for the polynomial integral: for every $n \in \mathbb{N}$,
$2^{-3n} \mathrm{lcm}(1, 2, \dots, 4n) \cdot i \int_{-1-4i}^{-1+4i} P_n(z)\,dz \in \mathbb{Z}[i]$.
-/
theorem exists_gaussianInt_lcmFourN_mul_quotPoly_integral (n : ℕ) :
    ∃ γ : GaussianInt,
      (γ : ℂ) = (2 : ℂ) ^ (-3 * (n : ℤ)) * (lcmFourN n : ℂ) * Complex.I *
        segmentIntegral (fun z ↦ Polynomial.eval₂ (Int.castRingHom ℂ) z (quotPoly n))
          (-1 - 4 * Complex.I) (-1 + 4 * Complex.I) := by
  change (2 : ℂ) ^ (-3 * (n : ℤ)) * (lcmFourN n : ℂ) * Complex.I *
      segmentIntegral (fun z ↦ Polynomial.eval₂ (Int.castRingHom ℂ) z (quotPoly n))
        (-1 - 4 * Complex.I) (-1 + 4 * Complex.I) ∈ GaussianInt.toComplex.range
  rw [mul_assoc ((2 : ℂ) ^ (-3 * (n : ℤ)) * (lcmFourN n : ℂ)),
    mul_I_segmentIntegral_quotPoly_eq n]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    rw [mul_neg, Finset.mul_sum]
    refine Subring.neg_mem _ (Subring.sum_mem _ fun k hk_mem ↦ ?_)
    rw [Finset.mem_range] at hk_mem
    obtain ⟨β, hβ⟩ := exists_gaussianInt_two_zpow_mul_shiftedCoeffB hn (by omega : k ≤ 4 * n - 2)
    have hk_ne : ((k : ℤ) + 1) ≠ 0 := by omega
    have hk_abs : |(k : ℤ) + 1| ≤ 4 * (n : ℤ) := by
      rw [abs_of_nonneg (by omega)]; omega
    obtain ⟨q, hq⟩ := int_dvd_lcmFourN hk_ne hk_abs
    have hk_c_ne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast hk_ne
    have hq_c : (lcmFourN n : ℂ) = ((k : ℂ) + 1) * (q : ℂ) := by exact_mod_cast hq
    have hexp : (-3 * (n : ℤ)) + ((3 * k + 3 : ℕ) : ℤ) =
        (k : ℤ) + (-(3 * (n : ℤ) - 3) + 2 * (k : ℤ)) := by omega
    have hpow2 : (2 : ℂ) ^ (-3 * (n : ℤ)) * (2 : ℂ) ^ (3 * k + 3) =
        (2 : ℂ) ^ k * (2 : ℂ) ^ (-(3 * (n : ℤ) - 3) + 2 * (k : ℤ)) := by
      rw [← zpow_natCast (2 : ℂ) (3 * k + 3), ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), hexp,
        zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_natCast]
    refine ⟨(2 : GaussianInt) ^ k * β * (q : GaussianInt) * (⟨0, 1⟩ : GaussianInt) ^ k, ?_⟩
    have hI : ((⟨0, 1⟩ : GaussianInt) : ℂ) = Complex.I := by
      rw [GaussianInt.toComplex_def']; simp
    change ((_ : GaussianInt) : ℂ) = _
    simp only [map_mul, map_pow, map_ofNat, map_intCast, hI, hβ, hq_c]
    calc (2 : ℂ) ^ k * ((2 : ℂ) ^ (-(3 * (n : ℤ) - 3) + 2 * (k : ℤ)) * (shiftedCoeffB n k : ℂ)) *
          (q : ℂ) * Complex.I ^ k
        = ((2 : ℂ) ^ (-3 * (n : ℤ)) * (2 : ℂ) ^ (3 * k + 3)) * (shiftedCoeffB n k : ℂ) *
            ((((k : ℂ) + 1) * (q : ℂ)) / ((k : ℂ) + 1)) * Complex.I ^ k := by
          rw [hpow2, mul_div_cancel_left₀ _ hk_c_ne]; ring
      _ = (2 : ℂ) ^ (-3 * (n : ℤ)) * (((k : ℂ) + 1) * (q : ℂ)) *
            ((2 : ℂ) ^ (3 * k + 3) * (shiftedCoeffB n k : ℂ) / ((k : ℂ) + 1) *
              Complex.I ^ k) := by ring

/-! ### Explicit evaluations at $n = 1$ and $2$-adic benchmark at $n = 2$ -/

/-- Explicit polynomial quotient $P_1(X) = X^2 + 1216$ at $n = 1$. -/
theorem quotPoly_one : quotPoly 1 = Polynomial.X ^ 2 + 1216 := by
  have hbase : (X ^ 2 - 289 : ℤ[X]).Monic := monic_X_pow_sub_C (289 : ℤ) (by decide)
  have hmonic : ((X ^ 2 - 289 : ℤ[X]) ^ 4).Monic := hbase.pow 4
  set R : ℤ[X] := 906048 * X ^ 6 - 512801600 * X ^ 4 + 110429461696 * X ^ 2 - 8482521048256
  have hdiv : R + (X ^ 2 - 289 : ℤ[X]) ^ 4 * (X ^ 2 + 1216) = numPoly 1 := by
    rw [numPoly_def]; simp only [R]; ring
  have hdegR : R.degree < ((X ^ 2 - 289 : ℤ[X]) ^ 4).degree := by
    have hdegD : ((X ^ 2 - 289 : ℤ[X]) ^ 4).degree = (8 : ℕ) := by
      rw [degree_eq_natDegree hmonic.ne_zero, hbase.natDegree_pow,
        show (X ^ 2 - 289 : ℤ[X]).natDegree = 2 by compute_degree!]
    rw [hdegD]; simp only [R]; compute_degree!
  rw [quotPoly_def, (div_modByMonic_unique (X ^ 2 + 1216) R hmonic ⟨hdiv, hdegR⟩).1]
  ring

private lemma quotPoly_one_shifted_gaussianInt :
    ((quotPoly 1).map (Int.castRingHom GaussianInt)).comp (X + C shiftBase) =
      C ⟨1201, 8⟩ + C ⟨-2, -8⟩ * X + X ^ 2 := by
  rw [quotPoly_one]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat,
    add_comp, pow_comp, X_comp, ofNat_comp]
  have hc0 : shiftBase ^ 2 + 1216 = (⟨1201, 8⟩ : GaussianInt) := by
    ext <;> simp [shiftBase_def, sq]
  have hc1 : 2 * shiftBase = (⟨-2, -8⟩ : GaussianInt) := by
    ext <;> simp [shiftBase_def]
  rw [← hc0, ← hc1]
  simp only [C_add, C_mul, C_pow, C_ofNat]; ring

/-- Explicit constant shifted Taylor coefficient $B_0(1) = 1201 + 8i$. -/
theorem shiftedCoeffB_one_zero : shiftedCoeffB 1 0 = ⟨1201, 8⟩ := by
  rw [shiftedCoeffB_def, quotPoly_one_shifted_gaussianInt]
  simp

/-- Explicit linear shifted Taylor coefficient $B_1(1) = -2 - 8i$. -/
theorem shiftedCoeffB_one_one : shiftedCoeffB 1 1 = ⟨-2, -8⟩ := by
  rw [shiftedCoeffB_def, quotPoly_one_shifted_gaussianInt]
  simp

/-- Explicit quadratic shifted Taylor coefficient $B_2(1) = 1$. -/
theorem shiftedCoeffB_one_two : shiftedCoeffB 1 2 = 1 := by
  rw [shiftedCoeffB_def, quotPoly_one_shifted_gaussianInt]
  simp

/-- At $n = 2, k = 0$, the Gaussian integer $8 = 2^3$ divides $B_0(2) = P_2(-1 - 4i)$. -/
theorem eight_dvd_shiftedCoeffB_two_zero : (8 : GaussianInt) ∣ shiftedCoeffB 2 0 := by
  rw [show (8 : GaussianInt) = (2 : GaussianInt) ^ (3 * 2 - 3 - 2 * 0) by norm_num]
  exact two_pow_dvd_shiftedCoeffB (by omega)

end Papers.arxiv_2608_19782
