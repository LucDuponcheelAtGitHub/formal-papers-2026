module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lindsay Dever, Eva G. Goedhart, Gregory S.
   Heilbrunn, Tony W. H. Wong, "Atoms in the Semigroup of Non-Negative Integer Matrices",
   arXiv:2606.14914, https://arxiv.org/abs/2606.14914. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14914.Basic

import Mathlib.Algebra.Group.Irreducible.Lemmas
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Divisor-Closed Bisymmetric Matrices and Ponomarenko Atoms

This module formalizes Section 5 (`Atoms_in_Matrix_Semigroups.tex:336-398`) and the Section 1
Ponomarenko family corollary from *Atoms in the Semigroup of Non-Negative Integer Matrices* by
Lindsay Dever, Eva G. Goedhart, Gregory S. Heilbrunn, and Tony W. H. Wong (`arXiv:2606.14914`,
in Lean with standard axioms).

## Main declarations

- `thm_bisym_factors`: every factorization in `M2NatNz` of a matrix in `bisymStarSet` has both
  factors in `bisymStarSet`.
- `isDivisorClosed_bisymStarSet`: `bisymStarSet` is divisor-closed in `M2NatNz`.
- `irreducible_in_bisymStarSet_iff`: an element of `bisymStarSet` is irreducible in `M2NatNz` iff
  it is a non-unit that admits no nontrivial factorization inside `bisymStarSet`.
- `erratum_ponomarenko_zero_not_irreducible`: explicit counterexample for `n = 0` showing
  `!![2, 0; 0, 2]` factors into non-units, lies outside `bisymStarSet`, and is reducible.
- `ponomarenko_mem_bisymStarSet`, `ponomarenko_atom`: for all `1 ≤ n`,
  `!![2 ^ n + 1, 2 ^ n - 1; 2 ^ n - 1, 2 ^ n + 1]` lies in `bisymStarSet` and is irreducible in
  `M2NatNz`.

## Source correspondence

- Section 5 (Theorem 5.1, `Atoms_in_Matrix_Semigroups.tex:342-343`): `thm_bisym_factors`,
  `isDivisorClosed_bisymStarSet`, `irreducible_in_bisymStarSet_iff`.
- Section 1 & Section 5 (`Atoms_in_Matrix_Semigroups.tex:140,395-397`):
  `ponomarenko_mem_bisymStarSet`, `ponomarenko_atom` (for `1 ≤ n`), and
  `erratum_ponomarenko_zero_not_irreducible` (for `n = 0`).

## Formalization Notes

- Section 1 and Section 5 (`arXiv:2606.14914`) state that
  `!![2 ^ n + 1, 2 ^ n - 1; 2 ^ n - 1, 2 ^ n + 1]` is an atom in `M₂(ℕ₀)•` for all `n ∈ ℕ₀`.
  At `n = 0`, this gives `!![2, 0; 0, 2]`, whose entries `2` and `0` satisfy
  `gcd(2, 0) = 2 ≠ 1` (so it does not belong to `ℬ*`) and which factors into non-units as
  `!![2, 0; 0, 1] * !![1, 0; 0, 2]` in `M₂(ℕ₀)•`; see `erratum_ponomarenko_zero_not_irreducible`.
  The claim holds for all `n ≥ 1` (`ponomarenko_atom`).
-/

public section

namespace Papers.arxiv_2606_14914

/-! ### Divisor Closure of `ℬ*` -/

private theorem exchange_mul_entries (A : M2NatNz) :
    (exchangeMatrix * A).1 0 0 = A.1 1 0 ∧ (exchangeMatrix * A).1 0 1 = A.1 1 1 ∧
      (exchangeMatrix * A).1 1 0 = A.1 0 0 ∧ (exchangeMatrix * A).1 1 1 = A.1 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private theorem mem_bisymStarSet_exchange_mul_iff (A : M2NatNz) :
    exchangeMatrix * A ∈ bisymStarSet ↔ A ∈ bisymStarSet := by
  have forward : ∀ M : M2NatNz, M ∈ bisymStarSet → exchangeMatrix * M ∈ bisymStarSet := by
    intro M hM
    rw [mem_bisymStarSet_iff] at hM ⊢
    rcases hM with ⟨hbisym, hcop⟩
    rw [bisym_def] at hbisym ⊢
    obtain ⟨h00, h01⟩ := hbisym
    obtain ⟨e00, e01, e10, e11⟩ := exchange_mul_entries M
    rw [e00, e01, e10, e11]
    refine ⟨⟨h01.symm, h00.symm⟩, ?_⟩
    rw [← h01, ← h00]
    exact hcop.symm
  constructor
  · intro hJA
    have hJJA := forward (exchangeMatrix * A) hJA
    rwa [← mul_assoc, exchangeMatrix_sq, one_mul] at hJJA
  · exact forward A

private theorem bisym_factors_entries_lt {a b c d e f g h x y : ℕ}
    (hdetA : (a : ℤ) * d - b * c ≠ 0) (hdetB : (e : ℤ) * h - f * g ≠ 0)
    (hdetX : (x : ℤ) * x - y * y ≠ 0) (hcop_xy : Nat.Coprime x y)
    (hx0 : a * e + b * g = x) (hy0 : a * f + b * h = y)
    (hy1 : c * e + d * g = y) (hx1 : c * f + d * h = x) (hca : c < a) :
    a = d ∧ b = c ∧ e = h ∧ f = g ∧ Nat.Coprime a b ∧ Nat.Coprime e f := by
  have hxy_pos : 0 < x + y := by
    by_contra h0
    have hx_zero : x = 0 := by omega
    have hy_zero : y = 0 := by omega
    simp [hx_zero, hy_zero] at hdetX
  have hbd_pos : 0 < b + d := by
    by_contra h0
    have hb_zero : b = 0 := by omega
    have hd_zero : d = 0 := by omega
    simp [hb_zero, hd_zero] at hdetA
  have hef_pos : 0 < e + f := by
    by_contra h0
    have he_zero : e = 0 := by omega
    have hf_zero : f = 0 := by omega
    simp [he_zero, hf_zero] at hdetB
  have hgh_pos : 0 < g + h := by
    by_contra h0
    have hg_zero : g = 0 := by omega
    have hh_zero : h = 0 := by omega
    simp [hg_zero, hh_zero] at hdetB
  have zx0 : (a : ℤ) * e + b * g = x := by exact_mod_cast hx0
  have zy0 : (a : ℤ) * f + b * h = y := by exact_mod_cast hy0
  have zy1 : (c : ℤ) * e + d * g = y := by exact_mod_cast hy1
  have zx1 : (c : ℤ) * f + d * h = x := by exact_mod_cast hx1
  let D : ℤ := (a : ℤ) ^ 2 - c ^ 2
  let ΔA : ℤ := (a : ℤ) * d - b * c
  let K : ℤ := (c : ℤ) * d - a * b
  have hDe : D * e = ΔA * h + K * g := by
    calc D * e = a * ((a : ℤ) * e + b * g) - a * (c * f + d * h) +
          c * (a * f + b * h) - c * (c * e + d * g) + ΔA * h + K * g := by
          dsimp [D, ΔA, K]; ring
      _ = a * x - a * x + c * y - c * y + ΔA * h + K * g := by
          rw [zx0, zx1, zy0, zy1]
      _ = ΔA * h + K * g := by ring
  have hDf : D * f = ΔA * g + K * h := by
    calc D * f = a * ((a : ℤ) * f + b * h) - a * (c * e + d * g) +
          c * (a * e + b * g) - c * (c * f + d * h) + ΔA * g + K * h := by
          dsimp [D, ΔA, K]; ring
      _ = a * y - a * y + c * x - c * x + ΔA * g + K * h := by
          rw [zy0, zy1, zx0, zx1]
      _ = ΔA * g + K * h := by ring
  have hDx : D * x = ΔA * (a * h + c * g) := by
    calc D * x = D * ((a : ℤ) * e + b * g) := by rw [zx0]
      _ = a * (D * e) + D * b * g := by ring
      _ = a * (ΔA * h + K * g) + D * b * g := by rw [hDe]
      _ = ΔA * (a * h + c * g) := by dsimp [D, ΔA, K]; ring
  have hDy : D * y = ΔA * (a * g + c * h) := by
    calc D * y = D * ((a : ℤ) * f + b * h) := by rw [zy0]
      _ = a * (D * f) + D * b * h := by ring
      _ = a * (ΔA * g + K * h) + D * b * h := by rw [hDf]
      _ = ΔA * (a * g + c * h) := by dsimp [D, ΔA, K]; ring
  have hD_pos : 0 < D := by
    have hfac : D = ((a : ℤ) - c) * (a + c) := by dsimp [D]; ring
    rw [hfac]
    exact mul_pos (by omega) (by omega)
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hΔA_pos : 0 < ΔA := by
    have hsum : D * ((x : ℤ) + y) = ΔA * (((a : ℤ) + c) * (g + h)) := by
      calc D * ((x : ℤ) + y) = D * x + D * y := by ring
        _ = ΔA * (a * h + c * g) + ΔA * (a * g + c * h) := by rw [hDx, hDy]
        _ = ΔA * (((a : ℤ) + c) * (g + h)) := by ring
    have hposL : 0 < D * ((x : ℤ) + y) := mul_pos hD_pos (by omega)
    have hposR : 0 < ((a : ℤ) + c) * (g + h) := mul_pos (by omega) (by omega)
    rw [hsum] at hposL
    exact pos_of_mul_pos_left hposL hposR.le
  let γ : ℕ := Nat.gcd g h
  have hγ_pos : 0 < γ := by
    by_contra h0
    have hγ0 : γ = 0 := by omega
    rcases Nat.gcd_eq_zero_iff.mp hγ0 with ⟨hg0, hh0⟩
    omega
  have hγ_dvd_g : (γ : ℤ) ∣ g := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left g h)
  have hγ_dvd_h : (γ : ℤ) ∣ h := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right g h)
  have hΔγ_dvd_D : ΔA * (γ : ℤ) ∣ D := by
    have h1 : ΔA * (γ : ℤ) ∣ D * x := by
      rw [hDx]
      exact mul_dvd_mul_left ΔA
        (dvd_add (dvd_mul_of_dvd_right hγ_dvd_h _) (dvd_mul_of_dvd_right hγ_dvd_g _))
    have h2 : ΔA * (γ : ℤ) ∣ D * y := by
      rw [hDy]
      exact mul_dvd_mul_left ΔA
        (dvd_add (dvd_mul_of_dvd_right hγ_dvd_g _) (dvd_mul_of_dvd_right hγ_dvd_h _))
    have hbez_xy : (1 : ℤ) = x * Nat.gcdA x y + y * Nat.gcdB x y := by
      have hgcd := Nat.gcd_eq_gcd_ab x y
      rw [hcop_xy] at hgcd
      simpa using hgcd
    have hD_comb : D = Nat.gcdA x y * (D * x) + Nat.gcdB x y * (D * y) := by
      calc D = D * (x * Nat.gcdA x y + y * Nat.gcdB x y) := by rw [← hbez_xy]; ring
        _ = Nat.gcdA x y * (D * x) + Nat.gcdB x y * (D * y) := by ring
    rw [hD_comb]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  have hbez_gh : (γ : ℤ) = g * Nat.gcdA g h + h * Nat.gcdB g h := Nat.gcd_eq_gcd_ab g h
  have hΔ_dvd_K : ΔA ∣ K := by
    have hKg : ΔA * (γ : ℤ) ∣ K * g := by
      have hsub : K * g = D * e - ΔA * h := by linarith [hDe]
      rw [hsub]
      exact dvd_sub (dvd_mul_of_dvd_left hΔγ_dvd_D _) (mul_dvd_mul_left ΔA hγ_dvd_h)
    have hKh : ΔA * (γ : ℤ) ∣ K * h := by
      have hsub : K * h = D * f - ΔA * g := by linarith [hDf]
      rw [hsub]
      exact dvd_sub (dvd_mul_of_dvd_left hΔγ_dvd_D _) (mul_dvd_mul_left ΔA hγ_dvd_g)
    have hKγ : ΔA * (γ : ℤ) ∣ K * (γ : ℤ) := by
      have hcomb : K * (γ : ℤ) = Nat.gcdA g h * (K * g) + Nat.gcdB g h * (K * h) := by
        calc K * (γ : ℤ) = K * (g * Nat.gcdA g h + h * Nat.gcdB g h) := by rw [← hbez_gh]
          _ = Nat.gcdA g h * (K * g) + Nat.gcdB g h * (K * h) := by ring
      rw [hcomb]
      exact dvd_add (dvd_mul_of_dvd_right hKg _) (dvd_mul_of_dvd_right hKh _)
    have hγ_ne : (γ : ℤ) ≠ 0 := by exact_mod_cast hγ_pos.ne'
    exact Int.dvd_of_mul_dvd_mul_right hγ_ne hKγ
  have hK0 : K = 0 := by
    rcases hΔ_dvd_K with ⟨k, hk⟩
    rcases lt_trichotomy k 0 with hk_lt | rfl | hk_gt
    · have hsum_ef : D * ((e : ℤ) + f) = (ΔA * (1 + k)) * (g + h) := by
        calc D * ((e : ℤ) + f) = D * e + D * f := by ring
          _ = (ΔA + K) * (g + h) := by rw [hDe, hDf]; ring
          _ = (ΔA * (1 + k)) * (g + h) := by rw [hk]; ring
      have hpos : 0 < D * ((e : ℤ) + f) := mul_pos hD_pos (by omega)
      have hnonpos : (ΔA * (1 + k)) * (g + h) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hΔA_pos.le (by omega)) (by omega)
      omega
    · simp [hk]
    · have hsub_KΔ : ΔA * (k - 1) = -(((a : ℤ) - c) * (b + d)) := by
        calc ΔA * (k - 1) = K - ΔA := by rw [hk]; ring
          _ = -(((a : ℤ) - c) * (b + d)) := by dsimp [K, ΔA]; ring
      have hnonneg : 0 ≤ ΔA * (k - 1) := mul_nonneg hΔA_pos.le (by omega)
      have hneg : -(((a : ℤ) - c) * (b + d)) < 0 :=
        neg_lt_zero.mpr (mul_pos (by omega) (by omega))
      omega
  have hDe0 : D * e = ΔA * h := by simpa [hK0] using hDe
  have hDf0 : D * f = ΔA * g := by simpa [hK0] using hDf
  have hD_eq : D = ΔA * (γ : ℤ) := by
    have hD_dvd_Δγ : D ∣ ΔA * (γ : ℤ) := by
      have hcomb : ΔA * (γ : ℤ) = D * (Nat.gcdA g h * f + Nat.gcdB g h * e) := by
        calc ΔA * (γ : ℤ) = Nat.gcdA g h * (ΔA * g) + Nat.gcdB g h * (ΔA * h) := by
              rw [hbez_gh]; ring
          _ = Nat.gcdA g h * (D * f) + Nat.gcdB g h * (D * e) := by rw [hDf0, hDe0]
          _ = D * (Nat.gcdA g h * f + Nat.gcdB g h * e) := by ring
      exact ⟨Nat.gcdA g h * f + Nat.gcdB g h * e, hcomb⟩
    have hΔγ_pos : 0 < ΔA * (γ : ℤ) := mul_pos hΔA_pos (by omega)
    exact Int.dvd_antisymm hD_pos.le hΔγ_pos.le hD_dvd_Δγ hΔγ_dvd_D
  have hcd_eq : (c : ℤ) * d = a * b := by
    dsimp [K] at hK0
    linarith
  have hc_eqZ : (b : ℤ) * γ = c := by
    have hDb : D * ((b : ℤ) * γ) = D * c := by
      calc D * ((b : ℤ) * γ) = ((a : ℤ) ^ 2 * b - b * c ^ 2) * γ := by
            dsimp [D]; ring
        _ = (a * (c * d) - b * c ^ 2) * γ := by rw [hcd_eq]; ring
        _ = (ΔA * γ) * c := by dsimp [ΔA]; ring
        _ = D * c := by rw [← hD_eq]
    exact mul_left_cancel₀ hD_ne hDb
  have ha_eqZ : (d : ℤ) * γ = a := by
    have hDd : D * ((d : ℤ) * γ) = D * a := by
      calc D * ((d : ℤ) * γ) = ((a : ℤ) ^ 2 * d - c ^ 2 * d) * γ := by
            dsimp [D]; ring
        _ = (a ^ 2 * d - c * (a * b)) * γ := by rw [← hcd_eq]; ring
        _ = (ΔA * γ) * a := by dsimp [ΔA]; ring
        _ = D * a := by rw [← hD_eq]
    exact mul_left_cancel₀ hD_ne hDd
  have hc_eq : b * γ = c := by exact_mod_cast hc_eqZ
  have ha_eq : d * γ = a := by exact_mod_cast ha_eqZ
  have hγ1 : γ = 1 := by
    have hγ_dvd_x : γ ∣ x := by
      rw [← hx0, ← ha_eq]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left γ d) e)
        (dvd_mul_of_dvd_right (Nat.gcd_dvd_left g h) b)
    have hγ_dvd_y : γ ∣ y := by
      rw [← hy0, ← ha_eq]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left γ d) f)
        (dvd_mul_of_dvd_right (Nat.gcd_dvd_right g h) b)
    have hγ_dvd_one : γ ∣ 1 := by
      rw [← hcop_xy]
      exact Nat.dvd_gcd hγ_dvd_x hγ_dvd_y
    exact Nat.dvd_one.mp hγ_dvd_one
  have hbc : b = c := by simpa [hγ1] using hc_eq
  have had : a = d := by simpa [hγ1] using ha_eq.symm
  have hD_eq_ΔA : D = ΔA := by simpa [hγ1] using hD_eq
  have heh : e = h := by
    have hDe' : D * (e : ℤ) = D * h := by rw [hDe0, hD_eq_ΔA]
    exact_mod_cast mul_left_cancel₀ hD_ne hDe'
  have hfg : f = g := by
    have hDf' : D * (f : ℤ) = D * g := by rw [hDf0, hD_eq_ΔA]
    exact_mod_cast mul_left_cancel₀ hD_ne hDf'
  have hcop_ab : Nat.Coprime a b := by
    rw [Nat.coprime_iff_gcd_eq_one]
    let m := Nat.gcd a b
    have hmx : m ∣ x := by
      rw [← hx0]
      exact dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) e)
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a b) g)
    have hmy : m ∣ y := by
      rw [← hy0]
      exact dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) f)
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a b) h)
    have hm1 : m ∣ 1 := by
      rw [← hcop_xy]
      exact Nat.dvd_gcd hmx hmy
    exact Nat.dvd_one.mp hm1
  have hcop_ef : Nat.Coprime e f := by
    rw [Nat.coprime_iff_gcd_eq_one, heh, hfg, Nat.gcd_comm]
    exact hγ1
  exact ⟨had, hbc, heh, hfg, hcop_ab, hcop_ef⟩

private theorem thm_bisym_factors_lt {X A B : M2NatNz} (hX : X ∈ bisymStarSet) (hAB : X = A * B)
    (hca : A.1 1 0 < A.1 0 0) :
    A ∈ bisymStarSet ∧ B ∈ bisymStarSet := by
  rw [mem_bisymStarSet_iff, bisym_def] at hX
  rcases hX with ⟨⟨hx_diag, hy_off⟩, hcop_xy⟩
  have hdetX : (X.1 0 0 : ℤ) * X.1 0 0 - X.1 0 1 * X.1 0 1 ≠ 0 := by
    have hX2 : (X.1 0 0 : ℤ) * X.1 1 1 - X.1 0 1 * X.1 1 0 ≠ 0 := X.2
    simpa [hx_diag, hy_off] using hX2
  have hx0 : A.1 0 0 * B.1 0 0 + A.1 0 1 * B.1 1 0 = X.1 0 0 := by
    simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : M2NatNz => M.1 0 0) hAB.symm
  have hy0 : A.1 0 0 * B.1 0 1 + A.1 0 1 * B.1 1 1 = X.1 0 1 := by
    simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : M2NatNz => M.1 0 1) hAB.symm
  have hy1 : A.1 1 0 * B.1 0 0 + A.1 1 1 * B.1 1 0 = X.1 0 1 := by
    simpa [hy_off, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : M2NatNz => M.1 1 0) hAB.symm
  have hx1 : A.1 1 0 * B.1 0 1 + A.1 1 1 * B.1 1 1 = X.1 0 0 := by
    simpa [hx_diag, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : M2NatNz => M.1 1 1) hAB.symm
  obtain ⟨had, hbc, heh, hfg, hcop_ab, hcop_ef⟩ :=
    bisym_factors_entries_lt A.2 B.2 hdetX hcop_xy hx0 hy0 hy1 hx1 hca
  refine ⟨?_, ?_⟩
  · rw [mem_bisymStarSet_iff, bisym_def]
    exact ⟨⟨had, hbc⟩, hcop_ab⟩
  · rw [mem_bisymStarSet_iff, bisym_def]
    exact ⟨⟨heh, hfg⟩, hcop_ef⟩

/-- Every factorization in `M2NatNz` of a bisymmetric matrix with relatively prime entries
consists of two bisymmetric matrices with relatively prime entries. -/
theorem thm_bisym_factors {X A B : M2NatNz} (hX : X ∈ bisymStarSet) (hAB : X = A * B) :
    A ∈ bisymStarSet ∧ B ∈ bisymStarSet := by
  have hac_ne : A.1 0 0 ≠ A.1 1 0 := by
    intro hac
    let a := A.1 0 0
    let b := A.1 0 1
    let c := A.1 1 0
    let d := A.1 1 1
    let e := B.1 0 0
    let f := B.1 0 1
    let g := B.1 1 0
    let h := B.1 1 1
    have hdetA : (a : ℤ) * d - b * c ≠ 0 := A.2
    have hdetB : (e : ℤ) * h - f * g ≠ 0 := B.2
    have hgh_pos : 0 < g + h := by
      by_contra h0
      have hg0 : g = 0 := by omega
      have hh0 : h = 0 := by omega
      simp [hg0, hh0] at hdetB
    rw [mem_bisymStarSet_iff, bisym_def] at hX
    rcases hX with ⟨⟨hx_diag, hy_off⟩, _⟩
    have hx0 : a * e + b * g = X.1 0 0 := by
      simpa [a, b, e, g, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : M2NatNz => M.1 0 0) hAB.symm
    have hy0 : a * f + b * h = X.1 0 1 := by
      simpa [a, b, f, h, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : M2NatNz => M.1 0 1) hAB.symm
    have hy1 : c * e + d * g = X.1 0 1 := by
      simpa [c, d, e, g, hy_off, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : M2NatNz => M.1 1 0) hAB.symm
    have hx1 : c * f + d * h = X.1 0 0 := by
      simpa [c, d, f, h, hx_diag, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : M2NatNz => M.1 1 1) hAB.symm
    have hac' : a = c := hac
    have hsum : b * (g + h) = d * (g + h) := by
      have h1 : a * e + b * g + (a * f + b * h) = c * f + d * h + (c * e + d * g) := by
        rw [hx0, hy0, hx1, hy1]
      rw [← hac'] at h1
      nlinarith
    have hbd : b = d := Nat.eq_of_mul_eq_mul_right hgh_pos hsum
    have hzero : (a : ℤ) * d - b * c = 0 := by
      rw [hac', hbd]
      ring
    exact hdetA hzero
  rcases lt_or_gt_of_ne hac_ne with hac_lt | hca_lt
  · have hJX : exchangeMatrix * X ∈ bisymStarSet :=
      (mem_bisymStarSet_exchange_mul_iff X).mpr hX
    have hJAB : exchangeMatrix * X = (exchangeMatrix * A) * B := by
      rw [mul_assoc, hAB]
    have hca' : (exchangeMatrix * A).1 1 0 < (exchangeMatrix * A).1 0 0 := by
      obtain ⟨e00, _, e10, _⟩ := exchange_mul_entries A
      rw [e00, e10]
      exact hac_lt
    obtain ⟨hJA, hB⟩ := thm_bisym_factors_lt hJX hJAB hca'
    exact ⟨(mem_bisymStarSet_exchange_mul_iff A).mp hJA, hB⟩
  · exact thm_bisym_factors_lt hX hAB hca_lt

/-- The set `bisymStarSet` of bisymmetric matrices with relatively prime entries is
divisor-closed in `M2NatNz`. -/
theorem isDivisorClosed_bisymStarSet : IsDivisorClosed bisymStarSet :=
  fun _ hX _ _ hAB => thm_bisym_factors hX hAB

/-- An element of `bisymStarSet` is irreducible in `M2NatNz` if and only if it is not a unit
and admits no nontrivial factorization inside `bisymStarSet`. -/
theorem irreducible_in_bisymStarSet_iff {X : M2NatNz} (hX : X ∈ bisymStarSet) :
    Irreducible X ↔
      ¬IsUnit X ∧ ∀ A ∈ bisymStarSet, ∀ B ∈ bisymStarSet, X = A * B → IsUnit A ∨ IsUnit B := by
  constructor
  · intro hirr
    rw [irreducible_iff] at hirr
    exact ⟨hirr.1, fun A _ B _ hAB => hirr.2 hAB⟩
  · rintro ⟨hnu, hfac⟩
    exact irreducible_of_isDivisorClosed isDivisorClosed_bisymStarSet hX hnu hfac

/-! ### The Ponomarenko Family and `n = 0` Erratum -/

/-- At `n = 0`, the matrix `!![2 ^ 0 + 1, 2 ^ 0 - 1; 2 ^ 0 - 1, 2 ^ 0 + 1] = !![2, 0; 0, 2]`
factors into non-units as `!![2, 0; 0, 1] * !![1, 0; 0, 2]`, does not lie in `bisymStarSet`, and
is not irreducible in `M2NatNz`. -/
theorem erratum_ponomarenko_zero_not_irreducible :
    let X := bisymM2 (2 ^ 0 + 1) (2 ^ 0 - 1) (by decide)
    X = mk2 2 0 0 1 (by decide) * mk2 1 0 0 2 (by decide) ∧
      X ∉ bisymStarSet ∧ ¬Irreducible X := by
  let X := bisymM2 (2 ^ 0 + 1) (2 ^ 0 - 1) (by decide)
  let A := mk2 2 0 0 1 (by decide)
  let B := mk2 1 0 0 2 (by decide)
  have hmul : X = A * B := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hnot : X ∉ bisymStarSet := by
    intro hX
    rw [mem_bisymStarSet_iff] at hX
    have hcop : Nat.Coprime (X.1 0 0) (X.1 0 1) := hX.2
    have h00 : X.1 0 0 = 2 := by decide
    have h01 : X.1 0 1 = 0 := by decide
    rw [h00, h01] at hcop
    exact absurd hcop (by decide)
  have hnuA : ¬IsUnit A := by
    rw [isUnit_m2NatNz_iff]
    rintro (h1 | hJ)
    · have h00 : A.1 0 0 = (1 : M2NatNz).1 0 0 := congrArg (fun M : M2NatNz => M.1 0 0) h1
      simp [A] at h00
    · have h00 : A.1 0 0 = exchangeMatrix.1 0 0 := congrArg (fun M : M2NatNz => M.1 0 0) hJ
      simp [A] at h00
  have hnuB : ¬IsUnit B := by
    rw [isUnit_m2NatNz_iff]
    rintro (h1 | hJ)
    · have h11 : B.1 1 1 = (1 : M2NatNz).1 1 1 := congrArg (fun M : M2NatNz => M.1 1 1) h1
      simp [B] at h11
    · have h11 : B.1 1 1 = exchangeMatrix.1 1 1 := congrArg (fun M : M2NatNz => M.1 1 1) hJ
      simp [B] at h11
  refine ⟨hmul, hnot, fun hirr => ?_⟩
  rcases (irreducible_iff.mp hirr).2 hmul with hA | hB
  · exact hnuA hA
  · exact hnuB hB

private theorem two_dvd_two_pow {n : ℕ} (hn : 1 ≤ n) : 2 ∣ 2 ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pow_succ]
  exact dvd_mul_left 2 (2 ^ m)

/-- For every `n ≥ 1`, the Ponomarenko matrix `!![2 ^ n + 1, 2 ^ n - 1; 2 ^ n - 1, 2 ^ n + 1]`
belongs to `bisymStarSet`. -/
theorem ponomarenko_mem_bisymStarSet {n : ℕ} (hn : 1 ≤ n) :
    bisymM2 (2 ^ n + 1) (2 ^ n - 1)
      (Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.sub_le (2 ^ n) 1))) ∈ bisymStarSet := by
  rw [mem_bisymStarSet_iff]
  refine ⟨bisym_bisymMatrix (2 ^ n + 1) (2 ^ n - 1), ?_⟩
  rw [coe_bisymM2, bisymMatrix_def]
  change Nat.Coprime (2 ^ n + 1) (2 ^ n - 1)
  rw [Nat.coprime_iff_gcd_eq_one]
  let d := Nat.gcd (2 ^ n + 1) (2 ^ n - 1)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
  have hd1 : d ∣ 2 ^ n + 1 := Nat.gcd_dvd_left _ _
  have hd2 : d ∣ 2 ^ n - 1 := Nat.gcd_dvd_right _ _
  have h1pow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hdiff : (2 ^ n + 1) - (2 ^ n - 1) = 2 := by omega
  have hd_dvd_two : d ∣ 2 := by
    rw [← hdiff]
    exact Nat.dvd_sub hd1 hd2
  have hd_le : d ≤ 2 := Nat.le_of_dvd (by decide) hd_dvd_two
  rcases (by omega : d = 1 ∨ d = 2) with h1 | h2
  · exact h1
  · exfalso
    have h2_pow : 2 ∣ 2 ^ n := two_dvd_two_pow hn
    have h2_succ : 2 ∣ 2 ^ n + 1 := h2 ▸ hd1
    rcases h2_pow with ⟨q, hq⟩
    rcases h2_succ with ⟨r, hr⟩
    omega

private theorem two_dvd_of_dvd_two_pow {m k : ℕ} (hm : m ∣ 2 ^ k) (hm1 : 1 < m) : 2 ∣ m := by
  by_contra hndvd
  have hgcd_dvd : Nat.gcd m 2 ∣ 2 := Nat.gcd_dvd_right m 2
  have hgcd_pos : 0 < Nat.gcd m 2 := Nat.gcd_pos_of_pos_right m (by decide)
  have hgcd_le : Nat.gcd m 2 ≤ 2 := Nat.le_of_dvd (by decide) hgcd_dvd
  have hgcd_ne2 : Nat.gcd m 2 ≠ 2 := by
    intro h2
    exact hndvd (h2 ▸ Nat.gcd_dvd_left m 2)
  have hcop : Nat.Coprime m 2 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    omega
  have hcop_pow : Nat.Coprime m (2 ^ k) := hcop.pow_right k
  have hm_dvd_one : m ∣ 1 := by
    rw [← hcop_pow]
    exact Nat.dvd_gcd dvd_rfl hm
  have hm_le : m ≤ 1 := Nat.le_of_dvd (by decide) hm_dvd_one
  omega

private theorem bisymStar_nonunit_entries_pos {A : M2NatNz} (hA : A ∈ bisymStarSet)
    (hnu : ¬IsUnit A) : 1 ≤ A.1 0 0 ∧ 1 ≤ A.1 0 1 := by
  rw [mem_bisymStarSet_iff, bisym_def] at hA
  rcases hA with ⟨⟨h00, h01⟩, hcop⟩
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have ha0 : A.1 0 0 = 0 := by omega
    have hb1 : A.1 0 1 = 1 := by
      simpa [ha0] using hcop
    apply hnu
    rw [isUnit_m2NatNz_iff]
    right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha0, hb1, ← h00, ← h01]
  · by_contra hlt
    have hb0 : A.1 0 1 = 0 := by omega
    have ha1 : A.1 0 0 = 1 := by
      simpa [hb0] using hcop
    apply hnu
    rw [isUnit_m2NatNz_iff]
    left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha1, hb0, ← h00, ← h01]

private theorem both_odd_of_bisymStar_nonunit_dvd_two_pow {A : M2NatNz} {k : ℕ}
    (hA : A ∈ bisymStarSet) (hnu : ¬IsUnit A) (hdvd : absDet A ∣ 2 ^ k) :
    2 ∣ A.1 0 0 + 1 ∧ 2 ∣ A.1 0 1 + 1 := by
  obtain ⟨ha_pos, hb_pos⟩ := bisymStar_nonunit_entries_pos hA hnu
  rw [mem_bisymStarSet_iff, bisym_def] at hA
  rcases hA with ⟨⟨h00, h01⟩, hcop⟩
  let a := A.1 0 0
  let b := A.1 0 1
  have habs_eq : absDet A = (a + b) * ((a : ℤ) - b).natAbs := by
    rw [absDet_def, intDet_def, ← h00, ← h01]
    change (((a : ℤ) * a - b * b).natAbs) = (a + b) * ((a : ℤ) - b).natAbs
    have hfac : (a : ℤ) * a - b * b = ((a : ℤ) + b) * ((a : ℤ) - b) := by ring
    rw [hfac, Int.natAbs_mul]
    rw [show ((a : ℤ) + b).natAbs = a + b from Int.natAbs_natCast (a + b)]
  have hsum_dvd : a + b ∣ 2 ^ k := by
    rw [habs_eq] at hdvd
    exact dvd_trans (dvd_mul_right _ _) hdvd
  have htwo_sum : 2 ∣ a + b := two_dvd_of_dvd_two_pow hsum_dvd (by omega)
  rcases htwo_sum with ⟨s, hs⟩
  by_cases ha_even : 2 ∣ a
  · exfalso
    rcases ha_even with ⟨u, hu⟩
    have hb_even : 2 ∣ b := ⟨s - u, by omega⟩
    have h2_dvd_one : 2 ∣ 1 := by
      rw [← hcop]
      exact Nat.dvd_gcd ⟨u, hu⟩ hb_even
    exact absurd h2_dvd_one (by decide)
  · have ha_odd : 2 ∣ a + 1 := by omega
    have hb_odd : 2 ∣ b + 1 := by omega
    exact ⟨ha_odd, hb_odd⟩

/-- For every `n ≥ 1`, the Ponomarenko matrix `!![2 ^ n + 1, 2 ^ n - 1; 2 ^ n - 1, 2 ^ n + 1]`
is irreducible (an atom) in `M2NatNz`. -/
theorem ponomarenko_atom {n : ℕ} (hn : 1 ≤ n) :
    Irreducible (bisymM2 (2 ^ n + 1) (2 ^ n - 1)
      (Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.sub_le (2 ^ n) 1)))) := by
  let X := bisymM2 (2 ^ n + 1) (2 ^ n - 1)
    (Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.sub_le (2 ^ n) 1)))
  have hX : X ∈ bisymStarSet := ponomarenko_mem_bisymStarSet hn
  rw [irreducible_in_bisymStarSet_iff hX]
  have h1pow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2pow : 2 ∣ 2 ^ n := two_dvd_two_pow hn
  refine ⟨?_, ?_⟩
  · rw [isUnit_m2NatNz_iff]
    rintro (h1 | hJ)
    · have h01 : X.1 0 1 = (1 : M2NatNz).1 0 1 := congrArg (fun M : M2NatNz => M.1 0 1) h1
      have hsub : 2 ^ n - 1 = 0 := by simpa [X] using h01
      rcases h2pow with ⟨q, hq⟩
      omega
    · have h00 : X.1 0 0 = exchangeMatrix.1 0 0 := congrArg (fun M : M2NatNz => M.1 0 0) hJ
      simp [X] at h00
  · intro A hA B hB hAB
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hnuA, hnuB⟩
    have hdetX : absDet X = 2 ^ (n + 2) := by
      have hint : intDet X.1 = (2 ^ (n + 2) : ℕ) := by
        rw [intDet_def]
        have hx00 : (X.1 0 0 : ℤ) = ((2 ^ n : ℕ) : ℤ) + 1 := by simp [X]
        have hx11 : (X.1 1 1 : ℤ) = ((2 ^ n : ℕ) : ℤ) + 1 := by simp [X]
        have hx01 : (X.1 0 1 : ℤ) = ((2 ^ n : ℕ) : ℤ) - 1 := by
          simp only [X, coe_bisymM2, bisymMatrix_def, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
          exact Int.ofNat_sub h1pow
        have hx10 : (X.1 1 0 : ℤ) = ((2 ^ n : ℕ) : ℤ) - 1 := by
          simp only [X, coe_bisymM2, bisymMatrix_def, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
          exact Int.ofNat_sub h1pow
        rw [hx00, hx11, hx01, hx10]
        push_cast
        rw [pow_add]
        ring
      rw [absDet_def, hint]
      exact Int.natAbs_natCast (2 ^ (n + 2))
    have hmul_det : absDet A * absDet B = 2 ^ (n + 2) := by
      rw [← absDet_mul, ← hAB, hdetX]
    have hdvdA : absDet A ∣ 2 ^ (n + 2) := ⟨absDet B, hmul_det.symm⟩
    have hdvdB : absDet B ∣ 2 ^ (n + 2) := ⟨absDet A, by rw [mul_comm, hmul_det]⟩
    obtain ⟨ha_odd, hb_odd⟩ := both_odd_of_bisymStar_nonunit_dvd_two_pow hA hnuA hdvdA
    obtain ⟨hc_odd, hd_odd⟩ := both_odd_of_bisymStar_nonunit_dvd_two_pow hB hnuB hdvdB
    have hB01 : B.1 1 0 = B.1 0 1 := by
      rw [mem_bisymStarSet_iff, bisym_def] at hB
      exact hB.1.2.symm
    have hx00 : A.1 0 0 * B.1 0 0 + A.1 0 1 * B.1 1 0 = 2 ^ n + 1 := by
      simpa [X, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : M2NatNz => M.1 0 0) hAB.symm
    rw [hB01] at hx00
    rcases ha_odd with ⟨u, hu⟩
    rcases hb_odd with ⟨v, hv⟩
    rcases hc_odd with ⟨p, hp⟩
    rcases hd_odd with ⟨q, hq⟩
    rcases h2pow with ⟨r, hr⟩
    have heven : 2 ∣ A.1 0 0 * B.1 0 0 + A.1 0 1 * B.1 0 1 := by
      have ha' : A.1 0 0 = 2 * u - 1 := by omega
      have hb' : A.1 0 1 = 2 * v - 1 := by omega
      have hc' : B.1 0 0 = 2 * p - 1 := by omega
      have hd' : B.1 0 1 = 2 * q - 1 := by omega
      have h1_u : 1 ≤ u := by omega
      have h1_v : 1 ≤ v := by omega
      have h1_p : 1 ≤ p := by omega
      have h1_q : 1 ≤ q := by omega
      refine ⟨2 * (u - 1) * (p - 1) + (u - 1) + (p - 1) +
        2 * (v - 1) * (q - 1) + (v - 1) + (q - 1) + 1, ?_⟩
      have ha'' : A.1 0 0 = 2 * (u - 1) + 1 := by omega
      have hb'' : A.1 0 1 = 2 * (v - 1) + 1 := by omega
      have hc'' : B.1 0 0 = 2 * (p - 1) + 1 := by omega
      have hd'' : B.1 0 1 = 2 * (q - 1) + 1 := by omega
      rw [ha'', hb'', hc'', hd'']
      ring
    rcases heven with ⟨t, ht⟩
    omega

end Papers.arxiv_2606_14914
