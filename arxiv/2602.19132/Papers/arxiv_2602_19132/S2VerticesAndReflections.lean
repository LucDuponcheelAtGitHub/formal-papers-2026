module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Dmitrishin, Daniel Gray, Alexander
   Stokolos, "Reciprocal Polynomials with Zeros on the Unit Circle and Derivatives of Chebyshev
   Polynomials of the Second Kind", arXiv:2602.19132, https://arxiv.org/abs/2602.19132. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19132.LowOrderBoundaries

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Case $s = 2$ Boundary Vertices, Odd-$N$ Reflection, and Even-$N$ $U_\pi$ Reduction

This module formalizes the vertex memberships and structural bridges for the Section 5 $s = 2$
linear boundary slices $U_0$ and $U_\pi$ from Dmitrishin, Gray, and Stokolos, *Reciprocal
Polynomials with Zeros on the Unit Circle and Derivatives of Chebyshev Polynomials of the Second
Kind* (`arXiv:2602.19132v1`), proved in Lean with standard axioms:

1. **Extremal corner and odd-$N$ reflection**: `extremalCoeffVec_two_mem_boundarySetZero`,
   `coeffSpacePoly_two_comp_neg_X_of_odd`, and
   `mem_boundarySetPi_two_iff_mem_boundarySetZero_of_odd`.
2. **Boundary vertices**: `bottomVertex_odd_mem_boundarySetZero` (for odd $N \ge 3$),
   `bottomVertex_even_mem_boundarySetZero_inter_boundarySetPi` (for even $N \ge 2$), and
   `leftVertex_even_mem_boundarySetPi` (for even $N \ge 2$).
3. **Even-$N$ $U_\pi$ trigonometric reduction**: `s2_upi_even_trig_eq`, expressing
   $(-1)^m S(\pi - 2\theta)$ along $\gamma_2 = -\gamma_1 - 1$ (`N = 2 * m + 2`).

## Main declarations

* `Papers.arxiv_2602_19132.extremalCoeffVec_two_mem_boundarySetZero`
* `Papers.arxiv_2602_19132.coeffSpacePoly_two_comp_neg_X_of_odd`,
  `Papers.arxiv_2602_19132.mem_boundarySetPi_two_iff_mem_boundarySetZero_of_odd`
* `Papers.arxiv_2602_19132.bottomVertex_odd_mem_boundarySetZero`,
  `Papers.arxiv_2602_19132.bottomVertex_even_mem_boundarySetZero_inter_boundarySetPi`,
  `Papers.arxiv_2602_19132.leftVertex_even_mem_boundarySetPi`
* `Papers.arxiv_2602_19132.s2_upi_even_trig_eq`

## Source correspondence

* `main.tex` (`arXiv:2602.19132v1`), Section 5 (lines 549–561):
  extreme vertices and odd-$N$ reflection symmetry between $U_0$ and $U_\pi$ when $s = 2$.

## Formalization Notes

None.
-/

public section

open Polynomial
open scoped Polynomial

namespace Papers.arxiv_2602_19132

noncomputable section

private lemma cast_choose_two_real (n : ℕ) :
    (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 := by
  have hmul : 2 * n.choose 2 = n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h2 : 2 ∣ (k + k) * (k + k - 1) := dvd_mul_of_dvd_left ⟨k, by omega⟩ _
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' h2
    · have h2 : 2 ∣ (2 * k + 1) * (2 * k + 1 - 1) := dvd_mul_of_dvd_right ⟨k, by omega⟩ _
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' h2
  have hR : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hmul
  linarith

/-- For `2 ≤ N`, `extremalCoeffVec N 2` belongs to `boundarySetZero N 2`. -/
theorem extremalCoeffVec_two_mem_boundarySetZero {N : ℕ} (hN : 2 ≤ N) :
    extremalCoeffVec N 2 ∈ boundarySetZero N 2 := by
  rw [mem_boundarySetZero_iff]
  refine ⟨?_, extremalCoeffVec_mem_unitCircleCoeffSet hN⟩
  have hvec : extremalCoeffVec N 2 = ![extremalCoeffVec N 2 0, extremalCoeffVec N 2 1] := by
    ext i; fin_cases i <;> rfl
  rw [hvec, eval_one_deriv_coeffSpacePoly_two hN]
  have hg1 : extremalCoeffVec N 2 0 = 2 * ((N + 3 : ℕ) : ℝ) / (N : ℝ) := by
    simp only [extremalCoeffVec_apply, extremalGamma_def, Fin.val_zero, zero_add,
      Nat.choose_one_right, Nat.cast_ofNat]
  have hg2 : extremalCoeffVec N 2 1 =
      ((N + 3 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) := by
    simp only [extremalCoeffVec_apply, extremalGamma_def, Fin.val_one, Nat.reduceAdd,
      Nat.choose_self, Nat.cast_one, one_mul]
    rw [show N + 2 + 1 = N + 3 by omega, cast_choose_two_real (N + 3), cast_choose_two_real N,
      show N + 3 - 1 = N + 2 by omega]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNm1 : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN0, hNm1]
  rw [hg1, hg2, Nat.cast_sub (by omega : 1 ≤ N)]
  push_cast
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNm1 : (N : ℝ) - 1 ≠ 0 := by
    have : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at this
  field_simp [hN0, hNm1]
  ring

/-- Odd-$N$ reflection identity for `coeffSpacePoly N 2`:
`(coeffSpacePoly N 2 ![-γ₁, γ₂]).comp (-X) = coeffSpacePoly N 2 ![γ₁, γ₂]`. -/
theorem coeffSpacePoly_two_comp_neg_X_of_odd {N : ℕ} (hodd : Odd N) (γ₁ γ₂ : ℝ) :
    (coeffSpacePoly N 2 ![-γ₁, γ₂]).comp (-Polynomial.X) = coeffSpacePoly N 2 ![γ₁, γ₂] := by
  obtain ⟨m, rfl⟩ := hodd
  have hp3 : (-Polynomial.X : ℝ[X]) ^ (2 * m + 1 + 3) = Polynomial.X ^ (2 * m + 1 + 3) :=
    Even.neg_pow ⟨m + 2, by omega⟩ Polynomial.X
  have hp2 : (-Polynomial.X : ℝ[X]) ^ (2 * m + 1 + 2) = -Polynomial.X ^ (2 * m + 1 + 2) :=
    Odd.neg_pow ⟨m + 1, by omega⟩ Polynomial.X
  have hp1 : (-Polynomial.X : ℝ[X]) ^ (2 * m + 1 + 1) = Polynomial.X ^ (2 * m + 1 + 1) :=
    Even.neg_pow ⟨m + 1, by omega⟩ Polynomial.X
  rw [coeffSpacePoly_two_eq, coeffSpacePoly_two_eq, Polynomial.add_comp, Polynomial.sub_comp,
    Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.sub_comp,
    Polynomial.X_comp, Polynomial.X_pow_comp, Polynomial.X_pow_comp, Polynomial.X_pow_comp,
    Polynomial.X_pow_comp, hp3, hp2, hp1, Polynomial.C_neg]
  ring

/-- For `2 ≤ N` and `Odd N`, `![γ₁, γ₂] ∈ boundarySetPi N 2` iff `![-γ₁, γ₂] ∈ boundarySetZero N 2`.
-/
theorem mem_boundarySetPi_two_iff_mem_boundarySetZero_of_odd {N : ℕ} (hN : 2 ≤ N)
    (hodd : Odd N) (γ : Fin 2 → ℝ) :
    γ ∈ boundarySetPi N 2 ↔ ![-γ 0, γ 1] ∈ boundarySetZero N 2 := by
  have hodd' : Odd (N - 2) := by obtain ⟨m, rfl⟩ := hodd; exact ⟨m - 1, by omega⟩
  have hγ : γ = ![γ 0, γ 1] := by ext i; fin_cases i <;> rfl
  rw [mem_boundarySetPi_iff_odd hN hodd', mem_boundarySetZero_iff_sum hN,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd, pow_one, neg_one_mul,
    neg_one_sq, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    show N + 2 + 1 - 2 * 1 = N + 1 by omega, show N + 2 + 1 - 2 * 2 = N - 1 by omega,
    show N + 2 + 1 = N + 3 by omega]
  have hpoly : AllRootsOnUnitCircle (coeffSpacePoly N 2 γ) ↔
      AllRootsOnUnitCircle (coeffSpacePoly N 2 ![-γ 0, γ 1]) := by
    conv_lhs => rw [hγ, ← coeffSpacePoly_two_comp_neg_X_of_odd hodd (γ 0) (γ 1)]
    exact allRootsOnUnitCircle_comp_neg_X_iff
  have heq : ((N + 3 : ℕ) : ℝ) + (((N + 1 : ℕ) : ℝ) * γ 0 + ((N - 1 : ℕ) : ℝ) * γ 1) = 0 ↔
      -((N + 3 : ℕ) : ℝ) - (-((N + 1 : ℕ) : ℝ) * -γ 0 + ((N - 1 : ℕ) : ℝ) * γ 1) = 0 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hpoly, heq]

/-- For odd `N ≥ 3`, the bottom vertex `![0, -(N + 3) / (N - 1)]` belongs to `boundarySetZero N 2`.
-/
theorem bottomVertex_odd_mem_boundarySetZero {N : ℕ} (hN : 3 ≤ N) (hodd : Odd N) :
    ![(0 : ℝ), -(((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ))] ∈ boundarySetZero N 2 := by
  rw [mem_boundarySetZero_iff, eval_one_deriv_coeffSpacePoly_two (by omega)]
  have hNm1 : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨by field_simp [hNm1]; ring, ?_⟩
  rw [coeffSpacePoly_two_zero_cons_eq_sparseGamma2Poly]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = 2 * m + 3 := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k - 1, by omega⟩
  rw [allRootsOnUnitCircle_sparseGamma2Poly_two_mul_add_three_iff,
    allRootsOnUnitCircle_quadrinomialQ_iff (by omega : 3 ≤ m + 3)]
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hγ₂_eq : -(((2 * m + 3 + 3 : ℕ) : ℝ) / ((2 * m + 3 - 1 : ℕ) : ℝ)) =
      -(((m + 3 : ℕ) : ℝ) / ((m + 3 - 2 : ℕ) : ℝ)) := by
    rw [show 2 * m + 3 + 3 = 2 * (m + 3) by omega,
      show 2 * m + 3 - 1 = 2 * (m + 1) by omega, show m + 3 - 2 = m + 1 by omega]
    push_cast
    field_simp [hm1]
  rw [hγ₂_eq]
  refine ⟨le_rfl, ?_⟩
  have hpos : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) / ((m + 3 - 2 : ℕ) : ℝ) := by
    rw [show m + 3 - 2 = m + 1 by omega]
    positivity
  split_ifs <;> linarith

/-- For even `N ≥ 2`, the intersection vertex `![2 / N, -(N + 2) / N]` belongs to
`boundarySetZero N 2 ∩ boundarySetPi N 2`. -/
theorem bottomVertex_even_mem_boundarySetZero_inter_boundarySetPi {N : ℕ} (hN : 2 ≤ N)
    (heven : Even N) :
    ![2 / (N : ℝ), -(((N + 2 : ℕ) : ℝ) / (N : ℝ))] ∈ boundarySetZero N 2 ∩ boundarySetPi N 2 := by
  let γ₁ : ℝ := 2 / (N : ℝ)
  let γ₂ : ℝ := -(((N + 2 : ℕ) : ℝ) / (N : ℝ))
  let P : ℝ[X] := coeffSpacePoly N 2 ![γ₁, γ₂]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hP0 : P ≠ 0 := by
    dsimp only [P]
    rw [coeffSpacePoly_eq_antisymmetricReciprocalPoly]
    exact antisymmetricReciprocalPoly_ne_zero N 2 (coeffExt_zero 2 _)
  have hP1 : P.derivative.eval 1 = 0 := by
    dsimp only [P]
    rw [eval_one_deriv_coeffSpacePoly_two hN, Nat.cast_sub (by omega : 1 ≤ N)]
    dsimp only [γ₁, γ₂]
    push_cast
    field_simp [hN0]
    ring
  have hPn1_eq : 1 + γ₁ + γ₂ = 0 := by
    dsimp only [γ₁, γ₂]
    push_cast
    field_simp [hN0]
    ring
  have hPn1 : P.derivative.eval (-1) = 0 := by
    dsimp only [P]
    rw [eval_neg_one_deriv_coeffSpacePoly_two_of_even hN heven, hPn1_eq, mul_zero]
  have hm1 : 3 ≤ (P.map (algebraMap ℝ ℂ)).rootMultiplicity 1 :=
    three_le_rootMultiplicity_one_coeffSpacePoly_two hN γ₁ γ₂ hP1
  have hmn1 : 2 ≤ (P.map (algebraMap ℝ ℂ)).rootMultiplicity (-1) := by
    have hPC0 : P.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hP0
    have hr0 : (P.map (algebraMap ℝ ℂ)).IsRoot (-1) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, Polynomial.aeval_def,
        show (-1 : ℂ) = algebraMap ℝ ℂ (-1) by simp, Polynomial.eval₂_hom,
        eval_neg_one_coeffSpacePoly_two_of_even heven, hPn1_eq, mul_zero, map_zero]
    have hr1 : (P.map (algebraMap ℝ ℂ)).derivative.IsRoot (-1) := by
      rw [Polynomial.derivative_map, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap,
        Polynomial.aeval_def, show (-1 : ℂ) = algebraMap ℝ ℂ (-1) by simp, Polynomial.eval₂_hom,
        hPn1, map_zero]
    exact (Polynomial.one_lt_rootMultiplicity_iff_isRoot hPC0).mpr ⟨hr0, hr1⟩
  have hcircle : AllRootsOnUnitCircle P := by
    obtain ⟨m, hm⟩ := heven
    by_cases hm1' : m ≤ 1
    · have hN2 : N = 2 := by omega
      subst hN2
      exact allRootsOnUnitCircle_coeffSpacePoly_two_of_trigSinSum_roots γ₁ γ₂ hm1 hmn1
        (u := Fin.elim0) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) (by omega)
    · have hm_ge : 2 ≤ m := by omega
      obtain ⟨k0, rfl⟩ : ∃ k0, m = k0 + 1 := ⟨m - 1, by omega⟩
      have hN_eq : N = 2 * k0 + 2 := by omega
      let S : ℝ → ℝ := fun t ↦ trigSinSum N 2 (coeffExt 2 ![γ₁, γ₂]) t
      have hS_cont : Continuous S := continuous_trigSinSum N 2 (coeffExt 2 ![γ₁, γ₂])
      have hS_id : ∀ θ : ℝ, (N : ℝ) * S (2 * θ) =
          4 * Real.cos θ * (((N + 1 : ℕ) : ℝ) * Real.sin θ * Real.cos (((N + 1 : ℕ) : ℝ) * θ) -
            Real.cos θ * Real.sin (((N + 1 : ℕ) : ℝ) * θ)) := by
        intro θ
        dsimp only [S]
        rw [trigSinSum_two_eq (by omega : 1 ≤ N)]
        have h3 : (((N + 3 : ℕ) : ℝ) / 2) * (2 * θ) = ((N + 1 : ℕ) : ℝ) * θ + 2 * θ := by
          push_cast; ring
        have h1 : (((N + 1 : ℕ) : ℝ) / 2) * (2 * θ) = ((N + 1 : ℕ) : ℝ) * θ := by push_cast; ring
        have h0 : (((N - 1 : ℕ) : ℝ) / 2) * (2 * θ) = ((N + 1 : ℕ) : ℝ) * θ - 2 * θ := by
          rw [Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; ring
        rw [h3, h1, h0, Real.sin_add, Real.sin_sub, Real.sin_two_mul, Real.cos_two_mul]
        dsimp only [γ₁, γ₂]
        push_cast
        field_simp [hN0]
        ring
      let t : Fin (k0 + 1) → ℝ :=
        fun i ↦ 2 * ((i.val + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)
      have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have ht_strict : StrictMono t := by
        intro i j hij
        dsimp only [t]
        gcongr
        exact hij
      have ht_lo : 0 ≤ t 0 := by dsimp only [t]; positivity
      have ht_hi : t ⟨k0, Nat.lt_succ_self k0⟩ ≤ Real.pi := by
        dsimp only [t]
        rw [div_le_iff₀ hN1pos]
        have hle : 2 * ((k0 + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * (k0 + 1) ≤ N + 1)
        nlinarith [Real.pi_pos]
      have ht_sign : ∀ i : Fin (k0 + 1), 0 < (-1 : ℝ) * (-1 : ℝ) ^ i.val * S (t i) := by
        intro i
        let θ : ℝ := ((i.val + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)
        have hti : t i = 2 * θ := by dsimp only [t, θ]; ring
        have hθ_mem : θ ∈ Set.Ioo 0 (Real.pi / 2) := by
          refine ⟨div_pos (mul_pos (by positivity) Real.pi_pos) hN1pos, ?_⟩
          rw [div_lt_div_iff₀ hN1pos zero_lt_two]
          have hlt : 2 * ((i.val + 1 : ℕ) : ℝ) < ((N + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 2 * (i.val + 1) < N + 1)
          nlinarith [Real.pi_pos]
        have harg : ((N + 1 : ℕ) : ℝ) * θ = ((i.val + 1 : ℕ) : ℝ) * Real.pi := by
          dsimp only [θ]; field_simp [hN1pos.ne']
        have hmul_eq : (N : ℝ) * S (t i) =
            4 * ((N + 1 : ℕ) : ℝ) * Real.cos θ * Real.sin θ * (-1 : ℝ) ^ (i.val + 1) := by
          rw [hti, hS_id θ, harg, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
          ring
        have hsin_pos : 0 < Real.sin θ :=
          Real.sin_pos_of_pos_of_lt_pi hθ_mem.1 (hθ_mem.2.trans (half_lt_self Real.pi_pos))
        have hcos_pos : 0 < Real.cos θ :=
          Real.cos_pos_of_mem_Ioo ⟨hθ_mem.1.trans' (neg_lt_zero.mpr (half_pos Real.pi_pos)),
            hθ_mem.2⟩
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsign_N : 0 < (N : ℝ) * ((-1 : ℝ) * (-1 : ℝ) ^ i.val * S (t i)) := by
          have hpow : (-1 : ℝ) * (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ (i.val + 1) = 1 := by
            rw [← pow_succ', ← pow_add, ← two_mul, (even_two_mul (i.val + 1)).neg_one_pow]
          have heq : (N : ℝ) * ((-1 : ℝ) * (-1 : ℝ) ^ i.val * S (t i)) =
              4 * ((N + 1 : ℕ) : ℝ) * Real.cos θ * Real.sin θ := by
            calc (N : ℝ) * ((-1 : ℝ) * (-1 : ℝ) ^ i.val * S (t i))
              _ = (-1 : ℝ) * (-1 : ℝ) ^ i.val * ((N : ℝ) * S (t i)) := by ring
              _ = (4 * ((N + 1 : ℕ) : ℝ) * Real.cos θ * Real.sin θ) *
                    ((-1 : ℝ) * (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ (i.val + 1)) := by
                    rw [hmul_eq]; ring
              _ = 4 * ((N + 1 : ℕ) : ℝ) * Real.cos θ * Real.sin θ := by rw [hpow, mul_one]
          rw [heq]
          positivity
        exact pos_of_mul_pos_right hsign_N hN_pos.le
      obtain ⟨u, hu_mem, hu_inj⟩ :=
        exists_roots_of_alternating_chain hS_cont t ht_strict ht_lo ht_hi (-1) ht_sign
      exact allRootsOnUnitCircle_coeffSpacePoly_two_of_trigSinSum_roots γ₁ γ₂ hm1 hmn1 hu_mem
        hu_inj (by omega)
  exact ⟨⟨hP1, hcircle⟩, ⟨hPn1, hcircle⟩⟩

/-- Trigonometric reduction on the even-$N$ $U_\pi$ line $\gamma_2 = -\gamma_1 - 1$
(`N = 2 * m + 2`, `1 ≤ N`):
$(-1)^m S(\pi - 2\theta) = -2\sin\theta(2\cos\theta\sin((N+1)\theta) + \gamma_1\sin(N\theta))$. -/
theorem s2_upi_even_trig_eq {N m : ℕ} (hm : N = 2 * m + 2) (γ₁ θ : ℝ) :
    (-1 : ℝ) ^ m * trigSinSum N 2 (coeffExt 2 ![γ₁, -γ₁ - 1]) (Real.pi - 2 * θ) =
      -2 * Real.sin θ *
        (2 * Real.cos θ * Real.sin (((N + 1 : ℕ) : ℝ) * θ) + γ₁ * Real.sin ((N : ℝ) * θ)) := by
  rw [trigSinSum_two_eq (by omega : 1 ≤ N), hm]
  have ha : (((2 * m + 2 + 3 : ℕ) : ℝ) / 2) * (Real.pi - 2 * θ) =
      ((m + 2 : ℕ) : ℝ) * Real.pi + Real.pi / 2 - ((2 * m + 2 + 3 : ℕ) : ℝ) * θ := by
    push_cast; ring
  have hb : (((2 * m + 2 + 1 : ℕ) : ℝ) / 2) * (Real.pi - 2 * θ) =
      ((m + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 - ((2 * m + 2 + 1 : ℕ) : ℝ) * θ := by
    push_cast; ring
  have hc : (((2 * m + 2 - 1 : ℕ) : ℝ) / 2) * (Real.pi - 2 * θ) =
      (m : ℝ) * Real.pi + Real.pi / 2 - ((2 * m + 2 - 1 : ℕ) : ℝ) * θ := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m + 2)]; push_cast; ring
  have hsin_shift (k : ℕ) (x : ℝ) :
      Real.sin ((k : ℝ) * Real.pi + Real.pi / 2 - x) = (-1 : ℝ) ^ k * Real.cos x := by
    rw [Real.sin_sub, Real.sin_add, Real.cos_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi,
      Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  rw [ha, hb, hc, hsin_shift (m + 2), hsin_shift (m + 1), hsin_shift m]
  have hp2 : (-1 : ℝ) ^ (m + 2) = (-1 : ℝ) ^ m := by rw [pow_add]; norm_num
  have hp1 : (-1 : ℝ) ^ (m + 1) = -(-1 : ℝ) ^ m := by rw [pow_succ]; ring
  have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, (even_two_mul m).neg_one_pow]
  have hr1 : ((2 * m + 2 + 3 : ℕ) : ℝ) * θ = ((2 * m + 2 + 1 : ℕ) : ℝ) * θ + 2 * θ := by
    push_cast; ring
  have hr2 : ((2 * m + 2 - 1 : ℕ) : ℝ) * θ = ((2 * m + 2 + 1 : ℕ) : ℝ) * θ - 2 * θ := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m + 2)]; push_cast; ring
  have hr3 : ((2 * m + 2 + 1 : ℕ) : ℝ) * θ = ((2 * m + 2 : ℕ) : ℝ) * θ + θ := by
    push_cast; ring
  have hr4 : ((2 * m + 2 - 1 : ℕ) : ℝ) * θ = ((2 * m + 2 : ℕ) : ℝ) * θ - θ := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m + 2)]; push_cast; ring
  have hdiff1 : Real.cos (((2 * m + 2 + 3 : ℕ) : ℝ) * θ) -
      Real.cos (((2 * m + 2 - 1 : ℕ) : ℝ) * θ) =
      -4 * Real.sin θ * Real.cos θ * Real.sin (((2 * m + 2 + 1 : ℕ) : ℝ) * θ) := by
    rw [hr1, hr2, Real.cos_add, Real.cos_sub, Real.sin_two_mul]
    ring
  have hdiff2 : Real.cos (((2 * m + 2 + 1 : ℕ) : ℝ) * θ) -
      Real.cos (((2 * m + 2 - 1 : ℕ) : ℝ) * θ) =
      -2 * Real.sin θ * Real.sin (((2 * m + 2 : ℕ) : ℝ) * θ) := by
    rw [hr3, hr4, Real.cos_add, Real.cos_sub]
    ring
  rw [hp2, hp1]
  calc (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * Real.cos (((2 * m + 2 + 3 : ℕ) : ℝ) * θ) -
        γ₁ * (-(-1 : ℝ) ^ m * Real.cos (((2 * m + 2 + 1 : ℕ) : ℝ) * θ)) +
        (-γ₁ - 1) * ((-1 : ℝ) ^ m * Real.cos (((2 * m + 2 - 1 : ℕ) : ℝ) * θ)))
    _ = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
          ((Real.cos (((2 * m + 2 + 3 : ℕ) : ℝ) * θ) -
            Real.cos (((2 * m + 2 - 1 : ℕ) : ℝ) * θ)) +
            γ₁ * (Real.cos (((2 * m + 2 + 1 : ℕ) : ℝ) * θ) -
              Real.cos (((2 * m + 2 - 1 : ℕ) : ℝ) * θ))) := by ring
    _ = 1 * (-4 * Real.sin θ * Real.cos θ * Real.sin (((2 * m + 2 + 1 : ℕ) : ℝ) * θ) +
          γ₁ * (-2 * Real.sin θ * Real.sin (((2 * m + 2 : ℕ) : ℝ) * θ))) := by
        rw [hsq, hdiff1, hdiff2]
    _ = -2 * Real.sin θ * (2 * Real.cos θ * Real.sin (((2 * m + 2 + 1 : ℕ) : ℝ) * θ) +
          γ₁ * Real.sin (((2 * m + 2 : ℕ) : ℝ) * θ)) := by ring

/-- For even `N ≥ 2`, the left vertex `![-2 * (N + 1) / N, (N + 2) / N]` belongs to
`boundarySetPi N 2`. -/
theorem leftVertex_even_mem_boundarySetPi {N : ℕ} (hN : 2 ≤ N) (heven : Even N) :
    ![-2 * ((N + 1 : ℕ) : ℝ) / (N : ℝ), ((N + 2 : ℕ) : ℝ) / (N : ℝ)] ∈ boundarySetPi N 2 := by
  let γ₁ : ℝ := -2 * ((N + 1 : ℕ) : ℝ) / (N : ℝ)
  let γ₂ : ℝ := ((N + 2 : ℕ) : ℝ) / (N : ℝ)
  let P : ℝ[X] := coeffSpacePoly N 2 ![γ₁, γ₂]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hγ₂_eq : γ₂ = -γ₁ - 1 := by
    dsimp only [γ₁, γ₂]
    push_cast
    field_simp [hN0]
    ring
  have hsum_eq : 1 + γ₁ + γ₂ = 0 := by linarith
  have hPn1 : P.derivative.eval (-1) = 0 := by
    dsimp only [P]
    rw [eval_neg_one_deriv_coeffSpacePoly_two_of_even hN heven, hsum_eq, mul_zero]
  refine ⟨hPn1, ?_⟩
  obtain ⟨m, hm⟩ := heven
  by_cases hm1' : m ≤ 1
  · have hN2 : N = 2 := by omega
    subst hN2
    have hP_fac : P = (1 - Polynomial.X) * (1 + Polynomial.X) ^ 4 := by
      dsimp only [P, γ₁, γ₂]
      rw [coeffSpacePoly_two_eq]
      norm_num [Polynomial.C_ofNat]
      ring
    change AllRootsOnUnitCircle P
    rw [hP_fac]
    simpa using (allRootsOnUnitCircle_one_sub_X_pow 1).mul (allRootsOnUnitCircle_one_add_X_pow 4)
  · have hm_ge : 2 ≤ m := by omega
    obtain ⟨k0, rfl⟩ : ∃ k0, m = k0 + 1 := ⟨m - 1, by omega⟩
    have hN4 : 4 ≤ N := by omega
    have hN_eq : N = 2 * k0 + 2 := by omega
    have hk0_pos : 1 ≤ k0 := by omega
    have hP0 : P ≠ 0 := by
      dsimp only [P]
      rw [coeffSpacePoly_eq_antisymmetricReciprocalPoly]
      exact antisymmetricReciprocalPoly_ne_zero N 2 (coeffExt_zero 2 _)
    have hm1 : 1 ≤ (P.map (algebraMap ℝ ℂ)).rootMultiplicity 1 := by
      refine (Polynomial.rootMultiplicity_pos (Polynomial.map_ne_zero hP0)).mpr ?_
      rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, Polynomial.aeval_def,
        show (1 : ℂ) = algebraMap ℝ ℂ 1 by simp, Polynomial.eval₂_hom]
      dsimp only [P]
      rw [eval_one_coeffSpacePoly, map_zero]
    have hmn1 : 4 ≤ (P.map (algebraMap ℝ ℂ)).rootMultiplicity (-1) := by
      simpa using four_le_rootMultiplicity_of_eval_eq_zero hP0 (-1)
        (by
          dsimp only [P]
          rw [eval_neg_one_coeffSpacePoly_two_of_even ⟨k0 + 1, hm⟩, hsum_eq, mul_zero])
        hPn1
        (by
          dsimp only [P]
          rw [hγ₂_eq, eval_double_deriv_neg_one_coeffSpacePoly_two_of_even hN ⟨k0 + 1, hm⟩]
          dsimp only [γ₁]
          push_cast
          field_simp [hN0]
          ring)
        (eval_triple_deriv_neg_one_leftVertex_of_even hN4 ⟨k0 + 1, hm⟩)
    let S : ℝ → ℝ := fun t ↦ trigSinSum N 2 (coeffExt 2 ![γ₁, γ₂]) t
    have hS_eq : ∀ t, S t = trigSinSum N 2 (coeffExt 2 ![γ₁, -γ₁ - 1]) t := fun t ↦ by
      dsimp only [S]; rw [hγ₂_eq]
    have hS_cont : Continuous S := continuous_trigSinSum N 2 (coeffExt 2 ![γ₁, γ₂])
    let x : Fin k0 → ℝ :=
      fun i ↦ Real.pi - 2 * ((k0 - i.val : ℕ) : ℝ) * Real.pi / (N : ℝ)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hx_mem : ∀ i : Fin k0, x i ∈ Set.Ioo 0 Real.pi := fun i ↦ by
      have hhi : 2 * ((k0 - i.val : ℕ) : ℝ) * Real.pi / (N : ℝ) < Real.pi := by
        rw [div_lt_iff₀ hNpos]
        have hlt : 2 * ((k0 - i.val : ℕ) : ℝ) < (N : ℝ) := by
          exact_mod_cast (by omega : 2 * (k0 - i.val) < N)
        nlinarith [Real.pi_pos]
      have hlo : 0 < 2 * ((k0 - i.val : ℕ) : ℝ) * Real.pi / (N : ℝ) := by
        refine div_pos (mul_pos (mul_pos zero_lt_two ?_) Real.pi_pos) hNpos
        exact_mod_cast (by omega : 0 < k0 - i.val)
      exact ⟨by dsimp only [x]; linarith, by dsimp only [x]; linarith⟩
    have hx_strict : StrictMono x := by
      intro i j hij
      have hlt : (k0 - j.val : ℕ) < (k0 - i.val : ℕ) := by
        simp only [Fin.lt_def] at hij; omega
      have hltR : ((k0 - j.val : ℕ) : ℝ) < ((k0 - i.val : ℕ) : ℝ) := by exact_mod_cast hlt
      dsimp only [x]
      have hdiv : 2 * ((k0 - j.val : ℕ) : ℝ) * Real.pi / (N : ℝ) <
          2 * ((k0 - i.val : ℕ) : ℝ) * Real.pi / (N : ℝ) := by
        gcongr
      linarith
    have hx_sign : ∀ i : Fin k0, 0 < (-1 : ℝ) ^ (i.val + 1) * S (x i) := by
      intro i
      let θ : ℝ := ((k0 - i.val : ℕ) : ℝ) * Real.pi / (N : ℝ)
      have hxi : x i = Real.pi - 2 * θ := by dsimp only [x, θ]; ring
      have hθ_mem : θ ∈ Set.Ioo 0 (Real.pi / 2) := by
        refine ⟨div_pos (mul_pos (by exact_mod_cast (by omega : 0 < k0 - i.val))
          Real.pi_pos) hNpos, ?_⟩
        rw [div_lt_div_iff₀ hNpos zero_lt_two]
        have hlt : 2 * ((k0 - i.val : ℕ) : ℝ) < (N : ℝ) := by
          exact_mod_cast (by omega : 2 * (k0 - i.val) < N)
        nlinarith [Real.pi_pos]
      have hNθ : (N : ℝ) * θ = ((k0 - i.val : ℕ) : ℝ) * Real.pi := by
        dsimp only [θ]; field_simp [hN0]
      have hN1θ : ((N + 1 : ℕ) : ℝ) * θ = ((k0 - i.val : ℕ) : ℝ) * Real.pi + θ := by
        rw [show ((N + 1 : ℕ) : ℝ) * θ = (N : ℝ) * θ + θ by push_cast; ring, hNθ]
      have hS_xi : (-1 : ℝ) ^ k0 * S (x i) =
          -4 * Real.sin θ ^ 2 * Real.cos θ * (-1 : ℝ) ^ (k0 - i.val) := by
        rw [hS_eq, hxi, s2_upi_even_trig_eq hN_eq γ₁ θ, hNθ, hN1θ,
          Real.sin_nat_mul_pi, mul_zero, add_zero, Real.sin_add, Real.sin_nat_mul_pi,
          Real.cos_nat_mul_pi]
        ring
      have hpow : (-1 : ℝ) ^ (i.val + 1) * (-1 : ℝ) ^ k0 * (-1 : ℝ) ^ (k0 - i.val) *
          (-1 : ℝ) = 1 := by
        have h1 : i.val + 1 + k0 + (k0 - i.val) + 1 = 2 * (k0 + 1) := by omega
        calc (-1 : ℝ) ^ (i.val + 1) * (-1 : ℝ) ^ k0 * (-1 : ℝ) ^ (k0 - i.val) * (-1 : ℝ)
          _ = (-1 : ℝ) ^ (i.val + 1 + k0 + (k0 - i.val) + 1) := by
              rw [pow_add, pow_add, pow_succ]; ring
          _ = (-1 : ℝ) ^ (2 * (k0 + 1)) := by rw [h1]
          _ = 1 := (even_two_mul (k0 + 1)).neg_one_pow
      have hk_sq : (-1 : ℝ) ^ k0 * (-1 : ℝ) ^ k0 = 1 := by
        rw [← pow_add, ← two_mul, (even_two_mul k0).neg_one_pow]
      have hcalc : (-1 : ℝ) ^ (i.val + 1) * S (x i) = 4 * Real.sin θ ^ 2 * Real.cos θ := by
        calc (-1 : ℝ) ^ (i.val + 1) * S (x i)
          _ = ((-1 : ℝ) ^ k0 * (-1 : ℝ) ^ k0) *
                ((-1 : ℝ) ^ (i.val + 1) * S (x i)) := by rw [hk_sq, one_mul]
          _ = (-1 : ℝ) ^ (i.val + 1) * (-1 : ℝ) ^ k0 *
                ((-1 : ℝ) ^ k0 * S (x i)) := by ring
          _ = (4 * Real.sin θ ^ 2 * Real.cos θ) *
                ((-1 : ℝ) ^ (i.val + 1) * (-1 : ℝ) ^ k0 *
                  (-1 : ℝ) ^ (k0 - i.val) * (-1 : ℝ)) := by rw [hS_xi]; ring
          _ = 4 * Real.sin θ ^ 2 * Real.cos θ := by rw [hpow, mul_one]
      rw [hcalc]
      have hsin_pos : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ_mem.1 (hθ_mem.2.trans (half_lt_self Real.pi_pos))
      have hcos_pos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨hθ_mem.1.trans' (neg_lt_zero.mpr (half_pos Real.pi_pos)),
          hθ_mem.2⟩
      positivity
    obtain ⟨hd1, _, _⟩ := s2_trig_derivs (by omega : 1 ≤ N) γ₁ γ₂
    have hS0 : S 0 = 0 := by dsimp only [S]; rw [trigSinSum_two_eq (by omega)]; simp
    have hd0_eq : ((N + 3 : ℕ) : ℝ) / 2 * Real.cos (((N + 3 : ℕ) : ℝ) / 2 * 0) -
        γ₁ * (((N + 1 : ℕ) : ℝ) / 2) * Real.cos (((N + 1 : ℕ) : ℝ) / 2 * 0) +
        γ₂ * (((N - 1 : ℕ) : ℝ) / 2) * Real.cos (((N - 1 : ℕ) : ℝ) / 2 * 0) =
        2 * ((N + 2 : ℕ) : ℝ) := by
      simp only [mul_zero, Real.cos_zero, mul_one]
      rw [Nat.cast_sub (by omega : 1 ≤ N)]
      dsimp only [γ₁, γ₂]
      push_cast
      field_simp [hN0]
      ring
    have hd0_pos : 0 < ((N + 3 : ℕ) : ℝ) / 2 * Real.cos (((N + 3 : ℕ) : ℝ) / 2 * 0) -
        γ₁ * (((N + 1 : ℕ) : ℝ) / 2) * Real.cos (((N + 1 : ℕ) : ℝ) / 2 * 0) +
        γ₂ * (((N - 1 : ℕ) : ℝ) / 2) * Real.cos (((N - 1 : ℕ) : ℝ) / 2 * 0) := by
      rw [hd0_eq]; positivity
    obtain ⟨a, ha_mem, ha_pos⟩ :=
      exists_pos_Ioo_of_hasDerivAt_pos_zero (hx_mem ⟨0, hk0_pos⟩).1 hS0 (hd1 0) hd0_pos
    let y : Fin (k0 + 1) → ℝ := fun i ↦ if h0 : i.val = 0 then a else x ⟨i.val - 1, by omega⟩
    have hy_strict : StrictMono y := by
      intro i j hij
      dsimp only [y]
      have hlt : i.val < j.val := hij
      by_cases hi0 : i.val = 0
      · have hj0 : j.val ≠ 0 := by omega
        rw [dite_eq_left hi0, dite_eq_right hj0]
        have hle : x ⟨0, hk0_pos⟩ ≤ x ⟨j.val - 1, by omega⟩ :=
          hx_strict.monotone (Fin.le_def.mpr (Nat.zero_le _))
        exact ha_mem.2.trans_le hle
      · have hj0 : j.val ≠ 0 := by omega
        rw [dite_eq_right hi0, dite_eq_right hj0]
        exact hx_strict (by simp only [Fin.lt_def]; omega)
    have hy_lo : 0 ≤ y 0 := by simp only [y, Fin.val_zero, ↓reduceDIte]; exact ha_mem.1.le
    have hy_hi : y ⟨k0, Nat.lt_succ_self k0⟩ ≤ Real.pi := by
      simp only [y, show k0 ≠ 0 by omega, ↓reduceDIte]
      exact (hx_mem ⟨k0 - 1, by omega⟩).2.le
    have hy_sign : ∀ i : Fin (k0 + 1), 0 < (1 : ℝ) * (-1 : ℝ) ^ i.val * S (y i) := by
      intro i
      dsimp only [y]
      by_cases h0 : i.val = 0
      · rw [dite_eq_left h0, h0, pow_zero, mul_one, one_mul]; exact ha_pos
      · rw [dite_eq_right h0, one_mul]
        let j : Fin k0 := ⟨i.val - 1, by omega⟩
        have hpow_eq : (-1 : ℝ) ^ i.val = (-1 : ℝ) ^ (j.val + 1) := by
          congr 1; simp only [j]; omega
        rw [hpow_eq]
        exact hx_sign j
    obtain ⟨u, hu_mem, hu_inj⟩ :=
      exists_roots_of_alternating_chain hS_cont y hy_strict hy_lo hy_hi 1 hy_sign
    exact allRootsOnUnitCircle_coeffSpacePoly_two_of_trigSinSum_roots γ₁ γ₂ hm1 hmn1 hu_mem
      hu_inj (by omega)

end

end Papers.arxiv_2602_19132
