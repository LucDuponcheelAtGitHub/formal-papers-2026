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

public import Papers.arxiv_2602_19132.S2VerticesAndReflections

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Case $s = 2$ Even-$N$ Linear Boundary Slice $U_\pi$

This module formalizes the complete characterization of the Section 5 $s = 2$ boundary slice
$U_\pi$ for every even $N \ge 2$ (`main.tex` lines 557–560) from Dmitrishin, Gray, and Stokolos,
*Reciprocal Polynomials with Zeros on the Unit Circle and Derivatives of Chebyshev Polynomials of
the Second Kind* (`arXiv:2602.19132v1`), proved in Lean with standard axioms:

* `mem_boundarySetPi_two_iff_of_even`: $\gamma \in U_\pi$ if and only if $\gamma_2 = -\gamma_1 - 1$
  and $-2\frac{N+1}{N} \le \gamma_1 \le \frac{2}{N}$.

## Main declarations

* `Papers.arxiv_2602_19132.mem_boundarySetPi_two_iff_of_even`

## Source correspondence

* `main.tex` (`arXiv:2602.19132v1`), Section 5 (lines 557–560):
  even-$N$ characterization of $U_\pi$ for $s = 2$.

## Formalization Notes

None.
-/

public section

open Polynomial
open scoped Polynomial

namespace Papers.arxiv_2602_19132

noncomputable section

private lemma s2_upi_even_near_zero_pos {N : ℕ} (hN : 2 ≤ N) {γ₁ b : ℝ} (hb : 0 < b)
    (hhi : γ₁ < 2 / (N : ℝ)) :
    ∃ a ∈ Set.Ioo 0 b, 0 < trigSinSum N 2 (coeffExt 2 ![γ₁, -γ₁ - 1]) a := by
  let S : ℝ → ℝ := fun t ↦ trigSinSum N 2 (coeffExt 2 ![γ₁, -γ₁ - 1]) t
  obtain ⟨hd1, _, _⟩ := s2_trig_derivs (by omega : 1 ≤ N) γ₁ (-γ₁ - 1)
  have hS0 : S 0 = 0 := by dsimp only [S]; rw [trigSinSum_two_eq (by omega)]; simp
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd0_eq : ((N + 3 : ℕ) : ℝ) / 2 * Real.cos (((N + 3 : ℕ) : ℝ) / 2 * 0) -
      γ₁ * (((N + 1 : ℕ) : ℝ) / 2) * Real.cos (((N + 1 : ℕ) : ℝ) / 2 * 0) +
      (-γ₁ - 1) * (((N - 1 : ℕ) : ℝ) / 2) * Real.cos (((N - 1 : ℕ) : ℝ) / 2 * 0) =
      2 - (N : ℝ) * γ₁ := by
    simp only [mul_zero, Real.cos_zero, mul_one]
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast
    ring
  have hlt : (N : ℝ) * γ₁ < 2 := by rw [mul_comm]; exact (lt_div_iff₀ hNpos).mp hhi
  have hd0_pos : 0 < ((N + 3 : ℕ) : ℝ) / 2 * Real.cos (((N + 3 : ℕ) : ℝ) / 2 * 0) -
      γ₁ * (((N + 1 : ℕ) : ℝ) / 2) * Real.cos (((N + 1 : ℕ) : ℝ) / 2 * 0) +
      (-γ₁ - 1) * (((N - 1 : ℕ) : ℝ) / 2) * Real.cos (((N - 1 : ℕ) : ℝ) / 2 * 0) := by
    rw [hd0_eq]; linarith
  exact exists_pos_Ioo_of_hasDerivAt_pos_zero hb hS0 (hd1 0) hd0_pos

private lemma s2_upi_even_near_pi_sign {N m : ℕ} (hm : N = 2 * m + 2) {γ₁ b : ℝ}
    (hb : b < Real.pi) (hlo : -2 * ((N + 1 : ℕ) : ℝ) / (N : ℝ) < γ₁) :
    ∃ c ∈ Set.Ioo b Real.pi,
      0 < (-1 : ℝ) ^ (m + 1) * trigSinSum N 2 (coeffExt 2 ![γ₁, -γ₁ - 1]) c := by
  let g : ℝ → ℝ := fun θ ↦
    2 * Real.cos θ * Real.sin (((N + 1 : ℕ) : ℝ) * θ) + γ₁ * Real.sin ((N : ℝ) * θ)
  have hg0 : g 0 = 0 := by simp [g]
  have hg_deriv0 : HasDerivAt g (2 * ((N + 1 : ℕ) : ℝ) + (N : ℝ) * γ₁) 0 := by
    have h1 := ((Real.hasDerivAt_cos 0).const_mul 2).mul
      ((Real.hasDerivAt_sin (((N + 1 : ℕ) : ℝ) * 0)).comp 0
        (by simpa using (hasDerivAt_id 0).const_mul ((N + 1 : ℕ) : ℝ)))
    have h2 := ((Real.hasDerivAt_sin ((N : ℝ) * 0)).comp 0
      (by simpa using (hasDerivAt_id 0).const_mul (N : ℝ))).const_mul γ₁
    convert h1.add h2 using 1
    · ext θ; simp only [g, Pi.add_apply, Pi.mul_apply, Function.comp_apply]
    · simp; ring
  have hNpos : (0 : ℝ) < (N : ℝ) := by rw [hm]; positivity
  have hgt : -2 * ((N + 1 : ℕ) : ℝ) < (N : ℝ) * γ₁ := by
    rw [mul_comm (N : ℝ) γ₁]; exact (div_lt_iff₀ hNpos).mp hlo
  have hd_pos : 0 < 2 * ((N + 1 : ℕ) : ℝ) + (N : ℝ) * γ₁ := by linarith
  let θhi : ℝ := min (Real.pi / 2) ((Real.pi - max b 0) / 2)
  have hb_lt : max b 0 < Real.pi := max_lt hb Real.pi_pos
  have hθhi_pos : 0 < θhi := lt_min (half_pos Real.pi_pos) (half_pos (sub_pos.mpr hb_lt))
  obtain ⟨θ, hθ_mem, hg_pos⟩ :=
    exists_pos_Ioo_of_hasDerivAt_pos_zero hθhi_pos hg0 hg_deriv0 hd_pos
  have hθ_lt_half : θ < Real.pi / 2 := hθ_mem.2.trans_le (min_le_left _ _)
  have hθ_lt_b : θ < (Real.pi - max b 0) / 2 := hθ_mem.2.trans_le (min_le_right _ _)
  let c : ℝ := Real.pi - 2 * θ
  have hc_gt : b < c := by
    have h1 : max b 0 < c := by dsimp only [c]; linarith
    exact (le_max_left b 0).trans_lt h1
  have hc_lt : c < Real.pi := by dsimp only [c]; linarith [hθ_mem.1]
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_mem.1 (hθ_lt_half.trans (half_lt_self Real.pi_pos))
  have hS_eq := s2_upi_even_trig_eq hm γ₁ θ
  have hprod : (-1 : ℝ) ^ (m + 1) * trigSinSum N 2 (coeffExt 2 ![γ₁, -γ₁ - 1]) c =
      2 * Real.sin θ * g θ := by
    calc (-1 : ℝ) ^ (m + 1) * trigSinSum N 2 (coeffExt 2 ![γ₁, -γ₁ - 1]) c
      _ = -((-1 : ℝ) ^ m * trigSinSum N 2 (coeffExt 2 ![γ₁, -γ₁ - 1]) (Real.pi - 2 * θ)) := by
          rw [pow_succ]; dsimp only [c]; ring
      _ = 2 * Real.sin θ * g θ := by rw [hS_eq]; dsimp only [g]; ring
  refine ⟨c, ⟨hc_gt, hc_lt⟩, ?_⟩
  rw [hprod]
  positivity

/-- Complete characterization of `boundarySetPi N 2` for every even `N ≥ 2`:
$\gamma \in U_\pi \iff \gamma_2 = -\gamma_1 - 1$ and
$-2\frac{N+1}{N} \le \gamma_1 \le \frac{2}{N}$. -/
theorem mem_boundarySetPi_two_iff_of_even {N : ℕ} (hN : 2 ≤ N) (heven : Even N)
    (γ : Fin 2 → ℝ) :
    γ ∈ boundarySetPi N 2 ↔
      γ 1 = -γ 0 - 1 ∧
      -2 * ((N + 1 : ℕ) : ℝ) / (N : ℝ) ≤ γ 0 ∧ γ 0 ≤ 2 / (N : ℝ) := by
  have hγ : γ = ![γ 0, γ 1] := by ext i; fin_cases i <;> rfl
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hline : (coeffSpacePoly N 2 ![γ 0, γ 1]).derivative.eval (-1) = 0 ↔ γ 1 = -γ 0 - 1 := by
    rw [eval_neg_one_deriv_coeffSpacePoly_two_of_even hN heven]
    have hne : -((N + 3 : ℕ) : ℝ) ≠ 0 := neg_ne_zero.mpr (by positivity)
    rw [mul_eq_zero, or_iff_right hne]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  constructor
  · intro hmem
    rw [mem_boundarySetPi_iff, hγ] at hmem
    rcases hmem with ⟨hPn1, hcircle⟩
    have hline_eq := hline.mp hPn1
    have h0 : 0 < (coeffSpacePoly N 2 ![γ 0, γ 1]).eval 0 := by
      rw [eval_zero_coeffSpacePoly_two]; norm_num
    refine ⟨hline_eq, ?_, ?_⟩
    · have hn1 : (coeffSpacePoly N 2 ![γ 0, γ 1]).eval (-1) = 0 := by
        rw [eval_neg_one_coeffSpacePoly_two_of_even heven, hline_eq]; ring
      have hd2 := second_deriv_eval_neg_one_nonneg_of_double_root h0 hcircle hn1 hPn1
      rw [hline_eq, eval_double_deriv_neg_one_coeffSpacePoly_two_of_even hN heven] at hd2
      have hge : -2 * ((N + 1 : ℕ) : ℝ) ≤ γ 0 * (N : ℝ) := by linarith
      exact (div_le_iff₀ hNpos).mpr hge
    · have h1 : (coeffSpacePoly N 2 ![γ 0, γ 1]).eval 1 = 0 := eval_one_coeffSpacePoly N 2 _
      have hd1 := deriv_eval_one_nonpos_of_root h0 hcircle h1
      rw [eval_one_deriv_coeffSpacePoly_two hN, hline_eq, Nat.cast_sub (by omega : 1 ≤ N)] at hd1
      push_cast at hd1
      have hle : γ 0 * (N : ℝ) ≤ 2 := by linarith
      exact (le_div_iff₀ hNpos).mpr hle
  · rintro ⟨hline_eq, hlo, hhi⟩
    have hPn1 : (coeffSpacePoly N 2 ![γ 0, γ 1]).derivative.eval (-1) = 0 := hline.mpr hline_eq
    rw [mem_boundarySetPi_iff, hγ]
    refine ⟨hPn1, ?_⟩
    rw [hline_eq]
    rcases eq_or_lt_of_le hlo with hmin | hgt
    · rw [← hmin]
      have hleft := leftVertex_even_mem_boundarySetPi hN heven
      have hleft_vec : ![-2 * ((N + 1 : ℕ) : ℝ) / (N : ℝ),
          -(-2 * ((N + 1 : ℕ) : ℝ) / (N : ℝ)) - 1] =
          ![-2 * ((N + 1 : ℕ) : ℝ) / (N : ℝ), ((N + 2 : ℕ) : ℝ) / (N : ℝ)] := by
        ext i; fin_cases i
        · rfl
        · change -(-2 * ((N + 1 : ℕ) : ℝ) / (N : ℝ)) - 1 = ((N + 2 : ℕ) : ℝ) / (N : ℝ)
          push_cast; field_simp [hN0]; ring
      rw [hleft_vec]
      exact hleft.2
    · rcases eq_or_lt_of_le hhi with hmax | hlt
      · rw [hmax]
        have hbot := bottomVertex_even_mem_boundarySetZero_inter_boundarySetPi hN heven
        have hbot_vec : ![2 / (N : ℝ), -(2 / (N : ℝ)) - 1] =
            ![2 / (N : ℝ), -(((N + 2 : ℕ) : ℝ) / (N : ℝ))] := by
          ext i; fin_cases i
          · rfl
          · change -(2 / (N : ℝ)) - 1 = -(((N + 2 : ℕ) : ℝ) / (N : ℝ))
            push_cast; field_simp [hN0]; ring
        rw [hbot_vec]
        exact hbot.2.2
      · let P := coeffSpacePoly N 2 ![γ 0, -γ 0 - 1]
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
        have hmn1 : 2 ≤ (P.map (algebraMap ℝ ℂ)).rootMultiplicity (-1) := by
          have hPC0 : P.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hP0
          have hr0 : (P.map (algebraMap ℝ ℂ)).IsRoot (-1) := by
            rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, Polynomial.aeval_def,
              show (-1 : ℂ) = algebraMap ℝ ℂ (-1) by simp, Polynomial.eval₂_hom]
            dsimp only [P]
            rw [eval_neg_one_coeffSpacePoly_two_of_even heven]; ring_nf; simp
          have hr1 : (P.map (algebraMap ℝ ℂ)).derivative.IsRoot (-1) := by
            rw [Polynomial.derivative_map, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap,
              Polynomial.aeval_def, show (-1 : ℂ) = algebraMap ℝ ℂ (-1) by simp,
              Polynomial.eval₂_hom]
            dsimp only [P]
            rw [eval_neg_one_deriv_coeffSpacePoly_two_of_even hN heven]; ring_nf; simp
          exact (Polynomial.one_lt_rootMultiplicity_iff_isRoot hPC0).mpr ⟨hr0, hr1⟩
        obtain ⟨m, hm⟩ : ∃ m : ℕ, N = 2 * m + 2 := by
          obtain ⟨k, hk⟩ := heven
          exact ⟨k - 1, by omega⟩
        let S : ℝ → ℝ := fun t ↦ trigSinSum N 2 (coeffExt 2 ![γ 0, -γ 0 - 1]) t
        have hS_cont : Continuous S := continuous_trigSinSum N 2 (coeffExt 2 ![γ 0, -γ 0 - 1])
        have hroots : ∃ u : Fin (m + 1) → ℝ,
            (∀ i : Fin (m + 1), u i ∈ Set.Ioo 0 Real.pi ∧ S (u i) = 0) ∧
            Function.Injective u := by
          by_cases hm0 : m = 0
          · subst hm0
            obtain ⟨a, ha_mem, ha_pos⟩ := s2_upi_even_near_zero_pos hN Real.pi_pos hlt
            obtain ⟨c, hc_mem, hc_neg⟩ := s2_upi_even_near_pi_sign hm ha_mem.2 hgt
            rw [pow_one] at hc_neg
            let y : Fin 2 → ℝ := ![a, c]
            have hy_strict : StrictMono y := by
              intro i j hij
              fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact hc_mem.1
            have hy_sign : ∀ i : Fin 2, 0 < (1 : ℝ) * (-1 : ℝ) ^ i.val * S (y i) := by
              intro i; fin_cases i
              · change 0 < (1 : ℝ) * (-1 : ℝ) ^ 0 * S a
                simpa using ha_pos
              · change 0 < (1 : ℝ) * (-1 : ℝ) ^ 1 * S c
                simpa using hc_neg
            exact exists_roots_of_alternating_chain hS_cont y hy_strict ha_mem.1.le hc_mem.2.le 1
              hy_sign
          · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
            let x : Fin m → ℝ :=
              fun i ↦ Real.pi - 2 * ((m - i.val : ℕ) : ℝ) * Real.pi / (N : ℝ)
            have hx_mem : ∀ i : Fin m, x i ∈ Set.Ioo 0 Real.pi := fun i ↦ by
              have hhi : 2 * ((m - i.val : ℕ) : ℝ) * Real.pi / (N : ℝ) < Real.pi := by
                rw [div_lt_iff₀ hNpos]
                have hlt' : 2 * ((m - i.val : ℕ) : ℝ) < (N : ℝ) := by
                  exact_mod_cast (by omega : 2 * (m - i.val) < N)
                nlinarith [Real.pi_pos]
              have hlo' : 0 < 2 * ((m - i.val : ℕ) : ℝ) * Real.pi / (N : ℝ) := by
                refine div_pos (mul_pos (mul_pos zero_lt_two ?_) Real.pi_pos) hNpos
                exact_mod_cast (by omega : 0 < m - i.val)
              exact ⟨by dsimp only [x]; linarith, by dsimp only [x]; linarith⟩
            have hx_strict : StrictMono x := by
              intro i j hij
              have hlt' : (m - j.val : ℕ) < (m - i.val : ℕ) := by
                simp only [Fin.lt_def] at hij; omega
              have hltR : ((m - j.val : ℕ) : ℝ) < ((m - i.val : ℕ) : ℝ) := by exact_mod_cast hlt'
              dsimp only [x]
              have hdiv : 2 * ((m - j.val : ℕ) : ℝ) * Real.pi / (N : ℝ) <
                  2 * ((m - i.val : ℕ) : ℝ) * Real.pi / (N : ℝ) := by
                gcongr
              linarith
            have hx_sign : ∀ i : Fin m, 0 < (-1 : ℝ) ^ (i.val + 1) * S (x i) := by
              intro i
              let θ : ℝ := ((m - i.val : ℕ) : ℝ) * Real.pi / (N : ℝ)
              have hxi : x i = Real.pi - 2 * θ := by dsimp only [x, θ]; ring
              have hθ_mem : θ ∈ Set.Ioo 0 (Real.pi / 2) := by
                refine ⟨div_pos (mul_pos (by exact_mod_cast (by omega : 0 < m - i.val))
                  Real.pi_pos) hNpos, ?_⟩
                rw [div_lt_div_iff₀ hNpos zero_lt_two]
                have hlt' : 2 * ((m - i.val : ℕ) : ℝ) < (N : ℝ) := by
                  exact_mod_cast (by omega : 2 * (m - i.val) < N)
                nlinarith [Real.pi_pos]
              have hNθ : (N : ℝ) * θ = ((m - i.val : ℕ) : ℝ) * Real.pi := by
                dsimp only [θ]; field_simp [hN0]
              have hN1θ : ((N + 1 : ℕ) : ℝ) * θ = ((m - i.val : ℕ) : ℝ) * Real.pi + θ := by
                rw [show ((N + 1 : ℕ) : ℝ) * θ = (N : ℝ) * θ + θ by push_cast; ring, hNθ]
              have hS_xi : (-1 : ℝ) ^ m * S (x i) =
                  -4 * Real.sin θ ^ 2 * Real.cos θ * (-1 : ℝ) ^ (m - i.val) := by
                rw [hxi, show S (Real.pi - 2 * θ) =
                    trigSinSum N 2 (coeffExt 2 ![γ 0, -γ 0 - 1]) (Real.pi - 2 * θ) from rfl,
                  s2_upi_even_trig_eq hm (γ 0) θ, hNθ, hN1θ, Real.sin_nat_mul_pi, mul_zero,
                  add_zero, Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
                ring
              have hpow : (-1 : ℝ) ^ (i.val + 1) * (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - i.val) *
                  (-1 : ℝ) = 1 := by
                have h1 : i.val + 1 + m + (m - i.val) + 1 = 2 * (m + 1) := by omega
                calc (-1 : ℝ) ^ (i.val + 1) * (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - i.val) * (-1 : ℝ)
                  _ = (-1 : ℝ) ^ (i.val + 1 + m + (m - i.val) + 1) := by
                      rw [pow_add, pow_add, pow_succ]; ring
                  _ = (-1 : ℝ) ^ (2 * (m + 1)) := by rw [h1]
                  _ = 1 := (even_two_mul (m + 1)).neg_one_pow
              have hm_sq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
                rw [← pow_add, ← two_mul, (even_two_mul m).neg_one_pow]
              have hcalc : (-1 : ℝ) ^ (i.val + 1) * S (x i) = 4 * Real.sin θ ^ 2 * Real.cos θ := by
                calc (-1 : ℝ) ^ (i.val + 1) * S (x i)
                  _ = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
                        ((-1 : ℝ) ^ (i.val + 1) * S (x i)) := by rw [hm_sq, one_mul]
                  _ = (-1 : ℝ) ^ (i.val + 1) * (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * S (x i)) := by ring
                  _ = (4 * Real.sin θ ^ 2 * Real.cos θ) *
                        ((-1 : ℝ) ^ (i.val + 1) * (-1 : ℝ) ^ m *
                          (-1 : ℝ) ^ (m - i.val) * (-1 : ℝ)) := by rw [hS_xi]; ring
                  _ = 4 * Real.sin θ ^ 2 * Real.cos θ := by rw [hpow, mul_one]
              rw [hcalc]
              have hsin_pos : 0 < Real.sin θ :=
                Real.sin_pos_of_pos_of_lt_pi hθ_mem.1 (hθ_mem.2.trans (half_lt_self Real.pi_pos))
              have hcos_pos : 0 < Real.cos θ :=
                Real.cos_pos_of_mem_Ioo ⟨hθ_mem.1.trans' (neg_lt_zero.mpr (half_pos Real.pi_pos)),
                  hθ_mem.2⟩
              positivity
            obtain ⟨a, ha_mem, ha_pos⟩ := s2_upi_even_near_zero_pos hN (hx_mem ⟨0, hm_pos⟩).1 hlt
            let last : Fin m := ⟨m - 1, by omega⟩
            obtain ⟨c, hc_mem, hc_neg⟩ := s2_upi_even_near_pi_sign hm (hx_mem last).2 hgt
            let y : Fin (m + 2) → ℝ := fun i ↦
              if h0 : i.val = 0 then a
              else if hl : i.val = m + 1 then c
              else x ⟨i.val - 1, by omega⟩
            have hy_strict : StrictMono y := by
              intro i j hij
              dsimp only [y]
              have hlt' : i.val < j.val := hij
              by_cases hi0 : i.val = 0
              · have hj0 : j.val ≠ 0 := by omega
                rw [dite_eq_left hi0, dite_eq_right hj0]
                by_cases hjl : j.val = m + 1
                · rw [dite_eq_left hjl]
                  have hle0 : x ⟨0, hm_pos⟩ ≤ x last :=
                    hx_strict.monotone (by simp [Fin.le_def, last])
                  exact ha_mem.2.trans (hle0.trans_lt hc_mem.1)
                · rw [dite_eq_right hjl]
                  have hle0 : x ⟨0, hm_pos⟩ ≤ x ⟨j.val - 1, by omega⟩ :=
                    hx_strict.monotone (Fin.le_def.mpr (Nat.zero_le _))
                  exact ha_mem.2.trans_le hle0
              · rw [dite_eq_right hi0]
                have hj0 : j.val ≠ 0 := by omega
                rw [dite_eq_right hj0]
                have hil : i.val ≠ m + 1 := by omega
                rw [dite_eq_right hil]
                by_cases hjl : j.val = m + 1
                · rw [dite_eq_left hjl]
                  have hle1 : x ⟨i.val - 1, by omega⟩ ≤ x last :=
                    hx_strict.monotone (by simp only [Fin.le_def, last]; omega)
                  exact hle1.trans_lt hc_mem.1
                · rw [dite_eq_right hjl]
                  exact hx_strict (by simp only [Fin.lt_def]; omega)
            have hy_lo : 0 ≤ y 0 := by
              simp only [y, Fin.val_zero, ↓reduceDIte]; exact ha_mem.1.le
            have hy_hi : y ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ ≤ Real.pi := by
              simp only [y, show m + 1 ≠ 0 by omega, ↓reduceDIte]; exact hc_mem.2.le
            have hy_sign : ∀ i : Fin (m + 2), 0 < (1 : ℝ) * (-1 : ℝ) ^ i.val * S (y i) := by
              intro i
              dsimp only [y]
              by_cases h0 : i.val = 0
              · rw [dite_eq_left h0, h0, pow_zero, mul_one, one_mul]; exact ha_pos
              · rw [dite_eq_right h0, one_mul]
                by_cases hl : i.val = m + 1
                · rw [dite_eq_left hl, hl]; exact hc_neg
                · rw [dite_eq_right hl]
                  let j : Fin m := ⟨i.val - 1, by omega⟩
                  have hpow_eq : (-1 : ℝ) ^ i.val = (-1 : ℝ) ^ (j.val + 1) := by
                    congr 1; simp only [j]; omega
                  rw [hpow_eq]
                  exact hx_sign j
            exact exists_roots_of_alternating_chain hS_cont y hy_strict hy_lo hy_hi 1 hy_sign
        obtain ⟨u, hu_mem, hu_inj⟩ := hroots
        exact allRootsOnUnitCircle_coeffSpacePoly_two_of_trigSinSum_roots (γ 0) (-γ 0 - 1)
          hm1 hmn1 hu_mem hu_inj (by omega)

end

end Papers.arxiv_2602_19132
