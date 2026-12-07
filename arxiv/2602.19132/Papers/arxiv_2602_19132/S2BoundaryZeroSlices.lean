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
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Case $s = 2$ Linear Boundary Slice $U_0$ and Odd-$N$ $U_\pi$

This module formalizes the Section 5 $s = 2$ boundary slice $U_0$ for all $N \ge 2$ (both odd and
even $N$), together with the odd-$N$ characterization of $U_\pi$ via reflection and the universal
disproof of the unqualified even-$N$ lower endpoint in `main.tex` line 551, from Dmitrishin, Gray,
and Stokolos, *Reciprocal Polynomials with Zeros on the Unit Circle and Derivatives of Chebyshev
Polynomials of the Second Kind* (`arXiv:2602.19132v2`), proved in Lean with standard axioms:

1. **Odd-$N$ $U_0$ and $U_\pi$ (`3 ≤ N`, `Odd N`)**:
   - `mem_boundarySetZero_two_iff_of_odd`: $\gamma_2 = \frac{N+1}{N-1}\gamma_1 - \frac{N+3}{N-1}$
     and $0 \le \gamma_1 \le 2\frac{N+3}{N}$.
   - `mem_boundarySetPi_two_iff_of_odd`: $\gamma_2 = -\frac{N+1}{N-1}\gamma_1 - \frac{N+3}{N-1}$
     and $-2\frac{N+3}{N} \le \gamma_1 \le 0$.
2. **Even-$N$ $U_0$ (`2 ≤ N`, `Even N`) and `main.tex` line 551 erratum**:
   - `mem_boundarySetZero_two_iff_of_even`: sharp repaired range
     $\frac{2}{N} \le \gamma_1 \le 2\frac{N+3}{N}$.
   - `zero_bottom_not_mem_boundarySetZero_two_of_even` and
     `not_forall_even_boundarySetZero_two_zero_left`: universal refutation at
     `![0, -(N + 3) / (N - 1)]` for every even $N \ge 2$.

## Main declarations

* `Papers.arxiv_2602_19132.mem_boundarySetZero_two_iff_of_odd`
* `Papers.arxiv_2602_19132.mem_boundarySetPi_two_iff_of_odd`
* `Papers.arxiv_2602_19132.mem_boundarySetZero_two_iff_of_even`
* `Papers.arxiv_2602_19132.zero_bottom_not_mem_boundarySetZero_two_of_even`
* `Papers.arxiv_2602_19132.not_forall_even_boundarySetZero_two_zero_left`

## Source correspondence

* `main.tex` (`arXiv:2602.19132v2`), Section 5 (lines 549–556):
  - $U_0$ and $U_\pi$ for odd $N$: `mem_boundarySetZero_two_iff_of_odd`,
    `mem_boundarySetPi_two_iff_of_odd`.
  - Sharp repaired $U_0$ locus for even $N$: `mem_boundarySetZero_two_iff_of_even`.

## Formalization Notes

* **Section 5, even-$N$ lower endpoint of $U_0$ for $s = 2$ (`main.tex` line 551,
  `arXiv:2602.19132v2`)**: line 551 gives
  $U_0 = \{(\gamma_1, \gamma_2) : \gamma_2 = \frac{N+1}{N-1}\gamma_1 - \frac{N+3}{N-1},\,
  \gamma_1 \in [0, 2\frac{N+3}{N}]\}$ without restricting $N$ to be odd. For every even $N \ge 2$,
  evaluating $P(-1)$ gives $2(1 + \gamma_1 + \gamma_2) = \frac{4(N\gamma_1 - 2)}{N - 1} \ge 0$,
  which sharpens the lower endpoint to $\gamma_1 \ge \frac{2}{N}$
  (`mem_boundarySetZero_two_iff_of_even`). In particular, $(0, -\frac{N+3}{N-1})$ satisfies
  $P(-1) = -\frac{8}{N - 1} < 0$ and never belongs to $\mathcal{U}_{N, 2}$ or $U_0$ for even
  $N \ge 2$ (`zero_bottom_not_mem_boundarySetZero_two_of_even`,
  `not_forall_even_boundarySetZero_two_zero_left`).
-/

public section

open Polynomial
open scoped Polynomial

namespace Papers.arxiv_2602_19132

noncomputable section

/-! ### Section 1: Auxiliary $U_0$ Trigonometric Nodes, Triple-Zero MVT, and Chain Builder -/

private lemma sin_nat_mul_pi_add_half' (k : ℕ) :
    Real.sin ((k : ℝ) * Real.pi + Real.pi / 2) = (-1 : ℝ) ^ k := by
  rw [Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, Real.sin_pi_div_two]
  ring

private lemma s2_u0_phi_nodes {N m : ℕ} (hN : 2 ≤ N) (hm : 2 * m + 1 < N) (γ₁ : ℝ) :
    let γ₂ := ((N + 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) * γ₁ -
      ((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)
    let S := fun t ↦ trigSinSum N 2 (coeffExt 2 ![γ₁, γ₂]) t
    ∃ r : Fin m → ℝ,
      StrictMono r ∧
      (∀ k : Fin m, r k ∈ Set.Ioo (2 * ((k.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ))
        ((2 * ((k.val + 1 : ℕ) : ℝ) + 1) * Real.pi / (N : ℝ))) ∧
      (∀ k : Fin m, r k ∈ Set.Ioo 0 Real.pi) ∧
      (∀ k : Fin m, 0 < (-1 : ℝ) ^ (k.val + 2) * S (r k)) := by
  intro γ₂ S
  let φ : ℝ → ℝ := fun t ↦
    ((N - 1 : ℕ) : ℝ) * Real.sin ((((N + 1 : ℕ) : ℝ) / 2) * t) -
      ((N + 1 : ℕ) : ℝ) * Real.sin ((((N - 1 : ℕ) : ℝ) / 2) * t)
  have hφ_cont : Continuous φ := by
    refine Continuous.sub (continuous_const.mul (Real.continuous_sin.comp ?_))
      (continuous_const.mul (Real.continuous_sin.comp ?_)) <;>
    exact continuous_const.mul continuous_id'
  have hφ_eq : ∀ θ : ℝ,
      φ (2 * θ) =
        2 * (N : ℝ) * Real.cos ((N : ℝ) * θ) * Real.sin θ -
          2 * Real.sin ((N : ℝ) * θ) * Real.cos θ := by
    intro θ
    dsimp only [φ]
    have h1 : (((N + 1 : ℕ) : ℝ) / 2) * (2 * θ) = (N : ℝ) * θ + θ := by push_cast; ring
    have h2 : (((N - 1 : ℕ) : ℝ) / 2) * (2 * θ) = (N : ℝ) * θ - θ := by
      rw [Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub, Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast; ring
  have hNm1 : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hγ₂_mul : ((N - 1 : ℕ) : ℝ) * γ₂ = ((N + 1 : ℕ) : ℝ) * γ₁ - ((N + 3 : ℕ) : ℝ) := by
    dsimp only [γ₂]
    field_simp [hNm1]
  have hS_decomp : ∀ θ : ℝ,
      ((N - 1 : ℕ) : ℝ) * S (2 * θ) =
        (2 - γ₁) * φ (2 * θ) -
          4 * ((N - 1 : ℕ) : ℝ) * Real.sin θ ^ 2 * Real.sin (((N + 1 : ℕ) : ℝ) * θ) := by
    intro θ
    dsimp only [S, φ]
    rw [trigSinSum_two_eq (by omega : 1 ≤ N)]
    have h3 : (((N + 3 : ℕ) : ℝ) / 2) * (2 * θ) = ((N + 1 : ℕ) : ℝ) * θ + 2 * θ := by
      push_cast; ring
    have h1 : (((N + 1 : ℕ) : ℝ) / 2) * (2 * θ) = ((N + 1 : ℕ) : ℝ) * θ := by push_cast; ring
    have h0 : (((N - 1 : ℕ) : ℝ) / 2) * (2 * θ) = ((N + 1 : ℕ) : ℝ) * θ - 2 * θ := by
      rw [Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; ring
    rw [h3, h1, h0, Real.sin_add, Real.sin_sub, Real.cos_two_mul, Real.cos_sq']
    calc ((N - 1 : ℕ) : ℝ) * (Real.sin (((N + 1 : ℕ) : ℝ) * θ) * (2 * (1 - Real.sin θ ^ 2) - 1) +
          Real.cos (((N + 1 : ℕ) : ℝ) * θ) * Real.sin (2 * θ) -
          γ₁ * Real.sin (((N + 1 : ℕ) : ℝ) * θ) +
          γ₂ * (Real.sin (((N + 1 : ℕ) : ℝ) * θ) * (2 * (1 - Real.sin θ ^ 2) - 1) -
            Real.cos (((N + 1 : ℕ) : ℝ) * θ) * Real.sin (2 * θ)))
      _ = ((N - 1 : ℕ) : ℝ) * (Real.sin (((N + 1 : ℕ) : ℝ) * θ) * (2 * (1 - Real.sin θ ^ 2) - 1) +
            Real.cos (((N + 1 : ℕ) : ℝ) * θ) * Real.sin (2 * θ) -
            γ₁ * Real.sin (((N + 1 : ℕ) : ℝ) * θ)) +
          (((N - 1 : ℕ) : ℝ) * γ₂) *
            (Real.sin (((N + 1 : ℕ) : ℝ) * θ) * (2 * (1 - Real.sin θ ^ 2) - 1) -
              Real.cos (((N + 1 : ℕ) : ℝ) * θ) * Real.sin (2 * θ)) := by ring
      _ = ((N - 1 : ℕ) : ℝ) * (Real.sin (((N + 1 : ℕ) : ℝ) * θ) * (2 * (1 - Real.sin θ ^ 2) - 1) +
            Real.cos (((N + 1 : ℕ) : ℝ) * θ) * Real.sin (2 * θ) -
            γ₁ * Real.sin (((N + 1 : ℕ) : ℝ) * θ)) +
          (((N + 1 : ℕ) : ℝ) * γ₁ - ((N + 3 : ℕ) : ℝ)) *
            (Real.sin (((N + 1 : ℕ) : ℝ) * θ) * (2 * (1 - Real.sin θ ^ 2) - 1) -
              Real.cos (((N + 1 : ℕ) : ℝ) * θ) * Real.sin (2 * θ)) := by rw [hγ₂_mul]
      _ = (2 - γ₁) * (((N - 1 : ℕ) : ℝ) * Real.sin (((N + 1 : ℕ) : ℝ) * θ) -
            ((N + 1 : ℕ) : ℝ) * (Real.sin (((N + 1 : ℕ) : ℝ) * θ) *
              (2 * (1 - Real.sin θ ^ 2) - 1) -
              Real.cos (((N + 1 : ℕ) : ℝ) * θ) * Real.sin (2 * θ))) -
          4 * ((N - 1 : ℕ) : ℝ) * Real.sin θ ^ 2 * Real.sin (((N + 1 : ℕ) : ℝ) * θ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; ring
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnode : ∀ k : Fin m, ∃ rk ∈
      Set.Ioo (2 * ((k.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ))
        ((2 * ((k.val + 1 : ℕ) : ℝ) + 1) * Real.pi / (N : ℝ)),
      φ rk = 0 := by
    intro k
    let a : ℝ := 2 * ((k.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)
    let b : ℝ := (2 * ((k.val + 1 : ℕ) : ℝ) + 1) * Real.pi / (N : ℝ)
    have hab : a < b := by dsimp only [a, b]; gcongr; linarith
    have ha2 : a = 2 * (((k.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) := by dsimp only [a]; ring
    have hb2 : b = 2 * ((((k.val + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2) / (N : ℝ)) := by
      dsimp only [b]; ring
    have hθa_mem : ((k.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) ∈ Set.Ioo 0 Real.pi := by
      refine ⟨div_pos (mul_pos (by positivity) Real.pi_pos) hNpos, ?_⟩
      rw [div_lt_iff₀ hNpos]
      have hlt : ((k.val + 1 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : k.val + 1 < N)
      push_cast at hlt ⊢
      nlinarith [Real.pi_pos]
    have hθb_mem : (((k.val + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2) / (N : ℝ) ∈
        Set.Ioo 0 (Real.pi / 2) := by
      refine ⟨div_pos (by positivity) hNpos, ?_⟩
      rw [div_lt_div_iff₀ hNpos zero_lt_two]
      have hlt : 2 * ((k.val + 1 : ℕ) : ℝ) + 1 < (N : ℝ) := by
        exact_mod_cast (by omega : 2 * (k.val + 1) + 1 < N)
      push_cast at hlt ⊢
      nlinarith [Real.pi_pos]
    have hfa : 0 < (-1 : ℝ) ^ (k.val + 1) * φ a := by
      rw [ha2, hφ_eq]
      have harg : (N : ℝ) * (((k.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) =
          ((k.val + 1 : ℕ) : ℝ) * Real.pi := by field_simp [hNpos.ne']
      rw [harg, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, mul_zero, zero_mul, sub_zero]
      have hsq : (-1 : ℝ) ^ (k.val + 1) * (2 * (N : ℝ) * (-1 : ℝ) ^ (k.val + 1) *
          Real.sin (((k.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ))) =
          2 * (N : ℝ) * Real.sin (((k.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) := by
        have hp : (-1 : ℝ) ^ (k.val + 1) * (-1 : ℝ) ^ (k.val + 1) = 1 := by
          rw [← pow_add, ← two_mul, (even_two_mul (k.val + 1)).neg_one_pow]
        linear_combination (2 * (N : ℝ) *
          Real.sin (((k.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ))) * hp
      rw [hsq]
      exact mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi hθa_mem.1 hθa_mem.2)
    have hfb : 0 < (-((-1 : ℝ) ^ (k.val + 1))) * φ b := by
      rw [hb2, hφ_eq]
      have harg : (N : ℝ) * ((((k.val + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2) / (N : ℝ)) =
          ((k.val + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by field_simp [hNpos.ne']
      have hcos_half : Real.cos (((k.val + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2) = 0 := by
        rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_nat_mul_pi]; ring
      rw [harg, hcos_half, mul_zero, zero_mul, zero_sub, sin_nat_mul_pi_add_half']
      have hsq : (-((-1 : ℝ) ^ (k.val + 1))) * (-(2 * (-1 : ℝ) ^ (k.val + 1) *
          Real.cos ((((k.val + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2) / (N : ℝ)))) =
          2 * Real.cos ((((k.val + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2) / (N : ℝ)) := by
        have hp : (-1 : ℝ) ^ (k.val + 1) * (-1 : ℝ) ^ (k.val + 1) = 1 := by
          rw [← pow_add, ← two_mul, (even_two_mul (k.val + 1)).neg_one_pow]
        linear_combination (2 *
          Real.cos ((((k.val + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2) / (N : ℝ))) * hp
      rw [hsq]
      exact mul_pos zero_lt_two (Real.cos_pos_of_mem_Ioo
        ⟨hθb_mem.1.trans' (neg_lt_zero.mpr (div_pos Real.pi_pos zero_lt_two)), hθb_mem.2⟩)
    exact exists_root_Ioo_of_mul_pos hφ_cont hab hfa hfb
  choose r hr_mem hr_zero using hnode
  have hr_strict : StrictMono r := by
    intro i j hij
    have hi : r i < (2 * ((i.val + 1 : ℕ) : ℝ) + 1) * Real.pi / (N : ℝ) := (hr_mem i).2
    have hj : 2 * ((j.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) < r j := (hr_mem j).1
    have hmid : (2 * ((i.val + 1 : ℕ) : ℝ) + 1) * Real.pi / (N : ℝ) ≤
        2 * ((j.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) := by
      have hij' : 2 * (i.val + 1) + 1 ≤ 2 * (j.val + 1) := by
        simp only [Fin.lt_def] at hij; omega
      have hijR : (2 * ((i.val + 1 : ℕ) : ℝ) + 1) ≤ 2 * ((j.val + 1 : ℕ) : ℝ) := by
        exact_mod_cast hij'
      gcongr
    exact hi.trans (hmid.trans_lt hj)
  have hr_Ioo : ∀ k : Fin m, r k ∈ Set.Ioo 0 Real.pi := fun k ↦ by
    refine ⟨(div_pos (by positivity) hNpos).trans (hr_mem k).1, ?_⟩
    have hhi : (2 * ((k.val + 1 : ℕ) : ℝ) + 1) * Real.pi / (N : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hNpos]
      have hlt : 2 * ((k.val + 1 : ℕ) : ℝ) + 1 < (N : ℝ) := by
        exact_mod_cast (by omega : 2 * (k.val + 1) + 1 < N)
      push_cast at hlt ⊢
      nlinarith [Real.pi_pos]
    exact (hr_mem k).2.trans hhi
  refine ⟨r, hr_strict, hr_mem, hr_Ioo, fun k ↦ ?_⟩
  let θ : ℝ := r k / 2
  have hrk : r k = 2 * θ := by simp only [θ]; ring
  have hθ_mem : θ ∈ Set.Ioo 0 (Real.pi / 2) := by
    have hm := hr_Ioo k
    exact ⟨by dsimp only [θ]; linarith [hm.1], by dsimp only [θ]; linarith [hm.2]⟩
  have hφ0 : φ (2 * θ) = 0 := by rw [← hrk]; exact hr_zero k
  have hφ_rel : (N : ℝ) * Real.cos ((N : ℝ) * θ) * Real.sin θ =
      Real.sin ((N : ℝ) * θ) * Real.cos θ := by
    have h := hφ_eq θ
    rw [hφ0] at h
    linarith
  have hsin_succ : Real.sin (((N + 1 : ℕ) : ℝ) * θ) =
      ((N + 1 : ℕ) : ℝ) * Real.cos ((N : ℝ) * θ) * Real.sin θ := by
    rw [show (((N + 1 : ℕ) : ℝ) * θ) = (N : ℝ) * θ + θ by push_cast; ring, Real.sin_add]
    push_cast
    linarith [hφ_rel]
  have hS_rk : ((N - 1 : ℕ) : ℝ) * S (r k) =
      -4 * ((N - 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) * Real.sin θ ^ 3 *
        Real.cos ((N : ℝ) * θ) := by
    rw [hrk, hS_decomp θ, hφ0, mul_zero, zero_sub, hsin_succ]
    ring
  have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSrk_eq : S (r k) =
      -4 * ((N + 1 : ℕ) : ℝ) * Real.sin θ ^ 3 * Real.cos ((N : ℝ) * θ) := by
    apply mul_left_cancel₀ hNm1_pos.ne'
    rw [hS_rk]
    ring
  let u : ℝ := (N : ℝ) * θ - ((k.val + 1 : ℕ) : ℝ) * Real.pi
  have hu_mem : u ∈ Set.Ioo 0 (Real.pi / 2) := by
    have hm := hr_mem k
    have h1 : 2 * ((k.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) < 2 * θ := hrk ▸ hm.1
    have h2 : 2 * θ < (2 * ((k.val + 1 : ℕ) : ℝ) + 1) * Real.pi / (N : ℝ) := hrk ▸ hm.2
    have h1' : ((k.val + 1 : ℕ) : ℝ) * Real.pi < (N : ℝ) * θ := by
      have := (div_lt_iff₀ hNpos).mp h1
      linarith
    have h2' : (N : ℝ) * θ < ((k.val + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by
      have := (lt_div_iff₀ hNpos).mp h2
      linarith
    exact ⟨sub_pos.mpr h1', by dsimp only [u]; linarith⟩
  have hcos_Nθ : Real.cos ((N : ℝ) * θ) = (-1 : ℝ) ^ (k.val + 1) * Real.cos u := by
    rw [show (N : ℝ) * θ = ((k.val + 1 : ℕ) : ℝ) * Real.pi + u by dsimp only [u]; ring,
      Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, sub_zero]
  rw [hSrk_eq, hcos_Nθ]
  have hsign_eq : (-1 : ℝ) ^ (k.val + 2) *
      (-4 * ((N + 1 : ℕ) : ℝ) * Real.sin θ ^ 3 * ((-1 : ℝ) ^ (k.val + 1) * Real.cos u)) =
      4 * ((N + 1 : ℕ) : ℝ) * Real.sin θ ^ 3 * Real.cos u := by
    have hp : (-1 : ℝ) ^ (k.val + 2) * (-1 : ℝ) ^ (k.val + 1) = -1 := by
      rw [← pow_add, show k.val + 2 + (k.val + 1) = 2 * (k.val + 1) + 1 by omega]
      exact Odd.neg_one_pow ⟨k.val + 1, rfl⟩
    linear_combination (-4 * ((N + 1 : ℕ) : ℝ) * Real.sin θ ^ 3 * Real.cos u) * hp
  rw [hsign_eq]
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_mem.1 (hθ_mem.2.trans (half_lt_self Real.pi_pos))
  have hcos_pos : 0 < Real.cos u :=
    Real.cos_pos_of_mem_Ioo ⟨hu_mem.1.trans' (neg_lt_zero.mpr (half_pos Real.pi_pos)), hu_mem.2⟩
  positivity

private lemma s2_u0_near_zero_neg {N : ℕ} (hN : 2 ≤ N) {γ₁ b : ℝ} (hb : 0 < b)
    (hhi : γ₁ < 2 * ((N + 3 : ℕ) : ℝ) / (N : ℝ)) :
    let γ₂ := ((N + 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) * γ₁ -
      ((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)
    ∃ a ∈ Set.Ioo 0 b, trigSinSum N 2 (coeffExt 2 ![γ₁, γ₂]) a < 0 := by
  intro γ₂
  obtain ⟨hd1, hd2, hd3⟩ := s2_trig_derivs (by omega : 1 ≤ N) γ₁ γ₂
  have hNm1 : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS0 : trigSinSum N 2 (coeffExt 2 ![γ₁, γ₂]) 0 = 0 := by
    rw [trigSinSum_two_eq (by omega)]; simp
  have hS1_0 : ((N + 3 : ℕ) : ℝ) / 2 * Real.cos (((N + 3 : ℕ) : ℝ) / 2 * 0) -
      γ₁ * (((N + 1 : ℕ) : ℝ) / 2) * Real.cos (((N + 1 : ℕ) : ℝ) / 2 * 0) +
      γ₂ * (((N - 1 : ℕ) : ℝ) / 2) * Real.cos (((N - 1 : ℕ) : ℝ) / 2 * 0) = 0 := by
    simp only [mul_zero, Real.cos_zero, mul_one]
    dsimp only [γ₂]
    field_simp [hNm1]
    ring
  have hS2_0 : -(((N + 3 : ℕ) : ℝ) / 2) ^ 2 * Real.sin (((N + 3 : ℕ) : ℝ) / 2 * 0) +
      γ₁ * (((N + 1 : ℕ) : ℝ) / 2) ^ 2 * Real.sin (((N + 1 : ℕ) : ℝ) / 2 * 0) -
      γ₂ * (((N - 1 : ℕ) : ℝ) / 2) ^ 2 * Real.sin (((N - 1 : ℕ) : ℝ) / 2 * 0) = 0 := by
    simp
  have hS3_eq : -(((N + 3 : ℕ) : ℝ) / 2) ^ 3 * Real.cos (((N + 3 : ℕ) : ℝ) / 2 * 0) +
      γ₁ * (((N + 1 : ℕ) : ℝ) / 2) ^ 3 * Real.cos (((N + 1 : ℕ) : ℝ) / 2 * 0) -
      γ₂ * (((N - 1 : ℕ) : ℝ) / 2) ^ 3 * Real.cos (((N - 1 : ℕ) : ℝ) / 2 * 0) =
      (((N + 1 : ℕ) : ℝ) / 2) * ((N : ℝ) * γ₁ - 2 * ((N + 3 : ℕ) : ℝ)) := by
    simp only [mul_zero, Real.cos_zero, mul_one]
    dsimp only [γ₂]
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ N)] at hNm1
    push_cast at hNm1
    field_simp [hNm1]
    ring
  have hlt : (N : ℝ) * γ₁ < 2 * ((N + 3 : ℕ) : ℝ) := by
    rw [mul_comm]; exact (lt_div_iff₀ hNpos).mp hhi
  have hS3_neg : -(((N + 3 : ℕ) : ℝ) / 2) ^ 3 * Real.cos (((N + 3 : ℕ) : ℝ) / 2 * 0) +
      γ₁ * (((N + 1 : ℕ) : ℝ) / 2) ^ 3 * Real.cos (((N + 1 : ℕ) : ℝ) / 2 * 0) -
      γ₂ * (((N - 1 : ℕ) : ℝ) / 2) ^ 3 * Real.cos (((N - 1 : ℕ) : ℝ) / 2 * 0) < 0 := by
    rw [hS3_eq]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hlt)
  exact exists_neg_Ioo_of_triple_zero hb hS0 hS1_0 hS2_0 hd1 hd2 (hd3 0) hS3_neg

private lemma s2_u0_allRoots_of_right_endpoint {N m mn1 : ℕ} (hN : 2 ≤ N)
    (hm : 2 * m + 1 < N) {γ₁ : ℝ} (hhi : γ₁ < 2 * ((N + 3 : ℕ) : ℝ) / (N : ℝ))
    (hdeg : N + 3 ≤ 3 + mn1 + 2 * (m + 1)) :
    let γ₂ := ((N + 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) * γ₁ -
      ((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)
    let S := fun t ↦ trigSinSum N 2 (coeffExt 2 ![γ₁, γ₂]) t
    mn1 ≤ ((coeffSpacePoly N 2 ![γ₁, γ₂]).map (algebraMap ℝ ℂ)).rootMultiplicity (-1) →
    (∀ b < Real.pi, ∃ c ∈ Set.Ioc b Real.pi, 0 < (-1 : ℝ) ^ m * S c) →
    AllRootsOnUnitCircle (coeffSpacePoly N 2 ![γ₁, γ₂]) := by
  intro γ₂ S hmn1 hright
  have hm1 : 3 ≤ ((coeffSpacePoly N 2 ![γ₁, γ₂]).map (algebraMap ℝ ℂ)).rootMultiplicity 1 := by
    refine three_le_rootMultiplicity_one_coeffSpacePoly_two hN γ₁ γ₂ ?_
    rw [eval_one_deriv_coeffSpacePoly_two hN]
    have hNm1 : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [γ₂]
    field_simp [hNm1]
    ring
  have hS_cont : Continuous S := continuous_trigSinSum N 2 (coeffExt 2 ![γ₁, γ₂])
  have hroots : ∃ u : Fin (m + 1) → ℝ,
      (∀ i : Fin (m + 1), u i ∈ Set.Ioo 0 Real.pi ∧ S (u i) = 0) ∧
      Function.Injective u := by
    by_cases hm0 : m = 0
    · subst hm0
      obtain ⟨a, ha_mem, ha_neg⟩ := s2_u0_near_zero_neg hN Real.pi_pos hhi
      obtain ⟨c, hc_mem, hc_pos⟩ := hright a ha_mem.2
      simp only [pow_zero, one_mul] at hc_pos
      let x : Fin 2 → ℝ := ![a, c]
      have hx_strict : StrictMono x := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact hc_mem.1
      have hx_sign : ∀ i : Fin 2, 0 < (-1 : ℝ) * (-1 : ℝ) ^ i.val * S (x i) := by
        intro i; fin_cases i
        · change 0 < (-1 : ℝ) * (-1 : ℝ) ^ 0 * S a
          rw [pow_zero, mul_one]; linarith
        · change 0 < (-1 : ℝ) * (-1 : ℝ) ^ 1 * S c
          simpa using hc_pos
      exact exists_roots_of_alternating_chain hS_cont x hx_strict ha_mem.1.le hc_mem.2 (-1) hx_sign
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      obtain ⟨r, hr_strict, _, hr_Ioo, hr_sign⟩ := s2_u0_phi_nodes hN hm γ₁
      obtain ⟨a, ha_mem, ha_neg⟩ := s2_u0_near_zero_neg hN (hr_Ioo ⟨0, hm_pos⟩).1 hhi
      let last : Fin m := ⟨m - 1, by omega⟩
      obtain ⟨c, hc_mem, hc_pos⟩ := hright (r last) (hr_Ioo last).2
      let x : Fin (m + 2) → ℝ := fun i ↦
        if h0 : i.val = 0 then a
        else if hl : i.val = m + 1 then c
        else r ⟨i.val - 1, by omega⟩
      have hx_strict : StrictMono x := by
        intro i j hij
        dsimp only [x]
        have hlt : i.val < j.val := hij
        by_cases hi0 : i.val = 0
        · have hj0 : j.val ≠ 0 := by omega
          rw [dite_eq_left hi0, dite_eq_right hj0]
          by_cases hjl : j.val = m + 1
          · rw [dite_eq_left hjl]
            have hle0 : r ⟨0, hm_pos⟩ ≤ r last :=
              hr_strict.monotone (by simp [Fin.le_def, last])
            exact ha_mem.2.trans (hle0.trans_lt hc_mem.1)
          · rw [dite_eq_right hjl]
            have hle0 : r ⟨0, hm_pos⟩ ≤ r ⟨j.val - 1, by omega⟩ :=
              hr_strict.monotone (by simp [Fin.le_def])
            exact ha_mem.2.trans_le hle0
        · rw [dite_eq_right hi0]
          have hj0 : j.val ≠ 0 := by omega
          rw [dite_eq_right hj0]
          have hil : i.val ≠ m + 1 := by omega
          rw [dite_eq_right hil]
          by_cases hjl : j.val = m + 1
          · rw [dite_eq_left hjl]
            have hle1 : r ⟨i.val - 1, by omega⟩ ≤ r last :=
              hr_strict.monotone (by simp only [Fin.le_def, last]; omega)
            exact hle1.trans_lt hc_mem.1
          · rw [dite_eq_right hjl]
            exact hr_strict (by simp only [Fin.lt_def]; omega)
      have hx_lo : 0 ≤ x 0 := by
        simp only [x, Fin.val_zero, ↓reduceDIte]; exact ha_mem.1.le
      have hx_hi : x ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ ≤ Real.pi := by
        simp only [x, show m + 1 ≠ 0 by omega, ↓reduceDIte]; exact hc_mem.2
      have hx_sign : ∀ i : Fin (m + 2), 0 < (-1 : ℝ) * (-1 : ℝ) ^ i.val * S (x i) := by
        intro i
        dsimp only [x]
        by_cases h0 : i.val = 0
        · rw [dite_eq_left h0, h0, pow_zero, mul_one]; linarith
        · rw [dite_eq_right h0]
          by_cases hl : i.val = m + 1
          · rw [dite_eq_left hl, hl]
            have hp : (-1 : ℝ) * (-1 : ℝ) ^ (m + 1) = (-1 : ℝ) ^ m := by
              rw [pow_add, pow_one]; ring
            rwa [hp]
          · rw [dite_eq_right hl]
            let k : Fin m := ⟨i.val - 1, by omega⟩
            have hp : (-1 : ℝ) * (-1 : ℝ) ^ i.val = (-1 : ℝ) ^ (k.val + 2) := by
              have hi_eq : i.val + 1 = k.val + 2 := by simp [k]; omega
              rw [← pow_succ', hi_eq]
            rw [hp]
            exact hr_sign k
      exact exists_roots_of_alternating_chain hS_cont x hx_strict hx_lo hx_hi (-1) hx_sign
  obtain ⟨u, hu_mem, hu_inj⟩ := hroots
  exact allRootsOnUnitCircle_coeffSpacePoly_two_of_trigSinSum_roots γ₁ γ₂ hm1 hmn1 hu_mem hu_inj
    hdeg

private lemma s2_u0_line_iff {N : ℕ} (hN : 2 ≤ N) (γ : Fin 2 → ℝ) :
    (coeffSpacePoly N 2 ![γ 0, γ 1]).derivative.eval 1 = 0 ↔
      γ 1 = ((N + 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) * γ 0 -
        ((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) := by
  have hNm1 : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [eval_one_deriv_coeffSpacePoly_two hN]
  constructor <;> intro h
  · apply eq_sub_iff_add_eq.mpr
    field_simp [hNm1]
    linarith
  · rw [h]
    field_simp [hNm1]
    ring

private lemma s2_u0_upperVertex_eq {N : ℕ} (hN : 2 ≤ N) {γ₁ : ℝ}
    (hmax : γ₁ = 2 * ((N + 3 : ℕ) : ℝ) / (N : ℝ)) :
    ![γ₁, ((N + 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) * γ₁ -
        ((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)] = extremalCoeffVec N 2 := by
  have hext := (extremalCoeffVec_two_mem_boundarySetZero hN).1
  have hvec' : extremalCoeffVec N 2 = ![extremalCoeffVec N 2 0, extremalCoeffVec N 2 1] := by
    ext j; fin_cases j <;> rfl
  rw [hvec', eval_one_deriv_coeffSpacePoly_two hN] at hext
  have hg0 : extremalCoeffVec N 2 0 = 2 * ((N + 3 : ℕ) : ℝ) / (N : ℝ) := by
    simp only [extremalCoeffVec_apply, extremalGamma_def, Fin.val_zero, zero_add,
      Nat.choose_one_right, Nat.cast_ofNat]
  have hNm1 : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i; fin_cases i
  · change γ₁ = extremalCoeffVec N 2 0; rw [hg0, hmax]
  · change ((N + 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) * γ₁ -
        ((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) = extremalCoeffVec N 2 1
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hg0] at hext
    rw [hmax]
    apply mul_left_cancel₀ hNm1
    field_simp [hNm1, hN0]
    field_simp [hN0] at hext
    linear_combination hext

/-! ### Section 2: Exact $U_0$ and Odd-$N$ $U_\pi$ Characterizations and Even-$N$ Erratum -/

/-- Exact characterization of `boundarySetZero N 2` for `3 ≤ N` and `Odd N`:
$\gamma \in U_0 \iff \gamma_2 = \frac{N+1}{N-1}\gamma_1 - \frac{N+3}{N-1}$ and
$0 \le \gamma_1 \le 2\frac{N+3}{N}$. -/
theorem mem_boundarySetZero_two_iff_of_odd {N : ℕ} (hN : 3 ≤ N) (hodd : Odd N) (γ : Fin 2 → ℝ) :
    γ ∈ boundarySetZero N 2 ↔
      γ 1 = ((N + 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) * γ 0 -
        ((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) ∧
      0 ≤ γ 0 ∧ γ 0 ≤ 2 * ((N + 3 : ℕ) : ℝ) / (N : ℝ) := by
  have hγ : γ = ![γ 0, γ 1] := by ext i; fin_cases i <;> rfl
  have hNm1 : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro hmem
    rw [mem_boundarySetZero_iff, hγ] at hmem
    rcases hmem with ⟨hP1, hcircle⟩
    have hline_eq := (s2_u0_line_iff (by omega) γ).mp hP1
    refine ⟨hline_eq, ?_, ?_⟩
    · have h0 : 0 < (coeffSpacePoly N 2 ![γ 0, γ 1]).eval 0 := by
        rw [eval_zero_coeffSpacePoly_two]; norm_num
      have hn1 : (coeffSpacePoly N 2 ![γ 0, γ 1]).eval (-1) = 0 := by
        rw [← hγ]
        have hm_odd : ∃ m : ℕ, N = 2 * m + 1 := by
          obtain ⟨m, hm⟩ := hodd; exact ⟨m, hm⟩
        exact eval_neg_one_coeffSpacePoly_of_odd
          (by obtain ⟨m, hm⟩ := hm_odd; exact ⟨m - 1, by omega⟩) γ
      have hdn1 := deriv_eval_neg_one_nonneg_of_root h0 hcircle hn1
      rw [eval_neg_one_deriv_coeffSpacePoly_two_of_odd (by omega) hodd, hline_eq] at hdn1
      have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hmul : 0 ≤ 2 * ((N + 1 : ℕ) : ℝ) * γ 0 := by
        have heq : 2 * ((N + 1 : ℕ) : ℝ) * γ 0 =
            ((N + 3 : ℕ) : ℝ) + ((N + 1 : ℕ) : ℝ) * γ 0 +
              ((N - 1 : ℕ) : ℝ) *
                (((N + 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) * γ 0 -
                  ((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)) := by
          field_simp [hNm1]; ring
        linarith
      nlinarith
    · have hbound := abs_apply_le_extremalGamma_of_allRootsOnUnitCircle (by omega : 2 ≤ N)
        hcircle ⟨0, by decide⟩
      have hext : extremalGamma N 2 1 = 2 * ((N + 3 : ℕ) : ℝ) / (N : ℝ) := by
        simp [extremalGamma_def]; ring
      rw [hext] at hbound
      exact (abs_le.mp hbound).2
  · rintro ⟨hline_eq, hlo, hhi⟩
    have hP1 : (coeffSpacePoly N 2 ![γ 0, γ 1]).derivative.eval 1 = 0 :=
      (s2_u0_line_iff (by omega) γ).mpr hline_eq
    rw [mem_boundarySetZero_iff, hγ]
    refine ⟨hP1, ?_⟩
    rw [hline_eq]
    rcases eq_or_lt_of_le hlo with h0 | hpos
    · rw [← h0, mul_zero, zero_sub]
      exact (bottomVertex_odd_mem_boundarySetZero hN hodd).2
    · rcases eq_or_lt_of_le hhi with hmax | hlt
      · rw [s2_u0_upperVertex_eq (by omega) hmax]
        exact (extremalCoeffVec_two_mem_boundarySetZero (by omega)).2
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, N = 2 * m + 3 := by
          obtain ⟨k, hk⟩ := hodd
          exact ⟨k - 1, by omega⟩
        have hm_lt : 2 * m + 1 < N := by omega
        have hdeg : N + 3 ≤ 3 + 1 + 2 * (m + 1) := by omega
        have hmn1 : 1 ≤ ((coeffSpacePoly N 2 ![γ 0, ((N + 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) * γ 0 -
            ((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)]).map (algebraMap ℝ ℂ)).rootMultiplicity
              (-1) := by
          let P := coeffSpacePoly N 2 ![γ 0, ((N + 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) * γ 0 -
            ((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)]
          have hP0 : P ≠ 0 := by
            dsimp only [P]; rw [coeffSpacePoly_eq_antisymmetricReciprocalPoly]
            exact antisymmetricReciprocalPoly_ne_zero N 2 (coeffExt_zero 2 _)
          refine (Polynomial.rootMultiplicity_pos (Polynomial.map_ne_zero hP0)).mpr ?_
          rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, Polynomial.aeval_def,
            show (-1 : ℂ) = algebraMap ℝ ℂ (-1) by simp, Polynomial.eval₂_hom]
          dsimp only [P]
          rw [eval_neg_one_coeffSpacePoly_of_odd ⟨m, by omega⟩, map_zero]
        refine s2_u0_allRoots_of_right_endpoint (by omega) hm_lt hlt hdeg hmn1 fun b hb ↦ ?_
        let γ₂ := ((N + 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) * γ 0 -
          ((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)
        let S : ℝ → ℝ := fun t ↦ trigSinSum N 2 (coeffExt 2 ![γ 0, γ₂]) t
        obtain ⟨hd1, _, _⟩ := s2_trig_derivs (by omega : 1 ≤ N) (γ 0) γ₂
        have hSpi : S Real.pi = 0 := by
          dsimp only [S]
          rw [trigSinSum_two_eq (by omega), hm]
          have ha : (((2 * m + 3 + 3 : ℕ) : ℝ) / 2) * Real.pi =
              ((m + 3 : ℕ) : ℝ) * Real.pi := by push_cast; ring
          have hb' : (((2 * m + 3 + 1 : ℕ) : ℝ) / 2) * Real.pi =
              ((m + 2 : ℕ) : ℝ) * Real.pi := by push_cast; ring
          have hc : (((2 * m + 3 - 1 : ℕ) : ℝ) / 2) * Real.pi =
              ((m + 1 : ℕ) : ℝ) * Real.pi := by
            rw [Nat.cast_sub (by omega : 1 ≤ 2 * m + 3)]; push_cast; ring
          rw [ha, hb', hc, Real.sin_nat_mul_pi, Real.sin_nat_mul_pi, Real.sin_nat_mul_pi]
          ring
        have hd_pi : (((N + 3 : ℕ) : ℝ) / 2) * Real.cos ((((N + 3 : ℕ) : ℝ) / 2) * Real.pi) -
            (γ 0) * (((N + 1 : ℕ) : ℝ) / 2) * Real.cos ((((N + 1 : ℕ) : ℝ) / 2) * Real.pi) +
            γ₂ * (((N - 1 : ℕ) : ℝ) / 2) * Real.cos ((((N - 1 : ℕ) : ℝ) / 2) * Real.pi) =
            (-1 : ℝ) ^ (m + 1) * (((N + 1 : ℕ) : ℝ) * γ 0) := by
          have ha : (((N + 3 : ℕ) : ℝ) / 2) * Real.pi = ((m + 3 : ℕ) : ℝ) * Real.pi := by
            rw [hm]; push_cast; ring
          have hb' : (((N + 1 : ℕ) : ℝ) / 2) * Real.pi = ((m + 2 : ℕ) : ℝ) * Real.pi := by
            rw [hm]; push_cast; ring
          have hc : (((N - 1 : ℕ) : ℝ) / 2) * Real.pi = ((m + 1 : ℕ) : ℝ) * Real.pi := by
            rw [hm, Nat.cast_sub (by omega : 1 ≤ 2 * m + 3)]; push_cast; ring
          rw [ha, hb', hc, Real.cos_nat_mul_pi, Real.cos_nat_mul_pi, Real.cos_nat_mul_pi]
          have hp3 : (-1 : ℝ) ^ (m + 3) = (-1 : ℝ) ^ (m + 1) := by
            rw [show m + 3 = m + 1 + 2 by omega, pow_add]; norm_num
          have hp2 : (-1 : ℝ) ^ (m + 2) = -(-1 : ℝ) ^ (m + 1) := by
            rw [show m + 2 = m + 1 + 1 by omega, pow_succ]; ring
          rw [hp3, hp2]
          dsimp only [γ₂]
          rw [Nat.cast_sub (by omega : 1 ≤ N)]
          push_cast
          rw [Nat.cast_sub (by omega : 1 ≤ N)] at hNm1
          push_cast at hNm1
          field_simp [hNm1]
          ring
        have hs_pos : 0 < (-((-1 : ℝ) ^ m)) *
            ((-1 : ℝ) ^ (m + 1) * (((N + 1 : ℕ) : ℝ) * γ 0)) := by
          have hp : (-((-1 : ℝ) ^ m)) * (-1 : ℝ) ^ (m + 1) = 1 := by
            have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
              rw [← pow_add, ← two_mul, (even_two_mul m).neg_one_pow]
            rw [pow_succ]; linear_combination hsq
          calc (-((-1 : ℝ) ^ m)) * ((-1 : ℝ) ^ (m + 1) * (((N + 1 : ℕ) : ℝ) * γ 0))
            _ = ((-((-1 : ℝ) ^ m)) * (-1 : ℝ) ^ (m + 1)) * (((N + 1 : ℕ) : ℝ) * γ 0) := by ring
            _ = ((N + 1 : ℕ) : ℝ) * γ 0 := by rw [hp, one_mul]
            _ > 0 := by positivity
        obtain ⟨c, hc_mem, hc_pos⟩ :=
          exists_mul_pos_Ioo_left_pi hb hSpi (hd_pi ▸ hd1 Real.pi) hs_pos
        exact ⟨c, ⟨hc_mem.1, hc_mem.2.le⟩, hc_pos⟩

/-- Exact characterization of `boundarySetPi N 2` for `3 ≤ N` and `Odd N`:
$\gamma \in U_\pi \iff \gamma_2 = -\frac{N+1}{N-1}\gamma_1 - \frac{N+3}{N-1}$ and
$-2\frac{N+3}{N} \le \gamma_1 \le 0$. -/
theorem mem_boundarySetPi_two_iff_of_odd {N : ℕ} (hN : 3 ≤ N) (hodd : Odd N) (γ : Fin 2 → ℝ) :
    γ ∈ boundarySetPi N 2 ↔
      γ 1 = -(((N + 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)) * γ 0 -
        ((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) ∧
      -(2 * ((N + 3 : ℕ) : ℝ) / (N : ℝ)) ≤ γ 0 ∧ γ 0 ≤ 0 := by
  rw [mem_boundarySetPi_two_iff_mem_boundarySetZero_of_odd (by omega) hodd,
    mem_boundarySetZero_two_iff_of_odd hN hodd]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- Sharp repaired characterization of `boundarySetZero N 2` for even `N ≥ 2`:
$\gamma \in U_0 \iff \gamma_2 = \frac{N+1}{N-1}\gamma_1 - \frac{N+3}{N-1}$ and
$\frac{2}{N} \le \gamma_1 \le 2\frac{N+3}{N}$. -/
theorem mem_boundarySetZero_two_iff_of_even {N : ℕ} (hN : 2 ≤ N) (heven : Even N)
    (γ : Fin 2 → ℝ) :
    γ ∈ boundarySetZero N 2 ↔
      γ 1 = ((N + 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) * γ 0 -
        ((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) ∧
      2 / (N : ℝ) ≤ γ 0 ∧ γ 0 ≤ 2 * ((N + 3 : ℕ) : ℝ) / (N : ℝ) := by
  have hγ : γ = ![γ 0, γ 1] := by ext i; fin_cases i <;> rfl
  have hNm1 : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · intro hmem
    rw [mem_boundarySetZero_iff, hγ] at hmem
    rcases hmem with ⟨hP1, hcircle⟩
    have hline_eq := (s2_u0_line_iff hN γ).mp hP1
    refine ⟨hline_eq, ?_, ?_⟩
    · have h0 : 0 < (coeffSpacePoly N 2 ![γ 0, γ 1]).eval 0 := by
        rw [eval_zero_coeffSpacePoly_two]; norm_num
      have hn1 := eval_neg_one_nonneg_of_pos_zero_allRootsOnUnitCircle h0 hcircle
      rw [eval_neg_one_coeffSpacePoly_two_of_even heven, hline_eq] at hn1
      have hmul : 2 * (1 + γ 0 + (((N + 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) * γ 0 -
          ((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ))) =
          4 * ((N : ℝ) * γ 0 - 2) / ((N - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ N)]
        push_cast
        rw [Nat.cast_sub (by omega : 1 ≤ N)] at hNm1
        push_cast at hNm1
        field_simp [hNm1]
        ring
      rw [hmul, le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < N - 1)), zero_mul] at hn1
      exact (div_le_iff₀' hNpos).mpr (by linarith)
    · have hbound := abs_apply_le_extremalGamma_of_allRootsOnUnitCircle hN hcircle ⟨0, by decide⟩
      have hext : extremalGamma N 2 1 = 2 * ((N + 3 : ℕ) : ℝ) / (N : ℝ) := by
        simp [extremalGamma_def]; ring
      rw [hext] at hbound
      exact (abs_le.mp hbound).2
  · rintro ⟨hline_eq, hlo, hhi⟩
    have hP1 : (coeffSpacePoly N 2 ![γ 0, γ 1]).derivative.eval 1 = 0 :=
      (s2_u0_line_iff hN γ).mpr hline_eq
    rw [mem_boundarySetZero_iff, hγ]
    refine ⟨hP1, ?_⟩
    rw [hline_eq]
    rcases eq_or_lt_of_le hlo with hmin | hgt
    · rw [← hmin]
      have hbot := bottomVertex_even_mem_boundarySetZero_inter_boundarySetPi hN heven
      have hbot_vec : ![(2 : ℝ) / (N : ℝ),
          ((N + 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) * (2 / (N : ℝ)) -
            ((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)] =
          ![2 / (N : ℝ), -(((N + 2 : ℕ) : ℝ) / (N : ℝ))] := by
        ext i; fin_cases i
        · rfl
        · change ((N + 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) * (2 / (N : ℝ)) -
              ((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) = -(((N + 2 : ℕ) : ℝ) / (N : ℝ))
          rw [Nat.cast_sub (by omega : 1 ≤ N)]
          push_cast
          rw [Nat.cast_sub (by omega : 1 ≤ N)] at hNm1
          push_cast at hNm1
          field_simp [hN0, hNm1]
          ring
      rw [hbot_vec]
      exact hbot.1.2
    · rcases eq_or_lt_of_le hhi with hmax | hlt
      · rw [s2_u0_upperVertex_eq hN hmax]
        exact (extremalCoeffVec_two_mem_boundarySetZero hN).2
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, N = 2 * m + 2 := by
          obtain ⟨k, hk⟩ := heven
          exact ⟨k - 1, by omega⟩
        have hm_lt : 2 * m + 1 < N := by omega
        have hdeg : N + 3 ≤ 3 + 0 + 2 * (m + 1) := by omega
        refine s2_u0_allRoots_of_right_endpoint hN hm_lt hlt hdeg (Nat.zero_le _) fun b hb ↦ ?_
        refine ⟨Real.pi, ⟨hb, le_rfl⟩, ?_⟩
        dsimp only
        rw [trigSinSum_two_eq (by omega), hm]
        have ha : (((2 * m + 2 + 3 : ℕ) : ℝ) / 2) * Real.pi =
            ((m + 2 : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by push_cast; ring
        have hb' : (((2 * m + 2 + 1 : ℕ) : ℝ) / 2) * Real.pi =
            ((m + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by push_cast; ring
        have hc : (((2 * m + 2 - 1 : ℕ) : ℝ) / 2) * Real.pi =
            (m : ℝ) * Real.pi + Real.pi / 2 := by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * m + 2)]; push_cast; ring
        rw [ha, hb', hc, sin_nat_mul_pi_add_half', sin_nat_mul_pi_add_half',
          sin_nat_mul_pi_add_half']
        have hp2 : (-1 : ℝ) ^ (m + 2) = (-1 : ℝ) ^ m := by rw [pow_add]; norm_num
        have hp1 : (-1 : ℝ) ^ (m + 1) = -(-1 : ℝ) ^ m := by rw [pow_succ]; ring
        rw [hp2, hp1]
        have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
          rw [← pow_add, ← two_mul, (even_two_mul m).neg_one_pow]
        have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hnum_pos : 0 < 2 * (N : ℝ) * γ 0 - 4 := by
          have := (div_lt_iff₀ hNpos).mp hgt
          linarith
        have hfac : (-1 : ℝ) ^ m *
            ((-1 : ℝ) ^ m - γ 0 * -(-1 : ℝ) ^ m +
              (((N + 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) * γ 0 -
                ((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)) * (-1 : ℝ) ^ m) =
            (2 * (N : ℝ) * γ 0 - 4) / ((N - 1 : ℕ) : ℝ) := by
          have hl : (-1 : ℝ) ^ m *
              ((-1 : ℝ) ^ m - γ 0 * -(-1 : ℝ) ^ m +
                (((N + 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) * γ 0 -
                  ((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)) * (-1 : ℝ) ^ m) =
              (1 + γ 0 + (((N + 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) * γ 0 -
                ((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ))) * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) := by
            ring
          rw [hl, hsq, mul_one, Nat.cast_sub (by omega : 1 ≤ N)]
          push_cast
          rw [Nat.cast_sub (by omega : 1 ≤ N)] at hNm1
          push_cast at hNm1
          field_simp [hNm1]
          ring
        rw [← hm, hfac]
        exact div_pos hnum_pos hNm1_pos

/-- Concrete universal erratum witness for `main.tex` line 551: for every even `N ≥ 2`, the lower
endpoint `![0, -(N + 3) / (N - 1)]` has `P(-1) = -8 / (N - 1) < 0` and therefore does not belong
to `boundarySetZero N 2` (or `unitCircleCoeffSet N 2`). -/
theorem zero_bottom_not_mem_boundarySetZero_two_of_even {N : ℕ} (hN : 2 ≤ N) (heven : Even N) :
    (coeffSpacePoly N 2 ![0, -(((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ))]).eval (-1) =
        -8 / ((N - 1 : ℕ) : ℝ) ∧
      (coeffSpacePoly N 2 ![0, -(((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ))]).eval (-1) < 0 ∧
      ![(0 : ℝ), -(((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ))] ∉ unitCircleCoeffSet N 2 ∧
      ![(0 : ℝ), -(((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ))] ∉ boundarySetZero N 2 := by
  have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hev : (coeffSpacePoly N 2 ![0, -(((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ))]).eval (-1) =
      -8 / ((N - 1 : ℕ) : ℝ) := by
    rw [eval_neg_one_coeffSpacePoly_two_of_even heven]
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ N)] at hNm1_pos
    push_cast at hNm1_pos
    field_simp [hNm1_pos.ne']
    ring
  have hneg : (coeffSpacePoly N 2 ![0, -(((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ))]).eval (-1) < 0 :=
    by rw [hev]; exact div_neg_of_neg_of_pos (by norm_num) hNm1_pos
  have hnot_u : ![(0 : ℝ), -(((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ))] ∉ unitCircleCoeffSet N 2 := by
    intro hc
    rw [mem_unitCircleCoeffSet_iff] at hc
    have h0 : 0 < (coeffSpacePoly N 2 ![0, -(((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ))]).eval 0 := by
      rw [eval_zero_coeffSpacePoly_two]; norm_num
    have hge := eval_neg_one_nonneg_of_pos_zero_allRootsOnUnitCircle h0 hc
    linarith
  exact ⟨hev, hneg, hnot_u, fun hb ↦ hnot_u hb.2⟩

/-- Refutation of the unqualified `main.tex` line 551 claim for even `N ≥ 2`: for every even
`N ≥ 2`, `![0, -(N + 3) / (N - 1)]` fails to belong to `boundarySetZero N 2`. -/
theorem not_forall_even_boundarySetZero_two_zero_left :
    ¬ (∀ N : ℕ, 2 ≤ N → Even N →
      ![(0 : ℝ), -(((N + 3 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ))] ∈ boundarySetZero N 2) := by
  intro hall
  exact (zero_bottom_not_mem_boundarySetZero_two_of_even (le_refl 2) (by decide)).2.2.2
    (hall 2 (le_refl 2) (by decide))

end

end Papers.arxiv_2602_19132
