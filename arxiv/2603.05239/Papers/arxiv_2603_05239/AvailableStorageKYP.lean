module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talitha Nauta, Richard Pates, "Computing
   Scaled Relative Graphs of Discrete-time LTI Systems from Data", arXiv:2603.05239 (v2),
   https://arxiv.org/abs/2603.05239, DOI: https://doi.org/10.1109/LCSYS.2026.3700680. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05239.StorageKYP

import PaperLib.Optimization.Conic.SProcedure

/-!
# Available-Storage Discrete-Time KYP Theorems and Quadratic Form Representation

This module proves the Fréchet–von Neumann–Jordan quadratic form representation and the
finite-horizon and infinite-horizon available-storage discrete-time Kalman–Yakubovich–Popov (KYP)
/ Bounded Real Lemma theorems for `StateSpaceSystem n m` (`arXiv:2603.05239v2`, Section II).

## Main declarations

- `exists_symmMatrix_eq_of_parallelogram`: quadratic form representation `V x = x ⬝ᵥ (P *ᵥ x)`.
- `storageℂ`, `storageℂ_zero`, `storageℂ_nonneg`, `continuous_storageℂ`,
  `sum_supply_le_of_dissipative`: complex storage dissipation inequality along trajectories.
- `exists_posSemidef_maxGainLMI_of_truncGain`: finite-horizon Bounded Real Lemma (`P ⪰ 0`).
- `exists_symm_dissipativeLMI_of_l2Supply`, `exists_symm_maxGainLMI_of_l2Gain`,
  `exists_symm_minGainLMI_of_l2Gain`: infinite-horizon KYP theorems for symmetric `P`.

## Source correspondence

Supports the proof of Theorem 1 (`sections/results.tex:59-170`) in Section II of
Talitha Nauta and Richard Pates, *Computing Scaled Relative Graphs of Discrete-time LTI Systems
from Data*, `arXiv:2603.05239v2`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Metric Set Submodule Topology
open scoped BigOperators MatrixOrder NNReal Real

namespace Papers.arxiv_2603_05239

/-! ### Section 1: Parallelogram Quadratic-Form Representation -/

section Parallelogram

private lemma dotProduct_self_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private lemma dotProduct_mulVec_sq_le {n : ℕ} (r x : Fin n → ℝ) :
    (r ⬝ᵥ x) ^ 2 ≤ (r ⬝ᵥ r) * (x ⬝ᵥ x) := by
  simpa only [dotProduct, pow_two] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ r x)

private lemma linear_dotProduct_bound {n : ℕ} {ι : Type*} [Fintype ι]
    (L : (Fin n → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin n → ℝ, L x ⬝ᵥ L x ≤ C * (x ⬝ᵥ x) := by
  let r : ι → Fin n → ℝ := fun i j ↦ L (Pi.single j 1) i
  refine ⟨∑ i : ι, r i ⬝ᵥ r i,
    Finset.sum_nonneg fun i _ ↦ dotProduct_self_nonneg (r i), fun x ↦ ?_⟩
  have hcoord : ∀ i : ι, L x i = r i ⬝ᵥ x := fun i ↦ by
    have hx : x = ∑ j : Fin n, x j • Pi.single j (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    simp [r, dotProduct, mul_comm]
  simp only [dotProduct, hcoord, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (r i) x
  simp only [sq] at h
  simpa only [Finset.sum_mul] using h

/-- **Fréchet–von Neumann–Jordan quadratic form representation**: any function `V : (Fin n → ℝ) → ℝ`
satisfying the parallelogram identity, quadratic scaling `V (c • x) = c ^ 2 * V x`, and a
quadratic upper bound `|V x| ≤ C * (x ⬝ᵥ x)` is represented by a symmetric matrix `P`. -/
theorem exists_symmMatrix_eq_of_parallelogram {n : ℕ} (V : (Fin n → ℝ) → ℝ)
    (hPara : ∀ x y : Fin n → ℝ, V (x + y) + V (x - y) = 2 * V x + 2 * V y)
    (hScale : ∀ (c : ℝ) (x : Fin n → ℝ), V (c • x) = c ^ 2 * V x)
    (hBound : ∃ C : ℝ, ∀ x : Fin n → ℝ, |V x| ≤ C * (x ⬝ᵥ x)) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.IsSymm ∧ ∀ x : Fin n → ℝ, V x = x ⬝ᵥ (P *ᵥ x) := by
  obtain ⟨C₀, hC₀⟩ := hBound
  set C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right C₀ 0
  have hC : ∀ x : Fin n → ℝ, |V x| ≤ C * (x ⬝ᵥ x) := fun x ↦
    (hC₀ x).trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (dotProduct_self_nonneg x))
  have hV0 : V 0 = 0 := by simpa using hScale 0 0
  have hVneg : ∀ x : Fin n → ℝ, V (-x) = V x := fun x ↦ by
    rw [← neg_one_smul ℝ x, hScale (-1) x]; ring
  let B : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x y ↦ (1 / 4 : ℝ) * (V (x + y) - V (x - y))
  have hB_symm : ∀ x y, B x y = B y x := fun x y ↦ by
    dsimp [B]
    rw [add_comm x y, ← neg_sub y x, hVneg]
  have hB_diag : ∀ x, B x x = V x := fun x ↦ by
    dsimp [B]
    rw [sub_self, hV0, show x + x = (2 : ℝ) • x by ext i; simp; ring, hScale 2 x]
    ring
  have hB_add : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y := fun x₁ x₂ y ↦ by
    let f : (Fin n → ℝ) → ℝ := fun z ↦ V (z + y) - V (z - y)
    have hf_para : ∀ u v, f (u + v) + f (u - v) = 2 * f u := fun u v ↦ by
      have h1 := hPara (u + y) v
      have h2 := hPara (u - y) v
      rw [show u + y + v = u + v + y by abel, show u + y - v = u - v + y by abel] at h1
      rw [show u - y + v = u + v - y by abel, show u - y - v = u - v - y by abel] at h2
      dsimp [f]; linarith
    have hf0 : f 0 = 0 := by
      dsimp [f]; rw [zero_add, zero_sub, hVneg, sub_self]
    have hf2 : ∀ u, f ((2 : ℝ) • u) = 2 * f u := fun u ↦ by
      have h := hf_para u u
      rw [sub_self, hf0, add_zero, show u + u = (2 : ℝ) • u by ext i; simp; ring] at h
      exact h
    let u : Fin n → ℝ := (1 / 2 : ℝ) • (x₁ + x₂)
    let v : Fin n → ℝ := (1 / 2 : ℝ) • (x₁ - x₂)
    have huv1 : u + v = x₁ := by ext i; simp [u, v]; ring
    have huv2 : u - v = x₂ := by ext i; simp [u, v]; ring
    have hu2 : (2 : ℝ) • u = x₁ + x₂ := by ext i; simp [u]; ring
    have hsum : f (x₁ + x₂) = f x₁ + f x₂ := by
      have h := hf_para u v
      rw [huv1, huv2, ← hf2 u, hu2] at h
      exact h.symm
    dsimp [B]
    change (1 / 4 : ℝ) * f (x₁ + x₂) = (1 / 4 : ℝ) * f x₁ + (1 / 4 : ℝ) * f x₂
    linarith
  have hB_nat : ∀ (k : ℕ) (x y : Fin n → ℝ), B ((k : ℝ) • x) y = (k : ℝ) * B x y := by
    intro k x y
    induction k with
    | zero =>
      have h0 : B 0 y = 0 := by
        have h := hB_add 0 0 y
        rw [add_zero] at h
        linarith
      simpa using h0
    | succ k ih =>
      rw [Nat.cast_succ, add_smul, one_smul, hB_add, ih, add_mul, one_mul]
  have hB_rat : ∀ (q : ℚ) (x y : Fin n → ℝ), B ((q : ℝ) • x) y = (q : ℝ) * B x y := by
    intro q x y
    have hneg_smul : ∀ z : Fin n → ℝ, B (-z) y = -B z y := fun z ↦ by
      have h := hB_add z (-z) y
      have h0 : B 0 y = 0 := by simpa using hB_nat 0 x y
      rw [add_neg_cancel, h0] at h
      linarith
    have hden_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
    have hden_ne : (q.den : ℝ) ≠ 0 := hden_pos.ne'
    have hmul_den : (q.den : ℝ) * B ((q : ℝ) • x) y = (q.num : ℝ) * B x y := by
      rw [← hB_nat q.den ((q : ℝ) • x) y, smul_smul, Rat.cast_def q, mul_div_cancel₀ _ hden_ne]
      rcases Int.eq_nat_or_neg q.num with ⟨m, hm | hm⟩
      · rw [hm, Int.cast_natCast]
        exact hB_nat m x y
      · rw [hm, Int.cast_neg, Int.cast_natCast, neg_smul, hneg_smul, hB_nat m x y, neg_mul]
    calc B ((q : ℝ) • x) y
        = ((q.den : ℝ) * B ((q : ℝ) • x) y) / (q.den : ℝ) := by
          rw [mul_div_cancel_left₀ _ hden_ne]
      _ = ((q.num : ℝ) * B x y) / (q.den : ℝ) := by rw [hmul_den]
      _ = ((q.num : ℝ) / (q.den : ℝ)) * B x y := by ring
      _ = (q : ℝ) * B x y := by rw [← Rat.cast_def q]
  have hB_small : ∀ (r : ℝ) (x y : Fin n → ℝ),
      |B (r • x) y| ≤ |r| * ((3 / 2 : ℝ) * C * (x ⬝ᵥ x + 2 * (y ⬝ᵥ y))) := by
    intro r x y
    by_cases hr : r = 0
    · subst hr
      have h0 : B 0 y = 0 := by simpa using hB_rat 0 x y
      simp [h0]
    · have hr_pos : 0 < |r| := abs_pos.mpr hr
      have hlt : (1 : ℝ) / (2 * |r|) < 1 / |r| := by
        rw [div_lt_div_iff₀ (by positivity) hr_pos]
        nlinarith
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have hq_pos : (0 : ℝ) < (q : ℝ) := lt_trans (by positivity) hq1
      set z : Fin n → ℝ := r • x
      have hquad : 2 * V ((q : ℝ) • z + y) =
          2 * (q : ℝ) ^ 2 * V z + 2 * V y + 4 * (q : ℝ) * B z y := by
        have hp := hPara ((q : ℝ) • z) y
        have hs := hScale (q : ℝ) z
        have hrq := hB_rat q z y
        have hm : V ((q : ℝ) • z + y) - V ((q : ℝ) • z - y) = 4 * B ((q : ℝ) • z) y := by
          dsimp [B]; ring
        linarith
      have hdot_bound : ((q : ℝ) • z + y) ⬝ᵥ ((q : ℝ) • z + y) ≤
          2 * (q : ℝ) ^ 2 * (z ⬝ᵥ z) + 2 * (y ⬝ᵥ y) := by
        have hnn := dotProduct_self_nonneg ((q : ℝ) • z - y)
        have hexp : ((q : ℝ) • z + y) ⬝ᵥ ((q : ℝ) • z + y) +
            ((q : ℝ) • z - y) ⬝ᵥ ((q : ℝ) • z - y) =
            2 * (q : ℝ) ^ 2 * (z ⬝ᵥ z) + 2 * (y ⬝ᵥ y) := by
          simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        linarith
      have habs_qB : 2 * (q : ℝ) * |B z y| ≤
          3 * C * ((q : ℝ) ^ 2 * (z ⬝ᵥ z) + (y ⬝ᵥ y)) := by
        have h1 : 4 * (q : ℝ) * |B z y| = |4 * (q : ℝ) * B z y| := by
          rw [mul_assoc (4 : ℝ) (q : ℝ) (B z y), abs_mul (4 : ℝ), abs_mul (q : ℝ),
            abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hq_pos, mul_assoc]
        have h2 : |4 * (q : ℝ) * B z y| ≤
            2 * |V ((q : ℝ) • z + y)| + 2 * (q : ℝ) ^ 2 * |V z| + 2 * |V y| := by
          have heq : 4 * (q : ℝ) * B z y =
              2 * V ((q : ℝ) • z + y) - 2 * (q : ℝ) ^ 2 * V z - 2 * V y := by linarith
          rw [heq]
          have htri1 := abs_sub (2 * V ((q : ℝ) • z + y) - 2 * (q : ℝ) ^ 2 * V z) (2 * V y)
          have htri2 := abs_sub (2 * V ((q : ℝ) • z + y)) (2 * (q : ℝ) ^ 2 * V z)
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri1 htri2
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sq] at htri2
          linarith
        have h3 : 2 * |V ((q : ℝ) • z + y)| + 2 * (q : ℝ) ^ 2 * |V z| + 2 * |V y| ≤
            2 * (C * (((q : ℝ) • z + y) ⬝ᵥ ((q : ℝ) • z + y))) +
              2 * (q : ℝ) ^ 2 * (C * (z ⬝ᵥ z)) + 2 * (C * (y ⬝ᵥ y)) := by
          gcongr
          · exact hC _
          · exact hC _
          · exact hC _
        have h4 : 2 * (C * (((q : ℝ) • z + y) ⬝ᵥ ((q : ℝ) • z + y))) ≤
            2 * (C * (2 * (q : ℝ) ^ 2 * (z ⬝ᵥ z) + 2 * (y ⬝ᵥ y))) := by
          gcongr
        linarith
      have hdiv : |B z y| ≤ (3 / 2 : ℝ) * C * ((q : ℝ) * (z ⬝ᵥ z) + (y ⬝ᵥ y) / (q : ℝ)) := by
        have hmul : 2 * (q : ℝ) * |B z y| ≤
            2 * (q : ℝ) * ((3 / 2 : ℝ) * C * ((q : ℝ) * (z ⬝ᵥ z) + (y ⬝ᵥ y) / (q : ℝ))) := by
          have hqne : (q : ℝ) ≠ 0 := hq_pos.ne'
          calc 2 * (q : ℝ) * |B z y|
              ≤ 3 * C * ((q : ℝ) ^ 2 * (z ⬝ᵥ z) + (y ⬝ᵥ y)) := habs_qB
            _ = 2 * (q : ℝ) * ((3 / 2 : ℝ) * C * ((q : ℝ) * (z ⬝ᵥ z) + (y ⬝ᵥ y) / (q : ℝ))) := by
                field_simp [hqne]
        exact le_of_mul_le_mul_left hmul (by positivity)
      have hz_dot : z ⬝ᵥ z = r ^ 2 * (x ⬝ᵥ x) := by
        simp only [z, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      have hterm1 : (q : ℝ) * (z ⬝ᵥ z) ≤ |r| * (x ⬝ᵥ x) := by
        rw [hz_dot]
        calc (q : ℝ) * (r ^ 2 * (x ⬝ᵥ x))
            ≤ (1 / |r|) * (|r| ^ 2 * (x ⬝ᵥ x)) := by
              rw [sq_abs]
              exact mul_le_mul_of_nonneg_right hq2.le
                (mul_nonneg (sq_nonneg _) (dotProduct_self_nonneg x))
          _ = |r| * (x ⬝ᵥ x) := by field_simp [hr_pos.ne']
      have hterm2 : (y ⬝ᵥ y) / (q : ℝ) ≤ 2 * |r| * (y ⬝ᵥ y) := by
        have hinv : (1 : ℝ) / (q : ℝ) ≤ 2 * |r| := by
          rw [div_le_iff₀ hq_pos]
          have h1' : 1 ≤ (q : ℝ) * (2 * |r|) := (div_le_iff₀ (by positivity)).mp hq1.le
          linarith
        calc (y ⬝ᵥ y) / (q : ℝ) = (y ⬝ᵥ y) * (1 / (q : ℝ)) := by ring
          _ ≤ (y ⬝ᵥ y) * (2 * |r|) := mul_le_mul_of_nonneg_left hinv (dotProduct_self_nonneg y)
          _ = 2 * |r| * (y ⬝ᵥ y) := by ring
      calc |B z y|
          ≤ (3 / 2 : ℝ) * C * ((q : ℝ) * (z ⬝ᵥ z) + (y ⬝ᵥ y) / (q : ℝ)) := hdiv
        _ ≤ (3 / 2 : ℝ) * C * (|r| * (x ⬝ᵥ x) + 2 * |r| * (y ⬝ᵥ y)) := by
            gcongr
        _ = |r| * ((3 / 2 : ℝ) * C * (x ⬝ᵥ x + 2 * (y ⬝ᵥ y))) := by ring
  have hB_smul : ∀ (c : ℝ) (x y : Fin n → ℝ), B (c • x) y = c * B x y := by
    intro c x y
    rw [← sub_eq_zero, ← abs_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
    rw [zero_add]
    set M : ℝ := (3 / 2 : ℝ) * C * (x ⬝ᵥ x + 2 * (y ⬝ᵥ y)) + |B x y| + 1
    have hM_pos : 0 < M := by
      have h1 : 0 ≤ (3 / 2 : ℝ) * C * (x ⬝ᵥ x + 2 * (y ⬝ᵥ y)) := by
        have hxx := dotProduct_self_nonneg x
        have hyy := dotProduct_self_nonneg y
        positivity
      have hab : 0 ≤ |B x y| := abs_nonneg (B x y)
      dsimp only [M]
      linarith
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show c - ε / M < c + ε / M by
      linarith [div_pos hε hM_pos])
    have hcq : |c - (q : ℝ)| < ε / M := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsplit : B (c • x) y - c * B x y =
        B ((c - (q : ℝ)) • x) y + ((q : ℝ) - c) * B x y := by
      have hsm : c • x = (c - (q : ℝ)) • x + (q : ℝ) • x := by
        rw [← add_smul, sub_add_cancel]
      rw [hsm, hB_add, hB_rat q x y]
      ring
    rw [hsplit]
    have htri := abs_add_le (B ((c - (q : ℝ)) • x) y) (((q : ℝ) - c) * B x y)
    have h1 := hB_small (c - (q : ℝ)) x y
    have h2 : |((q : ℝ) - c) * B x y| = |c - (q : ℝ)| * |B x y| := by
      rw [abs_mul, abs_sub_comm]
    have h3 : |c - (q : ℝ)| * M ≤ ε := by
      have hlt := mul_lt_mul_of_pos_right hcq hM_pos
      rw [div_mul_cancel₀ _ hM_pos.ne'] at hlt
      exact hlt.le
    calc |B ((c - (q : ℝ)) • x) y + ((q : ℝ) - c) * B x y|
        ≤ |B ((c - (q : ℝ)) • x) y| + |((q : ℝ) - c) * B x y| := htri
      _ ≤ |c - (q : ℝ)| * ((3 / 2 : ℝ) * C * (x ⬝ᵥ x + 2 * (y ⬝ᵥ y))) +
            |c - (q : ℝ)| * |B x y| := by linarith
      _ ≤ |c - (q : ℝ)| * M := by
          dsimp [M]; nlinarith [abs_nonneg (c - (q : ℝ))]
      _ ≤ ε := h3
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ B (Pi.single i 1) (Pi.single j 1)
  refine ⟨P, Matrix.ext fun i j ↦ ?_, fun x ↦ ?_⟩
  · simp [P, hB_symm]
  · have hB_smul_r : ∀ (c : ℝ) (x y : Fin n → ℝ), B x (c • y) = c * B x y := fun c x y ↦ by
      rw [hB_symm, hB_smul, hB_symm]
    have hB_add_r : ∀ x y₁ y₂ : Fin n → ℝ, B x (y₁ + y₂) = B x y₁ + B x y₂ := fun x y₁ y₂ ↦ by
      rw [hB_symm, hB_add, hB_symm y₁ x, hB_symm y₂ x]
    have hB_sum_l : ∀ (s : Finset (Fin n)) (f : Fin n → Fin n → ℝ) (y : Fin n → ℝ),
        B (∑ i ∈ s, f i) y = ∑ i ∈ s, B (f i) y := by
      intro s f y
      classical
      induction s using Finset.induction_on with
      | empty => simpa using hB_rat 0 0 y
      | insert a s ha ih => rw [Finset.sum_insert ha, hB_add, ih, Finset.sum_insert ha]
    have hB_sum_r : ∀ (x : Fin n → ℝ) (s : Finset (Fin n)) (f : Fin n → Fin n → ℝ),
        B x (∑ j ∈ s, f j) = ∑ j ∈ s, B x (f j) := fun x s f ↦ by
      rw [hB_symm, hB_sum_l]
      exact Finset.sum_congr rfl fun j _ ↦ hB_symm (f j) x
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
      ext i; simp [Pi.single_apply]
    rw [← hB_diag x]
    conv_lhs => arg 1; rw [hx]
    rw [hB_sum_l]
    simp only [hB_smul]
    conv_lhs =>
      arg 2; ext i; arg 2; rw [hx]
    simp only [hB_sum_r, hB_smul_r, dotProduct, Matrix.mulVec, P, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end Parallelogram

/-! ### Section 2: Available-Storage Discrete-Time KYP Theorems -/

section AvailableStorageKYP

variable {n m : ℕ}

private lemma neg_blockLMI_posSemidef_iff {M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ}
    (hM : M.IsSymm) :
    (-M).PosSemidef ↔
      ∀ (x : Fin n → ℝ) (u : Fin m → ℝ), Sum.elim x u ⬝ᵥ (M *ᵥ Sum.elim x u) ≤ 0 := by
  rw [show (-M).PosSemidef ↔ M ≤ 0 from by rw [Matrix.le_iff, zero_sub],
    Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
  refine ⟨fun h x u ↦ h.2 (Sum.elim x u), fun h ↦ ⟨hM, fun v ↦ ?_⟩⟩
  rw [← Sum.elim_comp_inl_inr v]
  exact h (v ∘ Sum.inl) (v ∘ Sum.inr)

/-- Complex quadratic storage function `V(z) = Re(z)ᵀ P Re(z) + Im(z)ᵀ P Im(z)`. -/
def storageℂ (P : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℂ) : ℝ :=
  complexVecToRe z ⬝ᵥ (P *ᵥ complexVecToRe z) +
    complexVecToIm z ⬝ᵥ (P *ᵥ complexVecToIm z)

@[simp]
theorem storageℂ_zero (P : Matrix (Fin n) (Fin n) ℝ) : storageℂ P 0 = 0 := by
  simp [storageℂ]

theorem storageℂ_nonneg {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (z : Fin n → ℂ) : 0 ≤ storageℂ P z := by
  refine add_nonneg ?_ ?_
  · simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg (complexVecToRe z)
  · simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg (complexVecToIm z)

private lemma continuous_dotProduct_mulVec {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun v : Fin n → ℝ ↦ v ⬝ᵥ (P *ᵥ v)) := by
  classical
  have h : ∀ s : Finset (Fin n),
      Continuous (fun v : Fin n → ℝ ↦ ∑ i ∈ s, v i * (P *ᵥ v) i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      refine ((continuous_apply a).mul ?_).add ih
      have hrow : ∀ t : Finset (Fin n),
          Continuous (fun v : Fin n → ℝ ↦ ∑ j ∈ t, P a j * v j) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert b t hb ih2 =>
          simp_rw [Finset.sum_insert hb]
          exact (continuous_const.mul (continuous_apply b)).add ih2
      exact hrow Finset.univ
  exact h Finset.univ

theorem continuous_storageℂ (P : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (storageℂ P : (Fin n → ℂ) → ℝ) := by
  have hre : Continuous (complexVecToRe : (Fin n → ℂ) → (Fin n → ℝ)) :=
    continuous_pi fun i ↦ by
      simp_rw [complexVecToRe_apply]
      exact Complex.continuous_re.comp (continuous_apply i)
  have him : Continuous (complexVecToIm : (Fin n → ℂ) → (Fin n → ℝ)) :=
    continuous_pi fun i ↦ by
      simp_rw [complexVecToIm_apply]
      exact Complex.continuous_im.comp (continuous_apply i)
  exact ((continuous_dotProduct_mulVec P).comp hre).add
    ((continuous_dotProduct_mulVec P).comp him)

/-- Finite-horizon dissipation inequality for `storageℂ P` along complex system trajectories. -/
theorem sum_supply_le_of_dissipative (sys : StateSpaceSystem n m)
    {P : Matrix (Fin n) (Fin n) ℝ} (q r : ℝ)
    (hDiss : ∀ (x : Fin n → ℝ) (u : Fin m → ℝ),
      (sys.A *ᵥ x + sys.B *ᵥ u) ⬝ᵥ (P *ᵥ (sys.A *ᵥ x + sys.B *ᵥ u)) - x ⬝ᵥ (P *ᵥ x) +
        q * ((sys.C *ᵥ x + sys.D *ᵥ u) ⬝ᵥ (sys.C *ᵥ x + sys.D *ᵥ u)) + r * (u ⬝ᵥ u) ≤ 0)
    (u : ℕ → Fin m → ℂ) (K : ℕ) :
    storageℂ P (stateSeqℂ sys u K) +
      ∑ k ∈ Finset.range K,
        (q * (∑ i : Fin m, ‖outputSeqℂ sys u k i‖ ^ 2) + r * (∑ i : Fin m, ‖u k i‖ ^ 2)) ≤ 0 := by
  have hstep : ∀ k : ℕ,
      storageℂ P (stateSeqℂ sys u (k + 1)) - storageℂ P (stateSeqℂ sys u k) +
        (q * (∑ i : Fin m, ‖outputSeqℂ sys u k i‖ ^ 2) + r * (∑ i : Fin m, ‖u k i‖ ^ 2)) ≤ 0 := by
    intro k
    have h1 := hDiss (complexVecToRe (stateSeqℂ sys u k)) (complexVecToRe (u k))
    have h2 := hDiss (complexVecToIm (stateSeqℂ sys u k)) (complexVecToIm (u k))
    have hxre : complexVecToRe (stateSeqℂ sys u (k + 1)) =
        sys.A *ᵥ complexVecToRe (stateSeqℂ sys u k) + sys.B *ᵥ complexVecToRe (u k) := by
      rw [stateSeqℂ_succ, complexVecToRe_add, complexVecToRe_map_ofReal_mulVec,
        complexVecToRe_map_ofReal_mulVec]
    have hxim : complexVecToIm (stateSeqℂ sys u (k + 1)) =
        sys.A *ᵥ complexVecToIm (stateSeqℂ sys u k) + sys.B *ᵥ complexVecToIm (u k) := by
      rw [stateSeqℂ_succ, complexVecToIm_add, complexVecToIm_map_ofReal_mulVec,
        complexVecToIm_map_ofReal_mulVec]
    have hyre : complexVecToRe (outputSeqℂ sys u k) =
        sys.C *ᵥ complexVecToRe (stateSeqℂ sys u k) + sys.D *ᵥ complexVecToRe (u k) := by
      rw [outputSeqℂ_apply, complexVecToRe_add, complexVecToRe_map_ofReal_mulVec,
        complexVecToRe_map_ofReal_mulVec]
    have hyim : complexVecToIm (outputSeqℂ sys u k) =
        sys.C *ᵥ complexVecToIm (stateSeqℂ sys u k) + sys.D *ᵥ complexVecToIm (u k) := by
      rw [outputSeqℂ_apply, complexVecToIm_add, complexVecToIm_map_ofReal_mulVec,
        complexVecToIm_map_ofReal_mulVec]
    rw [← hxre, ← hyre] at h1
    rw [← hxim, ← hyim] at h2
    rw [sum_norm_sq_eq_dotProduct_re_add_im (outputSeqℂ sys u k),
      sum_norm_sq_eq_dotProduct_re_add_im (u k)]
    dsimp only [storageℂ]
    linarith
  have hsum := Finset.sum_nonpos (s := Finset.range K) fun k _ ↦ hstep k
  rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun k ↦ storageℂ P (stateSeqℂ sys u k)) K,
    stateSeqℂ_zero, storageℂ_zero, sub_zero] at hsum
  exact hsum

private structure LinearReachWitness (sys : StateSpaceSystem n m) where
  uReach : (Fin n → ℝ) → ℕ → Fin m → ℝ
  C₁ : ℝ
  C₂ : ℝ
  hC₁ : 0 ≤ C₁
  hC₂ : 0 ≤ C₂
  zero_after : ∀ x k, n ≤ k → uReach x k = 0
  steers : ∀ x, stateSeq sys 0 (uReach x) n = x
  add_apply : ∀ x y k, uReach (x + y) k = uReach x k + uReach y k
  smul_apply : ∀ (c : ℝ) (x : Fin n → ℝ) (k : ℕ), uReach (c • x) k = c • uReach x k
  u_bound : ∀ x, ∑ k ∈ Finset.range n, (uReach x k ⬝ᵥ uReach x k) ≤ C₁ * (x ⬝ᵥ x)
  y_bound : ∀ x,
    ∑ k ∈ Finset.range n, (outputSeq sys 0 (uReach x) k ⬝ᵥ outputSeq sys 0 (uReach x) k) ≤
      C₂ * (x ⬝ᵥ x)

private lemma exists_linearReachWitness (sys : StateSpaceSystem n m)
    (hCtrl : Matrix.IsControllable sys.A sys.B) : Nonempty (LinearReachWitness sys) := by
  have htop : Matrix.reachableSubmoduleUpTo sys.A sys.B n = ⊤ := by
    have h := (Matrix.isControllable_iff_reachableSubmoduleUpTo_card
      (A := sys.A) (B := sys.B)).mp hCtrl
    simpa using h
  have hbasis : ∀ i : Fin n, ∃ u : ℕ → Fin m → ℝ,
      Matrix.controlTrajectory sys.A sys.B 0 u n = Pi.single i (1 : ℝ) := fun i ↦
    Matrix.mem_reachableSubmoduleUpTo_iff_exists_control.mp
      (htop ▸ Submodule.mem_top : Pi.single i (1 : ℝ) ∈ Matrix.reachableSubmoduleUpTo sys.A sys.B n)
  choose uBasis huBasis using hbasis
  let uReach : (Fin n → ℝ) → ℕ → Fin m → ℝ :=
    fun x k ↦ if k < n then ∑ i : Fin n, x i • uBasis i k else 0
  have huReach_zero : ∀ x k, n ≤ k → uReach x k = 0 := fun x k hk ↦ by
    simp [uReach, not_lt.mpr hk]
  have huReach_steers : ∀ x, stateSeq sys 0 (uReach x) n = x := by
    intro x
    rw [stateSeq_def]
    have hcongr : Matrix.controlTrajectory sys.A sys.B 0 (uReach x) n =
        Matrix.controlTrajectory sys.A sys.B 0 (fun k ↦ ∑ i : Fin n, x i • uBasis i k) n :=
      Matrix.controlTrajectory_congr fun k hk ↦ by simp [uReach, hk]
    rw [hcongr]
    have hlin : ∀ (s : Finset (Fin n)) (f : Fin n → ℕ → Fin m → ℝ),
        Matrix.controlTrajectory sys.A sys.B 0 (fun k ↦ ∑ i ∈ s, f i k) n =
          ∑ i ∈ s, Matrix.controlTrajectory sys.A sys.B 0 (f i) n := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty =>
        change Matrix.controlTrajectory sys.A sys.B 0 0 n = 0
        rw [Matrix.controlTrajectory_zero_control, Matrix.mulVec_zero]
      | insert a s ha ih =>
        have hadd : (fun k ↦ ∑ i ∈ insert a s, f i k) =
            f a + (fun k ↦ ∑ i ∈ s, f i k) := by
          ext k c; simp [Finset.sum_insert ha]
        rw [hadd, ← zero_add (0 : Fin n → ℝ), Matrix.controlTrajectory_add, zero_add, ih,
          Finset.sum_insert ha]
    rw [hlin Finset.univ (fun i k ↦ x i • uBasis i k)]
    have hsmul : ∀ i : Fin n,
        Matrix.controlTrajectory sys.A sys.B 0 (fun k ↦ x i • uBasis i k) n =
          x i • Matrix.controlTrajectory sys.A sys.B 0 (uBasis i) n := fun i ↦ by
      have hsm : (fun k ↦ x i • uBasis i k) = x i • uBasis i := rfl
      rw [hsm, ← smul_zero (x i), Matrix.controlTrajectory_smul, smul_zero]
    simp_rw [hsmul, huBasis]
    ext j; simp [Pi.single_apply]
  have huReach_add : ∀ x y k, uReach (x + y) k = uReach x k + uReach y k := fun x y k ↦ by
    by_cases hk : k < n
    · simp only [uReach, hk, ↓reduceIte, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    · simp [uReach, hk]
  have huReach_smul : ∀ (c : ℝ) (x : Fin n → ℝ) (k : ℕ),
      uReach (c • x) k = c • uReach x k := fun c x k ↦ by
    by_cases hk : k < n
    · simp only [uReach, hk, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
    · simp [uReach, hk]
  let L₁ : (Fin n → ℝ) →ₗ[ℝ] (Fin n × Fin m → ℝ) :=
    { toFun := fun x p ↦ uReach x p.1.1 p.2
      map_add' := fun x y ↦ by ext p; simp [huReach_add]
      map_smul' := fun c x ↦ by ext p; simp [huReach_smul] }
  let L₂ : (Fin n → ℝ) →ₗ[ℝ] (Fin n × Fin m → ℝ) :=
    { toFun := fun x p ↦ outputSeq sys 0 (uReach x) p.1.1 p.2
      map_add' := fun x y ↦ by
        ext p
        have h : uReach (x + y) = uReach x + uReach y := funext fun k ↦ huReach_add x y k
        simpa [h] using congrFun (outputSeq_add sys 0 0 (uReach x) (uReach y) p.1.1) p.2
      map_smul' := fun c x ↦ by
        ext p
        have h : uReach (c • x) = c • uReach x := funext fun k ↦ huReach_smul c x k
        simpa [h] using congrFun (outputSeq_smul sys c 0 (uReach x) p.1.1) p.2 }
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := linear_dotProduct_bound L₁
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := linear_dotProduct_bound L₂
  exact ⟨⟨uReach, C₁, C₂, hC₁_nn, hC₂_nn, huReach_zero, huReach_steers, huReach_add,
    huReach_smul,
    fun x ↦ by
      have h := hC₁ x
      simp only [L₁, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Fintype.sum_prod_type] at h
      rwa [Fin.sum_univ_eq_sum_range (fun k ↦ ∑ i : Fin m, uReach x k i * uReach x k i) n] at h,
    fun x ↦ by
      have h := hC₂ x
      simp only [L₂, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Fintype.sum_prod_type] at h
      rwa [Fin.sum_univ_eq_sum_range (fun k ↦
        ∑ i : Fin m, outputSeq sys 0 (uReach x) k i * outputSeq sys 0 (uReach x) k i) n] at h⟩⟩

private lemma supply_quad_identity (sys : StateSpaceSystem n m) (q r : ℝ)
    (x y : Fin n → ℝ) (u₁ u₂ : ℕ → Fin m → ℝ) (k : ℕ) :
    let w₁ : ℕ → Fin m → ℝ := (1 / 2 : ℝ) • (u₁ + u₂)
    let w₂ : ℕ → Fin m → ℝ := (1 / 2 : ℝ) • (u₁ - u₂)
    2 * (q * (outputSeq sys x w₁ k ⬝ᵥ outputSeq sys x w₁ k) + r * (w₁ k ⬝ᵥ w₁ k)) +
      2 * (q * (outputSeq sys y w₂ k ⬝ᵥ outputSeq sys y w₂ k) + r * (w₂ k ⬝ᵥ w₂ k)) =
      (q * (outputSeq sys (x + y) u₁ k ⬝ᵥ outputSeq sys (x + y) u₁ k) + r * (u₁ k ⬝ᵥ u₁ k)) +
      (q * (outputSeq sys (x - y) u₂ k ⬝ᵥ outputSeq sys (x - y) u₂ k) + r * (u₂ k ⬝ᵥ u₂ k)) := by
  intro w₁ w₂
  have hy₁ : outputSeq sys x w₁ k =
      (1 / 2 : ℝ) • (outputSeq sys (x + y) u₁ k + outputSeq sys (x - y) u₂ k) := by
    rw [← outputSeq_add, ← outputSeq_smul]
    congr 1
    ext i; simp; ring
  have hy₂ : outputSeq sys y w₂ k =
      (1 / 2 : ℝ) • (outputSeq sys (x + y) u₁ k - outputSeq sys (x - y) u₂ k) := by
    rw [← outputSeq_sub, ← outputSeq_smul]
    congr 1
    ext i; simp; ring
  have hpara_dot : ∀ a b : Fin m → ℝ,
      2 * (((1 / 2 : ℝ) • (a + b)) ⬝ᵥ ((1 / 2 : ℝ) • (a + b))) +
        2 * (((1 / 2 : ℝ) • (a - b)) ⬝ᵥ ((1 / 2 : ℝ) • (a - b))) =
        a ⬝ᵥ a + b ⬝ᵥ b := fun a b ↦ by
    simp only [dotProduct, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hy_id := hpara_dot (outputSeq sys (x + y) u₁ k) (outputSeq sys (x - y) u₂ k)
  have hu_id := hpara_dot (u₁ k) (u₂ k)
  rw [← hy₁, ← hy₂] at hy_id
  change 2 * (q * (outputSeq sys x w₁ k ⬝ᵥ outputSeq sys x w₁ k) + r * (w₁ k ⬝ᵥ w₁ k)) +
      2 * (q * (outputSeq sys y w₂ k ⬝ᵥ outputSeq sys y w₂ k) + r * (w₂ k ⬝ᵥ w₂ k)) = _
  dsimp only [w₁, w₂] at hu_id ⊢
  linear_combination q * hy_id + r * hu_id

private lemma concat_trajectory_eq (sys : StateSpaceSystem n m)
    (x₀ : Fin n → ℝ) (u₀ u : ℕ → Fin m → ℝ) (N₀ : ℕ)
    (hx₀ : stateSeq sys 0 u₀ N₀ = x₀) :
    let w : ℕ → Fin m → ℝ := fun k ↦ if k < N₀ then u₀ k else u (k - N₀)
    (∀ k < N₀, outputSeq sys 0 w k = outputSeq sys 0 u₀ k) ∧
    (∀ j, outputSeq sys 0 w (N₀ + j) = outputSeq sys x₀ u j) := by
  intro w
  refine ⟨fun k hk ↦ ?_, fun j ↦ ?_⟩
  · have hst : stateSeq sys 0 w k = stateSeq sys 0 u₀ k := by
      rw [stateSeq_def, stateSeq_def]
      exact Matrix.controlTrajectory_congr fun t ht ↦ by simp [w, ht.trans hk]
    simp only [outputSeq_apply, hst, w, hk, ↓reduceIte]
  · have hstN : Matrix.controlTrajectory sys.A sys.B 0 w N₀ = x₀ := by
      rw [← hx₀, stateSeq_def]
      exact Matrix.controlTrajectory_congr fun t ht ↦ by simp [w, ht]
    have hst : stateSeq sys 0 w (N₀ + j) = stateSeq sys x₀ u j := by
      rw [stateSeq_def, stateSeq_def, Matrix.controlTrajectory_add_time, hstN]
      refine Matrix.controlTrajectory_congr fun t _ ↦ ?_
      simp [w, show ¬ (N₀ + t < N₀) by omega]
    simp only [outputSeq_apply, hst, w, show ¬ (N₀ + j < N₀) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]

private lemma prepend_trajectory_eq (sys : StateSpaceSystem n m)
    (x : Fin n → ℝ) (u₀ : Fin m → ℝ) (v : ℕ → Fin m → ℝ) :
    let w : ℕ → Fin m → ℝ := fun j ↦ if j = 0 then u₀ else v (j - 1)
    outputSeq sys x w 0 = sys.C *ᵥ x + sys.D *ᵥ u₀ ∧
    (∀ j, outputSeq sys x w (j + 1) = outputSeq sys (sys.A *ᵥ x + sys.B *ᵥ u₀) v j) := by
  intro w
  refine ⟨by simp [outputSeq_apply, w], fun j ↦ ?_⟩
  have hst : stateSeq sys x w (j + 1) = stateSeq sys (sys.A *ᵥ x + sys.B *ᵥ u₀) v j := by
    rw [stateSeq_def, stateSeq_def, show j + 1 = 1 + j by omega,
      Matrix.controlTrajectory_add_time]
    have h1 : Matrix.controlTrajectory sys.A sys.B x w 1 = sys.A *ᵥ x + sys.B *ᵥ u₀ := by
      rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero]
      simp [w]
    rw [h1]
    exact Matrix.controlTrajectory_congr fun t _ ↦ by simp [w]
  simp only [outputSeq_apply, hst, w, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]

private lemma trunc_concat_supply_le (sys : StateSpaceSystem n m) (W : LinearReachWitness sys)
    (γ : ℝ)
    (hGain : ∀ (N : ℕ) (u : ℕ → Fin m → ℝ),
      ∑ k ∈ Finset.range N, (outputSeq sys 0 u k ⬝ᵥ outputSeq sys 0 u k) ≤
        γ ^ 2 * ∑ k ∈ Finset.range N, (u k ⬝ᵥ u k))
    (x₀ : Fin n → ℝ) (N : ℕ) (u : ℕ → Fin m → ℝ) :
    ∑ k ∈ Finset.range N,
      ((outputSeq sys x₀ u k ⬝ᵥ outputSeq sys x₀ u k) - γ ^ 2 * (u k ⬝ᵥ u k)) ≤
      (γ ^ 2 * W.C₁) * (x₀ ⬝ᵥ x₀) := by
  let w : ℕ → Fin m → ℝ := fun k ↦ if k < n then W.uReach x₀ k else u (k - n)
  obtain ⟨hw₁, hw₂⟩ := concat_trajectory_eq sys x₀ (W.uReach x₀) u n (W.steers x₀)
  have hg := hGain (n + N) w
  rw [Finset.sum_range_add, Finset.sum_range_add, mul_add] at hg
  have hpre_y : ∑ k ∈ Finset.range n, (outputSeq sys 0 w k ⬝ᵥ outputSeq sys 0 w k) =
      ∑ k ∈ Finset.range n,
        (outputSeq sys 0 (W.uReach x₀) k ⬝ᵥ outputSeq sys 0 (W.uReach x₀) k) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hw₁ k (Finset.mem_range.mp hk)]
  have hpre_u : ∑ k ∈ Finset.range n, (w k ⬝ᵥ w k) =
      ∑ k ∈ Finset.range n, (W.uReach x₀ k ⬝ᵥ W.uReach x₀ k) :=
    Finset.sum_congr rfl fun k hk ↦ by simp [w, Finset.mem_range.mp hk]
  have hpost_y : ∑ j ∈ Finset.range N, (outputSeq sys 0 w (n + j) ⬝ᵥ outputSeq sys 0 w (n + j)) =
      ∑ j ∈ Finset.range N, (outputSeq sys x₀ u j ⬝ᵥ outputSeq sys x₀ u j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hw₂ j]
  have hpost_u : ∑ j ∈ Finset.range N, (w (n + j) ⬝ᵥ w (n + j)) =
      ∑ j ∈ Finset.range N, (u j ⬝ᵥ u j) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [w]
  rw [hpre_y, hpre_u, hpost_y, hpost_u] at hg
  have hy_nn : 0 ≤ ∑ k ∈ Finset.range n,
      (outputSeq sys 0 (W.uReach x₀) k ⬝ᵥ outputSeq sys 0 (W.uReach x₀) k) :=
    Finset.sum_nonneg fun k _ ↦ dotProduct_self_nonneg _
  have hu_le := mul_le_mul_of_nonneg_left (W.u_bound x₀) (sq_nonneg γ)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- **Finite-horizon Available-Storage KYP Theorem**: if `(A, B)` is controllable and every
zero-initial-state finite-horizon trajectory satisfies `∑_{k < N} ‖y_k‖² ≤ γ² ∑_{k < N} ‖u_k‖²`,
then there exists `P ⪰ 0` satisfying `maxGainLMI sys P γ ⪯ 0`. -/
theorem exists_posSemidef_maxGainLMI_of_truncGain (sys : StateSpaceSystem n m)
    (hCtrl : Matrix.IsControllable sys.A sys.B) (γ : ℝ)
    (hGain : ∀ (N : ℕ) (u : ℕ → Fin m → ℝ),
      ∑ k ∈ Finset.range N, (outputSeq sys 0 u k ⬝ᵥ outputSeq sys 0 u k) ≤
        γ ^ 2 * ∑ k ∈ Finset.range N, (u k ⬝ᵥ u k)) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosSemidef ∧ (-maxGainLMI sys P γ).PosSemidef := by
  obtain ⟨W⟩ := exists_linearReachWitness sys hCtrl
  let term : (Fin n → ℝ) → (ℕ → Fin m → ℝ) → ℕ → ℝ := fun x₀ u k ↦
    (outputSeq sys x₀ u k ⬝ᵥ outputSeq sys x₀ u k) - γ ^ 2 * (u k ⬝ᵥ u k)
  let S : (Fin n → ℝ) → Set ℝ := fun x₀ ↦
    {s | ∃ (N : ℕ) (u : ℕ → Fin m → ℝ), s = ∑ k ∈ Finset.range N, term x₀ u k}
  have hS_zero : ∀ x₀, (0 : ℝ) ∈ S x₀ := fun x₀ ↦ ⟨0, 0, by simp⟩
  have hS_ne : ∀ x₀, (S x₀).Nonempty := fun x₀ ↦ ⟨0, hS_zero x₀⟩
  have hS_bdd : ∀ x₀, BddAbove (S x₀) := fun x₀ ↦
    ⟨(γ ^ 2 * W.C₁) * (x₀ ⬝ᵥ x₀), by
      rintro s ⟨N, u, rfl⟩; exact trunc_concat_supply_le sys W γ hGain x₀ N u⟩
  let V : (Fin n → ℝ) → ℝ := fun x₀ ↦ sSup (S x₀)
  have hV_nn : ∀ x₀, 0 ≤ V x₀ := fun x₀ ↦ le_csSup (hS_bdd x₀) (hS_zero x₀)
  have hV_bound : ∃ C : ℝ, ∀ x₀ : Fin n → ℝ, |V x₀| ≤ C * (x₀ ⬝ᵥ x₀) :=
    ⟨γ ^ 2 * W.C₁, fun x₀ ↦ by
      rw [abs_of_nonneg (hV_nn x₀)]
      exact csSup_le (hS_ne x₀) (by
        rintro s ⟨N, u, rfl⟩
        exact trunc_concat_supply_le sys W γ hGain x₀ N u)⟩
  have hV_scale : ∀ (c : ℝ) (x₀ : Fin n → ℝ), V (c • x₀) = c ^ 2 * V x₀ := by
    intro c x₀
    by_cases hc : c = 0
    · subst hc
      rw [zero_smul, zero_pow two_ne_zero, zero_mul]
      refine le_antisymm (csSup_le (hS_ne 0) ?_) (hV_nn 0)
      rintro s ⟨N, u, rfl⟩
      simp only [term, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith [hGain N u]
    · have hset : S (c • x₀) = (fun s ↦ c ^ 2 * s) '' S x₀ := by
        ext s
        simp only [S, Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨N, u, rfl⟩
          refine ⟨∑ k ∈ Finset.range N, term x₀ (c⁻¹ • u) k, ⟨N, c⁻¹ • u, rfl⟩, ?_⟩
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hu_eq : u = c • (c⁻¹ • u) := by ext t i; simp [hc]
          dsimp only [term]
          conv_rhs => rw [hu_eq, outputSeq_smul]
          simp only [Pi.smul_apply, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          field_simp [hc]
        · rintro ⟨_, ⟨N, u, rfl⟩, rfl⟩
          refine ⟨N, c • u, ?_⟩
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [term]
          rw [outputSeq_smul]
          simp only [Pi.smul_apply, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          ring
      rw [show V (c • x₀) = sSup (S (c • x₀)) from rfl, hset]
      have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc
      have hbdd_img : BddAbove ((fun s ↦ c ^ 2 * s) '' S x₀) := by
        obtain ⟨M, hM⟩ := hS_bdd x₀
        exact ⟨c ^ 2 * M, by
          rintro _ ⟨s, hs, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hs) hc2_pos.le⟩
      refine le_antisymm ?_ ?_
      · refine csSup_le ((hS_ne x₀).image _) ?_
        rintro _ ⟨s, hs, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup (hS_bdd x₀) hs) hc2_pos.le
      · have hle : V x₀ ≤ sSup ((fun s ↦ c ^ 2 * s) '' S x₀) / c ^ 2 := by
          refine csSup_le (hS_ne x₀) fun s hs ↦ ?_
          rw [le_div_iff₀ hc2_pos, mul_comm]
          exact le_csSup hbdd_img (mem_image_of_mem _ hs)
        exact (mul_comm (c ^ 2) (V x₀)).trans_le ((le_div_iff₀ hc2_pos).mp hle)
  have hpad : ∀ (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) {N₁ N₂ : ℕ} (h12 : N₁ ≤ N₂),
      ∑ k ∈ Finset.range N₁, term x₀ u k ≤
        ∑ k ∈ Finset.range N₂, term x₀ (fun k ↦ if k < N₁ then u k else 0) k := by
    intro x₀ u N₁ N₂ h12
    let u' : ℕ → Fin m → ℝ := fun k ↦ if k < N₁ then u k else 0
    have hsplit : ∑ k ∈ Finset.range N₂, term x₀ u' k =
        ∑ k ∈ Finset.range N₁, term x₀ u' k + ∑ k ∈ Finset.Ico N₁ N₂, term x₀ u' k := by
      rw [← Finset.sum_range_add_sum_Ico _ h12]
    have hpre : ∑ k ∈ Finset.range N₁, term x₀ u' k = ∑ k ∈ Finset.range N₁, term x₀ u k :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hk1 : k < N₁ := Finset.mem_range.mp hk
        have hst : stateSeq sys x₀ u' k = stateSeq sys x₀ u k := by
          rw [stateSeq_def, stateSeq_def]
          exact Matrix.controlTrajectory_congr fun t ht ↦ by simp [u', ht.trans hk1]
        simp [term, outputSeq_apply, hst, u', hk1]
    have htail : 0 ≤ ∑ k ∈ Finset.Ico N₁ N₂, term x₀ u' k :=
      Finset.sum_nonneg fun k hk ↦ by
        have hk1 : ¬ (k < N₁) := not_lt.mpr (Finset.mem_Ico.mp hk).1
        simp [term, u', hk1, dotProduct_self_nonneg]
    linarith
  have hV_para : ∀ x y : Fin n → ℝ, V (x + y) + V (x - y) = 2 * V x + 2 * V y := by
    intro x y
    have hle1 : V (x + y) + V (x - y) ≤ 2 * V x + 2 * V y := by
      have hpair : ∀ s₁ ∈ S (x + y), ∀ s₂ ∈ S (x - y), s₁ + s₂ ≤ 2 * V x + 2 * V y := by
        rintro s₁ ⟨N₁, u₁, rfl⟩ s₂ ⟨N₂, u₂, rfl⟩
        set N : ℕ := max N₁ N₂
        let u₁' : ℕ → Fin m → ℝ := fun k ↦ if k < N₁ then u₁ k else 0
        let u₂' : ℕ → Fin m → ℝ := fun k ↦ if k < N₂ then u₂ k else 0
        have hp₁ := hpad (x + y) u₁ (le_max_left N₁ N₂)
        have hp₂ := hpad (x - y) u₂ (le_max_right N₁ N₂)
        let w₁ : ℕ → Fin m → ℝ := (1 / 2 : ℝ) • (u₁' + u₂')
        let w₂ : ℕ → Fin m → ℝ := (1 / 2 : ℝ) • (u₁' - u₂')
        have hw₁ : ∑ k ∈ Finset.range N, term x w₁ k ≤ V x := le_csSup (hS_bdd x) ⟨N, w₁, rfl⟩
        have hw₂ : ∑ k ∈ Finset.range N, term y w₂ k ≤ V y := le_csSup (hS_bdd y) ⟨N, w₂, rfl⟩
        have hid : 2 * ∑ k ∈ Finset.range N, term x w₁ k + 2 * ∑ k ∈ Finset.range N, term y w₂ k =
            ∑ k ∈ Finset.range N, term (x + y) u₁' k +
              ∑ k ∈ Finset.range N, term (x - y) u₂' k := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [term]
          linear_combination supply_quad_identity sys 1 (-(γ ^ 2)) x y u₁' u₂' k
        linarith
      have h1 : V (x + y) ≤ 2 * V x + 2 * V y - V (x - y) := by
        refine csSup_le (hS_ne (x + y)) fun s₁ hs₁ ↦ ?_
        have h2 : V (x - y) ≤ 2 * V x + 2 * V y - s₁ :=
          csSup_le (hS_ne (x - y)) fun s₂ hs₂ ↦ by linarith [hpair s₁ hs₁ s₂ hs₂]
        linarith
      linarith
    have hle2 : 2 * V x + 2 * V y ≤ V (x + y) + V (x - y) := by
      have hpair : ∀ w₁ ∈ S x, ∀ w₂ ∈ S y, 2 * w₁ + 2 * w₂ ≤ V (x + y) + V (x - y) := by
        rintro _ ⟨N₁, w₁, rfl⟩ _ ⟨N₂, w₂, rfl⟩
        set N : ℕ := max N₁ N₂
        let w₁' : ℕ → Fin m → ℝ := fun k ↦ if k < N₁ then w₁ k else 0
        let w₂' : ℕ → Fin m → ℝ := fun k ↦ if k < N₂ then w₂ k else 0
        have hp₁ := hpad x w₁ (le_max_left N₁ N₂)
        have hp₂ := hpad y w₂ (le_max_right N₁ N₂)
        let u₁ : ℕ → Fin m → ℝ := w₁' + w₂'
        let u₂ : ℕ → Fin m → ℝ := w₁' - w₂'
        have hu₁ : ∑ k ∈ Finset.range N, term (x + y) u₁ k ≤ V (x + y) :=
          le_csSup (hS_bdd (x + y)) ⟨N, u₁, rfl⟩
        have hu₂ : ∑ k ∈ Finset.range N, term (x - y) u₂ k ≤ V (x - y) :=
          le_csSup (hS_bdd (x - y)) ⟨N, u₂, rfl⟩
        have hw₁_eq : (1 / 2 : ℝ) • (u₁ + u₂) = w₁' := by ext k i; simp [u₁, u₂]; ring
        have hw₂_eq : (1 / 2 : ℝ) • (u₁ - u₂) = w₂' := by ext k i; simp [u₁, u₂]; ring
        have hid : 2 * ∑ k ∈ Finset.range N, term x w₁' k + 2 * ∑ k ∈ Finset.range N, term y w₂' k =
            ∑ k ∈ Finset.range N, term (x + y) u₁ k + ∑ k ∈ Finset.range N, term (x - y) u₂ k := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hsq := supply_quad_identity sys 1 (-(γ ^ 2)) x y u₁ u₂ k
          rw [hw₁_eq, hw₂_eq] at hsq
          dsimp only [term]
          linear_combination hsq
        linarith
      have h1 : V x ≤ (V (x + y) + V (x - y) - 2 * V y) / 2 := by
        refine csSup_le (hS_ne x) fun w₁ hw₁ ↦ ?_
        have h2 : V y ≤ (V (x + y) + V (x - y) - 2 * w₁) / 2 :=
          csSup_le (hS_ne y) fun w₂ hw₂ ↦ by linarith [hpair w₁ hw₁ w₂ hw₂]
        linarith
      linarith
    exact le_antisymm hle1 hle2
  obtain ⟨P, hPsymm, hVP⟩ := exists_symmMatrix_eq_of_parallelogram V hV_para hV_scale hV_bound
  have hP_psd : P.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    exact ⟨hPsymm, fun x ↦ by simpa only [star_trivial, ← hVP x] using hV_nn x⟩
  refine ⟨P, hP_psd, (neg_blockLMI_posSemidef_iff (maxGainLMI_isSymm hPsymm γ)).mpr fun x u₀ ↦ ?_⟩
  rw [quadForm_maxGainLMI_eq, ← hVP (sys.A *ᵥ x + sys.B *ᵥ u₀), ← hVP x]
  have hbell : V (sys.A *ᵥ x + sys.B *ᵥ u₀) +
      ((sys.C *ᵥ x + sys.D *ᵥ u₀) ⬝ᵥ (sys.C *ᵥ x + sys.D *ᵥ u₀) - γ ^ 2 * (u₀ ⬝ᵥ u₀)) ≤ V x := by
    have hle : ∀ s ∈ S (sys.A *ᵥ x + sys.B *ᵥ u₀),
        s + ((sys.C *ᵥ x + sys.D *ᵥ u₀) ⬝ᵥ (sys.C *ᵥ x + sys.D *ᵥ u₀) -
          γ ^ 2 * (u₀ ⬝ᵥ u₀)) ≤ V x := by
      rintro s ⟨N, v, rfl⟩
      let w : ℕ → Fin m → ℝ := fun j ↦ if j = 0 then u₀ else v (j - 1)
      obtain ⟨hw0, hws⟩ := prepend_trajectory_eq sys x u₀ v
      have hmem : ∑ k ∈ Finset.range (N + 1), term x w k ≤ V x :=
        le_csSup (hS_bdd x) ⟨N + 1, w, rfl⟩
      rw [Finset.sum_range_succ'] at hmem
      have htail : ∑ j ∈ Finset.range N, term x w (j + 1) =
          ∑ j ∈ Finset.range N, term (sys.A *ᵥ x + sys.B *ᵥ u₀) v j :=
        Finset.sum_congr rfl fun j _ ↦ by
          have hwj : w (j + 1) = v j := by simp [w]
          dsimp only [term]
          rw [hws j, hwj]
      have hhead : term x w 0 =
          (sys.C *ᵥ x + sys.D *ᵥ u₀) ⬝ᵥ (sys.C *ᵥ x + sys.D *ᵥ u₀) - γ ^ 2 * (u₀ ⬝ᵥ u₀) := by
        have hw0' : w 0 = u₀ := rfl
        dsimp only [term]
        rw [hw0, hw0']
      linarith
    have hle' : V (sys.A *ᵥ x + sys.B *ᵥ u₀) ≤
        V x - ((sys.C *ᵥ x + sys.D *ᵥ u₀) ⬝ᵥ (sys.C *ᵥ x + sys.D *ᵥ u₀) - γ ^ 2 * (u₀ ⬝ᵥ u₀)) :=
      csSup_le (hS_ne _) fun s hs ↦ by linarith [hle s hs]
    linarith
  linarith

private lemma summable_add_dotProduct {d : ℕ} {f g : ℕ → Fin d → ℝ}
    (hf : Summable fun k ↦ f k ⬝ᵥ f k) (hg : Summable fun k ↦ g k ⬝ᵥ g k) :
    Summable fun k ↦ (f k + g k) ⬝ᵥ (f k + g k) := by
  have hle : ∀ k, (f k + g k) ⬝ᵥ (f k + g k) ≤ 2 * (f k ⬝ᵥ f k) + 2 * (g k ⬝ᵥ g k) := by
    intro k
    have hnn := dotProduct_self_nonneg (f k - g k)
    have hexp : (f k + g k) ⬝ᵥ (f k + g k) + (f k - g k) ⬝ᵥ (f k - g k) =
        2 * (f k ⬝ᵥ f k) + 2 * (g k ⬝ᵥ g k) := by
      simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    linarith
  exact Summable.of_nonneg_of_le (fun k ↦ dotProduct_self_nonneg _) hle
    ((hf.mul_left 2).add (hg.mul_left 2))

private lemma summable_smul_dotProduct {d : ℕ} (c : ℝ) {f : ℕ → Fin d → ℝ}
    (hf : Summable fun k ↦ f k ⬝ᵥ f k) :
    Summable fun k ↦ (c • f k) ⬝ᵥ (c • f k) := by
  have heq : (fun k ↦ (c • f k) ⬝ᵥ (c • f k)) = fun k ↦ c ^ 2 * (f k ⬝ᵥ f k) := by
    ext k; simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [heq]
  exact hf.mul_left (c ^ 2)

private lemma summable_sub_dotProduct {d : ℕ} {f g : ℕ → Fin d → ℝ}
    (hf : Summable fun k ↦ f k ⬝ᵥ f k) (hg : Summable fun k ↦ g k ⬝ᵥ g k) :
    Summable fun k ↦ (f k - g k) ⬝ᵥ (f k - g k) := by
  simp_rw [sub_eq_add_neg]
  simpa using summable_add_dotProduct hf (summable_smul_dotProduct (-1) hg)

private def L2Adom (sys : StateSpaceSystem n m) (x₀ : Fin n → ℝ) (v : ℕ → Fin m → ℝ) : Prop :=
  Summable (fun j ↦ v j ⬝ᵥ v j) ∧
    Summable (fun j ↦ outputSeq sys x₀ v j ⬝ᵥ outputSeq sys x₀ v j)

private def supplyTerm (sys : StateSpaceSystem n m) (q r : ℝ)
    (x₀ : Fin n → ℝ) (v : ℕ → Fin m → ℝ) (j : ℕ) : ℝ :=
  q * (outputSeq sys x₀ v j ⬝ᵥ outputSeq sys x₀ v j) + r * (v j ⬝ᵥ v j)

private lemma summable_supplyTerm {sys : StateSpaceSystem n m} (q r : ℝ)
    {x₀ : Fin n → ℝ} {v : ℕ → Fin m → ℝ} (hv : L2Adom sys x₀ v) :
    Summable (supplyTerm sys q r x₀ v) :=
  (hv.2.mul_left q).add (hv.1.mul_left r)

private lemma l2Supply_concat_le (sys : StateSpaceSystem n m) (W : LinearReachWitness sys)
    (q r : ℝ)
    (hSupply : ∀ u : ℕ → Fin m → ℝ,
      Summable (fun k ↦ u k ⬝ᵥ u k) →
      Summable (fun k ↦ outputSeq sys 0 u k ⬝ᵥ outputSeq sys 0 u k) →
      ∑' k, supplyTerm sys q r 0 u k ≤ 0)
    (x₀ : Fin n → ℝ) (v : ℕ → Fin m → ℝ) (hv : L2Adom sys x₀ v) :
    ∑' j, supplyTerm sys q r x₀ v j ≤
      (|q| * W.C₂ + |r| * W.C₁) * (x₀ ⬝ᵥ x₀) := by
  let w : ℕ → Fin m → ℝ := fun k ↦ if k < n then W.uReach x₀ k else v (k - n)
  obtain ⟨hw₁, hw₂⟩ := concat_trajectory_eq sys x₀ (W.uReach x₀) v n (W.steers x₀)
  have hw_u : Summable (fun k ↦ w k ⬝ᵥ w k) := by
    rw [← summable_nat_add_iff n]; simpa [w] using hv.1
  have hw_y : Summable (fun k ↦ outputSeq sys 0 w k ⬝ᵥ outputSeq sys 0 w k) := by
    rw [← summable_nat_add_iff n]
    have hy_eq : (fun j ↦ outputSeq sys 0 w (j + n) ⬝ᵥ outputSeq sys 0 w (j + n)) =
        fun j ↦ outputSeq sys x₀ v j ⬝ᵥ outputSeq sys x₀ v j := by
      ext j; rw [Nat.add_comm j n, hw₂ j]
    rw [hy_eq]
    exact hv.2
  have hsup := hSupply w hw_u hw_y
  have hterm_w : Summable (supplyTerm sys q r 0 w) := (hw_y.mul_left q).add (hw_u.mul_left r)
  rw [← Summable.sum_add_tsum_nat_add n hterm_w] at hsup
  have hpre : ∑ k ∈ Finset.range n, supplyTerm sys q r 0 w k =
      ∑ k ∈ Finset.range n, supplyTerm sys q r 0 (W.uReach x₀) k :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk
      have hwk : w k = W.uReach x₀ k := by simp [w, hk']
      dsimp only [supplyTerm]
      rw [hw₁ k hk', hwk]
  have hpost : (∑' j, supplyTerm sys q r 0 w (j + n)) = ∑' j, supplyTerm sys q r x₀ v j := by
    congr 1; ext j
    have hwj : w (j + n) = v j := by simp [w]
    have hyj : outputSeq sys 0 w (j + n) = outputSeq sys x₀ v j := by
      rw [Nat.add_comm j n, hw₂ j]
    dsimp only [supplyTerm]
    rw [hyj, hwj]
  rw [hpre, hpost] at hsup
  have hneg : -∑ k ∈ Finset.range n, supplyTerm sys q r 0 (W.uReach x₀) k ≤
      (|q| * W.C₂ + |r| * W.C₁) * (x₀ ⬝ᵥ x₀) := by
    rw [← Finset.sum_neg_distrib]
    have hstep : ∀ k ∈ Finset.range n, -supplyTerm sys q r 0 (W.uReach x₀) k ≤
        |q| * (outputSeq sys 0 (W.uReach x₀) k ⬝ᵥ outputSeq sys 0 (W.uReach x₀) k) +
          |r| * (W.uReach x₀ k ⬝ᵥ W.uReach x₀ k) := fun k _ ↦ by
      dsimp only [supplyTerm]
      have h1 : -(q * (outputSeq sys 0 (W.uReach x₀) k ⬝ᵥ outputSeq sys 0 (W.uReach x₀) k)) ≤
          |q| * (outputSeq sys 0 (W.uReach x₀) k ⬝ᵥ outputSeq sys 0 (W.uReach x₀) k) := by
        rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs q) (dotProduct_self_nonneg _)
      have h2 : -(r * (W.uReach x₀ k ⬝ᵥ W.uReach x₀ k)) ≤
          |r| * (W.uReach x₀ k ⬝ᵥ W.uReach x₀ k) := by
        rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs r) (dotProduct_self_nonneg _)
      linarith
    calc ∑ k ∈ Finset.range n, -supplyTerm sys q r 0 (W.uReach x₀) k
        ≤ ∑ k ∈ Finset.range n,
            (|q| * (outputSeq sys 0 (W.uReach x₀) k ⬝ᵥ outputSeq sys 0 (W.uReach x₀) k) +
              |r| * (W.uReach x₀ k ⬝ᵥ W.uReach x₀ k)) := Finset.sum_le_sum hstep
      _ = |q| * ∑ k ∈ Finset.range n,
              (outputSeq sys 0 (W.uReach x₀) k ⬝ᵥ outputSeq sys 0 (W.uReach x₀) k) +
            |r| * ∑ k ∈ Finset.range n, (W.uReach x₀ k ⬝ᵥ W.uReach x₀ k) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ |q| * (W.C₂ * (x₀ ⬝ᵥ x₀)) + |r| * (W.C₁ * (x₀ ⬝ᵥ x₀)) := by
          gcongr
          · exact W.y_bound x₀
          · exact W.u_bound x₀
      _ = (|q| * W.C₂ + |r| * W.C₁) * (x₀ ⬝ᵥ x₀) := by ring
  linarith

private lemma l2Supply_deadbeat_lower (sys : StateSpaceSystem n m) (W : LinearReachWitness sys)
    (q r : ℝ) :
    ∃ (uDead : (Fin n → ℝ) → ℕ → Fin m → ℝ) (C_low : ℝ),
      (∀ x₀, L2Adom sys x₀ (uDead x₀)) ∧
      (∀ x₀, -(C_low * (x₀ ⬝ᵥ x₀)) ≤ ∑' j, supplyTerm sys q r x₀ (uDead x₀) j) := by
  let uDead : (Fin n → ℝ) → ℕ → Fin m → ℝ := fun x₀ k ↦ W.uReach (-((sys.A ^ n) *ᵥ x₀)) k
  have huDead_zero : ∀ x₀ k, n ≤ k → uDead x₀ k = 0 := fun x₀ k hk ↦ W.zero_after _ k hk
  have hxDead_zero : ∀ x₀ k, n ≤ k → stateSeq sys x₀ (uDead x₀) k = 0 := by
    intro x₀ k hk
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hn : stateSeq sys x₀ (uDead x₀) n = 0 := by
      rw [stateSeq_def, Matrix.controlTrajectory_eq_zero_control_add_zero_init,
        Matrix.controlTrajectory_zero_control, ← stateSeq_def, W.steers]
      abel
    induction t with
    | zero => simpa using hn
    | succ t ih =>
      rw [← Nat.add_assoc, stateSeq_succ, ih (by omega), huDead_zero x₀ (n + t) (by omega),
        Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
  have hyDead_zero : ∀ x₀ k, n ≤ k → outputSeq sys x₀ (uDead x₀) k = 0 := fun x₀ k hk ↦ by
    simp [outputSeq_apply, hxDead_zero x₀ k hk, huDead_zero x₀ k hk]
  have huDead_adom : ∀ x₀, L2Adom sys x₀ (uDead x₀) := fun x₀ ↦
    ⟨summable_of_ne_finset_zero (s := Finset.range n) fun k hk ↦ by
      rw [huDead_zero x₀ k (not_lt.mp (Finset.mem_range.not.mp hk)), dotProduct_zero],
     summable_of_ne_finset_zero (s := Finset.range n) fun k hk ↦ by
      rw [hyDead_zero x₀ k (not_lt.mp (Finset.mem_range.not.mp hk)), dotProduct_zero]⟩
  obtain ⟨C₄, _, hC₄⟩ := linear_dotProduct_bound (sys.A ^ n).mulVecLin
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n × Fin m → ℝ) :=
    { toFun := fun x₀ p ↦ outputSeq sys x₀ (uDead x₀) p.1.1 p.2
      map_add' := fun x y ↦ by
        ext ⟨k, i⟩
        have hu : uDead (x + y) = uDead x + uDead y := by
          ext t j
          have hneg : -((sys.A ^ n) *ᵥ (x + y)) =
              -((sys.A ^ n) *ᵥ x) + -((sys.A ^ n) *ᵥ y) := by
            rw [Matrix.mulVec_add, neg_add]
          simp only [uDead, hneg, Pi.add_apply, W.add_apply]
        simpa [hu] using congrFun (outputSeq_add sys x y (uDead x) (uDead y) k.1) i
      map_smul' := fun c x ↦ by
        ext ⟨k, i⟩
        have hu : uDead (c • x) = c • uDead x := by
          ext t j
          have hneg : -((sys.A ^ n) *ᵥ (c • x)) = c • (-((sys.A ^ n) *ᵥ x)) := by
            rw [Matrix.mulVec_smul, smul_neg]
          simp only [uDead, hneg, Pi.smul_apply, smul_eq_mul, W.smul_apply]
        simpa [hu] using congrFun (outputSeq_smul sys c x (uDead x) k.1) i }
  obtain ⟨C₅, _, hC₅⟩ := linear_dotProduct_bound L
  have hyDead_bound : ∀ x₀ : Fin n → ℝ,
      ∑ k ∈ Finset.range n,
        (outputSeq sys x₀ (uDead x₀) k ⬝ᵥ outputSeq sys x₀ (uDead x₀) k) ≤ C₅ * (x₀ ⬝ᵥ x₀) :=
    fun x₀ ↦ by
      have h := hC₅ x₀
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Fintype.sum_prod_type] at h
      rwa [Fin.sum_univ_eq_sum_range (fun k ↦
        ∑ i : Fin m, outputSeq sys x₀ (uDead x₀) k i * outputSeq sys x₀ (uDead x₀) k i) n] at h
  refine ⟨uDead, |q| * C₅ + |r| * (W.C₁ * C₄), huDead_adom, fun x₀ ↦ ?_⟩
  have htsum_eq : ∑' j, supplyTerm sys q r x₀ (uDead x₀) j =
      ∑ j ∈ Finset.range n, supplyTerm sys q r x₀ (uDead x₀) j :=
    tsum_eq_sum fun j hj ↦ by
      have hj' : n ≤ j := not_lt.mp (Finset.mem_range.not.mp hj)
      rw [supplyTerm, hyDead_zero x₀ j hj', huDead_zero x₀ j hj', dotProduct_zero, mul_zero,
        mul_zero, add_zero]
  rw [htsum_eq]
  have huDead_sum : ∑ j ∈ Finset.range n, (uDead x₀ j ⬝ᵥ uDead x₀ j) ≤
      (W.C₁ * C₄) * (x₀ ⬝ᵥ x₀) := by
    have h1 := W.u_bound (-((sys.A ^ n) *ᵥ x₀))
    have hneg_dot : (-((sys.A ^ n) *ᵥ x₀)) ⬝ᵥ (-((sys.A ^ n) *ᵥ x₀)) =
        ((sys.A ^ n) *ᵥ x₀) ⬝ᵥ ((sys.A ^ n) *ᵥ x₀) := by simp
    rw [hneg_dot] at h1
    calc ∑ j ∈ Finset.range n, (uDead x₀ j ⬝ᵥ uDead x₀ j)
        ≤ W.C₁ * (((sys.A ^ n) *ᵥ x₀) ⬝ᵥ ((sys.A ^ n) *ᵥ x₀)) := h1
      _ ≤ W.C₁ * (C₄ * (x₀ ⬝ᵥ x₀)) := mul_le_mul_of_nonneg_left (hC₄ x₀) W.hC₁
      _ = (W.C₁ * C₄) * (x₀ ⬝ᵥ x₀) := by ring
  have hstep : ∀ j ∈ Finset.range n, -supplyTerm sys q r x₀ (uDead x₀) j ≤
      |q| * (outputSeq sys x₀ (uDead x₀) j ⬝ᵥ outputSeq sys x₀ (uDead x₀) j) +
        |r| * (uDead x₀ j ⬝ᵥ uDead x₀ j) := fun j _ ↦ by
    dsimp only [supplyTerm]
    have h1 : -(q * (outputSeq sys x₀ (uDead x₀) j ⬝ᵥ outputSeq sys x₀ (uDead x₀) j)) ≤
        |q| * (outputSeq sys x₀ (uDead x₀) j ⬝ᵥ outputSeq sys x₀ (uDead x₀) j) := by
      rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs q) (dotProduct_self_nonneg _)
    have h2 : -(r * (uDead x₀ j ⬝ᵥ uDead x₀ j)) ≤ |r| * (uDead x₀ j ⬝ᵥ uDead x₀ j) := by
      rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs r) (dotProduct_self_nonneg _)
    linarith
  have hneg_le : -∑ j ∈ Finset.range n, supplyTerm sys q r x₀ (uDead x₀) j ≤
      (|q| * C₅ + |r| * (W.C₁ * C₄)) * (x₀ ⬝ᵥ x₀) := by
    rw [← Finset.sum_neg_distrib]
    calc ∑ j ∈ Finset.range n, -supplyTerm sys q r x₀ (uDead x₀) j
        ≤ ∑ j ∈ Finset.range n,
            (|q| * (outputSeq sys x₀ (uDead x₀) j ⬝ᵥ outputSeq sys x₀ (uDead x₀) j) +
              |r| * (uDead x₀ j ⬝ᵥ uDead x₀ j)) := Finset.sum_le_sum hstep
      _ = |q| * ∑ j ∈ Finset.range n,
              (outputSeq sys x₀ (uDead x₀) j ⬝ᵥ outputSeq sys x₀ (uDead x₀) j) +
            |r| * ∑ j ∈ Finset.range n, (uDead x₀ j ⬝ᵥ uDead x₀ j) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ |q| * (C₅ * (x₀ ⬝ᵥ x₀)) + |r| * ((W.C₁ * C₄) * (x₀ ⬝ᵥ x₀)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hyDead_bound x₀) (abs_nonneg q))
            (mul_le_mul_of_nonneg_left huDead_sum (abs_nonneg r))
      _ = (|q| * C₅ + |r| * (W.C₁ * C₄)) * (x₀ ⬝ᵥ x₀) := by ring
  linarith

private def l2SupplySet (sys : StateSpaceSystem n m) (q r : ℝ) (x₀ : Fin n → ℝ) : Set ℝ :=
  {s | ∃ v : ℕ → Fin m → ℝ, L2Adom sys x₀ v ∧ s = ∑' j, supplyTerm sys q r x₀ v j}

private lemma l2Supply_scale (sys : StateSpaceSystem n m) (q r : ℝ)
    (hSupply : ∀ u : ℕ → Fin m → ℝ,
      Summable (fun k ↦ u k ⬝ᵥ u k) →
      Summable (fun k ↦ outputSeq sys 0 u k ⬝ᵥ outputSeq sys 0 u k) →
      ∑' k, supplyTerm sys q r 0 u k ≤ 0)
    (hS_ne : ∀ x₀, (l2SupplySet sys q r x₀).Nonempty)
    (hS_bdd : ∀ x₀, BddAbove (l2SupplySet sys q r x₀))
    (c : ℝ) (x₀ : Fin n → ℝ) :
    sSup (l2SupplySet sys q r (c • x₀)) = c ^ 2 * sSup (l2SupplySet sys q r x₀) := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, zero_pow two_ne_zero, zero_mul]
    have hst0 : ∀ k, stateSeq sys 0 (0 : ℕ → Fin m → ℝ) k = 0 := fun k ↦ by
      rw [stateSeq_def, Matrix.controlTrajectory_zero_control, Matrix.mulVec_zero]
    have hu0 : ∀ k, (0 : ℕ → Fin m → ℝ) k ⬝ᵥ (0 : ℕ → Fin m → ℝ) k = 0 := fun k ↦ by simp
    have hy0 : ∀ k, outputSeq sys 0 (0 : ℕ → Fin m → ℝ) k ⬝ᵥ
        outputSeq sys 0 (0 : ℕ → Fin m → ℝ) k = 0 := fun k ↦ by
      simp [outputSeq_apply, hst0 k]
    have hts : (∑' j : ℕ, supplyTerm sys q r 0 (0 : ℕ → Fin m → ℝ) j) = 0 := by
      have hterm0 : (fun j : ℕ ↦ supplyTerm sys q r 0 (0 : ℕ → Fin m → ℝ) j) =
          fun _ ↦ (0 : ℝ) := funext fun j ↦ by
        dsimp only [supplyTerm]
        rw [hy0 j, hu0 j]
        ring
      rw [hterm0, tsum_zero]
    have h0_mem : (0 : ℝ) ∈ l2SupplySet sys q r 0 :=
      ⟨0, ⟨(summable_congr hu0).mpr summable_zero, (summable_congr hy0).mpr summable_zero⟩,
        hts.symm⟩
    refine le_antisymm (csSup_le (hS_ne 0) ?_) (le_csSup (hS_bdd 0) h0_mem)
    rintro s ⟨v, hv, rfl⟩
    exact hSupply v hv.1 hv.2
  · have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    have hset : l2SupplySet sys q r (c • x₀) = (fun s ↦ c ^ 2 * s) '' l2SupplySet sys q r x₀ := by
      ext s
      simp only [l2SupplySet, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨v, hv, rfl⟩
        have had : L2Adom sys x₀ (c⁻¹ • v) := by
          refine ⟨summable_smul_dotProduct c⁻¹ hv.1, ?_⟩
          have hy : (fun j ↦ outputSeq sys x₀ (c⁻¹ • v) j ⬝ᵥ outputSeq sys x₀ (c⁻¹ • v) j) =
              fun j ↦ (c⁻¹) ^ 2 * (outputSeq sys (c • x₀) v j ⬝ᵥ outputSeq sys (c • x₀) v j) := by
            ext j
            have hx0 : x₀ = c⁻¹ • (c • x₀) := by ext i; simp [hc]
            conv_lhs => rw [hx0, outputSeq_smul]
            simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
          rw [hy]
          exact hv.2.mul_left ((c⁻¹) ^ 2)
        refine ⟨∑' j, supplyTerm sys q r x₀ (c⁻¹ • v) j, ⟨c⁻¹ • v, had, rfl⟩, ?_⟩
        rw [← tsum_mul_left]
        congr 1; ext j
        have hv_eq : v = c • (c⁻¹ • v) := by ext t i; simp [hc]
        dsimp only [supplyTerm]
        conv_rhs => rw [hv_eq, outputSeq_smul]
        simp only [Pi.smul_apply, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        field_simp [hc]
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        have had : L2Adom sys (c • x₀) (c • v) := by
          refine ⟨summable_smul_dotProduct c hv.1, ?_⟩
          have hy : (fun j ↦ outputSeq sys (c • x₀) (c • v) j ⬝ᵥ
              outputSeq sys (c • x₀) (c • v) j) =
              fun j ↦ c ^ 2 * (outputSeq sys x₀ v j ⬝ᵥ outputSeq sys x₀ v j) := by
            ext j
            rw [outputSeq_smul]
            simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
          rw [hy]
          exact hv.2.mul_left (c ^ 2)
        refine ⟨c • v, had, ?_⟩
        rw [← tsum_mul_left]
        congr 1; ext j
        dsimp only [supplyTerm]
        rw [outputSeq_smul]
        simp only [Pi.smul_apply, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
    rw [hset]
    have hbdd_img : BddAbove ((fun s ↦ c ^ 2 * s) '' l2SupplySet sys q r x₀) := by
      obtain ⟨M, hM⟩ := hS_bdd x₀
      exact ⟨c ^ 2 * M, by
        rintro _ ⟨s, hs, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hs) hc2_pos.le⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le ((hS_ne x₀).image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup (hS_bdd x₀) hs) hc2_pos.le
    · have hle : sSup (l2SupplySet sys q r x₀) ≤
          sSup ((fun s ↦ c ^ 2 * s) '' l2SupplySet sys q r x₀) / c ^ 2 := by
        refine csSup_le (hS_ne x₀) fun s hs ↦ ?_
        rw [le_div_iff₀ hc2_pos, mul_comm]
        exact le_csSup hbdd_img (mem_image_of_mem _ hs)
      exact (mul_comm (c ^ 2) (sSup (l2SupplySet sys q r x₀))).trans_le
        ((le_div_iff₀ hc2_pos).mp hle)

private lemma l2Supply_para (sys : StateSpaceSystem n m) (q r : ℝ)
    (hS_ne : ∀ x₀, (l2SupplySet sys q r x₀).Nonempty)
    (hS_bdd : ∀ x₀, BddAbove (l2SupplySet sys q r x₀))
    (x y : Fin n → ℝ) :
    sSup (l2SupplySet sys q r (x + y)) + sSup (l2SupplySet sys q r (x - y)) =
      2 * sSup (l2SupplySet sys q r x) + 2 * sSup (l2SupplySet sys q r y) := by
  have hle1 : sSup (l2SupplySet sys q r (x + y)) + sSup (l2SupplySet sys q r (x - y)) ≤
      2 * sSup (l2SupplySet sys q r x) + 2 * sSup (l2SupplySet sys q r y) := by
    have hpair : ∀ s₁ ∈ l2SupplySet sys q r (x + y), ∀ s₂ ∈ l2SupplySet sys q r (x - y),
        s₁ + s₂ ≤ 2 * sSup (l2SupplySet sys q r x) + 2 * sSup (l2SupplySet sys q r y) := by
      rintro s₁ ⟨u₁, hu₁, rfl⟩ s₂ ⟨u₂, hu₂, rfl⟩
      let w₁ : ℕ → Fin m → ℝ := (1 / 2 : ℝ) • (u₁ + u₂)
      let w₂ : ℕ → Fin m → ℝ := (1 / 2 : ℝ) • (u₁ - u₂)
      have hw₁_adom : L2Adom sys x w₁ := by
        refine ⟨summable_smul_dotProduct _ (summable_add_dotProduct hu₁.1 hu₂.1), ?_⟩
        have hy : outputSeq sys x w₁ =
            (1 / 2 : ℝ) • (outputSeq sys (x + y) u₁ + outputSeq sys (x - y) u₂) := by
          have hx : x = (1 / 2 : ℝ) • ((x + y) + (x - y)) := by ext t; simp; ring
          have hu : w₁ = (1 / 2 : ℝ) • (u₁ + u₂) := rfl
          ext j
          conv_lhs => rw [hx, hu, outputSeq_smul, outputSeq_add]
          rfl
        rw [show (fun j ↦ outputSeq sys x w₁ j ⬝ᵥ outputSeq sys x w₁ j) =
            fun j ↦ ((1 / 2 : ℝ) • (outputSeq sys (x + y) u₁ + outputSeq sys (x - y) u₂)) j ⬝ᵥ
              ((1 / 2 : ℝ) • (outputSeq sys (x + y) u₁ + outputSeq sys (x - y) u₂)) j by rw [hy]]
        exact summable_smul_dotProduct _ (summable_add_dotProduct hu₁.2 hu₂.2)
      have hw₂_adom : L2Adom sys y w₂ := by
        refine ⟨summable_smul_dotProduct _ (summable_sub_dotProduct hu₁.1 hu₂.1), ?_⟩
        have hy : outputSeq sys y w₂ =
            (1 / 2 : ℝ) • (outputSeq sys (x + y) u₁ - outputSeq sys (x - y) u₂) := by
          have hy' : y = (1 / 2 : ℝ) • ((x + y) - (x - y)) := by ext t; simp; ring
          have hu : w₂ = (1 / 2 : ℝ) • (u₁ - u₂) := rfl
          ext j
          conv_lhs => rw [hy', hu, outputSeq_smul, outputSeq_sub]
          rfl
        rw [show (fun j ↦ outputSeq sys y w₂ j ⬝ᵥ outputSeq sys y w₂ j) =
            fun j ↦ ((1 / 2 : ℝ) • (outputSeq sys (x + y) u₁ - outputSeq sys (x - y) u₂)) j ⬝ᵥ
              ((1 / 2 : ℝ) • (outputSeq sys (x + y) u₁ - outputSeq sys (x - y) u₂)) j by rw [hy]]
        exact summable_smul_dotProduct _ (summable_sub_dotProduct hu₁.2 hu₂.2)
      have hw₁_le : ∑' j, supplyTerm sys q r x w₁ j ≤ sSup (l2SupplySet sys q r x) :=
        le_csSup (hS_bdd x) ⟨w₁, hw₁_adom, rfl⟩
      have hw₂_le : ∑' j, supplyTerm sys q r y w₂ j ≤ sSup (l2SupplySet sys q r y) :=
        le_csSup (hS_bdd y) ⟨w₂, hw₂_adom, rfl⟩
      have hid : 2 * ∑' j, supplyTerm sys q r x w₁ j + 2 * ∑' j, supplyTerm sys q r y w₂ j =
          ∑' j, supplyTerm sys q r (x + y) u₁ j + ∑' j, supplyTerm sys q r (x - y) u₂ j := by
        rw [← tsum_mul_left, ← tsum_mul_left,
          ← (summable_supplyTerm q r hw₁_adom |>.mul_left 2).tsum_add
            (summable_supplyTerm q r hw₂_adom |>.mul_left 2),
          ← (summable_supplyTerm q r hu₁).tsum_add (summable_supplyTerm q r hu₂)]
        congr 1; ext j
        exact supply_quad_identity sys q r x y u₁ u₂ j
      linarith
    have h1 : sSup (l2SupplySet sys q r (x + y)) ≤
        2 * sSup (l2SupplySet sys q r x) + 2 * sSup (l2SupplySet sys q r y) -
          sSup (l2SupplySet sys q r (x - y)) := by
      refine csSup_le (hS_ne (x + y)) fun s₁ hs₁ ↦ ?_
      have h2 : sSup (l2SupplySet sys q r (x - y)) ≤
          2 * sSup (l2SupplySet sys q r x) + 2 * sSup (l2SupplySet sys q r y) - s₁ :=
        csSup_le (hS_ne (x - y)) fun s₂ hs₂ ↦ by linarith [hpair s₁ hs₁ s₂ hs₂]
      linarith
    linarith
  have hle2 : 2 * sSup (l2SupplySet sys q r x) + 2 * sSup (l2SupplySet sys q r y) ≤
      sSup (l2SupplySet sys q r (x + y)) + sSup (l2SupplySet sys q r (x - y)) := by
    have hpair : ∀ w₁ ∈ l2SupplySet sys q r x, ∀ w₂ ∈ l2SupplySet sys q r y,
        2 * w₁ + 2 * w₂ ≤
          sSup (l2SupplySet sys q r (x + y)) + sSup (l2SupplySet sys q r (x - y)) := by
      rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
      let u₁ : ℕ → Fin m → ℝ := w₁ + w₂
      let u₂ : ℕ → Fin m → ℝ := w₁ - w₂
      have hu₁_adom : L2Adom sys (x + y) u₁ := by
        refine ⟨summable_add_dotProduct hw₁.1 hw₂.1, ?_⟩
        have hy : outputSeq sys (x + y) u₁ = outputSeq sys x w₁ + outputSeq sys y w₂ :=
          funext fun j ↦ outputSeq_add sys x y w₁ w₂ j
        rw [show (fun j ↦ outputSeq sys (x + y) u₁ j ⬝ᵥ outputSeq sys (x + y) u₁ j) =
            fun j ↦ (outputSeq sys x w₁ + outputSeq sys y w₂) j ⬝ᵥ
              (outputSeq sys x w₁ + outputSeq sys y w₂) j by rw [hy]]
        exact summable_add_dotProduct hw₁.2 hw₂.2
      have hu₂_adom : L2Adom sys (x - y) u₂ := by
        refine ⟨summable_sub_dotProduct hw₁.1 hw₂.1, ?_⟩
        have hy : outputSeq sys (x - y) u₂ = outputSeq sys x w₁ - outputSeq sys y w₂ :=
          funext fun j ↦ outputSeq_sub sys x y w₁ w₂ j
        rw [show (fun j ↦ outputSeq sys (x - y) u₂ j ⬝ᵥ outputSeq sys (x - y) u₂ j) =
            fun j ↦ (outputSeq sys x w₁ - outputSeq sys y w₂) j ⬝ᵥ
              (outputSeq sys x w₁ - outputSeq sys y w₂) j by rw [hy]]
        exact summable_sub_dotProduct hw₁.2 hw₂.2
      have hu₁_le : ∑' j, supplyTerm sys q r (x + y) u₁ j ≤ sSup (l2SupplySet sys q r (x + y)) :=
        le_csSup (hS_bdd (x + y)) ⟨u₁, hu₁_adom, rfl⟩
      have hu₂_le : ∑' j, supplyTerm sys q r (x - y) u₂ j ≤ sSup (l2SupplySet sys q r (x - y)) :=
        le_csSup (hS_bdd (x - y)) ⟨u₂, hu₂_adom, rfl⟩
      have hw₁_eq : (1 / 2 : ℝ) • (u₁ + u₂) = w₁ := by ext k i; simp [u₁, u₂]; ring
      have hw₂_eq : (1 / 2 : ℝ) • (u₁ - u₂) = w₂ := by ext k i; simp [u₁, u₂]; ring
      have hid : 2 * ∑' j, supplyTerm sys q r x w₁ j + 2 * ∑' j, supplyTerm sys q r y w₂ j =
          ∑' j, supplyTerm sys q r (x + y) u₁ j + ∑' j, supplyTerm sys q r (x - y) u₂ j := by
        rw [← tsum_mul_left, ← tsum_mul_left,
          ← (summable_supplyTerm q r hw₁ |>.mul_left 2).tsum_add
            (summable_supplyTerm q r hw₂ |>.mul_left 2),
          ← (summable_supplyTerm q r hu₁_adom).tsum_add (summable_supplyTerm q r hu₂_adom)]
        congr 1; ext j
        have hsq := supply_quad_identity sys q r x y u₁ u₂ j
        rwa [hw₁_eq, hw₂_eq] at hsq
      linarith
    have h1 : sSup (l2SupplySet sys q r x) ≤
        (sSup (l2SupplySet sys q r (x + y)) + sSup (l2SupplySet sys q r (x - y)) -
          2 * sSup (l2SupplySet sys q r y)) / 2 := by
      refine csSup_le (hS_ne x) fun w₁ hw₁ ↦ ?_
      have h2 : sSup (l2SupplySet sys q r y) ≤
          (sSup (l2SupplySet sys q r (x + y)) + sSup (l2SupplySet sys q r (x - y)) -
            2 * w₁) / 2 :=
        csSup_le (hS_ne y) fun w₂ hw₂ ↦ by linarith [hpair w₁ hw₁ w₂ hw₂]
      linarith
    linarith
  exact le_antisymm hle1 hle2

private lemma l2Supply_bellman (sys : StateSpaceSystem n m) (q r : ℝ)
    (hS_ne : ∀ x₀, (l2SupplySet sys q r x₀).Nonempty)
    (hS_bdd : ∀ x₀, BddAbove (l2SupplySet sys q r x₀))
    (x : Fin n → ℝ) (u₀ : Fin m → ℝ) :
    sSup (l2SupplySet sys q r (sys.A *ᵥ x + sys.B *ᵥ u₀)) +
      (q * ((sys.C *ᵥ x + sys.D *ᵥ u₀) ⬝ᵥ (sys.C *ᵥ x + sys.D *ᵥ u₀)) + r * (u₀ ⬝ᵥ u₀)) ≤
      sSup (l2SupplySet sys q r x) := by
  have hle : ∀ s ∈ l2SupplySet sys q r (sys.A *ᵥ x + sys.B *ᵥ u₀),
      s + (q * ((sys.C *ᵥ x + sys.D *ᵥ u₀) ⬝ᵥ (sys.C *ᵥ x + sys.D *ᵥ u₀)) + r * (u₀ ⬝ᵥ u₀)) ≤
        sSup (l2SupplySet sys q r x) := by
    rintro s ⟨v, hv, rfl⟩
    let w : ℕ → Fin m → ℝ := fun j ↦ if j = 0 then u₀ else v (j - 1)
    obtain ⟨hw0, hws⟩ := prepend_trajectory_eq sys x u₀ v
    have hw_adom : L2Adom sys x w := by
      refine ⟨(summable_nat_add_iff 1).mp (by simpa [w] using hv.1), ?_⟩
      rw [← summable_nat_add_iff 1]
      have hy_eq : (fun j ↦ outputSeq sys x w (j + 1) ⬝ᵥ outputSeq sys x w (j + 1)) =
          fun j ↦ outputSeq sys (sys.A *ᵥ x + sys.B *ᵥ u₀) v j ⬝ᵥ
            outputSeq sys (sys.A *ᵥ x + sys.B *ᵥ u₀) v j := by
        ext j; rw [hws j]
      rw [hy_eq]
      exact hv.2
    have hmem : ∑' j, supplyTerm sys q r x w j ≤ sSup (l2SupplySet sys q r x) :=
      le_csSup (hS_bdd x) ⟨w, hw_adom, rfl⟩
    rw [Summable.tsum_eq_zero_add (summable_supplyTerm q r hw_adom)] at hmem
    have htail : (∑' j, supplyTerm sys q r x w (j + 1)) =
        ∑' j, supplyTerm sys q r (sys.A *ᵥ x + sys.B *ᵥ u₀) v j := by
      congr 1; ext j
      have hwj : w (j + 1) = v j := by simp [w]
      dsimp only [supplyTerm]
      rw [hws j, hwj]
    have hhead : supplyTerm sys q r x w 0 =
        q * ((sys.C *ᵥ x + sys.D *ᵥ u₀) ⬝ᵥ (sys.C *ᵥ x + sys.D *ᵥ u₀)) + r * (u₀ ⬝ᵥ u₀) := by
      have hw0' : w 0 = u₀ := rfl
      dsimp only [supplyTerm]
      rw [hw0, hw0']
    linarith
  have hle' : sSup (l2SupplySet sys q r (sys.A *ᵥ x + sys.B *ᵥ u₀)) ≤
      sSup (l2SupplySet sys q r x) -
        (q * ((sys.C *ᵥ x + sys.D *ᵥ u₀) ⬝ᵥ (sys.C *ᵥ x + sys.D *ᵥ u₀)) + r * (u₀ ⬝ᵥ u₀)) :=
    csSup_le (hS_ne _) fun s hs ↦ by linarith [hle s hs]
  linarith

/-- **Infinite-horizon Available-Storage Dissipativity Theorem**: if `(A, B)` is controllable and
every square-summable trajectory `(u, y)` starting from `x₀ = 0` satisfies the quadratic supply
inequality `∑' k, (q * ‖y_k‖² + r * ‖u_k‖²) ≤ 0`, then there exists a symmetric matrix `P`
satisfying the discrete-time KYP dissipation inequality for `(q, r)`. -/
theorem exists_symm_dissipativeLMI_of_l2Supply (sys : StateSpaceSystem n m)
    (hCtrl : Matrix.IsControllable sys.A sys.B) (q r : ℝ)
    (hSupply : ∀ u : ℕ → Fin m → ℝ,
      Summable (fun k ↦ u k ⬝ᵥ u k) →
      Summable (fun k ↦ outputSeq sys 0 u k ⬝ᵥ outputSeq sys 0 u k) →
      ∑' k, (q * (outputSeq sys 0 u k ⬝ᵥ outputSeq sys 0 u k) + r * (u k ⬝ᵥ u k)) ≤ 0) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.IsSymm ∧ ∀ (x : Fin n → ℝ) (u : Fin m → ℝ),
      (sys.A *ᵥ x + sys.B *ᵥ u) ⬝ᵥ (P *ᵥ (sys.A *ᵥ x + sys.B *ᵥ u)) - x ⬝ᵥ (P *ᵥ x) +
        q * ((sys.C *ᵥ x + sys.D *ᵥ u) ⬝ᵥ (sys.C *ᵥ x + sys.D *ᵥ u)) + r * (u ⬝ᵥ u) ≤ 0 := by
  obtain ⟨W⟩ := exists_linearReachWitness sys hCtrl
  obtain ⟨uDead, C_low, huDead_adom, huDead_low⟩ := l2Supply_deadbeat_lower sys W q r
  have hS_ne : ∀ x₀, (l2SupplySet sys q r x₀).Nonempty :=
    fun x₀ ↦ ⟨_, uDead x₀, huDead_adom x₀, rfl⟩
  have hS_bdd : ∀ x₀, BddAbove (l2SupplySet sys q r x₀) := fun x₀ ↦
    ⟨(|q| * W.C₂ + |r| * W.C₁) * (x₀ ⬝ᵥ x₀), by
      rintro s ⟨v, hv, rfl⟩; exact l2Supply_concat_le sys W q r hSupply x₀ v hv⟩
  let V : (Fin n → ℝ) → ℝ := fun x₀ ↦ sSup (l2SupplySet sys q r x₀)
  have hV_bound : ∃ C : ℝ, ∀ x₀ : Fin n → ℝ, |V x₀| ≤ C * (x₀ ⬝ᵥ x₀) := by
    refine ⟨max (|q| * W.C₂ + |r| * W.C₁) C_low, fun x₀ ↦ ?_⟩
    have hup_sSup : V x₀ ≤ (|q| * W.C₂ + |r| * W.C₁) * (x₀ ⬝ᵥ x₀) :=
      csSup_le (hS_ne x₀) (by
        rintro s ⟨v, hv, rfl⟩; exact l2Supply_concat_le sys W q r hSupply x₀ v hv)
    have hup : V x₀ ≤ max (|q| * W.C₂ + |r| * W.C₁) C_low * (x₀ ⬝ᵥ x₀) :=
      hup_sSup.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (dotProduct_self_nonneg x₀))
    have hlo : -(max (|q| * W.C₂ + |r| * W.C₁) C_low * (x₀ ⬝ᵥ x₀)) ≤ V x₀ := by
      have h1 : -(max (|q| * W.C₂ + |r| * W.C₁) C_low * (x₀ ⬝ᵥ x₀)) ≤
          -(C_low * (x₀ ⬝ᵥ x₀)) :=
        neg_le_neg (mul_le_mul_of_nonneg_right (le_max_right _ _) (dotProduct_self_nonneg x₀))
      exact h1.trans
        ((huDead_low x₀).trans (le_csSup (hS_bdd x₀) ⟨uDead x₀, huDead_adom x₀, rfl⟩))
    exact abs_le.mpr ⟨hlo, hup⟩
  obtain ⟨P, hPsymm, hVP⟩ := exists_symmMatrix_eq_of_parallelogram V
    (l2Supply_para sys q r hS_ne hS_bdd)
    (l2Supply_scale sys q r hSupply hS_ne hS_bdd) hV_bound
  refine ⟨P, hPsymm, fun x u₀ ↦ ?_⟩
  rw [← hVP (sys.A *ᵥ x + sys.B *ᵥ u₀), ← hVP x]
  have hbell := l2Supply_bellman sys q r hS_ne hS_bdd x u₀
  linarith

/-- **Infinite-horizon KYP Bounded Real Lemma**: if `(A, B)` is controllable and every
square-summable input–output trajectory starting from `x₀ = 0` satisfies `‖y‖_2 ≤ γ ‖u‖_2`,
then there exists a symmetric matrix `P` satisfying `maxGainLMI sys P γ ⪯ 0`. -/
theorem exists_symm_maxGainLMI_of_l2Gain (sys : StateSpaceSystem n m)
    (hCtrl : Matrix.IsControllable sys.A sys.B) (γ : ℝ)
    (hGain : ∀ u : ℕ → Fin m → ℝ,
      Summable (fun k ↦ u k ⬝ᵥ u k) →
      Summable (fun k ↦ outputSeq sys 0 u k ⬝ᵥ outputSeq sys 0 u k) →
      ∑' k, (outputSeq sys 0 u k ⬝ᵥ outputSeq sys 0 u k) ≤ γ ^ 2 * ∑' k, (u k ⬝ᵥ u k)) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.IsSymm ∧ (-maxGainLMI sys P γ).PosSemidef := by
  obtain ⟨P, hPsymm, hQuad⟩ :=
    exists_symm_dissipativeLMI_of_l2Supply sys hCtrl 1 (-(γ ^ 2)) fun u hu hy ↦ by
      have hsum : (∑' k, supplyTerm sys 1 (-(γ ^ 2)) 0 u k) =
          ∑' k, (outputSeq sys 0 u k ⬝ᵥ outputSeq sys 0 u k) - γ ^ 2 * ∑' k, (u k ⬝ᵥ u k) := by
        simp_rw [supplyTerm, one_mul, neg_mul, ← sub_eq_add_neg]
        rw [Summable.tsum_sub hy (hu.mul_left (γ ^ 2)), tsum_mul_left]
      dsimp only [supplyTerm] at hsum
      linarith [hGain u hu hy]
  refine ⟨P, hPsymm,
    (neg_blockLMI_posSemidef_iff (maxGainLMI_isSymm hPsymm γ)).mpr fun x u ↦ ?_⟩
  rw [quadForm_maxGainLMI_eq]
  have hx := hQuad x u
  linarith

/-- **Infinite-horizon KYP Minimum-Gain Theorem**: if `(A, B)` is controllable and every
square-summable input–output trajectory starting from `x₀ = 0` satisfies `ζ ‖u‖_2 ≤ ‖y‖_2`,
then there exists a symmetric matrix `P` satisfying `minGainLMI sys P ζ ⪯ 0`. -/
theorem exists_symm_minGainLMI_of_l2Gain (sys : StateSpaceSystem n m)
    (hCtrl : Matrix.IsControllable sys.A sys.B) (ζ : ℝ)
    (hGain : ∀ u : ℕ → Fin m → ℝ,
      Summable (fun k ↦ u k ⬝ᵥ u k) →
      Summable (fun k ↦ outputSeq sys 0 u k ⬝ᵥ outputSeq sys 0 u k) →
      ζ ^ 2 * ∑' k, (u k ⬝ᵥ u k) ≤ ∑' k, (outputSeq sys 0 u k ⬝ᵥ outputSeq sys 0 u k)) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.IsSymm ∧ (-minGainLMI sys P ζ).PosSemidef := by
  obtain ⟨P, hPsymm, hQuad⟩ :=
    exists_symm_dissipativeLMI_of_l2Supply sys hCtrl (-1) (ζ ^ 2) fun u hu hy ↦ by
      have hsum : (∑' k, supplyTerm sys (-1) (ζ ^ 2) 0 u k) =
          ζ ^ 2 * ∑' k, (u k ⬝ᵥ u k) - ∑' k, (outputSeq sys 0 u k ⬝ᵥ outputSeq sys 0 u k) := by
        have hneg : (∑' k, supplyTerm sys (-1) (ζ ^ 2) 0 u k) =
            ∑' k, ((ζ ^ 2) * (u k ⬝ᵥ u k) - (outputSeq sys 0 u k ⬝ᵥ outputSeq sys 0 u k)) := by
          congr 1; ext k; simp [supplyTerm]; ring
        rw [hneg, Summable.tsum_sub (hu.mul_left (ζ ^ 2)) hy, tsum_mul_left]
      dsimp only [supplyTerm] at hsum
      linarith [hGain u hu hy]
  refine ⟨P, hPsymm,
    (neg_blockLMI_posSemidef_iff (minGainLMI_isSymm hPsymm ζ)).mpr fun x u ↦ ?_⟩
  rw [quadForm_minGainLMI_eq]
  have hx := hQuad x u
  linarith

end AvailableStorageKYP

end Papers.arxiv_2603_05239
