/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour-Eddine Fahssi, "The limits of Schur
   multipliers in Pólya conversion problems for the $q$-permanent function", arXiv:2605.24349v2,
   https://arxiv.org/abs/2605.24349v1. Original paper copyright (c) 2026 Nour-Eddine Fahssi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2605_24349.MixedPolya

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Mixed Pólya Low-Dimensional Counts, Sign-Matrix Invariants, and Zero Locus

Continuation of Section 6 and Appendix A of `arXiv:2605.24349v2` inside
`namespace Papers.arxiv_2605_24349` under standard Lean axioms: low-dimensional component counts
($a_2 = 4, a_3 = 15, a_4 = 8$), Appendix A target-vector tables, unified derivative relation,
Proposition 6.3, Table 2 spectra, trace coset non-invariance, Corollary 6.4, and Example 6.5.
-/

public section

namespace Papers.arxiv_2605_24349

open Finset Matrix
open scoped Matrix

private lemma invLength_eq_card {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.invLength = #(Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1) := by
  rw [Equiv.Perm.invLength_def]; congr 1; ext ⟨i, j⟩; simp [Finset.mem_inversions]

private lemma neg_mul_cpow_int (q : ℂ) (k : ℤ) :
    (-q) ^ ((k : ℝ) : ℂ) = (-1 : ℂ) ^ k * q ^ k := by
  rw [show ((k : ℝ) : ℂ) = (k : ℂ) by norm_cast, Complex.cpow_intCast,
    show -q = (-1 : ℂ) * q by ring, mul_zpow]

private lemma perm_fin_two_cases (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  generalize e0 : σ 0 = a0 at *; generalize e1 : σ 1 = a1 at *
  fin_cases a0 <;> fin_cases a1
  · exact absurd rfl h01
  · exact Or.inl (Equiv.ext fun i ↦ by fin_cases i <;> simp [e0, e1])
  · exact Or.inr (Equiv.ext fun i ↦ by fin_cases i <;> simp [e0, e1])
  · exact absurd rfl h01

private lemma σTrace_map_intCast {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) ℤ) :
    σTrace σ (M.map (Int.cast : ℤ → ℝ)) = ((σTrace σ M : ℤ) : ℝ) := by
  simp [σTrace_def, Int.cast_sum]

/-! ### 5. Low-dimensional component counts ($a_2 = 4$, $a_3 = 15$, $a_4 = 8$) and Appendix A -/

section LowDimCountsAndAppendix

/-! #### Dimension $n = 2$ ($a_2 = 4$) -/

/-- Explicit integer base matrices for the 4 components of $\mathcal{M}_2$. -/
def appendix2BaseMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => !![0, 1; 0, 0] | 1 => !![0, 0; 0, 0] | 2 => !![-1, 1; 0, 0] | 3 => !![-1, 0; 0, 0]

/-- The 4 consistent boolean-gap target vectors for $n = 2$. -/
def appendix2Targets (k : Fin 4) (σ : Equiv.Perm (Fin 2)) : ℤ :=
  σTrace σ (appendix2BaseMat k)

theorem mixedMat2_mem_mixedExponentsUniversal :
    mixedMat2.map (Int.cast : ℤ → ℝ) ∈ mixedExponentsUniversal 2 :=
  mem_mixedExponentsUniversal_of_int mixedMat2 fun σ ↦ by
    rcases perm_fin_two_cases σ with rfl | rfl <;>
      (simp only [σTrace_def, invLength_eq_card, mixedMat2_def]; decide)

theorem appendix2Targets_mem (k : Fin 4) : appendix2Targets k ∈ mixedTargetSet 2 := by
  rw [mem_mixedTargetSet_iff]; refine ⟨fun σ ↦ ?_, appendix2BaseMat k, fun _ ↦ rfl⟩
  rcases perm_fin_two_cases σ with rfl | rfl <;>
    (simp only [appendix2Targets, σTrace_def, invLength_eq_card]; revert k; decide)

theorem mixedTargetSet_two_eq_image :
    mixedTargetSet 2 = Finset.univ.image appendix2Targets := by
  ext b; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun hb ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ appendix2Targets_mem k⟩
  have hgap := (mem_mixedTargetSet_iff.mp hb).1
  have h1 : b 1 = 0 ∨ b 1 = -1 := by simpa [invLength_eq_card] using hgap 1
  have hs : b (Equiv.swap 0 1) = 1 ∨ b (Equiv.swap 0 1) = 0 := by
    have hl : (Equiv.swap (0 : Fin 2) 1).invLength = 1 := by rw [invLength_eq_card]; decide
    simpa [hl] using hgap (Equiv.swap 0 1)
  have hmk : ∀ k : Fin 4, appendix2Targets k 1 = b 1 →
      appendix2Targets k (Equiv.swap 0 1) = b (Equiv.swap 0 1) → appendix2Targets k = b :=
    fun k e1 e2 ↦ funext fun σ ↦ by rcases perm_fin_two_cases σ with rfl | rfl <;> assumption
  have hev : ∀ k : Fin 4, appendix2Targets k 1 = (![0, 0, -1, -1] : Fin 4 → ℤ) k ∧
      appendix2Targets k (Equiv.swap 0 1) = (![1, 0, 1, 0] : Fin 4 → ℤ) k := by
    simp only [appendix2Targets, σTrace_def]; decide
  rcases h1 with h1 | h1 <;> rcases hs with hs | hs
  · exact ⟨0, hmk 0 (by simpa [h1] using (hev 0).1) (by simpa [hs] using (hev 0).2)⟩
  · exact ⟨1, hmk 1 (by simpa [h1] using (hev 1).1) (by simpa [hs] using (hev 1).2)⟩
  · exact ⟨2, hmk 2 (by simpa [h1] using (hev 2).1) (by simpa [hs] using (hev 2).2)⟩
  · exact ⟨3, hmk 3 (by simpa [h1] using (hev 3).1) (by simpa [hs] using (hev 3).2)⟩

theorem card_mixedTargetSet_two : (mixedTargetSet 2).card = 4 := by
  rw [mixedTargetSet_two_eq_image, Finset.card_image_of_injective]; · simp
  · intro i j heq; have h1 := congrFun heq 1; have h2 := congrFun heq (Equiv.swap 0 1)
    clear heq; simp only [appendix2Targets, σTrace_def] at h1 h2; revert i j h1 h2; decide

/-! #### Dimension $n = 3$ ($a_3 = 15$, Appendix A L1033–1040) -/

/-- The 6 permutations of `Fin 3` in the Appendix A order
`(id, (23), (12), (123), (132), (13))`. -/
def appendix3Perms : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => 1 | 1 => Equiv.swap 1 2 | 2 => Equiv.swap 0 1
  | 3 => Equiv.swap 0 1 * Equiv.swap 1 2 | 4 => Equiv.swap 1 2 * Equiv.swap 0 1
  | 5 => Equiv.swap 0 2

private def perm3Idx (σ : Equiv.Perm (Fin 3)) : Fin 6 :=
  match (σ 0 : ℕ), (σ 1 : ℕ) with
  | 0, 1 => 0 | 0, _ => 1 | 1, 0 => 2 | 1, _ => 3 | _, 0 => 4 | _, _ => 5

private lemma perm_fin3_ext {σ τ : Equiv.Perm (Fin 3)}
    (h0 : σ 0 = τ 0) (h1 : σ 1 = τ 1) (h2 : σ 2 = τ 2) : σ = τ :=
  Equiv.ext fun i ↦ by fin_cases i <;> assumption

private lemma appendix3Perms_perm3Idx (σ : Equiv.Perm (Fin 3)) :
    appendix3Perms (perm3Idx σ) = σ := by
  have h01 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have h02 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have h12 := σ.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  generalize e0 : σ 0 = a0 at *; generalize e1 : σ 1 = a1 at *; generalize e2 : σ 2 = a2 at *
  fin_cases a0 <;> fin_cases a1; all_goals try exact absurd rfl h01
  all_goals fin_cases a2
  all_goals first | exact absurd rfl h02 | exact absurd rfl h12 |
    (refine perm_fin3_ext ?_ ?_ ?_ <;>
      (dsimp only [perm3Idx]; rw [e0, e1]; (try rw [e2]); decide))

private def appendix3Equiv : Fin 6 ≃ Equiv.Perm (Fin 3) :=
  ⟨appendix3Perms, perm3Idx, fun i ↦ by revert i; decide, appendix3Perms_perm3Idx⟩

theorem mixedMat3_mem_mixedExponentsUniversal :
    mixedMat3.map (Int.cast : ℤ → ℝ) ∈ mixedExponentsUniversal 3 :=
  mem_mixedExponentsUniversal_of_int mixedMat3 fun σ ↦ by
    have h : ∀ i : Fin 6,
        σTrace (appendix3Perms i) mixedMat3 = ((appendix3Perms i).invLength : ℤ) ∨
        σTrace (appendix3Perms i) mixedMat3 = ((appendix3Perms i).invLength : ℤ) - 1 := by
      simp only [σTrace_def, invLength_eq_card, mixedMat3_def]; decide
    rw [← appendix3Perms_perm3Idx σ]; exact h (perm3Idx σ)

/-- Explicit integer base matrices realizing all 15 Appendix A target vectors for $n = 3$. -/
def appendix3BaseMat : Fin 15 → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => !![0, 0, 0; 0, -1, -2; 3, 2, 0]   | 1 => !![0, 0, 0; 0, -1, -2; 4, 2, 1]
  | 2 => !![0, 0, 0; 0, -1, -2; 3, 2, 1]   | 3 => !![0, 0, 0; 0, -1, -1; 3, 1, 0]
  | 4 => !![0, 0, 0; 0, 0, -2; 3, 2, 0]    | 5 => !![0, 0, 0; 0, 0, -1; 3, 2, 0]
  | 6 => !![0, 0, 0; 0, -1, -2; 4, 2, 0]   | 7 => !![0, 0, 0; 0, 0, -1; 2, 2, 0]
  | 8 => !![0, 0, 0; 0, -1, -1; 3, 2, 0]   | 9 => !![0, 0, 0; 0, -2, -2; 4, 2, 1]
  | 10 => !![0, 0, 0; 0, 0, -1; 3, 1, 0]   | 11 => !![0, 0, 0; 0, -1, -1; 3, 1, 1]
  | 12 => !![0, 0, 0; 0, 0, -1; 2, 1, 0]   | 13 => !![0, 0, 0; 0, 0, 0; 2, 1, 0]
  | 14 => !![0, 0, 0; 0, -1, -1; 3, 2, 1]

/-- The 15 consistent boolean-gap target vectors for $n = 3$ from Appendix A. -/
def appendix3Targets (k : Fin 15) (σ : Equiv.Perm (Fin 3)) : ℤ :=
  σTrace σ (appendix3BaseMat k)

/-- Explicit 6-tuple table of the 15 target vectors in Appendix A (L1034–1040). -/
def appendix3Table : Fin 15 → Fin 6 → ℤ
  | 0 => ![-1, 0, 0, 1, 2, 2]   | 1 => ![0, 0, 1, 2, 2, 3]    | 2 => ![0, 0, 1, 1, 2, 2]
  | 3 => ![-1, 0, 0, 2, 1, 2]   | 4 => ![0, 0, 0, 1, 2, 3]    | 5 => ![0, 1, 0, 2, 2, 3]
  | 6 => ![-1, 0, 0, 2, 2, 3]   | 7 => ![0, 1, 0, 1, 2, 2]    | 8 => ![-1, 1, 0, 2, 2, 2]
  | 9 => ![-1, 0, 1, 2, 2, 2]   | 10 => ![0, 0, 0, 2, 1, 3]   | 11 => ![0, 0, 1, 2, 1, 2]
  | 12 => ![0, 0, 0, 1, 1, 2]   | 13 => ![0, 1, 0, 2, 1, 2]   | 14 => ![0, 1, 1, 2, 2, 2]

theorem appendix3Targets_eq_table (k : Fin 15) (i : Fin 6) :
    appendix3Targets k (appendix3Perms i) = appendix3Table k i := by
  simp only [appendix3Targets, σTrace_def]; revert k i; decide

theorem appendix3Targets_mem (k : Fin 15) : appendix3Targets k ∈ mixedTargetSet 3 := by
  rw [mem_mixedTargetSet_iff]; refine ⟨fun σ ↦ ?_, appendix3BaseMat k, fun _ ↦ rfl⟩
  rw [← appendix3Perms_perm3Idx σ, appendix3Targets_eq_table]
  exact (by simp only [invLength_eq_card]; decide : ∀ k : Fin 15, ∀ i : Fin 6,
    appendix3Table k i = ((appendix3Perms i).invLength : ℤ) ∨
    appendix3Table k i = ((appendix3Perms i).invLength : ℤ) - 1) k (perm3Idx σ)

private lemma appendix3_even_odd_sum (M : Matrix (Fin 3) (Fin 3) ℤ) :
    σTrace (appendix3Perms 0) M + σTrace (appendix3Perms 3) M + σTrace (appendix3Perms 4) M =
      σTrace (appendix3Perms 1) M + σTrace (appendix3Perms 2) M +
        σTrace (appendix3Perms 5) M := by
  simp only [σTrace_def, Fin.sum_univ_three, appendix3Perms, Equiv.Perm.one_apply,
    Equiv.Perm.mul_apply, Equiv.swap_apply_def]; simp; ring

private lemma appendix3_bool_exhaust :
    ∀ d : Fin 6 → Bool,
      let v : Fin 6 → ℤ := fun i ↦ ((appendix3Perms i).invLength : ℤ) - if d i then 1 else 0
      v 0 + v 3 + v 4 = v 1 + v 2 + v 5 →
      ∃ k : Fin 15, ∀ i : Fin 6, appendix3Table k i = v i := by
  simp only [invLength_eq_card]; decide

theorem mixedTargetSet_three_eq_image :
    mixedTargetSet 3 = Finset.univ.image appendix3Targets := by
  ext b; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun hb ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ appendix3Targets_mem k⟩
  obtain ⟨hgap, M₀, hM₀⟩ := mem_mixedTargetSet_iff.mp hb
  let d : Fin 6 → Bool :=
    fun i ↦ decide (b (appendix3Perms i) = ((appendix3Perms i).invLength : ℤ) - 1)
  have hv : ∀ i : Fin 6, ((appendix3Perms i).invLength : ℤ) - (if d i then 1 else 0) =
      b (appendix3Perms i) := fun i ↦ by
    rcases hgap (appendix3Perms i) with h | h
    · have hne : b (appendix3Perms i) ≠ ((appendix3Perms i).invLength : ℤ) - 1 := by omega
      simp only [d, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte, sub_zero, h]
    · simp only [d, h, decide_true, ↓reduceIte]
  obtain ⟨k, hk⟩ := appendix3_bool_exhaust d
    (by simp only [hv, ← hM₀]; exact appendix3_even_odd_sum M₀)
  exact ⟨k, funext fun σ ↦ by
    rw [← appendix3Perms_perm3Idx σ, appendix3Targets_eq_table, hk]; exact hv _⟩

theorem card_mixedTargetSet_three : (mixedTargetSet 3).card = 15 := by
  rw [mixedTargetSet_three_eq_image, Finset.card_image_of_injective]; · simp
  · intro i j heq
    have htab : ∀ r : Fin 6, appendix3Table i r = appendix3Table j r := fun r ↦ by
      rw [← appendix3Targets_eq_table, ← appendix3Targets_eq_table]; exact congrFun heq _
    clear heq; revert i j htab; decide

/-! #### Dimension $n = 4$ ($a_4 = 8$, Appendix A L1041–1053) -/

/-- The 24 permutations of `Fin 4` in lexicographic order matching Appendix A (L1041). -/
def appendix4Perms : Fin 24 → Equiv.Perm (Fin 4)
  | 0 => 1                                              | 1 => Equiv.swap 2 3
  | 2 => Equiv.swap 1 2                                 | 3 => Equiv.swap 1 2 * Equiv.swap 2 3
  | 4 => Equiv.swap 1 3 * Equiv.swap 3 2                | 5 => Equiv.swap 1 3
  | 6 => Equiv.swap 0 1                                 | 7 => Equiv.swap 0 1 * Equiv.swap 2 3
  | 8 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 9 => Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
  | 10 => Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2
  | 11 => Equiv.swap 0 1 * Equiv.swap 1 3               | 12 => Equiv.swap 0 2 * Equiv.swap 2 1
  | 13 => Equiv.swap 0 2 * Equiv.swap 2 3 * Equiv.swap 3 1
  | 14 => Equiv.swap 0 2                                | 15 => Equiv.swap 0 2 * Equiv.swap 2 3
  | 16 => Equiv.swap 0 2 * Equiv.swap 1 3
  | 17 => Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3
  | 18 => Equiv.swap 0 3 * Equiv.swap 3 2 * Equiv.swap 2 1
  | 19 => Equiv.swap 0 3 * Equiv.swap 3 1               | 20 => Equiv.swap 0 3 * Equiv.swap 3 2
  | 21 => Equiv.swap 0 3
  | 22 => Equiv.swap 0 3 * Equiv.swap 3 1 * Equiv.swap 1 2
  | _ => Equiv.swap 0 3 * Equiv.swap 1 2

private def perm4Idx (σ : Equiv.Perm (Fin 4)) : Fin 24 :=
  match (σ 0 : ℕ), (σ 1 : ℕ), (σ 2 : ℕ) with
  | 0, 1, 2 => 0  | 0, 1, 3 => 1  | 0, 2, 1 => 2  | 0, 2, 3 => 3
  | 0, 3, 1 => 4  | 0, 3, 2 => 5  | 1, 0, 2 => 6  | 1, 0, 3 => 7
  | 1, 2, 0 => 8  | 1, 2, 3 => 9  | 1, 3, 0 => 10 | 1, 3, 2 => 11
  | 2, 0, 1 => 12 | 2, 0, 3 => 13 | 2, 1, 0 => 14 | 2, 1, 3 => 15
  | 2, 3, 0 => 16 | 2, 3, 1 => 17 | 3, 0, 1 => 18 | 3, 0, 2 => 19
  | 3, 1, 0 => 20 | 3, 1, 2 => 21 | 3, 2, 0 => 22 | _, _, _ => 23

private lemma perm_fin4_ext {σ τ : Equiv.Perm (Fin 4)}
    (h0 : σ 0 = τ 0) (h1 : σ 1 = τ 1) (h2 : σ 2 = τ 2) (h3 : σ 3 = τ 3) : σ = τ :=
  Equiv.ext fun i ↦ by fin_cases i <;> assumption

private lemma appendix4Perms_perm4Idx (σ : Equiv.Perm (Fin 4)) :
    appendix4Perms (perm4Idx σ) = σ := by
  have h01 := σ.injective.ne (by decide : (0 : Fin 4) ≠ 1)
  have h02 := σ.injective.ne (by decide : (0 : Fin 4) ≠ 2)
  have h03 := σ.injective.ne (by decide : (0 : Fin 4) ≠ 3)
  have h12 := σ.injective.ne (by decide : (1 : Fin 4) ≠ 2)
  have h13 := σ.injective.ne (by decide : (1 : Fin 4) ≠ 3)
  have h23 := σ.injective.ne (by decide : (2 : Fin 4) ≠ 3)
  generalize e0 : σ 0 = a0 at *; generalize e1 : σ 1 = a1 at *
  generalize e2 : σ 2 = a2 at *; generalize e3 : σ 3 = a3 at *
  fin_cases a0 <;> fin_cases a1; all_goals try exact absurd rfl h01
  all_goals fin_cases a2; all_goals try exact absurd rfl h02
  all_goals try exact absurd rfl h12
  all_goals fin_cases a3
  all_goals first | exact absurd rfl h03 | exact absurd rfl h13 | exact absurd rfl h23 |
    (refine perm_fin4_ext ?_ ?_ ?_ ?_ <;>
      (dsimp only [perm4Idx]; rw [e0, e1, e2]; (try rw [e3]); decide))

private def appendix4Equiv : Fin 24 ≃ Equiv.Perm (Fin 4) :=
  ⟨appendix4Perms, perm4Idx, fun r ↦ by revert r; decide, appendix4Perms_perm4Idx⟩

theorem mixedMat4_mem_mixedExponentsUniversal :
    mixedMat4.map (Int.cast : ℤ → ℝ) ∈ mixedExponentsUniversal 4 :=
  mem_mixedExponentsUniversal_of_int mixedMat4 fun σ ↦ by
    have h : ∀ r : Fin 24,
        σTrace (appendix4Perms r) mixedMat4 = ((appendix4Perms r).invLength : ℤ) ∨
        σTrace (appendix4Perms r) mixedMat4 = ((appendix4Perms r).invLength : ℤ) - 1 := by
      simp only [σTrace_def, invLength_eq_card, mixedMat4_def]; decide
    rw [← appendix4Perms_perm4Idx σ]; exact h (perm4Idx σ)

/-- Explicit integer base matrices realizing all 8 Appendix A target vectors for $n = 4$. -/
def appendix4BaseMat : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => !![0, 0, 0, 0; 0, 0, 0, -1; 0, -1, -2, -3; 6, 5, 4, 2]
  | 1 => !![0, 0, 0, 0; 0, 0, -1, -1; 0, 0, -2, -2; 6, 5, 3, 2]
  | 2 => !![0, 0, 0, 0; 0, 0, -1, -2; 0, -1, -2, -3; 7, 6, 4, 2]
  | 3 => !![0, 0, 0, 0; 0, 0, -1, -1; 0, -1, -2, -3; 7, 5, 4, 2]
  | 4 => !![0, 0, 0, 0; 0, -1, -1, -2; 0, -1, -2, -3; 7, 6, 4, 3]
  | 5 => !![0, 0, 0, 0; 0, -1, -1, -1; 0, -1, -2, -3; 7, 5, 4, 3]
  | 6 => !![0, 0, 0, 0; 0, -1, -1, -2; 0, -2, -2, -4; 8, 6, 5, 3]
  | 7 => !![0, 0, 0, 0; 0, -1, -2, -2; 0, -1, -2, -3; 8, 6, 4, 3]

/-- The 8 consistent boolean-gap target vectors for $n = 4$ from Appendix A. -/
def appendix4Targets (k : Fin 8) (σ : Equiv.Perm (Fin 4)) : ℤ :=
  σTrace σ (appendix4BaseMat k)

/-- Explicit 24-tuple table of the 8 target vectors in Appendix A (L1044–1051). -/
def appendix4Table : Fin 8 → Fin 24 → ℤ
  | 0 => ![0, 1, 1, 2, 2, 2, 0, 1, 2, 3, 3, 3, 1, 2, 2, 3, 4, 4, 3, 3, 4, 4, 5, 5]
  | 1 => ![0, 1, 1, 2, 2, 2, 0, 1, 1, 3, 2, 3, 2, 3, 2, 4, 4, 5, 3, 3, 3, 4, 4, 5]
  | 2 => ![0, 1, 0, 2, 1, 2, 0, 1, 1, 3, 2, 3, 1, 3, 2, 4, 4, 4, 3, 4, 4, 5, 5, 5]
  | 3 => ![0, 1, 0, 1, 2, 2, 0, 1, 1, 3, 3, 4, 1, 2, 2, 4, 4, 5, 3, 3, 4, 5, 4, 5]
  | 4 => ![0, 0, 1, 2, 1, 2, 1, 1, 2, 3, 2, 3, 2, 3, 2, 3, 4, 4, 3, 4, 3, 4, 5, 5]
  | 5 => ![0, 0, 1, 1, 2, 2, 1, 1, 2, 3, 3, 4, 2, 2, 2, 3, 4, 5, 3, 3, 3, 4, 4, 5]
  | 6 => ![0, 0, 0, 1, 1, 2, 1, 1, 2, 3, 3, 4, 1, 2, 2, 3, 4, 4, 3, 4, 4, 5, 5, 5]
  | 7 => ![0, 0, 0, 1, 1, 2, 1, 1, 1, 3, 2, 4, 2, 3, 2, 4, 4, 5, 3, 4, 3, 5, 4, 5]

theorem appendix4Targets_eq_table (k : Fin 8) (i : Fin 24) :
    appendix4Targets k (appendix4Perms i) = appendix4Table k i := by
  simp only [appendix4Targets, σTrace_def]; revert k i; decide

theorem appendix4Targets_mem (k : Fin 8) : appendix4Targets k ∈ mixedTargetSet 4 := by
  rw [mem_mixedTargetSet_iff]; refine ⟨fun σ ↦ ?_, appendix4BaseMat k, fun _ ↦ rfl⟩
  rw [← appendix4Perms_perm4Idx σ, appendix4Targets_eq_table]
  exact (by simp only [invLength_eq_card]; decide : ∀ k : Fin 8, ∀ r : Fin 24,
    appendix4Table k r = ((appendix4Perms r).invLength : ℤ) ∨
    appendix4Table k r = ((appendix4Perms r).invLength : ℤ) - 1) k (perm4Idx σ)

private def a4Len : Fin 24 → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 3 | 6 => 1 | 7 => 2
  | 8 => 2 | 9 => 3 | 10 => 3 | 11 => 4 | 12 => 2 | 13 => 3 | 14 => 3 | 15 => 4
  | 16 => 4 | 17 => 5 | 18 => 3 | 19 => 4 | 20 => 4 | 21 => 5 | 22 => 5 | _ => 6

private lemma appendix4Perms_invLength (i : Fin 24) : (appendix4Perms i).invLength = a4Len i := by
  simp only [invLength_eq_card]; revert i; decide

private def perm4Weights : Fin 24 → Fin 10 → ℤ
  | 0 => ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0]     | 1 => ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 2 => ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0]     | 3 => ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
  | 4 => ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0]     | 5 => ![1, -1, -1, 1, 1, 0, 0, 0, 0, 0]
  | 6 => ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0]     | 7 => ![-1, 1, 0, 0, 0, 1, 0, 0, 0, 0]
  | 8 => ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0]     | 9 => ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
  | 10 => ![0, 0, -1, 0, 1, 0, 1, 0, 0, 0]   | 11 => ![1, -1, -1, 0, 1, 0, 0, 1, 0, 0]
  | 12 => ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0]    | 13 => ![0, 0, -1, 1, 0, 0, 0, 0, 1, 0]
  | 14 => ![1, 0, -1, 0, 0, -1, 1, 0, 1, 0]  | 15 => ![1, 0, -1, 0, 0, -1, 0, 1, 1, 0]
  | 16 => ![1, -1, -2, 1, 1, -1, 1, 0, 1, 0] | 17 => ![1, -1, -1, 0, 1, -1, 0, 1, 1, 0]
  | 18 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]    | 19 => ![1, -1, -1, 1, 0, 0, 0, 0, 0, 1]
  | 20 => ![1, 0, -1, 0, 0, -1, 1, 0, 0, 1]  | 21 => ![2, -1, -1, 0, 0, -1, 0, 1, 0, 1]
  | 22 => ![1, -1, -1, 1, 0, -1, 1, 0, 0, 1] | _ => ![1, -1, 0, 0, 0, -1, 0, 1, 0, 1]

private def perm4BasisIdx : Fin 10 → Fin 24
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 8 | 7 => 9 | 8 => 12 | _ => 18

private lemma perm4Weights_single (r : Fin 24) (a b : Fin 4) :
    σTrace (appendix4Perms r) (Matrix.single a b (1 : ℤ)) =
      ∑ k : Fin 10, perm4Weights r k *
        σTrace (appendix4Perms (perm4BasisIdx k)) (Matrix.single a b (1 : ℤ)) := by
  simp only [σTrace_def]; revert r a b; decide

private lemma σTrace_fin_four_eq_linear (M : Matrix (Fin 4) (Fin 4) ℤ) (r : Fin 24) :
    σTrace (appendix4Perms r) M =
      ∑ k : Fin 10, perm4Weights r k * σTrace (appendix4Perms (perm4BasisIdx k)) M := by
  have hM : M = ∑ a : Fin 4, ∑ b : Fin 4, M a b • Matrix.single a b (1 : ℤ) := by
    ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j] <;> simp +contextual
    · exact fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have hlin : ∀ σ : Equiv.Perm (Fin 4),
      σTrace σ M = ∑ a : Fin 4, ∑ b : Fin 4, M a b * σTrace σ (Matrix.single a b (1 : ℤ)) := by
    intro σ; conv_lhs => rw [hM]
    simp only [σTrace_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  simp only [hlin, Finset.mul_sum]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [perm4Weights_single r a b, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private def a4Eval (b0 b1 b2 b3 b4 b6 b8 b9 b12 b18 : ℤ) (r : Fin 24) : ℤ :=
  let w := perm4Weights r
  w 0 * b0 + w 1 * b1 + w 2 * b2 + w 3 * b3 + w 4 * b4 +
  w 5 * b6 + w 6 * b8 + w 7 * b9 + w 8 * b12 + w 9 * b18

private def a4Check (b0 b1 b2 b3 b4 b6 b8 b9 b12 b18 : ℤ) : Bool :=
  ([5, 7, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23] : List (Fin 24)).all fun r ↦
    let v := a4Eval b0 b1 b2 b3 b4 b6 b8 b9 b12 b18 r
    v == (a4Len r : ℤ) || v == (a4Len r : ℤ) - 1

private def a4Match (j : Fin 8) (b0 b1 b2 b3 b4 b6 b8 b9 b12 b18 : ℤ) : Bool :=
  b0 == appendix4Table j 0 && b1 == appendix4Table j 1 && b2 == appendix4Table j 2 &&
  b3 == appendix4Table j 3 && b4 == appendix4Table j 4 && b6 == appendix4Table j 6 &&
  b8 == appendix4Table j 8 && b9 == appendix4Table j 9 && b12 == appendix4Table j 12 &&
  b18 == appendix4Table j 18

private lemma appendix4_bool_exhaust :
    ∀ d0 d1 d2 d3 d4 d6 d8 d9 d12 d18 : Bool,
      let b0 : ℤ := if d0 then -1 else 0; let b1 : ℤ := if d1 then 0 else 1
      let b2 : ℤ := if d2 then 0 else 1; let b3 : ℤ := if d3 then 1 else 2
      let b4 : ℤ := if d4 then 1 else 2; let b6 : ℤ := if d6 then 0 else 1
      let b8 : ℤ := if d8 then 1 else 2; let b9 : ℤ := if d9 then 2 else 3
      let b12 : ℤ := if d12 then 1 else 2; let b18 : ℤ := if d18 then 2 else 3
      a4Check b0 b1 b2 b3 b4 b6 b8 b9 b12 b18 = true →
      ∃ j : Fin 8, a4Match j b0 b1 b2 b3 b4 b6 b8 b9 b12 b18 = true := by
  decide

private lemma appendix4_basis_classify (b : Fin 24 → ℤ)
    (hgap : ∀ r : Fin 24, b r = ((appendix4Perms r).invLength : ℤ) ∨
      b r = ((appendix4Perms r).invLength : ℤ) - 1)
    (hrel : ∀ r : Fin 24, b r = ∑ k : Fin 10, perm4Weights r k * b (perm4BasisIdx k)) :
    ∃ j : Fin 8, ∀ r : Fin 24, appendix4Table j r = b r := by
  have htab_rel : ∀ j : Fin 8, ∀ r : Fin 24,
      appendix4Table j r = ∑ k : Fin 10, perm4Weights r k *
        appendix4Table j (perm4BasisIdx k) := by decide
  have hEval : ∀ r : Fin 24,
      a4Eval (b 0) (b 1) (b 2) (b 3) (b 4) (b 6) (b 8) (b 9) (b 12) (b 18) r = b r := fun r ↦ by
    have hu : (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
    rw [hrel r, hu]
    simp only [a4Eval, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, Fin.reduceEq, or_self, not_false_eq_true]
    dsimp only [perm4BasisIdx]; simp only [add_assoc]
  have hgap' : ∀ r : Fin 24, b r = (a4Len r : ℤ) ∨ b r = (a4Len r : ℤ) - 1 := fun r ↦ by
    simpa only [appendix4Perms_invLength r] using hgap r
  have hpick : ∀ (r : Fin 24) (l1 l0 : ℤ), l1 = l0 - 1 → (b r = l0 ∨ b r = l0 - 1) →
      ∃ d : Bool, (if d then l1 else l0) = b r := fun _ _ _ heq h ↦
    h.elim (fun h ↦ ⟨false, h.symm⟩) (fun h ↦ ⟨true, heq.trans h.symm⟩)
  obtain ⟨d0, hd0⟩ := hpick 0 (-1) 0 rfl (hgap' 0); obtain ⟨d1, hd1⟩ := hpick 1 0 1 rfl (hgap' 1)
  obtain ⟨d2, hd2⟩ := hpick 2 0 1 rfl (hgap' 2); obtain ⟨d3, hd3⟩ := hpick 3 1 2 rfl (hgap' 3)
  obtain ⟨d4, hd4⟩ := hpick 4 1 2 rfl (hgap' 4); obtain ⟨d6, hd6⟩ := hpick 6 0 1 rfl (hgap' 6)
  obtain ⟨d8, hd8⟩ := hpick 8 1 2 rfl (hgap' 8); obtain ⟨d9, hd9⟩ := hpick 9 2 3 rfl (hgap' 9)
  obtain ⟨d12, hd12⟩ := hpick 12 1 2 rfl (hgap' 12)
  obtain ⟨d18, hd18⟩ := hpick 18 2 3 rfl (hgap' 18)
  have hchk : a4Check (b 0) (b 1) (b 2) (b 3) (b 4) (b 6) (b 8) (b 9) (b 12) (b 18) = true :=
    List.all_eq_true.mpr fun r _ ↦ by rw [hEval r]; rcases hgap' r with h | h <;> simp [h]
  obtain ⟨j, hj⟩ := appendix4_bool_exhaust d0 d1 d2 d3 d4 d6 d8 d9 d12 d18
    (by simpa only [hd0, hd1, hd2, hd3, hd4, hd6, hd8, hd9, hd12, hd18] using hchk)
  simp only [a4Match, hd0, hd1, hd2, hd3, hd4, hd6, hd8, hd9, hd12, hd18, Bool.and_eq_true,
    beq_iff_eq] at hj
  rcases hj with ⟨⟨⟨⟨⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e6⟩, e8⟩, e9⟩, e12⟩, e18⟩
  have hbas : ∀ k : Fin 10, appendix4Table j (perm4BasisIdx k) = b (perm4BasisIdx k) := fun k ↦ by
    fin_cases k <;> dsimp only [perm4BasisIdx]
    · exact e0.symm
    · exact e1.symm
    · exact e2.symm
    · exact e3.symm
    · exact e4.symm
    · exact e6.symm
    · exact e8.symm
    · exact e9.symm
    · exact e12.symm
    · exact e18.symm
  exact ⟨j, fun r ↦ by
    rw [htab_rel j r, hrel r]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hbas k]⟩

theorem mixedTargetSet_four_eq_image :
    mixedTargetSet 4 = Finset.univ.image appendix4Targets := by
  ext b; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun hb ↦ ?_, fun ⟨j, hj⟩ ↦ hj ▸ appendix4Targets_mem j⟩
  obtain ⟨hgap, M₀, hM₀⟩ := mem_mixedTargetSet_iff.mp hb
  obtain ⟨j, hj⟩ := appendix4_basis_classify (fun r ↦ b (appendix4Perms r))
    (fun r ↦ hgap (appendix4Perms r))
    (fun r ↦ by simp only [← hM₀]; exact σTrace_fin_four_eq_linear M₀ r)
  exact ⟨j, funext fun σ ↦ by rw [← appendix4Perms_perm4Idx σ, appendix4Targets_eq_table, hj]⟩

theorem card_mixedTargetSet_four : (mixedTargetSet 4).card = 8 := by
  rw [mixedTargetSet_four_eq_image, Finset.card_image_of_injective]; · simp
  · intro i j heq
    have htab : ∀ r : Fin 24, appendix4Table i r = appendix4Table j r := fun r ↦ by
      rw [← appendix4Targets_eq_table, ← appendix4Targets_eq_table]; exact congrFun heq _
    clear heq; revert i j htab; decide

end LowDimCountsAndAppendix

/-! ### 6. Unified derivative relation, Proposition 6.3, Table 2, and trace non-invariance -/

section InvariantsAndTableTwo

/-- Unified relation Eq. `(eq:deriv_unified)` (L931–934): for `M ∈ mixedExponentsUniversal n`,
`ε : ℂ`, and `A : Matrix (Fin n) (Fin n) ℂ`,
`∑ σ, ε^ℓ(σ) * δ_σ(M) * wt_σ(A) = (1 / 2) * (P_ε(A) - P_{-ε}((-1)^M ⊙ A))`. -/
theorem deriv_unified {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ mixedExponentsUniversal n)
    (ε : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (∑ σ : Equiv.Perm (Fin n),
        ε ^ σ.invLength * (booleanGap σ M : ℂ) * diagProd σ A) =
      (1 / 2 : ℂ) * (A.qPermanent ε - (cpowMatrix (-1) M ⊙ A).qPermanent (-ε)) := by
  have htr := mem_mixedExponentsUniversal_iff_σTrace.mp hM
  rw [Matrix.qPermanent_def, qPermanent_cpowMatrix_hadamard (by norm_num : (-1 : ℂ) ≠ 0),
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [diagProd_def, show (-ε) ^ σ.invLength * (-1 : ℂ) ^ ((σTrace σ M : ℝ) : ℂ) =
      ((-1 : ℂ) ^ σ.invLength * (-1 : ℂ) ^ ((σTrace σ M : ℝ) : ℂ)) * ε ^ σ.invLength by
    rw [show -ε = (-1 : ℂ) * ε by ring, mul_pow]; ring]
  rcases htr σ with h | h
  · have hpow : (-1 : ℂ) ^ σ.invLength * (-1 : ℂ) ^ ((σTrace σ M : ℝ) : ℂ) = 1 := by
      rw [h, show ((σ.invLength : ℝ) : ℂ) = (σ.invLength : ℂ) by norm_cast, Complex.cpow_natCast,
        ← mul_pow]; simp
    rw [hpow, show booleanGap σ M = 0 by simp [booleanGap_def, h]]; simp
  · have hpow : (-1 : ℂ) ^ σ.invLength * (-1 : ℂ) ^ ((σTrace σ M : ℝ) : ℂ) = -1 := by
      rw [show ((σTrace σ M : ℝ) : ℂ) = (((σ.invLength : ℤ) - 1 : ℤ) : ℂ) by
          rw [h]; push_cast; ring, Complex.cpow_intCast, ← zpow_natCast,
        ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      exact Odd.neg_one_zpow ⟨(σ.invLength : ℤ) - 1, by ring⟩
    rw [hpow, show booleanGap σ M = 1 by simp [booleanGap_def, h]]; simp; ring

private lemma hasDerivAt_complex_zpow (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun q : ℂ ↦ q ^ m) ((m : ℂ) * z ^ (m - 1)) z :=
  hasDerivAt_zpow m z (Or.inl hz)

/-- Analytic differentiation of the mixed Pólya identity at `q = ε ∈ {-1, 1}` (L930–935):
differentiates the RHS `((1 + q) / 2) * per(q^M ⊙ A) + ((1 - q) / 2) * det((-q)^M ⊙ A)` via the
product rule on `{q | q ≠ 0}` and equates it to `d/dq Per_q(A)` via `HasDerivAt.unique`, yielding
Eq. `(eq:deriv_unified)`. -/
theorem hasDerivAt_mixed_polya_at_pm_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ mixedExponentsUniversal n) {ε : ℂ} (hε : ε = -1 ∨ ε = 1)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt
        (fun q : ℂ ↦ ((1 + q) / 2) * (cpowMatrix q M ⊙ A).permanent +
          ((1 - q) / 2) * (cpowMatrix (-q) M ⊙ A).det)
        ((∑ σ : Equiv.Perm (Fin n),
            (σ.invLength : ℂ) * ε ^ (σ.invLength - 1) * diagProd σ A) -
          ε * (∑ σ : Equiv.Perm (Fin n),
            ε ^ σ.invLength * (booleanGap σ M : ℂ) * diagProd σ A) +
          ε * ((1 / 2 : ℂ) * (A.qPermanent ε - (cpowMatrix (-1) M ⊙ A).qPermanent (-ε)))) ε ∧
    (∑ σ : Equiv.Perm (Fin n),
        ε ^ σ.invLength * (booleanGap σ M : ℂ) * diagProd σ A) =
      (1 / 2 : ℂ) * (A.qPermanent ε - (cpowMatrix (-1) M ⊙ A).qPermanent (-ε)) := by
  have htr := mem_mixedExponentsUniversal_iff_σTrace.mp hM
  have hε0 : ε ≠ 0 := hε.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
  let k : Equiv.Perm (Fin n) → ℤ := fun σ ↦
    if σTrace σ M = (σ.invLength : ℝ) then (σ.invLength : ℤ) else (σ.invLength : ℤ) - 1
  have hk_eq : ∀ σ : Equiv.Perm (Fin n), σTrace σ M = (k σ : ℝ) := fun σ ↦ by
    rcases htr σ with h | h
    · simp [k, h]
    · simp [k, h]
  have hgap_k : ∀ σ : Equiv.Perm (Fin n),
      (booleanGap σ M : ℂ) = (σ.invLength : ℂ) - (k σ : ℂ) := fun σ ↦ by
    rw [booleanGap_def, hk_eq σ]; push_cast; ring
  have hnhds : {q : ℂ | q ≠ 0} ∈ nhds ε := isOpen_ne.mem_nhds hε0
  have hP_ev : (fun q : ℂ ↦ (cpowMatrix q M ⊙ A).permanent) =ᶠ[nhds ε]
      fun q : ℂ ↦ ∑ σ : Equiv.Perm (Fin n), q ^ (k σ) * diagProd σ A := by
    refine Filter.mem_of_superset hnhds fun q hq ↦ ?_
    change (cpowMatrix q M ⊙ A).permanent = _
    rw [permanent_cpowMatrix_hadamard hq]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hk_eq σ, show ((k σ : ℝ) : ℂ) = (k σ : ℂ) by norm_cast, Complex.cpow_intCast]
  have hD_ev : (fun q : ℂ ↦ (cpowMatrix (-q) M ⊙ A).det) =ᶠ[nhds ε]
      fun q : ℂ ↦ ∑ σ : Equiv.Perm (Fin n), (-1 : ℂ) ^ σ.invLength * (-q) ^ (k σ) * diagProd σ A :=
    by
    refine Filter.mem_of_superset hnhds fun q hq ↦ ?_
    change (cpowMatrix (-q) M ⊙ A).det = _
    rw [det_cpowMatrix_hadamard (neg_ne_zero.mpr hq)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hk_eq σ, show ((k σ : ℝ) : ℂ) = (k σ : ℂ) by norm_cast, Complex.cpow_intCast]
  have hP_deriv : HasDerivAt (fun q : ℂ ↦ (cpowMatrix q M ⊙ A).permanent)
      (∑ σ : Equiv.Perm (Fin n), (k σ : ℂ) * ε ^ (k σ - 1) * diagProd σ A) ε :=
    (HasDerivAt.fun_sum fun σ _ ↦
      (hasDerivAt_complex_zpow (k σ) hε0).mul_const (diagProd σ A)).congr_of_eventuallyEq hP_ev
  have hD_deriv : HasDerivAt (fun q : ℂ ↦ (cpowMatrix (-q) M ⊙ A).det)
      (∑ σ : Equiv.Perm (Fin n),
        (-1 : ℂ) ^ σ.invLength * (-((k σ : ℂ) * (-ε) ^ (k σ - 1))) * diagProd σ A) ε := by
    refine (HasDerivAt.fun_sum fun σ _ ↦ ?_).congr_of_eventuallyEq hD_ev
    have hz : HasDerivAt (fun q : ℂ ↦ (-q) ^ k σ) (-((k σ : ℂ) * (-ε) ^ (k σ - 1))) ε := by
      simpa only [Function.comp_def, mul_neg_one] using
        (hasDerivAt_complex_zpow (k σ) (neg_ne_zero.mpr hε0)).comp ε (hasDerivAt_neg ε)
    exact (hz.const_mul ((-1 : ℂ) ^ σ.invLength)).mul_const (diagProd σ A)
  have hlin1 : HasDerivAt (fun q : ℂ ↦ (1 + q) / 2) (1 / 2) ε := by
    simpa using ((hasDerivAt_const ε (1 : ℂ)).add (hasDerivAt_id ε)).div_const (2 : ℂ)
  have hlin2 : HasDerivAt (fun q : ℂ ↦ (1 - q) / 2) (-(1 / 2)) ε := by
    simpa [neg_div] using ((hasDerivAt_const ε (1 : ℂ)).sub (hasDerivAt_id ε)).div_const (2 : ℂ)
  have hrhs_raw := (hlin1.mul hP_deriv).add (hlin2.mul hD_deriv)
  have h1M : cpowMatrix 1 M ⊙ A = A := by ext; simp [cpowMatrix_apply]
  have hval :
      (1 / 2 : ℂ) * (cpowMatrix ε M ⊙ A).permanent + ((1 + ε) / 2) *
        (∑ σ : Equiv.Perm (Fin n), (k σ : ℂ) * ε ^ (k σ - 1) * diagProd σ A) +
      (-(1 / 2 : ℂ) * (cpowMatrix (-ε) M ⊙ A).det + ((1 - ε) / 2) *
        (∑ σ : Equiv.Perm (Fin n),
          (-1 : ℂ) ^ σ.invLength * (-((k σ : ℂ) * (-ε) ^ (k σ - 1))) * diagProd σ A)) =
      (∑ σ : Equiv.Perm (Fin n), (σ.invLength : ℂ) * ε ^ (σ.invLength - 1) * diagProd σ A) -
        ε * (∑ σ : Equiv.Perm (Fin n), ε ^ σ.invLength * (booleanGap σ M : ℂ) * diagProd σ A) +
        ε * ((1 / 2 : ℂ) * (A.qPermanent ε - (cpowMatrix (-1) M ⊙ A).qPermanent (-ε))) := by
    rcases hε with rfl | rfl
    · have hS : (∑ σ : Equiv.Perm (Fin n),
          (-1 : ℂ) ^ σ.invLength * (-((k σ : ℂ) * (-(-1 : ℂ)) ^ (k σ - 1))) * diagProd σ A) =
          (∑ σ : Equiv.Perm (Fin n),
            (σ.invLength : ℂ) * (-1 : ℂ) ^ (σ.invLength - 1) * diagProd σ A) -
          (-1 : ℂ) * (∑ σ : Equiv.Perm (Fin n),
            (-1 : ℂ) ^ σ.invLength * (booleanGap σ M : ℂ) * diagProd σ A) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [hgap_k σ, neg_neg, _root_.one_zpow, mul_one]
        rcases eq_or_ne σ.invLength 0 with h0 | hpos
        · simp [h0]
        · have hpow : (-1 : ℂ) ^ σ.invLength = -((-1 : ℂ) ^ (σ.invLength - 1)) := by
            conv_lhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos), pow_succ]
            ring
          rw [hpow]; ring
      have hne : -(-1 : ℂ) = 1 := by ring
      rw [hS, hne, h1M, ← Matrix.qPermanent_one_eq_permanent, ← Matrix.qPermanent_neg_one_eq_det]
      simp only [show (1 + (-1 : ℂ)) / 2 = 0 by ring, show (1 - (-1 : ℂ)) / 2 = 1 by ring,
        zero_mul, one_mul, add_zero]; ring
    · have hS : (∑ σ : Equiv.Perm (Fin n), (k σ : ℂ) * (1 : ℂ) ^ (k σ - 1) * diagProd σ A) =
          (∑ σ : Equiv.Perm (Fin n),
            (σ.invLength : ℂ) * (1 : ℂ) ^ (σ.invLength - 1) * diagProd σ A) -
          (1 : ℂ) * (∑ σ : Equiv.Perm (Fin n),
            (1 : ℂ) ^ σ.invLength * (booleanGap σ M : ℂ) * diagProd σ A) := by
        rw [one_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [hgap_k σ, _root_.one_zpow, one_pow, one_pow]; ring
      rw [hS, h1M, ← Matrix.qPermanent_one_eq_permanent, ← Matrix.qPermanent_neg_one_eq_det]
      simp only [show (1 + (1 : ℂ)) / 2 = 1 by ring, show (1 - (1 : ℂ)) / 2 = 0 by ring,
        zero_mul, one_mul, add_zero]; ring
  have hrhs_deriv := hval ▸ hrhs_raw
  have hlhs_deriv : HasDerivAt (fun q : ℂ ↦ A.qPermanent q)
      (∑ σ : Equiv.Perm (Fin n), (σ.invLength : ℂ) * ε ^ (σ.invLength - 1) * diagProd σ A) ε := by
    rw [show (fun q : ℂ ↦ A.qPermanent q) =
        fun q : ℂ ↦ ∑ σ : Equiv.Perm (Fin n), q ^ σ.invLength * diagProd σ A from
      funext fun q ↦ by simp [Matrix.qPermanent_def, diagProd_def]]
    exact HasDerivAt.fun_sum fun σ _ ↦ (hasDerivAt_pow σ.invLength ε).mul_const (diagProd σ A)
  have heq_ev : (fun q : ℂ ↦ A.qPermanent q) =ᶠ[nhds ε]
      fun q : ℂ ↦ ((1 + q) / 2) * (cpowMatrix q M ⊙ A).permanent +
        ((1 - q) / 2) * (cpowMatrix (-q) M ⊙ A).det :=
    Filter.mem_of_superset hnhds fun q hq ↦
      mixedConverterProp_iff.mp (mem_mixedExponentsFixed_iff.mp
        (mixedExponentsUniversal_subset_mixedExponentsFixed hq hM)) A
  have huniq := (hlhs_deriv.congr_of_eventuallyEq heq_ev.symm).unique hrhs_deriv
  refine ⟨hrhs_deriv, mul_left_cancel₀ hε0 ?_⟩
  linear_combination huniq

/-- Proposition 6.3 (determinant invariant): `det((-1)^M) = n! - 2 * ∑ σ, δ_σ(M)`. -/
theorem det_cpowMatrix_neg_one_of_mem_mixed {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ mixedExponentsUniversal n) :
    (cpowMatrix (-1) M).det =
      (n.factorial : ℂ) - 2 * ∑ σ : Equiv.Perm (Fin n), (booleanGap σ M : ℂ) := by
  have h := deriv_unified hM 1 (allOnesMatrix n ℂ)
  have hhad : cpowMatrix (-1) M ⊙ allOnesMatrix n ℂ = cpowMatrix (-1) M := by ext; simp
  have hperm : (allOnesMatrix n ℂ).qPermanent 1 = (n.factorial : ℂ) := by
    rw [Matrix.qPermanent_def]; simp [Fintype.card_perm]
  simp only [diagProd_def, allOnesMatrix_apply, Finset.prod_const_one, one_pow, one_mul, mul_one,
    hhad, hperm, Matrix.qPermanent_neg_one_eq_det] at h
  linear_combination 2 * h

/-- Proposition 6.3 (permanent invariant, `n ≥ 2`): `per((-1)^M) = -2 * ∑ σ, (-1)^ℓ(σ) δ_σ(M)`. -/
theorem permanent_cpowMatrix_neg_one_of_mem_mixed {n : ℕ} (hn : 2 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ mixedExponentsUniversal n) :
    (cpowMatrix (-1) M).permanent =
      -2 * ∑ σ : Equiv.Perm (Fin n), (-1 : ℂ) ^ σ.invLength * (booleanGap σ M : ℂ) := by
  have h := deriv_unified hM (-1) (allOnesMatrix n ℂ)
  have hhad : cpowMatrix (-1) M ⊙ allOnesMatrix n ℂ = cpowMatrix (-1) M := by ext; simp
  have hdet0 : (allOnesMatrix n ℂ).qPermanent (-1) = 0 := by
    rw [Matrix.qPermanent_neg_one_eq_det]
    exact Matrix.det_zero_of_row_eq (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ by
      simp [Fin.ext_iff]) (by ext; simp)
  have hneg : -(-1 : ℂ) = 1 := by ring
  simp only [diagProd_def, allOnesMatrix_apply, Finset.prod_const_one, mul_one, hhad, hdet0,
    hneg, Matrix.qPermanent_one_eq_permanent, zero_sub] at h
  linear_combination 2 * h

/-! #### Table 2: Determinant and permanent spectra of $(-1)^M$ for $n = 2, 3, 4$ -/

private def appendix2Equiv : Fin 2 ≃ Equiv.Perm (Fin 2) where
  toFun | 0 => 1 | 1 => Equiv.swap 0 1
  invFun σ := if σ 0 = 0 then 0 else 1
  left_inv i := by fin_cases i <;> decide
  right_inv σ := by rcases perm_fin_two_cases σ with rfl | rfl <;> decide

private lemma det_perm_range_of_appendix {n m p : ℕ} (hn : 2 ≤ n) (e : Fin p ≃ Equiv.Perm (Fin n))
    (B : Fin m → Matrix (Fin n) (Fin n) ℤ)
    (himg : mixedTargetSet n = Finset.univ.image (fun k σ ↦ σTrace σ (B k)))
    (hmem : ∀ k, (fun σ ↦ σTrace σ (B k)) ∈ mixedTargetSet n) (Sd Sp : Finset ℤ)
    (hSd : Sd = Finset.univ.image fun k ↦
      (n.factorial : ℤ) - 2 * ∑ r : Fin p, (((e r).invLength : ℤ) - σTrace (e r) (B k)))
    (hSp : Sp = Finset.univ.image fun k ↦ -2 * ∑ r : Fin p,
      (-1 : ℤ) ^ (e r).invLength * (((e r).invLength : ℤ) - σTrace (e r) (B k))) :
    { z : ℂ | ∃ M ∈ mixedExponentsUniversal n, (cpowMatrix (-1) M).det = z } =
      (Int.cast : ℤ → ℂ) '' (Sd : Set ℤ) ∧
    { z : ℂ | ∃ M ∈ mixedExponentsUniversal n, (cpowMatrix (-1) M).permanent = z } =
      (Int.cast : ℤ → ℂ) '' (Sp : Set ℤ) := by
  have hlift : ∀ {M : Matrix (Fin n) (Fin n) ℝ}, M ∈ mixedExponentsUniversal n →
      ∃ k : Fin m, ∀ σ, σTrace σ M = ((σTrace σ (B k) : ℤ) : ℝ) := fun hM ↦ by
    obtain ⟨b, hb_mem, hb_eq⟩ := exists_mem_mixedTargetSet_of_mem_universal hM
    rw [himg, Finset.mem_image] at hb_mem
    obtain ⟨k, -, hk⟩ := hb_mem; exact ⟨k, fun σ ↦ by rw [hb_eq σ, ← congrFun hk σ]⟩
  have heval : ∀ {M : Matrix (Fin n) (Fin n) ℝ} (k : Fin m), M ∈ mixedExponentsUniversal n →
      (∀ σ, σTrace σ M = ((σTrace σ (B k) : ℤ) : ℝ)) →
      (cpowMatrix (-1) M).det = (((n.factorial : ℤ) - 2 * ∑ r : Fin p,
          (((e r).invLength : ℤ) - σTrace (e r) (B k)) : ℤ) : ℂ) ∧
      (cpowMatrix (-1) M).permanent = ((-2 * ∑ r : Fin p, (-1 : ℤ) ^ (e r).invLength *
          (((e r).invLength : ℤ) - σTrace (e r) (B k)) : ℤ) : ℂ) := fun {M} k hM hk ↦ by
    have hgap : ∀ σ, (booleanGap σ M : ℂ) = (((σ.invLength : ℤ) - σTrace σ (B k) : ℤ) : ℂ) :=
      fun σ ↦ by rw [booleanGap_def, hk σ]; push_cast; ring
    refine ⟨?_, ?_⟩
    · rw [det_cpowMatrix_neg_one_of_mem_mixed hM, ← Equiv.sum_comp e]
      simp only [hgap, Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat, Int.cast_sum]
    · rw [permanent_cpowMatrix_neg_one_of_mem_mixed hn hM, ← Equiv.sum_comp e]
      simp only [hgap, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_sum, Int.cast_pow,
        Int.cast_one]
  constructor <;> (ext z; simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, hSd, hSp,
      Finset.mem_image, Finset.mem_univ, true_and]; constructor)
  · rintro ⟨M, hM, rfl⟩; obtain ⟨k, hk⟩ := hlift hM; exact ⟨_, ⟨k, rfl⟩, (heval k hM hk).1.symm⟩
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    have hM := mem_mixedExponentsUniversal_of_int (B k) (mem_mixedTargetSet_iff.mp (hmem k)).1
    exact ⟨_, hM, (heval k hM fun σ ↦ σTrace_map_intCast σ _).1⟩
  · rintro ⟨M, hM, rfl⟩; obtain ⟨k, hk⟩ := hlift hM; exact ⟨_, ⟨k, rfl⟩, (heval k hM hk).2.symm⟩
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    have hM := mem_mixedExponentsUniversal_of_int (B k) (mem_mixedTargetSet_iff.mp (hmem k)).1
    exact ⟨_, hM, (heval k hM fun σ ↦ σTrace_map_intCast σ _).2⟩

private lemma table2_fin2 :
    { z : ℂ | ∃ M ∈ mixedExponentsUniversal 2, (cpowMatrix (-1) M).det = z } = {-2, 0, 2} ∧
    { z : ℂ | ∃ M ∈ mixedExponentsUniversal 2, (cpowMatrix (-1) M).permanent = z } =
      {-2, 0, 2} := by
  simpa [Set.image_insert_eq] using det_perm_range_of_appendix (by omega) appendix2Equiv
    appendix2BaseMat mixedTargetSet_two_eq_image appendix2Targets_mem
    ({-2, 0, 2} : Finset ℤ) ({-2, 0, 2} : Finset ℤ)
    (by simp only [appendix2Equiv, Equiv.coe_fn_mk, σTrace_def, invLength_eq_card]; decide)
    (by simp only [appendix2Equiv, Equiv.coe_fn_mk, σTrace_def, invLength_eq_card]; decide)

private lemma table2_fin3 :
    { z : ℂ | ∃ M ∈ mixedExponentsUniversal 3, (cpowMatrix (-1) M).det = z } = {-4, 0, 4} ∧
    { z : ℂ | ∃ M ∈ mixedExponentsUniversal 3, (cpowMatrix (-1) M).permanent = z } = {2} := by
  simpa [Set.image_insert_eq] using det_perm_range_of_appendix (by omega) appendix3Equiv
    appendix3BaseMat mixedTargetSet_three_eq_image appendix3Targets_mem
    ({-4, 0, 4} : Finset ℤ) ({2} : Finset ℤ)
    (by simp only [appendix3Equiv, Equiv.coe_fn_mk, σTrace_def, invLength_eq_card]; decide)
    (by simp only [appendix3Equiv, Equiv.coe_fn_mk, σTrace_def, invLength_eq_card]; decide)

private lemma table2_fin4 :
    { z : ℂ | ∃ M ∈ mixedExponentsUniversal 4, (cpowMatrix (-1) M).det = z } = {0} ∧
    { z : ℂ | ∃ M ∈ mixedExponentsUniversal 4, (cpowMatrix (-1) M).permanent = z } = {0} := by
  simpa using det_perm_range_of_appendix (by omega) appendix4Equiv appendix4BaseMat
    mixedTargetSet_four_eq_image appendix4Targets_mem ({0} : Finset ℤ) ({0} : Finset ℤ)
    (by simp only [appendix4Equiv, Equiv.coe_fn_mk, σTrace_def, invLength_eq_card]; decide)
    (by simp only [appendix4Equiv, Equiv.coe_fn_mk, σTrace_def, invLength_eq_card]; decide)

/-- Table 2 ($n = 2$): exact determinant spectrum of $(-1)^M$ over $\mathcal{M}_2$. -/
theorem det_cpowMatrix_neg_one_range_two :
    { z : ℂ | ∃ M ∈ mixedExponentsUniversal 2, (cpowMatrix (-1) M).det = z } = {-2, 0, 2} :=
  table2_fin2.1

/-- Table 2 ($n = 2$): exact permanent spectrum of $(-1)^M$ over $\mathcal{M}_2$. -/
theorem permanent_cpowMatrix_neg_one_range_two :
    { z : ℂ | ∃ M ∈ mixedExponentsUniversal 2, (cpowMatrix (-1) M).permanent = z } =
      {-2, 0, 2} := table2_fin2.2

/-- Table 2 ($n = 3$): exact determinant spectrum of $(-1)^M$ over $\mathcal{M}_3$. -/
theorem det_cpowMatrix_neg_one_range_three :
    { z : ℂ | ∃ M ∈ mixedExponentsUniversal 3, (cpowMatrix (-1) M).det = z } = {-4, 0, 4} :=
  table2_fin3.1

/-- Table 2 ($n = 3$): for every $M \in \mathcal{M}_3$, `per((-1)^M) = 2`. -/
theorem permanent_cpowMatrix_neg_one_range_three :
    { z : ℂ | ∃ M ∈ mixedExponentsUniversal 3, (cpowMatrix (-1) M).permanent = z } = {2} :=
  table2_fin3.2

/-- Table 2 ($n = 4$): for every $M \in \mathcal{M}_4$, `det((-1)^M) = 0`. -/
theorem det_cpowMatrix_neg_one_range_four :
    { z : ℂ | ∃ M ∈ mixedExponentsUniversal 4, (cpowMatrix (-1) M).det = z } = {0} :=
  table2_fin4.1

/-- Table 2 ($n = 4$): for every $M \in \mathcal{M}_4$, `per((-1)^M) = 0`. -/
theorem permanent_cpowMatrix_neg_one_range_four :
    { z : ℂ | ∃ M ∈ mixedExponentsUniversal 4, (cpowMatrix (-1) M).permanent = z } = {0} :=
  table2_fin4.2

/-! #### Erratum 4b: $\mathrm{Tr}((-1)^M)$ is not invariant along $\mathcal{R}_n$-cosets -/

private lemma mixed_add_preserver_mem {n : ℕ} {M R : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ mixedExponentsUniversal n) (hR : R ∈ preserverSubmodule n) :
    M + R ∈ mixedExponentsUniversal n := by
  rw [mem_mixedExponentsUniversal_iff_σTrace] at hM ⊢
  intro σ; rw [σTrace_add, (mem_preserverSubmodule_iff.mp hR) σ, add_zero]; exact hM σ

/-- Erratum 4b ($n = 2$): shifting `mixedMat2` by `R₂ = !![1, 1; -1, -1] ∈ preserverSubmodule 2`
yields `M₂ + R₂ ∈ mixedExponentsUniversal 2` with `Tr((-1)^(M₂ + R₂)) = -2 ∉ {0, 2}`. -/
theorem erratum_trace_signMatrix_fin_two :
    let M₂ : Matrix (Fin 2) (Fin 2) ℝ := mixedMat2.map (Int.cast : ℤ → ℝ)
    let R₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, -1]
    R₂ ∈ preserverSubmodule 2 ∧ M₂ + R₂ ∈ mixedExponentsUniversal 2 ∧
      (cpowMatrix (-1) (M₂ + R₂)).trace = -2 ∧ (-2 : ℂ) ∉ ({0, 2} : Set ℂ) := by
  dsimp only
  have hR₂ : (!![1, 1; -1, -1] : Matrix (Fin 2) (Fin 2) ℝ) ∈ preserverSubmodule 2 :=
    mem_preserverSubmodule_iff_exists_add.mpr
      ⟨![1, -1], ![0, 0], fun i j ↦ by fin_cases i <;> fin_cases j <;> simp,
        by simp [Fin.sum_univ_two]⟩
  refine ⟨hR₂, mixed_add_preserver_mem mixedMat2_mem_mixedExponentsUniversal hR₂, ?_, by norm_num⟩
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, cpowMatrix_apply,
    Matrix.add_apply, Matrix.map_apply, mixedMat2_def]
  norm_num [Complex.cpow_neg_one]

/-- Erratum 4b ($n = 3$): shifting `mixedMat3` by `(1 / 3) • basisMatR 3 0 ∈ preserverSubmodule 3`
yields `M₃ + R₃ ∈ mixedExponentsUniversal 3` with `Tr((-1)^(M₃ + R₃)) = 2 ∉ {-1, 1, 3}`. -/
theorem erratum_trace_signMatrix_fin_three :
    let M₃ : Matrix (Fin 3) (Fin 3) ℝ := mixedMat3.map (Int.cast : ℤ → ℝ)
    let R₃ : Matrix (Fin 3) (Fin 3) ℝ := (1 / 3 : ℝ) • basisMatR 3 0
    R₃ ∈ preserverSubmodule 3 ∧ M₃ + R₃ ∈ mixedExponentsUniversal 3 ∧
      (cpowMatrix (-1) (M₃ + R₃)).trace = 2 ∧ (2 : ℂ) ∉ ({-1, 1, 3} : Set ℂ) := by
  dsimp only
  have hR₃ : ((1 / 3 : ℝ) • basisMatR 3 0) ∈ preserverSubmodule 3 :=
    Submodule.smul_mem _ _ (basisMatR_mem_preserverSubmodule 3 0)
  refine ⟨hR₃, mixed_add_preserver_mem mixedMat3_mem_mixedExponentsUniversal hR₃, ?_, by norm_num⟩
  have hcpow : ∀ r : ℝ, (-1 : ℂ) ^ (r : ℂ) = Complex.exp (((r * Real.pi : ℝ) : ℂ) * Complex.I) :=
    fun r ↦ by
      rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log, norm_neg, norm_one,
        Real.log_one, Complex.arg_neg_one]; congr 1; push_cast; ring
  have hd : (mixedMat3.map (Int.cast : ℤ → ℝ) + (1 / 3 : ℝ) • basisMatR 3 0) 0 0 = 1 / 3 ∧
      (mixedMat3.map (Int.cast : ℤ → ℝ) + (1 / 3 : ℝ) • basisMatR 3 0) 1 1 = 0 ∧
      (mixedMat3.map (Int.cast : ℤ → ℝ) + (1 / 3 : ℝ) • basisMatR 3 0) 2 2 = -(1 / 3) := by
    simp [mixedMat3_def, basisMatR_apply, (by decide : (1 : Fin 3) ≠ 0),
      (by decide : (2 : Fin 3) ≠ 0)]
  rw [Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, cpowMatrix_apply, hd.1, hd.2.1, hd.2.2, hcpow,
    Complex.ofReal_zero, Complex.cpow_zero, Complex.exp_mul_I]
  rw [show (1 / 3 : ℝ) * Real.pi = Real.pi / 3 by ring,
    show -(1 / 3 : ℝ) * Real.pi = -(Real.pi / 3) by ring,
    Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three]; push_cast; ring

end InvariantsAndTableTwo

/-! ### 7. Zero locus characterization (Corollary 6.4) and Example 6.5 -/

section ZeroLocus

/-- Matrix obtained from `S` by scaling row `i₀` by scalar `c`. -/
def scaleRowMatrix {n : ℕ} (i₀ : Fin n) (c : ℂ) (S : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if i = i₀ then c * S i j else S i j

theorem scaleRowMatrix_def {n : ℕ} (i₀ : Fin n) (c : ℂ) (S : Matrix (Fin n) (Fin n) ℂ) :
    scaleRowMatrix i₀ c S = Matrix.of fun i j ↦ if i = i₀ then c * S i j else S i j := by rfl

@[simp]
theorem scaleRowMatrix_apply {n : ℕ} (i₀ : Fin n) (c : ℂ) (S : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) :
    scaleRowMatrix i₀ c S i j = if i = i₀ then c * S i j else S i j := by rfl

/-- Scaling row `i₀` of `S` by `c` scales `(S ⊙ B).det` by `c`. -/
theorem det_scaleRowMatrix_hadamard {n : ℕ} (i₀ : Fin n) (c : ℂ)
    (S B : Matrix (Fin n) (Fin n) ℂ) :
    (scaleRowMatrix i₀ c S ⊙ B).det = c * (S ⊙ B).det := by
  rw [← Matrix.qPermanent_neg_one_eq_det, ← Matrix.qPermanent_neg_one_eq_det,
    Matrix.qPermanent_def, Matrix.qPermanent_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hprod : (∏ i : Fin n, (scaleRowMatrix i₀ c S ⊙ B) i (σ i)) =
      c * ∏ i : Fin n, (S ⊙ B) i (σ i) := by
    have hL := (Finset.mul_prod_erase Finset.univ
      (fun i ↦ (scaleRowMatrix i₀ c S ⊙ B) i (σ i)) (Finset.mem_univ i₀)).symm
    have hR := (Finset.mul_prod_erase Finset.univ
      (fun i ↦ (S ⊙ B) i (σ i)) (Finset.mem_univ i₀)).symm
    have hrest : (∏ i ∈ Finset.univ.erase i₀, (scaleRowMatrix i₀ c S ⊙ B) i (σ i)) =
        ∏ i ∈ Finset.univ.erase i₀, (S ⊙ B) i (σ i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        simp [Matrix.hadamard_apply, scaleRowMatrix_apply, (Finset.mem_erase.mp hi).1]
    rw [hL, hR, hrest]
    simp [Matrix.hadamard_apply, scaleRowMatrix_apply, mul_assoc]
  rw [hprod]; ring

/-- Whenever every `σTrace σ M` is an integer, `(-q)^M ⊙ A` and `(-1)^M ⊙ (q^M ⊙ A)` have the
same determinant for all `q ≠ 0` (even when `M` has non-integer entries from
`preserverSubmodule`). -/
theorem det_cpowMatrix_neg_hadamard_eq {n : ℕ} {q : ℂ} (hq : q ≠ 0)
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hint : ∀ σ : Equiv.Perm (Fin n), σTrace σ M ∈ Set.range (Int.cast : ℤ → ℝ))
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (cpowMatrix (-q) M ⊙ A).det = (cpowMatrix (-1) M ⊙ (cpowMatrix q M ⊙ A)).det := by
  rw [det_cpowMatrix_hadamard (neg_ne_zero.mpr hq),
    det_cpowMatrix_hadamard (by norm_num : (-1 : ℂ) ≠ 0)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  obtain ⟨k, hk⟩ := hint σ
  rw [diagProd_hadamard, diagProd_cpowMatrix hq σ M, ← hk, neg_mul_cpow_int q k,
    show ((k : ℝ) : ℂ) = (k : ℂ) by norm_cast, Complex.cpow_intCast, Complex.cpow_intCast]
  ring

/-- Corollary 6.4 (`cor:zero_locus`): for `q ∈ ℂ \ {-1, 0, 1}`, `M ∈ mixedExponentsUniversal n`,
and any row index `i₀ : Fin n`, let `W_q` scale row `i₀` of `(-1)^M` by `(q - 1) / (q + 1)`.
Then `A ∈ qPermanentZeroLocus n q` iff `(q^M ⊙ A).permanent = (W_q ⊙ (q^M ⊙ A)).det`. -/
theorem mem_qPermanentZeroLocus_iff_polya {n : ℕ} (i₀ : Fin n) {q : ℂ}
    (hq : q ∉ ({-1, 0, 1} : Set ℂ)) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ mixedExponentsUniversal n) (A : Matrix (Fin n) (Fin n) ℂ) :
    let W_q := scaleRowMatrix i₀ ((q - 1) / (q + 1)) (cpowMatrix (-1) M)
    A ∈ qPermanentZeroLocus n q ↔
      (cpowMatrix q M ⊙ A).permanent = (W_q ⊙ (cpowMatrix q M ⊙ A)).det := by
  dsimp only
  have hqm1 : q ≠ -1 := fun h ↦ hq (Or.inl h)
  have hq0 : q ≠ 0 := fun h ↦ hq (Or.inr (Or.inl h))
  have hq1_add : q + 1 ≠ 0 := fun h ↦ hqm1 (eq_neg_of_add_eq_zero_left h)
  have hint : ∀ σ : Equiv.Perm (Fin n), σTrace σ M ∈ Set.range (Int.cast : ℤ → ℝ) := fun σ ↦
    (mem_mixedExponentsUniversal_iff_σTrace.mp hM σ).elim
      (fun h ↦ ⟨(σ.invLength : ℤ), by simp [h]⟩)
      (fun h ↦ ⟨(σ.invLength : ℤ) - 1, by rw [h]; push_cast; ring⟩)
  have hmix : A.qPermanent q = ((1 + q) / 2) * (cpowMatrix q M ⊙ A).permanent +
      ((1 - q) / 2) * (cpowMatrix (-1) M ⊙ (cpowMatrix q M ⊙ A)).det := by
    rw [← det_cpowMatrix_neg_hadamard_eq hq0 hint A]
    exact mixedConverterProp_iff.mp (mem_mixedExponentsFixed_iff.mp
      (mixedExponentsUniversal_subset_mixedExponentsFixed hq0 hM)) A
  rw [mem_qPermanentZeroLocus_iff, hmix, det_scaleRowMatrix_hadamard]
  constructor
  · intro h0; rw [div_mul_eq_mul_div, eq_div_iff hq1_add]; linear_combination 2 * h0
  · intro hP; rw [hP]; field_simp [hq1_add]; ring

/-- Explicit dense $4 \times 4$ matrix in the zero locus $\mathcal{V}_q^{(4)}$ from
Example 6.5 (L976–989). -/
noncomputable def exampleZeroLocusMat (q : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let w : ℂ := q ^ 2 * (1 - q ^ 4 - q ^ 5) / (1 - q - q ^ 2)
  !![1, -q, -q, -q; 1, 1, -q, -q; 1, 1, 1, -q; 1, 1, 1, w]

theorem exampleZeroLocusMat_def (q : ℂ) :
    exampleZeroLocusMat q =
      !![1, -q, -q, -q; 1, 1, -q, -q; 1, 1, 1, -q;
        1, 1, 1, q ^ 2 * (1 - q ^ 4 - q ^ 5) / (1 - q - q ^ 2)] := by rfl

private def appendix4Tuple : Fin 24 → Fin 4 × Fin 4 × Fin 4 × Fin 4
  | 0 => (0, 1, 2, 3)  | 1 => (0, 1, 3, 2)  | 2 => (0, 2, 1, 3)  | 3 => (0, 2, 3, 1)
  | 4 => (0, 3, 1, 2)  | 5 => (0, 3, 2, 1)  | 6 => (1, 0, 2, 3)  | 7 => (1, 0, 3, 2)
  | 8 => (1, 2, 0, 3)  | 9 => (1, 2, 3, 0)  | 10 => (1, 3, 0, 2) | 11 => (1, 3, 2, 0)
  | 12 => (2, 0, 1, 3) | 13 => (2, 0, 3, 1) | 14 => (2, 1, 0, 3) | 15 => (2, 1, 3, 0)
  | 16 => (2, 3, 0, 1) | 17 => (2, 3, 1, 0) | 18 => (3, 0, 1, 2) | 19 => (3, 0, 2, 1)
  | 20 => (3, 1, 0, 2) | 21 => (3, 1, 2, 0) | 22 => (3, 2, 0, 1) | _ => (3, 2, 1, 0)

private lemma appendix4Perms_eq_tuple (r : Fin 24) :
    appendix4Perms r 0 = (appendix4Tuple r).1 ∧ appendix4Perms r 1 = (appendix4Tuple r).2.1 ∧
    appendix4Perms r 2 = (appendix4Tuple r).2.2.1 ∧
    appendix4Perms r 3 = (appendix4Tuple r).2.2.2 := by revert r; decide

/-- Example 6.5 (L976–989): for every `q : ℂ` with `1 - q - q ^ 2 ≠ 0`, the explicit dense
$4 \times 4$ matrix `exampleZeroLocusMat q` lies in `qPermanentZeroLocus 4 q`. -/
theorem example_zero_locus_fin_four {q : ℂ} (hq : 1 - q - q ^ 2 ≠ 0) :
    exampleZeroLocusMat q ∈ qPermanentZeroLocus 4 q := by
  rw [mem_qPermanentZeroLocus_iff, Matrix.qPermanent_def, ← Equiv.sum_comp appendix4Equiv]
  have hterm : ∀ r : Fin 24,
      q ^ (appendix4Equiv r).invLength *
        ∏ i : Fin 4, exampleZeroLocusMat q i (appendix4Equiv r i) =
      q ^ a4Len r * (exampleZeroLocusMat q 0 (appendix4Tuple r).1 *
        exampleZeroLocusMat q 1 (appendix4Tuple r).2.1 *
        exampleZeroLocusMat q 2 (appendix4Tuple r).2.2.1 *
        exampleZeroLocusMat q 3 (appendix4Tuple r).2.2.2) := fun r ↦ by
    have ht := appendix4Perms_eq_tuple r
    have hl := appendix4Perms_invLength r
    simp only [appendix4Equiv, Equiv.coe_fn_mk, hl, Fin.prod_univ_four, ht.1, ht.2.1, ht.2.2.1,
      ht.2.2.2, mul_assoc]
  have hu : (Finset.univ : Finset (Fin 24)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23} := by
    decide
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r, hu]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  dsimp only [a4Len, appendix4Tuple, exampleZeroLocusMat, Matrix.of_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp [hq]; ring

end ZeroLocus

end Papers.arxiv_2605_24349
