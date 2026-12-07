module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chakshu Gupta, "Height functions on the $m
   \times n$ Miura-ori flip graph: degree sequence and diameter", arXiv:2606.22614,
   https://arxiv.org/abs/2606.22614. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22614.ConePairFamilies

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Edge Boundary Pair Sub-Family Counts for Degree-5 Vertices

Exact counts for the three edge--edge ($EE$) minimum-pair sub-families producing $k = 3$ strict
local maxima (`admissibleConePairKCount` $3$ $p_1$ $p_2$) and their combined total on $m \times n$
rectangular grids with $m, n \ge 4$:

1. **Same-side edge--edge pairs** (`sum_conePair3_ee_sameSide`):
   $2\binom{m - 2}{3} + 2\binom{n - 2}{3}$.
2. **Perpendicular edge--edge pairs** (`sum_conePair3_ee_perp`):
   $2(m^2 + n^2) + 8mn - 30(m + n) + 68$.
3. **Opposite-side edge--edge pairs** (`sum_conePair3_ee_opp`):
   $2(m^2 + n^2) + 4mn - 26(m + n) + 80$.
4. **Combined edge--edge count** (`sum_conePair3_ee`):
   $\frac{1}{3}\bigl(m^3 + n^3 + 3(m^2 + n^2) + 36mn - 142(m + n) + 396\bigr)$.

## Main declarations

- `Papers.«arxiv-2606.22614».sum_conePair3_ee_sameSide`
- `Papers.«arxiv-2606.22614».sum_conePair3_ee_perp`
- `Papers.«arxiv-2606.22614».sum_conePair3_ee_opp`
- `Papers.«arxiv-2606.22614».sum_conePair3_ee`

## Source correspondence

- `main.tex` (`arXiv:2606.22614v2`, Section 3,
  Theorem 3.12): the three edge--edge sub-cases of the $k = 3$ cone-pair sum.
-/

public section

namespace Papers.arxiv_2606_22614

open Combinatorics.Grid

section SameSide

private lemma strictLocalMaxSet_top_top_k3 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {c₁ c₂ s : ℕ} (hc1 : 1 ≤ c₁) (hc12 : c₁ < c₂) (hc2n : c₂ + 1 < n)
    (hs1 : 1 ≤ s) (hsD : s < c₂ - c₁) :
    strictLocalMaxSet (conePairRaw ((⟨0, by omega⟩, ⟨c₁, by omega⟩) : Fin m × Fin n)
        (⟨0, by omega⟩, ⟨c₂, by omega⟩) (2 * (s : ℤ) - ((c₂ - c₁ : ℕ) : ℤ))) =
      {(⟨m - 1, by omega⟩, ⟨0, by omega⟩),
       (⟨m - 1, by omega⟩, ⟨c₁ + s, by omega⟩),
       (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)} := by
  let p₁ : Fin m × Fin n := (⟨0, by omega⟩, ⟨c₁, by omega⟩)
  let p₂ : Fin m × Fin n := (⟨0, by omega⟩, ⟨c₂, by omega⟩)
  let g : ℕ → ℤ := fun j ↦
    if j ≤ c₁ then (c₁ : ℤ) - j
    else if j ≤ c₂ then min ((j : ℤ) - c₁) (2 * s + c₁ - j)
    else 2 * s + c₁ - 2 * c₂ + j
  have hcast : ((c₂ - c₁ : ℕ) : ℤ) = c₂ - c₁ := by omega
  ext v
  rw [mem_strictLocalMaxSet_iff, isStrictLocalMax_add_sep (fun i ↦ (i : ℤ)) g fun w ↦ by
    simp only [conePairRaw_apply, rectGridDist_def, hcast]
    dsimp only [p₁, p₂, g]
    rcases le_or_gt w.2.1 c₁ with hw1 | hw1 <;> rcases le_or_gt w.2.1 c₂ with hw2 | hw2 <;>
      split_ifs <;> omega]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
  have := v.1.isLt; have := v.2.isLt
  constructor
  · rintro ⟨h1, h2⟩; dsimp only [g] at h2; split_ifs at h2 <;> omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> refine ⟨by omega, ?_⟩ <;> dsimp only [g] <;>
      split_ifs <;> omega

private lemma admissibleConePairKCount_3_top_top {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {c₁ c₂ : ℕ} (hc1 : 1 ≤ c₁) (hc12 : c₁ < c₂) (hc2n : c₂ + 1 < n) :
    admissibleConePairKCount 3 ((⟨0, by omega⟩, ⟨c₁, by omega⟩) : Fin m × Fin n)
      (⟨0, by omega⟩, ⟨c₂, by omega⟩) = c₂ - c₁ - 1 := by
  let p₁ : Fin m × Fin n := (⟨0, by omega⟩, ⟨c₁, by omega⟩)
  let p₂ : Fin m × Fin n := (⟨0, by omega⟩, ⟨c₂, by omega⟩)
  have hd : rectGridDist p₁ p₂ = c₂ - c₁ := by rw [rectGridDist_def]; dsimp only [p₁, p₂]; omega
  rw [admissibleConePairKCount_eq_Ico, hd, Finset.filter_eq_self.mpr fun s hs ↦ by
    rw [Finset.mem_Ico] at hs
    rw [strictLocalMaxSet_top_top_k3 hm hn hc1 hc12 hc2n hs.1 hs.2,
      Finset.card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]; omega),
      Finset.card_pair (by simp [Prod.ext_iff, Fin.ext_iff]; omega)], Nat.card_Ico]

private lemma sum_Ico_choose_three (a : ℕ) :
    ∑ x ∈ Finset.range a, ∑ y ∈ Finset.Ico (x + 1) a, (y - x - 1) = Nat.choose a 3 := by
  have h2 : ∀ k : ℕ, ∑ x ∈ Finset.range k, (k - x - 1) = Nat.choose k 2 := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [Finset.sum_range_succ', Nat.sub_zero, Nat.add_sub_cancel, Nat.choose_succ_succ, add_comm]
      have hcong : ∑ x ∈ Finset.range k, (k + 1 - (x + 1) - 1) =
          ∑ x ∈ Finset.range k, (k - x - 1) :=
        Finset.sum_congr rfl fun x _ ↦ by omega
      rw [hcong, ih, Nat.choose_one_right]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, add_zero]
    have hsplit : ∀ x ∈ Finset.range a,
        ∑ y ∈ Finset.Ico (x + 1) (a + 1), (y - x - 1) =
          (∑ y ∈ Finset.Ico (x + 1) a, (y - x - 1)) + (a - x - 1) := fun x hx ↦ by
      rw [Finset.mem_range] at hx; exact Finset.sum_Ico_succ_top (by omega) _
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ih, h2 a,
      Nat.choose_succ_succ, add_comm]

private lemma sum_top_top_k3 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (∑ p ∈ (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
        IsGridLexLT p.1 p.2 ∧ p.1 ∈ topOpenEdge m n ∧ p.2 ∈ topOpenEdge m n),
      admissibleConePairKCount 3 p.1 p.2) = Nat.choose (n - 2) 3 := by
  let S := (Finset.range (n - 2) ×ˢ Finset.range (n - 2)).filter fun q : ℕ × ℕ ↦ q.1 < q.2
  have hbij : (∑ p ∈ (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
        IsGridLexLT p.1 p.2 ∧ p.1 ∈ topOpenEdge m n ∧ p.2 ∈ topOpenEdge m n),
      admissibleConePairKCount 3 p.1 p.2) = ∑ q ∈ S, (q.2 - q.1 - 1) := by
    refine Finset.sum_bij (fun p _ ↦ (p.1.2.1 - 1, p.2.2.1 - 1))
      (fun p hp ↦ ?_) (fun p hp q hq heq ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_topOpenEdge_iff,
        isGridLexLT_iff, Fin.ext_iff] at hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      dsimp only; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_topOpenEdge_iff] at hp hq
      have h1 : p.1.2.1 - 1 = q.1.2.1 - 1 := congrArg Prod.fst heq
      have h2 : p.2.2.1 - 1 = q.2.2.1 - 1 := congrArg Prod.snd heq
      exact Prod.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
        (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, S] at hq
      refine ⟨((⟨0, by omega⟩, ⟨q.1 + 1, by omega⟩), (⟨0, by omega⟩, ⟨q.2 + 1, by omega⟩)), ?_,
        Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_topOpenEdge_iff,
        isGridLexLT_iff, Fin.ext_iff]; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_topOpenEdge_iff,
        isGridLexLT_iff, Fin.ext_iff] at hp
      have hp1 : p.1 = (⟨0, by omega⟩, ⟨p.1.2.1, by omega⟩) :=
        Prod.ext (Fin.ext hp.2.1.1) (Fin.ext rfl)
      have hp2 : p.2 = (⟨0, by omega⟩, ⟨p.2.2.1, by omega⟩) :=
        Prod.ext (Fin.ext hp.2.2.1) (Fin.ext rfl)
      rw [hp1, hp2, admissibleConePairKCount_3_top_top hm hn hp.2.1.2.1 (by omega) hp.2.2.2.2]
      dsimp only; omega
  rw [hbij, show ∑ q ∈ S, (q.2 - q.1 - 1) =
      ∑ x ∈ Finset.range (n - 2), ∑ y ∈ Finset.Ico (x + 1) (n - 2), (y - x - 1) from by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_filter, show (Finset.range (n - 2)).filter (fun y ↦ x < y) =
      Finset.Ico (x + 1) (n - 2) from by ext y; simp [Finset.mem_Ico]; omega],
    sum_Ico_choose_three]

private lemma sum_sameSide_iso {m n m' n' : ℕ} (σ : Fin m × Fin n ≃ Fin m' × Fin n')
    (hdist : ∀ u v, rectGridDist (σ u) (σ v) = rectGridDist u v)
    (A : Finset (Fin m × Fin n)) (B : Finset (Fin m' × Fin n'))
    (hAB : ∀ v, v ∈ A ↔ σ v ∈ B)
    (hlex : ∀ u ∈ A, ∀ v ∈ A, IsGridLexLT u v ↔ IsGridLexLT (σ u) (σ v)) :
    (∑ p ∈ (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
        IsGridLexLT p.1 p.2 ∧ p.1 ∈ A ∧ p.2 ∈ A), admissibleConePairKCount 3 p.1 p.2) =
      ∑ p ∈ (Finset.univ.filter fun p : (Fin m' × Fin n') × (Fin m' × Fin n') ↦
        IsGridLexLT p.1 p.2 ∧ p.1 ∈ B ∧ p.2 ∈ B), admissibleConePairKCount 3 p.1 p.2 := by
  refine Finset.sum_bij (fun p _ ↦ (σ p.1, σ p.2)) (fun p hp ↦ ?_)
    (fun p _ q _ heq ↦ Prod.ext (σ.injective (congrArg Prod.fst heq))
      (σ.injective (congrArg Prod.snd heq)))
    (fun q hq ↦ ?_) (fun p _ ↦ (admissibleConePairKCount_iso 3 σ hdist p.1 p.2).symm)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨(hlex p.1 hp.2.1 p.2 hp.2.2).mp hp.1, (hAB p.1).mp hp.2.1, (hAB p.2).mp hp.2.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(σ.symm q.1, σ.symm q.2), ?_, by simp⟩
    have h1 : σ.symm q.1 ∈ A := (hAB _).mpr (by simpa using hq.2.1)
    have h2 : σ.symm q.2 ∈ A := (hAB _).mpr (by simpa using hq.2.2)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(hlex _ h1 _ h2).mpr (by simpa using hq.1), h1, h2⟩

/-- Same-side edge--edge count for $k = 3$ maxima ($m, n \ge 4$):
$2\binom{m - 2}{3} + 2\binom{n - 2}{3}$. -/
theorem sum_conePair3_ee_sameSide {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    (∑ p ∈ (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
          IsGridLexLT p.1 p.2 ∧ p.1 ∈ topOpenEdge m n ∧ p.2 ∈ topOpenEdge m n),
        admissibleConePairKCount 3 p.1 p.2) +
      (∑ p ∈ (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
          IsGridLexLT p.1 p.2 ∧ p.1 ∈ bottomOpenEdge m n ∧ p.2 ∈ bottomOpenEdge m n),
        admissibleConePairKCount 3 p.1 p.2) +
      (∑ p ∈ (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
          IsGridLexLT p.1 p.2 ∧ p.1 ∈ leftOpenEdge m n ∧ p.2 ∈ leftOpenEdge m n),
        admissibleConePairKCount 3 p.1 p.2) +
      (∑ p ∈ (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
          IsGridLexLT p.1 p.2 ∧ p.1 ∈ rightOpenEdge m n ∧ p.2 ∈ rightOpenEdge m n),
        admissibleConePairKCount 3 p.1 p.2) =
      2 * Nat.choose (m - 2) 3 + 2 * Nat.choose (n - 2) 3 := by
  have hm3 : 3 ≤ m := by omega
  have hn3 : 3 ≤ n := by omega
  have hbot : (∑ p ∈ (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
        IsGridLexLT p.1 p.2 ∧ p.1 ∈ bottomOpenEdge m n ∧ p.2 ∈ bottomOpenEdge m n),
      admissibleConePairKCount 3 p.1 p.2) = Nat.choose (n - 2) 3 := by
    rw [sum_sameSide_iso (gridRowRevEquiv m n) rectGridDist_gridRowRevEquiv
      (bottomOpenEdge m n) (topOpenEdge m n)
      (fun v ↦ by
        simp only [mem_bottomOpenEdge_iff, mem_topOpenEdge_iff, gridRowRevEquiv_apply, Fin.val_rev]
        have := v.1.isLt; omega)
      (fun u hu v hv ↦ by
        simp only [mem_bottomOpenEdge_iff] at hu hv
        simp only [isGridLexLT_iff, gridRowRevEquiv_apply, Fin.ext_iff, Fin.val_rev]; omega),
      sum_top_top_k3 hm3 hn3]
  have hleft : (∑ p ∈ (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
        IsGridLexLT p.1 p.2 ∧ p.1 ∈ leftOpenEdge m n ∧ p.2 ∈ leftOpenEdge m n),
      admissibleConePairKCount 3 p.1 p.2) = Nat.choose (m - 2) 3 := by
    rw [sum_sameSide_iso (gridSwapEquiv m n) rectGridDist_gridSwapEquiv
      (leftOpenEdge m n) (topOpenEdge n m)
      (fun _ ↦ by simp [mem_leftOpenEdge_iff, mem_topOpenEdge_iff])
      (fun u hu v hv ↦ by
        simp only [mem_leftOpenEdge_iff] at hu hv
        simp only [isGridLexLT_iff, gridSwapEquiv_apply, Prod.fst_swap, Prod.snd_swap,
          Fin.ext_iff]; omega),
      sum_top_top_k3 hn3 hm3]
  have hright : (∑ p ∈ (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
        IsGridLexLT p.1 p.2 ∧ p.1 ∈ rightOpenEdge m n ∧ p.2 ∈ rightOpenEdge m n),
      admissibleConePairKCount 3 p.1 p.2) = Nat.choose (m - 2) 3 := by
    rw [sum_sameSide_iso (gridSwapEquiv m n) rectGridDist_gridSwapEquiv
      (rightOpenEdge m n) (bottomOpenEdge n m)
      (fun _ ↦ by simp [mem_rightOpenEdge_iff, mem_bottomOpenEdge_iff])
      (fun u hu v hv ↦ by
        simp only [mem_rightOpenEdge_iff] at hu hv
        simp only [isGridLexLT_iff, gridSwapEquiv_apply, Prod.fst_swap, Prod.snd_swap,
          Fin.ext_iff]; omega),
      sum_sameSide_iso (gridRowRevEquiv n m) rectGridDist_gridRowRevEquiv
        (bottomOpenEdge n m) (topOpenEdge n m)
        (fun v ↦ by
          simp only [mem_bottomOpenEdge_iff, mem_topOpenEdge_iff, gridRowRevEquiv_apply,
            Fin.val_rev]
          have := v.1.isLt; omega)
        (fun u hu v hv ↦ by
          simp only [mem_bottomOpenEdge_iff] at hu hv
          simp only [isGridLexLT_iff, gridRowRevEquiv_apply, Fin.ext_iff, Fin.val_rev]; omega),
      sum_top_top_k3 hn3 hm3]
  rw [sum_top_top_k3 hm3 hn3, hbot, hleft, hright]; ring

end SameSide

section PerpendicularSides

private lemma isQualifyingOffRidgeCorner_top_left_iff {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {a b s : ℕ} (ha1 : 1 ≤ a) (han : a + 1 < n) (hb1 : 1 ≤ b) (hbm : b + 1 < m)
    (hs1 : 1 ≤ s) (hsD : s < a + b) (v : Fin m × Fin n) :
    IsQualifyingOffRidgeCorner ((⟨0, by omega⟩, ⟨a, by omega⟩) : Fin m × Fin n)
        (⟨b, by omega⟩, ⟨0, by omega⟩) (2 * (s : ℤ) - ((a + b : ℕ) : ℤ)) v ↔
      v = (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) ∧ s ≠ b := by
  rw [isQualifyingOffRidgeCorner_iff, isCornerCell_four_iff hm hn, onConePairRidge_iff]
  constructor
  · rintro ⟨hv, hnoff, hite⟩
    rw [rectGridDist_def, rectGridDist_def] at hnoff
    dsimp only at hnoff
    rcases hv with rfl | rfl | rfl | rfl
    · split_ifs at hite with hlt
      · exact absurd rfl hite.1
      · exact absurd rfl hite.2
    · split_ifs at hite with hlt
      · exact absurd rfl hite.1
      · rw [rectGridDist_def, rectGridDist_def] at hlt; dsimp only at hlt; omega
    · split_ifs at hite with hlt
      · rw [rectGridDist_def, rectGridDist_def] at hlt; dsimp only at hlt; omega
      · exact absurd rfl hite.2
    · dsimp only at hnoff
      exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, hsne⟩
    refine ⟨Or.inr (Or.inr (Or.inr rfl)),
      by rw [rectGridDist_def, rectGridDist_def]; dsimp; omega, ?_⟩
    split_ifs <;> exact ⟨Fin.ne_of_val_ne (by dsimp; omega), Fin.ne_of_val_ne (by dsimp; omega)⟩

private lemma mem_strictLocalMaxSet_inter_boundary_top_left_iff {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {a b s : ℕ} (ha1 : 1 ≤ a) (han : a + 1 < n) (hb1 : 1 ≤ b) (hbm : b + 1 < m)
    (hs1 : 1 ≤ s) (hsD : s < a + b) (v : Fin m × Fin n) :
    v ∈ strictLocalMaxSet (conePairRaw ((⟨0, by omega⟩, ⟨a, by omega⟩) : Fin m × Fin n)
        (⟨b, by omega⟩, ⟨0, by omega⟩) (2 * (s : ℤ) - ((a + b : ℕ) : ℤ))) ∩
        boundaryCells m n ↔
      (v.1.1 = m - 1 ∧ v.2.1 = n - 1) ∨
        (v.1.1 = 0 ∧ s ≤ a ∧ v.2.1 = a - s) ∨
        (v.2.1 = 0 ∧ a < s ∧ v.1.1 = s - a) ∨
        (v.2.1 = n - 1 ∧ s < b ∧ v.1.1 = s) ∨
        (v.1.1 = m - 1 ∧ b < s ∧ v.2.1 = a + b - s) := by
  let p₁ : Fin m × Fin n := (⟨0, by omega⟩, ⟨a, by omega⟩)
  let p₂ : Fin m × Fin n := (⟨b, by omega⟩, ⟨0, by omega⟩)
  let δ : ℤ := 2 * (s : ℤ) - ((a + b : ℕ) : ℤ)
  have h1 : OnConePairRidge p₁ p₂ δ v ↔
      (v.1.1 ≤ b ∧ v.2.1 ≤ a ∧ v.1.1 + a = s + v.2.1) ∨
      (v.1.1 ≤ b ∧ a < v.2.1 ∧ v.1.1 = s) ∨
      (b < v.1.1 ∧ v.2.1 ≤ a ∧ v.2.1 + s = a + b) ∨
      (b < v.1.1 ∧ a < v.2.1 ∧ s = b) := by
    rw [onConePairRidge_iff, rectGridDist_def, rectGridDist_def]; dsimp only [p₁, p₂, δ]
    by_cases hv1 : v.1.1 ≤ b <;> by_cases hv2 : v.2.1 ≤ a <;> omega
  have h2 : IsDoublyAdmissible p₁ p₂ v ↔
      (v.1.1 < b ∨ v.1.1 = m - 1) ∧ (v.2.1 < a ∨ v.2.1 = n - 1) := by
    rw [isDoublyAdmissible_iff, isAdmissibleRow_iff, isAdmissibleCol_iff]
    dsimp only [p₁, p₂]; omega
  have h3 := isQualifyingOffRidgeCorner_top_left_iff hm hn ha1 han hb1 hbm hs1 hsD v
  change v ∈ strictLocalMaxSet (conePairRaw p₁ p₂ δ) ∩ boundaryCells m n ↔ _
  rw [Finset.mem_inter, mem_strictLocalMaxSet_iff, mem_boundaryCells_iff,
    isStrictLocalMax_conePairRaw_iff (Fin.ne_of_val_ne (by dsimp [p₁, p₂]; omega))
      (Fin.ne_of_val_ne (by dsimp [p₁, p₂]; omega)),
    h1, h2, h3, isBoundaryCell_iff]
  have := v.1.isLt; have := v.2.isLt
  simp only [Prod.ext_iff, Fin.ext_iff]
  constructor
  · rintro ⟨(⟨h1' | h1' | h1' | h1', h2'⟩ | ⟨⟨h3a, h3b⟩, hsne⟩), hbd⟩
    · rcases hbd with h | h | h | h <;> omega
    · rcases hbd with h | h | h | h <;> omega
    · rcases hbd with h | h | h | h <;> omega
    · rcases hbd with h | h | h | h <;> omega
    · exact Or.inl ⟨h3a, h3b⟩
  · rintro (⟨h1', h2'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩)
    · by_cases hsb : s = b
      · exact ⟨Or.inl ⟨Or.inr (Or.inr (Or.inr ⟨by omega, by omega, hsb⟩)),
          Or.inr h1', Or.inr h2'⟩, Or.inr (Or.inl h1')⟩
      · exact ⟨Or.inr ⟨⟨h1', h2'⟩, hsb⟩, Or.inr (Or.inl h1')⟩
    · exact ⟨Or.inl ⟨Or.inl ⟨by omega, by omega, by omega⟩, Or.inl (by omega), Or.inl (by omega)⟩,
        Or.inl h1'⟩
    · exact ⟨Or.inl ⟨Or.inl ⟨by omega, by omega, by omega⟩, Or.inl (by omega), Or.inl (by omega)⟩,
        Or.inr (Or.inr (Or.inl h1'))⟩
    · exact ⟨Or.inl ⟨Or.inr (Or.inl ⟨by omega, by omega, by omega⟩), Or.inl (by omega), Or.inr h1'⟩,
        Or.inr (Or.inr (Or.inr h1'))⟩
    · exact ⟨Or.inl ⟨Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)),
        Or.inr h1', Or.inl (by omega)⟩, Or.inr (Or.inl h1')⟩

private lemma card_inter_boundaryCells_top_left {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {a b s : ℕ} (ha1 : 1 ≤ a) (han : a + 1 < n) (hb1 : 1 ≤ b) (hbm : b + 1 < m)
    (hs1 : 1 ≤ s) (hsD : s < a + b) :
    (strictLocalMaxSet (conePairRaw ((⟨0, by omega⟩, ⟨a, by omega⟩) : Fin m × Fin n)
        (⟨b, by omega⟩, ⟨0, by omega⟩) (2 * (s : ℤ) - ((a + b : ℕ) : ℤ))) ∩
      boundaryCells m n).card = if s = b then 2 else 3 := by
  let p₁ : Fin m × Fin n := (⟨0, by omega⟩, ⟨a, by omega⟩)
  let p₂ : Fin m × Fin n := (⟨b, by omega⟩, ⟨0, by omega⟩)
  let δ : ℤ := 2 * (s : ℤ) - ((a + b : ℕ) : ℤ)
  let v₁ : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)
  let v₂ : Fin m × Fin n := if hsa : s ≤ a then (⟨0, by omega⟩, ⟨a - s, by omega⟩)
    else (⟨s - a, by omega⟩, ⟨0, by omega⟩)
  let v₃ : Fin m × Fin n := if hsb : s < b then (⟨s, by omega⟩, ⟨n - 1, by omega⟩)
    else (⟨m - 1, by omega⟩, ⟨a + b - s, by omega⟩)
  have hmem : ∀ v : Fin m × Fin n,
      v ∈ strictLocalMaxSet (conePairRaw p₁ p₂ δ) ∩ boundaryCells m n ↔
        v = v₁ ∨ v = v₂ ∨ (s ≠ b ∧ v = v₃) := fun v ↦ by
    rw [mem_strictLocalMaxSet_inter_boundary_top_left_iff hm hn ha1 han hb1 hbm hs1 hsD v]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact Or.inl (Prod.ext (Fin.ext h1) (Fin.ext h2))
      · exact Or.inr (Or.inl (Prod.ext (Fin.ext (by simp [v₂, h2, h1]))
          (Fin.ext (by simp [v₂, h2, h3]))))
      · exact Or.inr (Or.inl (Prod.ext (Fin.ext (by simp [v₂, show ¬ s ≤ a by omega, h3]))
          (Fin.ext (by simp [v₂, show ¬ s ≤ a by omega, h1]))))
      · exact Or.inr (Or.inr ⟨by omega, Prod.ext (Fin.ext (by simp [v₃, h2, h3]))
          (Fin.ext (by simp [v₃, h2, h1]))⟩)
      · exact Or.inr (Or.inr ⟨by omega, Prod.ext (Fin.ext (by simp [v₃, show ¬ s < b by omega, h1]))
          (Fin.ext (by simp [v₃, show ¬ s < b by omega, h3]))⟩)
    · rintro (rfl | rfl | ⟨hsne, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · dsimp only [v₂]; split_ifs with hsa
        · exact Or.inr (Or.inl ⟨rfl, hsa, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, rfl⟩))
      · dsimp only [v₃]; split_ifs with hsb
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hsb, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega, rfl⟩)))
  change (strictLocalMaxSet (conePairRaw p₁ p₂ δ) ∩ boundaryCells m n).card = _
  by_cases hsb : s = b
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsb h),
      show strictLocalMaxSet (conePairRaw p₁ p₂ δ) ∩ boundaryCells m n = {v₁, v₂} from by
        ext v; rw [hmem v]; simp [hsb],
      Finset.card_pair (by
        by_cases hsa : s ≤ a <;> simp [v₁, v₂, hsa, Prod.ext_iff, Fin.ext_iff] <;> omega)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsb),
      show strictLocalMaxSet (conePairRaw p₁ p₂ δ) ∩ boundaryCells m n = {v₁, v₂, v₃} from by
        ext v; rw [hmem v]; simp [hsb],
      Finset.card_insert_of_notMem (by
        by_cases hsa : s ≤ a <;> by_cases hlt : s < b <;>
          simp [v₁, v₂, v₃, hsa, hlt, Prod.ext_iff, Fin.ext_iff] <;> omega),
      Finset.card_pair (by
        by_cases hsa : s ≤ a <;> by_cases hlt : s < b <;>
          simp [v₂, v₃, hsa, hlt, Prod.ext_iff, Fin.ext_iff] <;> omega)]

private lemma mem_central_top_left_iff {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {a b s : ℕ} (ha1 : 1 ≤ a) (han : a + 1 < n) (hb1 : 1 ≤ b) (hbm : b + 1 < m)
    (v : Fin m × Fin n) :
    v ∈ (centralBlock ((⟨0, by omega⟩, ⟨a, by omega⟩) : Fin m × Fin n)
          (⟨b, by omega⟩, ⟨0, by omega⟩)).filter
        (OnConePairRidge ((⟨0, by omega⟩, ⟨a, by omega⟩) : Fin m × Fin n)
          (⟨b, by omega⟩, ⟨0, by omega⟩) (2 * (s : ℤ) - ((a + b : ℕ) : ℤ))) ↔
      0 < v.1.1 ∧ v.1.1 < b ∧ 0 < v.2.1 ∧ v.2.1 < a ∧ (v.1.1 : ℤ) - v.2.1 = (s : ℤ) - a := by
  let p₁ : Fin m × Fin n := (⟨0, by omega⟩, ⟨a, by omega⟩)
  let p₂ : Fin m × Fin n := (⟨b, by omega⟩, ⟨0, by omega⟩)
  have haa : (p₁.1.1 < p₂.1.1 ∧ p₂.2.1 < p₁.2.1) ∨ (p₂.1.1 < p₁.1.1 ∧ p₁.2.1 < p₂.2.1) :=
    Or.inl ⟨by dsimp [p₁, p₂]; omega, by dsimp [p₁, p₂]; omega⟩
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hv, hon⟩
    have hcb := mem_centralBlock_iff.mp hv
    rw [onConePairRidge_centralBlock_iff_antiAligned _ haa hv] at hon
    dsimp only [p₁, p₂] at hcb hon; omega
  · rintro ⟨h1, h2, h3, h4, heq⟩
    have hv : v ∈ centralBlock p₁ p₂ := mem_centralBlock_iff.mpr (by dsimp [p₁, p₂]; omega)
    refine ⟨hv, (onConePairRidge_centralBlock_iff_antiAligned _ haa hv).mpr ?_⟩
    dsimp only [p₁, p₂]; omega

private lemma admissibleConePairKCount_3_top_left {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {a b : ℕ} (ha1 : 1 ≤ a) (han : a + 1 < n) (hb1 : 1 ≤ b) (hbm : b + 1 < m) :
    admissibleConePairKCount 3 ((⟨0, by omega⟩, ⟨a, by omega⟩) : Fin m × Fin n)
        (⟨b, by omega⟩, ⟨0, by omega⟩) =
      if a = 1 then b - 1 else if b = 1 then a - 1
      else 2 + (if a = 2 ∨ b = 2 then 1 else 0) := by
  let p₁ : Fin m × Fin n := (⟨0, by omega⟩, ⟨a, by omega⟩)
  let p₂ : Fin m × Fin n := (⟨b, by omega⟩, ⟨0, by omega⟩)
  have hd : rectGridDist p₁ p₂ = a + b := by rw [rectGridDist_def]; dsimp only [p₁, p₂]; omega
  have hr : p₁.1 ≠ p₂.1 := Fin.ne_of_val_ne (by dsimp [p₁, p₂]; omega)
  have hs : p₁.2 ≠ p₂.2 := Fin.ne_of_val_ne (by dsimp [p₁, p₂]; omega)
  let L : ℕ → ℕ := fun s ↦ ((centralBlock p₁ p₂).filter
    (OnConePairRidge p₁ p₂ (2 * (s : ℤ) - ((a + b : ℕ) : ℤ)))).card
  have hmem := fun s v ↦ mem_central_top_left_iff hm hn ha1 han hb1 hbm (s := s) v
  have hcard : ∀ s : ℕ, 1 ≤ s → s < a + b →
      (strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (s : ℤ) - ((a + b : ℕ) : ℤ)))).card =
        L s + (if s = b then 2 else 3) := fun s hs1 hsD ↦ by
    rw [card_strictLocalMaxSet_conePairRaw_eq_central_add_boundary hr hs,
      card_inter_boundaryCells_top_left hm hn ha1 han hb1 hbm hs1 hsD]
  have hL0 : a = 1 ∨ b = 1 → ∀ s, L s = 0 := fun h1 s ↦ by
    dsimp only [L]
    rw [show (centralBlock p₁ p₂).filter _ = ∅ from by
      ext v; simp only [Finset.notMem_empty, iff_false]; intro hv
      have := (hmem s v).mp hv; omega, Finset.card_empty]
  by_cases ha : a = 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h]
    rw [admissibleConePairKCount_eq_card_of_iff 3 hd (Finset.Ico 1 b)
      (fun s hs ↦ by rw [Finset.mem_Ico] at hs; omega) fun s hs1 hsD ↦ by
        rw [hcard s hs1 hsD, hL0 (Or.inl ha) s, Finset.mem_Ico]; split_ifs <;> omega, Nat.card_Ico]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]
    by_cases hb : b = 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hb h]
      rw [admissibleConePairKCount_eq_card_of_iff 3 hd (Finset.Ico 2 (a + 1))
        (fun s hs ↦ by rw [Finset.mem_Ico] at hs; omega) fun s hs1 hsD ↦ by
          rw [hcard s hs1 hsD, hL0 (Or.inr hb) s, Finset.mem_Ico]; split_ifs <;> omega,
        Nat.card_Ico]; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb]
      have hL1 : L 1 = 0 := by
        dsimp only [L]; rw [show (centralBlock p₁ p₂).filter _ = ∅ from by
          ext v; simp only [Finset.notMem_empty, iff_false]; intro hv
          have := (hmem 1 v).mp hv; omega, Finset.card_empty]
      have hLab : L (a + b - 1) = 0 := by
        dsimp only [L]; rw [show (centralBlock p₁ p₂).filter _ = ∅ from by
          ext v; simp only [Finset.notMem_empty, iff_false]; intro hv
          have := (hmem (a + b - 1) v).mp hv; omega, Finset.card_empty]
      have hLmid : ∀ s, 2 ≤ s → s ≤ a + b - 2 → 1 ≤ L s := fun s hs2 hsD ↦ by
        let w : Fin m × Fin n := if hsa : s ≤ a then (⟨1, by omega⟩, ⟨a + 1 - s, by omega⟩)
          else (⟨s - a + 1, by omega⟩, ⟨1, by omega⟩)
        exact Finset.card_pos.mpr ⟨w, (hmem s w).mpr (by
          by_cases hsa : s ≤ a <;> simp [w, hsa] <;> omega)⟩
      have hLb : L b = 1 ↔ a = 2 ∨ b = 2 := by
        constructor
        · intro h1; by_contra hnot; push Not at hnot
          let w₁ : Fin m × Fin n := (⟨b - 1, by omega⟩, ⟨a - 1, by omega⟩)
          let w₂ : Fin m × Fin n := (⟨b - 2, by omega⟩, ⟨a - 2, by omega⟩)
          have h2 := Finset.one_lt_card.mpr ⟨w₁, (hmem b w₁).mpr (by dsimp [w₁]; omega),
            w₂, (hmem b w₂).mpr (by dsimp [w₂]; omega),
            by simp [w₁, w₂, Prod.ext_iff, Fin.ext_iff]; omega⟩
          dsimp only [L, p₁, p₂] at h1; omega
        · intro h2; dsimp only [L]; rw [show (centralBlock p₁ p₂).filter _ =
              {(⟨b - 1, by omega⟩, ⟨a - 1, by omega⟩)} from by
            ext v; rw [hmem b v, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
            dsimp only; omega, Finset.card_singleton]
      by_cases h2 : a = 2 ∨ b = 2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        rw [admissibleConePairKCount_eq_card_of_iff 3 hd {1, b, a + b - 1}
          (fun s hs ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hs; omega)
          fun s hs1 hsD ↦ by
            rw [hcard s hs1 hsD]; simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases (by omega : s = 1 ∨ s = b ∨ s = a + b - 1 ∨
                (2 ≤ s ∧ s ≤ a + b - 2 ∧ s ≠ b)) with rfl | hsb | rfl | ⟨hs2, hsD', _⟩
            · rw [hL1]; split_ifs <;> omega
            · rw [hsb, hLb.mpr h2]; split_ifs <;> omega
            · rw [hLab]; split_ifs <;> omega
            · have := hLmid s hs2 hsD'; split_ifs <;> omega,
          Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        rw [admissibleConePairKCount_eq_card_of_iff 3 hd {1, a + b - 1}
          (fun s hs ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hs; omega)
          fun s hs1 hsD ↦ by
            rw [hcard s hs1 hsD]; simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases (by omega : s = 1 ∨ s = b ∨ s = a + b - 1 ∨
                (2 ≤ s ∧ s ≤ a + b - 2 ∧ s ≠ b)) with rfl | hsb | rfl | ⟨hs2, hsD', _⟩
            · rw [hL1]; split_ifs <;> omega
            · have := hLmid b (by omega) (by omega)
              have hne : L b ≠ 1 := fun h ↦ h2 (hLb.mp h)
              rw [hsb]; split_ifs <;> omega
            · rw [hLab]; split_ifs <;> omega
            · have := hLmid s hs2 hsD'; split_ifs <;> omega, Finset.card_pair (by omega)]

private lemma two_mul_sum_Ico_sub_one' (k : ℕ) (hk : 3 ≤ k) :
    2 * ∑ x ∈ Finset.Ico 1 (k - 1), (x - 1) = (k - 2) * (k - 3) := by
  rw [show ∑ x ∈ Finset.Ico 1 (k - 1), (x - 1) = ∑ i ∈ Finset.range (k - 2), i from
      Finset.sum_bij (fun x _ ↦ x - 1)
        (fun x hx ↦ by rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega)
        (fun x hx y hy h ↦ by rw [Finset.mem_Ico] at hx hy; omega)
        (fun i hi ↦ ⟨i + 1, by rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega, by omega⟩)
        (fun _ _ ↦ rfl), Finset.mul_sum]
  have hrange : ∀ r : ℕ, ∑ i ∈ Finset.range r, 2 * i = r * (r - 1) := fun r ↦ by
    induction r with | zero => simp | succ r ih =>
      rw [Finset.sum_range_succ, ih]; cases r with | zero => simp | succ r => simp; ring
  rw [hrange (k - 2), show (k - 2 - 1 : ℕ) = k - 3 by omega]

private lemma sum_top_left_k3 {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    4 * ∑ u ∈ topOpenEdge m n, ∑ v ∈ leftOpenEdge m n, admissibleConePairKCount 3 u v =
      2 * (m ^ 2 + n ^ 2) + 8 * m * n + 68 - 30 * (m + n) := by
  let g : ℕ → ℕ := fun a ↦ ∑ v ∈ leftOpenEdge m n,
    admissibleConePairKCount 3 ((⟨0, by omega⟩, ⟨min a (n - 1), by omega⟩) : Fin m × Fin n) v
  rw [sum_rowOpenEdge 0 (by omega) _ (fun _ ↦ mem_topOpenEdge_iff) _ g fun a _ han ↦ by
    simp only [g, min_eq_left (by omega : a ≤ n - 1)]]
  have hinner : ∀ a ∈ Finset.Ico 1 (n - 1), g a =
      if a = 1 then ∑ b ∈ Finset.Ico 1 (m - 1), (b - 1)
      else if a = 2 then (a - 1) + 3 * (m - 3)
      else (a - 1) + 3 + 2 * (m - 4) := by
    intro a ha; rw [Finset.mem_Ico] at ha
    simp only [g, min_eq_left (by omega : a ≤ n - 1)]
    have hswap : ∑ v ∈ leftOpenEdge m n,
        admissibleConePairKCount 3 ((⟨0, by omega⟩, ⟨a, by omega⟩) : Fin m × Fin n) v =
        ∑ v ∈ topOpenEdge n m,
          admissibleConePairKCount 3 ((⟨a, by omega⟩, ⟨0, by omega⟩) : Fin n × Fin m) v :=
      Finset.sum_equiv (gridSwapEquiv m n)
        (fun _ ↦ by simp [mem_leftOpenEdge_iff, mem_topOpenEdge_iff]) fun v _ ↦ by
          rw [← admissibleConePairKCount_gridSwapEquiv (m := m) (n := n) 3]
          simp [gridSwapEquiv_apply]
    rw [hswap, sum_rowOpenEdge 0 (by omega) _ (fun _ ↦ mem_topOpenEdge_iff) _
      (fun b ↦ if a = 1 then b - 1 else if b = 1 then a - 1
        else 2 + (if a = 2 ∨ b = 2 then 1 else 0)) fun b hb1 hbm ↦ by
      rw [← admissibleConePairKCount_gridSwapEquiv (m := n) (n := m) 3]
      simpa [gridSwapEquiv_apply] using
        admissibleConePairKCount_3_top_left (by omega) (by omega) ha.1 (by omega) hb1 hbm]
    by_cases ha1 : a = 1
    · simp [ha1]
    · have h3 : ∑ b ∈ Finset.Ico 3 (m - 1), (if a = 1 then b - 1 else if b = 1 then a - 1
          else 2 + (if a = 2 ∨ b = 2 then 1 else 0)) =
          ∑ _b ∈ Finset.Ico 3 (m - 1), (2 + if a = 2 then 1 else 0) :=
        Finset.sum_congr rfl fun b hb ↦ by
          rw [Finset.mem_Ico] at hb; simp [ha1, show b ≠ 1 by omega, show b ≠ 2 by omega]
      rw [show Finset.Ico 1 (m - 1) = insert 1 (insert 2 (Finset.Ico 3 (m - 1))) from by
          ext b; simp only [Finset.mem_insert, Finset.mem_Ico]; omega,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp), h3,
        Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      by_cases ha2 : a = 2 <;> simp [ha1, ha2] <;> omega
  have htail : ∑ a ∈ Finset.Ico 3 (n - 1), g a =
      ∑ a ∈ Finset.Ico 3 (n - 1), ((a - 1) + (3 + 2 * (m - 4))) :=
    Finset.sum_congr rfl fun a ha ↦ by
      rw [hinner a (Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at ha; omega))]
      rw [Finset.mem_Ico] at ha
      simp only [show a ≠ 1 by omega, show a ≠ 2 by omega, ↓reduceIte]; omega
  rw [show Finset.Ico 1 (n - 1) = insert 1 (insert 2 (Finset.Ico 3 (n - 1))) from by
      ext a; simp only [Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    hinner 1 (by rw [Finset.mem_Ico]; omega), hinner 2 (by rw [Finset.mem_Ico]; omega), htail,
    Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by omega]
  have hsum_a : ∑ a ∈ Finset.Ico 3 (n - 1), (a - 1) + 1 = ∑ a ∈ Finset.Ico 1 (n - 1), (a - 1) := by
    rw [show Finset.Ico 1 (n - 1) = insert 1 (insert 2 (Finset.Ico 3 (n - 1))) from by
        ext a; simp only [Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; omega
  have hge : 30 * (m + n) ≤ 2 * (m ^ 2 + n ^ 2) + 8 * m * n + 68 := by nlinarith
  have hm_sum := two_mul_sum_Ico_sub_one' m (by omega)
  have hn_sum := two_mul_sum_Ico_sub_one' n (by omega)
  zify [hm, hn, hge, show 3 ≤ m by omega, show 3 ≤ n by omega,
    show 2 ≤ m by omega, show 2 ≤ n by omega, show 1 ≤ n by omega,
    show 3 ≤ n - 1 by omega] at hm_sum hn_sum ⊢
  have hsum_a_z : ((∑ a ∈ Finset.Ico 3 (n - 1), (a - 1) : ℕ) : ℤ) + 1 =
      ((∑ a ∈ Finset.Ico 1 (n - 1), (a - 1) : ℕ) : ℤ) := by exact_mod_cast hsum_a
  nlinarith

/-- Perpendicular edge--edge count for $k = 3$ maxima ($m, n \ge 4$):
$2(m^2 + n^2) + 8mn - 30(m + n) + 68$. -/
theorem sum_conePair3_ee_perp {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    (∑ a ∈ topOpenEdge m n, ∑ b ∈ leftOpenEdge m n, admissibleConePairKCount 3 a b) +
      (∑ a ∈ topOpenEdge m n, ∑ b ∈ rightOpenEdge m n, admissibleConePairKCount 3 a b) +
      (∑ a ∈ bottomOpenEdge m n, ∑ b ∈ leftOpenEdge m n, admissibleConePairKCount 3 a b) +
      (∑ a ∈ bottomOpenEdge m n, ∑ b ∈ rightOpenEdge m n, admissibleConePairKCount 3 a b) =
      2 * (m ^ 2 + n ^ 2) + 8 * m * n + 68 - 30 * (m + n) := by
  have hTR : ∑ a ∈ topOpenEdge m n, ∑ b ∈ rightOpenEdge m n, admissibleConePairKCount 3 a b =
      ∑ a ∈ topOpenEdge m n, ∑ b ∈ leftOpenEdge m n, admissibleConePairKCount 3 a b :=
    Finset.sum_equiv (gridColRevEquiv m n)
      (fun v ↦ by simp [mem_topOpenEdge_iff, gridColRevEquiv_apply, Fin.val_rev]; omega)
      fun a _ ↦ Finset.sum_equiv (gridColRevEquiv m n)
        (fun v ↦ by
          simp only [mem_rightOpenEdge_iff, mem_leftOpenEdge_iff, gridColRevEquiv_apply,
            Fin.val_rev]
          have := v.2.isLt; omega)
        fun b _ ↦ (admissibleConePairKCount_gridColRevEquiv 3 a b).symm
  have hBL : ∑ a ∈ bottomOpenEdge m n, ∑ b ∈ leftOpenEdge m n, admissibleConePairKCount 3 a b =
      ∑ a ∈ topOpenEdge m n, ∑ b ∈ leftOpenEdge m n, admissibleConePairKCount 3 a b :=
    Finset.sum_equiv (gridRowRevEquiv m n)
      (fun v ↦ by
        simp only [mem_bottomOpenEdge_iff, mem_topOpenEdge_iff, gridRowRevEquiv_apply, Fin.val_rev]
        have := v.1.isLt; omega)
      fun a _ ↦ Finset.sum_equiv (gridRowRevEquiv m n)
        (fun v ↦ by simp [mem_leftOpenEdge_iff, gridRowRevEquiv_apply, Fin.val_rev]; omega)
        fun b _ ↦ (admissibleConePairKCount_gridRowRevEquiv 3 a b).symm
  have hBR : ∑ a ∈ bottomOpenEdge m n, ∑ b ∈ rightOpenEdge m n, admissibleConePairKCount 3 a b =
      ∑ a ∈ topOpenEdge m n, ∑ b ∈ rightOpenEdge m n, admissibleConePairKCount 3 a b :=
    Finset.sum_equiv (gridRowRevEquiv m n)
      (fun v ↦ by
        simp only [mem_bottomOpenEdge_iff, mem_topOpenEdge_iff, gridRowRevEquiv_apply, Fin.val_rev]
        have := v.1.isLt; omega)
      fun a _ ↦ Finset.sum_equiv (gridRowRevEquiv m n)
        (fun v ↦ by simp [mem_rightOpenEdge_iff, gridRowRevEquiv_apply, Fin.val_rev]; omega)
        fun b _ ↦ (admissibleConePairKCount_gridRowRevEquiv 3 a b).symm
  rw [hBR, hTR, hBL, show ∀ x : ℕ, x + x + x + x = 4 * x from fun x ↦ by ring]
  exact sum_top_left_k3 hm hn

end PerpendicularSides

section OppositeSides

private lemma four_le_card_of_col_lt {m n : ℕ} {s : Finset (Fin m × Fin n)}
    {a b c d : Fin m × Fin n} (hab : a.2.1 < b.2.1) (hbc : b.2.1 < c.2.1)
    (hcd : c.2.1 < d.2.1) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) :
    4 ≤ s.card := by
  have h4 : ({a, b, c, d} : Finset (Fin m × Fin n)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [show a ≠ b from fun h ↦ by rw [h] at hab; omega,
      show a ≠ c from fun h ↦ by rw [h] at hab; omega,
      show a ≠ d from fun h ↦ by rw [h] at hab; omega]),
      Finset.card_insert_of_notMem (by simp [show b ≠ c from fun h ↦ by rw [h] at hbc; omega,
        show b ≠ d from fun h ↦ by rw [h] at hbc; omega]),
      Finset.card_pair (fun h ↦ by rw [h] at hcd; omega)]
  exact h4 ▸ Finset.card_le_card fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption

private lemma admissibleConePairKCount_3_top_bot_sameCol {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {c : ℕ} (hc1 : 1 ≤ c) (hcn : c + 1 < n) :
    admissibleConePairKCount 3 ((⟨0, by omega⟩, ⟨c, by omega⟩) : Fin m × Fin n)
      (⟨m - 1, by omega⟩, ⟨c, by omega⟩) = 0 := by
  let p₁ : Fin m × Fin n := (⟨0, by omega⟩, ⟨c, by omega⟩)
  let p₂ : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨c, by omega⟩)
  refine admissibleConePairKCount_eq_zero_of_forall 3 (D := m - 1)
    (by rw [rectGridDist_def]; dsimp only [p₁, p₂]; omega) fun s hs1 hsm hk ↦ ?_
  have hset : strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (s : ℤ) - (m - 1 : ℕ))) =
      {(⟨s, by omega⟩, ⟨0, by omega⟩), (⟨s, by omega⟩, ⟨n - 1, by omega⟩)} := by
    ext v; rw [mem_strictLocalMaxSet_iff, isStrictLocalMax_add_sep (fun i ↦ min (i : ℤ) (2 * s - i))
      (fun j ↦ if j ≤ c then (c : ℤ) - j else (j : ℤ) - c) (fun w ↦ by
        simp only [conePairRaw_apply, rectGridDist_def, p₁, p₂]; have := w.1.isLt
        split_ifs <;> omega)]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
    have := v.1.isLt; have := v.2.isLt; constructor
    · rintro ⟨h1, h2⟩; split_ifs at h2 <;> omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> refine ⟨by omega, ?_⟩ <;> split_ifs <;> omega
  rw [hset] at hk
  have hle : ({(⟨s, by omega⟩, ⟨0, by omega⟩), (⟨s, by omega⟩, ⟨n - 1, by omega⟩)} :
      Finset (Fin m × Fin n)).card ≤ 2 := Finset.card_le_two
  omega

private lemma admissibleConePairKCount_3_top_bot_gap_one {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {c₁ : ℕ} (hc2n : c₁ + 2 < n) :
    admissibleConePairKCount 3 ((⟨0, by omega⟩, ⟨c₁, by omega⟩) : Fin m × Fin n)
      (⟨m - 1, by omega⟩, ⟨c₁ + 1, by omega⟩) = 0 := by
  refine admissibleConePairKCount_eq_zero_of_forall 3 (D := m)
    (by rw [rectGridDist_def]; dsimp only; omega) fun s hs1 hsm hk ↦ ?_
  rw [strictLocalMaxSet_top_bot_gap_one hm hn hc2n hs1 hsm] at hk
  have hle : ({(⟨s, by omega⟩, ⟨0, by omega⟩), (⟨s - 1, by omega⟩, ⟨n - 1, by omega⟩)} :
      Finset (Fin m × Fin n)).card ≤ 2 := Finset.card_le_two
  omega

private lemma admissibleConePairKCount_3_top_bot_gap_two {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {c₁ : ℕ} (hc1 : 1 ≤ c₁) (hc3n : c₁ + 3 < n) :
    admissibleConePairKCount 3 ((⟨0, by omega⟩, ⟨c₁, by omega⟩) : Fin m × Fin n)
      (⟨m - 1, by omega⟩, ⟨c₁ + 2, by omega⟩) = m := by
  let p₁ : Fin m × Fin n := (⟨0, by omega⟩, ⟨c₁, by omega⟩)
  let p₂ : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨c₁ + 2, by omega⟩)
  have hd : rectGridDist p₁ p₂ = m + 1 := by rw [rectGridDist_def]; dsimp only [p₁, p₂]; omega
  rw [admissibleConePairKCount_eq_Ico, hd, Finset.filter_eq_self.mpr fun s hs ↦ ?_, Nat.card_Ico]
  · omega
  · rw [Finset.mem_Ico] at hs; obtain ⟨hs1, hs2⟩ := hs
    let vL : Fin m × Fin n := if hsm : s < m then (⟨s, by omega⟩, ⟨0, by omega⟩)
      else (⟨m - 1, by omega⟩, ⟨0, by omega⟩)
    let vM : Fin m × Fin n := (⟨s - 1, by omega⟩, ⟨c₁ + 1, by omega⟩)
    let vR : Fin m × Fin n := if hs2' : 2 ≤ s then (⟨s - 2, by omega⟩, ⟨n - 1, by omega⟩)
      else (⟨0, by omega⟩, ⟨n - 1, by omega⟩)
    have hset : strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (s : ℤ) - (m + 1 : ℕ))) =
        {vL, vM, vR} := by
      ext v
      have hmem := mem_strictLocalMaxSet_top_bot_iff hm hn (by omega : c₁ < c₁ + 2)
        (by omega : c₁ + 2 + 1 < n) hs1 (by omega : s < m - 1 + (c₁ + 2 - c₁)) v
      rw [show ((m - 1 + (c₁ + 2 - c₁) : ℕ) : ℤ) = (m + 1 : ℕ) by omega] at hmem
      rw [hmem]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
      have := v.1.isLt; have := v.2.isLt
      by_cases hsm : s < m <;> by_cases hs2' : 2 ≤ s <;>
        simp [vL, vM, vR, hsm, hs2'] <;> omega
    rw [hset, Finset.card_insert_of_notMem (by
        by_cases hsm : s < m <;> by_cases hs2' : 2 ≤ s <;>
          simp [vL, vM, vR, hsm, hs2', Prod.ext_iff, Fin.ext_iff] <;> omega),
      Finset.card_pair (by
        by_cases hs2' : 2 ≤ s <;> simp [vM, vR, hs2', Prod.ext_iff, Fin.ext_iff] <;> omega)]

private lemma admissibleConePairKCount_3_top_bot_gap_ge_three {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n)
    {c₁ c₂ : ℕ} (hc1 : 1 ≤ c₁) (hc3 : c₁ + 3 ≤ c₂) (hc2n : c₂ + 1 < n) :
    admissibleConePairKCount 3 ((⟨0, by omega⟩, ⟨c₁, by omega⟩) : Fin m × Fin n)
      (⟨m - 1, by omega⟩, ⟨c₂, by omega⟩) = 2 := by
  let p₁ : Fin m × Fin n := (⟨0, by omega⟩, ⟨c₁, by omega⟩)
  let p₂ : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨c₂, by omega⟩)
  let D := m - 1 + (c₂ - c₁)
  have hd : rectGridDist p₁ p₂ = D := by rw [rectGridDist_def]; dsimp only [p₁, p₂, D]; omega
  have h1 : (strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (1 : ℕ) - D))).card = 3 := by
    have hset : strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (1 : ℕ) - D)) =
        {(⟨1, by omega⟩, ⟨0, by omega⟩),
         (⟨0, by omega⟩, ⟨c₁ + 1, by omega⟩),
         (⟨0, by omega⟩, ⟨n - 1, by omega⟩)} := by
      ext v
      rw [mem_strictLocalMaxSet_top_bot_iff (by omega) (by omega) (c₁ := c₁) (c₂ := c₂) (s := 1)
        (by omega) hc2n (by omega) (by omega)]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
      have := v.1.isLt; have := v.2.isLt; omega
    rw [hset, Finset.card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]),
      Finset.card_pair (by simp [Prod.ext_iff, Fin.ext_iff]; omega)]
  have hlast : (strictLocalMaxSet (conePairRaw p₁ p₂ (2 * ((D - 1 : ℕ) : ℤ) - D))).card = 3 := by
    have hset : strictLocalMaxSet (conePairRaw p₁ p₂ (2 * ((D - 1 : ℕ) : ℤ) - D)) =
        {(⟨m - 1, by omega⟩, ⟨0, by omega⟩),
         (⟨m - 1, by omega⟩, ⟨c₂ - 1, by omega⟩),
         (⟨m - 2, by omega⟩, ⟨n - 1, by omega⟩)} := by
      ext v
      rw [mem_strictLocalMaxSet_top_bot_iff (by omega) (by omega) (c₁ := c₁) (c₂ := c₂)
        (s := D - 1) (by omega) hc2n (by dsimp only [D]; omega) (by dsimp only [D]; omega)]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
      have := v.1.isLt; have := v.2.isLt; dsimp only [D]; omega
    rw [hset, Finset.card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]; omega),
      Finset.card_pair (by simp [Prod.ext_iff, Fin.ext_iff]; omega)]
  have hmid : ∀ s : ℕ, 2 ≤ s → s ≤ D - 2 →
      4 ≤ (strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (s : ℤ) - D))).card := by
    intro s hs2 hsD
    have hsD' : s + 2 ≤ m - 1 + (c₂ - c₁) := by dsimp only [D] at hsD; omega
    have hmem := mem_strictLocalMaxSet_top_bot_iff (m := m) (n := n) (by omega) (by omega)
      (c₁ := c₁) (c₂ := c₂) (s := s) (by omega) hc2n (by omega) (by omega)
    let j₁ := if m ≤ s then s - (m - 1) else 1
    have hj1 : 1 ≤ j₁ ∧ j₁ + 2 ≤ c₂ - c₁ ∧ s ≤ j₁ + (m - 1) ∧ j₁ + 1 ≤ s := by
      by_cases h : m ≤ s <;> simp only [j₁, h, ↓reduceIte] <;> omega
    let vL : Fin m × Fin n := if hsm : s ≤ m - 1 then (⟨s, by omega⟩, ⟨0, by omega⟩)
      else (⟨m - 1, by omega⟩, ⟨0, by omega⟩)
    let vM1 : Fin m × Fin n := (⟨s - j₁ - 1, by omega⟩, ⟨c₁ + j₁ + 1, by omega⟩)
    let vM2 : Fin m × Fin n := (⟨s - j₁, by omega⟩, ⟨c₁ + j₁, by omega⟩)
    let vR : Fin m × Fin n := if hsg : c₂ - c₁ ≤ s then
        (⟨s - (c₂ - c₁), by omega⟩, ⟨n - 1, by omega⟩)
      else (⟨0, by omega⟩, ⟨n - 1, by omega⟩)
    exact four_le_card_of_col_lt (a := vL) (b := vM2) (c := vM1) (d := vR)
      (by dsimp only [vL, vM2]; split_ifs <;> dsimp <;> omega)
      (by dsimp only [vM2, vM1]; omega)
      (by dsimp only [vM1, vR]; split_ifs <;> dsimp <;> omega)
      ((hmem vL).mpr (by
        by_cases hsm : s ≤ m - 1
        · simp [vL, hsm]
        · simp [vL, hsm]; omega))
      ((hmem vM2).mpr (by dsimp only [vM2]; simp; omega))
      ((hmem vM1).mpr (by dsimp only [vM1]; simp; omega))
      ((hmem vR).mpr (by dsimp only [vR]; split_ifs <;> (simp; omega)))
  rw [admissibleConePairKCount_eq_card_of_iff 3 hd {1, D - 1}
    (fun s hs ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      dsimp only [D] at hs ⊢; omega)
    fun s hs1 hsD ↦ ⟨fun hk ↦ by
      by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have h4 := hmid s (by omega) (by omega); omega,
      fun h ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl <;> assumption⟩, Finset.card_pair (by dsimp [D]; omega)]

private lemma sum_top_bot_k3 {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    ∑ a ∈ topOpenEdge m n, ∑ b ∈ bottomOpenEdge m n, admissibleConePairKCount 3 a b =
      2 * m * (n - 4) + 2 * (n - 4) * (n - 5) := by
  let g : ℕ → ℕ := fun c₁ ↦ ∑ b ∈ bottomOpenEdge m n, admissibleConePairKCount 3
    ((⟨0, by omega⟩, ⟨min c₁ (n - 1), by omega⟩) : Fin m × Fin n) b
  rw [sum_rowOpenEdge 0 (by omega) _ (fun _ ↦ mem_topOpenEdge_iff) _ g fun c₁ _ hc1n ↦ by
    simp only [g, min_eq_left (by omega : c₁ ≤ n - 1)]]
  have hrev : ∀ (r c : ℕ) (hr : r < m) (hc : c < n),
      gridColRevEquiv m n (⟨r, hr⟩, ⟨c, hc⟩) = (⟨r, hr⟩, ⟨n - 1 - c, by omega⟩) :=
    fun _ _ _ _ ↦ Prod.ext (by simp [gridColRevEquiv_apply])
      (Fin.ext (by simp [gridColRevEquiv_apply, Fin.val_rev]; omega))
  have hinner : ∀ c₁ ∈ Finset.Ico 1 (n - 1), g c₁ = ∑ c₂ ∈ Finset.Ico 1 (n - 1),
      ((if c₂ = c₁ + 2 then m else 0) + (if c₁ = c₂ + 2 then m else 0) +
        (if c₁ + 3 ≤ c₂ then 2 else 0) + (if c₂ + 3 ≤ c₁ then 2 else 0)) := by
    intro c₁ hc1; rw [Finset.mem_Ico] at hc1
    simp only [g, min_eq_left (by omega : c₁ ≤ n - 1)]
    refine sum_rowOpenEdge (m - 1) (by omega) _ (fun _ ↦ mem_bottomOpenEdge_iff) _ _
      fun c₂ hc21 hc2n ↦ ?_
    by_cases h0 : c₂ = c₁
    · subst h0; split_ifs <;> try omega
      simpa using admissibleConePairKCount_3_top_bot_sameCol (by omega) (by omega) hc1.1 (by omega)
    · by_cases h1 : c₂ = c₁ + 1
      · subst h1; split_ifs <;> try omega
        simpa using admissibleConePairKCount_3_top_bot_gap_one (by omega) (by omega) (by omega)
      · by_cases h1' : c₁ = c₂ + 1
        · subst h1'; split_ifs <;> try omega
          rw [← admissibleConePairKCount_gridColRevEquiv, hrev, hrev]
          simpa [show n - 1 - c₂ = (n - 2 - c₂) + 1 by omega,
            show n - 1 - (c₂ + 1) = n - 2 - c₂ by omega] using
            admissibleConePairKCount_3_top_bot_gap_one (m := m) (n := n) (by omega) (by omega)
              (c₁ := n - 2 - c₂) (by omega)
        · by_cases h2 : c₂ = c₁ + 2
          · subst h2; split_ifs <;> try omega
            simpa using admissibleConePairKCount_3_top_bot_gap_two (by omega) (by omega) hc1.1 hc2n
          · by_cases h2' : c₁ = c₂ + 2
            · subst h2'; split_ifs <;> try omega
              rw [← admissibleConePairKCount_gridColRevEquiv, hrev, hrev]
              simpa [show n - 1 - c₂ = (n - 3 - c₂) + 2 by omega,
                show n - 1 - (c₂ + 2) = n - 3 - c₂ by omega] using
                admissibleConePairKCount_3_top_bot_gap_two (m := m) (n := n) (by omega) (by omega)
                  (c₁ := n - 3 - c₂) (by omega) (by omega)
            · rcases (by omega : c₁ + 3 ≤ c₂ ∨ c₂ + 3 ≤ c₁) with h3 | h3'
              · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
                  ite_eq_left_iff.mpr (fun h ↦ absurd h3 h), ite_eq_right_iff.mpr (by omega)]
                exact admissibleConePairKCount_3_top_bot_gap_ge_three hm hn hc1.1 h3 hc2n
              · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
                  ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd h3' h),
                  ← admissibleConePairKCount_gridColRevEquiv, hrev, hrev]
                exact admissibleConePairKCount_3_top_bot_gap_ge_three hm hn
                  (c₁ := n - 1 - c₁) (c₂ := n - 1 - c₂) (by omega) (by omega) (by omega)
  have hm_sum : ∑ c₁ ∈ Finset.Ico 1 (n - 1), ∑ c₂ ∈ Finset.Ico 1 (n - 1),
      (if c₂ = c₁ + 2 then m else 0) = m * (n - 4) := by
    rw [Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_ite_eq' _ _ _, ← Finset.sum_filter,
      show (Finset.Ico 1 (n - 1)).filter (· + 2 ∈ Finset.Ico 1 (n - 1)) =
        Finset.Ico 1 (n - 3) from by ext x; simp only [Finset.mem_filter, Finset.mem_Ico]; omega,
      Finset.sum_const, Nat.card_Ico, smul_eq_mul, show n - 3 - 1 = n - 4 by omega, mul_comm]
  have h3_sum : ∑ c₁ ∈ Finset.Ico 1 (n - 1), ∑ c₂ ∈ Finset.Ico 1 (n - 1),
      (if c₁ + 3 ≤ c₂ then 2 else 0) = (n - 4) * (n - 5) := by
    have hrow : ∀ c₁ ∈ Finset.Ico 1 (n - 1),
        (∑ c₂ ∈ Finset.Ico 1 (n - 1), if c₁ + 3 ≤ c₂ then 2 else 0) = 2 * (n - 4 - c₁) := by
      intro c₁ _; rw [← Finset.sum_filter,
        show (Finset.Ico 1 (n - 1)).filter (fun c₂ ↦ c₁ + 3 ≤ c₂) =
          Finset.Ico (c₁ + 3) (n - 1) from by
            ext x; simp only [Finset.mem_filter, Finset.mem_Ico]; omega,
        Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]; congr 1; omega
    have hdrop : ∑ c₁ ∈ Finset.Ico 1 (n - 1), (n - 4 - c₁) =
        ∑ c₁ ∈ Finset.Ico 1 (n - 3), (n - 4 - c₁) :=
      (Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega)) fun x hx hnot ↦ by
        rw [Finset.mem_Ico] at hx hnot; omega).symm
    rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum, hdrop,
      show ∑ c₁ ∈ Finset.Ico 1 (n - 3), (n - 4 - c₁) = ∑ k ∈ Finset.range (n - 4), k from
        Finset.sum_bij (fun c₁ _ ↦ n - 4 - c₁)
          (fun c₁ hc₁ ↦ by rw [Finset.mem_Ico] at hc₁; rw [Finset.mem_range]; omega)
          (fun x hx y hy heq ↦ by rw [Finset.mem_Ico] at hx hy; omega)
          (fun k hk ↦ ⟨n - 4 - k, by rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega,
            by rw [Finset.mem_range] at hk; omega⟩)
          (fun _ _ ↦ rfl), Finset.mul_sum]
    have hrange : ∀ r : ℕ, ∑ i ∈ Finset.range r, 2 * i = r * (r - 1) := fun r ↦ by
      induction r with | zero => simp | succ r ih =>
        rw [Finset.sum_range_succ, ih]; cases r with | zero => simp | succ r => simp; ring
    rw [hrange (n - 4), show (n - 4 - 1 : ℕ) = n - 5 by omega]
  rw [Finset.sum_congr rfl hinner]
  simp only [Finset.sum_add_distrib]
  rw [hm_sum, h3_sum]
  have h1' : ∑ c₁ ∈ Finset.Ico 1 (n - 1), ∑ c₂ ∈ Finset.Ico 1 (n - 1),
      (if c₁ = c₂ + 2 then m else 0) = m * (n - 4) := by
    rw [Finset.sum_comm]; simpa [eq_comm] using hm_sum
  have h3' : ∑ c₁ ∈ Finset.Ico 1 (n - 1), ∑ c₂ ∈ Finset.Ico 1 (n - 1),
      (if c₂ + 3 ≤ c₁ then 2 else 0) = (n - 4) * (n - 5) := by
    rw [Finset.sum_comm]; exact h3_sum
  rw [h1', h3']; ring

/-- Opposite-side edge--edge count for $k = 3$ maxima ($m, n \ge 4$):
$2(m^2 + n^2) + 4mn - 26(m + n) + 80$. -/
theorem sum_conePair3_ee_opp {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    (∑ a ∈ topOpenEdge m n, ∑ b ∈ bottomOpenEdge m n, admissibleConePairKCount 3 a b) +
      (∑ a ∈ leftOpenEdge m n, ∑ b ∈ rightOpenEdge m n, admissibleConePairKCount 3 a b) =
      2 * (m ^ 2 + n ^ 2) + 4 * m * n + 80 - 26 * (m + n) := by
  have hLR : ∑ a ∈ leftOpenEdge m n, ∑ b ∈ rightOpenEdge m n, admissibleConePairKCount 3 a b =
      ∑ a ∈ topOpenEdge n m, ∑ b ∈ bottomOpenEdge n m, admissibleConePairKCount 3 a b :=
    Finset.sum_equiv (gridSwapEquiv m n)
      (fun _ ↦ by simp [mem_leftOpenEdge_iff, mem_topOpenEdge_iff])
      fun a _ ↦ Finset.sum_equiv (gridSwapEquiv m n)
        (fun _ ↦ by simp [mem_rightOpenEdge_iff, mem_bottomOpenEdge_iff])
        fun b _ ↦ (admissibleConePairKCount_gridSwapEquiv 3 a b).symm
  rw [hLR, sum_top_bot_k3 hm hn, sum_top_bot_k3 hn hm]
  have hge : 26 * (m + n) ≤ 2 * (m ^ 2 + n ^ 2) + 4 * m * n + 80 := by nlinarith
  have hmn : ∀ k : ℕ, 4 ≤ k → 2 * ((k : ℤ) - 4) * ((k - 5 : ℕ) : ℤ) =
      2 * ((k : ℤ) - 4) * ((k : ℤ) - 5) := fun k hk ↦ by
    rcases (by omega : k = 4 ∨ 5 ≤ k) with rfl | hk5
    · simp
    · rw [Nat.cast_sub hk5]; simp
  zify [hm, hn, hge]
  rw [hmn n hn, hmn m hm]; ring

end OppositeSides

section CombinedEdgeEdge

private lemma sum_lex_union {m n : ℕ} {A B : Finset (Fin m × Fin n)} (hdisj : Disjoint A B)
    (f : Fin m × Fin n → Fin m × Fin n → ℕ) (hf : ∀ u v, f u v = f v u) :
    (∑ p ∈ (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
        IsGridLexLT p.1 p.2 ∧ p.1 ∈ A ∪ B ∧ p.2 ∈ A ∪ B), f p.1 p.2) =
      (∑ p ∈ (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
          IsGridLexLT p.1 p.2 ∧ p.1 ∈ A ∧ p.2 ∈ A), f p.1 p.2) +
        (∑ p ∈ (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
          IsGridLexLT p.1 p.2 ∧ p.1 ∈ B ∧ p.2 ∈ B), f p.1 p.2) +
        ∑ a ∈ A, ∑ b ∈ B, f a b := by
  let SA := Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
    IsGridLexLT p.1 p.2 ∧ p.1 ∈ A ∧ p.2 ∈ A
  let SB := Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
    IsGridLexLT p.1 p.2 ∧ p.1 ∈ B ∧ p.2 ∈ B
  let SAB := Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
    IsGridLexLT p.1 p.2 ∧ ((p.1 ∈ A ∧ p.2 ∈ B) ∨ (p.1 ∈ B ∧ p.2 ∈ A))
  have hdAB : Disjoint SA SB := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [SA, SB, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Finset.disjoint_left.mp hdisj h1.2.1 h2.2.1
  have hd_cross : Disjoint (SA ∪ SB) SAB := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [SA, SB, SAB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨_, ha1, ha2⟩ | ⟨_, hb1, hb2⟩ <;> rcases h2.2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Finset.disjoint_left.mp hdisj ha2 h2'
    · exact Finset.disjoint_left.mp hdisj ha1 h1'
    · exact Finset.disjoint_left.mp hdisj h1' hb1
    · exact Finset.disjoint_left.mp hdisj h2' hb2
  rw [show (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
        IsGridLexLT p.1 p.2 ∧ p.1 ∈ A ∪ B ∧ p.2 ∈ A ∪ B) = SA ∪ SB ∪ SAB from by
      ext ⟨u, v⟩; simp only [SA, SB, SAB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]; tauto,
    Finset.sum_union hd_cross, Finset.sum_union hdAB, sum_lexBetween hdisj f hf]

private lemma six_mul_choose_three (a : ℕ) :
    6 * Nat.choose a 3 = a * (a - 1) * (a - 2) := by
  have h2 : ∀ k : ℕ, 2 * Nat.choose k 2 = k * (k - 1) := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      cases k with | zero => simp | succ k =>
        rw [Nat.choose_succ_succ, mul_add, ih, Nat.choose_one_right]; simp; ring
  induction a with
  | zero => simp
  | succ a ih =>
    rcases a with _ | _ | a
    · decide
    · decide
    · rw [Nat.choose_succ_succ, mul_add, ih, show 6 * Nat.choose (a + 2) 2 =
        3 * (2 * Nat.choose (a + 2) 2) by ring, h2 (a + 2)]
      simp; ring

/-- Combined edge--edge count for $k = 3$ maxima ($m, n \ge 4$):
$3 \sum_{p_1 <_{\mathrm{lex}} p_2 \in E} N_3(p_1, p_2) =
m^3 + n^3 + 3(m^2 + n^2) + 36mn - 142(m + n) + 396$. -/
theorem sum_conePair3_ee {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    3 * (∑ p ∈ (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
        IsGridLexLT p.1 p.2 ∧ p.1 ∈ nonCornerEdgeCells m n ∧ p.2 ∈ nonCornerEdgeCells m n),
      admissibleConePairKCount 3 p.1 p.2) =
      m ^ 3 + n ^ 3 + 3 * (m ^ 2 + n ^ 2) + 36 * m * n + 396 - 142 * (m + n) := by
  have hpart : nonCornerEdgeCells m n =
      (topOpenEdge m n ∪ bottomOpenEdge m n) ∪ (leftOpenEdge m n ∪ rightOpenEdge m n) := by
    ext v; simp only [Finset.mem_union, mem_nonCornerEdgeCells_iff, isNonCornerEdgeCell_iff,
      isBoundaryCell_iff, isCornerCell_iff, mem_topOpenEdge_iff, mem_bottomOpenEdge_iff,
      mem_leftOpenEdge_iff, mem_rightOpenEdge_iff]
    have := v.1.isLt; have := v.2.isLt; omega
  have hdTB : Disjoint (topOpenEdge m n) (bottomOpenEdge m n) := Finset.disjoint_left.mpr
    fun v h1 h2 ↦ by rw [mem_topOpenEdge_iff] at h1; rw [mem_bottomOpenEdge_iff] at h2; omega
  have hdLR : Disjoint (leftOpenEdge m n) (rightOpenEdge m n) := Finset.disjoint_left.mpr
    fun v h1 h2 ↦ by rw [mem_leftOpenEdge_iff] at h1; rw [mem_rightOpenEdge_iff] at h2; omega
  have hdTBLR : Disjoint (topOpenEdge m n ∪ bottomOpenEdge m n)
      (leftOpenEdge m n ∪ rightOpenEdge m n) := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
    simp only [Finset.mem_union, mem_topOpenEdge_iff, mem_bottomOpenEdge_iff,
      mem_leftOpenEdge_iff, mem_rightOpenEdge_iff] at h1 h2; omega
  have hcomm := fun u v : Fin m × Fin n ↦ admissibleConePairKCount_comm 3 u v
  rw [hpart, sum_lex_union hdTBLR _ hcomm, sum_lex_union hdTB _ hcomm, sum_lex_union hdLR _ hcomm]
  simp only [Finset.sum_union hdTB, Finset.sum_union hdLR]
  have htotal :
      ((∑ p ∈ (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
          IsGridLexLT p.1 p.2 ∧ p.1 ∈ topOpenEdge m n ∧ p.2 ∈ topOpenEdge m n),
          admissibleConePairKCount 3 p.1 p.2) +
        (∑ p ∈ (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
          IsGridLexLT p.1 p.2 ∧ p.1 ∈ bottomOpenEdge m n ∧ p.2 ∈ bottomOpenEdge m n),
          admissibleConePairKCount 3 p.1 p.2) +
        ∑ a ∈ topOpenEdge m n, ∑ b ∈ bottomOpenEdge m n, admissibleConePairKCount 3 a b) +
      ((∑ p ∈ (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
          IsGridLexLT p.1 p.2 ∧ p.1 ∈ leftOpenEdge m n ∧ p.2 ∈ leftOpenEdge m n),
          admissibleConePairKCount 3 p.1 p.2) +
        (∑ p ∈ (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
          IsGridLexLT p.1 p.2 ∧ p.1 ∈ rightOpenEdge m n ∧ p.2 ∈ rightOpenEdge m n),
          admissibleConePairKCount 3 p.1 p.2) +
        ∑ a ∈ leftOpenEdge m n, ∑ b ∈ rightOpenEdge m n, admissibleConePairKCount 3 a b) +
      ((∑ a ∈ topOpenEdge m n, (∑ b ∈ leftOpenEdge m n, admissibleConePairKCount 3 a b +
          ∑ b ∈ rightOpenEdge m n, admissibleConePairKCount 3 a b)) +
        ∑ a ∈ bottomOpenEdge m n, (∑ b ∈ leftOpenEdge m n, admissibleConePairKCount 3 a b +
          ∑ b ∈ rightOpenEdge m n, admissibleConePairKCount 3 a b)) =
      (2 * Nat.choose (m - 2) 3 + 2 * Nat.choose (n - 2) 3) +
        (2 * (m ^ 2 + n ^ 2) + 8 * m * n + 68 - 30 * (m + n)) +
        (2 * (m ^ 2 + n ^ 2) + 4 * m * n + 80 - 26 * (m + n)) := by
    simp only [Finset.sum_add_distrib]
    rw [← sum_conePair3_ee_sameSide hm hn, ← sum_conePair3_ee_perp hm hn,
      ← sum_conePair3_ee_opp hm hn]
    ring
  rw [htotal]
  have hge1 : 30 * (m + n) ≤ 2 * (m ^ 2 + n ^ 2) + 8 * m * n + 68 := by nlinarith
  have hge2 : 26 * (m + n) ≤ 2 * (m ^ 2 + n ^ 2) + 4 * m * n + 80 := by nlinarith
  have hge3 : 142 * (m + n) ≤ m ^ 3 + n ^ 3 + 3 * (m ^ 2 + n ^ 2) + 36 * m * n + 396 := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hn
    nlinarith
  have hcm := six_mul_choose_three (m - 2)
  have hcn := six_mul_choose_three (n - 2)
  zify [hm, hn, hge1, hge2, hge3, show 2 ≤ m by omega, show 2 ≤ n by omega,
    show 1 ≤ m - 2 by omega, show 2 ≤ m - 2 by omega,
    show 1 ≤ n - 2 by omega, show 2 ≤ n - 2 by omega] at hcm hcn ⊢
  nlinarith

end CombinedEdgeEdge

end Papers.arxiv_2606_22614
