module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lale Özkahya and Polat Sarıyerli,
"Star Coloring of Hypergraphs", arXiv:2607.06082 (v1), https://arxiv.org/abs/2607.06082v1.
Original paper copyright (c) 2026 Lale Özkahya and Polat Sarıyerli, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2607_06082.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monochromatic Block Partitioning and Edge-Disjoint Balanced Triangle Packing

This module develops the two combinatorial counting ingredients of Lemma 8
in Section 3.2 of Özkahya and Sarıyerli, *"Star Coloring of Hypergraphs"* (`arXiv:2607.06082v1`):

1. **Color-class `(a, b)`-partitioning**: partitioning any
   `x`-coloring (`x ≤ n / r`, `n ≥ 2000 * r`) into `u` pairs `(X_j, Y_k)` of pairwise disjoint
   monochromatic subsets of cardinalities `a = partSizeLeft r` and `b = partSizeRight r` with
   `n ^ 2 / (200 * r ^ 2) ≤ u ^ 2`.
2. **Edge-disjoint balanced triangle packing**: constructing `t ≥ (1 / 12) * (3 / 2) ^ r`
edge-disjoint
   balanced triangles on `a + b = (3 * r + 1) / 2` vertices whose hyperedges each cross between the
   `a`-side and `b`-side (explicitly avoiding `{2, 3, 4}` at `r = 3`).
3. **Combined global block packing**: producing at least
   `(n ^ 2 / r ^ 2) * (3 ^ (r - 1) / (25 * 2 ^ (r + 5)))` edge-disjoint hyperedge triples in
   `completeUniform r n`, each forming an at-most-bicolored balanced triangle under the given
   coloring.

## Main declarations

- `Papers.arxiv_2607_06082.partSizeLeft`, `Papers.arxiv_2607_06082.partSizeRight`:
  block sizes `a` and `b` summing to `(3 * r + 1) / 2`.
- `Papers.arxiv_2607_06082.exists_disjoint_monochromatic_part_pairs`: color-class `(a, b)`
  partitioning with `n ^ 2 / (200 * r ^ 2) ≤ u ^ 2`.
- `Papers.arxiv_2607_06082.exists_balancedTriangle_packing`: edge-disjoint balanced triangle
  packing on `partSizeLeft r + partSizeRight r` vertices crossing both parts.
- `Papers.arxiv_2607_06082.exists_disjoint_bicolored_balancedTriangle_blocks`: combined global
  edge-disjoint packing of at-most-bicolored balanced triangles.

## Source correspondence

- Section 3.2, Eq. (10) and Eq. (12) (`submission_arxiv2026.tex:354, 373`):
  `partSizeLeft`, `partSizeRight`, `exists_disjoint_monochromatic_part_pairs`,
  `exists_balancedTriangle_packing`, `exists_disjoint_bicolored_balancedTriangle_blocks`.

## Formalization Notes

In Section 3.2 (lines 331 and 347), the case split between `a ≠ b` (`b = a + 1`) and `a = b` is
described by parity of `r` (`r` odd vs `r` even); in fact `a = b` holds when `r % 4 ∈ {0, 1}` and
`b = a + 1` holds when `r % 4 ∈ {2, 3}`. Moreover, at `r = 3`, `b = 3 = r`, so cross-pair
edge-disjointness requires avoiding the single `3`-subset on the `b`-side, handled explicitly here.
In line 372, each `r`-edge lies in `3 * (r + 1) / 4 * choose r ((r + 1) / 2)` balanced triangles
when `r` is odd, which is bounded above by `(r + 1) * choose r ((r + 1) / 2)`.
-/

public section

namespace Papers.arxiv_2607_06082

open Hypergraph
open scoped Finset

/-! ### 1. Color-class `(a, b)`-partitioning -/

section ColorClassPartitioning

/-- Left block size `a = ⌊(3 * r + 1) / 4⌋` for balanced triangle vertex partitioning. -/
def partSizeLeft (r : ℕ) : ℕ := ((3 * r + 1) / 2) / 2

lemma partSizeLeft_def (r : ℕ) : partSizeLeft r = ((3 * r + 1) / 2) / 2 := (rfl)

/-- Right block size `b = ⌈((3 * r + 1) / 2) / 2⌉` for balanced triangle vertex partitioning. -/
def partSizeRight (r : ℕ) : ℕ := (3 * r + 1) / 2 - partSizeLeft r

lemma partSizeRight_def (r : ℕ) : partSizeRight r = (3 * r + 1) / 2 - partSizeLeft r := (rfl)

private lemma partSizeLeft_eq_div_four (r : ℕ) : partSizeLeft r = (3 * r + 1) / 4 := by
  rw [partSizeLeft_def, Nat.div_div_eq_div_mul]

/-- The two block sizes sum to `(3 * r + 1) / 2`. -/
@[simp]
theorem partSizeLeft_add_partSizeRight (r : ℕ) :
    partSizeLeft r + partSizeRight r = (3 * r + 1) / 2 := by
  rw [partSizeRight_def, partSizeLeft_eq_div_four]; omega

/-- `partSizeLeft r` is always at most `partSizeRight r`. -/
theorem partSizeLeft_le_partSizeRight (r : ℕ) : partSizeLeft r ≤ partSizeRight r := by
  rw [partSizeRight_def, partSizeLeft_eq_div_four]; omega

/-- `partSizeRight r` exceeds `partSizeLeft r` by at most `1`. -/
theorem partSizeRight_le_partSizeLeft_add_one (r : ℕ) :
    partSizeRight r ≤ partSizeLeft r + 1 := by
  rw [partSizeRight_def, partSizeLeft_eq_div_four]; omega

/-- Equality `partSizeLeft r = partSizeRight r` holds iff `r % 4 = 0 ∨ r % 4 = 1`. -/
theorem partSizeLeft_eq_partSizeRight_iff (r : ℕ) :
    partSizeLeft r = partSizeRight r ↔ r % 4 = 0 ∨ r % 4 = 1 := by
  rw [partSizeRight_def, partSizeLeft_eq_div_four]
  obtain ⟨q, r4, rfl, hr4⟩ : ∃ q r4, r = 4 * q + r4 ∧ r4 < 4 :=
    ⟨r / 4, r % 4, (Nat.div_add_mod r 4).symm, Nat.mod_lt r (by decide)⟩
  interval_cases r4 <;> omega

/-- Strict gap `partSizeRight r = partSizeLeft r + 1` holds iff `r % 4 = 2 ∨ r % 4 = 3`. -/
theorem partSizeRight_eq_partSizeLeft_add_one_iff (r : ℕ) :
    partSizeRight r = partSizeLeft r + 1 ↔ r % 4 = 2 ∨ r % 4 = 3 := by
  rw [partSizeRight_def, partSizeLeft_eq_div_four]
  obtain ⟨q, r4, rfl, hr4⟩ : ∃ q r4, r = 4 * q + r4 ∧ r4 < 4 :=
    ⟨r / 4, r % 4, (Nat.div_add_mod r 4).symm, Nat.mod_lt r (by decide)⟩
  interval_cases r4 <;> omega

/-- `partSizeLeft r ≤ (3 * r + 1) / 4`. -/
theorem partSizeLeft_le_div_four (r : ℕ) : partSizeLeft r ≤ (3 * r + 1) / 4 :=
  (partSizeLeft_eq_div_four r).le

/-- For `4 ≤ r`, `partSizeRight r < r`. -/
theorem partSizeRight_lt_of_four_le {r : ℕ} (hr : 4 ≤ r) : partSizeRight r < r := by
  rw [partSizeRight_def, partSizeLeft_eq_div_four]
  obtain ⟨q, r4, rfl, hr4⟩ : ∃ q r4, r = 4 * q + r4 ∧ r4 < 4 :=
    ⟨r / 4, r % 4, (Nat.div_add_mod r 4).symm, Nat.mod_lt r (by decide)⟩
  interval_cases r4 <;> omega

private lemma extract_uniform_disjoint {α : Type*} (m a : ℕ) :
    ∀ (S : Finset α), m * a ≤ #S →
      ∃ P : Fin m → Finset α,
        Pairwise (fun i₁ i₂ ↦ Disjoint (P i₁) (P i₂)) ∧ ∀ i, P i ⊆ S ∧ #(P i) = a := by
  induction m with
  | zero => intro _ _; exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    intro S hle
    classical
    obtain ⟨A, hAS, hAc⟩ := Finset.exists_subset_card_eq (show a ≤ #S by nlinarith)
    obtain ⟨P, hP_disj, hP_sub⟩ := ih (S \ A) (by
      rw [Finset.card_sdiff_of_subset hAS, hAc]
      exact Nat.le_sub_of_add_le (by linarith [show (m + 1) * a = m * a + a by ring]))
    refine ⟨Fin.cons A P, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · refine Fin.cases (fun j hij ↦ ?_) (fun i j hij ↦ ?_) i j hij
      · refine Fin.cases (fun hij ↦ absurd rfl hij) (fun j _ ↦ ?_) j hij
        exact Finset.disjoint_left.mpr fun x hxA hxf ↦
          (Finset.mem_sdiff.mp ((hP_sub j).1 hxf)).2 hxA
      · refine Fin.cases (fun _ ↦ ?_) (fun j hij ↦ ?_) j hij
        · exact (Finset.disjoint_left.mpr fun x hxA hxf ↦
            (Finset.mem_sdiff.mp ((hP_sub i).1 hxf)).2 hxA).symm
        · exact hP_disj (fun h ↦ hij (congrArg Fin.succ h))
    · exact Fin.cases ⟨hAS, hAc⟩ (fun j ↦ ⟨(hP_sub j).1.trans Finset.sdiff_subset, (hP_sub j).2⟩) i

private lemma extract_pair_families_of_le {α : Type*} {S : Finset α}
    {m k a b : ℕ} (hle : m * a + k * b ≤ #S) :
    ∃ (P : Fin m → Finset α) (Q : Fin k → Finset α),
      Pairwise (fun i₁ i₂ ↦ Disjoint (P i₁) (P i₂)) ∧
      Pairwise (fun j₁ j₂ ↦ Disjoint (Q j₁) (Q j₂)) ∧
      (∀ i j, Disjoint (P i) (Q j)) ∧
      (∀ i, P i ⊆ S ∧ #(P i) = a) ∧ (∀ j, Q j ⊆ S ∧ #(Q j) = b) := by
  classical
  obtain ⟨P, hP_disj, hP_sub⟩ := extract_uniform_disjoint m a S (by omega)
  let U : Finset α := Finset.univ.biUnion P
  have hU_sub : U ⊆ S := Finset.biUnion_subset.mpr fun i _ ↦ (hP_sub i).1
  have hU_card : #U ≤ m * a := by
    calc #U ≤ ∑ i : Fin m, #(P i) := Finset.card_biUnion_le
      _ = ∑ _ : Fin m, a := Finset.sum_congr rfl fun i _ ↦ (hP_sub i).2
      _ = m * a := by simp
  obtain ⟨Q, hQ_disj, hQ_sub⟩ := extract_uniform_disjoint k b (S \ U) (by
    rw [Finset.card_sdiff_of_subset hU_sub]; omega)
  refine ⟨P, Q, hP_disj, hQ_disj, fun i j ↦ ?_, hP_sub,
    fun j ↦ ⟨(hQ_sub j).1.trans Finset.sdiff_subset, (hQ_sub j).2⟩⟩
  exact Finset.disjoint_left.mpr fun x hxP hxQ ↦
    (Finset.mem_sdiff.mp ((hQ_sub j).1 hxQ)).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hxP⟩)

private lemma leftover_balanced_counts {a b x : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hba : b ≤ a + 1)
    (s : Fin x → ℕ) :
    ∃ nX nY : Fin x → ℕ,
      (∀ i, nX i * a + nY i * b ≤ s i) ∧
      ∑ i, nX i = ∑ i, nY i ∧
      ∑ i, s i ≤ (∑ i, nX i) * (a + b) + (x + 1) * a := by
  classical
  let q : Fin x → ℕ := fun i ↦ s i / (a + b)
  let l : Fin x → ℕ := fun i ↦ s i % (a + b)
  have hsl : ∀ i, s i = q i * (a + b) + l i := fun i ↦ by
    simpa [q, l, Nat.mul_comm] using (Nat.div_add_mod (s i) (a + b)).symm
  have hlt : ∀ i, l i < a + b := fun i ↦ Nat.mod_lt (s i) (by omega)
  let SA : Finset (Fin x) := Finset.univ.filter fun i ↦ a ≤ l i ∧ l i < b
  let SB : Finset (Fin x) := Finset.univ.filter fun i ↦ b ≤ l i
  have hdisjAB : Disjoint SA SB := Finset.disjoint_left.mpr fun i hA hB ↦ by
    have := (Finset.mem_filter.mp hA).2.2; have := (Finset.mem_filter.mp hB).2; omega
  obtain ⟨dX, dY, hd_le, hd_sum, hd_rem⟩ :
      ∃ dX dY : Fin x → ℕ,
        (∀ i, dX i * a + dY i * b ≤ l i) ∧
        ∑ i, dX i = ∑ i, dY i ∧
        ∑ i, (l i - (dX i * a + dY i * b)) ≤ (x + 1) * a := by
    by_cases hk : #SB ≤ #SA
    · obtain ⟨A₀, hA₀_sub, hA₀_card⟩ := Finset.exists_subset_card_eq hk
      let dX : Fin x → ℕ := fun i ↦ if i ∈ A₀ then 1 else 0
      let dY : Fin x → ℕ := fun i ↦ if i ∈ SB then 1 else 0
      refine ⟨dX, dY, fun i ↦ ?_, by simp [dX, dY, hA₀_card], ?_⟩
      · by_cases hiA : i ∈ A₀
        · have hiSA := hA₀_sub hiA
          have hiSB : i ∉ SB := Finset.disjoint_left.mp hdisjAB hiSA
          have := (Finset.mem_filter.mp hiSA).2.1; simp [dX, dY, hiA, hiSB, this]
        · by_cases hiSB : i ∈ SB
          · have := (Finset.mem_filter.mp hiSB).2; simp [dX, dY, hiA, hiSB, this]
          · simp [dX, dY, hiA, hiSB]
      · have hbound : ∀ i : Fin x, l i - (dX i * a + dY i * b) ≤ a := fun i ↦ by
          have hli := hlt i
          by_cases hiA : i ∈ A₀
          · have hiSA := hA₀_sub hiA
            have hiSB : i ∉ SB := Finset.disjoint_left.mp hdisjAB hiSA
            have := (Finset.mem_filter.mp hiSA).2
            simp only [dX, dY, hiA, hiSB, ↓reduceIte, one_mul, zero_mul, add_zero]; omega
          · by_cases hiSB : i ∈ SB
            · have := (Finset.mem_filter.mp hiSB).2
              simp only [dX, dY, hiA, hiSB, ↓reduceIte, zero_mul, one_mul, zero_add]; omega
            · by_cases hiSA : i ∈ SA
              · have := (Finset.mem_filter.mp hiSA).2
                simp only [dX, dY, hiA, hiSB, ↓reduceIte, zero_mul, add_zero, tsub_zero]; omega
              · simp only [SA, SB, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
                  not_lt, not_le] at hiSA hiSB
                simp only [dX, dY, hiA, ↓reduceIte, zero_mul]; omega
        calc ∑ i, (l i - (dX i * a + dY i * b))
            ≤ ∑ _i : Fin x, a := Finset.sum_le_sum fun i _ ↦ hbound i
          _ = x * a := by simp
          _ ≤ (x + 1) * a := Nat.mul_le_mul_right a (Nat.le_succ x)
    · have hklt : #SA < #SB := Nat.lt_of_not_ge hk
      set t : ℕ := (#SA + #SB) / 2
      obtain ⟨BX, hBX_sub, hBX_card⟩ := Finset.exists_subset_card_eq (show t - #SA ≤ #SB by omega)
      obtain ⟨BY, hBY_sub, hBY_card⟩ := Finset.exists_subset_card_eq
        (show t ≤ #(SB \ BX) by rw [Finset.card_sdiff_of_subset hBX_sub, hBX_card]; omega)
      have hdisj_XY : Disjoint BX BY := Finset.disjoint_left.mpr fun i hiX hiY ↦
        (Finset.mem_sdiff.mp (hBY_sub hiY)).2 hiX
      have hdisj_AX : Disjoint SA BX := hdisjAB.mono_right hBX_sub
      have hdisj_AY : Disjoint SA BY := hdisjAB.mono_right (hBY_sub.trans Finset.sdiff_subset)
      let dX : Fin x → ℕ := fun i ↦ if i ∈ SA ∪ BX then 1 else 0
      let dY : Fin x → ℕ := fun i ↦ if i ∈ BY then 1 else 0
      refine ⟨dX, dY, fun i ↦ ?_, ?_, ?_⟩
      · by_cases hiX : i ∈ SA ∪ BX
        · have hiY : i ∉ BY := (Finset.mem_union.mp hiX).elim
            (Finset.disjoint_left.mp hdisj_AY ·) (Finset.disjoint_left.mp hdisj_XY ·)
          have ha_le : a ≤ l i := (Finset.mem_union.mp hiX).elim
            (fun h ↦ (Finset.mem_filter.mp h).2.1)
            (fun h ↦ hab.trans (Finset.mem_filter.mp (hBX_sub h)).2)
          simp only [dX, dY, hiX, hiY, ↓reduceIte, one_mul, zero_mul, add_zero, ha_le]
        · by_cases hiY : i ∈ BY
          · have hb_le := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hBY_sub hiY)).1).2
            simp only [dX, dY, hiX, hiY, ↓reduceIte, zero_mul, one_mul, zero_add, hb_le]
          · simp only [dX, dY, hiX, hiY, ↓reduceIte, zero_mul, add_zero, Nat.zero_le]
      · simp only [dX, dY, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
          Finset.univ_inter, Finset.card_union_of_disjoint hdisj_AX, hBX_card, hBY_card]; omega
      · let remB : Finset (Fin x) := SB \ (BX ∪ BY)
        have hrem_card : #remB ≤ 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.union_subset hBX_sub
            (hBY_sub.trans Finset.sdiff_subset)), Finset.card_union_of_disjoint hdisj_XY,
            hBX_card, hBY_card]; omega
        have hbound : ∀ i : Fin x,
            l i - (dX i * a + dY i * b) ≤ a + if i ∈ remB then a else 0 := fun i ↦ by
          have hli := hlt i
          by_cases hiRem : i ∈ remB
          · simp only [hiRem, ↓reduceIte]; omega
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiRem, add_zero]
            by_cases hiA : i ∈ SA
            · have hiX : i ∈ SA ∪ BX := Finset.mem_union_left BX hiA
              have hiY : i ∉ BY := Finset.disjoint_left.mp hdisj_AY hiA
              have := (Finset.mem_filter.mp hiA).2
              simp only [dX, dY, hiX, hiY, ↓reduceIte, one_mul, zero_mul, add_zero]; omega
            · by_cases hiBX : i ∈ BX
              · have hiX : i ∈ SA ∪ BX := Finset.mem_union_right SA hiBX
                have hiY : i ∉ BY := Finset.disjoint_left.mp hdisj_XY hiBX
                simp only [dX, dY, hiX, hiY, ↓reduceIte, one_mul, zero_mul, add_zero]; omega
              · by_cases hiBY : i ∈ BY
                · have hiX : i ∉ SA ∪ BX := by simp [hiA, hiBX]
                  have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hBY_sub hiBY)).1).2
                  simp only [dX, dY, hiX, hiBY, ↓reduceIte, zero_mul, one_mul, zero_add]; omega
                · have hiSB : i ∉ SB :=
                    fun h ↦ hiRem (Finset.mem_sdiff.mpr ⟨h, by simp [hiBX, hiBY]⟩)
                  have hiX : i ∉ SA ∪ BX := by simp [hiA, hiBX]
                  simp only [SA, SB, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
                    not_lt, not_le] at hiA hiSB
                  simp only [dX, dY, hiX, hiBY, ↓reduceIte, zero_mul, add_zero, tsub_zero]; omega
        calc ∑ i, (l i - (dX i * a + dY i * b))
            ≤ ∑ i, (a + if i ∈ remB then a else 0) := Finset.sum_le_sum fun i _ ↦ hbound i
          _ = x * a + #remB * a := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
                ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                Finset.sum_const, smul_eq_mul]
          _ ≤ x * a + 1 * a := Nat.add_le_add_left (Nat.mul_le_mul_right a hrem_card) _
          _ = (x + 1) * a := by ring
  refine ⟨fun i ↦ q i + dX i, fun i ↦ q i + dY i, fun i ↦ ?_, ?_, ?_⟩
  · have hmul : (q i + dX i) * a + (q i + dY i) * b = q i * (a + b) + (dX i * a + dY i * b) := by
      ring
    rw [hmul, hsl i]; exact Nat.add_le_add_left (hd_le i) _
  · simp only [Finset.sum_add_distrib, hd_sum]
  · have hsum_diff : ∑ i, s i = ∑ i, (q i * (a + b) + l i) := Finset.sum_congr rfl fun i _ ↦ hsl i
    have hsum_rem : ∑ i, l i ≤ ∑ i, (dX i * a + dY i * b) + (x + 1) * a := by
      calc ∑ i, l i ≤ ∑ i, ((dX i * a + dY i * b) + (l i - (dX i * a + dY i * b))) :=
            Finset.sum_le_sum fun i _ ↦ by have := hd_le i; omega
        _ = ∑ i, (dX i * a + dY i * b) + ∑ i, (l i - (dX i * a + dY i * b)) :=
            Finset.sum_add_distrib
        _ ≤ ∑ i, (dX i * a + dY i * b) + (x + 1) * a := Nat.add_le_add_left hd_rem _
    have hsum_d : ∑ i, (dX i * a + dY i * b) = (∑ i, dX i) * (a + b) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hd_sum, mul_add]
    rw [hsum_diff, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib, add_mul]
    linarith [hsum_rem, hsum_d]

/-- **Color-class `(a, b)`-partitioning**: given `3 ≤ r`, `n ≥ 2000 * r`, `x ≤ n / r`, and an
`x`-coloring `c : Fin n → ℕ`, there exist `u : ℕ` and `2 * u` pairwise disjoint monochromatic
finsets `X j` (cardinality `partSizeLeft r`) and `Y k` (cardinality `partSizeRight r`) satisfying
`(n : ℝ) ^ 2 / (200 * (r : ℝ) ^ 2) ≤ (u : ℝ) ^ 2`. -/
theorem exists_disjoint_monochromatic_part_pairs {r n x : ℕ} (hr : 3 ≤ r) (hn : 2000 * r ≤ n)
    (hx : x ≤ n / r) {c : Fin n → ℕ} (hc : ∀ v, c v < x) :
    ∃ (u : ℕ) (X Y : Fin u → Finset (Fin n)),
      Pairwise (fun j₁ j₂ ↦ Disjoint (X j₁) (X j₂)) ∧
      Pairwise (fun k₁ k₂ ↦ Disjoint (Y k₁) (Y k₂)) ∧
      (∀ j k, Disjoint (X j) (Y k)) ∧
      (∀ j, #(X j) = partSizeLeft r ∧ ∃ col, ∀ v ∈ X j, c v = col) ∧
      (∀ k, #(Y k) = partSizeRight r ∧ ∃ col, ∀ v ∈ Y k, c v = col) ∧
      (n : ℝ) ^ 2 / (200 * (r : ℝ) ^ 2) ≤ (u : ℝ) ^ 2 := by
  classical
  set a : ℕ := partSizeLeft r
  set b : ℕ := partSizeRight r
  have ha1 : 1 ≤ a := by rw [show a = partSizeLeft r from rfl, partSizeLeft_eq_div_four]; omega
  let V : Fin x → Finset (Fin n) := fun i ↦ Finset.univ.filter fun v ↦ c v = i.val
  have hV_disj : Pairwise (fun i₁ i₂ ↦ Disjoint (V i₁) (V i₂)) := fun i₁ i₂ hne ↦
    Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne (Fin.ext (by
      have := (Finset.mem_filter.mp hv₁).2; have := (Finset.mem_filter.mp hv₂).2; omega))
  have hV_sum : ∑ i : Fin x, #(V i) = n := by
    have hpart : (Finset.univ : Finset (Fin n)) = Finset.univ.biUnion V := by
      ext v; simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
      exact ⟨⟨c v, hc v⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
    rw [← Finset.card_biUnion fun i _ j _ hne ↦ hV_disj hne, ← hpart, Finset.card_fin]
  obtain ⟨nX, nY, hn_le, hn_sum, hn_ub⟩ := leftover_balanced_counts ha1
    (partSizeLeft_le_partSizeRight r) (partSizeRight_le_partSizeLeft_add_one r) (fun i ↦ #(V i))
  set u : ℕ := ∑ i : Fin x, nX i
  choose P Q hP_disj hQ_disj hPQ_disj hP_sub hQ_sub using
    fun i : Fin x ↦ extract_pair_families_of_le (hn_le i)
  let eqX : Fin u ≃ Σ i : Fin x, Fin (nX i) :=
    (finCongr (by simp [u])).trans (Fintype.equivFin _).symm
  let eqY : Fin u ≃ Σ i : Fin x, Fin (nY i) :=
    (finCongr (by simp [u, hn_sum])).trans (Fintype.equivFin _).symm
  let X : Fin u → Finset (Fin n) := fun j ↦ P (eqX j).1 (eqX j).2
  let Y : Fin u → Finset (Fin n) := fun k ↦ Q (eqY k).1 (eqY k).2
  refine ⟨u, X, Y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j₁ j₂ hne; dsimp only [X]
    rcases hx1 : eqX j₁ with ⟨i₁, p₁⟩; rcases hx2 : eqX j₂ with ⟨i₂, p₂⟩
    by_cases hi : i₁ = i₂
    · subst hi; exact hP_disj i₁ fun heq ↦ by
        dsimp only at heq; subst heq; exact hne (eqX.injective (hx1.trans hx2.symm))
    · exact (hV_disj hi).mono (hP_sub i₁ p₁).1 (hP_sub i₂ p₂).1
  · intro k₁ k₂ hne; dsimp only [Y]
    rcases hy1 : eqY k₁ with ⟨i₁, q₁⟩; rcases hy2 : eqY k₂ with ⟨i₂, q₂⟩
    by_cases hi : i₁ = i₂
    · subst hi; exact hQ_disj i₁ fun heq ↦ by
        dsimp only at heq; subst heq; exact hne (eqY.injective (hy1.trans hy2.symm))
    · exact (hV_disj hi).mono (hQ_sub i₁ q₁).1 (hQ_sub i₂ q₂).1
  · intro j k; dsimp only [X, Y]
    rcases eqX j with ⟨i₁, p⟩; rcases eqY k with ⟨i₂, q⟩
    by_cases hi : i₁ = i₂
    · subst hi; exact hPQ_disj i₁ p q
    · exact (hV_disj hi).mono (hP_sub i₁ p).1 (hQ_sub i₂ q).1
  · exact fun j ↦ ⟨(hP_sub _ _).2, (eqX j).1.val,
      fun v hv ↦ (Finset.mem_filter.mp ((hP_sub _ _).1 hv)).2⟩
  · exact fun k ↦ ⟨(hQ_sub _ _).2, (eqY k).1.val,
      fun v hv ↦ (Finset.mem_filter.mp ((hQ_sub _ _).1 hv)).2⟩
  · have hxr : x * r ≤ n := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mp hx
    have h2ab : 2 * (a + b) ≤ 3 * r + 1 := by
      have := partSizeLeft_add_partSizeRight r; dsimp only [a, b]; omega
    have h4a : 4 * a ≤ 3 * r + 1 := by
      have := partSizeLeft_le_div_four r; dsimp only [a]; omega
    have hn_le1 : n ≤ u * (a + b) + (x + 1) * a := hV_sum ▸ hn_ub
    have hn_le2 : 4 * r * n ≤ 2 * r * (3 * r + 1) * u + (n + r) * (3 * r + 1) := by
      calc 4 * r * n ≤ 4 * r * (u * (a + b) + (x + 1) * a) := Nat.mul_le_mul_left _ hn_le1
        _ = 2 * r * (2 * (a + b)) * u + (x * r + r) * (4 * a) := by ring
        _ ≤ 2 * r * (3 * r + 1) * u + (n + r) * (3 * r + 1) := Nat.add_le_add
            (Nat.mul_le_mul_right u (Nat.mul_le_mul_left (2 * r) h2ab))
            (Nat.mul_le_mul (Nat.add_le_add_right hxr r) h4a)
    have hr1 : 1 ≤ r := by omega
    have h3r1 : 3 * r + 1 ≤ 5 * (r - 1) := by omega
    have hmul_sub : n * (r - 1) ≤ (2 * r * u + r) * (3 * r + 1) := by
      have h4rn : 4 * r * n = n * (3 * r + 1) + n * (r - 1) := by zify [hr1]; ring
      nlinarith [hn_le2, h4rn]
    have hcancel : n * (r - 1) ≤ (10 * r * u + 5 * r) * (r - 1) := by
      calc n * (r - 1) ≤ (2 * r * u + r) * (3 * r + 1) := hmul_sub
        _ ≤ (2 * r * u + r) * (5 * (r - 1)) := Nat.mul_le_mul_left _ h3r1
        _ = (10 * r * u + 5 * r) * (r - 1) := by ring
    have hn_lin : n ≤ 10 * r * u + 5 * r := Nat.le_of_mul_le_mul_right hcancel (by omega)
    have hn_scaled : 399 * n ≤ 4000 * r * u := by nlinarith [hn_lin, hn]
    have hsq_nat : n ^ 2 ≤ 200 * r ^ 2 * u ^ 2 := by
      have h1 : (399 * n) ^ 2 ≤ (4000 * r * u) ^ 2 := Nat.pow_le_pow_left hn_scaled 2
      have h2 : 16000000 * n ^ 2 ≤ 200 * (399 * n) ^ 2 := by nlinarith
      have h3 : 200 * (4000 * r * u) ^ 2 = 16000000 * (200 * r ^ 2 * u ^ 2) := by ring
      nlinarith
    have hsq_real : (n : ℝ) ^ 2 ≤ 200 * (r : ℝ) ^ 2 * (u : ℝ) ^ 2 := by exact_mod_cast hsq_nat
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 200 * (r : ℝ) ^ 2)).mpr (by linarith)

end ColorClassPartitioning

/-! ### 2. Edge-disjoint balanced triangle packing -/

section BalancedTrianglePacking

private lemma pow_three_div_two_le_choose (r : ℕ) :
    3 ^ r ≤ 2 ^ r * ((3 * r + 1) / 2).choose r := by
  set N : ℕ := (3 * r + 1) / 2
  have h2N : 3 * r ≤ 2 * N := by omega
  suffices h : ∀ k ≤ r, 3 ^ k * r.descFactorial k ≤ 2 ^ k * N.descFactorial k by
    have h1 := h r le_rfl
    rw [Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose] at h1
    have hrew : 2 ^ r * (r.factorial * N.choose r) = (2 ^ r * N.choose r) * r.factorial := by ring
    exact Nat.le_of_mul_le_mul_right (hrew ▸ h1) (Nat.factorial_pos r)
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    have hk' : k ≤ r := by omega
    have hterm : 3 * (r - k) ≤ 2 * (N - k) := by omega
    calc 3 ^ (k + 1) * ((r - k) * r.descFactorial k)
        = (3 ^ k * r.descFactorial k) * (3 * (r - k)) := by ring
      _ ≤ (2 ^ k * N.descFactorial k) * (2 * (N - k)) := Nat.mul_le_mul (ih hk') hterm
      _ = 2 ^ (k + 1) * ((N - k) * N.descFactorial k) := by ring

private lemma isBalancedTriangle_of_finset_triple {V : Type*} [DecidableEq V] {r : ℕ}
    {T : Finset (Set V)} {E₁ E₂ E₃ : Finset V}
    (hT : T = {(E₁ : Set V), (E₂ : Set V), (E₃ : Set V)})
    (h₁₂ : E₁ ≠ E₂) (h₁₃ : E₁ ≠ E₃) (h₂₃ : E₂ ≠ E₃)
    (hc₁ : #E₁ = r) (hc₂ : #E₂ = r) (hc₃ : #E₃ = r) (hcap : E₁ ∩ E₂ ∩ E₃ = ∅)
    (h₁₂c : #(E₁ ∩ E₂) = r / 2) (h₁₃c : #(E₁ ∩ E₃) = r / 2)
    (h₂₃c : #(E₂ ∩ E₃) = (r + 1) / 2) :
    IsBalancedTriangle
      { vertexSet := ⋃₀ (T : Set (Set V))
        edgeSet := (T : Set (Set V))
        subset_vertexSet_of_mem_edgeSet' := fun _ he ↦ Set.subset_sUnion_of_mem he } r :=
  (isBalancedTriangle_iff).mpr ⟨E₁, E₂, E₃,
    Finset.coe_injective.ne h₁₂, Finset.coe_injective.ne h₁₃, Finset.coe_injective.ne h₂₃,
    E₁.finite_toSet, E₂.finite_toSet, E₃.finite_toSet,
    by simp [hc₁], by simp [hc₂], by simp [hc₃], by simp [hT, Set.union_assoc],
    by simp [hT], by simpa [← Finset.coe_inter] using Finset.coe_eq_empty.mpr hcap,
    by simpa [← Finset.coe_inter] using h₁₂c,
    by simpa [← Finset.coe_inter] using h₁₃c,
    by simpa [← Finset.coe_inter] using h₂₃c⟩

private def IsFinTri (N r : ℕ) (T : Finset (Finset (Fin N))) : Prop :=
  ∃ E₁ ∈ T, ∃ E₂ ∈ T, ∃ E₃ ∈ T,
    T = {E₁, E₂, E₃} ∧ E₁ ≠ E₂ ∧ E₁ ≠ E₃ ∧ E₂ ≠ E₃ ∧
    #E₁ = r ∧ #E₂ = r ∧ #E₃ = r ∧ E₁ ∩ E₂ ∩ E₃ = ∅ ∧
    #(E₁ ∩ E₂) = r / 2 ∧ #(E₁ ∩ E₃) = r / 2 ∧ #(E₂ ∩ E₃) = (r + 1) / 2

private lemma card_sdiff_univ {N : ℕ} (A : Finset (Fin N)) :
    #((Finset.univ : Finset (Fin N)) \ A) = N - #A := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

private lemma sdiff_univ_invol {N : ℕ} (A : Finset (Fin N)) :
    (Finset.univ : Finset (Fin N)) \ ((Finset.univ : Finset (Fin N)) \ A) = A := by
  ext x; simp

private lemma union_eq_univ_of_card {N : ℕ} {A B : Finset (Fin N)}
    (h : N + #(A ∩ B) ≤ #A + #B) : A ∪ B = Finset.univ :=
  Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    have := Finset.card_union_add_card_inter A B; rw [Finset.card_univ, Fintype.card_fin]; omega)

private lemma card_fibers_le {α β : Type*} [DecidableEq β]
    {S : Finset α} {T : Finset β} (f : α → β) (c : ℕ)
    (hfib : ∀ t ∈ T, c ≤ #(S.filter fun x ↦ f x = t)) : c * #T ≤ #S := by
  classical
  have hdisj : (T : Set β).PairwiseDisjoint fun t ↦ S.filter fun x ↦ f x = t :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne (((Finset.mem_filter.mp h₁).2).symm.trans (Finset.mem_filter.mp h₂).2)
  calc c * #T = ∑ _ ∈ T, c := by simp [mul_comm]
    _ ≤ ∑ t ∈ T, #(S.filter fun x ↦ f x = t) := Finset.sum_le_sum hfib
    _ = #(T.biUnion fun t ↦ S.filter fun x ↦ f x = t) := (Finset.card_biUnion hdisj).symm
    _ ≤ #S := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)

private lemma card_le_mul_of_fiber_le {α β : Type*} [DecidableEq β]
    {S : Finset α} {T : Finset β} (f : α → β) (hmap : ∀ x ∈ S, f x ∈ T) (c : ℕ)
    (hfib : ∀ t ∈ T, #(S.filter fun x ↦ f x = t) ≤ c) : #S ≤ c * #T := by
  classical
  have hpart : S = T.biUnion (fun t ↦ S.filter fun x ↦ f x = t) := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hx ↦ ⟨f x, hmap x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
  have hdisj : (T : Set β).PairwiseDisjoint fun t ↦ S.filter fun x ↦ f x = t :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne (((Finset.mem_filter.mp h₁).2).symm.trans (Finset.mem_filter.mp h₂).2)
  calc #S = #(T.biUnion fun t ↦ S.filter fun x ↦ f x = t) := by rw [← hpart]
    _ = ∑ t ∈ T, #(S.filter fun x ↦ f x = t) := Finset.card_biUnion hdisj
    _ ≤ ∑ _ ∈ T, c := Finset.sum_le_sum hfib
    _ = c * #T := by simp [mul_comm]

private lemma even_double_count {k r N : ℕ} (hk : 2 ≤ k) (hr : r = 2 * k) (hN : N = 3 * k)
    [DecidablePred (IsFinTri N r)] :
    let U : Finset (Fin N) := Finset.univ
    let ℰ := U.powersetCard r
    let ℬ := (ℰ.powersetCard 3).filter (fun T ↦ IsFinTri N r T)
    N.choose r * r.choose k ≤ 6 * #ℬ ∧
      ∀ e ∈ ℰ, 2 * #(ℬ.filter (fun T ↦ e ∈ T)) ≤ r.choose k := by
  classical
  intro U ℰ ℬ
  have hr_eq : r / 2 = k ∧ (r + 1) / 2 = k := ⟨by omega, by omega⟩
  let P := (U.powersetCard k).sigma fun A₁ ↦ (U \ A₁).powersetCard k
  have hP_card : #P = N.choose r * r.choose k := by
    rw [Finset.card_sigma, Finset.sum_congr rfl fun A₁ h ↦ by
      rw [Finset.card_powersetCard, card_sdiff_univ, (Finset.mem_powersetCard.mp h).2],
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      show N.choose k = N.choose r from by rw [← Nat.choose_symm (by omega)]; congr 1; omega]
    congr 2; omega
  let toTri : (Σ _ : Finset (Fin N), Finset (Fin N)) → Finset (Finset (Fin N)) :=
    fun p ↦ {U \ p.1, U \ p.2, p.1 ∪ p.2}
  have hmap : ∀ p ∈ P, toTri p ∈ ℬ := by
    rintro ⟨A₁, A₂⟩ hp
    rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
    rcases hp with ⟨⟨_, hA₁c⟩, ⟨hA₂sub, hA₂c⟩⟩
    have hd : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      (Finset.mem_sdiff.mp (hA₂sub h₂)).2 h₁
    let E₁ := U \ A₁; let E₂ := U \ A₂; let E₃ := A₁ ∪ A₂
    have hc1 : #E₁ = r := by rw [card_sdiff_univ, hA₁c]; omega
    have hc2 : #E₂ = r := by rw [card_sdiff_univ, hA₂c]; omega
    have hc3 : #E₃ = r := by rw [Finset.card_union_of_disjoint hd, hA₁c, hA₂c]; omega
    obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (show 0 < #A₁ by rw [hA₁c]; omega)
    obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp (show 0 < #A₂ by rw [hA₂c]; omega)
    have h₁₂ : E₁ ≠ E₂ := fun h ↦
      (by rw [← h]; simp [E₁, hx₁] : x₁ ∉ E₂)
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hd hx₁⟩)
    have h₁₃ : E₁ ≠ E₃ := fun h ↦
      (Finset.mem_sdiff.mp (h ▸ Finset.mem_union_left _ hx₁ : x₁ ∈ E₁)).2 hx₁
    have h₂₃ : E₂ ≠ E₃ := fun h ↦
      (Finset.mem_sdiff.mp (h ▸ Finset.mem_union_right _ hx₂ : x₂ ∈ E₂)).2 hx₂
    have hcap : E₁ ∩ E₂ ∩ E₃ = ∅ := by ext x; simp [E₁, E₂, E₃, Finset.mem_sdiff]; tauto
    have hi₁₂ : #(E₁ ∩ E₂) = k := by
      have heq : E₁ ∩ E₂ = U \ (A₁ ∪ A₂) := by ext x; simp [E₁, E₂, Finset.mem_sdiff]; tauto
      rw [heq, card_sdiff_univ, Finset.card_union_of_disjoint hd, hA₁c, hA₂c]; omega
    have hi₁₃ : E₁ ∩ E₃ = A₂ := by
      ext x; simp only [E₁, E₃, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨⟨_, h₁⟩, h⟩ ↦ h.resolve_left h₁,
        fun h ↦ ⟨⟨Finset.mem_univ _, Finset.disjoint_right.mp hd h⟩, Or.inr h⟩⟩
    have hi₂₃ : E₂ ∩ E₃ = A₁ := by
      ext x; simp only [E₂, E₃, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨⟨_, h₂⟩, h⟩ ↦ h.resolve_right h₂,
        fun h ↦ ⟨⟨Finset.mem_univ _, Finset.disjoint_left.mp hd h⟩, Or.inl h⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun e he ↦ ?_, ?_⟩,
      ⟨E₁, Finset.mem_insert_self _ _, E₂, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        E₃, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
        rfl, h₁₂, h₁₃, h₂₃, hc1, hc2, hc3, hcap,
        by rw [hi₁₂, hr_eq.1], by rw [hi₁₃, hA₂c, hr_eq.1], by rw [hi₂₃, hA₁c, hr_eq.2]⟩⟩
    · dsimp only [toTri] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;>
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ‹_›⟩
    · rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨h₁₂, h₁₃⟩),
        Finset.card_pair h₂₃]
  have hP_le : #P ≤ 6 * #ℬ := by
    refine card_le_mul_of_fiber_le toTri hmap 6 fun T hT ↦ ?_
    have hT3 : #T = 3 :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (show T ∈ _ from hT)).1).2
    let f : (Σ _ : Finset (Fin N), Finset (Fin N)) → Finset (Fin N) × Finset (Fin N) :=
      fun p ↦ (U \ p.1, U \ p.2)
    have hfinj : Set.InjOn f ((P.filter fun p ↦ toTri p = T) : Set _) := by
      rintro ⟨A₁, A₂⟩ _ ⟨B₁, B₂⟩ _ heq
      dsimp only [f, U] at heq
      have hA : A₁ = B₁ := by
        rw [← sdiff_univ_invol A₁, ← sdiff_univ_invol B₁]
        have h1 := congrArg Prod.fst heq; dsimp only at h1; exact congrArg (Finset.univ \ ·) h1
      have hB : A₂ = B₂ := by
        rw [← sdiff_univ_invol A₂, ← sdiff_univ_invol B₂]
        have h2 := congrArg Prod.snd heq; dsimp only at h2; exact congrArg (Finset.univ \ ·) h2
      subst hA; subst hB; rfl
    have hf_sub : ∀ p ∈ P.filter (fun p ↦ toTri p = T), f p ∈ T.offDiag := by
      rintro ⟨A₁, A₂⟩ hp
      rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_powersetCard,
        Finset.mem_powersetCard] at hp
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < #A₁ by rw [hp.1.1.2]; omega)
      have hd : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
        (Finset.mem_sdiff.mp (hp.1.2.1 h₂)).2 h₁
      have hne : U \ A₁ ≠ U \ A₂ := fun h ↦
        (Finset.mem_sdiff.mp (h ▸ Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, Finset.disjoint_left.mp hd hx⟩ : x ∈ U \ A₁)).2 hx
      exact Finset.mem_offDiag.mpr ⟨hp.2 ▸ Finset.mem_insert_self _ _,
        hp.2 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hne⟩
    exact (Finset.card_le_card_of_injOn f hf_sub hfinj).trans_eq (by rw [Finset.offDiag_card, hT3])
  refine ⟨hP_card ▸ hP_le, fun e he ↦ ?_⟩
  rw [Finset.mem_powersetCard] at he
  let g : Finset (Fin N) → Finset (Finset (Fin N)) := fun A ↦ {e, U \ A, U \ (e \ A)}
  refine (card_fibers_le (S := e.powersetCard k) g 2 fun T hT ↦ ?_).trans_eq
    (by rw [Finset.card_powersetCard, he.2])
  rw [Finset.mem_filter] at hT
  obtain ⟨E₁, -, E₂, -, E₃, -, hTeq, h₁₂, h₁₃, h₂₃, hc₁, hc₂, hc₃, hcap, h₁₂c, h₁₃c, h₂₃c⟩ :=
    (Finset.mem_filter.mp (show T ∈ _ from hT.1)).2
  have hrole : ∀ A B C : Finset (Fin N), T = {A, B, C} → A = e → B ≠ C → #B = r → #C = r →
      A ∩ B ∩ C = ∅ → #(A ∩ B) = k → #(A ∩ C) = k → #(B ∩ C) = k →
      2 ≤ #((e.powersetCard k).filter fun S ↦ g S = T) := by
    rintro A B C rfl rfl hBC hBc hCc hABC hiAB hiAC hiBC
    let S₁ := U \ B; let S₂ := U \ C
    have hS₁c : #S₁ = k := by rw [card_sdiff_univ, hBc]; omega
    have hS₂c : #S₂ = k := by rw [card_sdiff_univ, hCc]; omega
    have hABu : A ∪ B = U := union_eq_univ_of_card (by
      have h1 := Finset.card_union_add_card_inter A B; rw [he.2, hBc, hiAB] at h1; omega)
    have hACu : A ∪ C = U := union_eq_univ_of_card (by
      have h1 := Finset.card_union_add_card_inter A C; rw [he.2, hCc, hiAC] at h1; omega)
    have hS₁e : S₁ ⊆ A := fun x hx ↦
      (Finset.mem_union.mp (hABu ▸ Finset.mem_univ x)).resolve_right (Finset.mem_sdiff.mp hx).2
    have hS₂e : S₂ ⊆ A := fun x hx ↦
      (Finset.mem_union.mp (hACu ▸ Finset.mem_univ x)).resolve_right (Finset.mem_sdiff.mp hx).2
    have hS₁₂ : A \ S₁ = S₂ := Finset.eq_of_subset_of_card_le (fun x hx ↦ by
      rw [Finset.mem_sdiff] at hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxC ↦ ?_⟩
      have hxB : x ∈ B := by simpa [S₁, U] using hx.2
      exact Finset.notMem_empty x
        (hABC ▸ Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hx.1, hxB⟩, hxC⟩))
      (by rw [Finset.card_sdiff_of_subset hS₁e, he.2, hS₁c, hS₂c]; omega)
    have hS₂₁ : A \ S₂ = S₁ := Finset.eq_of_subset_of_card_le (fun x hx ↦ by
      rw [Finset.mem_sdiff] at hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxB ↦ ?_⟩
      have hxC : x ∈ C := by simpa [S₂, U] using hx.2
      exact Finset.notMem_empty x
        (hABC ▸ Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hx.1, hxB⟩, hxC⟩))
      (by rw [Finset.card_sdiff_of_subset hS₂e, he.2, hS₂c, hS₁c]; omega)
    have hneS : S₁ ≠ S₂ := fun h ↦ hBC (by
      have h' : U \ B = U \ C := h
      rw [← sdiff_univ_invol B, ← sdiff_univ_invol C]
      exact congrArg (U \ ·) h')
    have hg₁ : g S₁ = {A, B, C} := by
      dsimp only [g, S₁, S₂]; rw [hS₁₂, sdiff_univ_invol, sdiff_univ_invol]
    have hg₂ : g S₂ = {A, B, C} := by
      dsimp only [g, S₁, S₂]; rw [hS₂₁, sdiff_univ_invol, sdiff_univ_invol]
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hpair : ({S₁, S₂} : Finset (Finset (Fin N))) ⊆
        (A.powersetCard k).filter fun S ↦ g S = {A, B, C} := by
      intro S hS; rcases Finset.mem_insert.mp hS with rfl | hS
      · exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hS₁e, hS₁c⟩, hg₁⟩
      · rw [Finset.mem_singleton] at hS; subst hS
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hS₂e, hS₂c⟩, hg₂⟩
    simpa [Finset.card_pair hneS] using Finset.card_le_card hpair
  rcases Finset.mem_insert.mp (hTeq ▸ hT.2) with he1 | he_mem
  · exact hrole E₁ E₂ E₃ hTeq he1.symm h₂₃ hc₂ hc₃ hcap
      (h₁₂c.trans hr_eq.1) (h₁₃c.trans hr_eq.1) (h₂₃c.trans hr_eq.2)
  · rcases Finset.mem_insert.mp he_mem with he2 | he_mem
    · exact hrole E₂ E₁ E₃
        (by rw [hTeq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
        he2.symm h₁₃ hc₁ hc₃
        (by ext z; have hz := Finset.ext_iff.mp hcap z
            simp only [Finset.mem_inter, Finset.notMem_empty, iff_false] at hz ⊢; tauto)
        (by rw [Finset.inter_comm]; exact h₁₂c.trans hr_eq.1)
        (h₂₃c.trans hr_eq.2) (h₁₃c.trans hr_eq.1)
    · exact hrole E₃ E₁ E₂
        (by rw [hTeq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
        (Finset.mem_singleton.mp he_mem).symm h₁₂ hc₁ hc₂
        (by ext z; have hz := Finset.ext_iff.mp hcap z
            simp only [Finset.mem_inter, Finset.notMem_empty, iff_false] at hz ⊢; tauto)
        (by rw [Finset.inter_comm]; exact h₁₃c.trans hr_eq.1)
        (by rw [Finset.inter_comm]; exact h₂₃c.trans hr_eq.2) (h₁₂c.trans hr_eq.1)

private lemma odd_double_count_first {k r N : ℕ} (hk : 2 ≤ k) (hr : r = 2 * k + 1)
    (hN : N = 3 * k + 2) [DecidablePred (IsFinTri N r)] :
    let U : Finset (Fin N) := Finset.univ
    let ℰ := U.powersetCard r
    let ℬ := (ℰ.powersetCard 3).filter (IsFinTri N r)
    N.choose r * (r.choose (k + 1) * (k + 1)) ≤ 2 * #ℬ := by
  classical
  intro U ℰ ℬ
  have hr_eq : r / 2 = k ∧ (r + 1) / 2 = k + 1 := ⟨by omega, by omega⟩
  let P₁ := (U.powersetCard (k + 1)).sigma fun C₁ ↦ (U \ C₁).powersetCard (k + 1)
  let P := P₁.sigma fun p ↦ p.2
  have hP_card : #P = N.choose r * (r.choose (k + 1) * (k + 1)) := by
    have hP₁ : #P₁ = N.choose r * r.choose (k + 1) := by
      rw [Finset.card_sigma, Finset.sum_congr rfl fun C₁ hC₁ ↦ by
        rw [Finset.card_powersetCard, card_sdiff_univ, (Finset.mem_powersetCard.mp hC₁).2,
          show N - (k + 1) = r by omega],
        Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        show N.choose (k + 1) = N.choose r from by
          rw [← Nat.choose_symm (by omega)]; congr 1; omega]
    have hsum_P : ∑ p ∈ P₁, #p.2 = ∑ _ ∈ P₁, (k + 1) :=
      Finset.sum_congr rfl fun p hp ↦ (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp).2).2
    rw [Finset.card_sigma, hsum_P, Finset.sum_const, smul_eq_mul, hP₁]; ring
  let toTri : (Σ p : (Σ _ : Finset (Fin N), Finset (Fin N)), Fin N) → Finset (Finset (Fin N)) :=
    fun q ↦ {U \ q.1.1, U \ q.1.2, U \ insert q.2 ((U \ q.1.1) \ q.1.2)}
  have hspec : ∀ q ∈ P,
      let C₁ := q.1.1; let C₂ := q.1.2; let C₃ := insert q.2 ((U \ C₁) \ C₂)
      toTri q ∈ ℬ ∧ U \ C₁ ≠ U \ C₂ ∧ U \ C₁ ≠ U \ C₃ ∧ U \ C₂ ≠ U \ C₃ ∧
        #((U \ C₂) ∩ (U \ C₃)) = k + 1 := by
    rintro ⟨⟨C₁, C₂⟩, x⟩ hq
    rw [Finset.mem_sigma, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powersetCard] at hq
    rcases hq with ⟨⟨⟨_, hC₁c⟩, ⟨hC₂sub, hC₂c⟩⟩, hxC₂⟩
    let C₃ := insert x ((U \ C₁) \ C₂)
    have hUC₁ : #(U \ C₁) = r := by rw [card_sdiff_univ, hC₁c]; omega
    have hx_not : x ∉ (U \ C₁) \ C₂ := fun h ↦ (Finset.mem_sdiff.mp h).2 hxC₂
    have hC₃c : #C₃ = k + 1 := by
      rw [Finset.card_insert_of_notMem hx_not, Finset.card_sdiff_of_subset hC₂sub, hUC₁, hC₂c]
      omega
    let E₁ := U \ C₁; let E₂ := U \ C₂; let E₃ := U \ C₃
    have hE₂c : #E₂ = r := by rw [card_sdiff_univ, hC₂c]; omega
    have hE₃c : #E₃ = r := by rw [card_sdiff_univ, hC₃c]; omega
    have hd12 : Disjoint C₁ C₂ := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      (Finset.mem_sdiff.mp (hC₂sub h₂)).2 h₁
    have hxC₁ : x ∉ C₁ := (Finset.mem_sdiff.mp (hC₂sub hxC₂)).2
    have hd13 : Disjoint C₁ C₃ := Finset.disjoint_left.mpr fun z hz₁ hz₃ ↦ by
      rcases Finset.mem_insert.mp hz₃ with rfl | hz
      · exact hxC₁ hz₁
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).2 hz₁
    have hc23 : C₂ ∩ C₃ = {x} := by
      ext z; simp only [C₃, Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff,
        Finset.mem_singleton]
      exact ⟨fun ⟨h₂, h⟩ ↦ h.elim id (fun h' ↦ absurd h₂ h'.2), fun h ↦ ⟨h ▸ hxC₂, Or.inl h⟩⟩
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset hC₂sub, hUC₁, hC₂c]; omega : 0 < #((U \ C₁) \ C₂))
    have hyC₁ : y ∉ C₁ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2
    have hyC₂ : y ∉ C₂ := (Finset.mem_sdiff.mp hy).2
    have hyC₃ : y ∈ C₃ := Finset.mem_insert_of_mem hy
    have h₁₂ : E₁ ≠ E₂ := fun h ↦
      (Finset.mem_sdiff.mp (h ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxC₁⟩ : x ∈ E₂)).2 hxC₂
    have h₁₃ : E₁ ≠ E₃ := fun h ↦
      (Finset.mem_sdiff.mp (h ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyC₁⟩ : y ∈ E₃)).2 hyC₃
    have h₂₃ : E₂ ≠ E₃ := fun h ↦
      (Finset.mem_sdiff.mp (h ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyC₂⟩ : y ∈ E₃)).2 hyC₃
    have hcap : E₁ ∩ E₂ ∩ E₃ = ∅ := by
      ext z; simp only [E₁, E₂, E₃, C₃, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert,
        Finset.notMem_empty, iff_false]
      tauto
    have hi₁₂ : #(E₁ ∩ E₂) = k := by
      have heq : E₁ ∩ E₂ = U \ (C₁ ∪ C₂) := by ext z; simp [E₁, E₂, Finset.mem_sdiff]; tauto
      rw [heq, card_sdiff_univ, Finset.card_union_of_disjoint hd12, hC₁c, hC₂c]; omega
    have hi₁₃ : #(E₁ ∩ E₃) = k := by
      have heq : E₁ ∩ E₃ = U \ (C₁ ∪ C₃) := by ext z; simp [E₁, E₃, Finset.mem_sdiff]; tauto
      rw [heq, card_sdiff_univ, Finset.card_union_of_disjoint hd13, hC₁c, hC₃c]; omega
    have hi₂₃ : #(E₂ ∩ E₃) = k + 1 := by
      have heq : E₂ ∩ E₃ = U \ (C₂ ∪ C₃) := by ext z; simp [E₂, E₃, Finset.mem_sdiff]; tauto
      have hcu := Finset.card_union_add_card_inter C₂ C₃
      rw [hc23, Finset.card_singleton, hC₂c, hC₃c] at hcu
      rw [heq, card_sdiff_univ]; omega
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun e he ↦ ?_, ?_⟩,
      ⟨E₁, Finset.mem_insert_self _ _, E₂, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        E₃, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
        rfl, h₁₂, h₁₃, h₂₃, hUC₁, hE₂c, hE₃c, hcap,
        by rw [hi₁₂, hr_eq.1], by rw [hi₁₃, hr_eq.1], by rw [hi₂₃, hr_eq.2]⟩⟩,
      h₁₂, h₁₃, h₂₃, hi₂₃⟩
    · dsimp only [toTri] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;>
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ‹_›⟩
    · rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨h₁₂, h₁₃⟩),
        Finset.card_pair h₂₃]
  have hP_le : #P ≤ 2 * #ℬ := by
    refine card_le_mul_of_fiber_le toTri (fun q hq ↦ (hspec q hq).1) 2 fun T hT ↦ ?_
    obtain ⟨E₁', _, E₂', _, E₃', _, hTeq, h₁₂', h₁₃', h₂₃', -, -, -, -, hi₁₂', hi₁₃', -⟩ :=
      (Finset.mem_filter.mp (show T ∈ _ from hT)).2
    have huniq : ∀ q ∈ P, toTri q = T → U \ q.1.1 = E₁' := by
      rintro ⟨⟨C₁, C₂⟩, x⟩ hq hto
      obtain ⟨_, h₁₂, h₁₃, h₂₃, hcard⟩ := hspec _ hq
      let E₁ := U \ C₁; let E₂ := U \ C₂; let E₃ := U \ insert x ((U \ C₁) \ C₂)
      have hpair : ∀ {X Y : Finset (Fin N)}, ({E₁, E₂, E₃} : Finset _) = {E₁, X, Y} →
          E₁ ≠ X → E₁ ≠ Y → X ≠ Y → E₂ ∩ E₃ = X ∩ Y := fun {X Y} heq hn1 hn2 _ ↦ by
        have hs : ({E₂, E₃} : Finset _) = {X, Y} := by
          ext Z
          have hZ : Z = E₁ ∨ Z = E₂ ∨ Z = E₃ ↔ Z = E₁ ∨ Z = X ∨ Z = Y := by
            simpa only [Finset.mem_insert, Finset.mem_singleton] using Finset.ext_iff.mp heq Z
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h ↦ h.elim (fun h ↦ (hZ.mp (Or.inr (Or.inl h))).resolve_left (h ▸ h₁₂.symm))
              (fun h ↦ (hZ.mp (Or.inr (Or.inr h))).resolve_left (h ▸ h₁₃.symm)),
            fun h ↦ h.elim (fun h ↦ (hZ.mpr (Or.inr (Or.inl h))).resolve_left (h ▸ hn1.symm))
              (fun h ↦ (hZ.mpr (Or.inr (Or.inr h))).resolve_left (h ▸ hn2.symm))⟩
        have hE₂_mem : E₂ = X ∨ E₂ = Y := by
          simpa only [Finset.mem_insert, Finset.mem_singleton] using
            (Finset.ext_iff.mp hs E₂).mp (by simp)
        have hE₃_mem : E₃ = X ∨ E₃ = Y := by
          simpa only [Finset.mem_insert, Finset.mem_singleton] using
            (Finset.ext_iff.mp hs E₃).mp (by simp)
        rcases hE₂_mem with h2 | h2 <;> rcases hE₃_mem with h3 | h3
        · exact absurd (h2.trans h3.symm) h₂₃
        · rw [h2, h3]
        · rw [h2, h3, Finset.inter_comm]
        · exact absurd (h2.trans h3.symm) h₂₃
      have hset : ({E₁, E₂, E₃} : Finset _) = {E₁', E₂', E₃'} := hto.trans hTeq
      have hE₁_in : E₁ ∈ ({E₁', E₂', E₃'} : Finset _) :=
        hset ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hE₁_in
      rcases hE₁_in with h | h | h
      · exact h
      · have heq := hpair (by
          rw [hset]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> rintro (rfl | rfl | rfl) <;> simp [h])
          (h ▸ h₁₂'.symm) (h ▸ h₂₃') h₁₃'
        rw [heq, hi₁₃', hr_eq.1] at hcard; omega
      · have heq := hpair (by
          rw [hset]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> rintro (rfl | rfl | rfl) <;> simp [h])
          (h ▸ h₁₃'.symm) (h ▸ h₂₃'.symm) h₁₂'
        rw [heq, hi₁₂', hr_eq.1] at hcard; omega
    let g : (Σ p : (Σ _ : Finset (Fin N), Finset (Fin N)), Fin N) → Finset (Fin N) :=
      fun q ↦ U \ q.1.2
    have hginj : Set.InjOn g ((P.filter fun q ↦ toTri q = T) : Set _) := by
      rintro ⟨⟨C₁, C₂⟩, x₁⟩ hq₁ ⟨⟨C₁', C₂'⟩, x₂⟩ hq₂ heqg
      rw [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
      have hC₁ : C₁ = C₁' := by
        rw [← sdiff_univ_invol C₁, ← sdiff_univ_invol C₁']
        exact congrArg (U \ ·) ((huniq _ hq₁.1 hq₁.2).trans (huniq _ hq₂.1 hq₂.2).symm)
      have hC₂ : C₂ = C₂' := by
        rw [← sdiff_univ_invol C₂, ← sdiff_univ_invol C₂']
        exact congrArg (U \ ·) heqg
      subst hC₁; subst hC₂
      obtain ⟨_, _, h₁₃b, h₂₃b, _⟩ := hspec _ hq₂.1
      have hthird : U \ insert x₁ ((U \ C₁) \ C₂) = U \ insert x₂ ((U \ C₁) \ C₂) := by
        have hmem : U \ insert x₂ ((U \ C₁) \ C₂) ∈ toTri ⟨⟨C₁, C₂⟩, x₁⟩ := by
          rw [hq₁.2, ← hq₂.2]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_singleton_self _))
        rcases Finset.mem_insert.mp hmem with h | h
        · exact absurd h h₁₃b.symm
        · rcases Finset.mem_insert.mp h with h | h
          · exact absurd h h₂₃b.symm
          · rw [Finset.mem_singleton] at h; exact h.symm
      have hins : insert x₁ ((U \ C₁) \ C₂) = insert x₂ ((U \ C₁) \ C₂) := by
        rw [← sdiff_univ_invol (insert x₁ _), ← sdiff_univ_invol (insert x₂ _)]
        exact congrArg (U \ ·) hthird
      rw [Finset.mem_sigma, Finset.mem_sigma] at hq₁ hq₂
      rcases Finset.mem_insert.mp (hins ▸ Finset.mem_insert_self _ _) with rfl | hx_diff
      · rfl
      · exact absurd hq₁.1.2 (Finset.mem_sdiff.mp hx_diff).2
    have hg_sub : ∀ q ∈ P.filter (fun q ↦ toTri q = T), g q ∈ T.erase E₁' := by
      rintro ⟨⟨C₁, C₂⟩, x⟩ hq
      rw [Finset.mem_filter] at hq
      obtain ⟨_, h₁₂, _⟩ := hspec _ hq.1
      exact Finset.mem_erase.mpr ⟨(huniq _ hq.1 hq.2) ▸ h₁₂.symm,
        hq.2 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    have hT3 : #T = 3 :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (show T ∈ _ from hT)).1).2
    calc #(P.filter fun q ↦ toTri q = T)
        ≤ #(T.erase E₁') := Finset.card_le_card_of_injOn g hg_sub hginj
      _ = 2 := by rw [Finset.card_erase_of_mem (hTeq ▸ Finset.mem_insert_self _ _), hT3]
  exact hP_card ▸ hP_le

private lemma odd_double_count_second {k r N : ℕ} (hk : 2 ≤ k) (hr : r = 2 * k + 1)
    (hN : N = 3 * k + 2) [DecidablePred (IsFinTri N r)] :
    let U : Finset (Fin N) := Finset.univ
    let ℰ := U.powersetCard r
    let ℬ := (ℰ.powersetCard 3).filter (IsFinTri N r)
    ∀ e ∈ ℰ, #(ℬ.filter (fun T ↦ e ∈ T)) ≤ 2 * (r.choose (k + 1) * (k + 1)) := by
  classical
  intro U ℰ ℬ e he
  have hr_eq : r / 2 = k ∧ (r + 1) / 2 = k + 1 := ⟨by omega, by omega⟩
  rw [Finset.mem_powersetCard] at he
  let C := U \ e
  have hCc : #C = k + 1 := by rw [card_sdiff_univ, he.2]; omega
  let S₁ := (e.powersetCard (k + 1)).sigma fun C₂ ↦ C₂
  let S₂ := (e.powersetCard (k + 1)).sigma fun _ ↦ C
  let f₁ : (Σ _ : Finset (Fin N), Fin N) → Finset (Finset (Fin N)) :=
    fun p ↦ {e, U \ p.1, U \ insert p.2 (e \ p.1)}
  let f₂ : (Σ _ : Finset (Fin N), Fin N) → Finset (Finset (Fin N)) :=
    fun p ↦ {U \ p.1, e, U \ insert p.2 (e \ p.1)}
  have hS₁_card : #S₁ = r.choose (k + 1) * (k + 1) := by
    rw [Finset.card_sigma, Finset.sum_congr rfl fun _ hA ↦ (Finset.mem_powersetCard.mp hA).2,
      Finset.sum_const, Finset.card_powersetCard, he.2, smul_eq_mul]
  have hS₂_card : #S₂ = r.choose (k + 1) * (k + 1) := by
    rw [Finset.card_sigma]; simp only [hCc, Finset.sum_const, Finset.card_powersetCard, he.2,
      smul_eq_mul]
  have hcov : ℬ.filter (fun T ↦ e ∈ T) ⊆ S₁.image f₁ ∪ S₂.image f₂ := by
    intro T hT
    rw [Finset.mem_filter] at hT
    obtain ⟨E₁, -, E₂, -, E₃, -, hTeq, -, -, -, hc₁, hc₂, hc₃, hcap, h₁₂c, h₁₃c, h₂₃c⟩ :=
      (Finset.mem_filter.mp (show T ∈ _ from hT.1)).2
    have hcomp_helper : ∀ {A B D : Finset (Fin N)}, #A = r → #B = r → #D = r →
        A ∩ B ∩ D = ∅ → #(A ∩ B) = k → #(B ∩ D) = k + 1 →
        (U \ B) ⊆ A ∧ #(U \ B) = k + 1 ∧
          ∃ x ∈ (U \ B) ∩ (U \ D), insert x (A \ (U \ B)) = U \ D := by
      intro A B D hA hB hD hABD hiAB hiBD
      have hABu : A ∪ B = U := union_eq_univ_of_card (by rw [hA, hB, hiAB]; omega)
      have hsub : U \ B ⊆ A := fun z hz ↦
        (Finset.mem_union.mp (hABu ▸ Finset.mem_univ z)).resolve_right (Finset.mem_sdiff.mp hz).2
      have hcardB : #(U \ B) = k + 1 := by rw [card_sdiff_univ, hB]; omega
      have hcardD : #(U \ D) = k + 1 := by rw [card_sdiff_univ, hD]; omega
      have hBD_eq : (U \ B) ∩ (U \ D) = U \ (B ∪ D) := by ext z; simp [Finset.mem_sdiff]; tauto
      have hBDu : #(B ∪ D) = 3 * k + 1 := by
        have h1 := Finset.card_union_add_card_inter B D; rw [hB, hD, hiBD] at h1; linarith
      have hpos : 0 < #((U \ B) ∩ (U \ D)) := by rw [hBD_eq, card_sdiff_univ, hBDu]; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      refine ⟨hsub, hcardB, x, hx, Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_⟩
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (Finset.mem_inter.mp hx).2
        · rw [Finset.mem_sdiff] at hz
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hzD ↦ ?_⟩
          have hzB : z ∈ B := by simpa [U] using hz.2
          exact Finset.notMem_empty z
            (hABD ▸ Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hz.1, hzB⟩, hzD⟩)
      · have hx_not : x ∉ A \ (U \ B) := fun h ↦
          (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hx).1
        rw [Finset.card_insert_of_notMem hx_not, Finset.card_sdiff_of_subset hsub, hA, hcardB,
          hcardD]; omega
    rcases Finset.mem_insert.mp (hTeq ▸ hT.2) with rfl | he_mem
    · obtain ⟨hsub, hc₂', x, hx, hC₃⟩ :=
        hcomp_helper hc₁ hc₂ hc₃ hcap (h₁₂c.trans hr_eq.1) (h₂₃c.trans hr_eq.2)
      refine Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨⟨U \ E₂, x⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub, hc₂'⟩,
          (Finset.mem_inter.mp hx).1⟩, by
          simp only [f₁, hC₃, hTeq]; rw [sdiff_univ_invol, sdiff_univ_invol]⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
      have hpair_role : ∀ B D : Finset (Fin N), e = B → T = {E₁, B, D} → #B = r → #D = r →
          E₁ ∩ B ∩ D = ∅ → #(E₁ ∩ B) = k → #(B ∩ D) = k + 1 →
          ∃ a ∈ S₂, f₂ a = T := by
        rintro B D rfl hTeq' hB hD hABD hi₁B hiBD
        have hBE₁u : e ∪ E₁ = U :=
          union_eq_univ_of_card (by rw [hB, hc₁, Finset.inter_comm e E₁, hi₁B]; omega)
        have hsub : U \ E₁ ⊆ e := fun z hz ↦
          (Finset.mem_union.mp (hBE₁u ▸ Finset.mem_univ z)).resolve_right (Finset.mem_sdiff.mp hz).2
        have hc₁' : #(U \ E₁) = k + 1 := by rw [card_sdiff_univ, hc₁]; omega
        have hcardD : #(U \ D) = k + 1 := by rw [card_sdiff_univ, hD]; omega
        have hBD_eq : (U \ e) ∩ (U \ D) = U \ (e ∪ D) := by ext z; simp [Finset.mem_sdiff]; tauto
        have hBDu : #(e ∪ D) = 3 * k + 1 := by
          have h1 := Finset.card_union_add_card_inter e D; rw [hB, hD, hiBD] at h1; linarith
        obtain ⟨x, hx⟩ := Finset.card_pos.mp
          (by rw [hBD_eq, card_sdiff_univ, hBDu]; omega : 0 < #((U \ e) ∩ (U \ D)))
        have hC₃ : insert x (e \ (U \ E₁)) = U \ D :=
          Finset.eq_of_subset_of_card_le (fun z hz ↦ by
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact (Finset.mem_inter.mp hx).2
            · rw [Finset.mem_sdiff] at hz
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hzD ↦ ?_⟩
              have hzE₁ : z ∈ E₁ := by simpa [U] using hz.2
              exact Finset.notMem_empty z
                (hABD ▸ Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hzE₁, hz.1⟩, hzD⟩)) (by
            have hx_not : x ∉ e \ (U \ E₁) := fun h ↦
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).2 (Finset.mem_sdiff.mp h).1
            rw [Finset.card_insert_of_notMem hx_not, Finset.card_sdiff_of_subset hsub, hB, hc₁',
              hcardD]; omega)
        refine ⟨⟨U \ E₁, x⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub, hc₁'⟩,
          (Finset.mem_inter.mp hx).1⟩, ?_⟩
        dsimp only [f₂]
        rw [hC₃, sdiff_univ_invol, sdiff_univ_invol, hTeq']
      rcases Finset.mem_insert.mp he_mem with he2 | he_mem
      · exact hpair_role E₂ E₃ he2 hTeq hc₂ hc₃ hcap (h₁₂c.trans hr_eq.1) (h₂₃c.trans hr_eq.2)
      · have he3 : e = E₃ := Finset.mem_singleton.mp he_mem
        have hTeq32 : T = {E₁, E₃, E₂} := by
          rw [hTeq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h ↦ by rcases h with h | h | h <;> simp [h],
            fun h ↦ by rcases h with h | h | h <;> simp [h]⟩
        have hcap32 : E₁ ∩ E₃ ∩ E₂ = ∅ := by
          rw [Finset.inter_assoc, Finset.inter_comm E₃ E₂, ← Finset.inter_assoc]; exact hcap
        exact hpair_role E₃ E₂ he3 hTeq32 hc₃ hc₂ hcap32 (h₁₃c.trans hr_eq.1)
          (Finset.inter_comm E₃ E₂ ▸ h₂₃c.trans hr_eq.2)
  exact ((Finset.card_le_card hcov).trans (Finset.card_union_le _ _)).trans (by
    linarith [Finset.card_image_le (s := S₁) (f := f₁), Finset.card_image_le (s := S₂) (f := f₂)])

private lemma odd_double_count {k r N : ℕ} (hk : 2 ≤ k) (hr : r = 2 * k + 1) (hN : N = 3 * k + 2)
    [DecidablePred (IsFinTri N r)] :
    let U : Finset (Fin N) := Finset.univ
    let ℰ := U.powersetCard r
    let ℬ := (ℰ.powersetCard 3).filter (IsFinTri N r)
    N.choose r * (r.choose (k + 1) * (k + 1)) ≤ 2 * #ℬ ∧
      ∀ e ∈ ℰ, #(ℬ.filter (fun T ↦ e ∈ T)) ≤ 2 * (r.choose (k + 1) * (k + 1)) :=
  ⟨odd_double_count_first hk hr hN, odd_double_count_second hk hr hN⟩

private lemma exists_finset_balancedTriangle_packing {r : ℕ} (hr : 3 ≤ r) :
    ∃ (t : ℕ) (T : Fin t → Finset (Finset (Fin ((3 * r + 1) / 2)))),
      Pairwise (fun i j ↦ Disjoint (T i) (T j)) ∧
      (∀ i, #(T i) = 3) ∧
      (∀ i, ∀ e ∈ T i, #e = r) ∧
      (r = 3 → ∀ i, ∀ e ∈ T i,
        ¬ (∀ v ∈ e, v.val < 2) ∧ ¬ (∀ v ∈ e, 2 ≤ v.val)) ∧
      (∀ i, ∃ E₁ E₂ E₃ : Finset (Fin ((3 * r + 1) / 2)), T i = {E₁, E₂, E₃} ∧
        E₁ ≠ E₂ ∧ E₁ ≠ E₃ ∧ E₂ ≠ E₃ ∧ #E₁ = r ∧ #E₂ = r ∧ #E₃ = r ∧
        E₁ ∩ E₂ ∩ E₃ = ∅ ∧ #(E₁ ∩ E₂) = r / 2 ∧ #(E₁ ∩ E₃) = r / 2 ∧
        #(E₂ ∩ E₃) = (r + 1) / 2) ∧
      ((3 * r + 1) / 2).choose r ≤ 12 * t := by
  classical
  rcases eq_or_lt_of_le hr with rfl | hr4
  · let T : Fin 3 → Finset (Finset (Fin 5))
      | ⟨0, _⟩ => {Finset.univ \ {2, 3}, Finset.univ \ {0, 4}, Finset.univ \ {1, 4}}
      | ⟨1, _⟩ => {Finset.univ \ {2, 4}, Finset.univ \ {0, 3}, Finset.univ \ {1, 3}}
      | ⟨2, _⟩ => {Finset.univ \ {3, 4}, Finset.univ \ {0, 2}, Finset.univ \ {1, 2}}
    refine ⟨3, T, fun i j hij ↦ ?_, fun i ↦ ?_, fun i e he ↦ ?_, fun _ i e he ↦ ?_,
      fun i ↦ ?_, by decide⟩
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
    · fin_cases i <;> decide
    · fin_cases i <;> revert e he <;> decide
    · fin_cases i <;> revert e he <;> decide
    · fin_cases i
      · exact ⟨Finset.univ \ {2, 3}, Finset.univ \ {0, 4}, Finset.univ \ {1, 4}, rfl, by decide⟩
      · exact ⟨Finset.univ \ {2, 4}, Finset.univ \ {0, 3}, Finset.univ \ {1, 3}, rfl, by decide⟩
      · exact ⟨Finset.univ \ {3, 4}, Finset.univ \ {0, 2}, Finset.univ \ {1, 2}, rfl, by decide⟩
  · set N : ℕ := (3 * r + 1) / 2
    let U : Finset (Fin N) := Finset.univ
    let ℰ := U.powersetCard r
    let ℬ := (ℰ.powersetCard 3).filter (fun T ↦ IsFinTri N r T)
    let fam : Finset (Finset (Finset (Finset (Fin N)))) :=
      ℬ.powerset.filter fun S ↦ (S : Set (Finset (Finset (Fin N)))).PairwiseDisjoint id
    have hne : ∅ ∈ fam := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      by simp⟩
    obtain ⟨ℳ, hℳ_mem, hℳ_max⟩ := Finset.exists_max_image fam Finset.card ⟨∅, hne⟩
    rw [Finset.mem_filter, Finset.mem_powerset] at hℳ_mem
    let E_ℳ := ℳ.biUnion id
    have hE_card : #E_ℳ ≤ 3 * #ℳ := by
      calc #E_ℳ ≤ ∑ T ∈ ℳ, #T := Finset.card_biUnion_le
        _ = ∑ _ ∈ ℳ, 3 := Finset.sum_congr rfl fun T hT ↦
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (show T ∈ _ from hℳ_mem.1 hT)).1).2
        _ = 3 * #ℳ := by simp [mul_comm]
    have hℬ_le : #ℬ ≤ ∑ e ∈ E_ℳ, #(ℬ.filter (fun T ↦ e ∈ T)) := by
      have hcov : ℬ ⊆ E_ℳ.biUnion fun e ↦ ℬ.filter (fun T ↦ e ∈ T) := fun T hT ↦ by
        by_contra hnot
        have hdisj : ∀ T' ∈ ℳ, Disjoint T T' := fun T' hT' ↦ Finset.disjoint_left.mpr
          fun e heT heT' ↦ hnot (Finset.mem_biUnion.mpr
            ⟨e, Finset.mem_biUnion.mpr ⟨T', hT', heT'⟩, Finset.mem_filter.mpr ⟨hT, heT⟩⟩)
        have hT_not : T ∉ ℳ := fun hTℳ ↦ by
          have hT3 : #T = 3 :=
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (show T ∈ _ from hT)).1).2
          obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < #T by omega)
          exact Finset.disjoint_left.mp (hdisj T hTℳ) he he
        have hins : insert T ℳ ∈ fam := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hT, hℳ_mem.1⟩),
            by rw [Finset.coe_insert]; exact hℳ_mem.2.insert fun T' hT' _ ↦ hdisj T' hT'⟩
        have hcard := hℳ_max (insert T ℳ) hins
        rw [Finset.card_insert_of_notMem hT_not] at hcard; omega
      exact (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hE_sub : E_ℳ ⊆ ℰ := Finset.biUnion_subset.mpr fun T hT ↦
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (show T ∈ _ from hℳ_mem.1 hT)).1).1
    have hcount : N.choose r ≤ 12 * #ℳ := by
      rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
      · have hk : 2 ≤ k := by omega
        have hN : N = 3 * k := by omega
        obtain ⟨hlow, hup⟩ := even_double_count hk rfl hN
        have h1 : 2 * #ℬ ≤ 3 * #ℳ * (2 * k).choose k := by
          calc 2 * #ℬ ≤ 2 * ∑ e ∈ E_ℳ, #(ℬ.filter (fun T ↦ e ∈ T)) := Nat.mul_le_mul_left 2 hℬ_le
            _ = ∑ e ∈ E_ℳ, 2 * #(ℬ.filter (fun T ↦ e ∈ T)) := Finset.mul_sum _ _ _
            _ ≤ ∑ _ ∈ E_ℳ, (2 * k).choose k := Finset.sum_le_sum fun e he ↦ hup e (hE_sub he)
            _ ≤ 3 * #ℳ * (2 * k).choose k := by simpa using Nat.mul_le_mul_right _ hE_card
        have h2 : N.choose (2 * k) * (2 * k).choose k ≤ 12 * #ℳ * (2 * k).choose k := by
          calc N.choose (2 * k) * (2 * k).choose k ≤ 6 * #ℬ := hlow
            _ = 3 * (2 * #ℬ) := by ring
            _ ≤ 3 * (3 * #ℳ * (2 * k).choose k) := Nat.mul_le_mul_left 3 h1
            _ = 9 * #ℳ * (2 * k).choose k := by ring
            _ ≤ 12 * #ℳ * (2 * k).choose k := Nat.mul_le_mul_right _ (by omega)
        exact Nat.le_of_mul_le_mul_right h2 (Nat.choose_pos (by omega))
      · have hk : 2 ≤ k := by omega
        have hN : N = 3 * k + 2 := by omega
        obtain ⟨hlow, hup⟩ := odd_double_count hk rfl hN
        have h1 : #ℬ ≤ 6 * #ℳ * ((2 * k + 1).choose (k + 1) * (k + 1)) := by
          calc #ℬ ≤ ∑ e ∈ E_ℳ, #(ℬ.filter (fun T ↦ e ∈ T)) := hℬ_le
            _ ≤ ∑ _ ∈ E_ℳ, 2 * ((2 * k + 1).choose (k + 1) * (k + 1)) :=
                Finset.sum_le_sum fun e he ↦ hup e (hE_sub he)
            _ ≤ (3 * #ℳ) * (2 * ((2 * k + 1).choose (k + 1) * (k + 1))) := by
                simpa using Nat.mul_le_mul_right _ hE_card
            _ = 6 * #ℳ * ((2 * k + 1).choose (k + 1) * (k + 1)) := by ring
        have h2 : N.choose (2 * k + 1) * ((2 * k + 1).choose (k + 1) * (k + 1)) ≤
            12 * #ℳ * ((2 * k + 1).choose (k + 1) * (k + 1)) := by
          calc N.choose (2 * k + 1) * ((2 * k + 1).choose (k + 1) * (k + 1))
              ≤ 2 * #ℬ := hlow
            _ ≤ 2 * (6 * #ℳ * ((2 * k + 1).choose (k + 1) * (k + 1))) := Nat.mul_le_mul_left 2 h1
            _ = 12 * #ℳ * ((2 * k + 1).choose (k + 1) * (k + 1)) := by ring
        exact Nat.le_of_mul_le_mul_right h2
          (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.succ_pos k))
    let eqℳ : Fin #ℳ ≃ ℳ := (Finset.equivFin ℳ).symm
    refine ⟨#ℳ, fun i ↦ (eqℳ i).1,
      fun i j hij ↦ hℳ_mem.2 (eqℳ i).2 (eqℳ j).2 (fun h ↦ hij (eqℳ.injective (Subtype.ext h))),
      fun i ↦ (Finset.mem_powersetCard.mp
        (Finset.mem_filter.mp (show (eqℳ i).1 ∈ _ from hℳ_mem.1 (eqℳ i).2)).1).2,
      fun i e he ↦ (Finset.mem_powersetCard.mp ((Finset.mem_powersetCard.mp
        (Finset.mem_filter.mp (show (eqℳ i).1 ∈ _ from hℳ_mem.1 (eqℳ i).2)).1).1 he)).2,
      fun h ↦ by omega,
      fun i ↦ by obtain ⟨E₁, _, E₂, _, E₃, _, h⟩ := (Finset.mem_filter.mp
        (show (eqℳ i).1 ∈ _ from hℳ_mem.1 (eqℳ i).2)).2; exact ⟨E₁, E₂, E₃, h⟩, hcount⟩

/-- **Edge-disjoint balanced triangle packing**: for `3 ≤ r`, there exist `t` pairwise
edge-disjoint balanced triangles on `Fin (partSizeLeft r + partSizeRight r)` whose hyperedges each
cross both the left and right blocks, with `(1 / 12) * (3 / 2) ^ r ≤ t`. -/
theorem exists_balancedTriangle_packing {r : ℕ} (hr : 3 ≤ r) :
    ∃ (t : ℕ) (T : Fin t → Finset (Set (Fin (partSizeLeft r + partSizeRight r)))),
      Pairwise (fun i j ↦ Disjoint (T i) (T j)) ∧
      (∀ i, #(T i) = 3) ∧
      (∀ i, ∀ e ∈ T i, e.ncard = r ∧
        ¬ (e ⊆ {v : Fin (partSizeLeft r + partSizeRight r) | v.val < partSizeLeft r}) ∧
        ¬ (e ⊆ {v : Fin (partSizeLeft r + partSizeRight r) | partSizeLeft r ≤ v.val})) ∧
      (∀ i, IsBalancedTriangle
        { vertexSet := ⋃₀ (T i : Set (Set (Fin (partSizeLeft r + partSizeRight r))))
          edgeSet := (T i : Set (Set (Fin (partSizeLeft r + partSizeRight r))))
          subset_vertexSet_of_mem_edgeSet' := fun _ he ↦ Set.subset_sUnion_of_mem he } r) ∧
      (1 / 12 : ℝ) * (3 / 2 : ℝ) ^ r ≤ (t : ℝ) := by
  classical
  obtain ⟨t, T₀, hT₀_disj, hT₀_3, hT₀_e, hT₀_e3, hT₀_tri, hcount⟩ :=
    exists_finset_balancedTriangle_packing hr
  let eqN : Fin ((3 * r + 1) / 2) ≃ Fin (partSizeLeft r + partSizeRight r) :=
    finCongr (partSizeLeft_add_partSizeRight r).symm
  let lift : Finset (Fin ((3 * r + 1) / 2)) → Set (Fin (partSizeLeft r + partSizeRight r)) :=
    fun s ↦ ((s.image eqN : Finset _) : Set _)
  have hlift_inj : Function.Injective lift :=
    fun _ _ h ↦ Finset.image_injective eqN.injective (Finset.coe_injective h)
  refine ⟨t, fun i ↦ (T₀ i).image lift,
    fun i j hij ↦ (Finset.disjoint_image hlift_inj).mpr (hT₀_disj hij),
    fun i ↦ (Finset.card_image_of_injective _ hlift_inj).trans (hT₀_3 i), fun i e he ↦ ?_,
    fun i ↦ ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
    have hsc := hT₀_e i s hs
    have hcard : (lift s).ncard = r := by
      dsimp only [lift]
      rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ eqN.injective, hsc]
    refine ⟨hcard, fun hsub ↦ ?_, fun hsub ↦ ?_⟩
    · rcases eq_or_lt_of_le hr with rfl | hr4
      · exact (hT₀_e3 rfl i s hs).1 fun v hv ↦ by
          have h := hsub (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv))
          have hL : partSizeLeft 3 = 2 := by simp [partSizeLeft]
          simp only [Set.mem_ofPred_eq, hL, eqN, finCongr_apply, Fin.val_cast] at h; omega
      · have hle : #((Finset.univ : Finset (Fin (partSizeLeft r + partSizeRight r))).filter
            fun v ↦ v.val < partSizeLeft r) ≤ partSizeLeft r := by
          refine (Finset.card_le_card_of_injOn
            (s := (Finset.univ : Finset (Fin (partSizeLeft r + partSizeRight r))).filter
              fun v ↦ v.val < partSizeLeft r)
            (t := (Finset.univ : Finset (Fin (partSizeLeft r))))
            (fun v ↦ ⟨v.val % partSizeLeft r, Nat.mod_lt _ (by
              rw [partSizeLeft_eq_div_four]; omega)⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun u hu v hv h ↦ Fin.ext ?_)).trans_eq
              (Finset.card_fin _)
          have hu' : u.val < partSizeLeft r := (Finset.mem_filter.mp hu).2
          have hv' : v.val < partSizeLeft r := (Finset.mem_filter.mp hv).2
          have hval := congrArg Fin.val h; dsimp only at hval
          rwa [Nat.mod_eq_of_lt hu', Nat.mod_eq_of_lt hv'] at hval
        have hsub' : s.image eqN ⊆ Finset.univ.filter fun v ↦ v.val < partSizeLeft r :=
          fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub hv⟩
        have hlt := (partSizeLeft_le_partSizeRight r).trans_lt (partSizeRight_lt_of_four_le hr4)
        have hc := (Finset.card_le_card hsub').trans hle
        rw [Finset.card_image_of_injective _ eqN.injective, hsc] at hc; omega
    · rcases eq_or_lt_of_le hr with rfl | hr4
      · exact (hT₀_e3 rfl i s hs).2 fun v hv ↦ by
          have h := hsub (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv))
          have hL : partSizeLeft 3 = 2 := by simp [partSizeLeft]
          simp only [Set.mem_ofPred_eq, hL, eqN, finCongr_apply, Fin.val_cast] at h; omega
      · have hle : #((Finset.univ : Finset (Fin (partSizeLeft r + partSizeRight r))).filter
            fun v ↦ partSizeLeft r ≤ v.val) ≤ partSizeRight r := by
          refine (Finset.card_le_card_of_injOn
            (s := (Finset.univ : Finset (Fin (partSizeLeft r + partSizeRight r))).filter
              fun v ↦ partSizeLeft r ≤ v.val)
            (t := (Finset.univ : Finset (Fin (partSizeRight r))))
            (fun v ↦ ⟨(v.val - partSizeLeft r) % partSizeRight r, Nat.mod_lt _ (by
              have := partSizeLeft_le_partSizeRight r
              rw [partSizeLeft_eq_div_four] at this; omega)⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun u hu v hv h ↦ Fin.ext ?_)).trans_eq
              (Finset.card_fin _)
          have hu' : partSizeLeft r ≤ u.val := (Finset.mem_filter.mp hu).2
          have hv' : partSizeLeft r ≤ v.val := (Finset.mem_filter.mp hv).2
          have hltR := partSizeRight_lt_of_four_le hr4
          have hval := congrArg Fin.val h; dsimp only at hval
          have hu2 : u.val - partSizeLeft r < partSizeRight r := by have := u.2; omega
          have hv2 : v.val - partSizeLeft r < partSizeRight r := by have := v.2; omega
          rw [Nat.mod_eq_of_lt hu2, Nat.mod_eq_of_lt hv2] at hval; omega
        have hsub' : s.image eqN ⊆ Finset.univ.filter fun v ↦ partSizeLeft r ≤ v.val :=
          fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub hv⟩
        have hlt := partSizeRight_lt_of_four_le hr4
        have hc := (Finset.card_le_card hsub').trans hle
        rw [Finset.card_image_of_injective _ eqN.injective, hsc] at hc; omega
  · obtain ⟨E₁, E₂, E₃, hTi, h₁₂, h₁₃, h₂₃, hc₁, hc₂, hc₃, hcap, hi₁₂, hi₁₃, hi₂₃⟩ := hT₀_tri i
    refine isBalancedTriangle_of_finset_triple (E₁ := E₁.image eqN) (E₂ := E₂.image eqN)
      (E₃ := E₃.image eqN) (by simp [lift, hTi])
      (Finset.image_injective eqN.injective |>.ne h₁₂)
      (Finset.image_injective eqN.injective |>.ne h₁₃)
      (Finset.image_injective eqN.injective |>.ne h₂₃)
      (by rw [Finset.card_image_of_injective _ eqN.injective, hc₁])
      (by rw [Finset.card_image_of_injective _ eqN.injective, hc₂])
      (by rw [Finset.card_image_of_injective _ eqN.injective, hc₃])
      (by rw [← Finset.image_inter _ _ eqN.injective, ← Finset.image_inter _ _ eqN.injective,
        hcap, Finset.image_empty])
      (by rw [← Finset.image_inter _ _ eqN.injective,
        Finset.card_image_of_injective _ eqN.injective, hi₁₂])
      (by rw [← Finset.image_inter _ _ eqN.injective,
        Finset.card_image_of_injective _ eqN.injective, hi₁₃])
      (by rw [← Finset.image_inter _ _ eqN.injective,
        Finset.card_image_of_injective _ eqN.injective, hi₂₃])
  · have hpow : 3 ^ r ≤ 2 ^ r * (12 * t) :=
      (pow_three_div_two_le_choose r).trans (Nat.mul_le_mul_left (2 ^ r) hcount)
    have hreal : (3 : ℝ) ^ r ≤ (2 : ℝ) ^ r * (12 * (t : ℝ)) := by exact_mod_cast hpow
    have hden : (0 : ℝ) < (2 : ℝ) ^ r * 12 := by positivity
    rw [div_pow, one_div, inv_mul_eq_div, div_div, div_le_iff₀ hden]
    linarith

end BalancedTrianglePacking

/-! ### 3. Combined global block packing -/

section GlobalBlockPacking

private lemma isBalancedTriangle_image {α β : Type*} {r : ℕ} {f : α → β}
    (hf : Function.Injective f) {T : Finset (Set α)}
    (hT : IsBalancedTriangle
      { vertexSet := ⋃₀ (T : Set (Set α))
        edgeSet := (T : Set (Set α))
        subset_vertexSet_of_mem_edgeSet' := fun _ he ↦ Set.subset_sUnion_of_mem he } r) :
    IsBalancedTriangle
      { vertexSet := ⋃₀ ((T.image (Set.image f) : Finset _) : Set (Set β))
        edgeSet := ((T.image (Set.image f) : Finset _) : Set (Set β))
        subset_vertexSet_of_mem_edgeSet' := fun _ he ↦ Set.subset_sUnion_of_mem he } r := by
  obtain ⟨E₁, E₂, E₃, h₁₂, h₁₃, h₂₃, hf₁, hf₂, hf₃, hc₁, hc₂, hc₃, _, hE, hcap, h12, h13, h23⟩ :=
    (isBalancedTriangle_iff).mp hT
  have hinj : Function.Injective (Set.image f) := Set.image_injective.mpr hf
  have hE' : T = {(E₁ : Set α), E₂, E₃} := by
    have heq : (T : Set (Set α)) = ({E₁, E₂, E₃} : Set (Set α)) := hE
    ext e; simpa using Set.ext_iff.mp heq e
  refine (isBalancedTriangle_iff).mpr ⟨f '' E₁, f '' E₂, f '' E₃,
    hinj.ne h₁₂, hinj.ne h₁₃, hinj.ne h₂₃, hf₁.image f, hf₂.image f, hf₃.image f,
    (Set.ncard_image_of_injective _ hf).trans hc₁,
    (Set.ncard_image_of_injective _ hf).trans hc₂,
    (Set.ncard_image_of_injective _ hf).trans hc₃, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ⋃₀ ((T.image (Set.image f) : Finset _) : Set (Set β)) = f '' E₁ ∪ f '' E₂ ∪ f '' E₃
    simp [hE', Set.union_assoc]
  · change ((T.image (Set.image f) : Finset _) : Set (Set β)) = {f '' E₁, f '' E₂, f '' E₃}
    simp [hE']
  · rw [← Set.image_inter hf, ← Set.image_inter hf, hcap, Set.image_empty]
  · rw [← Set.image_inter hf, Set.ncard_image_of_injective _ hf, h12]
  · rw [← Set.image_inter hf, Set.ncard_image_of_injective _ hf, h13]
  · rw [← Set.image_inter hf, Set.ncard_image_of_injective _ hf, h23]

/-- **Combined global block packing**: for `3 ≤ r`, `2000 * r ≤ n`, `x ≤ n / r`, and any
`x`-coloring `c : Fin n → ℕ`, there exists a pairwise disjoint family `T : ℕ × ℕ × ℕ → Finset (Set
(Fin n))` indexed by `Q` of `3`-edge blocks in `completeUniform r n` such that each block forms an
at-most-bicolored balanced triangle under `c` and
`(n : ℝ) ^ 2 / (r : ℝ) ^ 2 * ((3 : ℝ) ^ (r - 1) / (25 * (2 : ℝ) ^ (r + 5))) ≤ (#Q : ℝ)`. -/
theorem exists_disjoint_bicolored_balancedTriangle_blocks {r n x : ℕ} (hr : 3 ≤ r)
    (hn : 2000 * r ≤ n) (hx : x ≤ n / r) {c : Fin n → ℕ} (hc : ∀ v, c v < x) :
    ∃ (Q : Finset (ℕ × ℕ × ℕ)) (T : ℕ × ℕ × ℕ → Finset (Set (Fin n))),
      (Q : Set (ℕ × ℕ × ℕ)).PairwiseDisjoint T ∧
      (∀ q ∈ Q, (T q : Set (Set (Fin n))) ⊆ E(completeUniform r n) ∧ #(T q) = 3) ∧
      (∀ q ∈ Q,
        let Hq : Hypergraph (Fin n) :=
          { vertexSet := ⋃₀ (T q : Set (Set (Fin n)))
            edgeSet := (T q : Set (Set (Fin n)))
            subset_vertexSet_of_mem_edgeSet' := fun _ he ↦ Set.subset_sUnion_of_mem he }
        IsBalancedTriangle Hq r ∧ IsAtMostBicolored Hq c) ∧
      (n : ℝ) ^ 2 / (r : ℝ) ^ 2 * ((3 : ℝ) ^ (r - 1) / (25 * (2 : ℝ) ^ (r + 5))) ≤ (#Q : ℝ) := by
  classical
  obtain ⟨u, X, Y, hX_disj, hY_disj, hXY_disj, hX_prop, hY_prop, hu_sq⟩ :=
    exists_disjoint_monochromatic_part_pairs hr hn hx hc
  obtain ⟨t, T₀, hT₀_disj, hT₀_card, hT₀_edge, hT₀_tri, ht_lb⟩ :=
    exists_balancedTriangle_packing hr
  let a := partSizeLeft r; let b := partSizeRight r
  let φ : Fin u → Fin u → Fin (a + b) → Fin n := fun j k i ↦
    if hi : i.val < a then ((X j).equivFin.symm ⟨i.val, (hX_prop j).1.symm ▸ hi⟩).1
    else ((Y k).equivFin.symm ⟨i.val - a, by have := i.2; rw [(hY_prop k).1]; omega⟩).1
  have hφ_memL : ∀ j k i, i.val < a → φ j k i ∈ X j := fun j k i hi ↦ by
    dsimp only [φ]; rw [dite_eq_left hi]; exact ((X j).equivFin.symm _).2
  have hφ_memR : ∀ j k i, a ≤ i.val → φ j k i ∈ Y k := fun j k i hi ↦ by
    dsimp only [φ]; rw [dite_eq_right (not_lt.mpr hi)]; exact ((Y k).equivFin.symm _).2
  have hφ_inj : ∀ j k, Function.Injective (φ j k) := fun j k i₁ i₂ heq ↦ by
    by_cases h1 : i₁.val < a <;> by_cases h2 : i₂.val < a
    · simp only [φ, dite_eq_left h1, dite_eq_left h2] at heq
      exact Fin.ext (by
        simpa using Fin.val_eq_of_eq (((X j).equivFin.symm).injective (Subtype.ext heq)))
    · exact absurd heq (fun h ↦ Finset.disjoint_left.mp (hXY_disj j k)
        (hφ_memL j k i₁ h1) (h ▸ hφ_memR j k i₂ (not_lt.mp h2)))
    · exact absurd heq (fun h ↦ Finset.disjoint_left.mp (hXY_disj j k)
        (h.symm ▸ hφ_memL j k i₂ h2) (hφ_memR j k i₁ (not_lt.mp h1)))
    · simp only [φ, dite_eq_right h1, dite_eq_right h2] at heq
      have h := Fin.val_eq_of_eq (((Y k).equivFin.symm).injective (Subtype.ext heq))
      exact Fin.ext (by simp only at h; omega)
  let Q : Finset (ℕ × ℕ × ℕ) := (Finset.range u) ×ˢ ((Finset.range u) ×ˢ (Finset.range t))
  let T : ℕ × ℕ × ℕ → Finset (Set (Fin n)) := fun q ↦
    if hq : q.1 < u ∧ q.2.1 < u ∧ q.2.2 < t then
      (T₀ ⟨q.2.2, hq.2.2⟩).image (Set.image (φ ⟨q.1, hq.1⟩ ⟨q.2.1, hq.2.1⟩))
    else ∅
  have hQ_mem : ∀ {q : ℕ × ℕ × ℕ}, q ∈ Q ↔ q.1 < u ∧ q.2.1 < u ∧ q.2.2 < t := fun {q} ↦ by
    simp [Q, Finset.mem_product, Finset.mem_range]
  refine ⟨Q, T, ?_, ?_, ?_, ?_⟩
  · intro q₁ hq₁ q₂ hq₂ hne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    obtain ⟨hj₁, hk₁, hm₁⟩ := hQ_mem.mp hq₁; obtain ⟨hj₂, hk₂, hm₂⟩ := hQ_mem.mp hq₂
    dsimp only [T] at he₁ he₂
    rw [dite_eq_left ⟨hj₁, hk₁, hm₁⟩] at he₁
    rw [dite_eq_left ⟨hj₂, hk₂, hm₂⟩] at he₂
    obtain ⟨e₁, he₁_mem, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨e₂, he₂_mem, heq⟩ := Finset.mem_image.mp he₂
    obtain ⟨-, hnNotL, hnNotR⟩ := hT₀_edge ⟨q₁.2.2, hm₁⟩ e₁ he₁_mem
    obtain ⟨vR, hvRe₁, hvR⟩ := Set.not_subset.mp hnNotL
    obtain ⟨vL, hvLe₁, hvL⟩ := Set.not_subset.mp hnNotR
    change ¬ vR.val < a at hvR
    change ¬ a ≤ vL.val at hvL
    push Not at hvR hvL
    obtain ⟨wL, _, hwL_eq⟩ : ∃ w ∈ e₂,
        φ ⟨q₂.1, hj₂⟩ ⟨q₂.2.1, hk₂⟩ w = φ ⟨q₁.1, hj₁⟩ ⟨q₁.2.1, hk₁⟩ vL := by
      have : φ ⟨q₁.1, hj₁⟩ ⟨q₁.2.1, hk₁⟩ vL ∈ φ ⟨q₁.1, hj₁⟩ ⟨q₁.2.1, hk₁⟩ '' e₁ :=
        ⟨vL, hvLe₁, rfl⟩
      rwa [← heq] at this
    have hj_eq : q₁.1 = q₂.1 := by
      by_contra hnj
      have hvL_in : φ ⟨q₁.1, hj₁⟩ ⟨q₁.2.1, hk₁⟩ vL ∈ X ⟨q₁.1, hj₁⟩ :=
        hφ_memL _ _ vL hvL
      by_cases hwL : wL.val < a
      · exact Finset.disjoint_left.mp (hX_disj (Fin.ne_of_val_ne hnj)) hvL_in
          (hwL_eq ▸ hφ_memL _ _ wL hwL)
      · exact Finset.disjoint_left.mp (hXY_disj ⟨q₁.1, hj₁⟩ ⟨q₂.2.1, hk₂⟩) hvL_in
          (hwL_eq ▸ hφ_memR _ _ wL (not_lt.mp hwL))
    obtain ⟨wR, _, hwR_eq⟩ : ∃ w ∈ e₂,
        φ ⟨q₂.1, hj₂⟩ ⟨q₂.2.1, hk₂⟩ w = φ ⟨q₁.1, hj₁⟩ ⟨q₁.2.1, hk₁⟩ vR := by
      have : φ ⟨q₁.1, hj₁⟩ ⟨q₁.2.1, hk₁⟩ vR ∈ φ ⟨q₁.1, hj₁⟩ ⟨q₁.2.1, hk₁⟩ '' e₁ :=
        ⟨vR, hvRe₁, rfl⟩
      rwa [← heq] at this
    have hk_eq : q₁.2.1 = q₂.2.1 := by
      by_contra hnk
      have hvR_in : φ ⟨q₁.1, hj₁⟩ ⟨q₁.2.1, hk₁⟩ vR ∈ Y ⟨q₁.2.1, hk₁⟩ :=
        hφ_memR _ _ vR hvR
      by_cases hwR : wR.val < a
      · exact Finset.disjoint_left.mp (hXY_disj ⟨q₂.1, hj₂⟩ ⟨q₁.2.1, hk₁⟩)
          (hwR_eq ▸ hφ_memL _ _ wR hwR) hvR_in
      · exact Finset.disjoint_left.mp (hY_disj (Fin.ne_of_val_ne hnk)) hvR_in
          (hwR_eq ▸ hφ_memR _ _ wR (not_lt.mp hwR))
    have hj_fin : (⟨q₁.1, hj₁⟩ : Fin u) = ⟨q₂.1, hj₂⟩ := Fin.ext hj_eq
    have hk_fin : (⟨q₁.2.1, hk₁⟩ : Fin u) = ⟨q₂.2.1, hk₂⟩ := Fin.ext hk_eq
    rw [hj_fin, hk_fin] at heq
    have he₁₂ : e₁ = e₂ := (Set.image_injective.mpr (hφ_inj ⟨q₂.1, hj₂⟩ ⟨q₂.2.1, hk₂⟩)) heq.symm
    have hm_eq : q₁.2.2 = q₂.2.2 := by
      by_contra hnm
      exact Finset.disjoint_left.mp (hT₀_disj (Fin.ne_of_val_ne hnm)) he₁_mem (he₁₂ ▸ he₂_mem)
    exact hne (Prod.ext hj_eq (Prod.ext hk_eq hm_eq))
  · intro q hq
    obtain ⟨hj, hk, hm⟩ := hQ_mem.mp hq
    dsimp only [T]; rw [dite_eq_left ⟨hj, hk, hm⟩]
    refine ⟨fun e he ↦ ?_, ?_⟩
    · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
      rw [mem_completeUniform_edgeSet_iff, Set.ncard_image_of_injective _ (hφ_inj _ _)]
      exact (hT₀_edge ⟨q.2.2, hm⟩ e₀ he₀).1
    · rw [Finset.card_image_of_injective _ (Set.image_injective.mpr (hφ_inj _ _)),
        hT₀_card ⟨q.2.2, hm⟩]
  · intro q hq
    obtain ⟨hj, hk, hm⟩ := hQ_mem.mp hq
    let j : Fin u := ⟨q.1, hj⟩; let k : Fin u := ⟨q.2.1, hk⟩; let m : Fin t := ⟨q.2.2, hm⟩
    have hTq : T q = (T₀ m).image (Set.image (φ j k)) := dite_eq_left ⟨hj, hk, hm⟩
    refine ⟨by simpa only [hTq] using isBalancedTriangle_image (hφ_inj j k) (hT₀_tri m),
      (isAtMostBicolored_def _ c).mpr ⟨Set.toFinite _, ?_⟩⟩
    obtain ⟨colX, hcolX⟩ := (hX_prop j).2; obtain ⟨colY, hcolY⟩ := (hY_prop k).2
    have himg : c '' (⋃₀ (T q : Set (Set (Fin n)))) ⊆ ({colX, colY} : Set ℕ) := by
      rintro _ ⟨w, ⟨e, he, hwe⟩, rfl⟩
      rw [Finset.mem_coe, hTq, Finset.mem_image] at he
      obtain ⟨e₀, _, rfl⟩ := he; obtain ⟨v, _, rfl⟩ := hwe
      by_cases hv : v.val < a
      · exact Or.inl (hcolX _ (hφ_memL j k v hv))
      · exact Or.inr (hcolY _ (hφ_memR j k v (not_lt.mp hv)))
    exact (Set.ncard_le_ncard himg (Set.toFinite _)).trans
      ((Set.ncard_insert_le colX {colY}).trans (by simp))
  · have hQ_card : #Q = u * (u * t) := by simp [Q, Finset.card_product, Finset.card_range]
    rw [hQ_card]; push_cast
    have hr1 : 1 ≤ r := by omega
    have hpow3 : (3 : ℝ) ^ r = 3 * (3 : ℝ) ^ (r - 1) := by
      have : r = (r - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hpow2 : (2 : ℝ) ^ (r + 5) = 32 * (2 : ℝ) ^ r := by rw [pow_add]; ring
    have hprod : ((n : ℝ) ^ 2 / (200 * (r : ℝ) ^ 2)) * ((1 / 12 : ℝ) * (3 / 2 : ℝ) ^ r) ≤
        (u : ℝ) * ((u : ℝ) * (t : ℝ)) := by
      nlinarith [mul_le_mul hu_sq ht_lb (by positivity : 0 ≤ (1 / 12 : ℝ) * (3 / 2 : ℝ) ^ r)
        (by positivity)]
    have heq : ((n : ℝ) ^ 2 / (200 * (r : ℝ) ^ 2)) * ((1 / 12 : ℝ) * (3 / 2 : ℝ) ^ r) =
        (n : ℝ) ^ 2 / (r : ℝ) ^ 2 * ((3 : ℝ) ^ (r - 1) / (25 * (2 : ℝ) ^ (r + 5))) := by
      rw [div_pow, hpow3, hpow2]; ring
    linarith

end GlobalBlockPacking

end Papers.arxiv_2607_06082
