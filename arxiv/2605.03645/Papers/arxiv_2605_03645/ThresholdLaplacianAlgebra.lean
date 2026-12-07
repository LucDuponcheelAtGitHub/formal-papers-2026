module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James L. Borg, Irene Sciriha, Zoia Sherman,
   "A Note on the Laplacian Eigenvectors of Threshold Graphs", arXiv:2605.03645,
   https://arxiv.org/abs/2605.03645. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03645.LaplacianEigenbasis
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cell-Multiplicity Spectrum and Commutative Algebra of Threshold Laplacians

Formalization of the nonzero Laplacian eigenvalue multiplicities of compact creative sequences and
the $(n - 1)$-dimensional commutative non-unital subalgebra (and generated unital subalgebra) of
aligned creation-sequence threshold graph Laplacians from Borg, Sciriha, and Sherman
(`arXiv:2605.03645v2`).

## Main declarations

* `Papers.arxiv_2605_03645.CompactCreativeSeq.cellEigenvalue`,
  `Papers.arxiv_2605_03645.bcsLaplacianEigenvalue_eq_cellEigenvalue`,
  `Papers.arxiv_2605_03645.CompactCreativeSeq.cellEigenvalue_injective`,
  `Papers.arxiv_2605_03645.CompactCreativeSeq.cellEigenvalue_toGraph_pos`,
  `Papers.arxiv_2605_03645.laplacianSpectrumMultiset_compactCreativeSeq`,
  `Papers.arxiv_2605_03645.count_laplacianSpectrumMultiset_toGraph`,
  `Papers.arxiv_2605_03645.count_zero_laplacianSpectrumMultiset_toGraph`
* `Papers.arxiv_2605_03645.commute_lapMatrix_thresholdSeqGraph`,
  `Papers.arxiv_2605_03645.thresholdLaplacianSpan`,
  `Papers.arxiv_2605_03645.thresholdLaplacianSpan_eq_span_bcs`,
  `Papers.arxiv_2605_03645.finrank_thresholdLaplacianSpan`,
  `Papers.arxiv_2605_03645.mul_mem_thresholdLaplacianSpan`,
  `Papers.arxiv_2605_03645.thresholdLaplacianNonUnitalSubalgebra`,
  `Papers.arxiv_2605_03645.one_notMem_thresholdLaplacianNonUnitalSubalgebra`,
  `Papers.arxiv_2605_03645.commute_of_mem_thresholdLaplacianNonUnitalSubalgebra`,
  `Papers.arxiv_2605_03645.thresholdLaplacianAlgebra`,
  `Papers.arxiv_2605_03645.commute_of_mem_thresholdLaplacianAlgebra`,
  `Papers.arxiv_2605_03645.not_commute_unaligned_threshold_lapMatrix`

## Source correspondence

* Section 3, Corollary 3.5 (`SpectralTechnqsNSGVertxLab.tex`, lines 595–598):
  `CompactCreativeSeq.cellEigenvalue`, `laplacianSpectrumMultiset_compactCreativeSeq`,
  `count_laplacianSpectrumMultiset_toGraph`, `count_zero_laplacianSpectrumMultiset_toGraph`
* Section 3, Theorem 3.6 (`SpectralTechnqsNSGVertxLab.tex`, lines 603–605):
  `commute_lapMatrix_thresholdSeqGraph`, `thresholdLaplacianSpan`,
  `finrank_thresholdLaplacianSpan`, `thresholdLaplacianNonUnitalSubalgebra`,
  `thresholdLaplacianAlgebra`, `not_commute_unaligned_threshold_lapMatrix`

## Formalization Notes

* Theorem 3.6 omits vertex-labelling alignment across threshold graphs on `Fin n` and does not
  distinguish the `(n - 1)`-dimensional non-unital span of Laplacians from the unital algebra it
  generates; `not_commute_unaligned_threshold_lapMatrix` exhibits non-commuting Laplacians on
  `Fin 3`, while `thresholdLaplacianNonUnitalSubalgebra` and `thresholdLaplacianAlgebra` formalize
  the aligned commutative algebras (see `README.md#formalization-notes`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2605_03645

open SimpleGraph

/-! ### Nonzero Eigenvalues and Cell Multiplicities -/

section CellMultiplicities

/-- The Laplacian eigenvalue associated with cell `i : Fin r` of a compact creative sequence
`c : CompactCreativeSeq r` with initial bit `initBit`: `c.cellDegree initBit i` if cell `i` is a
coclique (`thresholdBagType initBit i.val = false`), and `c.cellDegree initBit i + 1` if cell `i`
is a clique (`thresholdBagType initBit i.val = true`). -/
@[expose, nolint defsWithUnderscore]
def CompactCreativeSeq.cellEigenvalue {r : ℕ} (c : CompactCreativeSeq r)
    (initBit : Bool) (i : Fin r) : ℕ :=
  c.cellDegree initBit i + if SimpleGraph.thresholdBagType initBit i.val then 1 else 0

/-- Definitional expansion of `CompactCreativeSeq.cellEigenvalue`. -/
lemma CompactCreativeSeq.cellEigenvalue_def {r : ℕ} (c : CompactCreativeSeq r)
    (initBit : Bool) (i : Fin r) :
    c.cellEigenvalue initBit i =
      c.cellDegree initBit i + if SimpleGraph.thresholdBagType initBit i.val then 1 else 0 := rfl

/-- For every non-initial vertex `u` (`0 < (c.cellEquiv u).val`) of `c.toGraphWith initBit`, the
eigenvalue `bcsLaplacianEigenvalue (c.toBCS initBit) (c.cellEquiv u)` equals
`c.cellEigenvalue initBit u.1`, i.e., `ρ_{u.1}` if cell `u.1` is a coclique and `ρ_{u.1} + 1` if
cell `u.1` is a clique. -/
theorem bcsLaplacianEigenvalue_eq_cellEigenvalue {r : ℕ} (c : CompactCreativeSeq r)
    (initBit : Bool) (u : Σ i : Fin r, Fin (c.sizes i))
    (hu : 0 < (c.cellEquiv u).val) :
    bcsLaplacianEigenvalue (c.toBCS initBit) (c.cellEquiv u) =
      c.cellEigenvalue initBit u.1 := by
  have hne0 : (c.cellEquiv u).val ≠ 0 := by omega
  rw [bcsLaplacianEigenvalue_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne0 h)),
    c.toBCS_cellEquiv, CompactCreativeSeq.cellEigenvalue_def]
  have hdeg : (SimpleGraph.thresholdSeqGraph (c.toBCS initBit)).degree (c.cellEquiv u) =
      (c.toGraphWith initBit).degree u := by
    rw [← c.toGraphWithIsoSeq_apply initBit u]
    exact (c.toGraphWithIsoSeq initBit).degree_eq u
  rw [hdeg, c.degree_toGraphWith_eq_cellDegree]

private def cellDegTerm {r : ℕ} (c : CompactCreativeSeq r) (initBit : Bool)
    (i j : Fin r) : ℕ :=
  if j < i then (if SimpleGraph.thresholdBagType initBit i.val then c.sizes j else 0)
  else if j = i then (if SimpleGraph.thresholdBagType initBit i.val then c.sizes i - 1 else 0)
  else (if SimpleGraph.thresholdBagType initBit j.val then c.sizes j else 0)

private lemma cellEigenvalue_lt_of_lt {r : ℕ} (c : CompactCreativeSeq r) (initBit : Bool)
    {i₁ i₂ : Fin r} (hij : i₁ < i₂) :
    c.cellEigenvalue initBit i₁ ≠ c.cellEigenvalue initBit i₂ := by
  have _ : NeZero r := ⟨c.pos_r.ne'⟩
  have hsum : ∀ i : Fin r, c.cellDegree initBit i = ∑ j : Fin r, cellDegTerm c initBit i j :=
    fun i ↦ c.cellDegree_apply initBit i
  rw [CompactCreativeSeq.cellEigenvalue_def, CompactCreativeSeq.cellEigenvalue_def,
    hsum i₁, hsum i₂]
  cases hb1 : SimpleGraph.thresholdBagType initBit i₁.val <;>
    cases hb2 : SimpleGraph.thresholdBagType initBit i₂.val
  · simp only [↓reduceIte, Bool.false_eq_true]
    have hne : i₂.val ≠ i₁.val + 1 := fun heq ↦ by
      have hs := SimpleGraph.thresholdBagType_succ initBit i₁.val
      rw [← heq, hb1, hb2] at hs; exact Bool.false_ne_true hs
    let k : Fin r := ⟨i₁.val + 1, by have := i₂.isLt; omega⟩
    have hk1 : i₁ < k := Fin.mk_lt_mk.mpr (by omega)
    have hk2 : k < i₂ := Fin.mk_lt_mk.mpr (by have : i₁.val < i₂.val := hij; omega)
    have hkb : SimpleGraph.thresholdBagType initBit k.val = true := by
      dsimp [k]; rw [SimpleGraph.thresholdBagType_succ, hb1]; rfl
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin r)),
        cellDegTerm c initBit i₂ j ≤ cellDegTerm c initBit i₁ j := fun j _ ↦ by
      dsimp only [cellDegTerm]
      rcases le_or_gt j i₂ with hj₂ | hj₂
      · rcases lt_or_eq_of_le hj₂ with hlt | rfl <;> simp [*]
      · have hj₁ : i₁ < j := hij.trans hj₂
        simp [not_lt_of_gt hj₂, hj₂.ne', not_lt_of_gt hj₁, hj₁.ne']
    have hk_lt : cellDegTerm c initBit i₂ k < cellDegTerm c initBit i₁ k := by
      have hpos := c.pos_sizes k
      simp [cellDegTerm, hk2, not_lt_of_gt hk1, hk1.ne', hkb, hb2]; omega
    have hlt := Finset.sum_lt_sum hle ⟨k, Finset.mem_univ k, hk_lt⟩
    omega
  · simp only [↓reduceIte, Bool.false_eq_true]
    let z : Fin r := ⟨0, c.pos_r⟩
    have hpair_le : ∀ j ∈ (Finset.univ : Finset (Fin r)),
        j ≠ z → j ≠ i₁ → j ≠ i₂ →
        cellDegTerm c initBit i₁ j ≤ cellDegTerm c initBit i₂ j := fun j _ _ hj1 hj2 ↦ by
      dsimp only [cellDegTerm]
      rcases lt_trichotomy j i₁ with hlt1 | rfl | hgt1
      · have hlt2 : j < i₂ := hlt1.trans hij
        simp [hlt1, hb1, hlt2, hb2]
      · exact absurd rfl hj1
      · rcases lt_trichotomy j i₂ with hlt2 | rfl | hgt2
        · simp [not_lt_of_gt hgt1, hj1, hlt2, hb2]; split_ifs <;> omega
        · exact absurd rfl hj2
        · simp [not_lt_of_gt hgt1, hj1, not_lt_of_gt hgt2, hj2]
    let f₁ := cellDegTerm c initBit i₁
    let f₂ := cellDegTerm c initBit i₂
    by_cases hi1_0 : i₁ = z
    · subst hi1_0
      have hmem2 : i₂ ∈ Finset.univ.erase z :=
        Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ _⟩
      have hs1_eq : ∑ j : Fin r, f₁ j =
          f₁ z + (f₁ i₂ + ∑ j ∈ (Finset.univ.erase z).erase i₂, f₁ j) := by
        rw [← Finset.add_sum_erase Finset.univ f₁ (Finset.mem_univ z),
          ← Finset.add_sum_erase (Finset.univ.erase z) f₁ hmem2]
      have hs2_eq : ∑ j : Fin r, f₂ j =
          f₂ z + (f₂ i₂ + ∑ j ∈ (Finset.univ.erase z).erase i₂, f₂ j) := by
        rw [← Finset.add_sum_erase Finset.univ f₂ (Finset.mem_univ z),
          ← Finset.add_sum_erase (Finset.univ.erase z) f₂ hmem2]
      have hrest : ∑ j ∈ (Finset.univ.erase z).erase i₂, f₁ j ≤
          ∑ j ∈ (Finset.univ.erase z).erase i₂, f₂ j :=
        Finset.sum_le_sum fun j hj ↦ hpair_le j (Finset.mem_univ j)
          (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          (Finset.mem_erase.mp hj).1
      have hf1_0 : f₁ z = 0 := by simp [f₁, cellDegTerm, hb1]
      have hf1_2 : f₁ i₂ = c.sizes i₂ := by
        simp [f₁, cellDegTerm, not_lt_of_gt hij, hij.ne', hb2]
      have hf2_0 : f₂ z = c.sizes z := by simp [f₂, cellDegTerm, hij, hb2]
      have hf2_2 : f₂ i₂ = c.sizes i₂ - 1 := by simp [f₂, cellDegTerm, hb2]
      have h2 : 2 ≤ c.sizes z := c.two_le_head
      have hpos2 := c.pos_sizes i₂
      rw [hs1_eq, hs2_eq, hf1_0, hf1_2, hf2_0, hf2_2]; omega
    · have h01 : z ≠ i₁ := Ne.symm hi1_0
      have h02 : z ≠ i₂ := by
        intro heq; have hle0 : z ≤ i₁ := Fin.zero_le i₁
        rw [heq] at hle0; exact not_lt_of_ge hle0 hij
      have hmem1 : i₁ ∈ Finset.univ.erase z :=
        Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
      have hmem2 : i₂ ∈ (Finset.univ.erase z).erase i₁ :=
        Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ _⟩⟩
      have hs1_eq : ∑ j : Fin r, f₁ j =
          f₁ z + (f₁ i₁ + (f₁ i₂ + ∑ j ∈ ((Finset.univ.erase z).erase i₁).erase i₂, f₁ j)) := by
        rw [← Finset.add_sum_erase Finset.univ f₁ (Finset.mem_univ z),
          ← Finset.add_sum_erase (Finset.univ.erase z) f₁ hmem1,
          ← Finset.add_sum_erase ((Finset.univ.erase z).erase i₁) f₁ hmem2]
      have hs2_eq : ∑ j : Fin r, f₂ j =
          f₂ z + (f₂ i₁ + (f₂ i₂ + ∑ j ∈ ((Finset.univ.erase z).erase i₁).erase i₂, f₂ j)) := by
        rw [← Finset.add_sum_erase Finset.univ f₂ (Finset.mem_univ z),
          ← Finset.add_sum_erase (Finset.univ.erase z) f₂ hmem1,
          ← Finset.add_sum_erase ((Finset.univ.erase z).erase i₁) f₂ hmem2]
      have hrest : ∑ j ∈ ((Finset.univ.erase z).erase i₁).erase i₂, f₁ j ≤
          ∑ j ∈ ((Finset.univ.erase z).erase i₁).erase i₂, f₂ j :=
        Finset.sum_le_sum fun j hj ↦ hpair_le j (Finset.mem_univ j)
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
          (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          (Finset.mem_erase.mp hj).1
      have h0_lt1 : z < i₁ := lt_of_le_of_ne (Fin.zero_le i₁) h01
      have h0_lt2 : z < i₂ := h0_lt1.trans hij
      have hf1_0 : f₁ z = 0 := by simp [f₁, cellDegTerm, h0_lt1, hb1]
      have hf1_1 : f₁ i₁ = 0 := by simp [f₁, cellDegTerm, hb1]
      have hf1_2 : f₁ i₂ = c.sizes i₂ := by
        simp [f₁, cellDegTerm, not_lt_of_gt hij, hij.ne', hb2]
      have hf2_0 : f₂ z = c.sizes z := by simp [f₂, cellDegTerm, h0_lt2, hb2]
      have hf2_1 : f₂ i₁ = c.sizes i₁ := by simp [f₂, cellDegTerm, hij, hb2]
      have hf2_2 : f₂ i₂ = c.sizes i₂ - 1 := by simp [f₂, cellDegTerm, hb2]
      have h2 : 2 ≤ c.sizes z := c.two_le_head
      have hpos1 := c.pos_sizes i₁
      have hpos2 := c.pos_sizes i₂
      rw [hs1_eq, hs2_eq, hf1_0, hf1_1, hf1_2, hf2_0, hf2_1, hf2_2]; omega
  · simp only [↓reduceIte, Bool.false_eq_true]
    let z : Fin r := ⟨0, c.pos_r⟩
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin r)),
        cellDegTerm c initBit i₂ j ≤ cellDegTerm c initBit i₁ j := fun j _ ↦ by
      dsimp only [cellDegTerm]
      rcases le_or_gt j i₂ with hj₂ | hj₂
      · rcases lt_or_eq_of_le hj₂ with hlt | rfl <;> simp [*]
      · have hj₁ : i₁ < j := hij.trans hj₂
        simp [not_lt_of_gt hj₂, hj₂.ne', not_lt_of_gt hj₁, hj₁.ne']
    have h0_lt : cellDegTerm c initBit i₂ z < cellDegTerm c initBit i₁ z := by
      have h02 : z < i₂ := lt_of_le_of_lt (Fin.zero_le i₁) hij
      have h01 : z ≤ i₁ := Fin.zero_le i₁
      have h2 : 2 ≤ c.sizes z := c.two_le_head
      rcases lt_or_eq_of_le h01 with hlt | heq
      · simp [cellDegTerm, h02, hb2, hlt, hb1]; omega
      · rw [← heq] at hb1 ⊢
        simp [cellDegTerm, h02, hb2, hb1]; omega
    have hlt := Finset.sum_lt_sum hle ⟨z, Finset.mem_univ z, h0_lt⟩
    omega
  · simp only [↓reduceIte]
    have hne : i₂.val ≠ i₁.val + 1 := fun heq ↦ by
      have hs := SimpleGraph.thresholdBagType_succ initBit i₁.val
      rw [← heq, hb1, hb2] at hs; exact Bool.false_ne_true hs.symm
    let k : Fin r := ⟨i₁.val + 1, by have := i₂.isLt; omega⟩
    have hk1 : i₁ < k := Fin.mk_lt_mk.mpr (by omega)
    have hk2 : k < i₂ := Fin.mk_lt_mk.mpr (by have : i₁.val < i₂.val := hij; omega)
    have hkb : SimpleGraph.thresholdBagType initBit k.val = false := by
      dsimp [k]; rw [SimpleGraph.thresholdBagType_succ, hb1]; rfl
    let f₁ := cellDegTerm c initBit i₁
    let f₂ := cellDegTerm c initBit i₂
    have hmem2 : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ _⟩
    have hmemk : k ∈ (Finset.univ.erase i₁).erase i₂ :=
      Finset.mem_erase.mpr ⟨hk2.ne, Finset.mem_erase.mpr ⟨hk1.ne', Finset.mem_univ _⟩⟩
    have hs1_eq : ∑ j : Fin r, f₁ j =
        f₁ i₁ + (f₁ i₂ + (f₁ k + ∑ j ∈ ((Finset.univ.erase i₁).erase i₂).erase k, f₁ j)) := by
      rw [← Finset.add_sum_erase Finset.univ f₁ (Finset.mem_univ i₁),
        ← Finset.add_sum_erase (Finset.univ.erase i₁) f₁ hmem2,
        ← Finset.add_sum_erase ((Finset.univ.erase i₁).erase i₂) f₁ hmemk]
    have hs2_eq : ∑ j : Fin r, f₂ j =
        f₂ i₁ + (f₂ i₂ + (f₂ k + ∑ j ∈ ((Finset.univ.erase i₁).erase i₂).erase k, f₂ j)) := by
      rw [← Finset.add_sum_erase Finset.univ f₂ (Finset.mem_univ i₁),
        ← Finset.add_sum_erase (Finset.univ.erase i₁) f₂ hmem2,
        ← Finset.add_sum_erase ((Finset.univ.erase i₁).erase i₂) f₂ hmemk]
    have hrest : ∑ j ∈ ((Finset.univ.erase i₁).erase i₂).erase k, f₁ j ≤
        ∑ j ∈ ((Finset.univ.erase i₁).erase i₂).erase k, f₂ j := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      have hj2 : j ≠ i₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hj1 : j ≠ i₁ :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
      dsimp only [f₁, f₂, cellDegTerm]
      rcases lt_trichotomy j i₁ with hlt1 | rfl | hgt1
      · have hlt2 : j < i₂ := hlt1.trans hij
        simp [hlt1, hb1, hlt2, hb2]
      · exact absurd rfl hj1
      · rcases lt_trichotomy j i₂ with hlt2 | rfl | hgt2
        · simp [not_lt_of_gt hgt1, hj1, hlt2, hb2]; split_ifs <;> omega
        · exact absurd rfl hj2
        · simp [not_lt_of_gt hgt1, hj1, not_lt_of_gt hgt2, hj2]
    have hf1_1 : f₁ i₁ = c.sizes i₁ - 1 := by simp [f₁, cellDegTerm, hb1]
    have hf1_2 : f₁ i₂ = c.sizes i₂ := by
      simp [f₁, cellDegTerm, not_lt_of_gt hij, hij.ne', hb2]
    have hf1_k : f₁ k = 0 := by simp [f₁, cellDegTerm, not_lt_of_gt hk1, hk1.ne', hkb]
    have hf2_1 : f₂ i₁ = c.sizes i₁ := by simp [f₂, cellDegTerm, hij, hb2]
    have hf2_2 : f₂ i₂ = c.sizes i₂ - 1 := by simp [f₂, cellDegTerm, hb2]
    have hf2_k : f₂ k = c.sizes k := by simp [f₂, cellDegTerm, hk2, hb2]
    have hpos1 := c.pos_sizes i₁
    have hpos2 := c.pos_sizes i₂
    have hposk := c.pos_sizes k
    rw [hs1_eq, hs2_eq, hf1_1, hf1_2, hf1_k, hf2_1, hf2_2, hf2_k]; omega

/-- The `r` cell eigenvalues `c.cellEigenvalue initBit i` (`i : Fin r`) are pairwise distinct. -/
theorem CompactCreativeSeq.cellEigenvalue_injective {r : ℕ} (c : CompactCreativeSeq r)
    (initBit : Bool) : Function.Injective (c.cellEigenvalue initBit) := fun i₁ i₂ heq ↦ by
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact absurd heq (cellEigenvalue_lt_of_lt c initBit hlt)
  · rfl
  · exact absurd heq.symm (cellEigenvalue_lt_of_lt c initBit hgt)

/-- Every cell eigenvalue of a connected compact creative sequence graph `c.toGraph` is strictly
positive. -/
theorem CompactCreativeSeq.cellEigenvalue_toGraph_pos {r : ℕ} (c : CompactCreativeSeq r)
    (i : Fin r) : 0 < c.cellEigenvalue (decide (Odd r)) i := by
  rw [CompactCreativeSeq.cellEigenvalue_def]
  cases hb : SimpleGraph.thresholdBagType (decide (Odd r)) i.val
  · have hlast : SimpleGraph.thresholdBagType (decide (Odd r)) (r - 1) = true := by
      rw [← c.connected_toGraphWith_iff]; exact c.connected_toGraph
    let last : Fin r := ⟨r - 1, Nat.sub_lt c.pos_r Nat.one_pos⟩
    have hne : i ≠ last := fun h ↦ by
      rw [h, show last.val = r - 1 from rfl, hlast] at hb; exact Bool.false_ne_true hb.symm
    have hlt : i < last := lt_of_le_of_ne (Fin.le_def.mpr (by have := i.isLt; dsimp [last]; omega))
      hne
    have hterm_le : c.sizes last ≤ c.cellDegree (decide (Odd r)) i := by
      rw [c.cellDegree_apply]
      have hle_single := Finset.single_le_sum (f := fun j : Fin r ↦
          if j < i then
            (if SimpleGraph.thresholdBagType (decide (Odd r)) i.val then c.sizes j else 0)
          else if j = i then
            (if SimpleGraph.thresholdBagType (decide (Odd r)) i.val then c.sizes i - 1 else 0)
          else (if SimpleGraph.thresholdBagType (decide (Odd r)) j.val then c.sizes j else 0))
        (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ last)
      simpa [not_lt_of_gt hlt, hlt.ne', show last.val = r - 1 from rfl, hlast] using hle_single
    have hpos := c.pos_sizes last
    omega
  · simp

/-- For `1 ≤ r` and any `c : CompactCreativeSeq r`, the Laplacian spectrum multiset of
`c.toGraphWith initBit` consists of `0` together with `c.cellEigenvalue initBit i` repeated
`c.sizes i - 1` times for `i = 0` and `c.sizes i` times for `0 < i.val`. -/
theorem laplacianSpectrumMultiset_compactCreativeSeq {r : ℕ} (hr : 1 ≤ r)
    (c : CompactCreativeSeq r) (initBit : Bool) :
    laplacianSpectrumMultiset (c.toGraphWith initBit) =
      (0 : ℝ) ::ₘ
        ∑ i : Fin r, Multiset.replicate (c.sizes i - if i.val = 0 then 1 else 0)
          ((c.cellEigenvalue initBit i : ℕ) : ℝ) := by
  rw [iso_laplacianSpectrumMultiset_eq (c.toGraphWithIsoSeq initBit),
    laplacianSpectrumMultiset_thresholdSeqGraph]
  have huniv_eq : (Finset.univ : Finset (Fin c.order)).val =
      (Finset.univ : Finset (Σ i : Fin r, Fin (c.sizes i))).val.map c.cellEquiv := by
    have hmap : Finset.univ.map c.cellEquiv.toEmbedding = (Finset.univ : Finset (Fin c.order)) := by
      ext k; simp
    rw [← hmap, Finset.map_val]
    rfl
  rw [huniv_eq, Multiset.map_map]
  let u₀ : Σ i : Fin r, Fin (c.sizes i) := ⟨⟨0, hr⟩, ⟨0, c.pos_sizes ⟨0, hr⟩⟩⟩
  have hu₀_val : (c.cellEquiv u₀).val = 0 := by
    rw [c.cellEquiv_apply_val, finSigmaFinEquiv_apply]
    have hsum : (∑ k : Fin (⟨0, hr⟩ : Fin r), c.sizes (Fin.castLE (by omega) k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by have hk : k.val < 0 := k.isLt; omega
    simp [u₀]
  have hne_val : ∀ u : Σ i : Fin r, Fin (c.sizes i), u ≠ u₀ → 0 < (c.cellEquiv u).val :=
    fun u hne ↦ by
      by_contra h0
      have heq : c.cellEquiv u = c.cellEquiv u₀ := Fin.ext (by omega)
      exact hne (c.cellEquiv.injective heq)
  rw [← Finset.insert_erase (Finset.mem_univ u₀),
    Finset.insert_val_of_notMem (Finset.notMem_erase u₀ _), Multiset.map_cons]
  have hzero : ((bcsLaplacianEigenvalue (c.toBCS initBit) (c.cellEquiv u₀) : ℕ) : ℝ) = 0 := by
    simp [bcsLaplacianEigenvalue_def, hu₀_val]
  dsimp only [Function.comp_apply]
  rw [hzero]
  congr 1
  have hmap_erase : ((Finset.univ.erase u₀).val.map
      ((fun j : Fin c.order ↦ ((bcsLaplacianEigenvalue (c.toBCS initBit) j : ℕ) : ℝ)) ∘
        c.cellEquiv)) =
      (Finset.univ.erase u₀).val.map
        (fun u : Σ i : Fin r, Fin (c.sizes i) ↦ ((c.cellEigenvalue initBit u.1 : ℕ) : ℝ)) := by
    refine Multiset.map_congr rfl fun u hu ↦ ?_
    have hne : u ≠ u₀ := (Finset.mem_erase.mp hu).1
    simp only [Function.comp_apply,
      bcsLaplacianEigenvalue_eq_cellEigenvalue c initBit u (hne_val u hne)]
  rw [hmap_erase]
  ext x
  rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val, Finset.card_filter,
    Multiset.count_sum']
  have hsigma : (∑ u ∈ Finset.univ.erase u₀,
      if x = ((c.cellEigenvalue initBit u.1 : ℕ) : ℝ) then 1 else 0) =
      ∑ i : Fin r,
        (if x = ((c.cellEigenvalue initBit i : ℕ) : ℝ) then
          c.sizes i - if i.val = 0 then 1 else 0 else 0) := by
    have hs := Finset.add_sum_erase Finset.univ
      (fun u : Σ i : Fin r, Fin (c.sizes i) ↦
        if x = ((c.cellEigenvalue initBit u.1 : ℕ) : ℝ) then 1 else 0)
      (Finset.mem_univ u₀)
    have htot : (∑ u : Σ i : Fin r, Fin (c.sizes i),
        if x = ((c.cellEigenvalue initBit u.1 : ℕ) : ℝ) then 1 else 0) =
        ∑ i : Fin r, if x = ((c.cellEigenvalue initBit i : ℕ) : ℝ) then c.sizes i else 0 := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    have hcell : ∀ i : Fin r,
        (if x = ((c.cellEigenvalue initBit i : ℕ) : ℝ) then c.sizes i else 0) =
        (if x = ((c.cellEigenvalue initBit i : ℕ) : ℝ) then
          c.sizes i - if i.val = 0 then 1 else 0 else 0) +
        if i = ⟨0, hr⟩ then
          (if x = ((c.cellEigenvalue initBit u₀.1 : ℕ) : ℝ) then 1 else 0) else 0 := fun i ↦ by
      by_cases hi0 : i.val = 0
      · have hieq : i = ⟨0, hr⟩ := Fin.ext hi0
        subst hieq
        have hpos := c.pos_sizes ⟨0, hr⟩
        simp only [u₀, ↓reduceIte]; split_ifs <;> omega
      · have hine : i ≠ ⟨0, hr⟩ := fun h ↦ hi0 (congrArg Fin.val h)
        simp [hi0, hine]
    rw [htot, Finset.sum_congr rfl fun i _ ↦ hcell i, Finset.sum_add_distrib,
      Finset.sum_ite_eq'] at hs
    simp only [Finset.mem_univ, ↓reduceIte] at hs
    omega
  rw [hsigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Multiset.count_replicate]
  by_cases hxeq : x = ((c.cellEigenvalue initBit i : ℕ) : ℝ)
  · simp [hxeq]
  · simp [hxeq, Ne.symm hxeq]

private lemma laplacianSpectrumMultiset_toGraph_eq {r : ℕ} (c : CompactCreativeSeq r) :
    laplacianSpectrumMultiset c.toGraph =
      laplacianSpectrumMultiset (c.toGraphWith (decide (Odd r))) :=
  iso_laplacianSpectrumMultiset_eq
    { toEquiv := Equiv.refl _
      map_rel_iff' := fun {_ _} ↦ by simp [CompactCreativeSeq.toGraph_def] }

/-- Explicit cell-multiplicity formula for the nonzero Laplacian eigenvalues of `c.toGraph`: each
`c.cellEigenvalue (decide (Odd r)) i` has multiplicity `c.sizes i - 1` if `i = 0` and
`c.sizes i` if `0 < i.val`. -/
theorem count_laplacianSpectrumMultiset_toGraph {r : ℕ} (c : CompactCreativeSeq r) (i : Fin r) :
    Multiset.count ((c.cellEigenvalue (decide (Odd r)) i : ℕ) : ℝ)
        (laplacianSpectrumMultiset c.toGraph) =
      c.sizes i - if i.val = 0 then 1 else 0 := by
  rw [laplacianSpectrumMultiset_toGraph_eq, laplacianSpectrumMultiset_compactCreativeSeq c.pos_r]
  have hpos : 0 < c.cellEigenvalue (decide (Odd r)) i := c.cellEigenvalue_toGraph_pos i
  have hne0 : (0 : ℝ) ≠ ((c.cellEigenvalue (decide (Odd r)) i : ℕ) : ℝ) := by
    exact_mod_cast hpos.ne
  rw [Multiset.count_cons_of_ne hne0.symm, Multiset.count_sum']
  have hterm : ∀ j : Fin r,
      Multiset.count ((c.cellEigenvalue (decide (Odd r)) i : ℕ) : ℝ)
          (Multiset.replicate (c.sizes j - if j.val = 0 then 1 else 0)
            ((c.cellEigenvalue (decide (Odd r)) j : ℕ) : ℝ)) =
        if j = i then c.sizes i - if i.val = 0 then 1 else 0 else 0 := fun j ↦ by
    rw [Multiset.count_replicate]
    by_cases hji : j = i
    · subst hji; simp
    · have hne : ((c.cellEigenvalue (decide (Odd r)) j : ℕ) : ℝ) ≠
          ((c.cellEigenvalue (decide (Odd r)) i : ℕ) : ℝ) :=
        Nat.cast_injective.ne ((c.cellEigenvalue_injective (decide (Odd r))).ne hji)
      simp [hji, hne]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq']
  simp

/-- The eigenvalue `0` appears with multiplicity `1` in `laplacianSpectrumMultiset c.toGraph`. -/
theorem count_zero_laplacianSpectrumMultiset_toGraph {r : ℕ} (c : CompactCreativeSeq r) :
    Multiset.count (0 : ℝ) (laplacianSpectrumMultiset c.toGraph) = 1 := by
  rw [laplacianSpectrumMultiset_toGraph_eq, laplacianSpectrumMultiset_compactCreativeSeq c.pos_r,
    Multiset.count_cons_self, Multiset.count_sum']
  have hzero : ∀ i : Fin r,
      Multiset.count (0 : ℝ)
        (Multiset.replicate (c.sizes i - if i.val = 0 then 1 else 0)
          ((c.cellEigenvalue (decide (Odd r)) i : ℕ) : ℝ)) = 0 := fun i ↦ by
    rw [Multiset.count_replicate, ite_eq_right]
    intro h
    exact absurd h (by exact_mod_cast (c.cellEigenvalue_toGraph_pos i).ne')
  simp [hzero]

end CellMultiplicities

/-! ### Commutative Algebra of Threshold Laplacian Matrices -/

section ThresholdLaplacianAlgebra

/-- Diagonal representation of `(SimpleGraph.thresholdSeqGraph b).lapMatrix ℝ` in the standard
orthogonal Laplacian eigenbasis `standardLaplacianBasis n`. -/
theorem toMatrix_standardLaplacianBasis_thresholdSeqGraph {n : ℕ} (b : Fin n → Bool) :
    LinearMap.toMatrix (standardLaplacianBasis n) (standardLaplacianBasis n)
        (Matrix.toLin' ((SimpleGraph.thresholdSeqGraph b).lapMatrix ℝ)) =
      Matrix.diagonal (fun j : Fin n ↦ (bcsLaplacianEigenvalue b j : ℝ)) := by
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, standardLaplacianBasis_apply,
    mulVec_standardLaplacianEigvec_thresholdSeqGraph, map_smul, ← standardLaplacianBasis_apply,
    Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, Matrix.diagonal_apply,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Any two creation-sequence threshold graphs on `Fin n` have commuting Laplacian matrices. -/
theorem commute_lapMatrix_thresholdSeqGraph {n : ℕ} (b₁ b₂ : Fin n → Bool) :
    Commute ((SimpleGraph.thresholdSeqGraph b₁).lapMatrix ℝ)
      ((SimpleGraph.thresholdSeqGraph b₂).lapMatrix ℝ) := by
  let B := standardLaplacianBasis n
  let L₁ := (SimpleGraph.thresholdSeqGraph b₁).lapMatrix ℝ
  let L₂ := (SimpleGraph.thresholdSeqGraph b₂).lapMatrix ℝ
  have hmat : LinearMap.toMatrix B B (Matrix.toLin' (L₁ * L₂)) =
      LinearMap.toMatrix B B (Matrix.toLin' (L₂ * L₁)) := by
    dsimp only [L₁, L₂]
    rw [Matrix.toLin'_mul ((SimpleGraph.thresholdSeqGraph b₁).lapMatrix ℝ)
        ((SimpleGraph.thresholdSeqGraph b₂).lapMatrix ℝ),
      Matrix.toLin'_mul ((SimpleGraph.thresholdSeqGraph b₂).lapMatrix ℝ)
        ((SimpleGraph.thresholdSeqGraph b₁).lapMatrix ℝ),
      LinearMap.toMatrix_comp B B B, LinearMap.toMatrix_comp B B B,
      toMatrix_standardLaplacianBasis_thresholdSeqGraph,
      toMatrix_standardLaplacianBasis_thresholdSeqGraph, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1; ext j; ring
  have hlin : Matrix.toLin' (L₁ * L₂) = Matrix.toLin' (L₂ * L₁) :=
    (LinearMap.toMatrix B B).injective hmat
  exact Matrix.toLin'.injective hlin

/-- The `ℝ`-linear span of the Laplacian matrices `(SimpleGraph.thresholdSeqGraph b).lapMatrix ℝ`
over all `b : Fin n → Bool`. -/
@[expose, nolint defsWithUnderscore]
def thresholdLaplacianSpan (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  Submodule.span ℝ (Set.range fun b : Fin n → Bool ↦ (SimpleGraph.thresholdSeqGraph b).lapMatrix ℝ)

/-- Restricting the generating set of `thresholdLaplacianSpan n` to valid binary creative sequences
(`IsBinaryCreativeSeq b`) yields the exact same linear span. -/
theorem thresholdLaplacianSpan_eq_span_bcs (n : ℕ) :
    thresholdLaplacianSpan n =
      Submodule.span ℝ {L | ∃ b : Fin n → Bool, IsBinaryCreativeSeq b ∧
        L = (SimpleGraph.thresholdSeqGraph b).lapMatrix ℝ} := by
  refine le_antisymm ?_ (Submodule.span_mono fun _ ⟨b, _, hb⟩ ↦ ⟨b, hb.symm⟩)
  rw [thresholdLaplacianSpan, Submodule.span_le]
  rintro _ ⟨b, rfl⟩
  apply Submodule.subset_span
  by_cases h1 : 1 < n
  · have h0 : 0 < n := by omega
    refine ⟨Function.update b ⟨0, h0⟩ (b ⟨1, h1⟩), fun h0' h1' ↦ ?_, ?_⟩
    · have hz : (⟨0, h0'⟩ : Fin n) = ⟨0, h0⟩ := Fin.ext rfl
      have ho : (⟨1, h1'⟩ : Fin n) = ⟨1, h1⟩ := Fin.ext rfl
      rw [hz, ho, Function.update_self,
        Function.update_of_ne (Fin.ne_of_gt (Fin.mk_lt_mk.mpr Nat.zero_lt_one))]
    · have hG := (SimpleGraph.thresholdSeqGraph_update_zero h0 b (b ⟨1, h1⟩)).symm
      have hadj : ∀ u v, (SimpleGraph.thresholdSeqGraph b).Adj u v ↔
          (SimpleGraph.thresholdSeqGraph (Function.update b ⟨0, h0⟩ (b ⟨1, h1⟩))).Adj u v :=
        fun u v ↦ by rw [hG]
      have hcard : ∀ i, (SimpleGraph.thresholdSeqGraph b).neighborFinset i =
          (SimpleGraph.thresholdSeqGraph
            (Function.update b ⟨0, h0⟩ (b ⟨1, h1⟩))).neighborFinset i := fun i ↦ by
        ext v; simp [SimpleGraph.mem_neighborFinset]
      ext i j
      simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
        Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
        ← SimpleGraph.card_neighborFinset_eq_degree, hadj, hcard]
  · exact ⟨b, fun _ h1' ↦ absurd h1' h1, rfl⟩

/-- Every two matrices in `thresholdLaplacianSpan n` commute. -/
theorem commute_of_mem_thresholdLaplacianSpan {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ thresholdLaplacianSpan n) (hB : B ∈ thresholdLaplacianSpan n) :
    Commute A B := by
  induction hA using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨b₁, rfl⟩
    induction hB using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨b₂, rfl⟩
      exact commute_lapMatrix_thresholdSeqGraph b₁ b₂
    | zero => exact Commute.zero_right _
    | add u v _ _ ihu ihv => exact ihu.add_right ihv
    | smul c u _ ihu => exact ihu.smul_right c
  | zero => exact Commute.zero_left _
  | add u v _ _ ihu ihv => exact ihu.add_left ihv
  | smul c u _ ihu => exact ihu.smul_left c

/-- Single-join binary creative sequence on `Fin n` with a single `true` bit at index `k`. -/
@[nolint defsWithUnderscore]
def singleJoinBCS (n : ℕ) (k : Fin n) : Fin n → Bool :=
  fun i ↦ decide (i = k)

private lemma bcsLaplacianEigenvalue_singleJoinBCS {n : ℕ} (k : Fin n) (hk : 0 < k.val)
    (j : Fin n) :
    bcsLaplacianEigenvalue (singleJoinBCS n k) j =
      if j.val = 0 then 0
      else if j.val < k.val then 1
      else if j = k then k.val + 1
      else 0 := by
  by_cases hj0 : j.val = 0
  · simp [bcsLaplacianEigenvalue_def, hj0]
  · simp only [bcsLaplacianEigenvalue_def, hj0, ↓reduceIte]
    let G := SimpleGraph.thresholdSeqGraph (singleJoinBCS n k)
    have hdeg_eq : ∀ u : Fin n, G.degree u =
        (Finset.univ.filter fun v : Fin n ↦ u ≠ v ∧ max u v = k).card := fun u ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext v
      simp [G, SimpleGraph.thresholdSeqGraph_adj, singleJoinBCS]
    by_cases hjlt : j.val < k.val
    · have hjk : j ≠ k := Fin.ne_of_lt hjlt
      have hsing : (Finset.univ.filter fun v : Fin n ↦ j ≠ v ∧ max j v = k) = {k} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨_, hm⟩ ↦ ?_, fun hv ↦ ?_⟩
        · rcases le_total j v with hjv | hvj
          · rwa [max_eq_right hjv] at hm
          · rw [max_eq_left hvj] at hm; exact absurd hm hjk
        · subst hv; exact ⟨hjk, max_eq_right (Fin.le_def.mpr hjlt.le)⟩
      rw [hdeg_eq j, hsing, Finset.card_singleton]
      simp [hjlt, hjk, singleJoinBCS]
    · by_cases hjeq : j = k
      · subst hjeq
        have hlt_set : (Finset.univ.filter fun v : Fin n ↦ j ≠ v ∧ max j v = j) =
            Finset.univ.filter fun v : Fin n ↦ v.val < j.val := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨hne, hm⟩ ↦ ?_, fun hvlt ↦ ?_⟩
          · have hvle : v ≤ j := max_eq_left_iff.mp hm
            exact lt_of_le_of_ne (Fin.le_def.mp hvle) (Fin.val_ne_of_ne hne.symm)
          · exact ⟨Fin.ne_of_gt hvlt, max_eq_left (Fin.le_def.mpr hvlt.le)⟩
        have hcard : (Finset.univ.filter fun v : Fin n ↦ v.val < j.val).card = j.val := by
          have hbij : (Finset.univ.filter fun v : Fin n ↦ v.val < j.val).card =
              (Finset.univ : Finset (Fin j.val)).card :=
            Finset.card_bij (fun v hv ↦ ⟨v.val, (Finset.mem_filter.mp hv).2⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
              (fun k _ ↦ ⟨⟨k.val, k.isLt.trans j.isLt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
          rw [hbij, Finset.card_univ, Fintype.card_fin]
        rw [hdeg_eq j, hlt_set, hcard]
        simp [singleJoinBCS]
      · have hjgt : k.val < j.val := by have := Fin.val_ne_of_ne hjeq; omega
        have hemp : (Finset.univ.filter fun v : Fin n ↦ j ≠ v ∧ max j v = k) = ∅ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro _ hm
          have hle : j ≤ k := hm ▸ le_max_left j v
          have : j.val ≤ k.val := Fin.le_def.mp hle
          omega
        rw [hdeg_eq j, hemp, Finset.card_empty]
        simp [hjlt, hjeq, singleJoinBCS]

/-- The `n - 1` creation-sequence Laplacians
`(SimpleGraph.thresholdSeqGraph (singleJoinBCS n k)).lapMatrix ℝ` for `1 ≤ k.val` are linearly
independent over `ℝ`. -/
theorem linearIndependent_singleJoin_lapMatrix (n : ℕ) :
    LinearIndependent ℝ (fun k : {k : Fin n // 0 < k.val} ↦
      (SimpleGraph.thresholdSeqGraph (singleJoinBCS n k.1)).lapMatrix ℝ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  suffices hstrong : ∀ (m : ℕ) (k : {k : Fin n // 0 < k.val}), n - k.1.val ≤ m → c k = 0 from
    fun k ↦ hstrong (n - k.1.val) k le_rfl
  intro m
  induction m with
  | zero =>
    intro k hk; exfalso; have := k.1.isLt; omega
  | succ m ih =>
    intro k hk
    by_cases hle : n - k.1.val ≤ m
    · exact ih k hle
    · have hkeq : n - k.1.val = m + 1 := by omega
      let B := standardLaplacianBasis n
      have hmat : LinearMap.toMatrix B B
          (Matrix.toLin' (∑ j : {k : Fin n // 0 < k.val},
            c j •
              (SimpleGraph.thresholdSeqGraph (singleJoinBCS n j.1)).lapMatrix ℝ)) = 0 := by
        rw [hc, map_zero, map_zero]
      have hentry := congrFun (congrFun hmat k.1) k.1
      rw [map_sum, map_sum, Matrix.sum_apply] at hentry
      have hterm : ∀ j : {k : Fin n // 0 < k.val},
          (LinearMap.toMatrix B B
            (Matrix.toLin' (c j •
              (SimpleGraph.thresholdSeqGraph (singleJoinBCS n j.1)).lapMatrix ℝ)))
            k.1 k.1 =
          if j = k then c k * ((k.1.val : ℝ) + 1) else 0 := fun j ↦ by
        rw [map_smul, map_smul, Matrix.smul_apply, smul_eq_mul,
          toMatrix_standardLaplacianBasis_thresholdSeqGraph, Matrix.diagonal_apply_eq,
          bcsLaplacianEigenvalue_singleJoinBCS j.1 j.2 k.1]
        by_cases hjk : j = k
        · subst hjk
          simp [show j.1.val ≠ 0 by have := j.2; omega]
        · have hne_val : j.1.val ≠ k.1.val := fun h ↦ hjk (Subtype.ext (Fin.ext h))
          by_cases hklt : k.1.val < j.1.val
          · have hgt : n - j.1.val ≤ m := by omega
            rw [ih j hgt, zero_mul, ite_eq_right_iff.mpr fun h ↦ False.elim (hjk h)]
          · simp [hjk, show k.1.val ≠ 0 by have := k.2; omega, hklt,
              show k.1 ≠ j.1 by exact fun h ↦ hjk (Subtype.ext h.symm)]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq'] at hentry
      simp only [Finset.mem_univ, ↓reduceIte, Matrix.zero_apply] at hentry
      have hpos : (0 : ℝ) < (k.1.val : ℝ) + 1 := by positivity
      exact (mul_eq_zero.mp hentry).resolve_right hpos.ne'

private noncomputable def diagInStandardBasis (n : ℕ) :
    ({j : Fin n // 0 < j.val} → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  Matrix.toLin'.symm.toLinearMap ∘ₗ
    (LinearMap.toMatrix (standardLaplacianBasis n) (standardLaplacianBasis n)).symm.toLinearMap ∘ₗ
    { toFun := fun d ↦ Matrix.diagonal (fun j : Fin n ↦ if hj : 0 < j.val then d ⟨j, hj⟩ else 0)
      map_add' := fun d₁ d₂ ↦ by
        ext i j; simp only [Matrix.diagonal_apply, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun c d ↦ by
        ext i j; simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

private lemma toMatrix_diagInStandardBasis (n : ℕ) (d : {j : Fin n // 0 < j.val} → ℝ) :
    LinearMap.toMatrix (standardLaplacianBasis n) (standardLaplacianBasis n)
        (Matrix.toLin' (diagInStandardBasis n d)) =
      Matrix.diagonal (fun j : Fin n ↦ if hj : 0 < j.val then d ⟨j, hj⟩ else 0) := by
  simp [diagInStandardBasis]

private lemma thresholdLaplacianSpan_eq_range (n : ℕ) :
    thresholdLaplacianSpan n = LinearMap.range (diagInStandardBasis n) := by
  have hle : thresholdLaplacianSpan n ≤ LinearMap.range (diagInStandardBasis n) := by
    rw [thresholdLaplacianSpan, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    refine ⟨fun j ↦ (bcsLaplacianEigenvalue b j.1 : ℝ), ?_⟩
    apply Matrix.toLin'.injective
    apply (LinearMap.toMatrix (standardLaplacianBasis n) (standardLaplacianBasis n)).injective
    rw [toMatrix_diagInStandardBasis, toMatrix_standardLaplacianBasis_thresholdSeqGraph]
    ext i j
    simp only [Matrix.diagonal_apply, bcsLaplacianEigenvalue_def]
    by_cases hij : i = j
    · subst hij
      by_cases hj0 : 0 < i.val
      · have hne0 : i.val ≠ 0 := by omega
        simp [hj0, hne0]
      · have h0 : i.val = 0 := by omega
        simp [h0]
    · simp [hij]
  have hcard : Fintype.card {j : Fin n // 0 < j.val} = n - 1 := by
    have hbij : Fintype.card {j : Fin n // 0 < j.val} = Fintype.card (Fin (n - 1)) :=
      Fintype.card_congr
        { toFun := fun j ↦ ⟨j.1.val - 1, by have := j.1.isLt; have := j.2; omega⟩
          invFun := fun k ↦ ⟨⟨k.val + 1, by have := k.isLt; omega⟩, Nat.succ_pos k.val⟩
          left_inv := fun j ↦ Subtype.ext (Fin.ext (by have := j.2; simp; omega))
          right_inv := fun k ↦ Fin.ext (by simp) }
    rw [hbij, Fintype.card_fin]
  have hfin_le : Module.finrank ℝ (thresholdLaplacianSpan n) ≤ n - 1 := by
    calc Module.finrank ℝ (thresholdLaplacianSpan n)
        ≤ Module.finrank ℝ (LinearMap.range (diagInStandardBasis n)) :=
          Submodule.finrank_mono hle
      _ ≤ Module.finrank ℝ ({j : Fin n // 0 < j.val} → ℝ) :=
          LinearMap.finrank_range_le _
      _ = n - 1 := by simp [hcard]
  have hfin_ge : n - 1 ≤ Module.finrank ℝ (thresholdLaplacianSpan n) := by
    let f : {k : Fin n // 0 < k.val} → thresholdLaplacianSpan n := fun k ↦
      ⟨(SimpleGraph.thresholdSeqGraph (singleJoinBCS n k.1)).lapMatrix ℝ,
        Submodule.subset_span ⟨_, rfl⟩⟩
    have hli : LinearIndependent ℝ f :=
      LinearIndependent.of_comp (thresholdLaplacianSpan n).subtype
        (linearIndependent_singleJoin_lapMatrix n)
    calc n - 1 = Fintype.card {k : Fin n // 0 < k.val} := hcard.symm
      _ ≤ Module.finrank ℝ (thresholdLaplacianSpan n) := hli.fintype_card_le_finrank
  have hrange_le : Module.finrank ℝ (LinearMap.range (diagInStandardBasis n)) ≤ n - 1 :=
    (LinearMap.finrank_range_le _).trans (by simp [hcard])
  have hspan_eq : Module.finrank ℝ (thresholdLaplacianSpan n) = n - 1 :=
    le_antisymm hfin_le hfin_ge
  have hrange_eq : Module.finrank ℝ (LinearMap.range (diagInStandardBasis n)) = n - 1 :=
    le_antisymm hrange_le (hfin_ge.trans (Submodule.finrank_mono hle))
  exact Submodule.eq_of_le_of_finrank_eq hle (hspan_eq.trans hrange_eq.symm)

/-- For every `n : ℕ`, the `ℝ`-linear span `thresholdLaplacianSpan n` of the Laplacian matrices
of creation-sequence threshold graphs on `Fin n` has dimension `n - 1`. -/
theorem finrank_thresholdLaplacianSpan (n : ℕ) :
    Module.finrank ℝ (thresholdLaplacianSpan n) = n - 1 := by
  rw [thresholdLaplacianSpan_eq_range]
  have hinj : Function.Injective (diagInStandardBasis n) := by
    intro d₁ d₂ h
    have h1 := congrArg (fun M ↦
      LinearMap.toMatrix (standardLaplacianBasis n) (standardLaplacianBasis n)
        (Matrix.toLin' M)) h
    rw [toMatrix_diagInStandardBasis, toMatrix_diagInStandardBasis] at h1
    ext j
    have hj := congrFun (congrFun h1 j.1) j.1
    simp only [Matrix.diagonal_apply_eq, j.2, ↓reduceDIte] at hj
    exact hj
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]
  have hbij : Fintype.card {j : Fin n // 0 < j.val} = Fintype.card (Fin (n - 1)) :=
    Fintype.card_congr
      { toFun := fun j ↦ ⟨j.1.val - 1, by have := j.1.isLt; have := j.2; omega⟩
        invFun := fun k ↦ ⟨⟨k.val + 1, by have := k.isLt; omega⟩, Nat.succ_pos k.val⟩
        left_inv := fun j ↦ Subtype.ext (Fin.ext (by have := j.2; simp; omega))
        right_inv := fun k ↦ Fin.ext (by simp) }
  exact hbij.trans (Fintype.card_fin (n - 1))

/-- `thresholdLaplacianSpan n` is closed under matrix multiplication. -/
theorem mul_mem_thresholdLaplacianSpan {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ thresholdLaplacianSpan n) (hB : B ∈ thresholdLaplacianSpan n) :
    A * B ∈ thresholdLaplacianSpan n := by
  rw [thresholdLaplacianSpan_eq_range] at hA hB ⊢
  rcases hA with ⟨d₁, rfl⟩
  rcases hB with ⟨d₂, rfl⟩
  refine ⟨fun j ↦ d₁ j * d₂ j, ?_⟩
  apply Matrix.toLin'.injective
  apply (LinearMap.toMatrix (standardLaplacianBasis n) (standardLaplacianBasis n)).injective
  rw [Matrix.toLin'_mul (diagInStandardBasis n d₁) (diagInStandardBasis n d₂),
    LinearMap.toMatrix_comp (standardLaplacianBasis n) (standardLaplacianBasis n)
      (standardLaplacianBasis n),
    toMatrix_diagInStandardBasis, toMatrix_diagInStandardBasis, toMatrix_diagInStandardBasis,
    Matrix.diagonal_mul_diagonal]
  congr 1; ext j
  split_ifs <;> simp

/-- The `(n - 1)`-dimensional commutative non-unital `ℝ`-subalgebra of `Matrix (Fin n) (Fin n) ℝ`
formed by `thresholdLaplacianSpan n`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def thresholdLaplacianNonUnitalSubalgebra (n : ℕ) :
    NonUnitalSubalgebra ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  (thresholdLaplacianSpan n).toNonUnitalSubalgebra fun _ _ ha hb ↦
    mul_mem_thresholdLaplacianSpan ha hb

/-- Membership in `thresholdLaplacianNonUnitalSubalgebra n` coincides with membership in
`thresholdLaplacianSpan n`. -/
@[simp]
theorem mem_thresholdLaplacianNonUnitalSubalgebra {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ thresholdLaplacianNonUnitalSubalgebra n ↔ A ∈ thresholdLaplacianSpan n := Iff.rfl

/-- For `0 < n`, `thresholdLaplacianNonUnitalSubalgebra n` does not contain the identity matrix
(every matrix in it annihilates the all-ones vector). -/
theorem one_notMem_thresholdLaplacianNonUnitalSubalgebra {n : ℕ} (hn : 0 < n) :
    (1 : Matrix (Fin n) (Fin n) ℝ) ∉ thresholdLaplacianNonUnitalSubalgebra n := by
  intro hmem
  have hzero : ∀ A ∈ thresholdLaplacianSpan n, A *ᵥ (1 : Fin n → ℝ) = 0 := by
    intro A hA
    induction hA using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨b, rfl⟩
      simpa [standardLaplacianEigvec_zero hn, bcsLaplacianEigenvalue_def] using
        mulVec_standardLaplacianEigvec_thresholdSeqGraph b ⟨0, hn⟩
    | zero => simp
    | add u v _ _ ihu ihv => rw [Matrix.add_mulVec, ihu, ihv, add_zero]
    | smul c u _ ihu => rw [Matrix.smul_mulVec, ihu, smul_zero]
  have h1 := congrFun (hzero 1 hmem) ⟨0, hn⟩
  simp at h1

/-- `thresholdLaplacianNonUnitalSubalgebra n` has `ℝ`-dimension `n - 1`. -/
theorem finrank_thresholdLaplacianNonUnitalSubalgebra (n : ℕ) :
    Module.finrank ℝ (thresholdLaplacianNonUnitalSubalgebra n) = n - 1 :=
  finrank_thresholdLaplacianSpan n

/-- Every two matrices in `thresholdLaplacianNonUnitalSubalgebra n` commute. -/
theorem commute_of_mem_thresholdLaplacianNonUnitalSubalgebra {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ thresholdLaplacianNonUnitalSubalgebra n)
    (hB : B ∈ thresholdLaplacianNonUnitalSubalgebra n) :
    Commute A B :=
  commute_of_mem_thresholdLaplacianSpan hA hB

/-- The unital `ℝ`-subalgebra of `Matrix (Fin n) (Fin n) ℝ` generated by the Laplacian matrices of
creation-sequence threshold graphs. -/
@[nolint defsWithUnderscore]
noncomputable def thresholdLaplacianAlgebra (n : ℕ) : Subalgebra ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  Algebra.adjoin ℝ (thresholdLaplacianSpan n : Set (Matrix (Fin n) (Fin n) ℝ))

/-- Every two matrices in `thresholdLaplacianAlgebra n` commute. -/
theorem commute_of_mem_thresholdLaplacianAlgebra {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ thresholdLaplacianAlgebra n) (hB : B ∈ thresholdLaplacianAlgebra n) :
    Commute A B := by
  have hcomm : ∀ x ∈ (thresholdLaplacianSpan n : Set (Matrix (Fin n) (Fin n) ℝ)),
      ∀ y ∈ (thresholdLaplacianSpan n : Set (Matrix (Fin n) (Fin n) ℝ)), Commute x y :=
    fun x hx y hy ↦ commute_of_mem_thresholdLaplacianSpan hx hy
  exact Algebra.adjoin_induction
    (fun x hx ↦ Algebra.adjoin_induction (fun y hy ↦ hcomm x hx y hy)
      (fun r ↦ (Algebra.commutes r x).symm)
      (fun y₁ y₂ _ _ ihy₁ ihy₂ ↦ ihy₁.add_right ihy₂)
      (fun y₁ y₂ _ _ ihy₁ ihy₂ ↦ ihy₁.mul_right ihy₂) hB)
    (fun r ↦ Algebra.commutes r B)
    (fun x₁ x₂ _ _ ihx₁ ihx₂ ↦ ihx₁.add_left ihx₂)
    (fun x₁ x₂ _ _ ihx₁ ihx₂ ↦ ihx₁.mul_left ihx₂) hA

/-- Without aligning vertex labellings to the BCS eigenbasis, two threshold graphs on `Fin 3` need
not have commuting Laplacian matrices. -/
theorem not_commute_unaligned_threshold_lapMatrix :
    let G₁ := SimpleGraph.thresholdSeqGraph (![false, true, false] : Fin 3 → Bool)
    let G₂ := (SimpleGraph.thresholdSeqGraph (![false, true, false] : Fin 3 → Bool)).comap
      (Equiv.swap (1 : Fin 3) 2)
    G₁.IsThresholdGraph ∧ G₂.IsThresholdGraph ∧
      ¬ Commute (G₁.lapMatrix ℝ) (G₂.lapMatrix ℝ) := by
  intro G₁ G₂
  have h1 : G₁.IsThresholdGraph := SimpleGraph.isThresholdGraph_thresholdSeqGraph _
  have hiso : G₂ ≃g SimpleGraph.thresholdSeqGraph (![false, true, false] : Fin 3 → Bool) :=
    { toEquiv := Equiv.swap (1 : Fin 3) 2
      map_rel_iff' := fun {u v} ↦ by simp [G₂, SimpleGraph.comap_adj] }
  have h2 : G₂.IsThresholdGraph := hiso.isThresholdGraph_iff.mpr h1
  refine ⟨h1, h2, fun hcomm ↦ ?_⟩
  have h01 := congrFun (congrFun hcomm 0) 1
  have hd10 : G₁.degree 0 = 1 := by decide
  have hd11 : G₁.degree 1 = 1 := by decide
  have hd12 : G₁.degree 2 = 0 := by decide
  have hd20 : G₂.degree 0 = 1 := by decide
  have hd21 : G₂.degree 1 = 0 := by decide
  have hd22 : G₂.degree 2 = 1 := by decide
  simp only [Matrix.mul_apply, Fin.sum_univ_three, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
    SimpleGraph.adjMatrix_apply, Matrix.sub_apply, Matrix.diagonal_apply, hd10, hd11, hd12,
    hd20, hd21, hd22] at h01
  norm_num [G₁, G₂, SimpleGraph.comap_adj, SimpleGraph.thresholdSeqGraph_adj] at h01

end ThresholdLaplacianAlgebra

end Papers.arxiv_2605_03645
