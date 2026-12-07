module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu-Gabriel Marcoci, "Structural
   Properties of the Köthe Dual of the Matricial Bloch Space", arXiv:2607.17846 (v1),
   https://arxiv.org/abs/2607.17846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17846.Failure

import Mathlib.Analysis.PSeries

/-!
# Sufficient Conditions for Membership in $\mathcal{B}(D, \ell_2)^K$

This module formalizes Section 4 ("Sufficient conditions") and the left-hand half of Theorem B of
Liviu-Gabriel Marcoci's paper *"Structural Properties of the Köthe Dual of the Matricial Bloch
Space"*.

## Main declarations

* `Papers.«arxiv-2607.17846».mOneENorm_schurMul_le_r21ENorm_mul_blochENorm`,
  `Papers.«arxiv-2607.17846».mOneENorm_schurMul_le_c21ENorm_mul_blochENorm`,
  `Papers.«arxiv-2607.17846».sufficient_kotheDual`: row/column sufficiency (`thm:sufficient`),
  proving $\sum_{j, m} |a_{j,m} b_{j,m}| \lesssim \min(\|A\|_{\mathcal{R}(2,1)},
  \|A\|_{\mathcal{C}(2,1)}) \|B\|_{\mathcal{B}(D, \ell_2)}$ and
  $\mathcal{R}(2,1) + \mathcal{C}(2,1) \subset \mathcal{B}(D, \ell_2)^K$.
* `Papers.«arxiv-2607.17846».mOne_le_r21_inf_c21`,
  `Papers.«arxiv-2607.17846».mOne_le_kotheDual_matricialBloch`: $\mathcal{M}_1$ inclusion
  (`cor:l1`), showing $\mathcal{M}_1 \subset \mathcal{R}(2,1) \cap \mathcal{C}(2,1) \subset
  \mathcal{B}(D, \ell_2)^K$.
* `Papers.«arxiv-2607.17846».incompA3`, `Papers.«arxiv-2607.17846».incomparable_row_col`:
  incomparability of row and column conditions (`prop:incomparable`), proving
  $A^{(2)} \in \mathcal{R}(2,1) \setminus \mathcal{C}(2,1)$ and
  $A^{(3)} \in \mathcal{C}(2,1) \setminus \mathcal{R}(2,1)$, whence
  $\mathcal{R}(2,1) \subsetneq \mathcal{B}(D, \ell_2)^K$ and
  $\mathcal{C}(2,1) \subsetneq \mathcal{B}(D, \ell_2)^K$.
-/

public section

namespace Papers.arxiv_2607_17846

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators ComplexConjugate ENNReal NNReal Real

/-! ### Row and column representations of $\mathcal{M}_1$ and sufficiency (`thm:sufficient`) -/

section Sufficient

/-- Extended $\mathcal{M}_1$ norm decomposed by row sequences `rowSeq`. -/
lemma mOneENorm_eq_tsum_rowSeq (C : UpperTriMatrix) :
    mOneENorm C = ∑' j : ℕ+, ∑' k : ℕ, ‖rowSeq C j k‖ₑ := by
  rw [mOneENorm_def]
  let φ : ℕ+ × ℕ → ℕ+ × ℕ+ := fun p ↦ (p.1, shiftIndex p.1 p.2)
  have hinj : Function.Injective φ := fun a b h ↦ by
    have h1 : a.1 = b.1 := (Prod.ext_iff.mp h).1
    have h2 : (a.1 : ℕ) + a.2 = (b.1 : ℕ) + b.2 := by
      have hcoe := congrArg (fun z : ℕ+ ↦ (z : ℕ)) (Prod.ext_iff.mp h).2
      exact hcoe
    exact Prod.ext h1 (by rw [h1] at h2; omega)
  have hzero : ∀ p : ℕ+ × ℕ+, p ∉ Set.range φ → ‖C p.1 p.2‖ₑ = 0 := fun ⟨j, m⟩ hp ↦ by
    by_cases hjm : (j : ℕ) ≤ (m : ℕ)
    · exfalso; apply hp
      refine ⟨(j, (m : ℕ) - (j : ℕ)), ?_⟩
      exact Prod.ext rfl (PNat.coe_inj.mp (by simp [φ]; omega))
    · rw [C.upper_tri (not_le.mp hjm), eNorm_zero]
  rw [← Function.Injective.tsum_eq hinj (fun p hp ↦ by_contra fun hnot ↦ hp (hzero p hnot)),
    tsum_prod']
  refine tsum_congr fun j ↦ tsum_congr fun k ↦ ?_
  simp [φ, rowSeq_apply]

/-- Extended $\mathcal{M}_1$ norm decomposed by column sequences `colSeq`. -/
lemma mOneENorm_eq_tsum_colSeq (C : UpperTriMatrix) :
    mOneENorm C = ∑' m : ℕ+, ∑' k : ℕ, ‖colSeq C m k‖ₑ := by
  rw [mOneENorm_def, tsum_prod', tsum_comm]
  refine tsum_congr fun m ↦ ?_
  let g : ℕ → ℝ≥0∞ := fun j ↦ if h : 0 < j then ‖C (⟨j, h⟩ : ℕ+) m‖ₑ else 0
  have hL : (∑' j : ℕ+, ‖C j m‖ₑ) = ∑ j ∈ Finset.Icc (1 : ℕ) (m : ℕ), g j := by
    let ψ : ℕ+ → ℕ := fun j ↦ (j : ℕ)
    have hψ_inj : Function.Injective ψ := fun a b h ↦ PNat.coe_inj.mp h
    have hψ_zero : ∀ j : ℕ, j ∉ Set.range ψ → g j = 0 := fun j hj ↦ by
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · simp [g]
      · exact absurd ⟨⟨j, hpos⟩, rfl⟩ hj
    have heq1 : (∑' j : ℕ+, ‖C j m‖ₑ) = ∑' j : ℕ+, g (ψ j) :=
      tsum_congr fun j ↦ by
        dsimp [g, ψ]
        rw [dite_eq_left j.pos]; rfl
    rw [heq1, Function.Injective.tsum_eq hψ_inj
      (fun j hj ↦ by_contra fun hnot ↦ hj (hψ_zero j hnot))]
    rw [tsum_eq_sum]
    intro j hj
    simp only [Finset.mem_Icc, not_and, not_le] at hj
    dsimp [g]; split_ifs with h1
    · let jp : ℕ+ := ⟨j, h1⟩
      have hlt : (m : ℕ) < (jp : ℕ) := hj h1
      change ‖C jp m‖ₑ = 0
      rw [C.upper_tri hlt, eNorm_zero]
    · rfl
  have hR : (∑' k : ℕ, ‖colSeq C m k‖ₑ) = ∑ k ∈ Finset.range (m : ℕ), ‖colSeq C m k‖ₑ := by
    rw [tsum_eq_sum]
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [colSeq_apply_of_le C m hk, eNorm_zero]
  rw [hL, hR]
  refine Finset.sum_bij (fun j hj ↦ (m : ℕ) - j) ?_ ?_ ?_ ?_
  · intro j hj
    have := Finset.mem_Icc.mp hj
    rw [Finset.mem_range]; omega
  · intro j₁ hj₁ j₂ hj₂ heq
    have h1 := Finset.mem_Icc.mp hj₁
    have h2 := Finset.mem_Icc.mp hj₂
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨(m : ℕ) - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    have hj_mem := Finset.mem_Icc.mp hj
    have hlt : (m : ℕ) - j < (m : ℕ) := by omega
    have hj_pos : 0 < j := hj_mem.1
    dsimp [g]
    rw [dite_eq_left hj_pos, colSeq_apply_of_lt C m hlt, diagEntry_def]
    have hs : shiftIndex (pnatSub m hlt) ((m : ℕ) - j) = m :=
      PNat.coe_inj.mp (by rw [shiftIndex_coe, pnatSub_coe]; omega)
    have hp : (⟨j, hj_pos⟩ : ℕ+) = pnatSub m hlt :=
      PNat.coe_inj.mp (by rw [pnatSub_coe]; dsimp; omega)
    rw [hs, hp]

/-- Row-wise quantitative pairing bound:
$\sum_{j, m} |a_{j,m} b_{j,m}| \le 16 \|A\|_{\mathcal{R}(2,1)} \|B\|_{\mathcal{B}(D, \ell_2)}$. -/
theorem mOneENorm_schurMul_le_r21ENorm_mul_blochENorm {B : UpperTriMatrix}
    (hB : B ∈ MatricialBloch) (A : UpperTriMatrix) :
    mOneENorm (schurMul A B) ≤ ENNReal.ofReal 16 * r21ENorm A * blochENorm B := by
  rw [mOneENorm_eq_tsum_rowSeq, r21ENorm_def, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine CompleteLattice.summable.tsum_le_tsum (fun j ↦ ?_) CompleteLattice.summable
  have heq : (∑' k : ℕ, ‖rowSeq (schurMul A B) j k‖ₑ) =
      ∑' n : ℕ, ∑ k ∈ dyadicBlock n, ‖rowSeq A j k‖ₑ * ‖rowSeq B j k‖ₑ := by
    rw [ennreal_tsum_eq_tsum_dyadicBlock]
    refine tsum_congr fun n ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [rowSeq_apply, rowSeq_apply, rowSeq_apply, schurMul_apply, eNorm_mul]
  rw [heq, ell21SeqENorm_def, ell21ENorm_def, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine CompleteLattice.summable.tsum_le_tsum (fun n ↦ ?_) CompleteLattice.summable
  have hcs := (ennreal_cauchy_schwarz (dyadicBlock n)
    (fun k ↦ ‖rowSeq A j k‖ₑ) (fun k ↦ ‖rowSeq B j k‖ₑ)).trans
    (mul_le_mul_of_nonneg_left (ell2_dyadicBlock_rowSeq_le hB n j) zero_le)
  refine hcs.trans_eq (by ring)

/-- Column-wise quantitative pairing bound:
$\sum_{j, m} |a_{j,m} b_{j,m}| \le 16 \|A\|_{\mathcal{C}(2,1)} \|B\|_{\mathcal{B}(D, \ell_2)}$. -/
theorem mOneENorm_schurMul_le_c21ENorm_mul_blochENorm {B : UpperTriMatrix}
    (hB : B ∈ MatricialBloch) (A : UpperTriMatrix) :
    mOneENorm (schurMul A B) ≤ ENNReal.ofReal 16 * c21ENorm A * blochENorm B := by
  rw [mOneENorm_eq_tsum_colSeq, c21ENorm_def, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine CompleteLattice.summable.tsum_le_tsum (fun m ↦ ?_) CompleteLattice.summable
  have heq : (∑' k : ℕ, ‖colSeq (schurMul A B) m k‖ₑ) =
      ∑' n : ℕ, ∑ k ∈ dyadicBlock n, ‖colSeq A m k‖ₑ * ‖colSeq B m k‖ₑ := by
    rw [ennreal_tsum_eq_tsum_dyadicBlock]
    refine tsum_congr fun n ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkm : k < (m : ℕ)
    · rw [colSeq_apply_of_lt _ m hkm, colSeq_apply_of_lt _ m hkm, colSeq_apply_of_lt _ m hkm,
        diagEntry_def, diagEntry_def, diagEntry_def, schurMul_apply, eNorm_mul]
    · rw [colSeq_apply_of_le _ m (not_lt.mp hkm), colSeq_apply_of_le _ m (not_lt.mp hkm),
        eNorm_zero, zero_mul]
  rw [heq, ell21SeqENorm_def, ell21ENorm_def, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine CompleteLattice.summable.tsum_le_tsum (fun n ↦ ?_) CompleteLattice.summable
  have hcs := (ennreal_cauchy_schwarz (dyadicBlock n)
    (fun k ↦ ‖colSeq A m k‖ₑ) (fun k ↦ ‖colSeq B m k‖ₑ)).trans
    (mul_le_mul_of_nonneg_left (ell2_dyadicBlock_colSeq_le hB n m) zero_le)
  refine hcs.trans_eq (by ring)

/-- For every upper-triangular matrix $A$ and every $B \in \mathcal{B}(D, \ell_2)$,
$\sum_{j,m} |a_{j,m} b_{j,m}| \le 16 \min(\|A\|_{\mathcal{R}(2,1)}, \|A\|_{\mathcal{C}(2,1)})
\|B\|_{\mathcal{B}(D, \ell_2)}$, and $\mathcal{R}(2,1) + \mathcal{C}(2,1) \subset
\mathcal{B}(D, \ell_2)^K$. -/
theorem sufficient_kotheDual :
    (∀ A : UpperTriMatrix, ∀ B : UpperTriMatrix, B ∈ MatricialBloch →
      mOneENorm (schurMul A B) ≤ ENNReal.ofReal 16 * min (r21ENorm A) (c21ENorm A) *
        blochENorm B) ∧
      R21 ⊔ C21 ≤ kotheDual (MatricialBloch : Set UpperTriMatrix) := by
  have hbound : ∀ A B : UpperTriMatrix, B ∈ MatricialBloch →
      mOneENorm (schurMul A B) ≤
        ENNReal.ofReal 16 * min (r21ENorm A) (c21ENorm A) * blochENorm B := by
    intro A B hB
    rcases le_total (r21ENorm A) (c21ENorm A) with h | h
    · rw [min_eq_left h]
      exact mOneENorm_schurMul_le_r21ENorm_mul_blochENorm hB A
    · rw [min_eq_right h]
      exact mOneENorm_schurMul_le_c21ENorm_mul_blochENorm hB A
  refine ⟨hbound, ?_⟩
  refine sup_le ?_ ?_
  · intro A hA
    refine mem_kotheDual_iff.mpr fun B hB ↦ ?_
    rw [mem_MOne_iff]
    exact (mOneENorm_schurMul_le_r21ENorm_mul_blochENorm hB A).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (mem_R21_iff.mp hA))
        (mem_matricialBloch_iff.mp hB))
  · intro A hA
    refine mem_kotheDual_iff.mpr fun B hB ↦ ?_
    rw [mem_MOne_iff]
    exact (mOneENorm_schurMul_le_c21ENorm_mul_blochENorm hB A).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (mem_C21_iff.mp hA))
        (mem_matricialBloch_iff.mp hB))

end Sufficient

/-! ### Absolute summability inclusion (`cor:l1`) -/

section MOneInclusion

lemma r21ENorm_le_mOneENorm (A : UpperTriMatrix) : r21ENorm A ≤ mOneENorm A := by
  rw [r21ENorm_def, mOneENorm_eq_tsum_rowSeq]
  refine CompleteLattice.summable.tsum_le_tsum (fun j ↦ ?_) CompleteLattice.summable
  rw [ell21SeqENorm_def]
  exact ell21ENorm_le_tsum _

lemma c21ENorm_le_mOneENorm (A : UpperTriMatrix) : c21ENorm A ≤ mOneENorm A := by
  rw [c21ENorm_def, mOneENorm_eq_tsum_colSeq]
  refine CompleteLattice.summable.tsum_le_tsum (fun m ↦ ?_) CompleteLattice.summable
  rw [ell21SeqENorm_def]
  exact ell21ENorm_le_tsum _

/-- $\mathcal{M}_1 \subset \mathcal{R}(2,1) \cap \mathcal{C}(2,1) \subset
\mathcal{B}(D, \ell_2)^K$. -/
theorem mOne_le_r21_inf_c21 : MOne ≤ R21 ⊓ C21 := fun A hA ↦
  ⟨mem_R21_iff.mpr ((r21ENorm_le_mOneENorm A).trans_lt (mem_MOne_iff.mp hA)),
    mem_C21_iff.mpr ((c21ENorm_le_mOneENorm A).trans_lt (mem_MOne_iff.mp hA))⟩

theorem mOne_le_kotheDual_matricialBloch :
    MOne ≤ kotheDual (MatricialBloch : Set UpperTriMatrix) :=
  fun _ hA ↦ sufficient_kotheDual.2 (Submodule.mem_sup_left (mOne_le_r21_inf_c21 hA).1)

theorem mem_kotheDual_matricialBloch_of_tsum_diagTraceENorm_lt_top {A : UpperTriMatrix}
    (hsum : (∑' k : ℕ, diagTraceENorm A k) < ⊤) :
    A ∈ kotheDual (MatricialBloch : Set UpperTriMatrix) :=
  mOne_le_kotheDual_matricialBloch (by rwa [mem_MOne_iff, mOneENorm_eq_tsum_diagTraceENorm])

end MOneInclusion

/-! ### Incomparability of $\mathcal{R}(2,1)$ and $\mathcal{C}(2,1)$ (`prop:incomparable`) -/

section Incomparable

lemma dichotomyA2_mem_r21 : dichotomyA2 ∈ R21 := by
  rw [mem_R21_iff, r21ENorm_def, tsum_eq_single (1 : ℕ+)]
  · have hrow : (fun k : ℕ ↦ ‖rowSeq dichotomyA2 1 k‖ₑ) =
        fun k : ℕ ↦ if k = 0 then 0 else (k : ℝ≥0∞)⁻¹ := funext fun k ↦ by
      rw [rowSeq_apply, ← diagEntry_def, diagEntry_dichotomyA2]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · rw [ite_eq_left ⟨rfl, hk⟩, ite_eq_right hk.ne', ← ofReal_norm, norm_inv,
          Complex.norm_natCast, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
    rw [ell21SeqENorm_def, hrow]
    exact harmonic_ell21ENorm_lt_top
  · intro j hj
    have hj1 : (j : ℕ) ≠ 1 := fun h ↦ hj (PNat.coe_inj.mp h)
    have hzero : rowSeq dichotomyA2 j = 0 := funext fun k ↦ by
      rw [rowSeq_apply, ← diagEntry_def, diagEntry_dichotomyA2, ite_eq_right (fun h ↦ hj1 h.1)]; rfl
    rw [hzero, ell21SeqENorm_zero]

lemma dichotomyA2_notMem_c21 : dichotomyA2 ∉ C21 := by
  rw [mem_C21_iff, not_lt, top_le_iff, c21ENorm_def]
  have hsub : (∑' k : ℕ+, ‖((k : ℂ)⁻¹)‖ₑ) ≤ ∑' m : ℕ+, ell21SeqENorm (colSeq dichotomyA2 m) := by
    let φ : ℕ+ → ℕ+ := fun k ↦ shiftIndex 1 k
    have hinj : Function.Injective φ := fun a b h ↦ by
      have := congrArg (fun z : ℕ+ ↦ (z : ℕ)) h
      simp only [φ, shiftIndex_coe] at this
      exact PNat.coe_inj.mp (by omega)
    have hle : ∀ k : ℕ+, ‖((k : ℂ)⁻¹)‖ₑ ≤ ell21SeqENorm (colSeq dichotomyA2 (φ k)) := fun k ↦ by
      have hk_lt : (k : ℕ) < (φ k : ℕ) := by simp [φ, shiftIndex_coe]
      have hval : ‖colSeq dichotomyA2 (φ k) k‖ₑ = ‖((k : ℂ)⁻¹)‖ₑ := by
        rw [colSeq_apply_of_lt _ _ hk_lt, diagEntry_dichotomyA2]
        have hp : (pnatSub (φ k) hk_lt : ℕ) = 1 := by
          rw [pnatSub_coe]; simp [φ, shiftIndex_coe]
        rw [ite_eq_left ⟨hp, k.pos⟩]
      rw [← hval, ell21SeqENorm_def, ell21ENorm_def]
      let n := Nat.log 2 (k : ℕ)
      have hkn : (k : ℕ) ∈ dyadicBlock n := mem_dyadicBlock_iff.mpr rfl
      calc ‖colSeq dichotomyA2 (φ k) k‖ₑ
          = (‖colSeq dichotomyA2 (φ k) k‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
        _ ≤ (∑ i ∈ dyadicBlock n, ‖colSeq dichotomyA2 (φ k) i‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow
              (Finset.single_le_sum (f := fun i ↦ ‖colSeq dichotomyA2 (φ k) i‖ₑ ^ 2)
                (fun _ _ ↦ by simp) hkn) (by norm_num)
        _ ≤ ∑' m : ℕ, (∑ i ∈ dyadicBlock m, ‖colSeq dichotomyA2 (φ k) i‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
            le_tsum (fun m ↦ (∑ i ∈ dyadicBlock m, ‖colSeq dichotomyA2 (φ k) i‖ₑ ^ 2) ^ (1 / 2 : ℝ))
              n
    calc (∑' k : ℕ+, ‖((k : ℂ)⁻¹)‖ₑ)
        ≤ ∑' k : ℕ+, ell21SeqENorm (colSeq dichotomyA2 (φ k)) :=
          CompleteLattice.summable.tsum_le_tsum hle CompleteLattice.summable
      _ ≤ ∑' m : ℕ+, ell21SeqENorm (colSeq dichotomyA2 m) :=
          tsum_comp_le_tsum_of_injective hinj (fun m : ℕ+ ↦ ell21SeqENorm (colSeq dichotomyA2 m))
  rw [harmonic_tsum_enorm_eq_top] at hsub
  exact top_unique hsub

/-- Matrix $A^{(3)}$ with $(A^{(3)})_k^{\,2^e - k} = e^{-2} / k$ for $1 \le k \le 2^{e-1}$,
$e \ge 2$, and $0$ elsewhere. -/
@[expose] noncomputable def incompA3 : UpperTriMatrix where
  toFun j m :=
    let e := Nat.log 2 (m : ℕ)
    if 2 ≤ e ∧ (m : ℕ) = 2 ^ e ∧ 2 ^ (e - 1) ≤ (j : ℕ) ∧ (j : ℕ) < (m : ℕ) then
      ((((e : ℝ) ^ 2 * (((m : ℕ) - (j : ℕ) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)
    else 0
  upper_tri' _ _ h := ite_eq_right (fun ⟨_, _, _, hjm⟩ ↦ absurd hjm (not_lt.mpr h.le))

lemma incompA3_apply (j m : ℕ+) :
    incompA3 j m =
      let e := Nat.log 2 (m : ℕ)
      if 2 ≤ e ∧ (m : ℕ) = 2 ^ e ∧ 2 ^ (e - 1) ≤ (j : ℕ) ∧ (j : ℕ) < (m : ℕ) then
        ((((e : ℝ) ^ 2 * (((m : ℕ) - (j : ℕ) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)
      else 0 := rfl

private lemma colSeq_incompA3_pow {e : ℕ} (he : 2 ≤ e) (k : ℕ) :
    colSeq incompA3 ⟨2 ^ e, by positivity⟩ k =
      if 1 ≤ k ∧ k ≤ 2 ^ (e - 1) then ((((e : ℝ) ^ 2 * (k : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by
  let m : ℕ+ := ⟨2 ^ e, by positivity⟩
  change colSeq incompA3 m k = _
  by_cases hkm : k < (m : ℕ)
  · rw [colSeq_apply_of_lt _ m hkm, diagEntry_def]
    have hsm : shiftIndex (pnatSub m hkm) k = m := PNat.coe_inj.mp (by simp)
    rw [hsm, incompA3_apply]
    have hlog : Nat.log 2 (m : ℕ) = e := by simp [m, Nat.log_pow (by norm_num : 1 < 2)]
    have hmeq : (m : ℕ) = 2 ^ e := rfl
    have hsub : (pnatSub m hkm : ℕ) = 2 ^ e - k := by rw [pnatSub_coe]; rfl
    have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
    by_cases hk : 1 ≤ k ∧ k ≤ 2 ^ (e - 1)
    · have hcond : 2 ≤ Nat.log 2 (m : ℕ) ∧ (m : ℕ) = 2 ^ Nat.log 2 (m : ℕ) ∧
          2 ^ (Nat.log 2 (m : ℕ) - 1) ≤ (pnatSub m hkm : ℕ) ∧
          (pnatSub m hkm : ℕ) < (m : ℕ) := by
        rw [hlog, hsub, hmeq]; refine ⟨he, rfl, by omega, by omega⟩
      have hmk : 2 ^ e - (2 ^ e - k) = k := by omega
      rw [ite_eq_left hcond, ite_eq_left hk, hlog, hmeq, hsub, hmk]
    · have hcond : ¬ (2 ≤ Nat.log 2 (m : ℕ) ∧ (m : ℕ) = 2 ^ Nat.log 2 (m : ℕ) ∧
          2 ^ (Nat.log 2 (m : ℕ) - 1) ≤ (pnatSub m hkm : ℕ) ∧
          (pnatSub m hkm : ℕ) < (m : ℕ)) := by
        rw [hlog, hsub, hmeq]; intro ⟨_, _, h1, h2⟩; apply hk; omega
      rw [ite_eq_right hcond, ite_eq_right hk]
  · rw [colSeq_apply_of_le _ m (not_lt.mp hkm)]
    have h2e : 2 ^ (e - 1) < (m : ℕ) := by
      change 2 ^ (e - 1) < 2 ^ e
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hnot : ¬ (1 ≤ k ∧ k ≤ 2 ^ (e - 1)) := fun ⟨_, hk⟩ ↦ hkm (hk.trans_lt h2e)
    rw [ite_eq_right hnot]

lemma incompA3_mem_c21 : incompA3 ∈ C21 := by
  rw [mem_C21_iff, c21ENorm_def]
  let φ : ℕ → ℕ+ := fun e ↦ ⟨2 ^ e, by positivity⟩
  have hinj : Function.Injective φ := fun a b h ↦ by
    have hcoe := congrArg (fun z : ℕ+ ↦ (z : ℕ)) h
    exact Nat.pow_right_injective (by norm_num) hcoe
  have hzero : ∀ m : ℕ+, m ∉ Set.range φ → ell21SeqENorm (colSeq incompA3 m) = 0 := by
    intro m hm
    have hcol0 : colSeq incompA3 m = 0 := funext fun k ↦ by
      by_cases hkm : k < (m : ℕ)
      · rw [colSeq_apply_of_lt _ m hkm, diagEntry_def]
        have hsm : shiftIndex (pnatSub m hkm) k = m := PNat.coe_inj.mp (by simp)
        rw [hsm, incompA3_apply]
        have hnot : (m : ℕ) ≠ 2 ^ Nat.log 2 (m : ℕ) := fun h ↦
          hm ⟨Nat.log 2 (m : ℕ), PNat.coe_inj.mp h.symm⟩
        rw [ite_eq_right (fun h ↦ hnot h.2.1)]; rfl
      · rw [colSeq_apply_of_le _ m (not_lt.mp hkm)]; rfl
    rw [hcol0, ell21SeqENorm_zero]
  rw [← Function.Injective.tsum_eq hinj (fun m hm ↦ by_contra fun hnot ↦ hm (hzero m hnot))]
  let H : ℝ≥0∞ := ell21ENorm (fun k ↦ if k = 0 then 0 else (k : ℝ≥0∞)⁻¹)
  have hH : H < ⊤ := harmonic_ell21ENorm_lt_top
  have hbound (e : ℕ) : ell21SeqENorm (colSeq incompA3 (φ e)) ≤
      if 2 ≤ e then ((e : ℝ≥0∞) ^ 2)⁻¹ * H else 0 := by
    by_cases he : 2 ≤ e
    · rw [ite_eq_left he, ell21SeqENorm_def]
      have hterm : ∀ k : ℕ, ‖colSeq incompA3 (φ e) k‖ₑ ≤
          ((e : ℝ≥0∞) ^ 2)⁻¹ * (if k = 0 then 0 else (k : ℝ≥0∞)⁻¹) := fun k ↦ by
        rw [colSeq_incompA3_pow he k]
        split_ifs with hk hk0
        · exfalso; omega
        · rw [← ofReal_norm, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), mul_inv,
            ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_inv_of_pos (by positivity),
            ENNReal.ofReal_inv_of_pos (by exact_mod_cast hk.1)]
          simp [ENNReal.ofReal_natCast]
        · simp
        · simp
      calc ell21ENorm (fun k ↦ ‖colSeq incompA3 (φ e) k‖ₑ)
          ≤ ell21ENorm (fun k ↦ ((e : ℝ≥0∞) ^ 2)⁻¹ * (if k = 0 then 0 else (k : ℝ≥0∞)⁻¹)) :=
            ell21ENorm_mono hterm
        _ = ((e : ℝ≥0∞) ^ 2)⁻¹ * H := ell21ENorm_smul _ _
    · rw [ite_eq_right he]
      have hcol0 : colSeq incompA3 (φ e) = 0 := funext fun k ↦ by
        by_cases hkm : k < (φ e : ℕ)
        · rw [colSeq_apply_of_lt _ (φ e) hkm, diagEntry_def]
          have hsm : shiftIndex (pnatSub (φ e) hkm) k = φ e := PNat.coe_inj.mp (by simp)
          rw [hsm, incompA3_apply]
          have hlog : Nat.log 2 (φ e : ℕ) = e := by
            simp [φ, Nat.log_pow (by norm_num : 1 < 2)]
          rw [ite_eq_right (fun h ↦ he (hlog ▸ h.1))]; rfl
        · rw [colSeq_apply_of_le _ (φ e) (not_lt.mp hkm)]; rfl
      rw [hcol0, ell21SeqENorm_zero]
  have hp2 : Summable fun e : ℕ ↦ ((e : ℝ) ^ 2)⁻¹ := by simp
  have hsum_e : (∑' e : ℕ, if 2 ≤ e then ((e : ℝ≥0∞) ^ 2)⁻¹ * H else 0) < ⊤ := by
    have hle : (∑' e : ℕ, if 2 ≤ e then ((e : ℝ≥0∞) ^ 2)⁻¹ * H else 0) ≤
        (∑' e : ℕ, ENNReal.ofReal ((e : ℝ) ^ 2)⁻¹) * H := by
      rw [← ENNReal.tsum_mul_right]
      refine CompleteLattice.summable.tsum_le_tsum (fun e ↦ ?_) CompleteLattice.summable
      split_ifs with he
      · have he0 : (e : ℝ) ^ 2 > 0 := by
          have : (2 : ℝ) ≤ e := by exact_mod_cast he
          positivity
        rw [ENNReal.ofReal_inv_of_pos he0, ENNReal.ofReal_pow (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
      · simp
    refine hle.trans_lt (ENNReal.mul_lt_top ?_ hH)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hp2]
    exact ENNReal.ofReal_lt_top
  exact (CompleteLattice.summable.tsum_le_tsum hbound CompleteLattice.summable).trans_lt hsum_e

private lemma harmonic_partial_dyadic_ge (r : ℕ) :
    (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1)), ((k : ℝ)⁻¹) := by
  have hterm : ∀ k ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1)),
      ((2 ^ (r + 1) : ℕ) : ℝ)⁻¹ ≤ ((k : ℝ)⁻¹) := fun k hk ↦ by
    have hk_lt : (k : ℝ) < ((2 ^ (r + 1) : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).2
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (Nat.one_le_two_pow (n := r)) (Finset.mem_Ico.mp hk).1
    exact inv_anti₀ hk_pos hk_lt.le
  calc (1 / 2 : ℝ)
      = ((2 ^ r : ℕ) : ℝ) * ((2 ^ (r + 1) : ℕ) : ℝ)⁻¹ := by
        push_cast; rw [pow_succ]; field_simp [(by positivity : (2 : ℝ) ^ r ≠ 0)]
    _ = ∑ _ ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1)), ((2 ^ (r + 1) : ℕ) : ℝ)⁻¹ := by
        rw [Finset.sum_const, Nat.card_Ico,
          show 2 ^ (r + 1) - 2 ^ r = 2 ^ r by rw [pow_succ]; omega, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1)), ((k : ℝ)⁻¹) := Finset.sum_le_sum hterm

private lemma harmonic_two_pow_ge (m : ℕ) :
    ((m : ℝ) / 2) ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), ((k : ℝ)⁻¹) := by
  have hdisj : (Finset.range m).biUnion (fun r ↦ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1))) ⊆
      Finset.Icc (1 : ℕ) (2 ^ m) := by
    intro k hk
    rcases Finset.mem_biUnion.mp hk with ⟨r, hr, hkr⟩
    have hr' := Finset.mem_range.mp hr
    have hk' := Finset.mem_Ico.mp hkr
    refine Finset.mem_Icc.mpr ⟨(Nat.one_le_two_pow (n := r)).trans hk'.1, ?_⟩
    exact hk'.2.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hpair : PairwiseDisjoint (Finset.range m : Set ℕ)
      (fun r ↦ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1))) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro k hka hkb
    have ha := Finset.mem_Ico.mp hka
    have hb := Finset.mem_Ico.mp hkb
    rcases lt_or_gt_of_ne hab with h | h
    · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  calc ((m : ℝ) / 2)
      = ∑ _ ∈ Finset.range m, (1 / 2 : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ∑ r ∈ Finset.range m, ∑ k ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1)), ((k : ℝ)⁻¹) :=
        Finset.sum_le_sum fun r _ ↦ harmonic_partial_dyadic_ge r
    _ = ∑ k ∈ (Finset.range m).biUnion (fun r ↦ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1))),
          ((k : ℝ)⁻¹) := (Finset.sum_biUnion hpair).symm
    _ ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), ((k : ℝ)⁻¹) :=
        Finset.sum_le_sum_of_subset_of_nonneg hdisj fun _ _ _ ↦ by positivity

lemma incompA3_notMem_r21 : incompA3 ∉ R21 := by
  rw [mem_R21_iff, not_lt, top_le_iff, r21ENorm_def]
  let g : ℕ → ℝ≥0∞ := fun j ↦
    if hj : 0 < j then ell21SeqENorm (rowSeq incompA3 (⟨j, hj⟩ : ℕ+)) else 0
  have hblock (e : ℕ) (he : 2 ≤ e) :
      ENNReal.ofReal (((e : ℝ) - 1) / (2 * (e : ℝ) ^ 2)) ≤
        ∑ j ∈ Finset.Ico (2 ^ (e - 1) : ℕ) (2 ^ e), g j := by
    have hterm : ∀ j ∈ Finset.Ico (2 ^ (e - 1) : ℕ) (2 ^ e),
        ENNReal.ofReal (((e : ℝ) ^ 2 * ((2 ^ e - j : ℕ) : ℝ))⁻¹) ≤ g j := by
      intro j hj
      have hj_mem := Finset.mem_Ico.mp hj
      have hj1 : 0 < j := Nat.lt_of_lt_of_le (Nat.one_le_two_pow (n := e - 1)) hj_mem.1
      let jp : ℕ+ := ⟨j, hj1⟩
      dsimp [g]; rw [dite_eq_left hj1]
      let k := 2 ^ e - j
      let m : ℕ+ := ⟨2 ^ e, by positivity⟩
      have hval : ‖rowSeq incompA3 jp k‖ₑ =
          ENNReal.ofReal (((e : ℝ) ^ 2 * ((2 ^ e - j : ℕ) : ℝ))⁻¹) := by
        rw [rowSeq_apply]
        have hsm : shiftIndex jp k = m :=
          PNat.coe_inj.mp (by rw [shiftIndex_coe]; dsimp [jp, m, k]; omega)
        rw [hsm, incompA3_apply]
        have hlog : Nat.log 2 (m : ℕ) = e := by simp [m, Nat.log_pow (by norm_num : 1 < 2)]
        have hcond : 2 ≤ Nat.log 2 (m : ℕ) ∧ (m : ℕ) = 2 ^ Nat.log 2 (m : ℕ) ∧
            2 ^ (Nat.log 2 (m : ℕ) - 1) ≤ (jp : ℕ) ∧ (jp : ℕ) < (m : ℕ) := by
          rw [hlog]; exact ⟨he, rfl, hj_mem.1, hj_mem.2⟩
        rw [ite_eq_left hcond, hlog, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
        rfl
      rw [← hval, ell21SeqENorm_def, ell21ENorm_def]
      let b := Nat.log 2 k
      have hkb : k ∈ dyadicBlock b := mem_dyadicBlock_iff.mpr rfl
      calc ‖rowSeq incompA3 jp k‖ₑ
          = (‖rowSeq incompA3 jp k‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
        _ ≤ (∑ i ∈ dyadicBlock b, ‖rowSeq incompA3 jp i‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow
              (Finset.single_le_sum (f := fun i ↦ ‖rowSeq incompA3 jp i‖ₑ ^ 2)
                (fun _ _ ↦ by simp) hkb) (by norm_num)
        _ ≤ ∑' b' : ℕ, (∑ i ∈ dyadicBlock b', ‖rowSeq incompA3 jp i‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
            le_tsum (fun b' ↦ (∑ i ∈ dyadicBlock b', ‖rowSeq incompA3 jp i‖ₑ ^ 2) ^ (1 / 2 : ℝ))
              b
    have hsum_real : ((e : ℝ) - 1) / (2 * (e : ℝ) ^ 2) ≤
        ∑ j ∈ Finset.Ico (2 ^ (e - 1) : ℕ) (2 ^ e), ((e : ℝ) ^ 2 * ((2 ^ e - j : ℕ) : ℝ))⁻¹ := by
      have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := by
        conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
      have hbij : ∑ j ∈ Finset.Ico (2 ^ (e - 1) : ℕ) (2 ^ e),
            ((e : ℝ) ^ 2 * ((2 ^ e - j : ℕ) : ℝ))⁻¹ =
          ((e : ℝ) ^ 2)⁻¹ * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ (e - 1)), ((k : ℝ)⁻¹) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ ↦ 2 ^ e - j) ?_ ?_ ?_ ?_
        · intro j hj
          have := Finset.mem_Ico.mp hj
          rw [Finset.mem_Icc]; omega
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 := Finset.mem_Ico.mp hj₁
          have h2 := Finset.mem_Ico.mp hj₂
          omega
        · intro k hk
          have hk' := Finset.mem_Icc.mp hk
          exact ⟨2 ^ e - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j _
          rw [mul_inv]
      rw [hbij]
      have hharm := harmonic_two_pow_ge (e - 1)
      have he_sub : ((e - 1 : ℕ) : ℝ) = (e : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [he_sub] at hharm
      calc ((e : ℝ) - 1) / (2 * (e : ℝ) ^ 2)
          = ((e : ℝ) ^ 2)⁻¹ * (((e : ℝ) - 1) / 2) := by ring
        _ ≤ ((e : ℝ) ^ 2)⁻¹ * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ (e - 1)), ((k : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left hharm (by positivity)
    calc ENNReal.ofReal (((e : ℝ) - 1) / (2 * (e : ℝ) ^ 2))
        ≤ ENNReal.ofReal (∑ j ∈ Finset.Ico (2 ^ (e - 1) : ℕ) (2 ^ e),
            ((e : ℝ) ^ 2 * ((2 ^ e - j : ℕ) : ℝ))⁻¹) := ENNReal.ofReal_le_ofReal hsum_real
      _ = ∑ j ∈ Finset.Ico (2 ^ (e - 1) : ℕ) (2 ^ e),
            ENNReal.ofReal (((e : ℝ) ^ 2 * ((2 ^ e - j : ℕ) : ℝ))⁻¹) :=
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity
      _ ≤ ∑ j ∈ Finset.Ico (2 ^ (e - 1) : ℕ) (2 ^ e), g j := Finset.sum_le_sum hterm
  have htsum_ge : (∑' j : ℕ+, ell21SeqENorm (rowSeq incompA3 j)) = ∑' j : ℕ, g j := by
    let ψ : ℕ+ → ℕ := fun j ↦ (j : ℕ)
    have hψ_inj : Function.Injective ψ := fun a b h ↦ PNat.coe_inj.mp h
    have hψ_zero : ∀ j : ℕ, j ∉ Set.range ψ → g j = 0 := fun j hj ↦ by
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · simp [g]
      · exact absurd ⟨⟨j, hpos⟩, rfl⟩ hj
    have heq : (∑' j : ℕ+, ell21SeqENorm (rowSeq incompA3 j)) = ∑' j : ℕ+, g (ψ j) :=
      tsum_congr fun j ↦ by
        dsimp [g, ψ]; rw [dite_eq_left j.pos]; rfl
    rw [heq, ← Function.Injective.tsum_eq hψ_inj
      (fun j hj ↦ by_contra fun hnot ↦ hj (hψ_zero j hnot))]
  have hdiv_sum : (∑' e : ℕ, if 2 ≤ e then
      ENNReal.ofReal (((e : ℝ) - 1) / (2 * (e : ℝ) ^ 2)) else 0) = ⊤ := by
    by_contra hne
    let f : ℕ → ℝ≥0 := fun e ↦
      Real.toNNReal (if 2 ≤ e then ((e : ℝ) - 1) / (2 * (e : ℝ) ^ 2) else 0)
    have hfeq : (fun e : ℕ ↦ if 2 ≤ e then
        ENNReal.ofReal (((e : ℝ) - 1) / (2 * (e : ℝ) ^ 2)) else 0) = fun e ↦ (f e : ℝ≥0∞) := by
      ext e; dsimp [f]; split_ifs with he
      · rfl
      · simp
    have hne' : (∑' e : ℕ, (f e : ℝ≥0∞)) ≠ ⊤ := fun h ↦ hne (by simpa [hfeq] using h)
    rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe] at hne'
    have hharm : Summable fun e : ℕ ↦ (1 : ℝ) / (4 * (e : ℝ)) := by
      have hs2 : Summable fun e : ℕ ↦
          if 2 ≤ e then (1 : ℝ) / (4 * (e : ℝ)) else 0 := by
        refine Summable.of_nonneg_of_le (fun e ↦ by split_ifs <;> positivity) (fun e ↦ ?_) hne'
        by_cases he : 2 ≤ e
        · have he2 : (2 : ℝ) ≤ e := by exact_mod_cast he
          have he_pos : (0 : ℝ) < e := by linarith
          have hnn : 0 ≤ ((e : ℝ) - 1) / (2 * (e : ℝ) ^ 2) :=
            div_nonneg (by linarith) (by positivity)
          rw [ite_eq_left he]
          change (1 : ℝ) / (4 * (e : ℝ)) ≤ (f e : ℝ)
          simp only [f, ite_eq_left he, Real.coe_toNNReal _ hnn]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        · simp [he, f]
      have hfin : Summable fun e : ℕ ↦ if e < 2 then (1 : ℝ) / (4 * (e : ℝ)) else 0 :=
        summable_of_ne_finset_zero (s := Finset.range 2) fun e he ↦ by
          rw [Finset.mem_range, not_lt] at he; simp [not_lt.mpr he]
      have hadd := hs2.add hfin
      refine hadd.congr fun e ↦ ?_
      by_cases he : 2 ≤ e
      · have he' : ¬ e < 2 := by omega
        simp [he, he']
      · have he' : e < 2 := by omega
        simp [he, he']
    have hmul := hharm.mul_left (4 : ℝ)
    apply Real.not_summable_one_div_natCast
    refine hmul.congr fun e ↦ ?_
    ring
  rw [htsum_ge]
  have hpart_ge (N : ℕ) : (∑ e ∈ Finset.range N, if 2 ≤ e then
      ENNReal.ofReal (((e : ℝ) - 1) / (2 * (e : ℝ) ^ 2)) else 0) ≤ ∑' j : ℕ, g j := by
    let S := Finset.range N
    have hpair : PairwiseDisjoint (S : Set ℕ) (fun e ↦ Finset.Ico (2 ^ (e - 1) : ℕ) (2 ^ e)) := by
      intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro j hja hjb
      have ha := Finset.mem_Ico.mp hja
      have hb := Finset.mem_Ico.mp hjb
      rcases lt_or_gt_of_ne hab with h | h
      · have : 2 ^ a ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have : 2 ^ b ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    calc (∑ e ∈ S, if 2 ≤ e then ENNReal.ofReal (((e : ℝ) - 1) / (2 * (e : ℝ) ^ 2)) else 0)
        ≤ ∑ e ∈ S, ∑ j ∈ Finset.Ico (2 ^ (e - 1) : ℕ) (2 ^ e), g j := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          split_ifs with he
          · exact hblock e he
          · exact zero_le
      _ = ∑ j ∈ S.biUnion (fun e ↦ Finset.Ico (2 ^ (e - 1) : ℕ) (2 ^ e)), g j :=
          (Finset.sum_biUnion hpair).symm
      _ ≤ ∑' j : ℕ, g j := CompleteLattice.summable.sum_le_tsum _ (fun _ _ ↦ zero_le)
  have htop : (∑' e : ℕ, if 2 ≤ e then
      ENNReal.ofReal (((e : ℝ) - 1) / (2 * (e : ℝ) ^ 2)) else 0) ≤ ∑' j : ℕ, g j :=
    ENNReal.tsum_le_of_sum_range_le hpart_ge
  rw [hdiv_sum] at htop
  exact top_unique htop

/-- $A^{(2)} \in \mathcal{R}(2,1) \setminus \mathcal{C}(2,1)$ (so
$\mathcal{C}(2,1) \subsetneq \mathcal{B}(D, \ell_2)^K$) and
$A^{(3)} \in \mathcal{C}(2,1) \setminus \mathcal{R}(2,1)$ (so
$\mathcal{R}(2,1) \subsetneq \mathcal{B}(D, \ell_2)^K$). -/
theorem incomparable_row_col :
    (dichotomyA2 ∈ R21 ∧ dichotomyA2 ∉ C21 ∧
      C21 < kotheDual (MatricialBloch : Set UpperTriMatrix)) ∧
    (incompA3 ∈ C21 ∧ incompA3 ∉ R21 ∧
      R21 < kotheDual (MatricialBloch : Set UpperTriMatrix)) := by
  have hC : C21 < kotheDual (MatricialBloch : Set UpperTriMatrix) := by
    refine lt_of_le_of_ne (le_trans le_sup_right sufficient_kotheDual.2) fun heq ↦ ?_
    have hmem : dichotomyA2 ∈ C21 := heq.symm ▸ dichotomy_part_iii.1
    exact dichotomyA2_notMem_c21 hmem
  have hR : R21 < kotheDual (MatricialBloch : Set UpperTriMatrix) := by
    refine lt_of_le_of_ne (le_trans le_sup_left sufficient_kotheDual.2) fun heq ↦ ?_
    have hin : incompA3 ∈ kotheDual (MatricialBloch : Set UpperTriMatrix) :=
      sufficient_kotheDual.2 (Submodule.mem_sup_right incompA3_mem_c21)
    rw [← heq] at hin
    exact incompA3_notMem_r21 hin
  exact ⟨⟨dichotomyA2_mem_r21, dichotomyA2_notMem_c21, hC⟩,
    ⟨incompA3_mem_c21, incompA3_notMem_r21, hR⟩⟩

end Incomparable

end Papers.arxiv_2607_17846
