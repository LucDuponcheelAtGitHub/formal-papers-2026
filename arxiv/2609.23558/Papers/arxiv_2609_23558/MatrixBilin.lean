module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Witold Bednorz, Rafał Martynek, Rafał
   Meller, "Operator-norm Sudakov minoration for Gaussian chaos of order two",
   arXiv:2609.23558 (v2), https://arxiv.org/abs/2609.23558. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Frobenius Bilinear Pairing and Euclidean Unit-Ball Covers

Self-contained bilinear Frobenius pairing and finite Euclidean closed-ball covering lemma
used across `Papers.arxiv_2609_23558`, built directly on Mathlib and TauCeti.

## Main declarations

- `Papers.arxiv_2609_23558.frobeniusBilin`
- `Papers.arxiv_2609_23558.frobeniusBilin_apply`
- `Papers.arxiv_2609_23558.frobeniusBilin_symm`
- `Papers.arxiv_2609_23558.frobeniusBilin_eq_trace_transpose_mul`
- `Papers.arxiv_2609_23558.exists_finset_isCover_closedBall_card_le`
-/

public section

noncomputable section

open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_2609_23558

/-- Bilinear Frobenius pairing `⟨A, B⟩ = ∑ i, ∑ j, A i j * B i j = tr(Aᵀ B)` on real matrices. -/
def frobeniusBilin (m n : Type*) [Fintype m] [Fintype n] :
    Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun A B ↦ ∑ i : m, ∑ j : n, A i j * B i j)
    (fun A₁ A₂ B ↦ by simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c A B ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum])
    (fun A B₁ B₂ ↦ by simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c A B ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring)

@[simp, grind =] theorem frobeniusBilin_apply {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    frobeniusBilin m n A B = ∑ i : m, ∑ j : n, A i j * B i j := by
  rfl

theorem frobeniusBilin_symm {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    frobeniusBilin m n A B = frobeniusBilin m n B A := by
  simp only [frobeniusBilin_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

theorem frobeniusBilin_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    frobeniusBilin m n A B = (Aᵀ * B).trace := by
  simp only [frobeniusBilin_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- Volumetric finite `ε`-cover of the closed unit ball in `EuclideanSpace ℝ (Fin d)` of
cardinality at most `(1 + 2 / ε) ^ d`, via `TauCeti.coveringNumber_le_of_subset_closedBall`. -/
theorem exists_finset_isCover_closedBall_card_le (d : ℕ) {ε : ℝ≥0} (hε : ε ≠ 0) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)),
      N.Nonempty ∧
      (N : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.closedBall 0 1 ∧
      Metric.IsCover ε (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (N : Set _) ∧
      (N.card : ℝ) ≤ (1 + 2 / (ε : ℝ)) ^ d := by
  have hcov_le :
      (Metric.coveringNumber ε (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ≥0∞) ≤
        (1 + 2 * (1 : ℝ≥0∞) / (ε : ℝ≥0∞)) ^ d := by
    have h := TauCeti.coveringNumber_le_of_subset_closedBall
      (E := EuclideanSpace ℝ (Fin d)) (x := 0) (r := 1) (ε := ε) hε Set.Subset.rfl
    simpa [finrank_euclideanSpace_fin] using h
  have hε_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) := ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hε)
  have hbound_ne_top : (1 + 2 * (1 : ℝ≥0∞) / (ε : ℝ≥0∞)) ^ d ≠ ⊤ := by
    refine ENNReal.pow_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ?_⟩)
    exact ENNReal.div_ne_top (by simp) hε_pos.ne'
  have hcov_ne_top :
      Metric.coveringNumber ε (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ := by
    intro htop
    have hle : (⊤ : ℝ≥0∞) ≤ (1 + 2 * (1 : ℝ≥0∞) / (ε : ℝ≥0∞)) ^ d := by
      simpa [htop] using hcov_le
    exact hbound_ne_top (top_le_iff.mp hle)
  obtain ⟨C, hC_sub, hC_fin, hC_cov, hC_encard⟩ :=
    Metric.exists_set_encard_eq_coveringNumber hcov_ne_top
  refine ⟨hC_fin.toFinset, ?_, ?_, ?_, ?_⟩
  · have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.closedBall 0 1 := by simp
    obtain ⟨x, hxC, _⟩ := hC_cov h0
    exact ⟨x, hC_fin.mem_toFinset.mpr hxC⟩
  · simpa [Set.Finite.coe_toFinset] using hC_sub
  · simpa [Set.Finite.coe_toFinset] using hC_cov
  · have heq : (hC_fin.toFinset.card : ℕ∞) =
        Metric.coveringNumber ε (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, hC_encard]
    have hcard_enn : ((hC_fin.toFinset.card : ℕ) : ℝ≥0∞) ≤
        (1 + 2 * (1 : ℝ≥0∞) / (ε : ℝ≥0∞)) ^ d := by
      have hcast : ((hC_fin.toFinset.card : ℕ) : ℝ≥0∞) =
          ((hC_fin.toFinset.card : ℕ∞) : ℝ≥0∞) := by simp
      rw [hcast, heq]
      exact hcov_le
    have hεr : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hε)
    have hreal : (1 + 2 * (1 : ℝ≥0∞) / (ε : ℝ≥0∞)) ^ d =
        ENNReal.ofReal ((1 + 2 / (ε : ℝ)) ^ d) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one (by positivity),
        ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos hεr, ENNReal.ofReal_ofNat,
        ENNReal.ofReal_coe_nnreal, mul_one]
    rw [hreal] at hcard_enn
    have hnat : ((hC_fin.toFinset.card : ℕ) : ℝ≥0∞) =
        ENNReal.ofReal (hC_fin.toFinset.card : ℝ) := by
      rw [ENNReal.ofReal_natCast]
    rw [hnat] at hcard_enn
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcard_enn

end Papers.arxiv_2609_23558
