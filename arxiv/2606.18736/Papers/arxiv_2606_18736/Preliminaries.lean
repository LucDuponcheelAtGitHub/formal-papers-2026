module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Roy, "Operator Geometry of Hilbert
   Ball Automorphisms", arXiv:2606.18736, https://arxiv.org/abs/2606.18736v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18736.Defs

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Operator Geometry of Hilbert Ball Automorphisms: Section 2 Preliminaries

This module formalizes the operator-theoretic preliminary lemmas from Section 2 of
Saikat Roy, "Operator Geometry of Hilbert Ball Automorphisms" (`arXiv:2606.18736`),
specifically Lemma 2.2, Corollary 2.3, and Lemma 2.4 (while Lemma 2.1, the Bhatia--Šemrl
theorem, is formalized in `Papers.arxiv_2606_18736.BhatiaSemrl`):

* `functionalLimitSet` and `isSmoothPoint_iff_subsingleton_functionalLimits`: Roy's
  characterization of smooth points $A \in \mathcal{B}(X) \setminus \{0\}$ via singleton
  functional limit sets (Lemma 2.2).
* `innerLimitSet` and `isSmoothPoint_iff_subsingleton_innerLimits`: the Hilbert-space Riesz
  specialization of the smoothness criterion (Corollary 2.3).
* `norm_eq_max_of_reducing` and `isNormingSeq_iff_of_reducing`: norm formula and norming-sequence
  reduction for operators admitting a reducing subspace $\mathcal{H}_0$ (Lemma 2.4).

## Source correspondence

* `Manuscript.tex` (`arXiv:2606.18736`,
  Section 2, `Manuscript.tex:196-293`):
  - Lemma 2.2: `functionalLimitSet`,
    `isSmoothPoint_iff_subsingleton_functionalLimits`.
  - Corollary 2.3: `innerLimitSet`,
    `isSmoothPoint_iff_subsingleton_innerLimits`.
  - Lemma 2.4:
    `norm_eq_max_of_reducing`, `isNormingSeq_iff_of_reducing`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18736

open Filter Topology Metric ContinuousLinearMap
open scoped InnerProductSpace NNReal

section ReducingSubspace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma starProjection_orthogonal_comm_of_comm
    (H₀ : Submodule ℂ H) [H₀.HasOrthogonalProjection]
    (A : H →L[ℂ] H) (hred : A.comp H₀.starProjection = H₀.starProjection.comp A) :
    A.comp H₀ᗮ.starProjection = H₀ᗮ.starProjection.comp A := by
  ext z
  simp only [ContinuousLinearMap.comp_apply, Submodule.starProjection_orthogonal_val, map_sub]
  have h1 : A (H₀.starProjection z) = H₀.starProjection (A z) :=
    DFunLike.congr_fun hred z
  rw [h1]

private lemma starProjection_idem (H₀ : Submodule ℂ H) [H₀.HasOrthogonalProjection] (z : H) :
    H₀.starProjection (H₀.starProjection z) = H₀.starProjection z :=
  Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem H₀ z)

private lemma norm_sq_starProjection_add_orthogonal
    (H₀ : Submodule ℂ H) [H₀.HasOrthogonalProjection] (z : H) :
    ‖H₀.starProjection z‖ ^ 2 + ‖H₀ᗮ.starProjection z‖ ^ 2 = ‖z‖ ^ 2 := by
  have horth : ⟪H₀.starProjection z, H₀ᗮ.starProjection z⟫_ℂ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.starProjection_apply_mem H₀ z)
      (Submodule.starProjection_apply_mem H₀ᗮ z)
  have hsum := norm_add_sq (𝕜 := ℂ) (H₀.starProjection z) (H₀ᗮ.starProjection z)
  rw [Submodule.starProjection_add_starProjection_orthogonal, horth] at hsum
  simp only [map_zero, mul_zero, add_zero] at hsum
  exact hsum.symm

private lemma norm_apply_sq_eq_of_reducing
    (H₀ : Submodule ℂ H) [H₀.HasOrthogonalProjection]
    (A : H →L[ℂ] H) (hred : A.comp H₀.starProjection = H₀.starProjection.comp A) (z : H) :
    ‖A z‖ ^ 2 = ‖(A.comp H₀.starProjection) z‖ ^ 2 + ‖(A.comp H₀ᗮ.starProjection) z‖ ^ 2 := by
  have hred' := starProjection_orthogonal_comm_of_comm H₀ A hred
  have hmem1 : (A.comp H₀.starProjection) z ∈ H₀ := by
    have h1 : A (H₀.starProjection z) = H₀.starProjection (A z) := DFunLike.congr_fun hred z
    change A (H₀.starProjection z) ∈ H₀
    rw [h1]
    exact Submodule.starProjection_apply_mem H₀ (A z)
  have hmem2 : (A.comp H₀ᗮ.starProjection) z ∈ H₀ᗮ := by
    have h2 : A (H₀ᗮ.starProjection z) = H₀ᗮ.starProjection (A z) := DFunLike.congr_fun hred' z
    change A (H₀ᗮ.starProjection z) ∈ H₀ᗮ
    rw [h2]
    exact Submodule.starProjection_apply_mem H₀ᗮ (A z)
  have horth : ⟪(A.comp H₀.starProjection) z, (A.comp H₀ᗮ.starProjection) z⟫_ℂ = 0 :=
    Submodule.inner_right_of_mem_orthogonal hmem1 hmem2
  have hsplit : (A.comp H₀.starProjection) z + (A.comp H₀ᗮ.starProjection) z = A z := by
    simp only [ContinuousLinearMap.comp_apply, ← map_add,
      Submodule.starProjection_add_starProjection_orthogonal]
  have hsum := norm_add_sq (𝕜 := ℂ)
    ((A.comp H₀.starProjection) z) ((A.comp H₀ᗮ.starProjection) z)
  rw [hsplit, horth] at hsum
  simp only [map_zero, mul_zero, add_zero] at hsum
  exact hsum

/-- **Lemma 2.4 (Part 1)**: If $\mathcal{H}_0$ is a reducing subspace of
$A \in \mathcal{B}(\mathcal{H})$ with orthogonal projection $P_0$, then
$\|A\| = \max\{\|A P_0\|, \|A (I - P_0)\|\}$. -/
theorem norm_eq_max_of_reducing
    (H₀ : Submodule ℂ H) [H₀.HasOrthogonalProjection]
    (A : H →L[ℂ] H)
    (hred : A.comp H₀.starProjection = H₀.starProjection.comp A) :
    ‖A‖ = max ‖A.comp H₀.starProjection‖ ‖A.comp H₀ᗮ.starProjection‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound A (le_max_of_le_left (norm_nonneg _)) fun z ↦ ?_
    set M := max ‖A.comp H₀.starProjection‖ ‖A.comp H₀ᗮ.starProjection‖
    have hM0 : 0 ≤ M := le_max_of_le_left (norm_nonneg _)
    have h1 : (A.comp H₀.starProjection) z =
        (A.comp H₀.starProjection) (H₀.starProjection z) := by
      simp only [ContinuousLinearMap.comp_apply, starProjection_idem]
    have h2 : (A.comp H₀ᗮ.starProjection) z =
        (A.comp H₀ᗮ.starProjection) (H₀ᗮ.starProjection z) := by
      simp only [ContinuousLinearMap.comp_apply, starProjection_idem]
    have hb1 : ‖(A.comp H₀.starProjection) z‖ ≤ M * ‖H₀.starProjection z‖ := by
      rw [h1]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have hb2 : ‖(A.comp H₀ᗮ.starProjection) z‖ ≤ M * ‖H₀ᗮ.starProjection z‖ := by
      rw [h2]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have hsq : ‖A z‖ ^ 2 ≤ (M * ‖z‖) ^ 2 := by
      rw [norm_apply_sq_eq_of_reducing H₀ A hred z]
      have hs1 : ‖(A.comp H₀.starProjection) z‖ ^ 2 ≤ (M * ‖H₀.starProjection z‖) ^ 2 := by
        nlinarith [norm_nonneg ((A.comp H₀.starProjection) z),
          mul_nonneg hM0 (norm_nonneg (H₀.starProjection z))]
      have hs2 : ‖(A.comp H₀ᗮ.starProjection) z‖ ^ 2 ≤ (M * ‖H₀ᗮ.starProjection z‖) ^ 2 := by
        nlinarith [norm_nonneg ((A.comp H₀ᗮ.starProjection) z),
          mul_nonneg hM0 (norm_nonneg (H₀ᗮ.starProjection z))]
      calc
        ‖(A.comp H₀.starProjection) z‖ ^ 2 + ‖(A.comp H₀ᗮ.starProjection) z‖ ^ 2
          ≤ (M * ‖H₀.starProjection z‖) ^ 2 + (M * ‖H₀ᗮ.starProjection z‖) ^ 2 :=
            add_le_add hs1 hs2
        _ = M ^ 2 * (‖H₀.starProjection z‖ ^ 2 + ‖H₀ᗮ.starProjection z‖ ^ 2) := by ring
        _ = M ^ 2 * ‖z‖ ^ 2 := by rw [norm_sq_starProjection_add_orthogonal]
        _ = (M * ‖z‖) ^ 2 := by ring
    nlinarith [norm_nonneg (A z), mul_nonneg hM0 (norm_nonneg z)]
  · apply max_le
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun z ↦ ?_
      rw [ContinuousLinearMap.comp_apply]
      exact (ContinuousLinearMap.le_opNorm A _).trans
        (mul_le_mul_of_nonneg_left (Submodule.norm_starProjection_apply_le H₀ z) (norm_nonneg A))
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun z ↦ ?_
      rw [ContinuousLinearMap.comp_apply]
      exact (ContinuousLinearMap.le_opNorm A _).trans
        (mul_le_mul_of_nonneg_left (Submodule.norm_starProjection_apply_le H₀ᗮ z) (norm_nonneg A))

/-- **Lemma 2.4 (Part 2)**: If $\mathcal{H}_0$ is a reducing subspace of
$A \in \mathcal{B}(\mathcal{H})$ and $\|A(I - P_0)\| < \|A P_0\|$, then a sequence of unit
vectors $(z_n)$ is a norming sequence for $A$ if and only if it is a norming sequence for $A P_0$.
-/
theorem isNormingSeq_iff_of_reducing
    (H₀ : Submodule ℂ H) [H₀.HasOrthogonalProjection]
    (A : H →L[ℂ] H)
    (hred : A.comp H₀.starProjection = H₀.starProjection.comp A)
    (hgt : ‖A.comp H₀ᗮ.starProjection‖ < ‖A.comp H₀.starProjection‖)
    (z : ℕ → H) (hz : ∀ n, ‖z n‖ = 1) :
    IsNormingSeq A z ↔ IsNormingSeq (A.comp H₀.starProjection) z := by
  have hnormA : ‖A‖ = ‖A.comp H₀.starProjection‖ := by
    rw [norm_eq_max_of_reducing H₀ A hred, max_eq_left (le_of_lt hgt)]
  simp only [isNormingSeq_iff, hz, forall_const, true_and, hnormA]
  constructor
  · intro hlim
    have hlim_sq : Tendsto (fun n ↦ ‖A (z n)‖ ^ 2) atTop (𝓝 (‖A.comp H₀.starProjection‖ ^ 2)) :=
      hlim.pow 2
    set c := ‖A.comp H₀.starProjection‖ ^ 2 - ‖A.comp H₀ᗮ.starProjection‖ ^ 2
    have hc : 0 < c := by
      dsimp only [c]
      nlinarith [norm_nonneg (A.comp H₀ᗮ.starProjection), norm_nonneg (A.comp H₀.starProjection)]
    have hy_bound : ∀ n, 0 ≤ c * ‖H₀ᗮ.starProjection (z n)‖ ^ 2 ∧
        c * ‖H₀ᗮ.starProjection (z n)‖ ^ 2 ≤ ‖A.comp H₀.starProjection‖ ^ 2 - ‖A (z n)‖ ^ 2 := by
      intro n
      refine ⟨mul_nonneg (le_of_lt hc) (sq_nonneg _), ?_⟩
      have h1 : (A.comp H₀.starProjection) (z n) =
          (A.comp H₀.starProjection) (H₀.starProjection (z n)) := by
        simp only [ContinuousLinearMap.comp_apply, starProjection_idem]
      have h2 : (A.comp H₀ᗮ.starProjection) (z n) =
          (A.comp H₀ᗮ.starProjection) (H₀ᗮ.starProjection (z n)) := by
        simp only [ContinuousLinearMap.comp_apply, starProjection_idem]
      have hb1 : ‖(A.comp H₀.starProjection) (z n)‖ ^ 2 ≤
          ‖A.comp H₀.starProjection‖ ^ 2 * ‖H₀.starProjection (z n)‖ ^ 2 := by
        rw [h1]
        have := ContinuousLinearMap.le_opNorm (A.comp H₀.starProjection) (H₀.starProjection (z n))
        nlinarith [norm_nonneg ((A.comp H₀.starProjection) (H₀.starProjection (z n))),
          mul_nonneg (norm_nonneg (A.comp H₀.starProjection))
            (norm_nonneg (H₀.starProjection (z n)))]
      have hb2 : ‖(A.comp H₀ᗮ.starProjection) (z n)‖ ^ 2 ≤
          ‖A.comp H₀ᗮ.starProjection‖ ^ 2 * ‖H₀ᗮ.starProjection (z n)‖ ^ 2 := by
        rw [h2]
        have := ContinuousLinearMap.le_opNorm (A.comp H₀ᗮ.starProjection) (H₀ᗮ.starProjection (z n))
        nlinarith [norm_nonneg ((A.comp H₀ᗮ.starProjection) (H₀ᗮ.starProjection (z n))),
          mul_nonneg (norm_nonneg (A.comp H₀ᗮ.starProjection))
            (norm_nonneg (H₀ᗮ.starProjection (z n)))]
      have hzn := norm_sq_starProjection_add_orthogonal H₀ (z n)
      rw [hz n, one_pow] at hzn
      rw [norm_apply_sq_eq_of_reducing H₀ A hred (z n)]
      dsimp only [c]
      nlinarith
    have hcy_lim : Tendsto (fun n ↦ c * ‖H₀ᗮ.starProjection (z n)‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun n ↦ (hy_bound n).1) (fun n ↦ (hy_bound n).2)
      have hsub : Tendsto (fun n ↦ ‖A.comp H₀.starProjection‖ ^ 2 - ‖A (z n)‖ ^ 2) atTop
          (𝓝 (‖A.comp H₀.starProjection‖ ^ 2 - ‖A.comp H₀.starProjection‖ ^ 2)) :=
        tendsto_const_nhds.sub hlim_sq
      simpa only [sub_self] using hsub
    have hy_lim : Tendsto (fun n ↦ ‖H₀ᗮ.starProjection (z n)‖ ^ 2) atTop (𝓝 0) := by
      have := hcy_lim.const_mul c⁻¹
      simpa [hc.ne'] using this
    have hQy_bound : ∀ n, 0 ≤ ‖(A.comp H₀ᗮ.starProjection) (z n)‖ ^ 2 ∧
        ‖(A.comp H₀ᗮ.starProjection) (z n)‖ ^ 2 ≤
          ‖A.comp H₀ᗮ.starProjection‖ ^ 2 * ‖H₀ᗮ.starProjection (z n)‖ ^ 2 := by
      intro n
      refine ⟨sq_nonneg _, ?_⟩
      have h2 : (A.comp H₀ᗮ.starProjection) (z n) =
          (A.comp H₀ᗮ.starProjection) (H₀ᗮ.starProjection (z n)) := by
        simp only [ContinuousLinearMap.comp_apply, starProjection_idem]
      rw [h2]
      have := ContinuousLinearMap.le_opNorm (A.comp H₀ᗮ.starProjection) (H₀ᗮ.starProjection (z n))
      nlinarith [norm_nonneg ((A.comp H₀ᗮ.starProjection) (H₀ᗮ.starProjection (z n))),
        mul_nonneg (norm_nonneg (A.comp H₀ᗮ.starProjection))
          (norm_nonneg (H₀ᗮ.starProjection (z n)))]
    have hQy_lim : Tendsto (fun n ↦ ‖(A.comp H₀ᗮ.starProjection) (z n)‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun n ↦ (hQy_bound n).1) (fun n ↦ (hQy_bound n).2)
      simpa using hy_lim.const_mul (‖A.comp H₀ᗮ.starProjection‖ ^ 2)
    have hPx_sq : Tendsto (fun n ↦ ‖(A.comp H₀.starProjection) (z n)‖ ^ 2) atTop
        (𝓝 (‖A.comp H₀.starProjection‖ ^ 2)) := by
      have heq : (fun n ↦ ‖(A.comp H₀.starProjection) (z n)‖ ^ 2) =
          (fun n ↦ ‖A (z n)‖ ^ 2 - ‖(A.comp H₀ᗮ.starProjection) (z n)‖ ^ 2) := by
        ext n
        rw [norm_apply_sq_eq_of_reducing H₀ A hred (z n)]
        ring
      rw [heq]
      simpa using hlim_sq.sub hQy_lim
    have hsqrt := (Real.continuous_sqrt.tendsto (‖A.comp H₀.starProjection‖ ^ 2)).comp hPx_sq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  · intro hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds ?_ ?_
    · intro n
      have hsq : ‖(A.comp H₀.starProjection) (z n)‖ ^ 2 ≤ ‖A (z n)‖ ^ 2 := by
        rw [norm_apply_sq_eq_of_reducing H₀ A hred (z n)]
        linarith [sq_nonneg ‖(A.comp H₀ᗮ.starProjection) (z n)‖]
      nlinarith [norm_nonneg ((A.comp H₀.starProjection) (z n)), norm_nonneg (A (z n))]
    · intro n
      rw [← hnormA]
      simpa [hz n] using ContinuousLinearMap.le_opNorm A (z n)

end ReducingSubspace

section SmoothnessBanach

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The collection of accumulation values $\lim_{n \to \infty} x_n^*(T x_n)$ over pairs
$(x_n, x_n^*) \in S_X \times S_{X^*}$ norming $A$, i.e. $\lim_{n \to \infty} x_n^*(A x_n) = \|A\|$.
-/
def functionalLimitSet (A T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ∃ (x : ℕ → X) (f : ℕ → StrongDual ℂ X),
    (∀ n, ‖x n‖ = 1) ∧ (∀ n, ‖f n‖ = 1) ∧
    Tendsto (fun n ↦ f n (A (x n))) atTop (𝓝 (‖A‖ : ℂ)) ∧
    Tendsto (fun n ↦ f n (T (x n))) atTop (𝓝 μ)}

@[simp]
theorem mem_functionalLimitSet_iff {A T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ functionalLimitSet A T ↔
      ∃ (x : ℕ → X) (f : ℕ → StrongDual ℂ X),
        (∀ n, ‖x n‖ = 1) ∧ (∀ n, ‖f n‖ = 1) ∧
        Tendsto (fun n ↦ f n (A (x n))) atTop (𝓝 (‖A‖ : ℂ)) ∧
        Tendsto (fun n ↦ f n (T (x n))) atTop (𝓝 μ) :=
  Iff.rfl

private lemma exists_unit_lt_opNorm [Nontrivial X] (B : X →L[ℂ] X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : X, ‖u‖ = 1 ∧ ‖B‖ - δ < ‖B u‖ := by
  by_cases hB : ‖B‖ = 0
  · obtain ⟨u, hu⟩ := exists_norm_eq (E := X) zero_le_one
    refine ⟨u, hu, ?_⟩
    rw [hB]
    linarith [norm_nonneg (B u)]
  · by_contra! hle
    have hBpos : 0 < ‖B‖ := lt_of_le_of_ne (norm_nonneg B) (Ne.symm hB)
    set M := max 0 (‖B‖ - δ)
    have hM0 : 0 ≤ M := le_max_left 0 _
    have hbound : ‖B‖ ≤ M := by
      refine ContinuousLinearMap.opNorm_le_bound B hM0 fun x ↦ ?_
      by_cases hx : x = 0
      · simp [hx]
      · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
        set u : X := ((‖x‖ : ℂ)⁻¹) • x
        have hu : ‖u‖ = 1 := by
          simp [u, norm_smul, inv_mul_cancel₀ hnx]
        have hBu : ‖B u‖ ≤ M := (hle u hu).trans (le_max_right 0 _)
        have hBx : B x = (‖x‖ : ℂ) • B u := by
          dsimp only [u]
          rw [map_smul, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hnx), one_smul]
        rw [hBx, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x), mul_comm]
        exact mul_le_mul_of_nonneg_right hBu (norm_nonneg x)
    rcases le_max_iff.mp hbound with h0 | h1
    · linarith
    · linarith

private lemma convexOn_norm_line (A T : X →L[ℂ] X) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ ‖A + t • T‖) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only [smul_eq_mul]
  have hlin : A + (a * t₁ + b * t₂) • T = a • (A + t₁ • T) + b • (A + t₂ • T) := by
    ext x
    simp only [add_apply, smul_apply]
    have h1 : (a * t₁ + b * t₂) • T x = (a * t₁) • T x + (b * t₂) • T x := add_smul _ _ _
    rw [h1, smul_add, smul_add, mul_smul, mul_smul]
    have hAx : A x = (a + b) • A x := by rw [hab, one_smul]
    conv_lhs => rw [hAx, add_smul]
    abel
  rw [hlin]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

private lemma norm_line_slope_bounds (A T : X →L[ℂ] X) {t : ℝ} (ht : t ≠ 0) :
    -‖T‖ ≤ (‖A + t • T‖ - ‖A‖) / t ∧ (‖A + t • T‖ - ‖A‖) / t ≤ ‖T‖ := by
  have habs : |‖A + t • T‖ - ‖A‖| ≤ |t| * ‖T‖ := by
    have h1 : ‖A + t • T‖ - ‖A‖ ≤ ‖t • T‖ := by
      have := norm_add_le A (t • T)
      linarith
    have h2 : ‖A‖ - ‖A + t • T‖ ≤ ‖t • T‖ := by
      have := norm_add_le (A + t • T) (-(t • T))
      simp only [add_neg_cancel_right, norm_neg] at this
      linarith
    rw [abs_le]
    have hnorm : ‖t • T‖ = |t| * ‖T‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    rw [hnorm] at h1 h2
    exact ⟨by linarith, h1⟩
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · rw [abs_of_neg hneg, abs_le] at habs
    constructor
    · rw [le_div_iff_of_neg hneg]; linarith
    · rw [div_le_iff_of_neg hneg]; linarith
  · rw [abs_of_pos hpos, abs_le] at habs
    constructor
    · rw [le_div_iff₀ hpos]; linarith
    · rw [div_le_iff₀ hpos]; linarith

private lemma norm_line_slope_mono_neg_pos (A T : X →L[ℂ] X)
    {t₁ t₂ : ℝ} (ht₁ : t₁ < 0) (ht₂ : 0 < t₂) :
    (‖A + t₁ • T‖ - ‖A‖) / t₁ ≤ (‖A + t₂ • T‖ - ‖A‖) / t₂ := by
  have hconv := convexOn_norm_line A T
  have h := hconv.slope_mono_adjacent (Set.mem_univ t₁) (Set.mem_univ t₂) ht₁ ht₂
  simp only [zero_smul, add_zero, zero_sub, sub_zero] at h
  have heq : (‖A‖ - ‖A + t₁ • T‖) / (-t₁) = (‖A + t₁ • T‖ - ‖A‖) / t₁ := by
    rw [div_neg, ← neg_div, neg_sub]
  rwa [heq] at h

private lemma norm_line_slope_mono_pos (A T : X →L[ℂ] X)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h12 : t₁ ≤ t₂) :
    (‖A + t₁ • T‖ - ‖A‖) / t₁ ≤ (‖A + t₂ • T‖ - ‖A‖) / t₂ := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · have hconv := convexOn_norm_line A T
    have h := hconv.slope_mono_adjacent (Set.mem_univ (0 : ℝ)) (Set.mem_univ t₂) ht₁ hlt
    simp only [zero_smul, add_zero, sub_zero] at h
    have ht2 : 0 < t₂ := ht₁.trans hlt
    have hsub : 0 < t₂ - t₁ := sub_pos.mpr hlt
    rw [div_le_div_iff₀ ht₁ hsub] at h
    rw [div_le_div_iff₀ ht₁ ht2]
    nlinarith

private lemma norm_line_slope_mono_neg (A T : X →L[ℂ] X)
    {t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂) (ht₂ : t₂ < 0) :
    (‖A + t₁ • T‖ - ‖A‖) / t₁ ≤ (‖A + t₂ • T‖ - ‖A‖) / t₂ := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · have hconv := convexOn_norm_line A T
    have h := hconv.slope_mono_adjacent (Set.mem_univ t₁) (Set.mem_univ (0 : ℝ)) hlt ht₂
    simp only [zero_smul, add_zero, zero_sub] at h
    have heq2 : (‖A‖ - ‖A + t₂ • T‖) / (-t₂) = (‖A + t₂ • T‖ - ‖A‖) / t₂ := by
      rw [div_neg, ← neg_div, neg_sub]
    rw [heq2] at h
    have ht1_neg : t₁ < 0 := hlt.trans ht₂
    have hsub_pos : 0 < t₂ - t₁ := sub_pos.mpr hlt
    rw [div_le_iff₀ hsub_pos] at h
    set q := (‖A + t₂ • T‖ - ‖A‖) / t₂
    have hqt2 : q * t₂ = ‖A + t₂ • T‖ - ‖A‖ := div_mul_cancel₀ _ (ne_of_lt ht₂)
    have hqt1 : q * t₁ ≤ ‖A + t₁ • T‖ - ‖A‖ := by
      have hsub_mul : q * (t₂ - t₁) = q * t₂ - q * t₁ := mul_sub q t₂ t₁
      linarith
    exact (div_le_iff_of_neg ht1_neg).mpr hqt1

private lemma exists_functionalLimit_ge_rightSlope [Nontrivial X] (A T : X →L[ℂ] X) :
    ∃ μ ∈ functionalLimitSet A T,
      (∀ t : ℝ, t < 0 → (‖A + t • T‖ - ‖A‖) / t ≤ μ.re) ∧
      (∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, 0 < t₀ ∧ (‖A + t₀ • T‖ - ‖A‖) / t₀ < μ.re + ε) := by
  let t : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  let δ : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ) ^ 2)⁻¹
  have ht_pos : ∀ n, 0 < t n := fun n ↦ inv_pos.mpr (by positivity)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ inv_pos.mpr (by positivity)
  have hpick : ∀ n, ∃ x : X, ‖x‖ = 1 ∧ ‖A + t n • T‖ - δ n < ‖(A + t n • T) x‖ :=
    fun n ↦ exists_unit_lt_opNorm (A + t n • T) (hδ_pos n)
  choose x hx_norm hx_lt using hpick
  have hdual : ∀ n, ∃ f : StrongDual ℂ X,
      ‖f‖ = 1 ∧ f ((A + t n • T) (x n)) = (‖(A + t n • T) (x n)‖ : ℂ) :=
    fun n ↦ exists_dual_vector' ℂ ((A + t n • T) (x n))
  choose f hf_norm hf_val using hdual
  have ht_lim : Tendsto t atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [t, one_div] using h1
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have : δ = fun n ↦ t n * t n := by ext n; simp [δ, t, sq]
    rw [this]
    simpa using ht_lim.mul ht_lim
  have hnorm_lim : Tendsto (fun n ↦ ‖A + t n • T‖) atTop (𝓝 ‖A‖) := by
    have hcont : Continuous (fun s : ℝ ↦ ‖A + s • T‖) :=
      continuous_norm.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hcomp := (hcont.tendsto 0).comp ht_lim
    simpa only [Function.comp_def, zero_smul, add_zero] using hcomp
  have hfA_re_bounds : ∀ n,
      ‖A + t n • T‖ - δ n - t n * ‖T‖ ≤ (f n (A (x n))).re ∧
        (f n (A (x n))).re ≤ ‖A‖ := by
    intro n
    constructor
    · have hval : ((f n ((A + t n • T) (x n))).re) = ‖(A + t n • T) (x n)‖ := by
        rw [hf_val n, Complex.ofReal_re]
      have hlin : (f n ((A + t n • T) (x n))).re =
          (f n (A (x n))).re + t n * (f n (T (x n))).re := by
        have h1 : f n ((A + t n • T) (x n)) =
            f n (A (x n)) + (t n : ℂ) * f n (T (x n)) := by
          simp [add_apply, smul_apply, map_add]
        rw [h1, Complex.add_re, Complex.re_ofReal_mul]
      have hfnT : (f n (T (x n))).re ≤ ‖T‖ := by
        calc
          (f n (T (x n))).re ≤ ‖f n (T (x n))‖ := Complex.re_le_norm _
          _ ≤ ‖f n‖ * ‖T (x n)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * (‖T‖ * ‖x n‖) := by
              rw [hf_norm n]
              exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) zero_le_one
          _ = ‖T‖ := by rw [hx_norm n]; ring
      nlinarith [hx_lt n, ht_pos n]
    · calc
        (f n (A (x n))).re ≤ ‖f n (A (x n))‖ := Complex.re_le_norm _
        _ ≤ ‖f n‖ * ‖A (x n)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * (‖A‖ * ‖x n‖) := by
            rw [hf_norm n]
            exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) zero_le_one
        _ = ‖A‖ := by rw [hx_norm n]; ring
  have hfA_re_lim : Tendsto (fun n ↦ (f n (A (x n))).re) atTop (𝓝 ‖A‖) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun n ↦ (hfA_re_bounds n).1) (fun n ↦ (hfA_re_bounds n).2)
    have hlow := (hnorm_lim.sub hδ_lim).sub (ht_lim.mul_const ‖T‖)
    simpa using hlow
  have hfA_im_sq_bounds : ∀ n,
      0 ≤ (f n (A (x n))).im ^ 2 ∧
        (f n (A (x n))).im ^ 2 ≤ ‖A‖ ^ 2 - (f n (A (x n))).re ^ 2 := by
    intro n
    refine ⟨sq_nonneg _, ?_⟩
    have hnorm_sq : (f n (A (x n))).re ^ 2 + (f n (A (x n))).im ^ 2 ≤ ‖A‖ ^ 2 := by
      have h1 : ‖f n (A (x n))‖ ≤ ‖A‖ := by
        calc
          ‖f n (A (x n))‖ ≤ ‖f n‖ * ‖A (x n)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * (‖A‖ * ‖x n‖) := by
              rw [hf_norm n]
              exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) zero_le_one
          _ = ‖A‖ := by rw [hx_norm n]; ring
      have h2 := Complex.normSq_apply (f n (A (x n)))
      rw [Complex.normSq_eq_norm_sq] at h2
      nlinarith [norm_nonneg (f n (A (x n))), norm_nonneg A]
    linarith
  have hfA_im_sq_lim : Tendsto (fun n ↦ (f n (A (x n))).im ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ (hfA_im_sq_bounds n).1) (fun n ↦ (hfA_im_sq_bounds n).2)
    have hsub : Tendsto (fun n ↦ ‖A‖ ^ 2 - (f n (A (x n))).re ^ 2) atTop
        (𝓝 (‖A‖ ^ 2 - ‖A‖ ^ 2)) :=
      tendsto_const_nhds.sub (hfA_re_lim.pow 2)
    simpa only [sub_self] using hsub
  have hfA_im_lim : Tendsto (fun n ↦ (f n (A (x n))).im) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have habs : (fun n ↦ ‖(f n (A (x n))).im‖) =
        (fun n ↦ Real.sqrt ((f n (A (x n))).im ^ 2)) := by
      ext n
      rw [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    rw [habs]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hfA_im_sq_lim
    simpa only [Function.comp_def, Real.sqrt_zero] using hsqrt
  have hfA_lim : Tendsto (fun n ↦ f n (A (x n))) atTop (𝓝 (‖A‖ : ℂ)) := by
    have heq : (fun n ↦ f n (A (x n))) =
        (fun n ↦ ((f n (A (x n))).re : ℂ) + ((f n (A (x n))).im : ℂ) * Complex.I) := by
      ext n
      exact (Complex.re_add_im _).symm
    rw [heq]
    have hreC := (Complex.continuous_ofReal.tendsto ‖A‖).comp hfA_re_lim
    have himC := ((Complex.continuous_ofReal.tendsto 0).comp hfA_im_lim).mul_const Complex.I
    simpa using hreC.add himC
  have hz_mem : ∀ n, f n (T (x n)) ∈ Metric.closedBall (0 : ℂ) ‖T‖ := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖f n (T (x n))‖ ≤ ‖f n‖ * ‖T (x n)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (‖T‖ * ‖x n‖) := by
          rw [hf_norm n]
          exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) zero_le_one
      _ = ‖T‖ := by rw [hx_norm n]; ring
  obtain ⟨μ, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : ℂ) ‖T‖).tendsto_subseq hz_mem
  have hslope_bound : ∀ n, (‖A + t n • T‖ - ‖A‖) / t n - t n ≤ (f n (T (x n))).re := by
    intro n
    have hval : (f n (A (x n))).re + t n * (f n (T (x n))).re = ‖(A + t n • T) (x n)‖ := by
      have h1 : f n ((A + t n • T) (x n)) =
          f n (A (x n)) + (t n : ℂ) * f n (T (x n)) := by
        simp [add_apply, smul_apply, map_add]
      rw [← Complex.ofReal_re ‖(A + t n • T) (x n)‖, ← hf_val n, h1, Complex.add_re,
        Complex.re_ofReal_mul]
    have hA_le := (hfA_re_bounds n).2
    have hdiv : (‖A + t n • T‖ - ‖A‖) / t n - δ n / t n ≤ (f n (T (x n))).re := by
      rw [div_sub_div_same, div_le_iff₀ (ht_pos n)]
      have hlt_n := hx_lt n
      nlinarith
    have hδ_div : δ n / t n = t n := by
      dsimp only [δ, t]
      field_simp
    rwa [hδ_div] at hdiv
  refine ⟨μ, ⟨fun k ↦ x (φ k), fun k ↦ f (φ k), fun k ↦ hx_norm (φ k),
    fun k ↦ hf_norm (φ k), hfA_lim.comp hφ_mono.tendsto_atTop, hφ_lim⟩, ?_, ?_⟩
  · intro s hs
    have hev : ∀ k,
        (‖A + s • T‖ - ‖A‖) / s - t (φ k) ≤ (f (φ k) (T (x (φ k)))).re := by
      intro k
      have hslope := norm_line_slope_mono_neg_pos A T hs (ht_pos (φ k))
      have hb := hslope_bound (φ k)
      linarith
    have hre_lim : Tendsto (fun k ↦ (f (φ k) (T (x (φ k)))).re) atTop (𝓝 μ.re) :=
      (Complex.continuous_re.tendsto μ).comp hφ_lim
    have hlhs_lim : Tendsto (fun k ↦ (‖A + s • T‖ - ‖A‖) / s - t (φ k)) atTop
        (𝓝 ((‖A + s • T‖ - ‖A‖) / s)) := by
      simpa using tendsto_const_nhds.sub (ht_lim.comp hφ_mono.tendsto_atTop)
    exact le_of_tendsto_of_tendsto hlhs_lim hre_lim (Eventually.of_forall hev)
  · intro ε hε
    have hre_lim : Tendsto (fun k ↦ (f (φ k) (T (x (φ k)))).re) atTop (𝓝 μ.re) :=
      (Complex.continuous_re.tendsto μ).comp hφ_lim
    have hsum_lim : Tendsto (fun k ↦ (f (φ k) (T (x (φ k)))).re + t (φ k)) atTop (𝓝 μ.re) := by
      simpa using hre_lim.add (ht_lim.comp hφ_mono.tendsto_atTop)
    obtain ⟨k, hk⟩ := (hsum_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right μ.re hε))).exists
    refine ⟨t (φ k), ht_pos (φ k), ?_⟩
    have hb := hslope_bound (φ k)
    linarith

private lemma exists_functionalLimit_le_leftSlope [Nontrivial X] (A T : X →L[ℂ] X) :
    ∃ μ ∈ functionalLimitSet A T,
      (∀ t : ℝ, 0 < t → μ.re ≤ (‖A + t • T‖ - ‖A‖) / t) ∧
      (∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, t₀ < 0 ∧ μ.re - ε < (‖A + t₀ • T‖ - ‖A‖) / t₀) := by
  obtain ⟨ν, hν_mem, hν_le, hν_ex⟩ := exists_functionalLimit_ge_rightSlope A (-T)
  obtain ⟨x, f, hx, hf, hfA, hfT⟩ := hν_mem
  refine ⟨-ν, ⟨x, f, hx, hf, hfA, ?_⟩, ?_, ?_⟩
  · have heq : (fun n ↦ f n (T (x n))) = (fun n ↦ -(f n ((-T) (x n)))) := by
      ext n
      simp
    rw [heq]
    exact hfT.neg
  · intro t ht
    have h := hν_le (-t) (neg_lt_zero.mpr ht)
    have hnorm : A + (-t) • (-T) = A + t • T := by
      ext u
      simp [neg_smul, smul_neg]
    rw [hnorm, div_neg] at h
    rw [Complex.neg_re]
    linarith
  · intro ε hε
    obtain ⟨s₀, hs₀_pos, hs₀_lt⟩ := hν_ex ε hε
    refine ⟨-s₀, neg_lt_zero.mpr hs₀_pos, ?_⟩
    have hnorm' : A + (-s₀) • T = A + s₀ • (-T) := by
      ext u
      simp [neg_smul, smul_neg]
    rw [hnorm', div_neg, Complex.neg_re]
    linarith

/-- **Lemma 2.2** (\cite{Roy-2024}): Let $A$ be a nonzero bounded linear operator on a complex
Banach space $X$. Then $A$ is a smooth point in $\mathcal{B}(X)$ if and only if
`functionalLimitSet A T` is a subsingleton (hence singleton) for every $T \in \mathcal{B}(X)$. -/
theorem isSmoothPoint_iff_subsingleton_functionalLimits
    {A : X →L[ℂ] X} (hA : A ≠ 0) :
    IsSmoothPoint A ↔ ∀ T : X →L[ℂ] X, (functionalLimitSet A T).Subsingleton := by
  rw [isSmoothPoint_iff]
  constructor
  · rintro ⟨_, g, hg⟩ T μ₁ hμ₁ μ₂ hμ₂
    have hre : ∀ B : X →L[ℂ] X, ∀ μ ∈ functionalLimitSet A B, μ.re = g B := by
      intro B μ ⟨x, f, hx, hf, hfA, hfB⟩
      have hline : ∀ t : ℝ, ‖A‖ + t * μ.re ≤ ‖A + t • B‖ := by
        intro t
        have hbn : ∀ n, (f n (A (x n))).re + t * (f n (B (x n))).re ≤ ‖A + t • B‖ := by
          intro n
          have h1 : f n ((A + t • B) (x n)) =
              f n (A (x n)) + (t : ℂ) * f n (B (x n)) := by
            simp [add_apply, smul_apply, map_add]
          have h2 : (f n ((A + t • B) (x n))).re ≤ ‖A + t • B‖ := by
            calc
              (f n ((A + t • B) (x n))).re ≤ ‖f n ((A + t • B) (x n))‖ := Complex.re_le_norm _
              _ ≤ ‖f n‖ * ‖(A + t • B) (x n)‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ 1 * (‖A + t • B‖ * ‖x n‖) := by
                  rw [hf n]
                  exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) zero_le_one
              _ = ‖A + t • B‖ := by rw [hx n]; ring
          rw [h1, Complex.add_re, Complex.re_ofReal_mul] at h2
          exact h2
        have hlim : Tendsto (fun n ↦ (f n (A (x n))).re + t * (f n (B (x n))).re) atTop
            (𝓝 (‖A‖ + t * μ.re)) := by
          have hA_re : Tendsto (fun n ↦ (f n (A (x n))).re) atTop (𝓝 ‖A‖) := by
            have hcomp := (Complex.continuous_re.tendsto (‖A‖ : ℂ)).comp hfA
            simpa only [Function.comp_def, Complex.ofReal_re] using hcomp
          have hB_re : Tendsto (fun n ↦ (f n (B (x n))).re) atTop (𝓝 μ.re) :=
            (Complex.continuous_re.tendsto μ).comp hfB
          exact hA_re.add (hB_re.const_mul t)
        exact le_of_tendsto_of_tendsto hlim tendsto_const_nhds (Eventually.of_forall hbn)
      have hd : Tendsto (fun t : ℝ ↦ t⁻¹ * (‖A + t • B‖ - ‖A‖)) (nhdsWithin 0 {0}ᶜ) (𝓝 (g B)) := by
        have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp (hg B))
        simpa [smul_eq_mul] using h0
      have hle_g : μ.re ≤ g B := by
        have hd_pos : Tendsto (fun t : ℝ ↦ t⁻¹ * (‖A + t • B‖ - ‖A‖))
            (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (g B)) :=
          hd.mono_left (nhdsWithin_mono 0 fun t ht ↦ ne_of_gt ht)
        have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), μ.re ≤ t⁻¹ * (‖A + t • B‖ - ‖A‖) := by
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          have h := hline t
          rw [← div_eq_inv_mul, le_div_iff₀ ht]
          linarith
        exact le_of_tendsto_of_tendsto tendsto_const_nhds hd_pos hev
      have hge_g : g B ≤ μ.re := by
        have hd_neg : Tendsto (fun t : ℝ ↦ t⁻¹ * (‖A + t • B‖ - ‖A‖))
            (nhdsWithin 0 (Set.Iio 0)) (𝓝 (g B)) :=
          hd.mono_left (nhdsWithin_mono 0 fun t ht ↦ ne_of_lt ht)
        have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Iio 0), t⁻¹ * (‖A + t • B‖ - ‖A‖) ≤ μ.re := by
          filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
          have h := hline t
          rw [← div_eq_inv_mul, div_le_iff_of_neg ht]
          linarith
        exact le_of_tendsto_of_tendsto hd_neg tendsto_const_nhds hev
      exact le_antisymm hle_g hge_g
    have him : ∀ μ ∈ functionalLimitSet A T, μ.im = g ((-Complex.I) • T) := by
      intro μ ⟨x, f, hx, hf, hfA, hfT⟩
      have hmemI : (-Complex.I) * μ ∈ functionalLimitSet A ((-Complex.I) • T) := by
        refine ⟨x, f, hx, hf, hfA, ?_⟩
        have heq : (fun n ↦ f n (((-Complex.I) • T) (x n))) =
            (fun n ↦ (-Complex.I) * f n (T (x n))) := by
          ext n
          simp [smul_apply]
        rw [heq]
        exact hfT.const_mul (-Complex.I)
      have h := hre ((-Complex.I) • T) ((-Complex.I) * μ) hmemI
      simpa using h
    exact Complex.ext ((hre T μ₁ hμ₁).trans (hre T μ₂ hμ₂).symm)
      ((him μ₁ hμ₁).trans (him μ₂ hμ₂).symm)
  · intro hsub
    have hX : Nontrivial X := by
      by_contra hnot
      rw [not_nontrivial_iff_subsingleton] at hnot
      apply hA
      ext x
      exact Subsingleton.elim _ _
    have hexists : ∀ T : X →L[ℂ] X, ∃! μ : ℂ, μ ∈ functionalLimitSet A T := by
      intro T
      obtain ⟨μ, hμ, _⟩ := exists_functionalLimit_ge_rightSlope A T
      exact ⟨μ, hμ, fun ν hν ↦ hsub T hν hμ⟩
    choose μ_fun hμ_mem hμ_uniq using hexists
    have hderiv : ∀ T : X →L[ℂ] X,
        HasLineDerivAt ℝ (fun B : X →L[ℂ] X ↦ ‖B‖) (μ_fun T).re A T := by
      intro T
      rw [HasLineDerivAt, hasDerivAt_iff_tendsto_slope_zero]
      have hcompl : ({(0 : ℝ)}ᶜ : Set ℝ) = Set.Iio 0 ∪ Set.Ioi 0 := by
        ext t
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_Iio,
          Set.mem_Ioi]
        exact ne_iff_lt_or_gt
      rw [hcompl, nhdsWithin_union]
      obtain ⟨μ_right, hμr_mem, hμr_le, hμr_ex⟩ := exists_functionalLimit_ge_rightSlope A T
      obtain ⟨μ_left, hμl_mem, hμl_ge, hμl_ex⟩ := exists_functionalLimit_le_leftSlope A T
      have heq_r : μ_right = μ_fun T := hμ_uniq T μ_right hμr_mem
      have heq_l : μ_left = μ_fun T := hμ_uniq T μ_left hμl_mem
      refine Filter.Tendsto.sup ?_ ?_
      · rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        obtain ⟨t₀, ht0_neg, ht0_gt⟩ := hμl_ex ε hε
        refine ⟨-t₀, neg_pos.mpr ht0_neg, fun {t} ht_mem ht_dist ↦ ?_⟩
        have ht_neg : t < 0 := ht_mem
        rw [Real.dist_eq, sub_zero, abs_of_neg ht_neg] at ht_dist
        have hmono := norm_line_slope_mono_neg A T (by linarith : t₀ ≤ t) ht_neg
        have hup := hμr_le t ht_neg
        rw [smul_eq_mul, Real.dist_eq, abs_lt]
        simp only [zero_add, zero_smul, add_zero, ← div_eq_inv_mul]
        rw [heq_l] at ht0_gt
        rw [heq_r] at hup
        exact ⟨by linarith, by linarith⟩
      · rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        obtain ⟨t₀, ht0_pos, ht0_lt⟩ := hμr_ex ε hε
        refine ⟨t₀, ht0_pos, fun {t} ht_mem ht_dist ↦ ?_⟩
        have ht_pos : 0 < t := ht_mem
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_dist
        have hmono := norm_line_slope_mono_pos A T ht_pos (le_of_lt ht_dist)
        have hlow := hμl_ge t ht_pos
        rw [smul_eq_mul, Real.dist_eq, abs_lt]
        simp only [zero_add, zero_smul, add_zero, ← div_eq_inv_mul]
        rw [heq_r] at ht0_lt
        rw [heq_l] at hlow
        exact ⟨by linarith, by linarith⟩
    have hadd : ∀ T₁ T₂ : X →L[ℂ] X, μ_fun (T₁ + T₂) = μ_fun T₁ + μ_fun T₂ := by
      intro T₁ T₂
      obtain ⟨x, f, hx, hf, hfA, hf12⟩ := hμ_mem (T₁ + T₂)
      have hz1 : ∀ n, f n (T₁ (x n)) ∈ Metric.closedBall (0 : ℂ) ‖T₁‖ := by
        intro n
        rw [Metric.mem_closedBall, dist_zero_right]
        calc
          ‖f n (T₁ (x n))‖ ≤ ‖f n‖ * ‖T₁ (x n)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * (‖T₁‖ * ‖x n‖) := by
              rw [hf n]
              exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) zero_le_one
          _ = ‖T₁‖ := by rw [hx n]; ring
      obtain ⟨ν₁, _, φ₁, hφ₁_mono, hφ₁_lim⟩ :=
        (isCompact_closedBall (0 : ℂ) ‖T₁‖).tendsto_subseq hz1
      have hz2 : ∀ k, f (φ₁ k) (T₂ (x (φ₁ k))) ∈ Metric.closedBall (0 : ℂ) ‖T₂‖ := by
        intro k
        rw [Metric.mem_closedBall, dist_zero_right]
        calc
          ‖f (φ₁ k) (T₂ (x (φ₁ k)))‖ ≤ ‖f (φ₁ k)‖ * ‖T₂ (x (φ₁ k))‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * (‖T₂‖ * ‖x (φ₁ k)‖) := by
              rw [hf (φ₁ k)]
              exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) zero_le_one
          _ = ‖T₂‖ := by rw [hx (φ₁ k)]; ring
      obtain ⟨ν₂, _, φ₂, hφ₂_mono, hφ₂_lim⟩ :=
        (isCompact_closedBall (0 : ℂ) ‖T₂‖).tendsto_subseq hz2
      let ψ : ℕ → ℕ := φ₁ ∘ φ₂
      have hψ_mono : StrictMono ψ := hφ₁_mono.comp hφ₂_mono
      have hν₁_mem : ν₁ ∈ functionalLimitSet A T₁ :=
        ⟨fun k ↦ x (ψ k), fun k ↦ f (ψ k), fun k ↦ hx (ψ k), fun k ↦ hf (ψ k),
          hfA.comp hψ_mono.tendsto_atTop, hφ₁_lim.comp hφ₂_mono.tendsto_atTop⟩
      have hν₂_mem : ν₂ ∈ functionalLimitSet A T₂ :=
        ⟨fun k ↦ x (ψ k), fun k ↦ f (ψ k), fun k ↦ hx (ψ k), fun k ↦ hf (ψ k),
          hfA.comp hψ_mono.tendsto_atTop, hφ₂_lim⟩
      have h12_sub : Tendsto (fun k ↦ f (ψ k) ((T₁ + T₂) (x (ψ k)))) atTop
          (𝓝 (μ_fun (T₁ + T₂))) :=
        hf12.comp hψ_mono.tendsto_atTop
      have h12_sum : Tendsto (fun k ↦ f (ψ k) ((T₁ + T₂) (x (ψ k)))) atTop (𝓝 (ν₁ + ν₂)) := by
        have heq : (fun k ↦ f (ψ k) ((T₁ + T₂) (x (ψ k)))) =
            (fun k ↦ f (ψ k) (T₁ (x (ψ k))) + f (ψ k) (T₂ (x (ψ k)))) := by
          ext k
          simp [add_apply, map_add]
        rw [heq]
        exact (hφ₁_lim.comp hφ₂_mono.tendsto_atTop).add hφ₂_lim
      have heq_lim : μ_fun (T₁ + T₂) = ν₁ + ν₂ := tendsto_nhds_unique h12_sub h12_sum
      rw [heq_lim, hμ_uniq T₁ ν₁ hν₁_mem, hμ_uniq T₂ ν₂ hν₂_mem]
    have hsmul : ∀ (c : ℝ) (T : X →L[ℂ] X), μ_fun (c • T) = (c : ℂ) * μ_fun T := by
      intro c T
      obtain ⟨x, f, hx, hf, hfA, hfT⟩ := hμ_mem T
      have hmem : (c : ℂ) * μ_fun T ∈ functionalLimitSet A (c • T) := by
        refine ⟨x, f, hx, hf, hfA, ?_⟩
        have heq : (fun n ↦ f n ((c • T) (x n))) = (fun n ↦ (c : ℂ) * f n (T (x n))) := by
          ext n
          simp [smul_apply]
        rw [heq]
        exact hfT.const_mul (c : ℂ)
      exact (hμ_uniq (c • T) ((c : ℂ) * μ_fun T) hmem).symm
    let g_lin : (X →L[ℂ] X) →ₗ[ℝ] ℝ :=
      { toFun := fun T ↦ (μ_fun T).re
        map_add' := fun T₁ T₂ ↦ by rw [hadd, Complex.add_re]
        map_smul' := fun c T ↦ by simp [hsmul] }
    have hg_bound : ∀ T : X →L[ℂ] X, ‖g_lin T‖ ≤ 1 * ‖T‖ := by
      intro T
      obtain ⟨x, f, hx, hf, _, hfT⟩ := hμ_mem T
      have hle : ∀ n, ‖f n (T (x n))‖ ≤ ‖T‖ := by
        intro n
        calc
          ‖f n (T (x n))‖ ≤ ‖f n‖ * ‖T (x n)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * (‖T‖ * ‖x n‖) := by
              rw [hf n]
              exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) zero_le_one
          _ = ‖T‖ := by rw [hx n]; ring
      have hμ_norm : ‖μ_fun T‖ ≤ ‖T‖ :=
        le_of_tendsto_of_tendsto ((continuous_norm.tendsto (μ_fun T)).comp hfT)
          tendsto_const_nhds (Eventually.of_forall hle)
      rw [one_mul, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm (μ_fun T)).trans hμ_norm
    exact ⟨hA, g_lin.mkContinuous 1 hg_bound, fun T ↦ hderiv T⟩

end SmoothnessBanach

section SmoothnessHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The Hilbert-space inner-product accumulation set
$\{\mu \in \mathbb{C} : \lim_{n \to \infty} \langle T x_n, y_n \rangle = \mu,\
(x_n), (y_n) \subset S_{\mathcal{H}},\ \lim_{n \to \infty} \langle A x_n, y_n \rangle = \|A\|\}$.
-/
def innerLimitSet (A T : H →L[ℂ] H) : Set ℂ :=
  {μ : ℂ | ∃ (x y : ℕ → H),
    (∀ n, ‖x n‖ = 1) ∧ (∀ n, ‖y n‖ = 1) ∧
    Tendsto (fun n ↦ ⟪A (x n), y n⟫_ℂ) atTop (𝓝 (‖A‖ : ℂ)) ∧
    Tendsto (fun n ↦ ⟪T (x n), y n⟫_ℂ) atTop (𝓝 μ)}

@[simp]
theorem mem_innerLimitSet_iff {A T : H →L[ℂ] H} {μ : ℂ} :
    μ ∈ innerLimitSet A T ↔
      ∃ (x y : ℕ → H),
        (∀ n, ‖x n‖ = 1) ∧ (∀ n, ‖y n‖ = 1) ∧
        Tendsto (fun n ↦ ⟪A (x n), y n⟫_ℂ) atTop (𝓝 (‖A‖ : ℂ)) ∧
        Tendsto (fun n ↦ ⟪T (x n), y n⟫_ℂ) atTop (𝓝 μ) :=
  Iff.rfl

private lemma mem_innerLimitSet_iff_star_mem_functionalLimitSet [CompleteSpace H]
    (A T : H →L[ℂ] H) (μ : ℂ) :
    μ ∈ innerLimitSet A T ↔ starRingEnd ℂ μ ∈ functionalLimitSet A T := by
  constructor
  · rintro ⟨x, y, hx, hy, hA, hT⟩
    refine ⟨x, fun n ↦ InnerProductSpace.toDual ℂ H (y n), hx, fun n ↦ ?_, ?_, ?_⟩
    · rw [LinearIsometryEquiv.norm_map]
      exact hy n
    · have heq : (fun n ↦ InnerProductSpace.toDual ℂ H (y n) (A (x n))) =
          (fun n ↦ starRingEnd ℂ ⟪A (x n), y n⟫_ℂ) := by
        ext n
        rw [InnerProductSpace.toDual_apply_apply, inner_conj_symm]
      rw [heq]
      have hconj := (Complex.continuous_conj.tendsto (‖A‖ : ℂ)).comp hA
      simpa only [Function.comp_def, Complex.conj_ofReal] using hconj
    · have heq : (fun n ↦ InnerProductSpace.toDual ℂ H (y n) (T (x n))) =
          (fun n ↦ starRingEnd ℂ ⟪T (x n), y n⟫_ℂ) := by
        ext n
        rw [InnerProductSpace.toDual_apply_apply, inner_conj_symm]
      rw [heq]
      exact (Complex.continuous_conj.tendsto μ).comp hT
  · rintro ⟨x, f, hx, hf, hA, hT⟩
    refine ⟨x, fun n ↦ (InnerProductSpace.toDual ℂ H).symm (f n), hx, fun n ↦ ?_, ?_, ?_⟩
    · rw [LinearIsometryEquiv.norm_map]
      exact hf n
    · have heq : (fun n ↦ ⟪A (x n), (InnerProductSpace.toDual ℂ H).symm (f n)⟫_ℂ) =
          (fun n ↦ starRingEnd ℂ (f n (A (x n)))) := by
        ext n
        rw [← inner_conj_symm, ← InnerProductSpace.toDual_apply_apply,
          LinearIsometryEquiv.apply_symm_apply]
      rw [heq]
      have hconj := (Complex.continuous_conj.tendsto (‖A‖ : ℂ)).comp hA
      simpa only [Function.comp_def, Complex.conj_ofReal] using hconj
    · have heq : (fun n ↦ ⟪T (x n), (InnerProductSpace.toDual ℂ H).symm (f n)⟫_ℂ) =
          (fun n ↦ starRingEnd ℂ (f n (T (x n)))) := by
        ext n
        rw [← inner_conj_symm, ← InnerProductSpace.toDual_apply_apply,
          LinearIsometryEquiv.apply_symm_apply]
      rw [heq]
      have hconj := (Complex.continuous_conj.tendsto (starRingEnd ℂ μ)).comp hT
      simpa only [Function.comp_def, RingHomCompTriple.comp_apply, RingHom.id_apply] using hconj

/-- **Corollary 2.3**: Let $A$ be a nonzero bounded linear operator on a complex Hilbert space
$\mathcal{H}$. Then $A$ is a smooth point of $\mathcal{B}(\mathcal{H})$ if and only if
`innerLimitSet A T` is a subsingleton (hence singleton) for every $T \in \mathcal{B}(\mathcal{H})$.
-/
theorem isSmoothPoint_iff_subsingleton_innerLimits [CompleteSpace H]
    {A : H →L[ℂ] H} (hA : A ≠ 0) :
    IsSmoothPoint A ↔ ∀ T : H →L[ℂ] H, (innerLimitSet A T).Subsingleton := by
  rw [isSmoothPoint_iff_subsingleton_functionalLimits hA]
  refine forall_congr' fun T ↦ ?_
  constructor
  · intro hsub μ₁ hμ₁ μ₂ hμ₂
    have h1 := (mem_innerLimitSet_iff_star_mem_functionalLimitSet A T μ₁).mp hμ₁
    have h2 := (mem_innerLimitSet_iff_star_mem_functionalLimitSet A T μ₂).mp hμ₂
    exact (RingHom.injective (starRingEnd ℂ)) (hsub h1 h2)
  · intro hsub ν₁ hν₁ ν₂ hν₂
    have h1 : starRingEnd ℂ ν₁ ∈ innerLimitSet A T := by
      rw [mem_innerLimitSet_iff_star_mem_functionalLimitSet]
      simpa using hν₁
    have h2 : starRingEnd ℂ ν₂ ∈ innerLimitSet A T := by
      rw [mem_innerLimitSet_iff_star_mem_functionalLimitSet]
      simpa using hν₂
    exact (RingHom.injective (starRingEnd ℂ)) (hsub h1 h2)

end SmoothnessHilbert

end Papers.arxiv_2606_18736
