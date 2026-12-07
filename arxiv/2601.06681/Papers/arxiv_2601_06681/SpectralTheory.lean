module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Tadej, Ricardo Martinez-Garcia,
   Michael Hecht, "Extinction and persistence criteria in non-local Klausmeier model of
   vegetation dynamics on flat landscapes", arXiv:2601.06681 (v2),
   https://arxiv.org/abs/2601.06681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06681.DispersalOperator

import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Spectral Theory and Domain Monotonicity (`arXiv:2601.06681v2`)

This module develops the variational spectral theory of the non-local dispersal operator
$-\mathcal{L}$ on $L^2(\Omega)$ for bounded nonempty open domains $\Omega \subset \mathbb{R}^n$
from Tadej, Martinez-Garcia, and Hecht (`arXiv:2601.06681v2`), proved under standard Lean axioms:

- `principalEigenvalue`: the principal eigenvalue $\beta_1(\Omega)$, defined as the infimum of
  the Rayleigh quotient $\langle -\mathcal{L} v, v \rangle / \|v\|_{L^2(\Omega)}^2$.
- `isLeast_rayleighQuotient_neg_dispersalOpL2` and `principalEigenvalue_mul_norm_sq_le`:
  attainment of the Rayleigh infimum.
- `exists_nonneg_principalEigenfunction` and
  `hasEigenvalue_neg_dispersalOpL2_principalEigenvalue`: existence of a nonnegative unit
  principal eigenfunction in $L^2(\Omega)$.
- `principalEigenvalue_lt_one` and `principalEigenvalue_pos`: $0 < \beta_1(\Omega) < 1$ when
  $n \ge 1$.
- `principalEigenvalue_mono` and `principalEigenvalue_strictAnti`: weak and strict domain
  monotonicity of $\beta_1(\Omega)$ under inclusion and connected enlargement with positive
  differential volume.

## Main declarations

- `principalEigenvalue`, `principalEigenvalue_def`
- `isLeast_rayleighQuotient_neg_dispersalOpL2`, `principalEigenvalue_mul_norm_sq_le`
- `exists_nonneg_principalEigenfunction`, `hasEigenvalue_neg_dispersalOpL2_principalEigenvalue`
- `principalEigenvalue_lt_one`, `principalEigenvalue_pos`
- `principalEigenvalue_mono`, `principalEigenvalue_strictAnti`

## Source correspondence

- `main.tex`, Section 3 (variational spectral theory of the
  non-local dispersal operator $-\mathcal{L}$ on $L^2(\Omega)$: principal eigenvalue
  $\beta_1(\Omega)$, nonnegativity of the principal eigenfunction, $0 < \beta_1(\Omega) < 1$,
  and domain monotonicity): `principalEigenvalue`, `isLeast_rayleighQuotient_neg_dispersalOpL2`,
  `exists_nonneg_principalEigenfunction`, `principalEigenvalue_lt_one`,
  `principalEigenvalue_pos`, `principalEigenvalue_mono`, `principalEigenvalue_strictAnti`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2601_06681

/-! ### Private measure helpers -/

section PrivateHelpers

private theorem isFiniteMeasure_restrict_of_isBounded {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).1 hΩb
  exact isFiniteMeasure_restrict.2
    ((measure_mono hR).trans_lt (isCompact_closedBall 0 R).measure_lt_top).ne

private theorem measure_lt_top_of_isBounded {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ∞ := by
  have := isFiniteMeasure_restrict_of_isBounded hΩb
  simpa using MeasureTheory.measure_lt_top (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
    univ

private theorem integrable_kernel_sub_left {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : IsKlausmeierKernel J) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ J (x - y)) := by
  have hsub : (fun y ↦ J (x - y)) = fun y ↦ J (y - x) := funext fun y ↦ by
    rw [← hJ.symm (y - x), neg_sub]
  rw [hsub]; exact hJ.integrable.comp_sub_right x

private theorem memLp_indicator_lp {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    MemLp ((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator v) 2 volume := by
  rw [MemLp, eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet.nullMeasurableSet]
  exact (Lp.memLp v).eLpNorm_lt_top

end PrivateHelpers

/-! ### Principal eigenvalue and domain monotonicity -/

section SpectralTheory

variable {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The principal eigenvalue $\beta_1(\Omega)$ of $-\mathcal{L}$ on $L^2(\Omega)$, defined as the
infimum of the Rayleigh quotient $\langle -\mathcal{L} v, v \rangle / \|v\|_{L^2(\Omega)}^2$
over nonzero $v \in L^2(\Omega)$. -/
@[expose]
def principalEigenvalue (hJ : IsKlausmeierKernel J) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (_ : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) : ℝ :=
  sInf {r : ℝ | ∃ v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
    v ≠ 0 ∧ ⟪-(dispersalOpL2 hJ Ω hΩb v), v⟫_ℝ / ‖v‖ ^ 2 = r}

/-- Definitional unfolding of `principalEigenvalue` as the infimum of the Rayleigh quotient of
$-\mathcal{L}$ over nonzero functions in $L^2(\Omega)$. -/
theorem principalEigenvalue_def (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    principalEigenvalue hJ Ω hΩb hΩne =
      sInf {r : ℝ | ∃ v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
        v ≠ 0 ∧ ⟪-(dispersalOpL2 hJ Ω hΩb v), v⟫_ℝ / ‖v‖ ^ 2 = r} := rfl

private theorem exists_pos_inner_dispersalKernelOpL2 (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    ∃ v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      v ≠ 0 ∧ 0 < ⟪dispersalKernelOpL2 hJ Ω hΩb v, v⟫_ℝ := by
  obtain ⟨x₀, hx₀⟩ := hΩne
  obtain ⟨r₁, hr₁, hballΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
  obtain ⟨r₂, δ, hr₂, hδ, hJball⟩ := hJ.exists_pos_ball
  let r : ℝ := min r₁ (r₂ / 2)
  have hr : 0 < r := lt_min hr₁ (half_pos hr₂)
  let B := ball x₀ r
  have hB_sub : B ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (ball_subset_ball (min_le_left _ _)).trans hballΩ
  have hB_fin : volume B < ∞ :=
    (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top
  have hB_lt : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) B < ∞ := by
    rwa [Measure.restrict_apply measurableSet_ball, Set.inter_eq_left.2 hB_sub]
  have hB_pos : 0 < volume B := measure_ball_pos volume x₀ hr
  let v := indicatorConstLp 2 measurableSet_ball hB_lt.ne (1 : ℝ)
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hnorm : ‖v‖ = (volume B).toReal ^ (1 / 2 : ℝ) := by
      rw [norm_indicatorConstLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top,
        Measure.real_def, Measure.restrict_apply measurableSet_ball, Set.inter_eq_left.2 hB_sub]
      norm_num
    have hpos : 0 < ‖v‖ := by
      rw [hnorm]; exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hB_pos.ne' hB_fin.ne) _
    rw [h0, norm_zero] at hpos; exact lt_irrefl 0 hpos
  refine ⟨v, hv_ne, ?_⟩
  have h_ae : (v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      B.indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
  have hinner : ⟪dispersalKernelOpL2 hJ Ω hΩb v, v⟫_ℝ = ∫ x in B, ∫ y in B, J (x - y) := by
    rw [L2.inner_def]
    have h1 : ∫ x in (Ω : Set _), ⟪dispersalKernelOpL2 hJ Ω hΩb v x, v x⟫_ℝ =
        ∫ x in (Ω : Set _), (∫ y in (Ω : Set _), J (x - y) * v y) * v x :=
      integral_congr_ae ((coeFn_dispersalKernelOpL2 hJ Ω hΩb v).mono fun x hx ↦ by
        dsimp only; rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm, hx])
    have h2 : ∀ x, ∫ y in (Ω : Set _), J (x - y) * v y = ∫ y in B, J (x - y) := fun x ↦ by
      have hv_y : ∫ y in (Ω : Set _), J (x - y) * v y =
          ∫ y in (Ω : Set _),
            J (x - y) * B.indicator (fun _ ↦ (1 : ℝ)) y :=
        integral_congr_ae
          (h_ae.mono fun y hy ↦ by dsimp only; rw [hy])
      rw [hv_y, ← integral_indicator Ω.isOpen.measurableSet,
        ← integral_indicator measurableSet_ball]
      congr 1; ext y; by_cases hyB : y ∈ B
      · simp [B, hyB, hB_sub hyB]
      · simp [B, hyB]
    rw [h1]; simp_rw [h2]
    have hv_x : ∫ x in (Ω : Set _), (∫ y in B, J (x - y)) * v x =
        ∫ x in (Ω : Set _), (∫ y in B, J (x - y)) * B.indicator (fun _ ↦ (1 : ℝ)) x :=
      integral_congr_ae (h_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hv_x, ← integral_indicator Ω.isOpen.measurableSet, ← integral_indicator measurableSet_ball]
    congr 1; ext x; by_cases hxB : x ∈ B
    · simp [B, hxB, hB_sub hxB]
    · simp [B, hxB]
  rw [hinner]
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hB_fin.ne
  have h_int_const : ∫ _ in B, ∫ _ in B, δ = δ * (volume B).toReal ^ 2 := by
    simp [Measure.real_def, sq]; ring
  have hvol_pos : 0 < (volume B).toReal := ENNReal.toReal_pos hB_pos.ne' hB_fin.ne
  refine (by positivity : 0 < δ * (volume B).toReal ^ 2).trans_le (h_int_const.symm.trans_le ?_)
  obtain ⟨M, _, hMJ⟩ := hJ.exists_bound
  have houter_int : IntegrableOn (fun x ↦ ∫ y in B, J (x - y)) B := by
    refine (integrableOn_const (hs := hB_fin.ne) (C := M * (volume B).toReal)).mono' ?_ ?_
    · exact (continuous_of_dominated (bound := fun _ ↦ M)
        (fun x ↦ (integrable_kernel_sub_left hJ x).integrableOn.aestronglyMeasurable)
        (fun x ↦ Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (hJ.nonneg _)]; exact hMJ _)
        (integrable_const _) (Eventually.of_forall fun _ ↦
          hJ.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x _
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_ball fun _ _ ↦ hJ.nonneg _)]
      exact (setIntegral_mono_on (integrable_kernel_sub_left hJ x).integrableOn
        (integrableOn_const (hs := hB_fin.ne)) measurableSet_ball fun y _ ↦ hMJ _).trans_eq
        (by simp [Measure.real_def, mul_comm])
  refine setIntegral_mono_on (integrableOn_const (hs := hB_fin.ne)) houter_int measurableSet_ball
    fun x hx ↦ setIntegral_mono_on (integrableOn_const (hs := hB_fin.ne))
      (integrable_kernel_sub_left hJ x).integrableOn measurableSet_ball fun y hy ↦
      hJball (x - y) ?_
  rw [mem_ball_zero_iff]
  have hx' : ‖x - x₀‖ < r := by simpa only [dist_eq_norm] using mem_ball.1 hx
  have hy' : ‖x₀ - y‖ < r := by simpa only [dist_eq_norm, norm_sub_rev] using mem_ball.1 hy
  calc ‖x - y‖ = ‖(x - x₀) + (x₀ - y)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖x - x₀‖ + ‖x₀ - y‖ := norm_add_le _ _
    _ < r + r := add_lt_add hx' hy'
    _ ≤ r₂ := by linarith [min_le_right r₁ (r₂ / 2)]

private theorem rayleigh_sub_eq_hasSum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {s : Set H} (b : HilbertBasis s ℝ H)
    {K_J : H →L[ℝ] H} {μ : s → ℝ} (happly : ∀ i, K_J (b i) = μ i • b i) (c : ℝ) (v : H) :
    HasSum (fun i ↦ (c - μ i) * (b.repr v i) ^ 2) (c * ‖v‖ ^ 2 - ⟪K_J v, v⟫_ℝ) := by
  have h1 : HasSum (fun i ↦ c * (b.repr v i) ^ 2) (c * ‖v‖ ^ 2) := by
    have hb := (b.hasSum_inner_mul_inner v v).mul_left c
    rw [real_inner_self_eq_norm_sq] at hb
    exact hb.congr_fun fun i ↦ by rw [b.repr_apply_apply, real_inner_comm v (b i), sq]
  have h2 : HasSum (fun i ↦ μ i * (b.repr v i) ^ 2) ⟪K_J v, v⟫_ℝ := by
    have hs := (innerSL ℝ v).hasSum
      (ContinuousLinearMap.hasSum_smul_repr_of_apply_eq_smul K_J b μ happly v)
    rw [real_inner_comm]
    refine hs.congr_fun fun i ↦ ?_
    simp only [innerSL_apply_apply, inner_smul_right, b.repr_apply_apply, real_inner_comm v (b i)]
    ring
  simpa only [sub_mul] using h1.sub h2

private theorem exists_maximal_kernel_eigenbasis (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    ∃ (s : Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
      (b : HilbertBasis s ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
      (μ : s → ℝ) (i_max : s),
      0 < μ i_max ∧
      (∀ i, dispersalKernelOpL2 hJ Ω hΩb (b i) = μ i • b i) ∧
      (∀ i, μ i ≤ μ i_max) := by
  let H := Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
  let K_J := dispersalKernelOpL2 hJ Ω hΩb
  obtain ⟨s, b, μ, hb_coe, hev⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
    (isCompactOperator_dispersalKernelOpL2 hJ Ω hΩb) (isSymmetric_dispersalKernelOpL2 hJ Ω hΩb)
  have happly : ∀ i, K_J (b i) = μ i • b i := fun i ↦ by
    have h := (hev i).apply_eq_smul; rwa [← hb_coe] at h
  obtain ⟨v₀, _, hv₀_pos⟩ := exists_pos_inner_dispersalKernelOpL2 hJ Ω hΩb hΩne
  have hi₀ : ∃ i₀ : s, 0 < μ i₀ := by
    by_contra! hnonpos
    have hle := (rayleigh_sub_eq_hasSum b happly 0 v₀).nonneg fun i ↦ by
      rw [zero_sub]; exact mul_nonneg (neg_nonneg.2 (hnonpos i)) (sq_nonneg _)
    linarith
  obtain ⟨i₀, hi₀_pos⟩ := hi₀
  let S : Set s := {i : s | μ i₀ ≤ μ i}
  have hS_fin : S.Finite := by
    refine (Orthonormal.finite_setOf_le_norm_apply b.orthonormal
      (isCompactOperator_dispersalKernelOpL2 hJ Ω hΩb) hi₀_pos).subset fun i hi ↦ ?_
    rw [Set.mem_ofPred_eq, happly i, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs]
    exact hi.trans (le_abs_self _)
  have hi₀_S : i₀ ∈ S := show μ i₀ ≤ μ i₀ from le_rfl
  obtain ⟨i_max, hi_max_fin, hi_max⟩ :=
    hS_fin.toFinset.exists_max_image μ ⟨i₀, hS_fin.mem_toFinset.2 hi₀_S⟩
  have hi_max_mem : μ i₀ ≤ μ i_max := hS_fin.mem_toFinset.1 hi_max_fin
  refine ⟨s, b, μ, i_max, hi₀_pos.trans_le hi_max_mem, happly, fun i ↦ ?_⟩
  by_cases hi : i ∈ S
  · exact hi_max i (hS_fin.mem_toFinset.2 hi)
  · exact (lt_of_not_ge hi).le.trans hi_max_mem

private theorem principalEigenvalue_eq_one_sub (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {s : Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))}
    (b : HilbertBasis s ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    {μ : s → ℝ} {i_max : s} (happly : ∀ i, dispersalKernelOpL2 hJ Ω hΩb (b i) = μ i • b i)
    (hmax : ∀ i, μ i ≤ μ i_max) :
    IsLeast {r : ℝ | ∃ v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
        v ≠ 0 ∧ ⟪-(dispersalOpL2 hJ Ω hΩb v), v⟫_ℝ / ‖v‖ ^ 2 = r} (1 - μ i_max) ∧
      principalEigenvalue hJ Ω hΩb hΩne = 1 - μ i_max := by
  have hleast :
      IsLeast {r : ℝ | ∃ v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
        v ≠ 0 ∧ ⟪-(dispersalOpL2 hJ Ω hΩb v), v⟫_ℝ / ‖v‖ ^ 2 = r} (1 - μ i_max) := by
    refine ⟨⟨b i_max, b.orthonormal.ne_zero i_max, ?_⟩, ?_⟩
    · rw [inner_neg_left, dispersalOpL2_def, sub_apply, ContinuousLinearMap.id_apply,
        inner_sub_left, happly i_max, inner_smul_left, real_inner_self_eq_norm_sq,
        b.orthonormal.1 i_max]
      norm_num
    · rintro r ⟨v, hv0, rfl⟩
      have hnonneg : 0 ≤ μ i_max * ‖v‖ ^ 2 - ⟪dispersalKernelOpL2 hJ Ω hΩb v, v⟫_ℝ :=
        (rayleigh_sub_eq_hasSum b happly (μ i_max) v).nonneg fun i ↦
          mul_nonneg (sub_nonneg.2 (hmax i)) (sq_nonneg _)
      rw [le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.2 hv0)), inner_neg_left, dispersalOpL2_def,
        sub_apply, ContinuousLinearMap.id_apply, inner_sub_left, real_inner_self_eq_norm_sq]
      linarith
  exact ⟨hleast, by rw [principalEigenvalue_def, hleast.csInf_eq]⟩

private theorem apply_eq_principalEigenvalue_of_rayleigh_eq
    (hJ : IsKlausmeierKernel J) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {s : Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))}
    (b : HilbertBasis s ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    {μ : s → ℝ} {i_max : s} (happly : ∀ i, dispersalKernelOpL2 hJ Ω hΩb (b i) = μ i • b i)
    (hmax : ∀ i, μ i ≤ μ i_max)
    {v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hv : ⟪dispersalKernelOpL2 hJ Ω hΩb v, v⟫_ℝ = μ i_max * ‖v‖ ^ 2) :
    dispersalKernelOpL2 hJ Ω hΩb v = μ i_max • v := by
  have hsum := rayleigh_sub_eq_hasSum b happly (μ i_max) v
  rw [hv, sub_self] at hsum
  have hzero : ∀ i, (μ i_max - μ i) * (b.repr v i) ^ 2 = 0 := fun i ↦
    congr_fun ((hasSum_zero_iff_of_nonneg (fun j ↦
      mul_nonneg (sub_nonneg.2 (hmax j)) (sq_nonneg _))).1 hsum) i
  have hcoef : ∀ i, μ i • b.repr v i • b i = (μ i_max * b.repr v i) • b i := fun i ↦ by
    have hmul : (μ i_max - μ i) * b.repr v i = 0 := by
      rcases mul_eq_zero.1 (hzero i) with h | h
      · simp [h]
      · simp [sq_eq_zero_iff.1 h]
    rw [smul_smul, show μ i * b.repr v i = μ i_max * b.repr v i by linarith]
  have h1 := ContinuousLinearMap.hasSum_smul_repr_of_apply_eq_smul
    (dispersalKernelOpL2 hJ Ω hΩb) b μ happly v
  have h2 : HasSum (fun i ↦ (μ i_max * b.repr v i) • b i) (μ i_max • v) := by
    have hs := (b.hasSum_repr v).mapL (μ i_max • ContinuousLinearMap.id ℝ _)
    simpa only [smul_apply, ContinuousLinearMap.id_apply, smul_smul] using hs
  exact (h1.congr_fun fun i ↦ (hcoef i).symm).unique h2

/-- Attainment of the principal eigenvalue $\beta_1(\Omega)$ as the least Rayleigh quotient of
$-\mathcal{L}$ over nonzero functions in $L^2(\Omega)$. -/
theorem isLeast_rayleighQuotient_neg_dispersalOpL2 (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    IsLeast {r : ℝ | ∃ v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
        v ≠ 0 ∧ ⟪-(dispersalOpL2 hJ Ω hΩb v), v⟫_ℝ / ‖v‖ ^ 2 = r}
      (principalEigenvalue hJ Ω hΩb hΩne) := by
  obtain ⟨_, b, _, i_max, _, happly, hmax⟩ := exists_maximal_kernel_eigenbasis hJ Ω hΩb hΩne
  obtain ⟨hleast, heq⟩ := principalEigenvalue_eq_one_sub hJ Ω hΩb hΩne b happly hmax
  rwa [heq]

/-- Variational Rayleigh inequality: $\beta_1(\Omega) \|v\|_{L^2(\Omega)}^2 \le
\langle -\mathcal{L} v, v \rangle_{L^2(\Omega)}$ for all $v \in L^2(\Omega)$. -/
theorem principalEigenvalue_mul_norm_sq_le (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    principalEigenvalue hJ Ω hΩb hΩne * ‖v‖ ^ 2 ≤ ⟪-(dispersalOpL2 hJ Ω hΩb v), v⟫_ℝ := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  · exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.2 hv0))).1
      ((isLeast_rayleighQuotient_neg_dispersalOpL2 hJ Ω hΩb hΩne).2 ⟨v, hv0, rfl⟩)

private theorem inner_dispersalKernelOpL2_eq_prod (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      J (p.1 - p.2) * f p.2 * f p.1) (μΩ.prod μΩ) ∧
    ⟪dispersalKernelOpL2 hJ Ω hΩb f, f⟫_ℝ =
      ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        J (p.1 - p.2) * f p.2 * f p.1 ∂(μΩ.prod μΩ) := by
  intro μΩ
  have : IsFiniteMeasure μΩ := isFiniteMeasure_restrict_of_isBounded hΩb
  obtain ⟨M, _, hMJ⟩ := hJ.exists_bound
  have hmeas : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      J (p.1 - p.2) * f p.2 * f p.1) (μΩ.prod μΩ) :=
    ((hJ.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f).comp_snd).mul (Lp.aestronglyMeasurable f).comp_fst
  have hm1 : AEStronglyMeasurable
      (Function.uncurry fun x (_ : EuclideanSpace ℝ (Fin n)) ↦ f x ^ 2) (μΩ.prod μΩ) :=
    ((Lp.aestronglyMeasurable f).pow 2).comp_fst
  have hbd1 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f p.1 ^ 2) (μΩ.prod μΩ) := by
    change Integrable (Function.uncurry fun x (_ : EuclideanSpace ℝ (Fin n)) ↦ f x ^ 2)
      (μΩ.prod μΩ)
    rw [integrable_prod_iff hm1]
    refine ⟨Eventually.of_forall fun x ↦ by
        simpa only [Function.uncurry_apply_pair] using integrable_const (μ := μΩ) (f x ^ 2),
      ((Lp.memLp f).integrable_sq.const_mul (μΩ univ).toReal).congr
        (Eventually.of_forall fun x ↦ ?_)⟩
    simp [integral_const, Measure.real_def]
  have hbd2 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f p.2 ^ 2) (μΩ.prod μΩ) := hbd1.swap
  have hbd : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      M * ((f p.1 ^ 2 + f p.2 ^ 2) / 2)) (μΩ.prod μΩ) :=
    ((hbd1.add hbd2).div_const 2).const_mul M
  have hint : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      J (p.1 - p.2) * f p.2 * f p.1) (μΩ.prod μΩ) := by
    refine hbd.mono' hmeas (Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hJ.nonneg _)]
    have hsq : |f y| * |f x| ≤ (f x ^ 2 + f y ^ 2) / 2 := by
      nlinarith [sq_nonneg (|f x| - |f y|), sq_abs (f x), sq_abs (f y)]
    calc J (x - y) * |f y| * |f x| = J (x - y) * (|f y| * |f x|) := by ring
      _ ≤ M * ((f x ^ 2 + f y ^ 2) / 2) := mul_le_mul (hMJ _) hsq (by positivity)
          (le_trans (hJ.nonneg 0) (hMJ 0))
  refine ⟨hint, ?_⟩
  rw [L2.inner_def]
  have hlhs : ∫ x, ⟪dispersalKernelOpL2 hJ Ω hΩb f x, f x⟫_ℝ ∂μΩ =
      ∫ x, ∫ y, J (x - y) * f y * f x ∂μΩ ∂μΩ :=
    integral_congr_ae ((coeFn_dispersalKernelOpL2 hJ Ω hΩb f).mono fun x hx ↦ by
      dsimp only; rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm, hx,
        integral_mul_const])
  rw [hlhs, integral_prod _ hint]

/-- Existence of a normalized nonnegative principal eigenfunction $v \in L^2(\Omega)$ with
$\|v\|_{L^2(\Omega)} = 1$, $v \ge 0$ a.e., and $-\mathcal{L} v = \beta_1(\Omega) v$. -/
theorem exists_nonneg_principalEigenfunction (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    ∃ v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      ‖v‖ = 1 ∧ (0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] v) ∧
      -(dispersalOpL2 hJ Ω hΩb v) = principalEigenvalue hJ Ω hΩb hΩne • v := by
  obtain ⟨_, b, μ, i_max, _, happly, hmax⟩ := exists_maximal_kernel_eigenbasis hJ Ω hΩb hΩne
  have hβ := (principalEigenvalue_eq_one_sub hJ Ω hΩb hΩne b happly hmax).2
  let u := b i_max
  have hu_norm : ‖u‖ = 1 := b.orthonormal.1 i_max
  have hw_mem : MemLp (fun x ↦ |u x|) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    simpa only [Real.norm_eq_abs] using (Lp.memLp u).norm
  let w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := hw_mem.toLp _
  have hw_ae : (w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ |u x| :=
    hw_mem.coeFn_toLp
  have hw_norm : ‖w‖ = 1 := by
    rw [Lp.norm_toLp, show eLpNorm (fun x ↦ |u x|) 2 (volume.restrict (Ω : Set _)) =
      eLpNorm (u : EuclideanSpace ℝ (Fin n) → ℝ) 2 (volume.restrict (Ω : Set _)) from by
        simpa only [Real.norm_eq_abs] using
          eLpNorm_norm (u : EuclideanSpace ℝ (Fin n) → ℝ) (Lp.aestronglyMeasurable u),
      ← Lp.norm_def, hu_norm]
  have hw_nonneg : 0 ≤ᵐ[volume.restrict (Ω : Set _)] w :=
    hw_ae.mono fun _ hx ↦ by rw [Pi.zero_apply, hx]; exact abs_nonneg _
  have hw_rayleigh : ⟪dispersalKernelOpL2 hJ Ω hΩb w, w⟫_ℝ = μ i_max * ‖w‖ ^ 2 := by
    refine le_antisymm ?_ ?_
    · linarith [(rayleigh_sub_eq_hasSum b happly (μ i_max) w).nonneg fun i ↦
        mul_nonneg (sub_nonneg.2 (hmax i)) (sq_nonneg _)]
    · rw [hw_norm, one_pow, mul_one]
      have h_ku : ⟪dispersalKernelOpL2 hJ Ω hΩb u, u⟫_ℝ = μ i_max := by
        rw [happly i_max, inner_smul_left, real_inner_self_eq_norm_sq, hu_norm]; simp
      rw [← h_ku]
      let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
      obtain ⟨hu_int, hu_eq⟩ := inner_dispersalKernelOpL2_eq_prod hJ Ω hΩb u
      obtain ⟨hw_int, hw_eq⟩ := inner_dispersalKernelOpL2_eq_prod hJ Ω hΩb w
      rw [hu_eq, hw_eq]
      refine integral_mono_ae hu_int hw_int ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hw_ae,
        Measure.quasiMeasurePreserving_snd.ae_eq_comp hw_ae] with ⟨x, y⟩ hx hy
      change w x = |u x| at hx; change w y = |u y| at hy
      rw [hx, hy, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (by rw [abs_mul])) (hJ.nonneg _)
  refine ⟨w, hw_norm, hw_nonneg, ?_⟩
  have hK := apply_eq_principalEigenvalue_of_rayleigh_eq hJ Ω hΩb b happly hmax hw_rayleigh
  rw [hβ, dispersalOpL2_def, sub_apply, ContinuousLinearMap.id_apply, neg_sub, hK, sub_smul,
    one_smul]

/-- The principal eigenvalue $\beta_1(\Omega)$ is an eigenvalue of $-\mathcal{L}$ on
$L^2(\Omega)$. -/
theorem hasEigenvalue_neg_dispersalOpL2_principalEigenvalue (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    Module.End.HasEigenvalue (-(dispersalOpL2 hJ Ω hΩb) :
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
      (principalEigenvalue hJ Ω hΩb hΩne) := by
  obtain ⟨v, hv_norm, _, hveq⟩ := exists_nonneg_principalEigenfunction hJ Ω hΩb hΩne
  have hv0 : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm; exact zero_ne_one hv_norm
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hveq, hv0⟩

/-- Strict upper bound $\beta_1(\Omega) < 1$ on any bounded nonempty open domain $\Omega$. -/
theorem principalEigenvalue_lt_one (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    principalEigenvalue hJ Ω hΩb hΩne < 1 := by
  obtain ⟨v, hv0, hv_pos⟩ := exists_pos_inner_dispersalKernelOpL2 hJ Ω hΩb hΩne
  have hle := principalEigenvalue_mul_norm_sq_le hJ Ω hΩb hΩne v
  rw [inner_neg_left, dispersalOpL2_def, sub_apply, ContinuousLinearMap.id_apply,
    inner_sub_left, real_inner_self_eq_norm_sq] at hle
  have hnorm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv0)
  nlinarith

/-- Strict positivity $\beta_1(\Omega) > 0$ on any bounded nonempty open domain $\Omega \subset
\mathbb{R}^n$ with $n \ge 1$. -/
theorem principalEigenvalue_pos (hn : 0 < n) (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    0 < principalEigenvalue hJ Ω hΩb hΩne := by
  obtain ⟨β, hβ, hcoerc⟩ := exists_coercive_neg_dispersalOpL2 hn hJ Ω hΩb
  obtain ⟨v, hv_norm, _, hveq⟩ := exists_nonneg_principalEigenfunction hJ Ω hΩb hΩne
  have h1 := hcoerc v
  rw [hveq, inner_smul_left, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one,
    starRingEnd_apply, star_trivial] at h1
  linarith

private theorem ae_restrict_mem_imp {n : ℕ} {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin n))}
    {P : EuclideanSpace ℝ (Fin n) → Prop} (h : ∀ᵐ x ∂volume.restrict (Ω₁ : Set _), P x) :
    ∀ᵐ x ∂volume.restrict (Ω₂ : Set _), x ∈ (Ω₁ : Set _) → P x :=
  ae_restrict_of_ae ((ae_restrict_iff' Ω₁.isOpen.measurableSet).1 h)

private theorem extendLp_map_add {n : ℕ} {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin n))}
    (u v : Lp ℝ 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin n))))) :
    MemLp.toLp ((Ω₁ : Set _).indicator (u + v : Lp ℝ 2 _))
        ((memLp_indicator_lp Ω₁ (u + v)).restrict (Ω₂ : Set _)) =
      MemLp.toLp ((Ω₁ : Set _).indicator u) ((memLp_indicator_lp Ω₁ u).restrict (Ω₂ : Set _)) +
      MemLp.toLp ((Ω₁ : Set _).indicator v) ((memLp_indicator_lp Ω₁ v).restrict (Ω₂ : Set _)) := by
  refine Lp.ext ?_
  filter_upwards [MemLp.coeFn_toLp ((memLp_indicator_lp Ω₁ (u + v)).restrict (Ω₂ : Set _)),
    Lp.coeFn_add (MemLp.toLp _ ((memLp_indicator_lp Ω₁ u).restrict (Ω₂ : Set _)))
      (MemLp.toLp _ ((memLp_indicator_lp Ω₁ v).restrict (Ω₂ : Set _))),
    MemLp.coeFn_toLp ((memLp_indicator_lp Ω₁ u).restrict (Ω₂ : Set _)),
    MemLp.coeFn_toLp ((memLp_indicator_lp Ω₁ v).restrict (Ω₂ : Set _)),
    ae_restrict_mem_imp (Ω₂ := Ω₂) (Lp.coeFn_add u v)] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4]
  by_cases hx : x ∈ (Ω₁ : Set _)
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, h5 hx,
      Pi.add_apply]
  · simp [hx]

private theorem extendLp_map_smul {n : ℕ} {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin n))}
    (c : ℝ) (v : Lp ℝ 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin n))))) :
    MemLp.toLp ((Ω₁ : Set _).indicator (c • v : Lp ℝ 2 _))
        ((memLp_indicator_lp Ω₁ (c • v)).restrict (Ω₂ : Set _)) =
      c • MemLp.toLp ((Ω₁ : Set _).indicator v)
        ((memLp_indicator_lp Ω₁ v).restrict (Ω₂ : Set _)) := by
  refine Lp.ext ?_
  filter_upwards [MemLp.coeFn_toLp ((memLp_indicator_lp Ω₁ (c • v)).restrict (Ω₂ : Set _)),
    Lp.coeFn_smul c (MemLp.toLp _ ((memLp_indicator_lp Ω₁ v).restrict (Ω₂ : Set _))),
    MemLp.coeFn_toLp ((memLp_indicator_lp Ω₁ v).restrict (Ω₂ : Set _)),
    ae_restrict_mem_imp (Ω₂ := Ω₂) (Lp.coeFn_smul c v)] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
  by_cases hx : x ∈ (Ω₁ : Set _)
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h4 hx, Pi.smul_apply, smul_eq_mul]
  · simp [hx]

private def extendLp {n : ℕ} {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin n))} (hle : Ω₁ ≤ Ω₂) :
    Lp ℝ 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin n)))) →ₗᵢ[ℝ]
      Lp ℝ 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin n)))) where
  toFun v := MemLp.toLp ((Ω₁ : Set _).indicator v) ((memLp_indicator_lp Ω₁ v).restrict _)
  map_add' u v := extendLp_map_add u v
  map_smul' c v := by rw [RingHom.id_apply]; exact extendLp_map_smul c v
  norm_map' v := by
    change ‖MemLp.toLp ((Ω₁ : Set _).indicator v) ((memLp_indicator_lp Ω₁ v).restrict _)‖ = ‖v‖
    rw [Lp.norm_toLp, Lp.norm_def,
      eLpNorm_indicator_eq_eLpNorm_restrict Ω₁.isOpen.measurableSet.nullMeasurableSet,
      Measure.restrict_restrict Ω₁.isOpen.measurableSet, Set.inter_eq_left.2 hle]

private theorem extendLp_ae_eq {n : ℕ} {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin n))} (hle : Ω₁ ≤ Ω₂)
    (v : Lp ℝ 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin n))))) :
    (extendLp hle v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω₂ : Set _)]
      (Ω₁ : Set (EuclideanSpace ℝ (Fin n))).indicator v :=
  MemLp.coeFn_toLp ((memLp_indicator_lp Ω₁ v).restrict _)

private theorem inner_neg_dispersalOpL2_extendLp (hJ : IsKlausmeierKernel J)
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin n))} (hle : Ω₁ ≤ Ω₂)
    (hΩ₂b : IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin n))))
    (v : Lp ℝ 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin n))))) :
    ⟪-(dispersalOpL2 hJ Ω₂ hΩ₂b (extendLp hle v)), extendLp hle v⟫_ℝ =
      ⟪-(dispersalOpL2 hJ Ω₁ (hΩ₂b.subset hle) v), v⟫_ℝ := by
  rw [inner_neg_dispersalOpL2_self_eq hJ Ω₂ hΩ₂b (extendLp hle v),
    inner_neg_dispersalOpL2_self_eq hJ Ω₁ (hΩ₂b.subset hle) v]
  congr 1; refine integral_congr_ae ?_
  have h_ext : (Ω₂ : Set (EuclideanSpace ℝ (Fin n))).indicator (extendLp hle v) =ᵐ[volume]
      (Ω₁ : Set (EuclideanSpace ℝ (Fin n))).indicator v := by
    have h1 : ∀ᵐ x ∂volume.restrict (Ω₂ : Set _),
        (Ω₂ : Set _).indicator (extendLp hle v) x = (Ω₁ : Set _).indicator v x := by
      filter_upwards [extendLp_ae_eq hle v, ae_restrict_mem Ω₂.isOpen.measurableSet] with x hx hx₂
      rw [Set.indicator_of_mem hx₂, hx]
    rw [ae_restrict_iff' Ω₂.isOpen.measurableSet] at h1
    filter_upwards [h1] with x hx
    by_cases hx₂ : x ∈ (Ω₂ : Set _)
    · exact hx hx₂
    · have hx₁ : x ∉ (Ω₁ : Set _) := fun h ↦ hx₂ (hle h)
      simp [hx₂, hx₁]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp h_ext,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp h_ext] with p hp1 hp2
  dsimp only [Function.comp_apply] at hp1 hp2
  rw [hp1, hp2]

/-- Weak domain monotonicity of the principal eigenvalue: if $\Omega_1 \subseteq \Omega_2$
with $\Omega_1$ nonempty and $\Omega_2$ bounded, then $\beta_1(\Omega_2) \le \beta_1(\Omega_1)$. -/
theorem principalEigenvalue_mono (hJ : IsKlausmeierKernel J)
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin n))} (hle : Ω₁ ≤ Ω₂)
    (hΩ₂b : IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ₁ne : (Ω₁ : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    principalEigenvalue hJ Ω₂ hΩ₂b (hΩ₁ne.mono hle) ≤
      principalEigenvalue hJ Ω₁ (hΩ₂b.subset hle) hΩ₁ne := by
  let hΩ₁b := hΩ₂b.subset hle
  let hΩ₂ne := hΩ₁ne.mono hle
  refine le_csInf ⟨_, (isLeast_rayleighQuotient_neg_dispersalOpL2 hJ Ω₁ hΩ₁b hΩ₁ne).1⟩ ?_
  rintro r ⟨v, hv0, rfl⟩
  let v₂ := extendLp hle v
  have hv₂0 : v₂ ≠ 0 := fun h0 ↦ hv0 ((extendLp hle).injective (by simp [v₂, h0]))
  rw [← (extendLp hle).norm_map v, ← inner_neg_dispersalOpL2_extendLp hJ hle hΩ₂b v]
  exact (isLeast_rayleighQuotient_neg_dispersalOpL2 hJ Ω₂ hΩ₂b hΩ₂ne).2 ⟨_, hv₂0, rfl⟩

/-- Strict domain monotonicity of the principal eigenvalue: if $\Omega_1 \subseteq \Omega_2$
with $\Omega_1$ nonempty, $\Omega_2$ bounded and preconnected, and
$\mathrm{vol}(\Omega_2 \setminus \Omega_1) > 0$, then $\beta_1(\Omega_2) < \beta_1(\Omega_1)$. -/
theorem principalEigenvalue_strictAnti (hJ : IsKlausmeierKernel J)
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin n))} (hle : Ω₁ ≤ Ω₂)
    (hΩ₂b : IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ₁ne : (Ω₁ : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hconn : IsPreconnected (Ω₂ : Set (EuclideanSpace ℝ (Fin n))))
    (hvol : 0 < volume ((Ω₂ : Set (EuclideanSpace ℝ (Fin n))) \
      (Ω₁ : Set (EuclideanSpace ℝ (Fin n))))) :
    principalEigenvalue hJ Ω₂ hΩ₂b (hΩ₁ne.mono hle) <
      principalEigenvalue hJ Ω₁ (hΩ₂b.subset hle) hΩ₁ne := by
  let hΩ₁b := hΩ₂b.subset hle
  let hΩ₂ne := hΩ₁ne.mono hle
  refine lt_of_le_of_ne (principalEigenvalue_mono hJ hle hΩ₂b hΩ₁ne) fun heq ↦ ?_
  obtain ⟨w₁, hw₁_norm, hw₁_nonneg, hw₁_eig⟩ :=
    exists_nonneg_principalEigenfunction hJ Ω₁ hΩ₁b hΩ₁ne
  let w₂ := extendLp hle w₁
  have hw₂_norm : ‖w₂‖ = 1 := by rw [(extendLp hle).norm_map, hw₁_norm]
  have hw₂_nonneg : 0 ≤ᵐ[volume.restrict (Ω₂ : Set _)] w₂ := by
    filter_upwards [extendLp_ae_eq hle w₁,
      ae_restrict_mem_imp (Ω₂ := Ω₂) hw₁_nonneg] with x hx1 hx2
    rw [Pi.zero_apply, hx1]
    by_cases hx : x ∈ (Ω₁ : Set _)
    · rw [Set.indicator_of_mem hx]; exact hx2 hx
    · rw [Set.indicator_of_notMem hx]
  obtain ⟨_, b, μ, i_max, hμ_pos, happly, hmax⟩ :=
    exists_maximal_kernel_eigenbasis hJ Ω₂ hΩ₂b hΩ₂ne
  have hβ₂ := (principalEigenvalue_eq_one_sub hJ Ω₂ hΩ₂b hΩ₂ne b happly hmax).2
  have h_inner_eq : ⟪-(dispersalOpL2 hJ Ω₂ hΩ₂b w₂), w₂⟫_ℝ =
      principalEigenvalue hJ Ω₂ hΩ₂b hΩ₂ne * ‖w₂‖ ^ 2 := by
    rw [inner_neg_dispersalOpL2_extendLp hJ hle hΩ₂b w₁, hw₁_eig, inner_smul_left,
      real_inner_self_eq_norm_sq, hw₁_norm, hw₂_norm, heq, starRingEnd_apply, star_trivial]
  have hw₂_rayleigh : ⟪dispersalKernelOpL2 hJ Ω₂ hΩ₂b w₂, w₂⟫_ℝ = μ i_max * ‖w₂‖ ^ 2 := by
    rw [inner_neg_left, dispersalOpL2_def, sub_apply, ContinuousLinearMap.id_apply,
      inner_sub_left, real_inner_self_eq_norm_sq, hw₂_norm, one_pow, mul_one] at h_inner_eq
    rw [hw₂_norm, one_pow, mul_one]
    linarith [hβ₂]
  have hw₂_eig : dispersalKernelOpL2 hJ Ω₂ hΩ₂b w₂ = μ i_max • w₂ :=
    apply_eq_principalEigenvalue_of_rayleigh_eq hJ Ω₂ hΩ₂b b happly hmax hw₂_rayleigh
  let μ₂ := μ i_max
  let w_hat : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ μ₂⁻¹ * ∫ y in (Ω₂ : Set (EuclideanSpace ℝ (Fin n))), J (x - y) * w₂ y
  have : IsFiniteMeasure (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict_of_isBounded hΩ₂b
  have hw₂_int : Integrable (w₂ : EuclideanSpace ℝ (Fin n) → ℝ)
      (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin n)))) := (Lp.memLp w₂).integrable one_le_two
  obtain ⟨M, _, hMJ⟩ := hJ.exists_bound
  have hw_hat_cont : Continuous w_hat := by
    refine continuous_const.mul (continuous_of_dominated (bound := fun y ↦ M * ‖w₂ y‖)
      (fun x ↦ ((hw₂_int.norm.const_mul M).mono'
        ((hJ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable w₂))
        (Eventually.of_forall fun y ↦ by
          dsimp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg _)]
          exact mul_le_mul_of_nonneg_right (hMJ _) (abs_nonneg _))).aestronglyMeasurable)
      (fun x ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg _)]
        exact mul_le_mul_of_nonneg_right (hMJ _) (abs_nonneg _))
      (hw₂_int.norm.const_mul M)
      (Eventually.of_forall fun _ ↦
        (hJ.continuous.comp (continuous_id.sub continuous_const)).mul continuous_const))
  have hw_hat_ae : w_hat =ᵐ[volume.restrict (Ω₂ : Set _)] w₂ := by
    have hK := coeFn_dispersalKernelOpL2 hJ Ω₂ hΩ₂b w₂
    rw [hw₂_eig] at hK
    filter_upwards [hK, Lp.coeFn_smul μ₂ w₂] with x hx1 hx2
    rw [hx2, Pi.smul_apply, smul_eq_mul] at hx1
    dsimp only [w_hat]
    rw [← hx1, ← mul_assoc, inv_mul_cancel₀ hμ_pos.ne', one_mul]
  let P : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ (Ω₂ : Set _) | 0 < w_hat x}
  have hP_open : IsOpen P := Ω₂.isOpen.inter (isOpen_lt continuous_const hw_hat_cont)
  have hP_ne : P.Nonempty := by
    by_contra hP_empty
    rw [Set.not_nonempty_iff_eq_empty] at hP_empty
    have hw_zero : w₂ = 0 := Lp.ext <| by
      filter_upwards [hw_hat_ae, hw₂_nonneg, ae_restrict_mem Ω₂.isOpen.measurableSet,
        Lp.coeFn_zero ℝ 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin n))))] with
          x hx1 hx2 hxΩ hx0
      have hle0 : w_hat x ≤ 0 := by
        by_contra! hgt; have hmem : x ∈ P := ⟨hxΩ, hgt⟩; rw [hP_empty] at hmem; exact hmem
      rw [hx0, Pi.zero_apply]; exact le_antisymm (hx1 ▸ hle0) hx2
    rw [hw_zero, norm_zero] at hw₂_norm; exact zero_ne_one hw₂_norm
  obtain ⟨r, δ, hr, hδ, hJball⟩ := hJ.exists_pos_ball
  have hP_closed_in : closure P ∩ (Ω₂ : Set _) ⊆ P := by
    rintro x₀ ⟨hx₀_cl, hx₀_Ω⟩
    refine ⟨hx₀_Ω, ?_⟩
    obtain ⟨y₀, hy₀_P, hy₀_ball⟩ := Metric.mem_closure_iff.1 hx₀_cl r hr
    let U := ball x₀ r ∩ P
    have hU_open : IsOpen U := isOpen_ball.inter hP_open
    have hU_sub : U ⊆ (Ω₂ : Set _) := Set.inter_subset_right.trans fun _ h ↦ h.1
    have hpos_int_w₂ : 0 < ∫ y in U, w₂ y := by
      have hw_hat_int : IntegrableOn w_hat (Ω₂ : Set _) volume :=
        Integrable.congr hw₂_int hw_hat_ae.symm
      have hw_hat_nonneg : ∀ x, 0 ≤ w_hat x := fun x ↦
        mul_nonneg (inv_nonneg.2 hμ_pos.le)
          (integral_nonneg_of_ae (hw₂_nonneg.mono fun y hy ↦ mul_nonneg (hJ.nonneg (x - y)) hy))
      have hpos_hat : 0 < ∫ y in U, w_hat y := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hw_hat_nonneg)
          (hw_hat_int.mono_set hU_sub)]
        rw [inter_eq_right.2 fun _ hyU ↦ (hyU.2.2).ne']
        exact hU_open.measure_pos volume ⟨y₀, by rwa [mem_ball, dist_comm], hy₀_P⟩
      have h_eq_hat : ∫ y in U, w_hat y = ∫ y in U, w₂ y :=
        integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hU_sub hw_hat_ae)
      rwa [h_eq_hat] at hpos_hat
    have hJ_int_Ω₂ : IntegrableOn (fun y ↦ J (x₀ - y) * w₂ y) (Ω₂ : Set _) :=
      (hw₂_int.norm.const_mul M).mono'
        ((hJ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable w₂))
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg _)]
          exact mul_le_mul_of_nonneg_right (hMJ _) (abs_nonneg _))
    have hw₂_int_Ω₂ : IntegrableOn (w₂ : EuclideanSpace ℝ (Fin n) → ℝ) (Ω₂ : Set _) := hw₂_int
    have h_le_int : δ * ∫ y in U, w₂ y ≤ ∫ y in (Ω₂ : Set _), J (x₀ - y) * w₂ y :=
      calc δ * ∫ y in U, w₂ y = ∫ y in U, δ * w₂ y := (integral_const_mul δ _).symm
        _ ≤ ∫ y in U, J (x₀ - y) * w₂ y := setIntegral_mono_ae_restrict
            ((hw₂_int_Ω₂.mono_set hU_sub).const_mul δ) (hJ_int_Ω₂.mono_set hU_sub) (by
              filter_upwards [ae_restrict_mem hU_open.measurableSet,
                ae_restrict_of_ae_restrict_of_subset hU_sub hw₂_nonneg] with y hyU hy0
              exact mul_le_mul_of_nonneg_right (hJball (x₀ - y) (by
                rw [mem_ball_zero_iff, norm_sub_rev]; exact mem_ball.1 hyU.1)) hy0)
        _ ≤ ∫ y in (Ω₂ : Set _), J (x₀ - y) * w₂ y := setIntegral_mono_set hJ_int_Ω₂
            (hw₂_nonneg.mono fun _ hy0 ↦ mul_nonneg (hJ.nonneg _) hy0) hU_sub.eventuallySubset
    exact mul_pos (inv_pos.2 hμ_pos) ((mul_pos hδ hpos_int_w₂).trans_le h_le_int)
  have hQ_open : IsOpen ((Ω₂ : Set _) \ P) := by
    rw [show (Ω₂ : Set _) \ P = (Ω₂ : Set _) ∩ (closure P)ᶜ by
      ext x; simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff]
      exact ⟨fun ⟨hx, hnot⟩ ↦ ⟨hx, fun hcl ↦ hnot (hP_closed_in ⟨hcl, hx⟩)⟩,
        fun ⟨hx, hnot⟩ ↦ ⟨hx, fun hP ↦ hnot (subset_closure hP)⟩⟩]
    exact Ω₂.isOpen.inter isClosed_closure.isOpen_compl
  have h_all_P : (Ω₂ : Set _) ⊆ P := by
    rcases hconn.subset_or_subset hP_open hQ_open (Set.disjoint_left.2 fun _ hx hx' ↦ hx'.2 hx)
      (fun x hx ↦ by by_cases h : x ∈ P <;> [exact Or.inl h; exact Or.inr ⟨hx, h⟩]) with h1 | h2
    · exact h1
    · exfalso; obtain ⟨x, hxP⟩ := hP_ne; exact (h2 hxP.1).2 hxP
  let D : Set (EuclideanSpace ℝ (Fin n)) := (Ω₂ : Set _) \ (Ω₁ : Set _)
  have hD_sub : D ⊆ (Ω₂ : Set _) := Set.sdiff_subset
  have h_eq_diff : w_hat =ᵐ[volume.restrict D] 0 := by
    refine Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hD_sub hw_hat_ae) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hD_sub (extendLp_ae_eq hle w₁),
      ae_restrict_mem (Ω₂.isOpen.measurableSet.diff Ω₁.isOpen.measurableSet)] with x hx1 hx2
    rw [Pi.zero_apply, hx1, Set.indicator_of_notMem hx2.2]
  have h_empty_ae : (volume.restrict D) D = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) h_eq_diff
    simp only [Pi.zero_apply]; exact (h_all_P hx.1).2.ne'
  rw [Measure.restrict_apply_self] at h_empty_ae
  exact hvol.ne' h_empty_ae

end SpectralTheory

end Papers.arxiv_2601_06681
