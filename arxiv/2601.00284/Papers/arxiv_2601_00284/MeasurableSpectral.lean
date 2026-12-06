module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neda Mohammadi, Soham Sarkar, Piotr
   Kokoszka, "Deep learning estimation of the spectral density of functional time series on
   large domains", arXiv:2601.00284 (v1), https://arxiv.org/abs/2601.00284. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00284.FrequencyFPC
public import PaperLib.MeasureTheory.Measure.Atomless

import PaperLib.MeasureTheory.Constructions.MeasurableSelection
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lusin

/-!
# Measurable and Hermitian Dynamic FPC Spectral Decompositions

This module formalizes the infinite-dimensionality of $L^2(\mathcal{Q})$, the existence of
measurable and Hermitian spectral decompositions (Eq. (2.4) and Eq. (C.1)), and the Remark 3.1
real-valuedness identities for eigenfunction filter coefficients and dynamic FPC scores from
Sections 2 and 3 of Neda Mohammadi, Soham Sarkar, and Piotr Kokoszka, *"Deep learning estimation
of the spectral density of functional time series on large domains"* (`arXiv:2601.00284v1`).

## Main declarations

* `separableSpace_L2Q`, `isAtomless_volume_euclideanDomain`, `isAtomless_qMeasure`,
  `infiniteDimensional_L2Q_of_measure_pos`: separability, atomlessness, and
  infinite-dimensionality of $L^2(\mathcal{Q})$ for positive-measure domains in $\mathbb{R}^d$
  ($d \ge 1$).
* `exists_spectralDecomposition`, `exists_hermitian_spectralDecomposition`: existence of
  measurable and Hermitian measurable spectral decompositions via Lusin's theorem and
  Kuratowski–Ryll-Nardzewski measurable selection (Eq. (2.4) and Eq. (C.1)).
* `star_freqEigenCoeffs_of_hermitian_ae`, `star_freqEigenCoeffs_of_hermitian`,
  `star_partialFPCScore_of_real`, `star_fpcScore_of_real`, `ae_star_score_eq_of_real`: Remark 1
  real-valuedness identities for filter coefficients and dynamic FPC scores.

## Source correspondence

* `spectral_NN.tex` (lines 354–380, 616–628, 1268–1273): Eq. (2.4), Eq. (C.1), Remark 3.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_00284

open MeasureTheory Complex Filter
open scoped InnerProductSpace ENNReal NNReal Topology BigOperators

/-! ### Section 1: Separability and Infinite-Dimensionality of $L^2(\mathcal{Q})$ -/

section L2QSpaceProperties

private theorem isSeparable_qMeasure {d : ℕ} (Q : Set (EuclideanDomain d)) :
    IsSeparable (qMeasure Q) := by rw [qMeasure_def]; infer_instance

/-- Separability of $L^2(\mathcal{Q})$ for any spatial subset $\mathcal{Q} \subseteq
\mathbb{R}^d$. -/
theorem separableSpace_L2Q {d : ℕ} (Q : Set (EuclideanDomain d)) :
    TopologicalSpace.SeparableSpace (L2Q Q) := by
  have : IsSeparable (qMeasure Q) := isSeparable_qMeasure Q
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  infer_instance

private theorem polishSpace_L2Q {d : ℕ} (Q : Set (EuclideanDomain d)) :
    PolishSpace (L2Q Q) := by
  have : TopologicalSpace.SeparableSpace (L2Q Q) := separableSpace_L2Q Q; infer_instance

private theorem nullSingletonClass_volume_euclideanDomain {d : ℕ} (hd : 0 < d) :
    NullSingletonClass (volume : Measure (EuclideanDomain d)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hpi : NullSingletonClass (volume : Measure (Fin d → ℝ)) :=
    Measure.pi_nullSingletonClass ⟨0, hd⟩
  refine ⟨fun x ↦ ?_⟩
  have hmp := PiLp.volume_preserving_ofLp (Fin d)
  have hpre : (WithLp.ofLp ⁻¹' {WithLp.ofLp x} : Set (EuclideanDomain d)) = {x} := by
    ext y; simp [WithLp.ext_iff]
  rw [← hpre, hmp.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
  exact measure_singleton _

/-- Lebesgue measure on $\mathbb{R}^d$ ($d \ge 1$) is atomless. -/
theorem isAtomless_volume_euclideanDomain {d : ℕ} (hd : 0 < d) :
    IsAtomless (volume : Measure (EuclideanDomain d)) := by
  have : NullSingletonClass (volume : Measure (EuclideanDomain d)) :=
    nullSingletonClass_volume_euclideanDomain hd
  exact isAtomless_iff_nullSingletonClass.mpr inferInstance

/-- Restricted Lebesgue measure `qMeasure Q` on any measurable $\mathcal{Q} \subseteq
\mathbb{R}^d$ ($d \ge 1$) is atomless. -/
theorem isAtomless_qMeasure {d : ℕ} (hd : 0 < d) {Q : Set (EuclideanDomain d)}
    (hQ_meas : MeasurableSet Q) : IsAtomless (qMeasure Q) := by
  have : IsAtomless (volume : Measure (EuclideanDomain d)) :=
    isAtomless_volume_euclideanDomain hd
  rw [qMeasure_def]; exact IsAtomless.restrict hQ_meas

/-- Infinite-dimensionality of $L^2(\mathcal{Q})$ over $\mathbb{C}$ for any measurable subset
$\mathcal{Q} \subseteq \mathbb{R}^d$ ($d \ge 1$) of positive finite Lebesgue measure. -/
theorem infiniteDimensional_L2Q_of_measure_pos {d : ℕ} (hd : 0 < d)
    {Q : Set (EuclideanDomain d)} (hQ_meas : MeasurableSet Q)
    (hQ_pos : 0 < qMeasure Q Set.univ) (hQ_fin : qMeasure Q Set.univ < ∞) :
    ¬ FiniteDimensional ℂ (L2Q Q) := by
  intro hfd
  have : IsAtomless (qMeasure Q) := isAtomless_qMeasure hd hQ_meas
  set N : ℕ := Module.finrank ℂ (L2Q Q) + 1
  let t : Fin N → ℝ≥0∞ := fun _ ↦ qMeasure Q Set.univ / (N : ℝ≥0∞)
  have hsum : ∑ i : Fin N, t i = qMeasure Q Set.univ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
      (ENNReal.natCast_ne_top N)
  obtain ⟨B, hB_meas, hB_disj, -, hB_eq⟩ := IsAtomless.exists_disjoint_biUnion_eq_of_sum_eq
    (μ := qMeasure Q) MeasurableSet.univ hQ_fin Finset.univ_nonempty hsum
  have hB_pos (i : Fin N) : 0 < qMeasure Q (B i) := by
    rw [hB_eq i (Finset.mem_univ i)]
    exact ENNReal.div_pos hQ_pos.ne' (ENNReal.natCast_ne_top N)
  have hB_fin (i : Fin N) : qMeasure Q (B i) ≠ ∞ := by
    rw [hB_eq i (Finset.mem_univ i)]
    exact ENNReal.div_ne_top hQ_fin.ne (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  let f : Fin N → L2Q Q := fun i ↦
    indicatorConstLp (2 : ℝ≥0∞) (hB_meas i (Finset.mem_univ i)) (hB_fin i) (1 : ℂ)
  have hne (i : Fin N) : f i ≠ 0 := by
    intro h0
    have hinner : ⟪f i, f i⟫_ℂ = ((qMeasure Q).real (B i) : ℂ) := by
      simp only [f]
      rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one (hμs := hB_fin i) (hμt := hB_fin i)]
      simp [Measure.real]
    rw [h0, inner_zero_left] at hinner
    have hr : (qMeasure Q).real (B i) = 0 := by exact_mod_cast hinner.symm
    have hpos_real : 0 < (qMeasure Q).real (B i) :=
      ENNReal.toReal_pos (hB_pos i).ne' (hB_fin i)
    linarith
  have horth : Pairwise fun i j : Fin N ↦ ⟪f i, f j⟫_ℂ = 0 := by
    intro i j hij; simp only [f]
    rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one (hμs := hB_fin i) (hμt := hB_fin j)]
    have hinter : B i ∩ B j = ∅ := (hB_disj (Finset.mem_univ i) (Finset.mem_univ j) hij).inter_eq
    simp [hinter]
  have hlin : LinearIndependent ℂ f := linearIndependent_of_ne_zero_of_inner_eq_zero hne horth
  have hcard : N ≤ Module.finrank ℂ (L2Q Q) := by
    simpa [Fintype.card_fin] using hlin.fintype_card_le_finrank
  omega

end L2QSpaceProperties

/-! ### Section 2: General Measurable and Hermitian `SpectralDecomposition` -/

section MeasurableSpectralDecomposition

variable {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private noncomputable def opEigval (P : L2QProcess Q Ω μ) (m : ℕ) (θ : ℝ) : ℝ :=
  ((spectralDensityOp P θ).singularValue m : ℝ)

private theorem opEigval_nonneg (P : L2QProcess Q Ω μ) (m : ℕ) (θ : ℝ) :
    0 ≤ opEigval P m θ := NNReal.coe_nonneg _

private theorem opEigval_antitone (P : L2QProcess Q Ω μ) (θ : ℝ) :
    Antitone (fun m ↦ opEigval P m θ) :=
  fun _ _ hmn ↦ NNReal.coe_le_coe.mpr ((spectralDensityOp P θ).antitone_singularValue hmn)

private theorem continuous_opEigval {P : L2QProcess Q Ω μ} (hP : SummableAutocovKernel P)
    (m : ℕ) : Continuous (opEigval P m) :=
  NNReal.continuous_coe.comp
    ((ContinuousLinearMap.continuous_singularValue m).comp (continuous_spectralDensityOp hP))

private theorem spectralDensityOp_neg_star {P : L2QProcess Q Ω μ}
    (hP : SummableAutocovKernel P) (hreal : IsRealValuedProcess P)
    (hmean : star P.mean = P.mean) (θ : ℝ) (v : L2Q Q) :
    spectralDensityOp P (-θ) (star v) = star (spectralDensityOp P θ v) := by
  refine ext_inner_left ℂ fun f ↦ ?_
  calc ⟪f, spectralDensityOp P (-θ) (star v)⟫_ℂ
      = ⟪tensorKernel f (star v), star (spectralDensityKernel P θ)⟫_ℂ := by
        rw [spectralDensityOp_def, inner_kernelCLM, spectralDensityKernel_neg hP hreal hmean θ]
    _ = ⟪spectralDensityKernel P θ, tensorKernel (star f) v⟫_ℂ := by
        simpa only [star_tensorKernel, star_star] using
          inner_star_star (star (tensorKernel f (star v))) (spectralDensityKernel P θ)
    _ = (starRingEnd ℂ) ⟪star f, spectralDensityOp P θ v⟫_ℂ := by
        rw [← inner_conj_symm (spectralDensityKernel P θ), ← inner_kernelCLM,
          ← spectralDensityOp_def]
    _ = ⟪f, star (spectralDensityOp P θ v)⟫_ℂ := by
        rw [inner_conj_symm]
        simpa only [star_star] using (inner_star_star (star f) (spectralDensityOp P θ v)).symm

private theorem opEigval_neg {P : L2QProcess Q Ω μ} (hP : SummableAutocovKernel P)
    (hreal : IsRealValuedProcess P) (hmean : star P.mean = P.mean) (m : ℕ) (θ : ℝ) :
    opEigval P m (-θ) = opEigval P m θ := by
  have hTc := isCompactOperator_kernelCLM (spectralDensityKernel P θ)
  have hsa := isSelfAdjointKernel_spectralDensityKernel hP θ
  obtain ⟨s, b0, nu, hb_coe, hev⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
    hTc (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa)
  have hTb (i : s) : spectralDensityOp P θ (b0 i) = nu i • b0 i :=
    hb_coe ▸ Module.End.mem_eigenspace_iff.mp (hev i).1
  have hconj_nu (i : s) : star (nu i) = nu i := by
    have hl2 : l2Inner (spectralDensityOp P θ (b0 i)) (b0 i) = nu i := by
      rw [hTb i, l2Inner_smul_left, l2Inner_self, b0.orthonormal.1 i]; simp
    rw [← hl2, Complex.star_def, Complex.conj_eq_iff_im]
    exact hsa.l2Inner_self_im_eq_zero _
  have hTstar (i : s) : spectralDensityOp P (-θ) (star (b0 i)) = nu i • star (b0 i) := by
    rw [spectralDensityOp_neg_star hP hreal hmean θ, hTb i, star_smul, hconj_nu i]
  let bstar := hilbertBasisStar b0
  have h1 : Pairwise fun i j : s ↦
      ⟪spectralDensityOp P θ (b0 i), spectralDensityOp P θ (b0 j)⟫_ℂ = 0 := fun i j hij ↦ by
    dsimp only; rw [hTb i, hTb j, inner_smul_left, inner_smul_right, b0.orthonormal.2 hij]; simp
  have h2 : Pairwise fun i j : s ↦
      ⟪spectralDensityOp P (-θ) (bstar i), spectralDensityOp P (-θ) (bstar j)⟫_ℂ = 0 :=
    fun i j hij ↦ by
    dsimp only [bstar]
    rw [hilbertBasisStar_apply, hilbertBasisStar_apply, hTstar i, hTstar j,
      inner_smul_left, inner_smul_right, inner_star_star, b0.orthonormal.2 hij.symm]; simp
  have hn (i : s) : ‖spectralDensityOp P (-θ) (bstar i)‖ = ‖spectralDensityOp P θ (b0 i)‖ := by
    dsimp only [bstar]
    rw [hilbertBasisStar_apply, hTstar i, hTb i, norm_smul, norm_smul, norm_star,
      b0.orthonormal.1 i]
  rw [opEigval, opEigval, bstar.singularValue_eq_decreasingRearrangement h2 m,
    b0.singularValue_eq_decreasingRearrangement h1 m]
  simp only [hn]

private theorem exists_orthonormal_seq_of_not_finiteDimensional
    (hdim : ¬ FiniteDimensional ℂ (L2Q Q)) : ∃ e : ℕ → L2Q Q, Orthonormal ℂ e := by
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ (L2Q Q)
  have hs_inf : Infinite s := by
    by_contra hs_fin; rw [not_infinite_iff_finite] at hs_fin
    let W := Submodule.span ℂ (Set.range b)
    have hW_fd : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
    rw [← (Submodule.isClosed_of_finiteDimensional (s := W)).submodule_topologicalClosure_eq,
      b.dense_span] at hW_fd
    exact hdim (Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := L2Q Q)))
  exact ⟨b ∘ Infinite.natEmbedding s, b.orthonormal.comp _ (Infinite.natEmbedding s).injective⟩

private noncomputable def maxOutsideStep' {α : Type*} [Infinite α] {r : α → ℝ}
    (hr₀ : ∀ a, 0 ≤ r a) (hr : Tendsto r cofinite (nhds 0)) (S : Finset α) :
    {x : α // x ∉ S ∧ ∀ a ∉ S, r a ≤ r x} := by
  classical
  have hex : ∃ x : α, x ∉ S ∧ ∀ a ∉ S, r a ≤ r x := by
    by_cases hpos : ∃ i : α, i ∉ S ∧ 0 < r i
    · obtain ⟨i₁, hi₁S, hi₁⟩ := hpos
      have hfin : {a : α | r i₁ ≤ r a}.Finite := by
        simpa only [eventually_cofinite, not_lt] using hr.eventually_lt_const hi₁
      let T : Finset α := hfin.toFinset.filter (· ∉ S)
      have hne : T.Nonempty :=
        ⟨i₁, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr (Set.mem_ofPred.mpr le_rfl), hi₁S⟩⟩
      obtain ⟨x, hxT, hmax⟩ := Finset.exists_max_image T r hne
      refine ⟨x, (Finset.mem_filter.mp hxT).2, fun a haS ↦ ?_⟩
      by_cases hle : r i₁ ≤ r a
      · exact hmax a (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr (Set.mem_ofPred.mpr hle), haS⟩)
      · exact (lt_of_not_ge hle).le.trans (hmax i₁ (Finset.mem_filter.mpr
          ⟨hfin.mem_toFinset.mpr (Set.mem_ofPred.mpr le_rfl), hi₁S⟩))
    · obtain ⟨x, hxS⟩ := Infinite.exists_notMem_finset S
      exact ⟨x, hxS, fun a haS ↦ (le_of_not_gt fun ha ↦ hpos ⟨a, haS, ha⟩).trans (hr₀ x)⟩
  exact ⟨hex.choose, hex.choose_spec⟩

private theorem exists_injective_antitone_of_tendsto_cofinite {α : Type*} [Infinite α]
    {r : α → ℝ} (hr₀ : ∀ a, 0 ≤ r a) (hr : Tendsto r cofinite (nhds 0)) :
    ∃ idx : ℕ → α, Function.Injective idx ∧ {a : α | 0 < r a} ⊆ Set.range idx ∧
      Antitone (r ∘ idx) := by
  classical
  let idx : ℕ → α := fun m ↦ Nat.strongRecOn m fun k ih ↦
    (maxOutsideStep' hr₀ hr (Finset.univ.image fun j : Fin k ↦ ih j.1 j.2)).1
  let S : ℕ → Finset α := fun k ↦ Finset.univ.image fun j : Fin k ↦ idx j.1
  have h_eq (k : ℕ) : idx k = (maxOutsideStep' hr₀ hr (S k)).1 := by
    conv_lhs => unfold idx; rw [Nat.strongRecOn]
    rw [WellFounded.fix_eq]; rfl
  have h_not (k : ℕ) : idx k ∉ S k := h_eq k ▸ (maxOutsideStep' hr₀ hr (S k)).2.1
  have h_max (k : ℕ) {a : α} (ha : a ∉ S k) : r a ≤ r (idx k) :=
    h_eq k ▸ (maxOutsideStep' hr₀ hr (S k)).2.2 a ha
  have hinj : Function.Injective idx := fun m₁ m₂ heq ↦ by
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact (h_not m₂ (heq ▸ Finset.mem_image.mpr ⟨⟨m₁, hlt⟩, Finset.mem_univ _, rfl⟩)).elim
    · rfl
    · exact (h_not m₁ (heq.symm ▸ Finset.mem_image.mpr ⟨⟨m₂, hgt⟩, Finset.mem_univ _, rfl⟩)).elim
  have hanti : Antitone (r ∘ idx) := antitone_nat_of_succ_le fun k ↦
    h_max k fun hm ↦ by
      obtain ⟨⟨j, hj⟩, -, hji⟩ := Finset.mem_image.mp hm; have := hinj hji; omega
  refine ⟨idx, hinj, fun a (ha : 0 < r a) ↦ ?_, hanti⟩
  by_contra hnr
  refine ha.not_ge (ge_of_tendsto (hr.comp (Nat.cofinite_eq_atTop ▸ hinj.tendsto_cofinite))
    (Eventually.of_forall fun k ↦ h_max k fun hm ↦ ?_))
  obtain ⟨j, -, hji⟩ := Finset.mem_image.mp hm; exact hnr ⟨j.1, hji⟩

private theorem op_eigfun_of_hasSum' {T : L2Q Q →L[ℂ] L2Q Q} {lam : ℕ → ℝ} {phi : ℕ → L2Q Q}
    (horth : Orthonormal ℂ phi)
    (hsum : HasSum (fun m ↦ (lam m : ℂ) • kernelCLM (tensorKernel (phi m) (phi m))) T)
    (m : ℕ) : T (phi m) = (lam m : ℂ) • phi m := by
  refine (hsum.mapL (ContinuousLinearMap.apply ℂ (L2Q Q) (phi m))).unique
    ((hasSum_ite_eq m ((lam m : ℂ) • phi m)).congr_fun fun k ↦ ?_)
  simp only [ContinuousLinearMap.apply_apply, smul_apply, kernelCLM_tensorKernel]
  by_cases hkm : k = m
  · subst hkm; simp [l2Inner_self, horth.1 k]
  · simp [hkm, l2Inner_def, horth.2 hkm]

private theorem eigval_eq_singularValue_of_hasSum' {T : L2Q Q →L[ℂ] L2Q Q} {lam : ℕ → ℝ}
    {phi : ℕ → L2Q Q} (hnn : ∀ m, 0 ≤ lam m) (hanti : Antitone lam) (horth : Orthonormal ℂ phi)
    (hsum : HasSum (fun m ↦ (lam m : ℂ) • kernelCLM (tensorKernel (phi m) (phi m))) T)
    (m : ℕ) : lam m = (T.singularValue m : ℝ) := by
  classical
  refine le_antisymm ?_ ?_
  · let v : Fin (m + 1) → L2Q Q := fun i ↦ phi i.1
    have hv : Orthonormal ℂ v := horth.comp _ Fin.val_injective
    refine T.le_singularValue_of_linearIndependent hv.linearIndependent fun x hx ↦ ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.mp hx
    have hx_orth : Pairwise fun i j : Fin (m + 1) ↦ ⟪c i • v i, c j • v j⟫_ℂ = 0 :=
      fun i j hij ↦ by simp [inner_smul_left, inner_smul_right, hv.2 hij]
    have hTx : T (∑ i, c i • v i) = ∑ i, (c i * (lam i.1 : ℂ)) • v i := by
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, op_eigfun_of_hasSum' horth hsum i.1, smul_smul]
    have hT_orth : Pairwise fun i j : Fin (m + 1) ↦
        ⟪(c i * (lam i.1 : ℂ)) • v i, (c j * (lam j.1 : ℂ)) • v j⟫_ℂ = 0 :=
      fun i j hij ↦ by simp [inner_smul_left, inner_smul_right, hv.2 hij]
    have hsq : (lam m * ‖∑ i, c i • v i‖) ^ 2 ≤ ‖T (∑ i, c i • v i)‖ ^ 2 := by
      rw [mul_pow, hTx,
        TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (hx_orth.set_pairwise _),
        TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (hT_orth.set_pairwise _),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_smul, norm_smul, hv.1 i, mul_one, mul_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hnn i.1), mul_pow, mul_comm (‖c i‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hnn m) (hanti (Nat.le_of_lt_succ i.2)) 2) (sq_nonneg _)
    exact (pow_le_pow_iff_left₀ (mul_nonneg (hnn m) (norm_nonneg _))
      (norm_nonneg _) two_ne_zero).mp hsq
  · let R : L2Q Q →L[ℂ] L2Q Q := ∑ k ∈ Finset.range m,
      (lam k : ℂ) • kernelCLM (tensorKernel (phi k) (phi k))
    have hR_rank : R.rank ≤ m := by
      have hrange : LinearMap.range (R : L2Q Q →ₗ[ℂ] L2Q Q) ≤
          Submodule.span ℂ (((Finset.range m).image phi : Finset (L2Q Q)) : Set (L2Q Q)) := by
        rintro _ ⟨g, rfl⟩; change R g ∈ _
        simp only [R, sum_apply, smul_apply, kernelCLM_tensorKernel, smul_smul]
        exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
          (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk)))
      exact (Submodule.rank_mono hrange).trans ((rank_span_finset_le _).trans
        (Nat.cast_le.mpr (Finset.card_image_le.trans (by simp))))
    have hnorm_sub : ‖T - R‖ ≤ lam m := by
      refine ContinuousLinearMap.opNorm_le_bound _ (hnn m) fun g ↦ ?_
      have hg_sum : HasSum (fun j : ℕ ↦ ((lam (j + m) : ℂ) *
            l2Inner g (phi (j + m))) • phi (j + m)) ((T - R) g) :=
        (((hasSum_nat_add_iff' m).mpr hsum).mapL
          (ContinuousLinearMap.apply ℂ (L2Q Q) g)).congr_fun fun j ↦ by
            rw [ContinuousLinearMap.apply_apply, smul_apply, kernelCLM_tensorKernel, mul_smul]
      have hg_orth : Pairwise fun i j : ℕ ↦
          ⟪((lam (i + m) : ℂ) * l2Inner g (phi (i + m))) • phi (i + m),
           ((lam (j + m) : ℂ) * l2Inner g (phi (j + m))) • phi (j + m)⟫_ℂ = 0 :=
        fun i j hij ↦ by
          simp [inner_smul_left, inner_smul_right, horth.2 (fun h ↦ hij (Nat.add_right_cancel h))]
      have hg_pyth := TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero hg_orth hg_sum
      have hsq : ‖(T - R) g‖ ^ 2 ≤ (lam m * ‖g‖) ^ 2 := by
        refine le_of_tendsto hg_pyth.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
        rw [mul_pow]
        calc ∑ j ∈ Finset.range N, ‖((lam (j + m) : ℂ) *
                l2Inner g (phi (j + m))) • phi (j + m)‖ ^ 2
            ≤ ∑ j ∈ Finset.range N, (lam m) ^ 2 * ‖⟪phi (j + m), g⟫_ℂ‖ ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ by
                rw [norm_smul, horth.1 (j + m), mul_one, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (hnn (j + m)), mul_pow, l2Inner_def]
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hnn (j + m))
                  (hanti (Nat.le_add_left m j)) 2) (sq_nonneg _)
          _ = (lam m) ^ 2 * ∑ j ∈ (Finset.range N).map ⟨(· + m), add_left_injective m⟩,
                ‖⟪phi j, g⟫_ℂ‖ ^ 2 := by rw [Finset.sum_map, Finset.mul_sum]; rfl
          _ ≤ (lam m) ^ 2 * ‖g‖ ^ 2 := by gcongr; exact horth.sum_inner_products_le _
      exact (pow_le_pow_iff_left₀ (norm_nonneg _)
        (mul_nonneg (hnn m) (norm_nonneg _)) two_ne_zero).mp hsq
    exact (NNReal.coe_le_coe.mpr (T.singularValue_le_nnnorm_sub hR_rank)).trans hnorm_sub

private theorem exists_pointwise_eigfun_opEigval {P : L2QProcess Q Ω μ}
    (hdim : ¬ FiniteDimensional ℂ (L2Q Q)) (hP : SummableAutocovKernel P) (θ : ℝ) :
    ∃ ψ : ℕ → L2Q Q, Orthonormal ℂ ψ ∧
      (∀ m, spectralDensityOp P θ (ψ m) = (opEigval P m θ : ℂ) • ψ m) ∧
      HasSum (fun m ↦ (opEigval P m θ : ℂ) • tensorKernel (ψ m) (ψ m))
        (spectralDensityKernel P θ) ∧
      HasSum (fun m ↦ (opEigval P m θ : ℂ) • kernelCLM (tensorKernel (ψ m) (ψ m)))
        (spectralDensityOp P θ) ∧
      HasSum (fun m ↦ opEigval P m θ ^ 2) (‖spectralDensityKernel P θ‖ ^ 2) := by
  obtain ⟨lam, ψ, hnn, hanti, horth, hsumK, hsumOp⟩ :=
    exists_pointwise_spectralDecomposition hdim hP θ
  have heq (m : ℕ) : lam m = opEigval P m θ :=
    eigval_eq_singularValue_of_hasSum' hnn hanti horth hsumOp m
  simp_rw [heq] at hsumK hsumOp
  have hpw : Pairwise fun m n : ℕ ↦
      ⟪(opEigval P m θ : ℂ) • tensorKernel (ψ m) (ψ m),
        (opEigval P n θ : ℂ) • tensorKernel (ψ n) (ψ n)⟫_ℂ = 0 := fun m n hmn ↦ by
    dsimp only; rw [inner_smul_left, inner_smul_right, inner_tensorKernel, horth.2 hmn]
    simp
  refine ⟨ψ, horth, fun m ↦ op_eigfun_of_hasSum' horth hsumOp m, hsumK, hsumOp,
    (TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero hpw hsumK).congr_fun fun m ↦ ?_⟩
  rw [norm_smul, norm_tensorKernel, horth.1 m, mul_one, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (opEigval_nonneg P m θ)]

private theorem hasSum_kernel_of_orthonormal_eigfun {P : L2QProcess Q Ω μ}
    (hdim : ¬ FiniteDimensional ℂ (L2Q Q)) (hP : SummableAutocovKernel P) (θ : ℝ)
    {φ : ℕ → L2Q Q} (horth : Orthonormal ℂ φ)
    (heig : ∀ m, 0 < opEigval P m θ →
      spectralDensityOp P θ (φ m) = (opEigval P m θ : ℂ) • φ m) :
    HasSum (fun m ↦ (opEigval P m θ : ℂ) • tensorKernel (φ m) (φ m))
      (spectralDensityKernel P θ) := by
  obtain ⟨-, -, -, -, -, hsq⟩ := exists_pointwise_eigfun_opEigval hdim hP θ
  set K := spectralDensityKernel P θ
  let u : ℕ → L2QQ Q := fun m ↦ (opEigval P m θ : ℂ) • tensorKernel (φ m) (φ m)
  have hu_orth : Pairwise fun m n : ℕ ↦ ⟪u m, u n⟫_ℂ = 0 := fun m n hmn ↦ by
    dsimp only [u]; rw [inner_smul_left, inner_smul_right, inner_tensorKernel, horth.2 hmn]
    simp
  have hu_norm_sq (m : ℕ) : ‖u m‖ ^ 2 = opEigval P m θ ^ 2 := by
    dsimp only [u]
    rw [norm_smul, norm_tensorKernel, horth.1 m, mul_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (opEigval_nonneg P m θ)]
  have hu_inner_K (m : ℕ) : ⟪u m, K⟫_ℂ = ((opEigval P m θ ^ 2 : ℝ) : ℂ) := by
    dsimp only [u]
    rcases eq_or_lt_of_le (opEigval_nonneg P m θ) with hm0 | hmpos
    · rw [← hm0]; simp
    · rw [inner_smul_left, Complex.conj_ofReal, ← inner_kernelCLM, ← spectralDensityOp_def,
        heig m hmpos, inner_smul_right, inner_self_eq_norm_sq_to_K, horth.1 m]
      push_cast; ring
  have hdiff_sq (s : Finset ℕ) :
      ‖K - ∑ m ∈ s, u m‖ ^ 2 = ‖K‖ ^ 2 - ∑ m ∈ s, opEigval P m θ ^ 2 := by
    have hsum_norm_sq : ‖∑ m ∈ s, u m‖ ^ 2 = ∑ m ∈ s, opEigval P m θ ^ 2 := by
      rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (hu_orth.set_pairwise _)]
      exact Finset.sum_congr rfl fun m _ ↦ hu_norm_sq m
    have hsum_inner : (⟪K, ∑ m ∈ s, u m⟫_ℂ).re = ∑ m ∈ s, opEigval P m θ ^ 2 := by
      rw [inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← inner_conj_symm K (u m), hu_inner_K m, Complex.conj_ofReal, Complex.ofReal_re]
    have hns := norm_sub_sq (𝕜 := ℂ) K (∑ m ∈ s, u m)
    simp only [RCLike.re_to_complex, hsum_norm_sq, hsum_inner] at hns; linarith
  have hlim_sq : Tendsto (fun s : Finset ℕ ↦ ‖K - ∑ m ∈ s, u m‖ ^ 2) atTop (nhds 0) := by
    simp_rw [hdiff_sq]; rw [← sub_self (‖K‖ ^ 2)]; exact tendsto_const_nhds.sub hsq
  have hlim_norm : Tendsto (fun s : Finset ℕ ↦ ‖K - ∑ m ∈ s, u m‖) atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hlim_sq
    rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun s ↦ Real.sqrt_sq (norm_nonneg _)
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  exact hlim_norm.congr fun s ↦ by rw [norm_sub_rev]

private theorem exists_unit_eigenvector_orthogonal {P : L2QProcess Q Ω μ}
    (hdim : ¬ FiniteDimensional ℂ (L2Q Q)) (hP : SummableAutocovKernel P) (θ : ℝ)
    {m : ℕ} (hm : 0 < opEigval P m θ) (φ : Fin m → L2Q Q)
    (heig : ∀ j : Fin m, spectralDensityOp P θ (φ j) = (opEigval P j.1 θ : ℂ) • φ j) :
    ∃ v : L2Q Q, ‖v‖ = 1 ∧ spectralDensityOp P θ v = (opEigval P m θ : ℂ) • v ∧
      ∀ j : Fin m, ⟪φ j, v⟫_ℂ = 0 := by
  classical
  obtain ⟨ψ, hψ_orth, hψ_eig, -, hψ_sumOp, hsq⟩ := exists_pointwise_eigfun_opEigval hdim hP θ
  have hlam_lim : Tendsto (fun k : ℕ ↦ opEigval P k θ) atTop (nhds 0) := by
    have hsq_lim : Tendsto (fun k : ℕ ↦ opEigval P k θ ^ 2) atTop (nhds 0) := by
      simpa only [← Nat.cofinite_eq_atTop] using hsq.summable.tendsto_cofinite_zero
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (opEigval_nonneg P k θ)
  have hJ_fin : {k : ℕ | opEigval P m θ ≤ opEigval P k θ}.Finite := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlam_lim.eventually_lt_const hm)
    exact (Finset.finite_toSet (Finset.range N)).subset fun k hk ↦ Finset.mem_range.mpr
      (by by_contra hle; exact (hN k (not_lt.mp hle)).not_ge hk)
  let J : Finset ℕ := hJ_fin.toFinset
  let J_gt : Finset ℕ := J.filter (fun k ↦ opEigval P m θ < opEigval P k θ)
  let J_eq : Finset ℕ := J.filter (fun k ↦ ¬ opEigval P m θ < opEigval P k θ)
  let I_gt : Finset (Fin m) := Finset.univ.filter (fun j ↦ opEigval P m θ < opEigval P j.1 θ)
  let I_eq : Finset (Fin m) := Finset.univ.filter (fun j ↦ ¬ opEigval P m θ < opEigval P j.1 θ)
  have hJ_gt_eq : J_gt = I_gt.map ⟨Fin.val, Fin.val_injective⟩ := by
    ext k; simp only [J_gt, I_gt, Finset.mem_filter, Finset.mem_map, Finset.mem_univ,
      true_and, Function.Embedding.coeFn_mk, J, Set.Finite.mem_toFinset, Set.mem_ofPred]
    constructor
    · rintro ⟨_, hk⟩
      have hkm : k < m := by
        by_contra hle; push Not at hle; exact (opEigval_antitone P θ hle).not_gt hk
      exact ⟨⟨k, hkm⟩, hk, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨hj.le, hj⟩
  have hJ_gt_card : J_gt.card = I_gt.card := by rw [hJ_gt_eq, Finset.card_map]
  have hm_union : m + 1 ≤ J.card := by
    rw [← Finset.card_range (m + 1)]
    refine Finset.card_le_card fun k hk ↦ ?_
    simp only [J, Set.Finite.mem_toFinset, Set.mem_ofPred, Finset.mem_range] at hk ⊢
    exact opEigval_antitone P θ (Nat.le_of_lt_succ hk)
  have hJ_split : J_gt.card + J_eq.card = J.card :=
    Finset.card_filter_add_card_filter_not (s := J)
      (p := fun k ↦ opEigval P m θ < opEigval P k θ)
  have hI_split : I_gt.card + I_eq.card = m := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun j : Fin m ↦ opEigval P m θ < opEigval P j.1 θ)
  have hI_lt_J : I_eq.card < J_eq.card := by omega
  let V_eq : Submodule ℂ (L2Q Q) := Submodule.span ℂ ((J_eq.image ψ : Finset (L2Q Q)) : Set _)
  let W_eq : Submodule ℂ (L2Q Q) := Submodule.span ℂ ((I_eq.image φ : Finset (L2Q Q)) : Set _)
  have hV_fin : FiniteDimensional ℂ V_eq :=
    FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet _)
  have hT_symm : (spectralDensityOp P θ : L2Q Q →ₗ[ℂ] L2Q Q).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjointKernel_spectralDensityKernel hP θ)
  have hJ_eq_iff (k : ℕ) : k ∈ J_eq ↔ opEigval P k θ = opEigval P m θ := by
    simp only [J_eq, J, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred, not_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩
  have hI_eq_iff (j : Fin m) : j ∈ I_eq ↔ opEigval P j.1 θ = opEigval P m θ := by
    simp only [I_eq, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact ⟨fun h ↦ le_antisymm h (opEigval_antitone P θ j.2.le), fun h ↦ h.le⟩
  have hWV : W_eq ≤ V_eq := by
    rw [Submodule.span_le]; intro _ hx
    simp only [Finset.mem_coe, Finset.mem_image] at hx
    rcases hx with ⟨j, hj, rfl⟩
    have hTj : spectralDensityOp P θ (φ j) = (opEigval P m θ : ℂ) • φ j := by
      rw [heig j, (hI_eq_iff j).mp hj]
    have hsum_j : HasSum (fun k ↦ ((opEigval P k θ : ℂ) * l2Inner (φ j) (ψ k)) • ψ k)
        ((opEigval P m θ : ℂ) • φ j) := by
      rw [← hTj]
      refine (hψ_sumOp.mapL (ContinuousLinearMap.apply ℂ (L2Q Q) (φ j))).congr_fun fun k ↦ ?_
      simp only [ContinuousLinearMap.apply_apply, smul_apply, kernelCLM_tensorKernel, mul_smul]
    have hzero_out : ∀ k ∉ J_eq,
        ((opEigval P k θ : ℂ) * l2Inner (φ j) (ψ k)) • ψ k = 0 := fun k hk ↦ by
      have hk_ne : (opEigval P k θ : ℂ) ≠ (opEigval P m θ : ℂ) := by
        exact_mod_cast fun hkm ↦ hk ((hJ_eq_iff k).mpr hkm)
      have hcomm : (opEigval P k θ : ℂ) * ⟪ψ k, φ j⟫_ℂ = (opEigval P m θ : ℂ) * ⟪ψ k, φ j⟫_ℂ := by
        calc (opEigval P k θ : ℂ) * ⟪ψ k, φ j⟫_ℂ
            = ⟪(opEigval P k θ : ℂ) • ψ k, φ j⟫_ℂ := by rw [inner_smul_left, Complex.conj_ofReal]
          _ = ⟪spectralDensityOp P θ (ψ k), φ j⟫_ℂ := by rw [hψ_eig k]
          _ = ⟪ψ k, spectralDensityOp P θ (φ j)⟫_ℂ := hT_symm _ _
          _ = (opEigval P m θ : ℂ) * ⟪ψ k, φ j⟫_ℂ := by rw [hTj, inner_smul_right]
      have hinn0 : ⟪ψ k, φ j⟫_ℂ = 0 :=
        (mul_eq_zero.mp (by linear_combination hcomm :
          ((opEigval P k θ : ℂ) - (opEigval P m θ : ℂ)) * ⟪ψ k, φ j⟫_ℂ = 0)).resolve_left
          (sub_ne_zero.mpr hk_ne)
      simp [l2Inner_def, hinn0]
    have hfin_eq := hsum_j.unique (hasSum_sum_of_ne_finset_zero hzero_out) |>.symm
    have hmem_span : (opEigval P m θ : ℂ) • φ j ∈ V_eq := hfin_eq ▸
      Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk)))
    have hmC : (opEigval P m θ : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    simpa only [smul_smul, inv_mul_cancel₀ hmC, one_smul] using
      SetLike.mem_coe.mpr (V_eq.smul_mem ((opEigval P m θ : ℂ)⁻¹) hmem_span)
  have hV_dim : Module.finrank ℂ V_eq = J_eq.card := by
    have hlin : LinearIndependent ℂ (fun k : J_eq ↦ ψ k.1) :=
      (hψ_orth.comp (fun k : J_eq ↦ k.1) Subtype.val_injective).linearIndependent
    have hV_eq : V_eq = Submodule.span ℂ (Set.range fun k : J_eq ↦ ψ k.1) := by
      dsimp only [V_eq]; congr 1; ext x; simp
    rw [hV_eq, finrank_span_eq_card hlin, Fintype.card_coe]
  have hW_dim : Module.finrank ℂ W_eq ≤ I_eq.card :=
    (finrank_span_finset_le_card _).trans Finset.card_image_le
  have hadd := Submodule.finrank_add_inf_finrank_orthogonal hWV
  have hpos_ort : 0 < Module.finrank ℂ (W_eqᗮ ⊓ V_eq : Submodule ℂ (L2Q Q)) := by omega
  have hne_bot : (W_eqᗮ ⊓ V_eq : Submodule ℂ (L2Q Q)) ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hpos_ort; exact (lt_irrefl 0 hpos_ort).elim
  obtain ⟨u, ⟨hu_W, hu_V⟩, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let v : L2Q Q := ((‖u‖⁻¹ : ℝ) : ℂ) • u
  have hv_norm : ‖v‖ = 1 := by
    dsimp only [v]; rw [norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
  have hv_eig : spectralDensityOp P θ v = (opEigval P m θ : ℂ) • v := by
    refine Submodule.span_induction (p := fun w _ ↦
        spectralDensityOp P θ w = (opEigval P m θ : ℂ) • w)
      ?_ (by simp) (fun x y _ _ hx hy ↦ by rw [map_add, smul_add, hx, hy])
      (fun c x _ hx ↦ by rw [map_smul, hx, smul_comm]) (V_eq.smul_mem _ hu_V)
    intro w hw; simp only [Finset.mem_coe, Finset.mem_image] at hw
    rcases hw with ⟨k, hk, rfl⟩; rw [hψ_eig k, (hJ_eq_iff k).mp hk]
  refine ⟨v, hv_norm, hv_eig, fun j ↦ ?_⟩
  rcases eq_or_ne (opEigval P j.1 θ) (opEigval P m θ) with hj_eq | hj_ne
  · have hj_mem : φ j ∈ W_eq := Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ((hI_eq_iff j).mpr hj_eq)))
    dsimp only [v]
    rw [inner_smul_right, (Submodule.mem_orthogonal W_eq u).mp hu_W _ hj_mem, mul_zero]
  · have hcomm : (opEigval P j.1 θ : ℂ) * ⟪φ j, v⟫_ℂ = (opEigval P m θ : ℂ) * ⟪φ j, v⟫_ℂ := by
      calc (opEigval P j.1 θ : ℂ) * ⟪φ j, v⟫_ℂ
          = ⟪(opEigval P j.1 θ : ℂ) • φ j, v⟫_ℂ := by rw [inner_smul_left, Complex.conj_ofReal]
        _ = ⟪spectralDensityOp P θ (φ j), v⟫_ℂ := by rw [heig j]
        _ = ⟪φ j, spectralDensityOp P θ v⟫_ℂ := hT_symm _ _
        _ = (opEigval P m θ : ℂ) * ⟪φ j, v⟫_ℂ := by rw [hv_eig, inner_smul_right]
    have hneC : (opEigval P j.1 θ : ℂ) ≠ (opEigval P m θ : ℂ) := by exact_mod_cast hj_ne
    exact (mul_eq_zero.mp (by linear_combination hcomm :
      ((opEigval P j.1 θ : ℂ) - (opEigval P m θ : ℂ)) * ⟪φ j, v⟫_ℂ = 0)).resolve_left
      (sub_ne_zero.mpr hneC)

private theorem aestronglyMeasurable_piecewise_of_ae_eq {α E : Type*} [MeasurableSpace α]
    [TopologicalSpace E] {ν : Measure α} {p : α → Prop} [DecidablePred p]
    (hp : NullMeasurableSet {x : α | p x} ν) {f g : α → E}
    (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν) :
    AEStronglyMeasurable (fun x ↦ if p x then f x else g x) ν := by
  classical
  let s' := toMeasurable ν {x : α | p x}
  have hite : StronglyMeasurable (fun x ↦ if x ∈ s' then hf.mk f x else hg.mk g x) :=
    hf.stronglyMeasurable_mk.ite (measurableSet_toMeasurable ν _) hg.stronglyMeasurable_mk
  refine hite.aestronglyMeasurable.congr ?_
  filter_upwards [hp.toMeasurable_ae_eq, hf.ae_eq_mk, hg.ae_eq_mk] with x hxs hxf hxg
  have hxs' : x ∈ s' ↔ p x := hxs
  by_cases h : p x
  · have h' : x ∈ s' := hxs'.mpr h; simp [h, h', hxf]
  · have h' : x ∉ s' := fun hx ↦ h (hxs'.mp hx); simp [h, h', hxg]

private theorem exists_measurable_unit_orthogonal_of_aestronglyMeasurable
    (hdim : ¬ FiniteDimensional ℂ (L2Q Q)) {S : Set ℝ} (m : ℕ) (φ : Fin m → ℝ → L2Q Q)
    (hφ_meas : ∀ j : Fin m, AEStronglyMeasurable (φ j) (volume.restrict S))
    (hφ_orth : ∀ θ, Orthonormal ℂ (fun j : Fin m ↦ φ j θ)) :
    ∃ v : ℝ → L2Q Q, (∀ θ, ‖v θ‖ = 1) ∧ (∀ θ (j : Fin m), ⟪φ j θ, v θ⟫_ℂ = 0) ∧
      AEStronglyMeasurable v (volume.restrict S) := by
  classical
  let mL2 : MeasurableSpace (L2Q Q) := borel (L2Q Q)
  have : BorelSpace (L2Q Q) := ⟨rfl⟩
  obtain ⟨e, he_orth⟩ := exists_orthonormal_seq_of_not_finiteDimensional hdim
  let w : Fin (m + 1) → ℝ → L2Q Q := fun k θ ↦
    e k.1 - ∑ j : Fin m, ⟪φ j θ, e k.1⟫_ℂ • φ j θ
  have hw_orth (k : Fin (m + 1)) (θ : ℝ) (j₀ : Fin m) : ⟪φ j₀ θ, w k θ⟫_ℂ = 0 := by
    dsimp only [w]; rw [inner_sub_right, inner_sum]
    have hterm (j : Fin m) : ⟪φ j₀ θ, ⟪φ j θ, e k.1⟫_ℂ • φ j θ⟫_ℂ =
        if j = j₀ then ⟪φ j₀ θ, e k.1⟫_ℂ else 0 := by
      rw [inner_smul_right, orthonormal_iff_ite.mp (hφ_orth θ) j₀ j]
      by_cases hjj : j = j₀
      · subst hjj; simp
      · simp [hjj, Ne.symm hjj]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]
  have hw_ne (θ : ℝ) : ∃ k : Fin (m + 1), w k θ ≠ 0 := by
    by_contra hno; push Not at hno
    let W := Submodule.span ℂ (Set.range fun j : Fin m ↦ φ j θ)
    have hmem (k : Fin (m + 1)) : e k.1 ∈ W := by
      rw [sub_eq_zero.mp (hno k)]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hlin : LinearIndependent ℂ (fun k : Fin (m + 1) ↦ e k.1) :=
      (he_orth.comp _ Fin.val_injective).linearIndependent
    have hW_fd : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have hle : Module.finrank ℂ W ≤ m :=
      (finrank_range_le_card (R := ℂ) (fun j : Fin m ↦ φ j θ)).trans_eq (Fintype.card_fin m)
    have hlinW : LinearIndependent ℂ (fun k : Fin (m + 1) ↦ (⟨e k.1, hmem k⟩ : W)) :=
      LinearIndependent.of_comp W.subtype hlin
    have hcard := hlinW.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard; omega
  let normUnit : L2Q Q → L2Q Q := fun x ↦ ((‖x‖⁻¹ : ℝ) : ℂ) • x
  have hnormUnit_meas : Measurable normUnit :=
    (Complex.continuous_ofReal.measurable.comp
      continuous_norm.measurable.inv).smul measurable_id
  let u : Fin (m + 1) → ℝ → L2Q Q := fun k θ ↦ normUnit (w k θ)
  have hw_meas (k : Fin (m + 1)) : AEStronglyMeasurable (w k) (volume.restrict S) := by
    refine aestronglyMeasurable_const.sub (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_)
    have h1 : AEStronglyMeasurable (fun θ ↦ ⟪e k.1, φ j θ⟫_ℂ) (volume.restrict S) :=
      (innerSL ℂ (e k.1)).continuous.comp_aestronglyMeasurable (hφ_meas j)
    exact (show AEStronglyMeasurable (fun θ ↦ ⟪φ j θ, e k.1⟫_ℂ) (volume.restrict S) by
      simpa only [Complex.conjCLE_apply, inner_conj_symm] using
        Complex.conjCLE.continuous.comp_aestronglyMeasurable h1).smul (hφ_meas j)
  have hu_meas (k : Fin (m + 1)) : AEStronglyMeasurable (u k) (volume.restrict S) := by
    have : TopologicalSpace.SeparableSpace (L2Q Q) := separableSpace_L2Q Q
    exact (hnormUnit_meas.comp_aemeasurable (hw_meas k).aemeasurable).aestronglyMeasurable
  let pick : ℕ → ℝ → L2Q Q := Nat.rec (fun θ ↦ u ⟨0, Nat.zero_lt_succ m⟩ θ) fun k rest θ ↦
    if h : k + 1 ≤ m then
      if w ⟨k + 1, Nat.lt_succ_of_le h⟩ θ = 0 then rest θ
      else u ⟨k + 1, Nat.lt_succ_of_le h⟩ θ
    else rest θ
  have hpick_meas (k : ℕ) : AEStronglyMeasurable (pick k) (volume.restrict S) := by
    induction k with
    | zero => exact hu_meas ⟨0, Nat.zero_lt_succ m⟩
    | succ k ih =>
      dsimp only [pick]
      by_cases hk : k + 1 ≤ m
      · simp only [hk, ↓reduceDIte]
        have hmk : MeasurableSet {θ : ℝ | (hw_meas ⟨k + 1, Nat.lt_succ_of_le hk⟩).mk _ θ = 0} :=
          (hw_meas _).stronglyMeasurable_mk.measurable (measurableSet_singleton 0)
        have hnull : NullMeasurableSet {θ : ℝ | w ⟨k + 1, Nat.lt_succ_of_le hk⟩ θ = 0}
            (volume.restrict S) :=
          hmk.nullMeasurableSet.congr <|
            (hw_meas ⟨k + 1, Nat.lt_succ_of_le hk⟩).ae_eq_mk.mono fun θ hθ ↦ by simp [hθ]
        exact aestronglyMeasurable_piecewise_of_ae_eq hnull ih (hu_meas _)
      · simp only [hk, ↓reduceDIte]; exact ih
  have hu_norm_orth (k : Fin (m + 1)) (θ : ℝ) (hk : w k θ ≠ 0) :
      ‖u k θ‖ = 1 ∧ ∀ j : Fin m, ⟪φ j θ, u k θ⟫_ℂ = 0 := by
    refine ⟨?_, fun j ↦ ?_⟩
    · dsimp only [u, normUnit]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)]
    · dsimp only [u, normUnit]; rw [inner_smul_right, hw_orth k θ j, mul_zero]
  have hpick_spec (k : ℕ) (hk : k ≤ m) (θ : ℝ) :
      (∃ i : Fin (m + 1), i.1 ≤ k ∧ w i θ ≠ 0) →
        ‖pick k θ‖ = 1 ∧ ∀ j : Fin m, ⟪φ j θ, pick k θ⟫_ℂ = 0 := by
    induction k with
    | zero =>
      rintro ⟨i, hi, hiw⟩
      obtain rfl : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext (Nat.le_zero.mp hi)
      exact hu_norm_orth ⟨0, Nat.zero_lt_succ m⟩ θ hiw
    | succ k ih =>
      rintro ⟨i, hi, hiw⟩
      dsimp only [pick]; simp only [hk, ↓reduceDIte]
      by_cases hwk : w ⟨k + 1, Nat.lt_succ_of_le hk⟩ θ = 0
      · simp only [hwk, ↓reduceIte]
        have hik : i.1 ≤ k := by
          rcases Nat.lt_or_eq_of_le hi with hlt | heq
          · omega
          · exfalso; apply hiw; convert hwk using 2; exact Fin.ext heq
        exact ih (Nat.le_of_succ_le hk) ⟨i, hik, hiw⟩
      · simp only [hwk, ↓reduceIte]; exact hu_norm_orth _ θ hwk
  have hpick_ex (θ : ℝ) : ∃ i : Fin (m + 1), i.1 ≤ m ∧ w i θ ≠ 0 :=
    let ⟨k, hk⟩ := hw_ne θ; ⟨k, Nat.lt_succ_iff.mp k.2, hk⟩
  exact ⟨pick m, fun θ ↦ (hpick_spec m le_rfl θ (hpick_ex θ)).1,
    fun θ j ↦ (hpick_spec m le_rfl θ (hpick_ex θ)).2 j, hpick_meas m⟩

private theorem isClosed_preimage_eigenvector_slice {P : L2QProcess Q Ω μ}
    (hP : SummableAutocovKernel P) {m : ℕ} {K : Set ℝ} (c : ℝ) (hc : 0 < c)
    (hc_le : ∀ θ ∈ K, c ≤ opEigval P m θ) {φ : Fin m → ℝ → L2Q Q}
    (hφ_cont : ∀ j : Fin m, ContinuousOn (φ j) K) (C : Set (L2Q Q)) (hC : IsClosed C) :
    IsClosed {θ : K | ({v : L2Q Q | ‖v‖ = 1 ∧
      spectralDensityOp P θ.1 v = (opEigval P m θ.1 : ℂ) • v ∧
      ∀ j : Fin m, ⟪φ j θ.1, v⟫_ℂ = 0} ∩ C).Nonempty} := by
  refine IsSeqClosed.isClosed fun θseq θlim hmem hlim ↦ ?_
  simp only [Set.mem_ofPred_eq, Set.nonempty_def, Set.mem_inter_iff, and_assoc] at hmem
  choose v hv_norm hv_eig hv_orth hvC using hmem
  let w : ℕ → L2Q Q := fun r ↦ spectralDensityOp P θlim.1 (v r)
  have hTc : IsCompactOperator (spectralDensityOp P θlim.1) :=
    isCompactOperator_kernelCLM (spectralDensityKernel P θlim.1)
  have hK_cpt : IsCompact (closure (spectralDensityOp P θlim.1 '' Metric.closedBall 0 1)) :=
    hTc.isCompact_closure_image_closedBall 1
  have hw_mem (r : ℕ) : w r ∈ closure (spectralDensityOp P θlim.1 '' Metric.closedBall 0 1) :=
    subset_closure ⟨v r, by simp [hv_norm r], rfl⟩
  obtain ⟨wlim, -, σ, hσ_mono, hw_lim⟩ := hK_cpt.tendsto_subseq hw_mem
  have hθ_lim_val : Tendsto (fun r ↦ (θseq (σ r)).1) atTop (nhds θlim.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp (hlim.comp hσ_mono.tendsto_atTop)
  have hdiff_lim : Tendsto (fun r ↦
      (spectralDensityOp P (θseq (σ r)).1 - spectralDensityOp P θlim.1) (v (σ r)))
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hT_lim : Tendsto (fun r ↦ ‖spectralDensityOp P (θseq (σ r)).1 -
        spectralDensityOp P θlim.1‖) atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp
        ((continuous_spectralDensityOp hP).continuousAt.tendsto.comp hθ_lim_val)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) hT_lim
    calc ‖(spectralDensityOp P (θseq (σ r)).1 - spectralDensityOp P θlim.1) (v (σ r))‖
        ≤ ‖spectralDensityOp P (θseq (σ r)).1 - spectralDensityOp P θlim.1‖ * ‖v (σ r)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖spectralDensityOp P (θseq (σ r)).1 - spectralDensityOp P θlim.1‖ := by
          rw [hv_norm (σ r), mul_one]
  have hlam_v_lim : Tendsto (fun r ↦ (opEigval P m (θseq (σ r)).1 : ℂ) • v (σ r))
      atTop (nhds wlim) := by
    have heq (r : ℕ) : (opEigval P m (θseq (σ r)).1 : ℂ) • v (σ r) = w (σ r) +
        (spectralDensityOp P (θseq (σ r)).1 - spectralDensityOp P θlim.1) (v (σ r)) := by
      rw [← hv_eig (σ r), sub_apply]; dsimp only [w]; abel
    have hw_lim' : Tendsto (fun r ↦ w (σ r)) atTop (nhds wlim) := hw_lim
    simp_rw [heq]; simpa only [add_zero] using hw_lim'.add hdiff_lim
  have hlam_lim : Tendsto (fun r ↦ opEigval P m (θseq (σ r)).1) atTop
      (nhds (opEigval P m θlim.1)) :=
    (continuous_opEigval hP m).continuousAt.tendsto.comp hθ_lim_val
  have hlam_pos : 0 < opEigval P m θlim.1 := hc.trans_le (hc_le θlim.1 θlim.2)
  have hinv_lim : Tendsto (fun r ↦ (opEigval P m (θseq (σ r)).1 : ℂ)⁻¹) atTop
      (nhds (opEigval P m θlim.1 : ℂ)⁻¹) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hlam_lim).inv₀
      (by exact_mod_cast hlam_pos.ne')
  let vlim : L2Q Q := (opEigval P m θlim.1 : ℂ)⁻¹ • wlim
  have hv_lim : Tendsto (v ∘ σ) atTop (nhds vlim) := by
    have heq (r : ℕ) : v (σ r) = (opEigval P m (θseq (σ r)).1 : ℂ)⁻¹ •
        ((opEigval P m (θseq (σ r)).1 : ℂ) • v (σ r)) := by
      have hne : opEigval P m (θseq (σ r)).1 ≠ 0 := (hc.trans_le (hc_le _ (θseq (σ r)).2)).ne'
      rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hne), one_smul]
    exact (hinv_lim.smul hlam_v_lim).congr fun r ↦ (heq r).symm
  refine ⟨vlim, ⟨?_, ?_, fun j ↦ ?_⟩,
    hC.mem_of_tendsto hv_lim (Eventually.of_forall fun r ↦ hvC _)⟩
  · exact tendsto_nhds_unique (continuous_norm.continuousAt.tendsto.comp hv_lim)
      (tendsto_const_nhds.congr fun r ↦ (hv_norm (σ r)).symm)
  · have hleft : Tendsto (fun r ↦ spectralDensityOp P (θseq (σ r)).1 (v (σ r))) atTop
        (nhds (spectralDensityOp P θlim.1 vlim)) := by
      have h0 := hdiff_lim.add
        ((spectralDensityOp P θlim.1).continuous.continuousAt.tendsto.comp hv_lim)
      simpa only [sub_apply, Function.comp_apply, sub_add_cancel, zero_add] using h0
    have hright : Tendsto (fun r ↦ (opEigval P m (θseq (σ r)).1 : ℂ) • v (σ r)) atTop
        (nhds ((opEigval P m θlim.1 : ℂ) • vlim)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hlam_lim).smul hv_lim
    exact tendsto_nhds_unique hleft (hright.congr fun r ↦ (hv_eig (σ r)).symm)
  · have hφj : Tendsto (fun r ↦ φ j (θseq (σ r)).1) atTop (nhds (φ j θlim.1)) :=
      (continuousOn_iff_continuous_domRestrict.mp (hφ_cont j)).continuousAt.tendsto.comp
        (hlim.comp hσ_mono.tendsto_atTop)
    have hinn : Tendsto (fun r ↦ ⟪φ j (θseq (σ r)).1, v (σ r)⟫_ℂ) atTop
        (nhds ⟪φ j θlim.1, vlim⟫_ℂ) := hφj.inner hv_lim
    exact tendsto_nhds_unique hinn (tendsto_const_nhds.congr fun r ↦ (hv_orth (σ r) j).symm)

private theorem exists_measurable_selection_on_slice {P : L2QProcess Q Ω μ}
    (hdim : ¬ FiniteDimensional ℂ (L2Q Q)) (hP : SummableAutocovKernel P) {m : ℕ}
    {K : Set ℝ} (hK_closed : IsClosed K) (c : ℝ) (hc : 0 < c)
    (hc_le : ∀ θ ∈ K, c ≤ opEigval P m θ) {φ : Fin m → ℝ → L2Q Q}
    (hφ_cont : ∀ j : Fin m, ContinuousOn (φ j) K)
    (heig : ∀ θ ∈ K, ∀ j : Fin m,
      spectralDensityOp P θ (φ j θ) = (opEigval P j.1 θ : ℂ) • φ j θ) :
    ∃ v : ℝ → L2Q Q, AEStronglyMeasurable v volume ∧
      ∀ θ ∈ K, ‖v θ‖ = 1 ∧ spectralDensityOp P θ (v θ) = (opEigval P m θ : ℂ) • v θ ∧
        ∀ j : Fin m, ⟪φ j θ, v θ⟫_ℂ = 0 := by
  classical
  let mL2 : MeasurableSpace (L2Q Q) := borel (L2Q Q)
  have : BorelSpace (L2Q Q) := ⟨rfl⟩
  have : PolishSpace (L2Q Q) := polishSpace_L2Q Q
  let Φ : K → Set (L2Q Q) := fun θ ↦
    {v : L2Q Q | ‖v‖ = 1 ∧ spectralDensityOp P θ.1 v = (opEigval P m θ.1 : ℂ) • v ∧
      ∀ j : Fin m, ⟪φ j θ.1, v⟫_ℂ = 0}
  have hne (θ : K) : (Φ θ).Nonempty := by
    obtain ⟨v, hvn, hve, hvo⟩ := exists_unit_eigenvector_orthogonal hdim hP θ.1
      (hc.trans_le (hc_le θ.1 θ.2)) (fun j ↦ φ j θ.1) (heig θ.1 θ.2)
    exact ⟨v, hvn, hve, hvo⟩
  have hclosed (θ : K) : IsClosed (Φ θ) := by
    have h1 : IsClosed {v : L2Q Q | ‖v‖ = 1} := isClosed_eq continuous_norm continuous_const
    have h2 : IsClosed {v : L2Q Q | spectralDensityOp P θ.1 v = (opEigval P m θ.1 : ℂ) • v} :=
      isClosed_eq (spectralDensityOp P θ.1).continuous (continuous_const_smul _)
    have h3 : IsClosed {v : L2Q Q | ∀ j : Fin m, ⟪φ j θ.1, v⟫_ℂ = 0} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun j ↦ isClosed_eq (innerSL ℂ (φ j θ.1)).continuous continuous_const
    dsimp only [Φ]; exact h1.inter (h2.inter h3)
  have hmeas : IsEffrosMeasurable Φ := by
    intro U hU
    obtain ⟨C, hCc, -, hCU, -⟩ := hU.exists_iUnion_isClosed
    rw [← hCU, SetValuedMap.preimage_iUnion]
    exact MeasurableSet.iUnion fun i ↦
      (isClosed_preimage_eigenvector_slice hP c hc hc_le hφ_cont (C i) (hCc i)).measurableSet
  let sel : K → L2Q Q := measurableSelection hne hclosed hmeas
  have hsel_meas : Measurable sel := measurable_measurableSelection hne hclosed hmeas
  let v : ℝ → L2Q Q := fun θ ↦ if h : θ ∈ K then sel ⟨θ, h⟩ else 0
  have hv_meas : Measurable v := by
    intro A hA
    have hsub : v ⁻¹' A = ((↑) : K → ℝ) '' (sel ⁻¹' A) ∪
        (if (0 : L2Q Q) ∈ A then Kᶜ else ∅) := by
      ext θ; simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists,
        exists_and_right, exists_eq_right, v]
      by_cases hθ : θ ∈ K <;> by_cases h0 : (0 : L2Q Q) ∈ A <;> simp [hθ, h0]
    rw [hsub]
    have hemb : MeasurableEmbedding ((↑) : K → ℝ) :=
      MeasurableEmbedding.subtype_coe hK_closed.measurableSet
    refine (hemb.measurableSet_image.mpr (hsel_meas hA)).union ?_
    split_ifs; exacts [hK_closed.measurableSet.compl, MeasurableSet.empty]
  refine ⟨v, hv_meas.stronglyMeasurable.aestronglyMeasurable, fun θ hθ ↦ ?_⟩
  have hmem := measurableSelection_mem hne hclosed hmeas ⟨θ, hθ⟩
  simpa only [v, hθ, ↓reduceDIte, Φ, Set.mem_ofPred_eq] using hmem

private structure EigenStepState {P : L2QProcess Q Ω μ} (S : Set ℝ) (m : ℕ) where
  /-- Already constructed orthonormal measurable eigenfunctions indexed by `Fin m`. -/
  φ : Fin m → ℝ → L2Q Q
  orth : ∀ θ, Orthonormal ℂ (fun j : Fin m ↦ φ j θ)
  eig : ∀ (j : Fin m) θ, 0 < opEigval P j.1 θ →
    spectralDensityOp P θ (φ j θ) = (opEigval P j.1 θ : ℂ) • φ j θ
  meas : ∀ j : Fin m, AEStronglyMeasurable (φ j) (volume.restrict S)

private noncomputable def nextEigenStepState {P : L2QProcess Q Ω μ}
    (hdim : ¬ FiniteDimensional ℂ (L2Q Q)) (hP : SummableAutocovKernel P)
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_fin : volume S < ∞) {m : ℕ}
    (st : EigenStepState (P := P) S m) :
    {v : ℝ → L2Q Q // (∀ θ, ‖v θ‖ = 1) ∧ (∀ θ (j : Fin m), ⟪st.φ j θ, v θ⟫_ℂ = 0) ∧
      (∀ θ, 0 < opEigval P m θ →
        spectralDensityOp P θ (v θ) = (opEigval P m θ : ℂ) • v θ) ∧
      AEStronglyMeasurable v (volume.restrict S)} := by
  classical
  let mL2 : MeasurableSpace (L2Q Q) := borel (L2Q Q)
  have : BorelSpace (L2Q Q) := ⟨rfl⟩
  let ν : Measure ℝ := volume.restrict S
  have : IsFiniteMeasure ν := ⟨by simpa [ν, Measure.restrict_apply_univ] using hS_fin⟩
  have : ν.WeaklyRegular := Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure ν
  have : TopologicalSpace.SeparableSpace (L2Q Q) := separableSpace_L2Q Q
  have htuple_meas : AEStronglyMeasurable (fun θ (j : Fin m) ↦ st.φ j θ) ν := by
    let mkTuple : ℝ → (Fin m → L2Q Q) := fun θ j ↦ (st.meas j).mk (st.φ j) θ
    have hmk_meas : Measurable mkTuple :=
      measurable_pi_iff.mpr fun j ↦ (st.meas j).stronglyMeasurable_mk.measurable
    have hmk_ae : (fun θ (j : Fin m) ↦ st.φ j θ) =ᵐ[ν] mkTuple :=
      (ae_all_iff.mpr fun j ↦ (st.meas j).ae_eq_mk).mono fun θ hθ ↦ funext hθ
    exact hmk_meas.stronglyMeasurable.aestronglyMeasurable.congr hmk_ae.symm
  have hlusin (n : ℕ) : ∃ F ⊆ S, IsClosed F ∧ ν (S \ F) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ∧
      ContinuousOn (fun θ (j : Fin m) ↦ st.φ j θ) F :=
    htuple_meas.exists_isClosed_measure_sdiff_lt_continuousOn hS_meas.nullMeasurableSet
      (by simpa [ν, Measure.restrict_apply' hS_meas] using hS_fin.ne)
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  choose F hF_sub hF_closed hF_meas hF_cont using hlusin
  let A : ℕ → ℕ → Set ℝ := fun n k ↦ F n ∩ {θ : ℝ | 1 / ((k : ℝ) + 1) ≤ opEigval P m θ}
  have hA_closed (n k : ℕ) : IsClosed (A n k) :=
    (hF_closed n).inter (isClosed_le continuous_const (continuous_opEigval hP m))
  have hA_sel (n k : ℕ) : ∃ w : ℝ → L2Q Q, AEStronglyMeasurable w volume ∧
      ∀ θ ∈ A n k, ‖w θ‖ = 1 ∧ spectralDensityOp P θ (w θ) = (opEigval P m θ : ℂ) • w θ ∧
        ∀ j : Fin m, ⟪st.φ j θ, w θ⟫_ℂ = 0 := by
    refine exists_measurable_selection_on_slice hdim hP (hA_closed n k)
      (1 / ((k : ℝ) + 1)) (by positivity) (fun θ hθ ↦ hθ.2)
      (fun j ↦ (continuousOn_pi.mp (hF_cont n) j).mono Set.inter_subset_left) fun θ hθ j ↦ ?_
    exact st.eig j θ
      ((lt_of_lt_of_le (by positivity) hθ.2).trans_le (opEigval_antitone P θ j.2.le))
  choose w hw_meas hw_spec using hA_sel
  have hv0_ex :=
    exists_measurable_unit_orthogonal_of_aestronglyMeasurable hdim m st.φ st.meas st.orth
  let v0 : ℝ → L2Q Q := hv0_ex.choose
  have hv0_sp := hv0_ex.choose_spec
  let B : ℕ → Set ℝ := fun i ↦ A (Nat.unpair i).1 (Nat.unpair i).2
  let D : ℕ → Set ℝ := disjointed B
  have hD_disj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed B
  have hD_meas (i : ℕ) : MeasurableSet (D i) :=
    MeasurableSet.disjointed
      (fun r ↦ (hA_closed (Nat.unpair r).1 (Nat.unpair r).2).measurableSet) i
  have hpt_orth (θ : ℝ) (h0 : 0 < opEigval P m θ) :
      ∃ u : L2Q Q, ‖u‖ = 1 ∧ spectralDensityOp P θ u = (opEigval P m θ : ℂ) • u ∧
        ∀ j : Fin m, ⟪st.φ j θ, u⟫_ℂ = 0 :=
    exists_unit_eigenvector_orthogonal hdim hP θ h0 (fun j ↦ st.φ j θ) fun j ↦
      st.eig j θ (h0.trans_le (opEigval_antitone P θ j.2.le))
  let v : ℝ → L2Q Q := fun θ ↦
    if h : ∃ i : ℕ, θ ∈ D i then w (Nat.unpair (Nat.find h)).1 (Nat.unpair (Nat.find h)).2 θ
    else if h0 : 0 < opEigval P m θ then (hpt_orth θ h0).choose else v0 θ
  refine ⟨v, fun θ ↦ ?_, fun θ j ↦ ?_, fun θ h0 ↦ ?_, ?_⟩
  · dsimp only [v]; split_ifs with h h0
    exacts [(hw_spec _ _ _ (disjointed_subset B _ (Nat.find_spec h))).1,
      (hpt_orth θ h0).choose_spec.1, hv0_sp.1 θ]
  · dsimp only [v]; split_ifs with h h0
    exacts [(hw_spec _ _ _ (disjointed_subset B _ (Nat.find_spec h))).2.2 j,
      (hpt_orth θ h0).choose_spec.2.2 j, hv0_sp.2.1 θ j]
  · dsimp only [v]; split_ifs with h
    exacts [(hw_spec _ _ _ (disjointed_subset B _ (Nat.find_spec h))).2.1,
      (hpt_orth θ h0).choose_spec.2.1]
  · let T0 : Set ℝ := {θ : ℝ | opEigval P m θ = 0}
    let N : Set ℝ := S \ ⋃ n, F n
    let C : ℕ → Set ℝ := fun r ↦ match r with | 0 => T0 | 1 => N | i + 2 => D i
    have hT0_meas : MeasurableSet T0 :=
      (isClosed_eq (continuous_opEigval hP m) continuous_const).measurableSet
    have hN_meas : MeasurableSet N :=
      hS_meas.diff (MeasurableSet.iUnion fun n ↦ (hF_closed n).measurableSet)
    have hC_meas (r : ℕ) : MeasurableSet (C r) := by
      rcases r with _ | _ | i; exacts [hT0_meas, hN_meas, hD_meas i]
    have hS_sub : S ⊆ ⋃ r : ℕ, C r := by
      intro θ hθS
      rcases lt_or_eq_of_le (opEigval_nonneg P m θ) with hpos | heq
      · by_cases hF : θ ∈ ⋃ n, F n
        · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hF
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
          have hmemB : θ ∈ B (Nat.pair n k) := by
            dsimp only [B]; rw [Nat.unpair_pair]; exact ⟨hn, hk.le⟩
          have hmemD : θ ∈ ⋃ i, D i := by
            dsimp only [D]; rw [iUnion_disjointed]; exact Set.mem_iUnion.mpr ⟨_, hmemB⟩
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmemD
          exact Set.mem_iUnion.mpr ⟨i + 2, hi⟩
        · exact Set.mem_iUnion.mpr ⟨1, ⟨hθS, hF⟩⟩
      · exact Set.mem_iUnion.mpr ⟨0, heq.symm⟩
    have hν_eq : ν = ν.restrict (⋃ r : ℕ, C r) := by
      rw [Measure.restrict_restrict (MeasurableSet.iUnion hC_meas), Set.inter_eq_right.mpr hS_sub]
    change AEStronglyMeasurable v ν
    rw [hν_eq, aestronglyMeasurable_iUnion_iff]
    rintro (_ | _ | i)
    · have hEq : Set.EqOn v v0 T0 := fun θ (hθ : opEigval P m θ = 0) ↦ by
        have hnotD : ¬ ∃ i : ℕ, θ ∈ D i := fun ⟨i, hi⟩ ↦ by
          have hle : 1 / (((Nat.unpair i).2 : ℝ) + 1) ≤ opEigval P m θ :=
            (disjointed_subset B i hi).2
          rw [hθ] at hle; linarith [show (0 : ℝ) < 1 / (((Nat.unpair i).2 : ℝ) + 1) by positivity]
        have hnotPos : ¬ 0 < opEigval P m θ := by rw [hθ]; exact lt_irrefl 0
        dsimp only [v]; rw [dite_eq_right hnotD, dite_eq_right hnotPos]
      exact (hv0_sp.2.2.mono_measure Measure.restrict_le_self).congr
        (ae_restrict_of_forall_mem hT0_meas fun θ hθ ↦ (hEq hθ).symm)
    · have hN_null : ν N = 0 := by
        by_contra hne
        obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hne
        have hle1 : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ((n : ℕ) : ℝ≥0∞)⁻¹ :=
          ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (Nat.le_succ n))
        have hle2 : ν N ≤ ν (S \ F n) :=
          measure_mono (Set.sdiff_subset_sdiff_right (Set.subset_iUnion F n))
        exact (hn.trans_le (hle2.trans (hF_meas n).le)).not_ge hle1
      have hres0 : ν.restrict N = 0 := Measure.restrict_eq_zero.mpr hN_null
      rw [hres0]; exact aestronglyMeasurable_zero_measure _
    · have hEq : Set.EqOn v (w (Nat.unpair i).1 (Nat.unpair i).2) (D i) := fun θ hi ↦ by
        have hex : ∃ j : ℕ, θ ∈ D j := ⟨i, hi⟩
        have hfind : Nat.find hex = i := by
          by_contra hne; exact (hD_disj hne).notMem_of_mem_left (Nat.find_spec hex) hi
        dsimp only [v]; rw [dite_eq_left hex, hfind]
      exact ((hw_meas (Nat.unpair i).1 (Nat.unpair i).2).mono_measure
        (Measure.restrict_le_self.trans Measure.restrict_le_self)).congr
        (ae_restrict_of_forall_mem (hD_meas i) fun θ hθ ↦ (hEq hθ).symm)

private theorem exists_measurable_eigfun_on {P : L2QProcess Q Ω μ}
    (hdim : ¬ FiniteDimensional ℂ (L2Q Q)) (hP : SummableAutocovKernel P)
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_fin : volume S < ∞) :
    ∃ φ : ℕ → ℝ → L2Q Q, (∀ θ, Orthonormal ℂ (fun m ↦ φ m θ)) ∧
      (∀ m θ, 0 < opEigval P m θ →
        spectralDensityOp P θ (φ m θ) = (opEigval P m θ : ℂ) • φ m θ) ∧
      (∀ m, AEStronglyMeasurable (φ m) (volume.restrict S)) := by
  let step : ∀ m : ℕ, EigenStepState (P := P) S m := Nat.rec
    ⟨Fin.elim0, fun _ ↦ ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩,
      fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
    fun m st ↦
      let nxt := nextEigenStepState hdim hP hS_meas hS_fin st
      ⟨Fin.snoc st.φ nxt.1,
        fun θ ↦ by
          refine orthonormal_iff_ite.mpr fun j k ↦ ?_
          induction j using Fin.lastCases with
          | last =>
            induction k using Fin.lastCases with
            | last => simp [nxt.2.1 θ]
            | cast k' =>
              simp only [Fin.snoc_last, Fin.snoc_castSucc,
                (Fin.castSucc_ne_last k').symm, ↓reduceIte]
              exact inner_eq_zero_symm.mpr (nxt.2.2.1 θ k')
          | cast j' =>
            induction k using Fin.lastCases with
            | last =>
              simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_ne_last, ↓reduceIte]
              exact nxt.2.2.1 θ j'
            | cast k' =>
              simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
              exact orthonormal_iff_ite.mp (st.orth θ) j' k',
        fun j θ hpos ↦ by
          induction j using Fin.lastCases with
          | last => simpa using nxt.2.2.2.1 θ hpos
          | cast j' => simpa using st.eig j' θ hpos,
        fun j ↦ by
          induction j using Fin.lastCases with
          | last => simpa using nxt.2.2.2.2
          | cast j' => simpa using st.meas j'⟩
  let φ : ℕ → ℝ → L2Q Q := fun m ↦ (step (m + 1)).φ (Fin.last m)
  have hprefix (m : ℕ) (j : Fin m) : (step m).φ j = φ j.1 := by
    induction m with
    | zero => exact Fin.elim0 j
    | succ m ih =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j' => simpa [step, Fin.snoc_castSucc] using ih j'
  refine ⟨φ, fun θ ↦ orthonormal_iff_ite.mpr fun m n ↦ ?_,
    fun m θ hpos ↦ (step (m + 1)).eig (Fin.last m) θ hpos,
    fun m ↦ (step (m + 1)).meas (Fin.last m)⟩
  let N := max m n + 1
  have h1 : φ m θ = (step N).φ ⟨m, by omega⟩ θ := (congrFun (hprefix N ⟨m, by omega⟩) θ).symm
  have h2 : φ n θ = (step N).φ ⟨n, by omega⟩ θ := (congrFun (hprefix N ⟨n, by omega⟩) θ).symm
  rw [h1, h2, orthonormal_iff_ite.mp ((step N).orth θ)]
  by_cases hmn : m = n <;> simp [hmn]

/-- **Existence of a measurable spectral decomposition (Eq. (2.4), Eq. (C.1))**:
on an infinite-dimensional $L^2(\mathcal{Q})$, every stationary process satisfying Assumption 1
admits a measurable `SpectralDecomposition`. -/
theorem exists_spectralDecomposition {P : L2QProcess Q Ω μ}
    (hdim : ¬ FiniteDimensional ℂ (L2Q Q)) (hP : SummableAutocovKernel P) :
    Nonempty (SpectralDecomposition P) := by
  obtain ⟨φ, hφ_orth, hφ_eig, hφ_meas⟩ := exists_measurable_eigfun_on hdim hP
    (S := Set.Icc (-Real.pi) Real.pi) measurableSet_Icc
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hsumK (θ : ℝ) : HasSum
      (fun m ↦ (opEigval P m θ : ℂ) • tensorKernel (φ m θ) (φ m θ))
      (spectralDensityKernel P θ) :=
    hasSum_kernel_of_orthonormal_eigfun hdim hP θ (hφ_orth θ) (hφ_eig · θ)
  exact ⟨⟨opEigval P, φ, opEigval_nonneg P, opEigval_antitone P, hφ_orth, hsumK,
    fun θ ↦ ((hsumK θ).mapL (kernelCLMMap (Q := Q))).congr_fun fun m ↦ by
      rw [kernelCLMMap_apply, kernelCLM_smul], hφ_meas⟩⟩

private theorem exists_orthonormal_real_eigfun_at_zero {P : L2QProcess Q Ω μ}
    (hdim : ¬ FiniteDimensional ℂ (L2Q Q)) (hP : SummableAutocovKernel P)
    (hreal : IsRealValuedProcess P) (hmean : star P.mean = P.mean) :
    ∃ φ₀ : ℕ → L2Q Q, Orthonormal ℂ φ₀ ∧ (∀ m, star (φ₀ m) = φ₀ m) ∧
      ∀ m, 0 < opEigval P m 0 →
        spectralDensityOp P 0 (φ₀ m) = (opEigval P m 0 : ℂ) • φ₀ m := by
  classical
  let L2QR : Type := Lp ℝ 2 (qMeasure Q)
  let toC : L2QR →L[ℝ] L2Q Q := Complex.ofRealCLM.compLpL 2 (qMeasure Q)
  let toR : L2Q Q →L[ℝ] L2QR := Complex.reCLM.compLpL 2 (qMeasure Q)
  have hinner (u v : L2QR) : ⟪toC u, toC v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := by
    rw [L2.inner_def, L2.inner_def]
    have hcoe : ∫ x, inner ℂ (toC u x) (toC v x) ∂qMeasure Q =
        ∫ x, ((inner ℝ (u x) (v x) : ℝ) : ℂ) ∂qMeasure Q := by
      refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL u,
        Complex.ofRealCLM.coeFn_compLpL v] with x hu hv
      rw [hu, hv, Complex.ofRealCLM_apply]
      simp [RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
    rw [hcoe]
    have hc := Complex.ofRealCLM.integral_comp_comm (L2.integrable_inner u v)
    simpa only [Complex.ofRealCLM_apply] using hc
  have hstar_toC (u : L2QR) : star (toC u) = toC u := by
    rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_star (toC u), Complex.ofRealCLM.coeFn_compLpL u] with x hs hx
    rw [hs, Pi.star_apply, hx, Complex.ofRealCLM_apply, RCLike.star_def, Complex.conj_ofReal]
  have htoC_toR {f : L2Q Q} (hf : star f = f) : toC (toR f) = f := by
    rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_star f, Lp.ext_iff.mp hf, Complex.ofRealCLM.coeFn_compLpL (toR f),
      Complex.reCLM.coeFn_compLpL f] with x hs heq h1 h2
    have hconj : star (f x) = f x := by rw [← Pi.star_apply, ← hs, heq]
    have him : (f x).im = 0 := Complex.conj_eq_iff_im.mp hconj
    rw [h1, Complex.ofRealCLM_apply, h2, Complex.reCLM_apply]
    exact Complex.ext rfl (by simp [him])
  have hsplit (f : L2Q Q) :
      f = toC (toR f) + Complex.I • toC (toR (-Complex.I • f)) := by
    rw [Lp.ext_iff]
    have hsm : (Complex.I • toC (toR (-Complex.I • f)) : L2Q Q) =ᵐ[qMeasure Q]
        fun x ↦ Complex.I * (toC (toR (-Complex.I • f)) x) := Lp.coeFn_smul _ _
    have hnegsm : (-Complex.I • f : L2Q Q) =ᵐ[qMeasure Q] fun x ↦ -Complex.I * f x :=
      Lp.coeFn_smul _ _
    filter_upwards [Lp.coeFn_add (toC (toR f)) (Complex.I • toC (toR (-Complex.I • f))),
      hsm, hnegsm, Complex.ofRealCLM.coeFn_compLpL (toR f), Complex.reCLM.coeFn_compLpL f,
      Complex.ofRealCLM.coeFn_compLpL (toR (-Complex.I • f)),
      Complex.reCLM.coeFn_compLpL (-Complex.I • f)] with x hadd hs1 hs2 h1 h2 h3 h4
    rw [hadd, Pi.add_apply, hs1, h1, h3, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply,
      h2, h4, Complex.reCLM_apply, Complex.reCLM_apply, hs2]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  let T0 := spectralDensityOp P 0
  let TR : L2QR →L[ℝ] L2QR := toR.comp ((T0.restrictScalars ℝ).comp toC)
  have hTR_map (u : L2QR) : toC (TR u) = T0 (toC u) := by
    refine htoC_toR ?_
    have h0 := spectralDensityOp_neg_star hP hreal hmean 0 (toC u)
    rw [neg_zero, hstar_toC] at h0; exact h0.symm
  have hTR_cpt : IsCompactOperator TR :=
    ((isCompactOperator_kernelCLM (spectralDensityKernel P 0)).comp_clm toC).clm_comp toR
  have hTR_symm : (TR : L2QR →ₗ[ℝ] L2QR).IsSymmetric := fun u v ↦ by
    change ⟪TR u, v⟫_ℝ = ⟪u, TR v⟫_ℝ
    apply Complex.ofReal_inj.mp
    have hT0_symm : (T0 : L2Q Q →ₗ[ℂ] L2Q Q).IsSymmetric :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (isSelfAdjointKernel_spectralDensityKernel hP 0)
    rw [← hinner, ← hinner, hTR_map, hTR_map]; exact hT0_symm (toC u) (toC v)
  obtain ⟨s, bR, nu, hbR, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hTR_cpt hTR_symm
  have hTR_b (i : s) : TR (bR i) = nu i • bR i :=
    hbR ▸ Module.End.mem_eigenspace_iff.mp (hev i).1
  let bC_fun : s → L2Q Q := fun i ↦ toC (bR i)
  have hbC_orth : Orthonormal ℂ bC_fun := by
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    dsimp only [bC_fun]; rw [hinner, orthonormal_iff_ite.mp bR.orthonormal i j]
    split_ifs <;> simp
  have hbC_span : (Submodule.span ℂ (Set.range bC_fun))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun g hg ↦ ?_
    rw [Submodule.mem_orthogonal] at hg
    have h0_g' (i : s) : ⟪bC_fun i, g⟫_ℂ = 0 := hg (bC_fun i) (Submodule.subset_span ⟨i, rfl⟩)
    have h0_star (i : s) : ⟪bC_fun i, star g⟫_ℂ = 0 := by
      dsimp only [bC_fun]; rw [← hstar_toC (bR i), inner_star_star]
      exact inner_eq_zero_symm.mpr (h0_g' i)
    have hhalf_re (i : s) : ⟪bR i, toR g⟫_ℝ = 0 := by
      have hst_re : star (((2 : ℝ)⁻¹ : ℂ) • (g + star g)) = ((2 : ℝ)⁻¹ : ℂ) • (g + star g) := by
        rw [star_smul, RCLike.star_def, map_inv₀, Complex.conj_ofReal, star_add, star_star,
          add_comm]
      have hre : toC (toR g) = ((2 : ℝ)⁻¹ : ℂ) • (g + star g) := by
        rw [← htoC_toR hst_re]; congr 1; rw [Lp.ext_iff]
        filter_upwards [Lp.coeFn_smul ((2 : ℝ)⁻¹ : ℂ) (g + star g), Lp.coeFn_add g (star g),
          Lp.coeFn_star g, Complex.reCLM.coeFn_compLpL (((2 : ℝ)⁻¹ : ℂ) • (g + star g)),
          Complex.reCLM.coeFn_compLpL g] with x hsm hadd hst hr1 hr2
        rw [hr1, hr2, hsm, Pi.smul_apply, hadd, Pi.add_apply, hst, Pi.star_apply,
          Complex.reCLM_apply, Complex.reCLM_apply, smul_eq_mul]
        simp [Complex.mul_re]; ring
      apply Complex.ofReal_inj.mp
      rw [← hinner, hre, inner_smul_right, inner_add_right, h0_g' i, h0_star i, add_zero,
        mul_zero, Complex.ofReal_zero]
    have hhalf_im (i : s) : ⟪bR i, toR (-Complex.I • g)⟫_ℝ = 0 := by
      have him : toC (toR (-Complex.I • g)) = (-(Complex.I / 2)) • (g - star g) := by
        have hst : star (-(Complex.I / 2) • (g - star g)) = -(Complex.I / 2) • (g - star g) := by
          rw [star_smul, star_neg, star_div₀, Complex.star_def, Complex.conj_I,
            show (starRingEnd ℂ) (2 : ℂ) = 2 from map_ofNat _ 2, star_sub, star_star]
          module
        rw [← htoC_toR (f := -(Complex.I / 2) • (g - star g)) hst]; congr 1; rw [Lp.ext_iff]
        filter_upwards [Lp.coeFn_smul (-(Complex.I / 2)) (g - star g), Lp.coeFn_sub g (star g),
          Lp.coeFn_star g, Lp.coeFn_smul (-Complex.I) g,
          Complex.reCLM.coeFn_compLpL (-(Complex.I / 2) • (g - star g)),
          Complex.reCLM.coeFn_compLpL (-Complex.I • g)] with x hsm hsub hst hsI hr1 hr2
        rw [hr1, hr2, hsm, Pi.smul_apply, hsub, Pi.sub_apply, hst, hsI, Pi.smul_apply,
          Pi.star_apply, Complex.reCLM_apply, Complex.reCLM_apply, smul_eq_mul, smul_eq_mul]
        simp [Complex.mul_re]; ring
      apply Complex.ofReal_inj.mp
      rw [← hinner, him, inner_smul_right, inner_sub_right, h0_g' i, h0_star i, sub_zero,
        mul_zero, Complex.ofReal_zero]
    have hre0 : toR g = 0 := bR.repr.injective (lp.ext (funext fun i ↦ by
      simpa [bR.repr_apply_apply] using hhalf_re i))
    have him0 : toR (-Complex.I • g) = 0 := bR.repr.injective (lp.ext (funext fun i ↦ by
      simpa [bR.repr_apply_apply] using hhalf_im i))
    rw [hsplit g, hre0, him0, map_zero, smul_zero, add_zero]
  let bC := HilbertBasis.mkOfOrthogonalEqBot hbC_orth hbC_span
  have hbC_coe (i : s) : bC i = toC (bR i) :=
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hbC_orth hbC_span) i
  have hs_inf : Infinite s := by
    by_contra hs_fin; rw [not_infinite_iff_finite] at hs_fin
    let W := Submodule.span ℂ (Set.range bC)
    have hW_fd : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range bC)
    rw [← (Submodule.isClosed_of_finiteDimensional (s := W)).submodule_topologicalClosure_eq,
      bC.dense_span] at hW_fd
    exact hdim (Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := L2Q Q)))
  have hT0_b (i : s) : T0 (bC i) = (nu i : ℂ) • bC i := by
    rw [hbC_coe i, ← hTR_map, hTR_b i, map_smul, Lp.ext_iff]
    filter_upwards [Lp.coeFn_smul (nu i) (toC (bR i)),
      Lp.coeFn_smul (nu i : ℂ) (toC (bR i))] with x h1 h2
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  have hnu_nn (i : s) : 0 ≤ nu i := by
    have hre : (l2Inner (T0 (bC i)) (bC i)).re = nu i := by
      rw [hT0_b i, l2Inner_smul_left, l2Inner_self, bC.orthonormal.1 i]; simp
    exact hre ▸ (isNonnegDefiniteKernel_spectralDensityKernel hP 0).2 (bC i)
  have hnu_lim : Tendsto nu cofinite (nhds 0) := by
    have hn (i : s) : ‖TR (bR i)‖ = nu i := by
      rw [hTR_b i, norm_smul, bR.orthonormal.1 i, mul_one, Real.norm_of_nonneg (hnu_nn i)]
    simpa only [hn] using bR.orthonormal.tendsto_norm_apply_cofinite hTR_cpt
  obtain ⟨idx, hidx_inj, hJ_sub, hanti⟩ :=
    exists_injective_antitone_of_tendsto_cofinite hnu_nn hnu_lim
  let B : HilbertBasis (s × s) ℂ (L2QQ Q) := HilbertBasis.prod bC (hilbertBasisStar bC)
  have hB_term (p : s × s) : ⟪B p, spectralDensityKernel P 0⟫_ℂ • B p =
      if p.1 = p.2 then (nu p.1 : ℂ) • tensorKernel (bC p.1) (bC p.1) else 0 := by
    rcases p with ⟨i, j⟩
    have hBp : B (i, j) = tensorKernel (bC i) (bC j) := by
      rw [HilbertBasis.prod_apply, hilbertBasisStar_apply, tensorKernel_def]
    have hinn : ⟪B (i, j), spectralDensityKernel P 0⟫_ℂ = (nu j : ℂ) * ⟪bC i, bC j⟫_ℂ := by
      rw [hBp, ← inner_kernelCLM, show kernelCLM (spectralDensityKernel P 0) (bC j) = T0 (bC j)
        from rfl, hT0_b j, inner_smul_right]
    dsimp only; split_ifs with hp
    · subst hp; rw [hinn, inner_self_eq_norm_sq_to_K, bC.orthonormal.1 i, hBp]; simp
    · rw [hinn, bC.orthonormal.2 hp, mul_zero, zero_smul]
  have hdiag_inj : Function.Injective (fun i : s ↦ (i, i)) :=
    fun _ _ hij ↦ (Prod.ext_iff.mp hij).1
  have hB_repr : HasSum (fun p : s × s ↦ ⟪B p, spectralDensityKernel P 0⟫_ℂ • B p)
      (spectralDensityKernel P 0) := by
    simpa only [HilbertBasis.repr_apply_apply] using B.hasSum_repr (spectralDensityKernel P 0)
  have hsum_s : HasSum (fun i : s ↦ (nu i : ℂ) • tensorKernel (bC i) (bC i))
      (spectralDensityKernel P 0) := by
    refine ((hdiag_inj.hasSum_iff (f := fun p : s × s ↦ ⟪B p, spectralDensityKernel P 0⟫_ℂ • B p)
      fun p hp ↦ ?_).mpr hB_repr).congr_fun fun i ↦ by simp [hB_term (i, i)]
    have hne : p.1 ≠ p.2 := fun heq ↦ hp ⟨p.1, Prod.ext rfl heq⟩
    simp [hB_term p, hne]
  have hsum_K : HasSum (fun m : ℕ ↦ (nu (idx m) : ℂ) •
      tensorKernel (bC (idx m)) (bC (idx m))) (spectralDensityKernel P 0) :=
    (hidx_inj.hasSum_iff (f := fun i : s ↦ (nu i : ℂ) • tensorKernel (bC i) (bC i)) fun i hi ↦ by
      have hri : nu i = 0 := le_antisymm (le_of_not_gt fun hp ↦ hi (hJ_sub hp)) (hnu_nn i)
      simp [hri]).mpr hsum_s
  have hsum_Op : HasSum (fun m : ℕ ↦ (nu (idx m) : ℂ) •
      kernelCLM (tensorKernel (bC (idx m)) (bC (idx m)))) T0 :=
    (hsum_K.mapL (kernelCLMMap (Q := Q))).congr_fun fun m ↦ by
      rw [kernelCLMMap_apply, kernelCLM_smul]
  have heq (m : ℕ) : nu (idx m) = opEigval P m 0 :=
    eigval_eq_singularValue_of_hasSum' (fun m ↦ hnu_nn (idx m)) hanti
      (bC.orthonormal.comp idx hidx_inj) hsum_Op m
  refine ⟨fun m ↦ bC (idx m), bC.orthonormal.comp idx hidx_inj,
    fun m ↦ by dsimp only; rw [hbC_coe (idx m), hstar_toC],
    fun m _ ↦ by rw [hT0_b (idx m), heq m]⟩

/-- **Hermitian measurable spectral decomposition**: for a real-valued
process on an infinite-dimensional $L^2(\mathcal{Q})$ with real mean and Assumption 1, there
exists a measurable `SpectralDecomposition P` satisfying $\varphi^{\dagger}_{m+1}(-\theta) =
\overline{\varphi^{\dagger}_{m+1}(\theta)}$ for all $m \in \mathbb{N}$ and $\theta \in
\mathbb{R}$. -/
theorem exists_hermitian_spectralDecomposition {P : L2QProcess Q Ω μ}
    (hdim : ¬ FiniteDimensional ℂ (L2Q Q)) (hP : SummableAutocovKernel P)
    (hreal : IsRealValuedProcess P) (hmean : star P.mean = P.mean) :
    ∃ D : SpectralDecomposition P, ∀ m θ, D.eigfun m (-θ) = star (D.eigfun m θ) := by
  obtain ⟨ψ, hψ_orth, hψ_eig, hψ_meas⟩ := exists_measurable_eigfun_on hdim hP
    (S := Set.Ioc (0 : ℝ) Real.pi) measurableSet_Ioc
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
  obtain ⟨φ₀, hφ₀_orth, hφ₀_star, hφ₀_eig⟩ :=
    exists_orthonormal_real_eigfun_at_zero hdim hP hreal hmean
  let φ : ℕ → ℝ → L2Q Q := fun m θ ↦
    if 0 < θ then ψ m θ else if θ = 0 then φ₀ m else star (ψ m (-θ))
  have hherm (m : ℕ) (θ : ℝ) : φ m (-θ) = star (φ m θ) := by
    rcases lt_trichotomy θ 0 with hlt | rfl | hgt
    · simp [φ, neg_pos.mpr hlt, not_lt.mpr hlt.le, hlt.ne, star_star]
    · simp [φ, hφ₀_star m]
    · simp [φ, not_lt.mpr (neg_nonpos.mpr hgt.le), neg_ne_zero.mpr hgt.ne', hgt]
  have horth (θ : ℝ) : Orthonormal ℂ (fun m ↦ φ m θ) := by
    rcases lt_trichotomy θ 0 with hlt | rfl | hgt
    · simp only [φ, not_lt.mpr hlt.le, ↓reduceIte, hlt.ne]
      refine orthonormal_iff_ite.mpr fun m n ↦ ?_
      rw [inner_star_star, orthonormal_iff_ite.mp (hψ_orth (-θ))]
      by_cases hmn : m = n <;> simp [hmn, Ne.symm]
    · simpa [φ] using hφ₀_orth
    · simpa [φ, hgt] using hψ_orth θ
  have heig (m : ℕ) (θ : ℝ) (hpos : 0 < opEigval P m θ) :
      spectralDensityOp P θ (φ m θ) = (opEigval P m θ : ℂ) • φ m θ := by
    rcases lt_trichotomy θ 0 with hlt | rfl | hgt
    · simp only [φ, not_lt.mpr hlt.le, ↓reduceIte, hlt.ne]
      have hpos' : 0 < opEigval P m (-θ) := by rwa [opEigval_neg hP hreal hmean]
      have hs := spectralDensityOp_neg_star hP hreal hmean (-θ) (ψ m (-θ))
      rw [neg_neg] at hs
      rw [hs, hψ_eig m (-θ) hpos', star_smul, RCLike.star_def, Complex.conj_ofReal,
        opEigval_neg hP hreal hmean]
    · simpa [φ] using hφ₀_eig m hpos
    · simpa [φ, hgt] using hψ_eig m θ hpos
  have hmeas (m : ℕ) :
      AEStronglyMeasurable (φ m) (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := by
    have hsplit : Set.Icc (-Real.pi) Real.pi =
        Set.Ico (-Real.pi) 0 ∪ ({0} ∪ Set.Ioc 0 Real.pi) := by
      ext θ; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico, Set.mem_singleton_iff,
        Set.mem_Ioc]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
      · rcases lt_trichotomy θ 0 with h | rfl | h
        exacts [Or.inl ⟨h1, h⟩, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨h, h2⟩)]
      · rintro (⟨h1, h2⟩ | rfl | ⟨h1, h2⟩) <;>
          exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hae_pos : AEStronglyMeasurable (φ m) (volume.restrict (Set.Ioc 0 Real.pi)) :=
      (hψ_meas m).congr (ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦ by simp [φ, hθ.1])
    have hae_zero : AEStronglyMeasurable (φ m) (volume.restrict ({0} : Set ℝ)) := by
      rw [show (volume.restrict ({0} : Set ℝ)) = 0 from Measure.restrict_eq_zero.mpr (by simp)]
      exact aestronglyMeasurable_zero_measure _
    have hae_neg : AEStronglyMeasurable (φ m) (volume.restrict (Set.Ico (-Real.pi) 0)) := by
      have hmp : MeasurePreserving Neg.neg (volume.restrict (Set.Ico (-Real.pi) 0))
          (volume.restrict (Set.Ioc 0 Real.pi)) := by
        have h1 : Neg.neg ⁻¹' Set.Ioc (0 : ℝ) Real.pi = Set.Ico (-Real.pi) 0 := by
          ext θ; exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩,
            fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
        rw [← h1]
        exact (Measure.measurePreserving_neg volume).restrict_preimage measurableSet_Ioc
      exact ((starL' ℝ (A := L2Q Q)).continuous.comp_aestronglyMeasurable
        ((hψ_meas m).comp_measurePreserving hmp)).congr
        (ae_restrict_of_forall_mem measurableSet_Ico fun θ hθ ↦ by
          simp [φ, not_lt.mpr hθ.2.le, hθ.2.ne])
    rw [hsplit, aestronglyMeasurable_union_iff, aestronglyMeasurable_union_iff]
    exact ⟨hae_neg, hae_zero, hae_pos⟩
  have hsumK (θ : ℝ) : HasSum
      (fun m ↦ (opEigval P m θ : ℂ) • tensorKernel (φ m θ) (φ m θ))
      (spectralDensityKernel P θ) :=
    hasSum_kernel_of_orthonormal_eigfun hdim hP θ (horth θ) (heig · θ)
  exact ⟨⟨opEigval P, φ, opEigval_nonneg P, opEigval_antitone P, horth, hsumK,
    fun θ ↦ ((hsumK θ).mapL (kernelCLMMap (Q := Q))).congr_fun fun m ↦ by
      rw [kernelCLMMap_apply, kernelCLM_smul], hmeas⟩, hherm⟩

/-- **Remark 3.1**: if $\varphi^{\dagger}_{m+1}(-\theta) =
\overline{\varphi^{\dagger}_{m+1}(\theta)}$ for almost every $\theta \in [-\pi, \pi]$, then the
filter coefficients $\varphi_{m+1, h}$ (Eq. (C.3)) are real-valued
($\overline{\varphi_{m+1, h}} = \varphi_{m+1, h}$). -/
theorem star_freqEigenCoeffs_of_hermitian_ae {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (m : ℕ)
    (hherm : ∀ᵐ θ ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      D.eigfun m (-θ) = star (D.eigfun m θ)) (h : ℤ) :
    star (freqEigenCoeffs D m h) = freqEigenCoeffs D m h := by
  rw [freqEigenCoeffs_def]
  have hint : IntervalIntegrable
      (fun θ : ℝ ↦ Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) • D.eigfun m θ)
      volume (-Real.pi) Real.pi := by
    have hint1 : Integrable (D.eigfun m) (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
      (MemLp.of_bound (p := 2) ((D.aestronglyMeasurable_eigfun m).mono_set
        Set.Ioc_subset_Icc_self) 1
        (Eventually.of_forall fun θ ↦ (D.norm_eigfun m θ).le)).integrable (by norm_num)
    have hint2 : Integrable
        (fun θ : ℝ ↦ Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) • D.eigfun m θ)
        (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
      refine hint1.bdd_smul 1 (by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I))).aestronglyMeasurable
        (Eventually.of_forall fun θ ↦ ?_)
      rw [Complex.norm_exp, show (-((h : ℂ) * (θ : ℂ) * Complex.I)).re = 0 by
        simp [Complex.mul_re, Complex.I_re, Complex.I_im], Real.exp_zero]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).mpr hint2
  have hstar_comm := (starL' ℝ (A := L2Q Q)).toContinuousLinearMap.intervalIntegral_comp_comm hint
  rw [star_smul, RCLike.star_def, map_inv₀, Complex.conj_ofReal]
  congr 1
  change (starL' ℝ (A := L2Q Q)).toContinuousLinearMap (∫ θ in (-Real.pi)..Real.pi, _) = _
  rw [← hstar_comm]
  have hneg := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
    (fun θ ↦ (starL' ℝ (A := L2Q Q)).toContinuousLinearMap
      (Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) • D.eigfun m θ))
  rw [neg_neg] at hneg; rw [← hneg]
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  have hae_neg : ∀ᵐ θ ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      D.eigfun m (-θ) = star (D.eigfun m θ) ∧ D.eigfun m θ = star (D.eigfun m (-θ)) := by
    have hmp : MeasurePreserving Neg.neg (volume.restrict (Set.Ioc (-Real.pi) Real.pi))
        (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
      have hae : Set.Ioc (-Real.pi) Real.pi =ᵐ[volume]
          (Neg.neg ⁻¹' Set.Ioc (-Real.pi) Real.pi) := by
        have hpre : (Neg.neg ⁻¹' Set.Ioc (-Real.pi) Real.pi) = Set.Ico (-Real.pi) Real.pi := by
          ext θ; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
          constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
        rw [hpre]; exact Ico_ae_eq_Ioc.symm
      nth_rw 1 [Measure.restrict_congr_set hae]
      exact (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
        measurableSet_Ioc
    have hherm' := hmp.quasiMeasurePreserving.ae hherm
    filter_upwards [hherm, hherm'] with θ h1 h2
    exact ⟨h1, by simpa only [neg_neg] using h2⟩
  refine integral_congr_ae (hae_neg.mono fun θ ⟨_, h2⟩ ↦ ?_)
  change star (Complex.exp (-((h : ℂ) * ((-θ : ℝ) : ℂ) * Complex.I)) • D.eigfun m (-θ)) = _
  rw [star_smul, ← h2]; congr 1
  rw [RCLike.star_def, ← Complex.exp_conj, map_neg, map_mul, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_neg, ← Complex.ofReal_intCast, Complex.conj_ofReal]
  congr 1; ring

/-- **Remark 1**: if $\varphi^{\dagger}_{m+1}(-\theta) =
\overline{\varphi^{\dagger}_{m+1}(\theta)}$ for all $\theta \in \mathbb{R}$, then
$\overline{\varphi_{m+1, h}} = \varphi_{m+1, h}$. -/
theorem star_freqEigenCoeffs_of_hermitian {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (m : ℕ) (hherm : ∀ θ, D.eigfun m (-θ) = star (D.eigfun m θ))
    (h : ℤ) : star (freqEigenCoeffs D m h) = freqEigenCoeffs D m h :=
  star_freqEigenCoeffs_of_hermitian_ae D m (Eventually.of_forall hherm) h

/-- **Remark 1**: when $X_t$ and $\varphi_{m+1, h}$ are real-valued, the
truncated dynamic FPC scores $Y_{m+1, t}^{(L)}(\omega)$ are real-valued. -/
theorem star_partialFPCScore_of_real {P : L2QProcess Q Ω μ} {D : SpectralDecomposition P}
    (hreal : IsRealValuedProcess P) {m : ℕ}
    (hφ : ∀ h : ℤ, star (freqEigenCoeffs D m h) = freqEigenCoeffs D m h)
    (L : ℕ) (t : ℤ) (ω : Ω) :
    star (partialFPCScore P D L m t ω) = partialFPCScore P D L m t ω := by
  rw [partialFPCScore_def, star_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [star_l2Inner, l2Inner_def, l2Inner_def]
  conv_lhs => rw [← hreal (t - h) ω, ← hφ h]
  exact inner_star_star (P.X (t - h) ω) (freqEigenCoeffs D m h)

/-- **Remark 1**: when $X_t$ and $\varphi_{m+1, h}$ are real-valued, the
series dynamic FPC score `fpcScore P D m t ω` is real-valued. -/
theorem star_fpcScore_of_real {P : L2QProcess Q Ω μ} {D : SpectralDecomposition P}
    (hreal : IsRealValuedProcess P) {m : ℕ}
    (hφ : ∀ h : ℤ, star (freqEigenCoeffs D m h) = freqEigenCoeffs D m h)
    (t : ℤ) (ω : Ω) :
    star (fpcScore P D m t ω) = fpcScore P D m t ω := by
  rw [fpcScore_def]
  have hterm (h : ℤ) : star (l2Inner (P.X (t - h) ω) (freqEigenCoeffs D m h)) =
      l2Inner (P.X (t - h) ω) (freqEigenCoeffs D m h) := by
    rw [star_l2Inner, l2Inner_def, l2Inner_def]
    conv_lhs => rw [← hreal (t - h) ω, ← hφ h]
    exact inner_star_star (P.X (t - h) ω) (freqEigenCoeffs D m h)
  change Complex.conjCLE (∑' h : ℤ, l2Inner (P.X (t - h) ω) (freqEigenCoeffs D m h)) = _
  rw [Complex.conjCLE.map_tsum]; exact tsum_congr hterm

/-- **Remark 1**: for any `DynamicFPCRepresentation P D`, when $X_t$ and
$\varphi_{m+1, h}$ are real-valued, the score process $Y_{m+1, t}(\omega)$ is $\mu$-almost
everywhere real-valued. -/
theorem ae_star_score_eq_of_real {P : L2QProcess Q Ω μ} {D : SpectralDecomposition P}
    (FPC : DynamicFPCRepresentation P D) (hreal : IsRealValuedProcess P) {m : ℕ}
    (hφ : ∀ h : ℤ, star (freqEigenCoeffs D m h) = freqEigenCoeffs D m h) (t : ℤ) :
    ∀ᵐ ω ∂μ, star (FPC.score m t ω) = FPC.score m t ω := by
  let g : Ω → ℂ := fun ω ↦ star (FPC.score m t ω) - FPC.score m t ω
  have hg_sq : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ :=
    ((Complex.conjCLE.toContinuousLinearMap.comp_memLp' (FPC.memLp_score m t)).sub
      (FPC.memLp_score m t)).integrable_norm_pow two_ne_zero
  have hint_le (L : ℕ) : ∫ ω, ‖g ω‖ ^ 2 ∂μ ≤
      4 * ∫ ω, ‖partialFPCScore P D L m t ω - FPC.score m t ω‖ ^ 2 ∂μ := by
    have hpt (ω : Ω) :
        ‖g ω‖ ^ 2 ≤ 4 * ‖partialFPCScore P D L m t ω - FPC.score m t ω‖ ^ 2 := by
      have hid : g ω = star (FPC.score m t ω - partialFPCScore P D L m t ω) -
          (FPC.score m t ω - partialFPCScore P D L m t ω) := by
        simp only [g, star_sub, star_partialFPCScore_of_real hreal hφ]; abel
      have hnorm : ‖g ω‖ ≤ 2 * ‖partialFPCScore P D L m t ω - FPC.score m t ω‖ := by
        calc ‖g ω‖
            ≤ ‖star (FPC.score m t ω - partialFPCScore P D L m t ω)‖ +
                ‖FPC.score m t ω - partialFPCScore P D L m t ω‖ := hid ▸ norm_sub_le _ _
          _ = 2 * ‖partialFPCScore P D L m t ω - FPC.score m t ω‖ := by
              rw [norm_star, norm_sub_rev]; ring
      nlinarith [norm_nonneg (g ω), norm_nonneg (partialFPCScore P D L m t ω - FPC.score m t ω)]
    have hrhs_int :
        Integrable (fun ω ↦ ‖partialFPCScore P D L m t ω - FPC.score m t ω‖ ^ 2) μ := by
      have hp_mem : MemLp (partialFPCScore P D L m t) 2 μ := by
        rw [funext (partialFPCScore_def P D L m t)]
        refine MeasureTheory.memLp_finsetSum (Finset.Icc (-(L : ℤ)) (L : ℤ)) fun h _ ↦ ?_
        have hfn : (fun ω ↦ l2Inner (P.X (t - h) ω) (freqEigenCoeffs D m h)) =
            (innerSL ℂ (freqEigenCoeffs D m h)) ∘ P.X (t - h) := funext fun ω ↦ by
          simp [l2Inner_def]
        rw [hfn]; exact (innerSL ℂ (freqEigenCoeffs D m h)).comp_memLp' (P.memLp_X (t - h))
      exact (hp_mem.sub (FPC.memLp_score m t)).integrable_norm_pow two_ne_zero
    rw [← integral_const_mul]
    exact integral_mono hg_sq (hrhs_int.const_mul 4) hpt
  have hlim : Tendsto (fun L : ℕ ↦
      4 * ∫ ω, ‖partialFPCScore P D L m t ω - FPC.score m t ω‖ ^ 2 ∂μ) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (4 : ℝ))).mul (FPC.tendsto_score m t)
  have hae0 : ∀ᵐ ω ∂μ, ‖g ω‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hg_sq).mp
      (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hint_le)
        (integral_nonneg fun _ ↦ sq_nonneg _))
  filter_upwards [hae0] with ω hω
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))

end MeasurableSpectralDecomposition

end Papers.arxiv_2601_00284
