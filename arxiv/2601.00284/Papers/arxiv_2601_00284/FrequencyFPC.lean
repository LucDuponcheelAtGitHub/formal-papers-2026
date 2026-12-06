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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2601_00284.SpectralProcess
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Frequency-Domain Functional Principal Components Analysis

Formalizes Section 2 and Appendix B of Neda Mohammadi, Soham Sarkar, and
Piotr Kokoszka, *"Deep learning estimation of the spectral density of functional time series on
large domains"* (`arXiv:2601.00284v1`).

## Main declarations

* `SpectralDecomposition`, `exists_pointwise_spectralDecomposition`,
  `truncatedSpectralDensityKernel`: spectral expansion (Eq. (2.4), Eq. (C.1)) and
  rank-$M$ kernel truncation $f_M^X(\theta)$.
* `freqEigenCoeffs`, `IsFourierTransformable`, `isFourierTransformable_of_finiteSupport`,
  `isFourierTransformable_freqEigenCoeffs`: filter coefficients $\varphi_{m,h}$
  (Eq. (C.3)), Definition 2.1, and completeness (Eq. (2.5)).
* `partialFPCScore`, `fpcScore`, `DynamicFPCRepresentation`,
  `dynamicFPCRepresentationOfConstEigfun`: dynamic FPC scores $Y_{m,t}$ and mean-square
  inversion (Eq. (2.6), Eq. (C.4)).
* `BoundedNonnegMultiplierOn`, `BoundedNonnegMultiplier`, `BoundedNonnegMultiplier.nonneg`,
  `BoundedNonnegMultiplier.bddAbove`, `boundedNonnegMultiplierOn_range_of_boundedNonnegMultiplier`:
  classes $\mathcal{A}_{\mathbb{D}}$ and $\mathcal{A}$ (Eq. (2.8)).
* `eigval_le_norm_spectralDensityOp`, `continuous_eigval`, `eigval_periodic`, `eigval_neg`,
  `boundedNonnegMultiplier_eigval`, `hasSum_integral_eigval`,
  `exists_integral_norm_spectralDensityKernel_sub_truncated_lt`:
  Lemma 2.1, Lemma B.1, and Lemma B.2.

## Source correspondence

* `spectral_NN.tex` (lines 354–430, 616–627, 1242–1315):
  Eq. (2.4), Eq. (C.1), Eq. (C.3), Eq. (C.2), Eq. (2.5),
  Definition 2.1, Eq. (2.7), Eq. (2.6), Eq. (C.4), Eq. (2.8),
  Lemma 2.1, Lemma B.1, Lemma B.2, Remark 3.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_00284

open MeasureTheory Complex Filter
open scoped InnerProductSpace ENNReal NNReal Topology BigOperators

/-! ### Section 1: Spectral Decomposition of $f^X(\theta)$ and $F^X(\theta)$ -/

section SpectralDecompositionSection

variable {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Spectral decomposition (Eq. (2.4), Eq. (C.1)) of $f^X(\theta)$ and
$F^X(\theta)$. The index `m : ℕ` is `0`-based, representing the paper's $1$-indexed pair
$(\lambda_{m+1}(\theta), \varphi^{\dagger}_{m+1}(\theta))$ ($m + 1 \ge 1$) in antitone eigenvalue
order. -/
structure SpectralDecomposition (P : L2QProcess Q Ω μ) where
  /-- Non-negative eigenvalue $\lambda_{m+1}(\theta)$ (`0`-indexed by `m : ℕ`). -/
  eigval : ℕ → ℝ → ℝ
  /-- Orthonormal eigenfunction $\varphi^{\dagger}_{m+1}(\theta) \in L^2(\mathcal{Q})$. -/
  eigfun : ℕ → ℝ → L2Q Q
  eigval_nonneg : ∀ m θ, 0 ≤ eigval m θ
  eigval_antitone : ∀ θ, Antitone (fun m ↦ eigval m θ)
  orthonormal_eigfun : ∀ θ, Orthonormal ℂ (fun m ↦ eigfun m θ)
  hasSum_kernel : ∀ θ, HasSum
    (fun m ↦ (eigval m θ : ℂ) • tensorKernel (eigfun m θ) (eigfun m θ))
    (spectralDensityKernel P θ)
  hasSum_op : ∀ θ, HasSum
    (fun m ↦ (eigval m θ : ℂ) • kernelCLM (tensorKernel (eigfun m θ) (eigfun m θ)))
    (spectralDensityOp P θ)
  aestronglyMeasurable_eigfun : ∀ m,
    AEStronglyMeasurable (eigfun m) (volume.restrict (Set.Icc (-Real.pi) Real.pi))

/-- Rank-$M$ truncated spectral density kernel $f_M^X(\theta)$. -/
noncomputable def truncatedSpectralDensityKernel {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (M : ℕ) (θ : ℝ) : L2QQ Q :=
  ∑ m ∈ Finset.range M, (D.eigval m θ : ℂ) • tensorKernel (D.eigfun m θ) (D.eigfun m θ)

theorem truncatedSpectralDensityKernel_def {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (M : ℕ) (θ : ℝ) :
    truncatedSpectralDensityKernel D M θ =
      ∑ m ∈ Finset.range M,
        (D.eigval m θ : ℂ) • tensorKernel (D.eigfun m θ) (D.eigfun m θ) := by rfl

@[simp]
theorem truncatedSpectralDensityKernel_zero {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (θ : ℝ) : truncatedSpectralDensityKernel D 0 θ = 0 := by
  simp [truncatedSpectralDensityKernel_def D]

@[simp]
theorem SpectralDecomposition.norm_eigfun {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (m : ℕ) (θ : ℝ) : ‖D.eigfun m θ‖ = 1 :=
  (D.orthonormal_eigfun θ).1 m

theorem SpectralDecomposition.inner_eigfun_eq_zero {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) {m n : ℕ} (hmn : m ≠ n) (θ : ℝ) :
    ⟪D.eigfun m θ, D.eigfun n θ⟫_ℂ = 0 := (D.orthonormal_eigfun θ).2 hmn

theorem SpectralDecomposition.l2Inner_eigfun_eq_zero {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) {m n : ℕ} (hmn : m ≠ n) (θ : ℝ) :
    l2Inner (D.eigfun m θ) (D.eigfun n θ) = 0 := (D.orthonormal_eigfun θ).2 hmn.symm

private theorem op_eigfun_of_hasSum {T : L2Q Q →L[ℂ] L2Q Q} {lam : ℕ → ℝ} {phi : ℕ → L2Q Q}
    (horth : Orthonormal ℂ phi)
    (hsum : HasSum (fun m ↦ (lam m : ℂ) • kernelCLM (tensorKernel (phi m) (phi m))) T) (m : ℕ) :
    T (phi m) = (lam m : ℂ) • phi m := by
  have happ := hsum.mapL (ContinuousLinearMap.apply ℂ (L2Q Q) (phi m))
  refine happ.unique ((hasSum_ite_eq m ((lam m : ℂ) • phi m)).congr_fun fun k ↦ ?_)
  simp only [ContinuousLinearMap.apply_apply, smul_apply, kernelCLM_tensorKernel]
  by_cases hkm : k = m
  · subst hkm; simp [l2Inner_self, horth.1 k]
  · simp [hkm, l2Inner_def, horth.2 hkm]

/-- Eigenfunction identity $F^X(\theta) \varphi^{\dagger}_{m+1}(\theta) = \lambda_{m+1}(\theta)
\varphi^{\dagger}_{m+1}(\theta)$. -/
theorem SpectralDecomposition.spectralDensityOp_eigfun {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (m : ℕ) (θ : ℝ) :
    spectralDensityOp P θ (D.eigfun m θ) = (D.eigval m θ : ℂ) • D.eigfun m θ :=
  op_eigfun_of_hasSum (D.orthonormal_eigfun θ) (D.hasSum_op θ) m

theorem SpectralDecomposition.l2Inner_spectralDensityOp_eigfun {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (m : ℕ) (θ : ℝ) :
    l2Inner (spectralDensityOp P θ (D.eigfun m θ)) (D.eigfun m θ) = (D.eigval m θ : ℂ) := by
  rw [D.spectralDensityOp_eigfun, l2Inner_smul_left, l2Inner_self, D.norm_eigfun]; simp

private theorem eigval_eq_singularValue_of_hasSum {T : L2Q Q →L[ℂ] L2Q Q} {lam : ℕ → ℝ}
    {phi : ℕ → L2Q Q} (hnn : ∀ m, 0 ≤ lam m) (hanti : Antitone lam) (horth : Orthonormal ℂ phi)
    (hsum : HasSum (fun m ↦ (lam m : ℂ) • kernelCLM (tensorKernel (phi m) (phi m))) T) (m : ℕ) :
    lam m = (T.singularValue m : ℝ) := by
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
      rw [map_smul, show T (v i) = (lam i.1 : ℂ) • v i from
        op_eigfun_of_hasSum horth hsum i.1, smul_smul]
    have hT_orth : Pairwise fun i j : Fin (m + 1) ↦
        ⟪(c i * (lam i.1 : ℂ)) • v i, (c j * (lam j.1 : ℂ)) • v j⟫_ℂ = 0 :=
      fun i j hij ↦ by simp [inner_smul_left, inner_smul_right, hv.2 hij]
    have hsq : (lam m * ‖∑ i, c i • v i‖) ^ 2 ≤ ‖T (∑ i, c i • v i)‖ ^ 2 := by
      rw [mul_pow, hTx, TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero
          (hx_orth.set_pairwise _),
        TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero
          (hT_orth.set_pairwise _), Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_smul, norm_smul, hv.1 i, mul_one, mul_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hnn i.1), mul_pow, mul_comm (‖c i‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hnn m) (hanti (Nat.le_of_lt_succ i.2)) 2) (sq_nonneg _)
    exact (pow_le_pow_iff_left₀ (mul_nonneg (hnn m) (norm_nonneg _))
      (norm_nonneg _) two_ne_zero).mp hsq
  · let R : L2Q Q →L[ℂ] L2Q Q := ∑ k ∈ Finset.range m,
      (lam k : ℂ) • kernelCLM (tensorKernel (phi k) (phi k))
    let S : Finset (L2Q Q) := (Finset.range m).image phi
    have hR_rank : R.rank ≤ m := by
      have hrange : LinearMap.range (R : L2Q Q →ₗ[ℂ] L2Q Q) ≤
          Submodule.span ℂ (S : Set (L2Q Q)) := by
        rintro _ ⟨g, rfl⟩; change R g ∈ Submodule.span ℂ (S : Set (L2Q Q))
        simp only [R, sum_apply, smul_apply, kernelCLM_tensorKernel, smul_smul]
        exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
          (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk)))
      exact (Submodule.rank_mono hrange).trans ((rank_span_finset_le S).trans
        (Nat.cast_le.mpr (Finset.card_image_le.trans (by simp))))
    have htail_op := (hasSum_nat_add_iff' m).mpr hsum
    have hnorm_sub : ‖T - R‖ ≤ lam m := by
      refine ContinuousLinearMap.opNorm_le_bound _ (hnn m) fun g ↦ ?_
      have hg_sum : HasSum (fun j : ℕ ↦ ((lam (j + m) : ℂ) *
            l2Inner g (phi (j + m))) • phi (j + m)) ((T - R) g) :=
        (htail_op.mapL (ContinuousLinearMap.apply ℂ (L2Q Q) g)).congr_fun fun j ↦ by
          rw [ContinuousLinearMap.apply_apply, smul_apply, kernelCLM_tensorKernel, mul_smul]
      have hg_orth : Pairwise fun i j : ℕ ↦
          ⟪((lam (i + m) : ℂ) * l2Inner g (phi (i + m))) • phi (i + m),
           ((lam (j + m) : ℂ) * l2Inner g (phi (j + m))) • phi (j + m)⟫_ℂ = 0 :=
        fun i j hij ↦ by
          simp [inner_smul_left, inner_smul_right,
            horth.2 (fun h ↦ hij (Nat.add_right_cancel h))]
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
          _ ≤ (lam m) ^ 2 * ‖g‖ ^ 2 := by
              gcongr; exact horth.sum_inner_products_le _
      exact (pow_le_pow_iff_left₀ (norm_nonneg _)
        (mul_nonneg (hnn m) (norm_nonneg _)) two_ne_zero).mp hsq
    exact (NNReal.coe_le_coe.mpr (T.singularValue_le_nnnorm_sub hR_rank)).trans hnorm_sub

/-- Identification of $\lambda_{m+1}(\theta)$ with the $m$-th singular value of $F^X(\theta)$. -/
theorem SpectralDecomposition.eigval_eq_singularValue {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (m : ℕ) (θ : ℝ) :
    D.eigval m θ = ((spectralDensityOp P θ).singularValue m : ℝ) :=
  eigval_eq_singularValue_of_hasSum (fun k ↦ D.eigval_nonneg k θ) (D.eigval_antitone θ)
    (D.orthonormal_eigfun θ) (D.hasSum_op θ) m

private noncomputable def maxOutsideStep {α : Type*} [Infinite α] {r : α → ℝ}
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
    (maxOutsideStep hr₀ hr (Finset.univ.image fun j : Fin k ↦ ih j.1 j.2)).1
  let S : ℕ → Finset α := fun k ↦ Finset.univ.image fun j : Fin k ↦ idx j.1
  have h_eq (k : ℕ) : idx k = (maxOutsideStep hr₀ hr (S k)).1 := by
    conv_lhs => unfold idx; rw [Nat.strongRecOn]
    rw [WellFounded.fix_eq]; rfl
  have h_not (k : ℕ) : idx k ∉ S k := h_eq k ▸ (maxOutsideStep hr₀ hr (S k)).2.1
  have h_max (k : ℕ) {a : α} (ha : a ∉ S k) : r a ≤ r (idx k) :=
    h_eq k ▸ (maxOutsideStep hr₀ hr (S k)).2.2 a ha
  have hinj : Function.Injective idx := fun m₁ m₂ heq ↦ by
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact (h_not m₂ (heq ▸ Finset.mem_image.mpr ⟨⟨m₁, hlt⟩, Finset.mem_univ _, rfl⟩)).elim
    · rfl
    · exact (h_not m₁ (heq.symm ▸ Finset.mem_image.mpr ⟨⟨m₂, hgt⟩, Finset.mem_univ _, rfl⟩)).elim
  have hanti : Antitone (r ∘ idx) := antitone_nat_of_succ_le fun k ↦
    h_max k fun hm ↦ by obtain ⟨⟨j, hj⟩, -, hji⟩ := Finset.mem_image.mp hm; have := hinj hji; omega
  refine ⟨idx, hinj, fun a (ha : 0 < r a) ↦ ?_, hanti⟩
  by_contra hnr
  have hlim : Tendsto (r ∘ idx) atTop (nhds 0) :=
    hr.comp (Nat.cofinite_eq_atTop ▸ hinj.tendsto_cofinite)
  refine ha.not_ge (ge_of_tendsto hlim (Eventually.of_forall fun k ↦ h_max k fun hm ↦ ?_))
  obtain ⟨j, -, hji⟩ := Finset.mem_image.mp hm
  exact hnr ⟨j.1, hji⟩

/-- **Pointwise Spectral Decomposition (Eq. (2.4), Eq. (C.1))**: under
`SummableAutocovKernel P` on an infinite-dimensional $L^2(\mathcal{Q})$, at every $\theta \in
\mathbb{R}$ the spectral density kernel $f^X(\theta)$ and operator $F^X(\theta)$ admit an
orthonormal series expansion with non-negative antitone eigenvalues. -/
theorem exists_pointwise_spectralDecomposition {P : L2QProcess Q Ω μ}
    (hdim : ¬ FiniteDimensional ℂ (L2Q Q)) (hP : SummableAutocovKernel P) (θ : ℝ) :
    ∃ (lam : ℕ → ℝ) (phi : ℕ → L2Q Q),
      (∀ m, 0 ≤ lam m) ∧ Antitone lam ∧ Orthonormal ℂ phi ∧
      HasSum (fun m ↦ (lam m : ℂ) • tensorKernel (phi m) (phi m)) (spectralDensityKernel P θ) ∧
      HasSum (fun m ↦ (lam m : ℂ) • kernelCLM (tensorKernel (phi m) (phi m)))
        (spectralDensityOp P θ) := by
  classical
  set K := spectralDensityKernel P θ
  set T := spectralDensityOp P θ
  have hTc : IsCompactOperator T := isCompactOperator_kernelCLM K
  have hsa : IsSelfAdjointKernel K := isSelfAdjointKernel_spectralDensityKernel hP θ
  have hnn : IsNonnegDefiniteKernel K := isNonnegDefiniteKernel_spectralDensityKernel hP θ
  obtain ⟨s, b, nu, hb_coe, hev⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
    hTc (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa)
  have hTb (i : s) : T (b i) = nu i • b i := hb_coe ▸ Module.End.mem_eigenspace_iff.mp (hev i).1
  let r : s → ℝ := fun i ↦ (nu i).re
  have hr_eq (i : s) : nu i = (r i : ℂ) := by
    have hl2 : l2Inner (T (b i)) (b i) = nu i := by
      rw [hTb i, l2Inner_smul_left, l2Inner_self, b.orthonormal.1 i]; simp
    exact Complex.ext rfl (by rw [← hl2, Complex.ofReal_im]; exact hsa.l2Inner_self_im_eq_zero _)
  have hr_nonneg (i : s) : 0 ≤ r i := by
    have hl2 : (l2Inner (T (b i)) (b i)).re = r i := by
      rw [hTb i, l2Inner_smul_left, l2Inner_self, b.orthonormal.1 i]; simp [r]
    exact hl2 ▸ hnn.2 (b i)
  have hr_lim : Tendsto r cofinite (nhds 0) := by
    have hr_norm (i : s) : ‖T (b i)‖ = r i := by
      rw [hTb i, hr_eq i, norm_smul, b.orthonormal.1 i, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hr_nonneg i)]
    simpa only [hr_norm] using b.orthonormal.tendsto_norm_apply_cofinite hTc
  let B : HilbertBasis (s × s) ℂ (L2QQ Q) := HilbertBasis.prod b (hilbertBasisStar b)
  have hB_repr : HasSum (fun p : s × s ↦ ⟪B p, K⟫_ℂ • B p) K := by
    simpa only [HilbertBasis.repr_apply_apply] using B.hasSum_repr K
  have hB_term (p : s × s) : ⟪B p, K⟫_ℂ • B p =
      if p.1 = p.2 then (r p.1 : ℂ) • tensorKernel (b p.1) (b p.1) else 0 := by
    rcases p with ⟨i, j⟩
    have hBp : B (i, j) = tensorKernel (b i) (b j) := by
      rw [HilbertBasis.prod_apply, hilbertBasisStar_apply, tensorKernel_def]
    have hinn : ⟪B (i, j), K⟫_ℂ = (r j : ℂ) * ⟪b i, b j⟫_ℂ := by
      rw [hBp, ← inner_kernelCLM, show kernelCLM K (b j) = T (b j) from rfl, hTb j,
        hr_eq j, inner_smul_right]
    dsimp only; split_ifs with hp
    · subst hp; rw [hinn, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i, hBp]; simp
    · rw [hinn, b.orthonormal.2 hp, mul_zero, zero_smul]
  have hdiag_inj : Function.Injective (fun i : s ↦ (i, i)) := fun _ _ hij ↦ (Prod.ext_iff.mp hij).1
  have hsum_s : HasSum (fun i : s ↦ (r i : ℂ) • tensorKernel (b i) (b i)) K :=
    ((hdiag_inj.hasSum_iff (f := fun p : s × s ↦ ⟪B p, K⟫_ℂ • B p) fun p hp ↦ by
      have hne : p.1 ≠ p.2 := fun heq ↦ hp ⟨p.1, Prod.ext rfl heq⟩
      simp [hB_term p, hne]).mpr hB_repr).congr_fun fun i ↦ by simp [hB_term (i, i)]
  have : Infinite s := by
    by_contra hs_fin; rw [not_infinite_iff_finite] at hs_fin
    let W := Submodule.span ℂ (Set.range b)
    have hW_fd : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
    have htop : W = ⊤ := by
      rw [← (Submodule.isClosed_of_finiteDimensional (s := W)).submodule_topologicalClosure_eq,
        b.dense_span]
    rw [htop] at hW_fd; exact hdim (Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := L2Q Q)))
  obtain ⟨idx, hidx_inj, hJ_sub, hanti⟩ :=
    exists_injective_antitone_of_tendsto_cofinite hr_nonneg hr_lim
  have hsum_K : HasSum (fun m : ℕ ↦ (r (idx m) : ℂ) • tensorKernel (b (idx m)) (b (idx m))) K :=
    (hidx_inj.hasSum_iff (f := fun i : s ↦ (r i : ℂ) • tensorKernel (b i) (b i)) fun i hi ↦ by
      have hri : r i = 0 := le_antisymm (le_of_not_gt fun hp ↦ hi (hJ_sub hp)) (hr_nonneg i)
      simp [hri]).mpr hsum_s
  refine ⟨r ∘ idx, b ∘ idx, fun m ↦ hr_nonneg (idx m), hanti, b.orthonormal.comp idx hidx_inj,
    hsum_K, (hsum_K.mapL (kernelCLMMap (Q := Q))).congr_fun fun m ↦ ?_⟩
  dsimp only [Function.comp_apply]; rw [kernelCLMMap_apply, kernelCLM_smul]

/-- Global measurable `SpectralDecomposition` for zero-lag-supported (white-noise) processes on an
infinite-dimensional $L^2(\mathcal{Q})$. -/
theorem exists_spectralDecomposition_of_autocovKernel_eq_zero {P : L2QProcess Q Ω μ}
    (hdim : ¬ FiniteDimensional ℂ (L2Q Q)) (hlag : ∀ h : ℤ, h ≠ 0 → autocovKernel P h = 0) :
    ∃ D : SpectralDecomposition P, ∀ m θ, D.eigfun m θ = D.eigfun m 0 := by
  have hP : SummableAutocovKernel P := summable_of_ne_finset_zero (s := {0}) fun h hh ↦ by
    rw [hlag h (Finset.notMem_singleton.mp hh), norm_zero]
  have hK (θ : ℝ) : spectralDensityKernel P θ = spectralDensityKernel P 0 :=
    (hasSum_spectralDensityKernel hP θ).unique ((hasSum_spectralDensityKernel hP 0).congr_fun
      fun h ↦ by
        by_cases hh : h = 0
        · subst hh; simp [spectralWeight_def]
        · rw [hlag h hh, smul_zero, smul_zero])
  have hOp (θ : ℝ) : spectralDensityOp P θ = spectralDensityOp P 0 := by
    rw [spectralDensityOp_def, spectralDensityOp_def, hK θ]
  obtain ⟨lam, phi, hnn, hanti, horth, hsK, hsOp⟩ :=
    exists_pointwise_spectralDecomposition hdim hP 0
  exact ⟨⟨fun m _ ↦ lam m, fun m _ ↦ phi m, fun m _ ↦ hnn m, fun _ ↦ hanti, fun _ ↦ horth,
    fun θ ↦ hK θ ▸ hsK, fun θ ↦ hOp θ ▸ hsOp, fun _ ↦ aestronglyMeasurable_const⟩, fun _ _ ↦ rfl⟩

end SpectralDecompositionSection

/-! ### Section 2: Fourier Transformability, $\varphi_{m,h}$, and Dynamic FPC Representation -/

section FourierTransformabilitySection

variable {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem exists_countable_hilbertBasis_support {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → L2Q Q} (hf : AEStronglyMeasurable f ν)
    {s : Set (L2Q Q)} (b : HilbertBasis s ℂ (L2Q Q)) :
    ∃ I : Set s, I.Countable ∧ ∀ᵐ x ∂ν, ∀ i : s, i ∉ I → ⟪b i, f x⟫_ℂ = 0 := by
  let f' := hf.mk f
  have : TopologicalSpace.SeparableSpace (Set.range f' ∪ {0} : Set (L2Q Q)) :=
    hf.stronglyMeasurable_mk.separableSpace_range_union_singleton
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ :=
    TopologicalSpace.exists_countable_dense (Set.range f' ∪ {0} : Set (L2Q Q))
  let I : Set s := ⋃ d ∈ D₀, {i : s | ⟪b i, (d : L2Q Q)⟫_ℂ ≠ 0}
  have hI_cnt : I.Countable := hD₀_cnt.biUnion fun d _ ↦
    (b.hasSum_norm_sq_inner (d : L2Q Q)).summable.countable_support.mono
      fun i (hi : ⟪b i, (d : L2Q Q)⟫_ℂ ≠ 0) ↦ by simp [Function.mem_support, hi]
  refine ⟨I, hI_cnt, ?_⟩
  filter_upwards [hf.ae_eq_mk] with x hx i hi
  rw [hx]
  have hg_zero : Set.EqOn (fun w : (Set.range f' ∪ {0} : Set (L2Q Q)) ↦ ⟪b i, (w : L2Q Q)⟫_ℂ)
      0 D₀ := fun d hd ↦ by by_contra hne; exact hi (Set.mem_biUnion hd hne)
  exact Set.EqOn.closure hg_zero ((innerSL ℂ (b i)).continuous.comp continuous_subtype_val)
    continuous_const (hD₀_dense ⟨f' x, Set.mem_union_left _ ⟨x, rfl⟩⟩)

private theorem hasSum_of_tsum_ofReal_eq {ι : Type*} {a : ι → ℝ} {S : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hS : 0 ≤ S)
    (heq : (∑' i, ENNReal.ofReal (a i)) = ENNReal.ofReal S) : HasSum a S := by
  have hsum : Summable a := by
    have hne : ∑' i, ((a i).toNNReal : ℝ≥0∞) ≠ ∞ := heq ▸ ENNReal.ofReal_ne_top
    exact (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne)).congr
      fun i ↦ Real.coe_toNNReal (a i) (ha i)
  rw [← ENNReal.ofReal_tsum_of_nonneg ha hsum,
    ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg ha) hS] at heq
  exact heq ▸ hsum.hasSum

private theorem tsum_lintegral_norm_sq_inner_eq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {F : α → L2Q Q} (hF_meas : AEStronglyMeasurable F ν)
    (hF_sq : Integrable (fun x ↦ ‖F x‖ ^ 2) ν) {s : Set (L2Q Q)} (b : HilbertBasis s ℂ (L2Q Q))
    {I : Set s} [Countable I] (hI_ae : ∀ᵐ x ∂ν, ∀ i : s, i ∉ I → ⟪b i, F x⟫_ℂ = 0) :
    (∑' i : I, ∫⁻ x, ENNReal.ofReal (‖⟪b i.1, F x⟫_ℂ‖ ^ 2) ∂ν) =
      ENNReal.ofReal (∫ x, ‖F x‖ ^ 2 ∂ν) := by
  have hm (i : I) : AEMeasurable (fun x ↦ ENNReal.ofReal (‖⟪b i.1, F x⟫_ℂ‖ ^ 2)) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((((innerSL ℂ (b i.1)).continuous.comp_aestronglyMeasurable hF_meas).norm.pow 2).aemeasurable)
  rw [← lintegral_tsum hm,
    ofReal_integral_eq_lintegral_ofReal hF_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr_ae (hI_ae.mono fun x hx ↦ ?_)
  dsimp only
  have hsum : HasSum (fun i : I ↦ ‖⟪b i.1, F x⟫_ℂ‖ ^ 2) (‖F x‖ ^ 2) :=
    (hasSum_subtype_iff_of_support_subset (s := I) fun i hi ↦
      by_contra fun hnI ↦ hi (by simp [hx i hnI])).mpr (b.hasSum_norm_sq_inner (F x))
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum.summable]

/-- Time-domain filter / Fourier coefficients $\varphi_{m+1, h} \in L^2(\mathcal{Q})$
(Eq. (C.3), lines 365 & 1294). The full-measure set $A_m \subseteq \mathcal{Q}$ in
Eq. (C.3) selects a pointwise representative of the same `L2Q Q` Bochner class. -/
noncomputable def freqEigenCoeffs {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (m : ℕ) (h : ℤ) : L2Q Q :=
  ((2 * Real.pi : ℝ)⁻¹ : ℂ) • ∫ θ in (-Real.pi)..Real.pi,
    Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) • D.eigfun m θ

theorem freqEigenCoeffs_def {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (m : ℕ) (h : ℤ) :
    freqEigenCoeffs D m h = ((2 * Real.pi : ℝ)⁻¹ : ℂ) • ∫ θ in (-Real.pi)..Real.pi,
      Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) • D.eigfun m θ := by rfl

/-- Integrated squared norm identity Eq. (C.2):
$\int_{-\pi}^{\pi} \|\varphi^{\dagger}_{m+1}(\theta)\|_{L^2(\mathcal{Q})}^2 \, d\theta = 2\pi$. -/
theorem integral_norm_sq_eigfun {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (m : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, ‖D.eigfun m θ‖ ^ 2 = 2 * Real.pi := by
  simp only [D.norm_eigfun, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring

/-- **Definition 2.1 (Eq. (2.7))**: Fourier transformability in
$L^2([-\pi, \pi]; L^2(\mathcal{Q}))$. -/
def IsFourierTransformable (g : ℤ → L2Q Q) (gDagger : ℝ → L2Q Q) : Prop :=
  MemLp gDagger 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) ∧
    Filter.Tendsto
      (fun L : ℕ ↦ ∫ θ in (-Real.pi)..Real.pi,
        ‖(∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          Complex.exp ((h : ℂ) * (θ : ℂ) * Complex.I) • g h) - gDagger θ‖ ^ 2)
      Filter.atTop (nhds 0)

theorem isFourierTransformable_iff (g : ℤ → L2Q Q) (gDagger : ℝ → L2Q Q) :
    IsFourierTransformable g gDagger ↔
      MemLp gDagger 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) ∧
        Filter.Tendsto
          (fun L : ℕ ↦ ∫ θ in (-Real.pi)..Real.pi,
            ‖(∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
              Complex.exp ((h : ℂ) * (θ : ℂ) * Complex.I) • g h) - gDagger θ‖ ^ 2)
          Filter.atTop (nhds 0) := by rfl

theorem IsFourierTransformable.memLp {g : ℤ → L2Q Q} {gDagger : ℝ → L2Q Q}
    (hg : IsFourierTransformable g gDagger) :
    MemLp gDagger 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := hg.1

theorem IsFourierTransformable.tendsto {g : ℤ → L2Q Q} {gDagger : ℝ → L2Q Q}
    (hg : IsFourierTransformable g gDagger) :
    Filter.Tendsto
      (fun L : ℕ ↦ ∫ θ in (-Real.pi)..Real.pi,
        ‖(∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          Complex.exp ((h : ℂ) * (θ : ℂ) * Complex.I) • g h) - gDagger θ‖ ^ 2)
      Filter.atTop (nhds 0) := hg.2

private noncomputable abbrev freqMu : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
private theorem isFiniteMeasure_freqMu : IsFiniteMeasure freqMu :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
private noncomputable def expMode (h : ℤ) (θ : ℝ) : ℂ := Complex.exp ((h : ℂ) * (θ : ℂ) * Complex.I)
private theorem expMode_neg (h : ℤ) (θ : ℝ) :
    expMode (-h) θ = Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) := by simp [expMode]

private theorem star_expMode (h : ℤ) (θ : ℝ) : star (expMode h θ) = expMode (-h) θ := by
  rw [expMode, expMode_neg, RCLike.star_def, ← Complex.exp_conj, map_mul, map_mul,
    Complex.conj_I, Complex.conj_ofReal, ← Complex.ofReal_intCast, Complex.conj_ofReal, mul_neg]

private theorem norm_expMode (h : ℤ) (θ : ℝ) : ‖expMode h θ‖ = 1 := by
  rw [expMode, Complex.norm_exp]
  have hre : ((h : ℂ) * (θ : ℂ) * Complex.I).re = 0 := by
    simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  rw [hre, Real.exp_zero]

/-- Finitely supported sequences in $L^2(\mathcal{Q})$ are Fourier transformable (line 525). -/
theorem isFourierTransformable_of_finiteSupport {g : ℤ → L2Q Q} (L₀ : ℕ)
    (hg : ∀ h : ℤ, h ∉ Finset.Icc (-(L₀ : ℤ)) (L₀ : ℤ) → g h = 0) :
    IsFourierTransformable g (fun θ ↦ ∑ h ∈ Finset.Icc (-(L₀ : ℤ)) (L₀ : ℤ),
      Complex.exp ((h : ℂ) * (θ : ℂ) * Complex.I) • g h) := by
  have := isFiniteMeasure_freqMu
  rw [isFourierTransformable_iff]
  refine ⟨MemLp.of_bound (by fun_prop : Continuous fun θ : ℝ ↦
      ∑ h ∈ Finset.Icc (-(L₀ : ℤ)) (L₀ : ℤ),
        Complex.exp ((h : ℂ) * (θ : ℂ) * Complex.I) • g h).aestronglyMeasurable
      (∑ h ∈ Finset.Icc (-(L₀ : ℤ)) (L₀ : ℤ), ‖g h‖)
      (Eventually.of_forall fun θ ↦ (norm_sum_le _ _).trans (le_of_eq
        (Finset.sum_congr rfl fun h _ ↦ by
          rw [norm_smul, show ‖Complex.exp ((h : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 from
            norm_expMode h θ, one_mul]))), ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop L₀] with L hL
  have hsub : Finset.Icc (-(L₀ : ℤ)) (L₀ : ℤ) ⊆ Finset.Icc (-(L : ℤ)) (L : ℤ) :=
    fun h hh ↦ Finset.mem_Icc.mpr ⟨by simp only [Finset.mem_Icc] at hh; omega,
      by simp only [Finset.mem_Icc] at hh; omega⟩
  have heq (θ : ℝ) : (∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        Complex.exp ((h : ℂ) * (θ : ℂ) * Complex.I) • g h) =
      ∑ h ∈ Finset.Icc (-(L₀ : ℤ)) (L₀ : ℤ),
        Complex.exp ((h : ℂ) * (θ : ℂ) * Complex.I) • g h :=
    (Finset.sum_subset hsub fun h _ hh₀ ↦ by rw [hg h hh₀, smul_zero]).symm
  simp [heq]

private theorem integral_star_expMode_mul (h k : ℤ) :
    ∫ θ, star (expMode h θ) * expMode k θ ∂freqMu =
      if h = k then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have hprod (θ : ℝ) : star (expMode h θ) * expMode k θ =
      Complex.exp (((k - h : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) := by
    rw [star_expMode, expMode, expMode, ← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hprod]; split_ifs with hhk
  · subst hhk; simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]; push_cast; ring
  · set n : ℤ := k - h
    have hc0 : (n : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hhk))) Complex.I_ne_zero
    let F : ℝ → ℂ := fun θ ↦
      ((n : ℂ) * Complex.I)⁻¹ * Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I))
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I))) θ := fun θ _ ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ (n : ℂ) * ((x : ℂ) * Complex.I))
          ((n : ℂ) * Complex.I) θ := by
        simpa only [id_eq, Complex.ofReal_one, one_mul, mul_assoc] using
          (((hasDerivAt_id θ).ofReal_comp).mul_const Complex.I).const_mul (n : ℂ)
      refine (((Complex.hasDerivAt_exp _).comp θ hd1).const_mul
        ((n : ℂ) * Complex.I)⁻¹).congr_deriv ?_
      rw [mul_comm (Complex.exp _) ((n : ℂ) * Complex.I), inv_mul_cancel_left₀ hc0]
    have hint : IntervalIntegrable
        (fun θ : ℝ ↦ Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I))) volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    refine sub_eq_zero.mpr (congrArg (((n : ℂ) * Complex.I)⁻¹ * ·) ?_)
    have harg : (n : ℂ) * ((Real.pi : ℂ) * Complex.I) =
        (n : ℂ) * (((-Real.pi : ℝ) : ℂ) * Complex.I) +
          (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private noncomputable def fCoeff (F : ℝ → L2Q Q) (h : ℤ) : L2Q Q :=
  ((2 * Real.pi : ℝ)⁻¹ : ℂ) • ∫ θ, expMode (-h) θ • F θ ∂freqMu

private noncomputable def fPartial (L : ℕ) (F : ℝ → L2Q Q) (θ : ℝ) : L2Q Q :=
  ∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), expMode h θ • fCoeff F h

private theorem integrable_expMode_smul {F : ℝ → L2Q Q} (hF : Integrable F freqMu) (h : ℤ) :
    Integrable (fun θ ↦ expMode h θ • F θ) freqMu :=
  hF.bdd_smul 1 (by unfold expMode; fun_prop : Continuous (expMode h)).aestronglyMeasurable
    (Eventually.of_forall fun θ ↦ (norm_expMode h θ).le)

private theorem integral_inner_expMode {G : ℝ → L2Q Q} (hG : Integrable G freqMu)
    (h : ℤ) (v : L2Q Q) :
    ∫ θ, ⟪expMode h θ • v, G θ⟫_ℂ ∂freqMu = ((2 * Real.pi : ℝ) : ℂ) * ⟪v, fCoeff G h⟫_ℂ := by
  have h1 (θ : ℝ) : ⟪expMode h θ • v, G θ⟫_ℂ = ⟪v, expMode (-h) θ • G θ⟫_ℂ := by
    rw [inner_smul_left, inner_smul_right, ← RCLike.star_def, star_expMode]
  simp_rw [h1]
  have hc := (innerSL ℂ v).integral_comp_comm (integrable_expMode_smul hG (-h))
  change ∫ θ, (innerSL ℂ v) (expMode (-h) θ • G θ) ∂freqMu = _
  rw [hc, innerSL_apply_apply, fCoeff, inner_smul_right, ← mul_assoc, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, mul_inv_cancel₀ (mul_pos two_pos Real.pi_pos).ne',
    Complex.ofReal_one, one_mul]

private theorem pythagoras_fPartial {F : ℝ → L2Q Q} (hF : MemLp F 2 freqMu) (L : ℕ) :
    ∫ θ, ‖fPartial L F θ - F θ‖ ^ 2 ∂freqMu =
      ∫ θ, ‖F θ‖ ^ 2 ∂freqMu -
        2 * Real.pi * ∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖fCoeff F h‖ ^ 2 := by
  have := isFiniteMeasure_freqMu
  set I := Finset.Icc (-(L : ℤ)) (L : ℤ)
  have hF_int : Integrable F freqMu := hF.integrable one_le_two
  have hS_mem : MemLp (fPartial L F) 2 freqMu :=
    MemLp.of_bound (by unfold fPartial expMode; fun_prop :
      Continuous (fPartial L F)).aestronglyMeasurable (∑ h ∈ I, ‖fCoeff F h‖)
      (Eventually.of_forall fun θ ↦ (norm_sum_le _ _).trans (le_of_eq
        (Finset.sum_congr rfl fun h _ ↦ by rw [norm_smul, norm_expMode, one_mul])))
  have hS_int : Integrable (fPartial L F) freqMu := hS_mem.integrable one_le_two
  have hS_sq : Integrable (fun θ ↦ ‖fPartial L F θ‖ ^ 2) freqMu :=
    hS_mem.integrable_norm_pow two_ne_zero
  have hF_sq : Integrable (fun θ ↦ ‖F θ‖ ^ 2) freqMu := hF.integrable_norm_pow two_ne_zero
  have hterm_int {G : ℝ → L2Q Q} (hG : Integrable G freqMu) (h : ℤ) :
      Integrable (fun θ ↦ ⟪expMode h θ • fCoeff F h, G θ⟫_ℂ) freqMu := by
    refine ((innerSL ℂ (fCoeff F h)).integrable_comp (integrable_expMode_smul hG (-h))).congr
      (Eventually.of_forall fun θ ↦ ?_)
    dsimp only [Function.comp_apply, innerSL_apply_apply]
    rw [inner_smul_left, inner_smul_right, ← RCLike.star_def, star_expMode]
  have hcross_int : Integrable (fun θ ↦ 2 * (⟪fPartial L F θ, F θ⟫_ℂ).re) freqMu := by
    have hs : Integrable (fun θ ↦ ⟪fPartial L F θ, F θ⟫_ℂ) freqMu := by
      simp_rw [fPartial, sum_inner]; exact integrable_finsetSum I fun h _ ↦ hterm_int hF_int h
    exact (Complex.reCLM.integrable_comp hs).const_mul 2
  have hdiff_int :
      Integrable (fun θ ↦ ‖fPartial L F θ‖ ^ 2 - 2 * (⟪fPartial L F θ, F θ⟫_ℂ).re) freqMu :=
    hS_sq.sub hcross_int
  have hpt (θ : ℝ) : ‖fPartial L F θ - F θ‖ ^ 2 =
      (‖fPartial L F θ‖ ^ 2 - 2 * (⟪fPartial L F θ, F θ⟫_ℂ).re) + ‖F θ‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using norm_sub_sq (𝕜 := ℂ) (fPartial L F θ) (F θ)
  simp_rw [hpt]
  rw [integral_add hdiff_int hF_sq, integral_sub hS_sq hcross_int, integral_const_mul]
  have hcoeff_S {h : ℤ} (hh : h ∈ I) : fCoeff (fPartial L F) h = fCoeff F h := by
    rw [fCoeff]
    have hsum_eq (θ : ℝ) : expMode (-h) θ • fPartial L F θ =
        ∑ k ∈ I, (star (expMode h θ) * expMode k θ) • fCoeff F k := by
      rw [fPartial, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, star_expMode]
    simp_rw [hsum_eq]
    rw [integral_finsetSum I fun k _ ↦ (Integrable.of_bound
      (by unfold expMode; fun_prop :
        Continuous fun θ : ℝ ↦ star (expMode h θ) * expMode k θ).aestronglyMeasurable 1
      (Eventually.of_forall fun θ ↦ by
        rw [norm_mul, norm_star, norm_expMode, norm_expMode, one_mul])).smul_const _]
    simp_rw [integral_smul_const, integral_star_expMode_mul]
    have hite (k : ℤ) : (if h = k then ((2 * Real.pi : ℝ) : ℂ) else 0) • fCoeff F k =
        if k = h then ((2 * Real.pi : ℝ) : ℂ) • fCoeff F h else 0 := by
      by_cases hkh : k = h
      · subst hkh; simp
      · simp [hkh, Ne.symm hkh]
    simp_rw [hite]
    rw [Finset.sum_ite_eq' I h, ite_eq_left_iff.mpr fun hnot ↦ (hnot hh).elim, smul_smul,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (mul_pos two_pos Real.pi_pos).ne', Complex.ofReal_one, one_smul]
  have heval {G : ℝ → L2Q Q} (hG : Integrable G freqMu)
      (hGC : ∀ h ∈ I, fCoeff G h = fCoeff F h) :
      ∫ θ, (⟪fPartial L F θ, G θ⟫_ℂ).re ∂freqMu =
        2 * Real.pi * ∑ h ∈ I, ‖fCoeff F h‖ ^ 2 := by
    have hs : Integrable (fun θ ↦ ∑ h ∈ I, ⟪expMode h θ • fCoeff F h, G θ⟫_ℂ) freqMu :=
      integrable_finsetSum I fun h _ ↦ hterm_int hG h
    simp_rw [fPartial, sum_inner]
    have hre := Complex.reCLM.integral_comp_comm hs
    change ∫ θ, Complex.reCLM _ ∂freqMu = _
    rw [hre, Complex.reCLM_apply, integral_finsetSum I fun h _ ↦ hterm_int hG h,
      Finset.sum_congr rfl fun h hh ↦ by
        rw [integral_inner_expMode hG h, hGC h hh, ← l2Inner_def, l2Inner_self],
      ← Finset.mul_sum]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hS_sq_eq : ∫ θ, ‖fPartial L F θ‖ ^ 2 ∂freqMu =
      ∫ θ, (⟪fPartial L F θ, fPartial L F θ⟫_ℂ).re ∂freqMu :=
    integral_congr_ae (Eventually.of_forall fun θ ↦ by
      dsimp only; rw [← l2Inner_def, l2Inner_self_re])
  rw [hS_sq_eq, heval hS_int fun _ hh ↦ hcoeff_S hh, heval hF_int fun _ _ ↦ rfl]; ring

private theorem hasSum_norm_sq_fCoeff {F : ℝ → L2Q Q} (hF : MemLp F 2 freqMu) :
    HasSum (fun h : ℤ ↦ 2 * Real.pi * ‖fCoeff F h‖ ^ 2) (∫ θ, ‖F θ‖ ^ 2 ∂freqMu) := by
  have := isFiniteMeasure_freqMu
  have hab : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  have hle : -Real.pi ≤ Real.pi := hab.le
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ (L2Q Q)
  obtain ⟨I, hI_cnt, hI_ae⟩ := exists_countable_hilbertBasis_support hF.aestronglyMeasurable b
  have : Countable I := hI_cnt.to_subtype
  have hF_int : Integrable F freqMu := hF.integrable one_le_two
  have hF_sq : Integrable (fun θ ↦ ‖F θ‖ ^ 2) freqMu := hF.integrable_norm_pow two_ne_zero
  let g : s → ℝ → ℂ := fun i θ ↦ ⟪b i, F θ⟫_ℂ
  have hg_mem (i : s) : MemLp (g i) 2 freqMu :=
    hF.norm.mono' ((innerSL ℂ (b i)).continuous.comp_aestronglyMeasurable hF.aestronglyMeasurable)
      (Eventually.of_forall fun θ ↦
        by simpa [g, b.orthonormal.1 i] using norm_inner_le_norm (𝕜 := ℂ) (b i) (F θ))
  have hcoeff_int (i : s) (h : ℤ) :
      ⟪b i, fCoeff F h⟫_ℂ = ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ θ, expMode (-h) θ * g i θ ∂freqMu := by
    rw [fCoeff, inner_smul_right]; congr 1
    have hcomm := (innerSL ℂ (b i)).integral_comp_comm (integrable_expMode_smul hF_int (-h))
    rw [← innerSL_apply_apply ℂ (b i), ← hcomm]
    exact integral_congr_ae (Eventually.of_forall fun θ ↦ by simp [g])
  have hcoeff_eq (i : s) (h : ℤ) : ⟪b i, fCoeff F h⟫_ℂ = fourierCoeffOn hab (g i) h := by
    rw [hcoeff_int, fourierCoeffOn_eq_integral (g i) h hab, intervalIntegral.integral_of_le hle]
    have hlen : Real.pi - -Real.pi = 2 * Real.pi := by ring
    rw [hlen, one_div, Complex.real_smul, Complex.ofReal_inv]; congr 1
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only; rw [smul_eq_mul, fourier_coe_apply, expMode_neg]
    refine congrArg (· * g i θ) (congrArg Complex.exp ?_)
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    push_cast; rw [eq_div_iff hpi]; ring
  have hcoeff_out {i : s} (hi : i ∉ I) (h : ℤ) : ⟪b i, fCoeff F h⟫_ℂ = 0 := by
    rw [hcoeff_int, integral_eq_zero_of_ae (hI_ae.mono fun θ hθ ↦ by simp [g, hθ i hi]), mul_zero]
  refine hasSum_of_tsum_ofReal_eq (fun h ↦ mul_nonneg (by positivity) (sq_nonneg _))
    (integral_nonneg fun _ ↦ sq_nonneg _) ?_
  have hh_eq (h : ℤ) : ENNReal.ofReal (2 * Real.pi * ‖fCoeff F h‖ ^ 2) =
      ∑' i : I, ENNReal.ofReal (2 * Real.pi * ‖fourierCoeffOn hab (g i.1) h‖ ^ 2) := by
    have hbs : HasSum (fun i : I ↦ ‖fourierCoeffOn hab (g i.1) h‖ ^ 2) (‖fCoeff F h‖ ^ 2) := by
      have h0 : HasSum (fun i : I ↦ ‖⟪b i.1, fCoeff F h⟫_ℂ‖ ^ 2) (‖fCoeff F h‖ ^ 2) :=
        (hasSum_subtype_iff_of_support_subset (s := I) fun i hi ↦
          by_contra fun hnI ↦ hi (by simp [hcoeff_out hnI h])).mpr
          (b.hasSum_norm_sq_inner (fCoeff F h))
      exact h0.congr_fun fun i ↦ by rw [hcoeff_eq i.1 h]
    rw [← (hbs.mul_left (2 * Real.pi)).tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _))
        (hbs.mul_left (2 * Real.pi)).summable]
  have hi_eq (i : I) :
      (∑' h : ℤ, ENNReal.ofReal (2 * Real.pi * ‖fourierCoeffOn hab (g i.1) h‖ ^ 2)) =
        ∫⁻ θ, ENNReal.ofReal (‖g i.1 θ‖ ^ 2) ∂freqMu := by
    have hparseval := (hasSum_sq_fourierCoeffOn hab (hg_mem i.1)).mul_left (2 * Real.pi)
    have hval : 2 * Real.pi * ((Real.pi - -Real.pi)⁻¹ • ∫ x in (-Real.pi)..Real.pi, ‖g i.1 x‖ ^ 2) =
        ∫ θ, ‖g i.1 θ‖ ^ 2 ∂freqMu := by
      rw [intervalIntegral.integral_of_le hle, show Real.pi - -Real.pi = 2 * Real.pi by ring,
        smul_eq_mul, mul_inv_cancel_left₀ (mul_pos two_pos Real.pi_pos).ne']
    rw [hval] at hparseval
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _))
      hparseval.summable, hparseval.tsum_eq,
      ofReal_integral_eq_lintegral_ofReal ((hg_mem i.1).integrable_norm_pow two_ne_zero)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  simp_rw [hh_eq]; rw [_root_.tsum_comm]; simp_rw [hi_eq]
  exact tsum_lintegral_norm_sq_inner_eq hF.aestronglyMeasurable hF_sq b hI_ae

/-- Every $L^2([-\pi, \pi]; L^2(\mathcal{Q}))$ family is Fourier transformable (Eq. (2.5)). -/
theorem isFourierTransformable_of_memLp {φ : ℝ → L2Q Q}
    (hφ : MemLp φ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :
    IsFourierTransformable
      (fun h : ℤ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) • ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) • φ θ) φ := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [isFourierTransformable_iff]
  refine ⟨hφ, ?_⟩
  have hs : Tendsto (fun L : ℕ ↦ ∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      2 * Real.pi * ‖fCoeff φ h‖ ^ 2) atTop (nhds (∫ θ, ‖φ θ‖ ^ 2 ∂freqMu)) :=
    (hasSum_norm_sq_fCoeff hφ : Tendsto _ atTop _).comp
      (Filter.tendsto_atTop_atTop.mpr fun S : Finset ℤ ↦
        ⟨(S.sup Int.natAbs : ℕ), fun L hL h hh ↦ Finset.mem_Icc.mpr
          ⟨by have := (Finset.le_sup (f := Int.natAbs) hh).trans hL; omega,
            by have := (Finset.le_sup (f := Int.natAbs) hh).trans hL; omega⟩⟩)
  have hlim : Tendsto (fun L : ℕ ↦ (∫ θ, ‖φ θ‖ ^ 2 ∂freqMu) -
      ∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), 2 * Real.pi * ‖fCoeff φ h‖ ^ 2) atTop (nhds 0) := by
    rw [← sub_self (∫ θ, ‖φ θ‖ ^ 2 ∂freqMu)]
    exact tendsto_const_nhds.sub hs
  refine hlim.congr fun L ↦ ?_
  rw [← Finset.mul_sum, ← pythagoras_fPartial hφ L, intervalIntegral.integral_of_le hle]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only; congr 2; refine sub_left_inj.mpr ?_
  rw [fPartial]; refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [expMode, fCoeff, intervalIntegral.integral_of_le hle]; simp only [expMode_neg]

/-- **Completeness of Fourier-domain eigenfunction expansions (Eq. (2.5))**: for every mode
$m \in \mathbb{N}$, $\{\varphi_{m+1, h}\}_{h \in \mathbb{Z}}$ is Fourier transformable with limit
$\varphi^{\dagger}_{m+1}(\theta)$. -/
theorem isFourierTransformable_freqEigenCoeffs {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (m : ℕ) :
    IsFourierTransformable (freqEigenCoeffs D m) (D.eigfun m) := by
  have := isFiniteMeasure_freqMu
  exact isFourierTransformable_of_memLp (MemLp.of_bound
    ((D.aestronglyMeasurable_eigfun m).mono_set Set.Ioc_subset_Icc_self) 1
    (Eventually.of_forall fun θ ↦ (D.norm_eigfun m θ).le))

/-- Truncated lag-$L$ dynamic FPC score $Y_{m+1, t}^{(L)}(\omega)$ (Eq. (C.4)). -/
noncomputable def partialFPCScore (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P)
    (L : ℕ) (m : ℕ) (t : ℤ) (ω : Ω) : ℂ :=
  ∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), l2Inner (P.X (t - h) ω) (freqEigenCoeffs D m h)

theorem partialFPCScore_def (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P)
    (L : ℕ) (m : ℕ) (t : ℤ) (ω : Ω) :
    partialFPCScore P D L m t ω =
      ∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), l2Inner (P.X (t - h) ω) (freqEigenCoeffs D m h) := by rfl

/-- Series dynamic FPC score $Y_{m+1, t}(\omega) = \sum_{h \in \mathbb{Z}}
\langle X_{t - h}(\omega), \varphi_{m+1, h} \rangle$ (Eq. (2.6), Eq. (C.4)). -/
noncomputable def fpcScore (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P)
    (m : ℕ) (t : ℤ) (ω : Ω) : ℂ :=
  ∑' h : ℤ, l2Inner (P.X (t - h) ω) (freqEigenCoeffs D m h)

theorem fpcScore_def (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P)
    (m : ℕ) (t : ℤ) (ω : Ω) :
    fpcScore P D m t ω = ∑' h : ℤ, l2Inner (P.X (t - h) ω) (freqEigenCoeffs D m h) := by rfl

/-- Dynamic Karhunen–Loève / FPC representation (Eq. (2.6), Eq. (C.4)):
mean-square score limits, cross-component uncorrelatedness at all lags, and mean-square inversion.
-/
structure DynamicFPCRepresentation (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P) where
  /-- Stationary uncorrelated dynamic FPC score process $Y_{m+1, t}(\omega)$. -/
  score : ℕ → ℤ → Ω → ℂ
  memLp_score : ∀ m t, MemLp (score m t) 2 μ
  tendsto_score : ∀ m t, Filter.Tendsto
    (fun L : ℕ ↦ ∫ ω, ‖partialFPCScore P D L m t ω - score m t ω‖ ^ 2 ∂μ) Filter.atTop (nhds 0)
  uncorrelated_score : ∀ {m m' : ℕ}, m ≠ m' → ∀ t s : ℤ,
    ∫ ω, score m t ω * star (score m' s ω) ∂μ = 0
  tendsto_inversion : ∀ (t : ℤ) {ε : ℝ}, 0 < ε → ∃ M₀ : ℕ, ∀ M ≥ M₀, ∃ L₀ : ℕ, ∀ L ≥ L₀,
    ∫ ω, ‖P.X t ω - ∑ m ∈ Finset.range M, ∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      score m (t + h) ω • freqEigenCoeffs D m h‖ ^ 2 ∂μ < ε

end FourierTransformabilitySection

/-! ### Section 3: Multiplier Class $\mathcal{A}$, Lemmas 2.1, B.1, B.2, and Dynamic FPC -/

section MultiplierAndLemmasSection

variable {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Multiplier subclass $\mathcal{A}_{\mathbb{D}}$ (Eq. (2.8), line 415), zero-extended outside
$\mathbb{D}$ on $[-\pi, \pi]$. -/
def BoundedNonnegMultiplierOn (D_set : Set ℕ) (η : ℕ → ℝ → ℝ) : Prop :=
  (∀ m ∈ D_set, ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ η m θ) ∧
    (∀ m ∉ D_set, ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, η m θ = 0) ∧
    BddAbove {x : ℝ | ∃ m ∈ D_set, ∃ θ ∈ Set.Icc (-Real.pi) Real.pi, x = η m θ}

theorem boundedNonnegMultiplierOn_iff (D_set : Set ℕ) (η : ℕ → ℝ → ℝ) :
    BoundedNonnegMultiplierOn D_set η ↔
      (∀ m ∈ D_set, ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ η m θ) ∧
        (∀ m ∉ D_set, ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, η m θ = 0) ∧
        BddAbove {x : ℝ | ∃ m ∈ D_set, ∃ θ ∈ Set.Icc (-Real.pi) Real.pi, x = η m θ} := by rfl

/-- Multiplier class $\mathcal{A} = \bigcup_{\mathbb{D} \subseteq \mathbb{N}}
\mathcal{A}_{\mathbb{D}}$ (Eq. (2.8), line 404). -/
def BoundedNonnegMultiplier (η : ℕ → ℝ → ℝ) : Prop :=
  ∃ D_set : Set ℕ, BoundedNonnegMultiplierOn D_set η

theorem boundedNonnegMultiplier_iff (η : ℕ → ℝ → ℝ) :
    BoundedNonnegMultiplier η ↔ ∃ D_set : Set ℕ, BoundedNonnegMultiplierOn D_set η := by rfl

theorem BoundedNonnegMultiplierOn.boundedNonnegMultiplier {D_set : Set ℕ} {η : ℕ → ℝ → ℝ}
    (h : BoundedNonnegMultiplierOn D_set η) : BoundedNonnegMultiplier η := ⟨D_set, h⟩

theorem BoundedNonnegMultiplier.nonneg {η : ℕ → ℝ → ℝ} (h : BoundedNonnegMultiplier η)
    (m : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) : 0 ≤ η m θ := by
  obtain ⟨D_set, h1, h0, -⟩ := h
  by_cases hm : m ∈ D_set; · exact h1 m hm θ hθ
  · exact (h0 m hm θ hθ).ge

theorem BoundedNonnegMultiplier.bddAbove {η : ℕ → ℝ → ℝ} (h : BoundedNonnegMultiplier η) :
    BddAbove {x : ℝ | ∃ m : ℕ, ∃ θ ∈ Set.Icc (-Real.pi) Real.pi, x = η m θ} := by
  obtain ⟨D_set, -, h0, B, hB⟩ := h; refine ⟨max B 0, ?_⟩; rintro x ⟨m, θ, hθ, rfl⟩
  by_cases hm : m ∈ D_set
  · exact (hB ⟨m, hm, θ, hθ, rfl⟩).trans (le_max_left B 0)
  · rw [h0 m hm θ hθ]; exact le_max_right B 0

theorem boundedNonnegMultiplierOn_range_of_boundedNonnegMultiplier {η : ℕ → ℝ → ℝ}
    (h : BoundedNonnegMultiplier η) (M : ℕ) :
    BoundedNonnegMultiplierOn (↑(Finset.range M)) (fun m θ ↦ if m < M then η m θ else 0) := by
  obtain ⟨B, hB⟩ := h.bddAbove
  refine ⟨fun m hm θ hθ ↦ ?_, fun m hm θ _ ↦ ?_, ⟨max B 0, ?_⟩⟩
  · simp only [Finset.mem_coe, Finset.mem_range] at hm
    dsimp only; rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hm).elim]; exact h.nonneg m hθ
  · simp only [Finset.mem_coe, Finset.mem_range] at hm
    exact ite_eq_right_iff.mpr fun hlt ↦ (hm hlt).elim
  · rintro x ⟨m, hm, θ, hθ, rfl⟩; simp only [Finset.mem_coe, Finset.mem_range] at hm; dsimp only
    rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hm).elim]
    exact (hB ⟨m, θ, hθ, rfl⟩).trans (le_max_left B 0)

/-- Leading eigenvalue identity $\lambda_1(\theta) = \|F^X(\theta)\|_{\mathrm{op}}$. -/
theorem eigval_zero_eq_norm_spectralDensityOp {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (θ : ℝ) : D.eigval 0 θ = ‖spectralDensityOp P θ‖ := by
  rw [D.eigval_eq_singularValue 0 θ, ContinuousLinearMap.singularValue_zero, coe_nnNorm]

/-- **Lemma 2.1 (operator-norm bound)**:
$\lambda_{m+1}(\theta) \le \|F^X(\theta)\|_{\mathrm{op}}$. -/
theorem eigval_le_norm_spectralDensityOp {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (m : ℕ) (θ : ℝ) : D.eigval m θ ≤ ‖spectralDensityOp P θ‖ := by
  rw [D.eigval_eq_singularValue m θ]
  exact_mod_cast (spectralDensityOp P θ).singularValue_le_nnnorm m

/-- Uniform bound $\lambda_{m+1}(\theta) \le (2\pi)^{-1} \sum_{h \in \mathbb{Z}} \|c_h\|$. -/
theorem eigval_le_tsum_autocovKernel {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (hP : SummableAutocovKernel P) (m : ℕ) (θ : ℝ) :
    D.eigval m θ ≤ (2 * Real.pi)⁻¹ * ∑' h : ℤ, ‖autocovKernel P h‖ :=
  (eigval_le_norm_spectralDensityOp D m θ).trans
    ((norm_kernelCLM_le _).trans (norm_spectralDensityKernel_le hP θ))

/-- **Lemma 2.1 (continuity)**: continuity of $\theta \mapsto
\lambda_{m+1}(\theta)$ under Assumption 2.1. -/
theorem continuous_eigval {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (hP : SummableAutocovKernel P) (m : ℕ) :
    Continuous (D.eigval m) := by
  rw [funext (D.eigval_eq_singularValue m)]
  exact NNReal.continuous_coe.comp
    ((ContinuousLinearMap.continuous_singularValue m).comp (continuous_spectralDensityOp hP))

/-- Periodicity of spectral density eigenvalues:
$\lambda_{m+1}(\theta + 2\pi) = \lambda_{m+1}(\theta)$. -/
theorem eigval_periodic {P : L2QProcess Q Ω μ} (D : SpectralDecomposition P) (m : ℕ) (θ : ℝ) :
    D.eigval m (θ + 2 * Real.pi) = D.eigval m θ := by
  rw [D.eigval_eq_singularValue, D.eigval_eq_singularValue, spectralDensityOp_def,
    spectralDensityOp_def, spectralDensityKernel_add_two_pi]

/-- Even symmetry of spectral density eigenvalues: for a real-valued process
with real mean, $\lambda_{m+1}(-\theta) = \lambda_{m+1}(\theta)$. -/
theorem eigval_neg {P : L2QProcess Q Ω μ} (D : SpectralDecomposition P)
    (hP : SummableAutocovKernel P) (hreal : IsRealValuedProcess P) (hmean : star P.mean = P.mean)
    (m : ℕ) (θ : ℝ) : D.eigval m (-θ) = D.eigval m θ := by
  have horth : Orthonormal ℂ (fun k ↦ star (D.eigfun k θ)) := by
    rw [orthonormal_iff_ite]; intro i j
    rw [inner_star_star, orthonormal_iff_ite.mp (D.orthonormal_eigfun θ)]
    by_cases hij : i = j; · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hstar_K : HasSum
      (fun k ↦ (D.eigval k θ : ℂ) • tensorKernel (star (D.eigfun k θ)) (star (D.eigfun k θ)))
      (spectralDensityKernel P (-θ)) := by
    rw [spectralDensityKernel_neg hP hreal hmean θ]
    refine ((D.hasSum_kernel θ).mapL (starL' ℝ (A := L2QQ Q)).toContinuousLinearMap).congr_fun
      fun k ↦ ?_
    change _ = star ((D.eigval k θ : ℂ) • tensorKernel (D.eigfun k θ) (D.eigfun k θ))
    rw [star_smul, RCLike.star_def, Complex.conj_ofReal, star_tensorKernel]
  have hsum_op : HasSum
      (fun k ↦ (D.eigval k θ : ℂ) •
        kernelCLM (tensorKernel (star (D.eigfun k θ)) (star (D.eigfun k θ))))
      (spectralDensityOp P (-θ)) :=
    (hstar_K.mapL (kernelCLMMap (Q := Q))).congr_fun fun k ↦ by
      rw [kernelCLMMap_apply, kernelCLM_smul]
  rw [D.eigval_eq_singularValue m (-θ),
    eigval_eq_singularValue_of_hasSum (fun k ↦ D.eigval_nonneg k θ) (D.eigval_antitone θ)
      horth hsum_op m]

/-- Uniform eigenvalue supremum $\Lambda^* = \sup_{m, \theta} \lambda_{m+1}(\theta)$. -/
noncomputable def eigvalSup {P : L2QProcess Q Ω μ} (D : SpectralDecomposition P) : ℝ :=
  sSup {x : ℝ | ∃ m : ℕ, ∃ θ ∈ Set.Icc (-Real.pi) Real.pi, x = D.eigval m θ}

theorem eigvalSup_def {P : L2QProcess Q Ω μ} (D : SpectralDecomposition P) :
    eigvalSup D =
      sSup {x : ℝ | ∃ m : ℕ, ∃ θ ∈ Set.Icc (-Real.pi) Real.pi, x = D.eigval m θ} := by rfl

/-- **Lemma 2.1**: $\lambda_{\cdot}(\cdot) \in \mathcal{A}_{\mathbb{N}}$. -/
theorem boundedNonnegMultiplierOn_univ_eigval {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (hP : SummableAutocovKernel P) :
    BoundedNonnegMultiplierOn Set.univ D.eigval := by
  refine ⟨fun m _ θ _ ↦ D.eigval_nonneg m θ, fun m hm ↦ (hm (Set.mem_univ m)).elim,
    ⟨(2 * Real.pi)⁻¹ * ∑' h : ℤ, ‖autocovKernel P h‖, ?_⟩⟩
  rintro x ⟨m, -, θ, -, rfl⟩; exact eigval_le_tsum_autocovKernel D hP m θ

/-- **Lemma 2.1**: $\lambda_{\cdot}(\cdot) \in \mathcal{A}$. -/
theorem boundedNonnegMultiplier_eigval {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (hP : SummableAutocovKernel P) :
    BoundedNonnegMultiplier D.eigval :=
  (boundedNonnegMultiplierOn_univ_eigval D hP).boundedNonnegMultiplier

/-- **Lemma 2.1 (line 427)**: $\Lambda^* = \sup_{\theta \in [-\pi, \pi]} \lambda_1(\theta)$. -/
theorem eigvalSup_eq_sSup_zero {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (hP : SummableAutocovKernel P) :
    eigvalSup D = sSup {x : ℝ | ∃ θ ∈ Set.Icc (-Real.pi) Real.pi, x = D.eigval 0 θ} := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨B, hB⟩ := (boundedNonnegMultiplierOn_univ_eigval D hP).2.2
  have hbdd₀ : BddAbove {x : ℝ | ∃ θ ∈ Set.Icc (-Real.pi) Real.pi, x = D.eigval 0 θ} := by
    refine ⟨B, ?_⟩; rintro x ⟨θ, hθ, rfl⟩; exact hB ⟨0, trivial, θ, hθ, rfl⟩
  have hbdd : BddAbove {x : ℝ | ∃ m : ℕ, ∃ θ ∈ Set.Icc (-Real.pi) Real.pi, x = D.eigval m θ} := by
    refine ⟨B, ?_⟩; rintro x ⟨m, θ, hθ, rfl⟩; exact hB ⟨m, trivial, θ, hθ, rfl⟩
  rw [eigvalSup_def]
  refine le_antisymm (csSup_le ⟨D.eigval 0 0, 0, 0, h0_mem, rfl⟩ ?_)
    (csSup_le ⟨D.eigval 0 0, 0, h0_mem, rfl⟩ ?_)
  · rintro x ⟨m, θ, hθ, rfl⟩
    exact (D.eigval_antitone θ (Nat.zero_le m)).trans (le_csSup hbdd₀ ⟨θ, hθ, rfl⟩)
  · rintro x ⟨θ, hθ, rfl⟩; exact le_csSup hbdd ⟨0, θ, hθ, rfl⟩

/-- Fourier inversion $\int_{-\pi}^{\pi} e^{\mi r \theta} f^X(\theta) \, d\theta = c_r$. -/
theorem integral_exp_smul_spectralDensityKernel {P : L2QProcess Q Ω μ}
    (hP : SummableAutocovKernel P) (r : ℤ) :
    (∫ θ in (-Real.pi)..Real.pi,
      Complex.exp ((r : ℂ) * (θ : ℂ) * Complex.I) • spectralDensityKernel P θ) =
      autocovKernel P r := by
  have := isFiniteMeasure_freqMu
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  let w (h : ℤ) (θ : ℝ) : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (star (expMode h θ) * expMode r θ)
  have hw_cont (h : ℤ) : Continuous (w h) := by unfold w expMode; fun_prop
  have hterm_eq (θ : ℝ) : Complex.exp ((r : ℂ) * (θ : ℂ) * Complex.I) • spectralDensityKernel P θ =
      ∑' h : ℤ, w h θ • autocovKernel P h :=
    ((hasSum_spectralDensityKernel hP θ).const_smul _).tsum_eq.symm.trans (tsum_congr fun h ↦ by
      dsimp only [w]; rw [smul_smul, spectralWeight_def, star_expMode, expMode_neg, expMode]
      congr 1; ring)
  simp_rw [hterm_eq]
  have hmeas (h : ℤ) : AEStronglyMeasurable (fun θ : ℝ ↦ w h θ • autocovKernel P h) freqMu :=
    ((hw_cont h).smul continuous_const).aestronglyMeasurable
  have hsum_enorm : (∑' h : ℤ, ∫⁻ θ, ‖w h θ • autocovKernel P h‖ₑ ∂freqMu) ≠ ∞ := by
    have hbd (h : ℤ) :
        (∫⁻ θ, ‖w h θ • autocovKernel P h‖ₑ ∂freqMu) = ENNReal.ofReal ‖autocovKernel P h‖ := by
      have hc (θ : ℝ) : ‖w h θ • autocovKernel P h‖ₑ =
          ENNReal.ofReal ((2 * Real.pi)⁻¹ * ‖autocovKernel P h‖) := by
        rw [← ofReal_norm, norm_smul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), norm_mul, norm_star, norm_expMode, norm_expMode,
          mul_one, mul_one]
      simp_rw [hc]; rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc,
        show Real.pi - -Real.pi = 2 * Real.pi by ring,
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (norm_nonneg _))]
      congr 1; field_simp [(mul_pos two_pos Real.pi_pos).ne']
    simp_rw [hbd, ← ENNReal.ofReal_tsum_of_nonneg (fun h ↦ norm_nonneg _) hP]
    exact ENNReal.ofReal_ne_top
  rw [integral_tsum hmeas hsum_enorm]
  have heval (h : ℤ) : (∫ θ, w h θ • autocovKernel P h ∂freqMu) =
      if h = r then autocovKernel P r else 0 := by
    have hmul (θ : ℝ) : w h θ • autocovKernel P h =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ • ((star (expMode h θ) * expMode r θ) • autocovKernel P h) :=
      mul_smul _ _ _
    simp_rw [hmul]; rw [integral_smul, integral_smul_const, integral_star_expMode_mul]
    split_ifs with hhr
    · subst hhr
      have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
      rw [smul_smul, inv_mul_cancel₀ hpi, one_smul]
    · rw [zero_smul, smul_zero]
  simp_rw [heval, tsum_ite_eq]

/-- Integrating the spectral density operator over $[-\pi, \pi]$ recovers $C_0$. -/
theorem integral_spectralDensityOp_eq_autocovOp_zero {P : L2QProcess Q Ω μ}
    (hP : SummableAutocovKernel P) :
    (∫ θ in (-Real.pi)..Real.pi, spectralDensityOp P θ) = autocovOp P 0 := by
  have hint := (continuous_spectralDensityKernel hP).intervalIntegrable (μ := volume) (-Real.pi)
    Real.pi
  have h0 := integral_exp_smul_spectralDensityKernel hP 0
  simp only [Int.cast_zero, zero_mul, Complex.exp_zero, one_smul] at h0
  have hcomm := (kernelCLMMap (Q := Q)).intervalIntegral_comp_comm hint
  change (∫ θ in (-Real.pi)..Real.pi, kernelCLMMap (spectralDensityKernel P θ)) =
    kernelCLM (autocovKernel P 0)
  rw [hcomm, h0, kernelCLMMap_apply]

private noncomputable def evalQuadCLM (φ : L2Q Q) : (L2Q Q →L[ℂ] L2Q Q) →L[ℝ] ℝ :=
  Complex.reCLM.comp (((innerSL ℂ φ).restrictScalars ℝ).comp
    ((ContinuousLinearMap.apply ℂ (L2Q Q) φ).restrictScalars ℝ))

private theorem intervalIntegral_evalQuadCLM {P : L2QProcess Q Ω μ}
    (hP : SummableAutocovKernel P) (φ : L2Q Q) :
    (∫ θ in (-Real.pi)..Real.pi, (l2Inner (spectralDensityOp P θ φ) φ).re) =
      (l2Inner ((∫ θ in (-Real.pi)..Real.pi, spectralDensityOp P θ) φ) φ).re :=
  (evalQuadCLM φ).intervalIntegral_comp_comm
    ((continuous_spectralDensityOp hP).intervalIntegrable (μ := volume) (-Real.pi) Real.pi)

theorem integral_eigval_eq_integral_l2Inner {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (m : ℕ) :
    (∫ θ in (-Real.pi)..Real.pi, D.eigval m θ) =
      ∫ θ in (-Real.pi)..Real.pi,
        (l2Inner (spectralDensityOp P θ (D.eigfun m θ)) (D.eigfun m θ)).re :=
  intervalIntegral.integral_congr fun θ _ ↦ by
    rw [D.l2Inner_spectralDensityOp_eigfun m θ, Complex.ofReal_re]

theorem integral_eigval_of_const_eigfun {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (hP : SummableAutocovKernel P) (m : ℕ) (φ : L2Q Q)
    (hφ : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, D.eigfun m θ = φ) :
    (∫ θ in (-Real.pi)..Real.pi, D.eigval m θ) =
      (l2Inner ((∫ θ in (-Real.pi)..Real.pi, spectralDensityOp P θ) φ) φ).re := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [integral_eigval_eq_integral_l2Inner, ← intervalIntegral_evalQuadCLM hP φ]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [Set.uIcc_of_le hle] at hθ; rw [hφ θ hθ]

/-- **Lemma B.1 (arbitrary time $t$)**:
$\sum_{m \ge 0} \int_{-\pi}^{\pi} \lambda_{m+1}(\theta) \, d\theta =
\mathbb{E}\|X_t - \mathrm{mean}\|_{L^2(\mathcal{Q})}^2$. -/
theorem hasSum_integral_eigval_sub_mean {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (hP : SummableAutocovKernel P) (t : ℤ) :
    HasSum (fun m : ℕ ↦ ∫ θ in (-Real.pi)..Real.pi, D.eigval m θ)
      (∫ ω, ‖P.X t ω - P.mean‖ ^ 2 ∂μ) := by
  have := isFiniteMeasure_freqMu
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ (L2Q Q)
  let Y : Ω → L2Q Q := fun ω ↦ P.X t ω - P.mean
  have hY_meas : AEStronglyMeasurable Y μ :=
    (P.memLp_X t).aestronglyMeasurable.sub aestronglyMeasurable_const
  have hY_sq_int : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ :=
    ((P.integrable_tensorKernel t 0).norm).congr (Eventually.of_forall fun ω ↦ by
      dsimp only [Y]; rw [add_zero, norm_tensorKernel, sq])
  obtain ⟨I₁, hI₁_cnt, hI₁_ae⟩ := exists_countable_hilbertBasis_support hY_meas b
  have hJ_ex (m : ℕ) := exists_countable_hilbertBasis_support
    ((D.aestronglyMeasurable_eigfun m).mono_set Set.Ioc_subset_Icc_self) b
  choose J hJ_cnt hJ_ae using hJ_ex
  let I : Set s := I₁ ∪ ⋃ m : ℕ, J m
  have : Countable I := (hI₁_cnt.union (Set.countable_iUnion hJ_cnt)).to_subtype
  have hae_θ : ∀ᵐ θ ∂freqMu, ∀ m : ℕ, ∀ i : s, i ∉ I → ⟪b i, D.eigfun m θ⟫_ℂ = 0 := by
    rw [ae_all_iff]
    exact fun m ↦ (hJ_ae m).mono fun θ hθ i hi ↦
      hθ i fun him ↦ hi (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨m, him⟩))
  have hpt_op (θ : ℝ) (i : s) :
      HasSum (fun m : ℕ ↦ D.eigval m θ * ‖⟪b i, D.eigfun m θ⟫_ℂ‖ ^ 2)
        (l2Inner (spectralDensityOp P θ (b i)) (b i)).re := by
    have h0 := (D.hasSum_op θ).mapL (ContinuousLinearMap.apply ℂ (L2Q Q) (b i))
    refine ((h0.mapL (innerSL ℂ (b i))).mapL Complex.reCLM).congr_fun fun m ↦ ?_
    simp only [ContinuousLinearMap.apply_apply, smul_apply, kernelCLM_tensorKernel,
      innerSL_apply_apply, Complex.reCLM_apply, inner_smul_right, l2Inner_def,
      ← inner_conj_symm (b i) (D.eigfun m θ), Complex.mul_conj', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re, RCLike.norm_conj]
  refine hasSum_of_tsum_ofReal_eq
    (fun m ↦ intervalIntegral.integral_nonneg hle fun θ _ ↦ D.eigval_nonneg m θ)
    (integral_nonneg fun _ ↦ sq_nonneg _) ?_
  have hlhs (m : ℕ) : ENNReal.ofReal (∫ θ in (-Real.pi)..Real.pi, D.eigval m θ) =
      ∫⁻ θ, ENNReal.ofReal (D.eigval m θ) ∂freqMu := by
    rw [intervalIntegral.integral_of_le hle,
      ofReal_integral_eq_lintegral_ofReal (continuous_eigval D hP m).integrableOn_Ioc
        (Eventually.of_forall fun θ ↦ D.eigval_nonneg m θ)]
  simp_rw [hlhs]
  have hmeas_eig (m : ℕ) : Measurable fun θ ↦ ENNReal.ofReal (D.eigval m θ) :=
    ENNReal.measurable_ofReal.comp (continuous_eigval D hP m).measurable
  have hmeas_bi (i : I) :
      Measurable fun θ ↦ ENNReal.ofReal (l2Inner (spectralDensityOp P θ (b i.1)) (b i.1)).re :=
    ENNReal.measurable_ofReal.comp ((evalQuadCLM (b i.1)).continuous.comp
      (continuous_spectralDensityOp hP)).measurable
  have htrace : (∑' m : ℕ, ∫⁻ θ, ENNReal.ofReal (D.eigval m θ) ∂freqMu) =
      ∑' i : I, ∫⁻ θ, ENNReal.ofReal (l2Inner (spectralDensityOp P θ (b i.1)) (b i.1)).re
        ∂freqMu := by
    rw [← lintegral_tsum (fun m ↦ (hmeas_eig m).aemeasurable),
      ← lintegral_tsum (fun i ↦ (hmeas_bi i).aemeasurable)]
    refine lintegral_congr_ae (hae_θ.mono fun θ hθ ↦ ?_)
    have h1 (m : ℕ) : ENNReal.ofReal (D.eigval m θ) =
        ∑' i : I, ENNReal.ofReal (D.eigval m θ * ‖⟪b i.1, D.eigfun m θ⟫_ℂ‖ ^ 2) := by
      have hb_sum : HasSum (fun i : I ↦ ‖⟪b i.1, D.eigfun m θ⟫_ℂ‖ ^ 2) 1 := by
        rw [← one_pow 2, ← D.norm_eigfun m θ]
        exact (hasSum_subtype_iff_of_support_subset (s := I) fun i hi ↦
          by_contra fun hnI ↦ hi (by simp [hθ m i hnI])).mpr
          (b.hasSum_norm_sq_inner (D.eigfun m θ))
      have hb_mul : HasSum (fun i : I ↦ D.eigval m θ * ‖⟪b i.1, D.eigfun m θ⟫_ℂ‖ ^ 2)
          (D.eigval m θ) := by simpa only [mul_one] using hb_sum.mul_left (D.eigval m θ)
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ mul_nonneg (D.eigval_nonneg m θ) (sq_nonneg _)) hb_mul.summable, hb_mul.tsum_eq]
    have h2 (i : I) : ENNReal.ofReal (l2Inner (spectralDensityOp P θ (b i.1)) (b i.1)).re =
        ∑' m : ℕ, ENNReal.ofReal (D.eigval m θ * ‖⟪b i.1, D.eigfun m θ⟫_ℂ‖ ^ 2) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun m ↦ mul_nonneg (D.eigval_nonneg m θ) (sq_nonneg _)) (hpt_op θ i.1).summable,
        (hpt_op θ i.1).tsum_eq]
    simp_rw [h1, h2]; exact _root_.tsum_comm
  rw [htrace]
  have hi_eq (i : I) :
      (∫⁻ θ, ENNReal.ofReal (l2Inner (spectralDensityOp P θ (b i.1)) (b i.1)).re ∂freqMu) =
        ∫⁻ ω, ENNReal.ofReal (‖⟪b i.1, Y ω⟫_ℂ‖ ^ 2) ∂μ := by
    have hcont_i : Continuous fun θ ↦ (l2Inner (spectralDensityOp P θ (b i.1)) (b i.1)).re :=
      (evalQuadCLM (b i.1)).continuous.comp (continuous_spectralDensityOp hP)
    rw [← ofReal_integral_eq_lintegral_ofReal hcont_i.integrableOn_Ioc
        (Eventually.of_forall fun θ ↦ (isNonnegDefiniteKernel_spectralDensityKernel hP θ).2 _),
      ← intervalIntegral.integral_of_le hle, intervalIntegral_evalQuadCLM hP (b i.1),
      integral_spectralDensityOp_eq_autocovOp_zero hP,
      l2Inner_autocovOp_eq_integral P t 0 (b i.1) (b i.1)]
    have hprod_eq (ω : Ω) :
        l2Inner (P.X (t + 0) ω - P.mean) (b i.1) * l2Inner (b i.1) (P.X t ω - P.mean) =
          ((‖⟪b i.1, Y ω⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [add_zero, l2Inner_def, l2Inner_def]; change ⟪b i.1, Y ω⟫_ℂ * ⟪Y ω, b i.1⟫_ℂ = _
      rw [← inner_conj_symm (Y ω) (b i.1), Complex.mul_conj', ← Complex.ofReal_pow]
    simp_rw [hprod_eq]
    have hsq_i_int : Integrable (fun ω ↦ ‖⟪b i.1, Y ω⟫_ℂ‖ ^ 2) μ :=
      hY_sq_int.mono' ((((innerSL ℂ (b i.1)).continuous.comp_aestronglyMeasurable
        hY_meas).norm.pow 2)) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (by simpa [b.orthonormal.1 i.1] using norm_inner_le_norm (𝕜 := ℂ) (b i.1) (Y ω)) 2)
    have hc := Complex.ofRealCLM.integral_comp_comm hsq_i_int
    simp only [Complex.ofRealCLM_apply] at hc
    rw [hc, Complex.ofReal_re,
      ofReal_integral_eq_lintegral_ofReal hsq_i_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  simp_rw [hi_eq]
  exact tsum_lintegral_norm_sq_inner_eq hY_meas hY_sq_int b
    (hI₁_ae.mono fun ω hω i hi ↦ hω i fun h₁ ↦ hi (Set.mem_union_left _ h₁))

/-- **Lemma B.1 (centered form)**:
$\sum_{m \ge 0} \int_{-\pi}^{\pi} \lambda_{m+1}(\theta) \, d\theta = \mathrm{varianceL2Q}(P)$. -/
theorem hasSum_integral_eigval_varianceL2Q {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (hP : SummableAutocovKernel P) :
    HasSum (fun m : ℕ ↦ ∫ θ in (-Real.pi)..Real.pi, D.eigval m θ) (varianceL2Q P) :=
  hasSum_integral_eigval_sub_mean D hP 0

/-- **Lemma B.1**: for a mean-zero weakly stationary process under Assumption 2.1,
$\sum_{m \ge 0} \int_{-\pi}^{\pi} \lambda_{m+1}(\theta) \, d\theta = \mathbb{E}\|X_0\|^2 < \infty$.
-/
theorem hasSum_integral_eigval {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) :
    HasSum (fun m : ℕ ↦ ∫ θ in (-Real.pi)..Real.pi, D.eigval m θ) (∫ ω, ‖P.X 0 ω‖ ^ 2 ∂μ) := by
  have hm : P.mean = 0 := h0
  simpa only [varianceL2Q_def, hm, sub_zero] using hasSum_integral_eigval_varianceL2Q D hP

/-- **Lemma B.1 (summability)**: $\sum_{m \ge 0} \int_{-\pi}^{\pi}
\lambda_{m+1}(\theta) \, d\theta < \infty$. -/
theorem summable_integral_eigval {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (hP : SummableAutocovKernel P) :
    Summable (fun m : ℕ ↦ ∫ θ in (-Real.pi)..Real.pi, D.eigval m θ) :=
  (hasSum_integral_eigval_varianceL2Q D hP).summable

private theorem continuous_tensorKernel_self : Continuous (fun f : L2Q Q ↦ tensorKernel f f) := by
  rw [Metric.continuous_iff]; intro g ε hε
  refine ⟨min 1 (ε / (2 * ‖g‖ + 2)), lt_min one_pos (div_pos hε (by positivity)), fun f hf ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev] at hf ⊢
  have h1 : ‖g - f‖ ≤ 1 := hf.le.trans (min_le_left _ _)
  have h2 : ‖g - f‖ < ε / (2 * ‖g‖ + 2) := hf.trans_le (min_le_right _ _)
  have hlt : 2 * ‖g‖ * ‖g - f‖ + ‖g - f‖ ^ 2 < (2 * ‖g‖ + 2) * (ε / (2 * ‖g‖ + 2)) := by
    nlinarith [norm_nonneg (g - f), norm_nonneg g]
  exact (norm_tensorKernel_self_sub_le g f).trans_lt
    (by rwa [mul_div_cancel₀ _ (by positivity)] at hlt)

/-- Strong limit form of **Lemma B.2**: $\lim_{M \to \infty} \int_{-\pi}^{\pi}
\|f^X(\theta) - f_M^X(\theta)\|_{\mathcal{S}} \, d\theta = 0$. -/
theorem tendsto_integral_norm_spectralDensityKernel_sub_truncated {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (hP : SummableAutocovKernel P) :
    Tendsto (fun M : ℕ ↦ ∫ θ in (-Real.pi)..Real.pi,
      ‖spectralDensityKernel P θ - truncatedSpectralDensityKernel D M θ‖) atTop (nhds 0) := by
  have := isFiniteMeasure_freqMu
  simp_rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have hmeas (M : ℕ) : AEStronglyMeasurable
      (fun θ ↦ ‖spectralDensityKernel P θ - truncatedSpectralDensityKernel D M θ‖) freqMu := by
    have htr : AEStronglyMeasurable (truncatedSpectralDensityKernel D M) freqMu := by
      induction M with
      | zero =>
        rw [show truncatedSpectralDensityKernel D 0 = 0 from
          funext (truncatedSpectralDensityKernel_zero D)]
        exact aestronglyMeasurable_zero
      | succ M ih =>
        rw [show truncatedSpectralDensityKernel D (M + 1) =
            truncatedSpectralDensityKernel D M +
              fun θ ↦ (D.eigval M θ : ℂ) • tensorKernel (D.eigfun M θ) (D.eigfun M θ) from
          funext fun θ ↦ by simp [truncatedSpectralDensityKernel_def, Finset.sum_range_succ]]
        exact ih.add
          ((Complex.continuous_ofReal.comp (continuous_eigval D hP M)).aestronglyMeasurable.smul
            (continuous_tensorKernel_self.comp_aestronglyMeasurable
              ((D.aestronglyMeasurable_eigfun M).mono_set Set.Ioc_subset_Icc_self)))
    exact ((continuous_spectralDensityKernel hP).aestronglyMeasurable.sub htr).norm
  have hbd (M : ℕ) (θ : ℝ) :
      ‖spectralDensityKernel P θ - truncatedSpectralDensityKernel D M θ‖ ≤
        (2 * Real.pi)⁻¹ * ∑' h : ℤ, ‖autocovKernel P h‖ := by
    let u (m : ℕ) : L2QQ Q := (D.eigval m θ : ℂ) • tensorKernel (D.eigfun m θ) (D.eigfun m θ)
    have htail : HasSum (fun k : ℕ ↦ u (k + M))
        (spectralDensityKernel P θ - truncatedSpectralDensityKernel D M θ) :=
      (hasSum_nat_add_iff' M).mpr (D.hasSum_kernel θ)
    have horth : ⟪truncatedSpectralDensityKernel D M θ,
        spectralDensityKernel P θ - truncatedSpectralDensityKernel D M θ⟫_ℂ = 0 := by
      rw [truncatedSpectralDensityKernel_def, sum_inner]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_lt : m < M := Finset.mem_range.mp hm
      have h0 : HasSum (fun _ : ℕ ↦ (0 : ℂ))
          ⟪u m, spectralDensityKernel P θ - truncatedSpectralDensityKernel D M θ⟫_ℂ :=
        (htail.mapL (innerSL ℂ (u m))).congr_fun fun k ↦ by
          dsimp only [innerSL_apply_apply, u]
          rw [inner_smul_left, inner_smul_right, inner_tensorKernel,
            D.inner_eigfun_eq_zero (by omega : m ≠ k + M) θ, zero_mul, mul_zero, mul_zero]
      exact h0.unique hasSum_zero
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [add_sub_cancel] at hpyth
    have hle_K : ‖spectralDensityKernel P θ - truncatedSpectralDensityKernel D M θ‖ ≤
        ‖spectralDensityKernel P θ‖ := by
      nlinarith [norm_nonneg (truncatedSpectralDensityKernel D M θ),
        norm_nonneg (spectralDensityKernel P θ - truncatedSpectralDensityKernel D M θ),
        norm_nonneg (spectralDensityKernel P θ)]
    exact hle_K.trans (norm_spectralDensityKernel_le hP θ)
  have hlim (θ : ℝ) : Tendsto
      (fun M : ℕ ↦ ‖spectralDensityKernel P θ - truncatedSpectralDensityKernel D M θ‖)
      atTop (nhds 0) := by
    rw [← norm_zero (E := L2QQ Q), ← sub_self (spectralDensityKernel P θ)]
    exact (tendsto_const_nhds.sub (D.hasSum_kernel θ).tendsto_sum_nat).norm
  simpa using tendsto_integral_of_dominated_convergence
    (fun _ ↦ (2 * Real.pi)⁻¹ * ∑' h : ℤ, ‖autocovKernel P h‖) hmeas (integrable_const _)
    (fun M ↦ Eventually.of_forall fun θ ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd M θ) (Eventually.of_forall hlim)

/-- **Lemma B.2**: under Assumption 2.1 (`SummableAutocovKernel P`), for every $\epsilon > 0$ there
exists $M \in \mathbb{N}$ such that $\int_{-\pi}^{\pi} \|f^X(\theta) -
f_M^X(\theta)\|_{\mathcal{S}} \, d\theta < \epsilon$. -/
theorem exists_integral_norm_spectralDensityKernel_sub_truncated_lt {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (hP : SummableAutocovKernel P) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, (∫ θ in (-Real.pi)..Real.pi,
      ‖spectralDensityKernel P θ - truncatedSpectralDensityKernel D M θ‖) < ε :=
  ((tendsto_integral_norm_spectralDensityKernel_sub_truncated D hP).eventually_lt_const hε).exists

/-- Construction of a genuine `DynamicFPCRepresentation` (Eq. (2.6), Eq. (C.4))
for any mean-zero weakly stationary process under Assumption 2.1 with frequency-invariant
eigenfunctions (including functional white noise and commuting-lag ARMA processes). -/
noncomputable def dynamicFPCRepresentationOfConstEigfun {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) {φ : ℕ → L2Q Q} (hφ : ∀ m θ, D.eigfun m θ = φ m) :
    DynamicFPCRepresentation P D := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have horth : Orthonormal ℂ φ := by simpa only [hφ] using D.orthonormal_eigfun 0
  have hcoeff (m : ℕ) (h : ℤ) : freqEigenCoeffs D m h = if h = 0 then φ m else 0 := by
    rw [freqEigenCoeffs_def, intervalIntegral.integral_of_le hle]
    have hfun (θ : ℝ) : Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) • D.eigfun m θ =
        (star (expMode h θ) * expMode 0 θ) • φ m := by
      rw [hφ m θ, star_expMode, expMode_neg, expMode]; simp
    simp_rw [hfun]; rw [integral_smul_const, integral_star_expMode_mul]
    split_ifs with hh
    · have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
      rw [smul_smul, inv_mul_cancel₀ hpi, one_smul]
    · rw [zero_smul, smul_zero]
  have hp_eq (L m : ℕ) (t : ℤ) (ω : Ω) :
      partialFPCScore P D L m t ω = l2Inner (P.X t ω) (φ m) := by
    rw [partialFPCScore_def]
    have h0L : (0 : ℤ) ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hterm (h : ℤ) : l2Inner (P.X (t - h) ω) (freqEigenCoeffs D m h) =
        if h = 0 then l2Inner (P.X t ω) (φ m) else 0 := by
      rw [hcoeff]; split_ifs with hh <;> simp [hh]
    simp_rw [hterm]; rw [Finset.sum_ite_eq' _ 0, ite_eq_left_iff.mpr fun hn ↦ (hn h0L).elim]
  have hf_eq (m : ℕ) (t : ℤ) (ω : Ω) : fpcScore P D m t ω = l2Inner (P.X t ω) (φ m) := by
    rw [fpcScore_def]
    have hterm (h : ℤ) : l2Inner (P.X (t - h) ω) (freqEigenCoeffs D m h) =
        if h = 0 then l2Inner (P.X t ω) (φ m) else 0 := by
      rw [hcoeff]; split_ifs with hh <;> simp [hh]
    simp_rw [hterm, tsum_ite_eq]
  refine ⟨fpcScore P D, fun m t ↦ ?_, fun m t ↦ ?_, fun {m m'} hmm' t s ↦ ?_, fun t {ε} hε ↦ ?_⟩
  · have hf_fn : fpcScore P D m t = fun ω ↦ ⟪φ m, P.X t ω⟫_ℂ := funext (hf_eq m t)
    rw [hf_fn]
    exact (P.memLp_X t).norm.mono'
      ((innerSL ℂ (φ m)).continuous.comp_aestronglyMeasurable (P.memLp_X t).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦
        by simpa [horth.1 m] using norm_inner_le_norm (𝕜 := ℂ) (φ m) (P.X t ω))
  · simp_rw [hp_eq, hf_eq, sub_self, norm_zero, zero_pow two_ne_zero, integral_zero]
    exact tendsto_const_nhds
  · simp_rw [hf_eq]
    have hcov : (∫ ω, l2Inner (P.X t ω) (φ m) * star (l2Inner (P.X s ω) (φ m')) ∂μ) =
        l2Inner (autocovOp P (t - s) (φ m')) (φ m) := by
      rw [l2Inner_autocovOp_eq_integral_of_mean_zero h0 s (t - s) (φ m) (φ m')]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [add_sub_cancel, star_l2Inner])
    rw [hcov, autocovOp_def, ← integral_exp_smul_spectralDensityKernel hP (t - s)]
    let G : L2QQ Q →L[ℂ] ℂ := (innerSL ℂ (φ m)).comp
      ((ContinuousLinearMap.apply ℂ (L2Q Q) (φ m')).comp (kernelCLMMap (Q := Q)))
    have hcont_K := continuous_spectralDensityKernel hP
    have hG := G.intervalIntegral_comp_comm ((by fun_prop : Continuous fun θ : ℝ ↦
      Complex.exp (((t - s : ℤ) : ℂ) * (θ : ℂ) * Complex.I) •
        spectralDensityKernel P θ).intervalIntegrable (μ := volume) (-Real.pi) Real.pi)
    change G _ = 0; rw [← hG]
    refine (intervalIntegral.integral_congr fun θ _ ↦ ?_).trans intervalIntegral.integral_zero
    simp only [G, ContinuousLinearMap.comp_apply, map_smul, kernelCLMMap_apply,
      ContinuousLinearMap.apply_apply, innerSL_apply_apply]
    change _ • l2Inner (spectralDensityOp P θ (φ m')) (φ m) = 0
    rw [← hφ m' θ, ← hφ m θ, D.spectralDensityOp_eigfun m' θ, l2Inner_smul_left,
      D.l2Inner_eigfun_eq_zero hmm'.symm θ, mul_zero, smul_zero]
  · have hm0 : P.mean = 0 := h0
    have hsum_t : HasSum (fun m : ℕ ↦ ∫ θ in (-Real.pi)..Real.pi, D.eigval m θ)
        (∫ ω, ‖P.X t ω‖ ^ 2 ∂μ) := by
      simpa only [hm0, sub_zero] using hasSum_integral_eigval_sub_mean D hP t
    have hm_int (m : ℕ) : Integrable (fun ω ↦ ‖⟪φ m, P.X t ω⟫_ℂ‖ ^ 2) μ :=
      (integrable_norm_sq_X P t).mono' ((((innerSL ℂ (φ m)).continuous.comp_aestronglyMeasurable
        (P.memLp_X t).aestronglyMeasurable).norm.pow 2)) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (by simpa [horth.1 m] using norm_inner_le_norm (𝕜 := ℂ) (φ m) (P.X t ω)) 2)
    have hterm_t (m : ℕ) : ∫ ω, ‖⟪φ m, P.X t ω⟫_ℂ‖ ^ 2 ∂μ =
        ∫ θ in (-Real.pi)..Real.pi, D.eigval m θ := by
      rw [integral_eigval_of_const_eigfun D hP m (φ m) (fun θ _ ↦ hφ m θ),
        integral_spectralDensityOp_eq_autocovOp_zero hP,
        l2Inner_autocovOp_eq_integral_of_mean_zero h0 t 0 (φ m) (φ m)]
      have hsq (ω : Ω) : l2Inner (P.X (t + 0) ω) (φ m) * l2Inner (φ m) (P.X t ω) =
          ((‖⟪φ m, P.X t ω⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [add_zero, l2Inner_def, l2Inner_def, ← inner_conj_symm (P.X t ω) (φ m),
          Complex.mul_conj', ← Complex.ofReal_pow]
      simp_rw [hsq]
      have hc := Complex.ofRealCLM.integral_comp_comm (hm_int m)
      simp only [Complex.ofRealCLM_apply] at hc; rw [hc, Complex.ofReal_re]
    have hlim_M : Tendsto (fun M : ℕ ↦ (∫ ω, ‖P.X t ω‖ ^ 2 ∂μ) -
        ∑ m ∈ Finset.range M, ∫ θ in (-Real.pi)..Real.pi, D.eigval m θ) atTop (nhds 0) := by
      rw [← sub_self (∫ ω, ‖P.X t ω‖ ^ 2 ∂μ)]
      exact tendsto_const_nhds.sub hsum_t.tendsto_sum_nat
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hlim_M.eventually_lt_const hε)
    refine ⟨M₀, fun M hM ↦ ⟨0, fun L _ ↦ ?_⟩⟩
    have hinner_sum (ω : Ω) : (∑ m ∈ Finset.range M, ∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        fpcScore P D m (t + h) ω • freqEigenCoeffs D m h) =
        ∑ m ∈ Finset.range M, ⟪φ m, P.X t ω⟫_ℂ • φ m := by
      have h0L : (0 : ℤ) ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have ht (h : ℤ) : fpcScore P D m (t + h) ω • freqEigenCoeffs D m h =
          if h = 0 then ⟪φ m, P.X t ω⟫_ℂ • φ m else 0 := by
        rw [hf_eq, hcoeff, l2Inner_def]; split_ifs with hh <;> simp [hh]
      simp_rw [ht]; rw [Finset.sum_ite_eq' _ 0, ite_eq_left_iff.mpr fun hn ↦ (hn h0L).elim]
    have hpyth (x : L2Q Q) : ‖x - ∑ m ∈ Finset.range M, ⟪φ m, x⟫_ℂ • φ m‖ ^ 2 =
        ‖x‖ ^ 2 - ∑ m ∈ Finset.range M, ‖⟪φ m, x⟫_ℂ‖ ^ 2 := by
      have horth_x : Pairwise fun i j ↦ ⟪⟪φ i, x⟫_ℂ • φ i, ⟪φ j, x⟫_ℂ • φ j⟫_ℂ = 0 :=
        fun i j hij ↦ by simp [inner_smul_left, inner_smul_right, horth.2 hij]
      have hPM : ‖∑ m ∈ Finset.range M, ⟪φ m, x⟫_ℂ • φ m‖ ^ 2 =
          ∑ m ∈ Finset.range M, ‖⟪φ m, x⟫_ℂ‖ ^ 2 := by
        rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero
          (horth_x.set_pairwise _)]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [norm_smul, horth.1 m, mul_one]
      have hre : (⟪x, ∑ m ∈ Finset.range M, ⟪φ m, x⟫_ℂ • φ m⟫_ℂ).re =
          ∑ m ∈ Finset.range M, ‖⟪φ m, x⟫_ℂ‖ ^ 2 := by
        rw [inner_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [inner_smul_right, ← inner_conj_symm x (φ m), Complex.mul_conj',
          ← Complex.ofReal_pow, Complex.ofReal_re]
      have hns := norm_sub_sq (𝕜 := ℂ) x (∑ m ∈ Finset.range M, ⟪φ m, x⟫_ℂ • φ m)
      simp only [RCLike.re_to_complex, hPM, hre] at hns; linarith
    simp_rw [hinner_sum, hpyth]
    rw [integral_sub (integrable_norm_sq_X P t)
      (integrable_finsetSum (Finset.range M) fun m _ ↦ hm_int m),
      integral_finsetSum (Finset.range M) fun m _ ↦ hm_int m]
    simp_rw [hterm_t]; exact hM₀ M hM

end MultiplierAndLemmasSection

end Papers.arxiv_2601_00284
