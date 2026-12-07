module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afrah Al-Harby, Ezzedine Mliki, "Exact
   finite-sample inference for multi-mixed fractional Brownian motion with drift",
   arXiv:2609.16976v1, https://arxiv.org/abs/2609.16976v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16976.VarianceAndConsistency
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# Independent Increments of the Drift Estimator and Brownian Time-Change Representation

Joint Gaussianity, exact nested covariance `Cov(ξ_N, ξ_{N'}) = v_{N ∨ N'}` (Eq. (4.7)), pairwise
and mutual independence of non-overlapping increments of `θ̂^{(N)}` (Theorem 4.8),
monotone vanishing of `v_N` and sequence-space law equivalence with standard Brownian motion
sampled along `(v_N)_{N ≥ 1}` (Corollary 4.9), the resulting moment-free proof of
strong consistency (Remark 4.10), and the contrast with strongly dependent
observed process increments (Remark 4.11) for `arXiv:2609.16976`.

## Main declarations

* `Papers.arxiv_2609_16976.driftErrorSeq`, `Papers.arxiv_2609_16976.truncMatrix`: centered
  drift estimator sequence `ξ_N = θ̂^{(N)} - θ` and nested truncation matrix
  `J = (I_{N₂}, 0_{N₂ × (N₃ - N₂)})`.
* `Papers.arxiv_2609_16976.isGaussianProcess_driftErrorSeq`,
  `Papers.arxiv_2609_16976.cov_driftErrorSeq`,
  `Papers.arxiv_2609_16976.integral_mul_driftErrorSeq`,
  `Papers.arxiv_2609_16976.cov_thetaHat_incr_eq_zero`,
  `Papers.arxiv_2609_16976.indepFun_thetaHat_incr`,
  `Papers.arxiv_2609_16976.iIndepFun_thetaHat_incr`: Theorem 4.8.
* `Papers.arxiv_2609_16976.thetaVariance_antitone`,
  `Papers.arxiv_2609_16976.exists_brownian_timeChange_law`: Corollary 4.9.
* `Papers.arxiv_2609_16976.measurableSet_tendsto_zero`,
  `Papers.arxiv_2609_16976.ae_tendsto_thetaHat_of_brownian_timeChange`:
  Remark 4.10.
* `Papers.arxiv_2609_16976.cov_observed_incr_pos_of_longMemory`,
  `Papers.arxiv_2609_16976.not_indepFun_observed_incr_of_longMemory`:
  Remark 4.11.
* `Papers.arxiv_2609_16976.exists_witness_independentIncrements`: unconditional nontrivial
  witness inhabiting all assumptions simultaneously.

## Source correspondence

* Theorem 4.8 (`manuscript.tex:1013-1069`, Eq. (4.7)):
  `driftErrorSeq`, `truncMatrix`, `isGaussianProcess_driftErrorSeq`, `cov_driftErrorSeq`,
  `integral_mul_driftErrorSeq`, `cov_thetaHat_incr_eq_zero`, `indepFun_thetaHat_incr`,
  `iIndepFun_thetaHat_incr`.
* Corollary 4.9 (`manuscript.tex:1071-1096`): `variance_driftErrorSeq_sub`,
  `thetaVariance_antitone`, `exists_brownian_timeChange_law`.
* Remark 4.10 (`manuscript.tex:1098-1104`): `measurableSet_tendsto_zero`,
  `ae_tendsto_thetaHat_of_brownian_timeChange`.
* Remark 4.11 (`manuscript.tex:1106-1113`):
  `cov_observed_incr_pos_of_longMemory`, `not_indepFun_observed_incr_of_longMemory`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2609_16976

section IndependentIncrementsTheorem

/-- Centered drift estimator sequence `ξ_N = θ̂^{(N)} - θ` (Theorem 4.8). -/
noncomputable def driftErrorSeq {Ω : Type*} {m : ℕ} (θ α h : ℝ) (H : Fin m → ℝ)
    (B : Fin m → ℝ≥0 → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - θ

lemma driftErrorSeq_def {Ω : Type*} {m : ℕ} (θ α h : ℝ) (H : Fin m → ℝ)
    (B : Fin m → ℝ≥0 → Ω → ℝ) :
    driftErrorSeq θ α h H B =
      fun N ω ↦ thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - θ := by
  rfl

@[simp]
lemma driftErrorSeq_apply {Ω : Type*} {m : ℕ} (θ α h : ℝ) (H : Fin m → ℝ)
    (B : Fin m → ℝ≥0 → Ω → ℝ) (N : ℕ) (ω : Ω) :
    driftErrorSeq θ α h H B N ω =
      thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - θ := by
  rfl

/-- Nested truncation matrix `J = (I_{N₂}, 0_{N₂ × (N₃ - N₂)}) ∈ ℝ^{N₂ × N₃}` for `N₂ ≤ N₃`
(Theorem 4.8). -/
def truncMatrix (N₂ N₃ : ℕ) : Matrix (Fin N₂) (Fin N₃) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0

lemma truncMatrix_def (N₂ N₃ : ℕ) :
    truncMatrix N₂ N₃ = Matrix.of fun (i : Fin N₂) (j : Fin N₃) ↦ if i.1 = j.1 then 1 else 0 := by
  rfl

@[simp]
lemma truncMatrix_apply (N₂ N₃ : ℕ) (i : Fin N₂) (j : Fin N₃) :
    truncMatrix N₂ N₃ i j = if i.1 = j.1 then 1 else 0 := by
  rfl

/-- Applying `J = (I_{N₂}, 0_{N₂ × (N₃ - N₂)})` on the left restricts `v : Fin N₃ → ℝ` to
its leading `N₂` coordinates (`N₂ ≤ N₃`). -/
theorem truncMatrix_mulVec_of_le {N₂ N₃ : ℕ} (hN : N₂ ≤ N₃) (v : Fin N₃ → ℝ) :
    truncMatrix N₂ N₃ *ᵥ v = fun i : Fin N₂ ↦ v (Fin.castLE hN i) := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  simp only [truncMatrix_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (Fin.castLE hN i)]
  · simp
  · intro j _ hj
    have hne : i.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
    simp [hne]
  · simp

/-- `J Z^{(N₃)} = Z^{(N₂)}` for `N₂ ≤ N₃` (Theorem 4.8). -/
theorem truncMatrix_mulVec_gridSample {Ω : Type*} {N₂ N₃ : ℕ} (hN : N₂ ≤ N₃)
    (h : ℝ) (Z : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    truncMatrix N₂ N₃ *ᵥ gridSample h N₃ Z ω = gridSample h N₂ Z ω := by
  rw [truncMatrix_mulVec_of_le hN]
  ext i
  simp [gridSample_apply]

/-- `J T_{N₃} = T_{N₂}` for `N₂ ≤ N₃` (Theorem 4.8). -/
theorem truncMatrix_mulVec_obsTimeVec {N₂ N₃ : ℕ} (hN : N₂ ≤ N₃) (h : ℝ) :
    truncMatrix N₂ N₃ *ᵥ obsTimeVec h N₃ = obsTimeVec h N₂ := by
  rw [truncMatrix_mulVec_of_le hN]
  ext i
  simp [obsTimeVec_apply]

/-- `J Γ_{H, N₃} Jᵀ = Γ_{H, N₂}` for `N₂ ≤ N₃` (Theorem 4.8). -/
theorem truncMatrix_mul_mmfbmCovMatrix_mul_transpose {N₂ N₃ : ℕ} (hN : N₂ ≤ N₃)
    (h : ℝ) {m : ℕ} (H : Fin m → ℝ) :
    truncMatrix N₂ N₃ * mmfbmCovMatrix h H N₃ * (truncMatrix N₂ N₃)ᵀ = mmfbmCovMatrix h H N₂ := by
  ext i k
  rw [Matrix.mul_apply]
  have hcol (b : Fin N₃) :
      (truncMatrix N₂ N₃ * mmfbmCovMatrix h H N₃) i b * (truncMatrix N₂ N₃)ᵀ b k =
        if b = Fin.castLE hN k then
          mmfbmCovMatrix h H N₃ (Fin.castLE hN i) (Fin.castLE hN k)
        else 0 := by
    rw [Matrix.transpose_apply, truncMatrix_apply]
    by_cases hbk : b = Fin.castLE hN k
    · subst hbk
      simp only [Fin.val_castLE, ↓reduceIte, mul_one, Matrix.mul_apply]
      rw [Finset.sum_eq_single (Fin.castLE hN i)]
      · simp
      · intro a _ ha
        have hne : i.1 ≠ a.1 := fun hia ↦ ha (Fin.ext hia.symm)
        simp [hne]
      · simp
    · have hne : k.1 ≠ b.1 := fun hkb ↦ hbk (Fin.ext hkb.symm)
      simp [hbk, hne]
  simp_rw [hcol]
  rw [Finset.sum_eq_single (Fin.castLE hN k)]
  · simp [mmfbmCovMatrix_apply, singleFbmCovMatrix_apply]
  · intro b _ hb; simp [hb]
  · simp

/-- `Cov(U^{(N₃)}, U^{(N₂)}) = Γ_{H, N₃} Jᵀ` for `N₂ ≤ N₃` (Theorem 4.8). -/
theorem cov_gridSample_mmfbmProcess {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 ≤ h)
    {N₂ N₃ : ℕ} (hN : N₂ ≤ N₃) (a : Fin N₃) (b : Fin N₂) :
    cov[fun ω ↦ gridSample h N₃ (mmfbmProcess B) ω a,
        fun ω ↦ gridSample h N₂ (mmfbmProcess B) ω b; P] =
      (mmfbmCovMatrix h H N₃ * (truncMatrix N₂ N₃)ᵀ) a b := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure hm
  simp_rw [gridSample_apply]
  rw [mmfbmProcess_covariance_eval hB, mmfbmCovKernel_def, Matrix.mul_apply]
  rw [Finset.sum_eq_single (Fin.castLE hN b)]
  · simp only [Matrix.transpose_apply, truncMatrix_apply, Fin.val_castLE, ↓reduceIte, mul_one,
      mmfbmCovMatrix_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [singleFbmCovMatrix_eq_fbmCov hh]
      simp
  · intro c _ hc
    have hne : b.1 ≠ c.1 := fun hbc ↦ hc (Fin.ext hbc.symm)
    simp [hne]
  · simp

private lemma mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : n → ℝ) (v : m → ℝ) :
    (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm, Matrix.mulVec_transpose]

private lemma dotProduct_mulVec_eq {m n : Type*} [Fintype m] [Fintype n]
    (u : m → ℝ) (A : Matrix m n ℝ) (v : n → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private noncomputable def estimatorWeight (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) : Fin N → ℝ :=
  (infoScalar h H N)⁻¹ • ((mmfbmCovMatrix h H N)⁻¹ *ᵥ obsTimeVec h N)

private lemma thetaHat_eq_sum_estimatorWeight {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) (z : Fin N → ℝ) :
    thetaHat h H N z = ∑ i : Fin N, estimatorWeight h H N i * z i := by
  have hsymm : ((mmfbmCovMatrix h H N)⁻¹).IsSymm :=
    (posDef_mmfbmCovMatrix hh hm hH N).inv.isHermitian.isSymm
  have hcross : obsTimeVec h N ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ z) =
      ((mmfbmCovMatrix h H N)⁻¹ *ᵥ obsTimeVec h N) ⬝ᵥ z := by
    rw [dotProduct_mulVec_eq, hsymm.eq]
  rw [thetaHat_def, hcross, div_eq_inv_mul, ← smul_eq_mul, ← smul_dotProduct, dotProduct]
  rfl

/-- Centered estimator error identity `ξ_N = α θ̂^{(N)}(U^{(N)})` for `N ≥ 1`. -/
theorem driftErrorSeq_eq_mul_mmfbmProcess {Ω : Type*} {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N)
    (θ α : ℝ) (B : Fin m → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    driftErrorSeq θ α h H B N ω = α * thetaHat h H N (gridSample h N (mmfbmProcess B) ω) := by
  have hd : infoScalar h H N ≠ 0 := (infoScalar_pos hh hm hH hN).ne'
  have hgrid : gridSample h N (driftedMmfbmProcess θ α B) ω =
      θ • obsTimeVec h N + α • gridSample h N (mmfbmProcess B) ω := by
    ext i
    simp [gridSample_apply, driftedMmfbmProcess_apply, coe_obsTimeNN hh.le]
  rw [driftErrorSeq_apply, hgrid, thetaHat_def, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← infoScalar_def, thetaHat_def]
  field_simp [hd]
  ring

/-- Measurability of `driftErrorSeq θ α h H B N`. -/
lemma measurable_driftErrorSeq {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {B : Fin m → ℝ≥0 → Ω → ℝ} (hB_m : ∀ r t, Measurable (B r t))
    (θ α h : ℝ) (H : Fin m → ℝ) (N : ℕ) :
    Measurable (driftErrorSeq θ α h H B N) := by
  simp only [driftErrorSeq_def, thetaHat_def, dotProduct, Matrix.mulVec, gridSample_apply,
    driftedMmfbmProcess_apply, mmfbmProcess_apply]
  fun_prop

/-- **Theorem 4.8 (Joint Gaussianity)**: `(ξ_{k+1})_{k : ℕ}` is a Gaussian process on
`(Ω, P)`. -/
theorem isGaussianProcess_driftErrorSeq {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (θ α : ℝ) :
    IsGaussianProcess (fun k : ℕ ↦ driftErrorSeq θ α h H B (k + 1)) P := by
  have hU_gp : IsGaussianProcess (mmfbmProcess B) P := mmfbmProcess_isGaussianProcess hm hB
  refine hU_gp.of_isGaussianProcess fun k ↦ ?_
  let N : ℕ := k + 1
  have hN : 1 ≤ N := Nat.succ_pos k
  let I : Finset ℝ≥0 := Finset.univ.image fun i : Fin N ↦ obsTimeNN h (i.1 + 1)
  let L₀ : (I → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ i : Fin N, (α * estimatorWeight h H N i) *
        x ⟨obsTimeNN h (i.1 + 1), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [Pi.smul_apply]
        change (∑ i : Fin N, (α * estimatorWeight h H N i) *
          (c * x ⟨obsTimeNN h (i.1 + 1), _⟩)) = c * _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring }
  refine ⟨I, L₀.toContinuousLinearMap, fun ω ↦ ?_⟩
  rw [driftErrorSeq_eq_mul_mmfbmProcess hh hm hH hN,
    thetaHat_eq_sum_estimatorWeight hh hm hH N, Finset.mul_sum]
  change (∑ i : Fin N, α * (estimatorWeight h H N i * gridSample h N (mmfbmProcess B) ω i)) =
    ∑ i : Fin N, (α * estimatorWeight h H N i) *
      (I.restrict (fun x ↦ mmfbmProcess B x ω))
        ⟨obsTimeNN h (i.1 + 1), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.restrict_def, gridSample_apply, mul_assoc]

/-- **Theorem 4.8 (Joint Gaussianity on `N ≥ 1`)**: `(ξ_N)_{N ≥ 1}` is a Gaussian process
on `(Ω, P)`. -/
theorem isGaussianProcess_driftErrorSeq_ge_one {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (θ α : ℝ) :
    IsGaussianProcess (fun N : {N : ℕ // 1 ≤ N} ↦ driftErrorSeq θ α h H B N.1) P := by
  have hgp := isGaussianProcess_driftErrorSeq hm hH hB hh θ α
  have hcomp : (fun N : {N : ℕ // 1 ≤ N} ↦ driftErrorSeq θ α h H B N.1) =
      (fun k : ℕ ↦ driftErrorSeq θ α h H B (k + 1)) ∘ (fun N : {N : ℕ // 1 ≤ N} ↦ N.1 - 1) := by
    ext N ω
    have hsub : N.1 - 1 + 1 = N.1 := Nat.sub_add_cancel N.2
    simp [hsub]
  rw [hcomp]
  exact hgp.comp_right _

/-- Square-integrability `MemLp (ξ_N) 2 P` for all `N ≥ 1`. -/
lemma memLp_driftErrorSeq {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (θ α : ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    MemLp (driftErrorSeq θ α h H B N) 2 P := by
  have hgp := isGaussianProcess_driftErrorSeq hm hH hB hh θ α
  have hsub : N - 1 + 1 = N := Nat.sub_add_cancel hN
  simpa [hsub] using (hgp.hasGaussianLaw_eval (N - 1)).memLp_two

/-- **Theorem 4.8 (Zero mean)**: `E[ξ_N] = 0` for all `N ≥ 1`. -/
theorem integral_driftErrorSeq {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (θ α : ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    ∫ ω, driftErrorSeq θ α h H B N ω ∂P = 0 := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure hm
  have hU_gp : IsGaussianProcess (mmfbmProcess B) P := mmfbmProcess_isGaussianProcess hm hB
  have hfn : driftErrorSeq θ α h H B N =
      ∑ i : Fin N, fun ω ↦ (α * estimatorWeight h H N i) *
        mmfbmProcess B (obsTimeNN h (i.1 + 1)) ω := by
    ext ω
    rw [driftErrorSeq_eq_mul_mmfbmProcess hh hm hH hN,
      thetaHat_eq_sum_estimatorWeight hh hm hH N, Finset.mul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gridSample_apply, mul_assoc]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun ω ↦ (α * estimatorWeight h H N i) *
        mmfbmProcess B (obsTimeNN h (i.1 + 1)) ω) P :=
    fun i _ ↦ (hU_gp.hasGaussianLaw_eval _).integrable.const_mul _
  rw [hfn]
  simp_rw [Finset.sum_apply]
  rw [integral_finsetSum (Finset.univ : Finset (Fin N)) hint]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [integral_const_mul, mmfbmProcess_integral_eval hB, mul_zero]

/-- **Theorem 4.8 (Eq. (4.7), ordered case)**: for `1 ≤ N₂ ≤ N₃`,
`Cov(ξ_{N₃}, ξ_{N₂}) = v_{N₃}`. -/
theorem cov_driftErrorSeq_of_le {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (θ α : ℝ)
    {N₂ N₃ : ℕ} (hN₂ : 1 ≤ N₂) (hN : N₂ ≤ N₃) :
    cov[driftErrorSeq θ α h H B N₃, driftErrorSeq θ α h H B N₂; P] =
      thetaVariance h H N₃ α := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure hm
  have hN₃ : 1 ≤ N₃ := hN₂.trans hN
  have hU_gp : IsGaussianProcess (mmfbmProcess B) P := mmfbmProcess_isGaussianProcess hm hB
  have hmem_U : ∀ N (k : Fin N),
      MemLp (fun ω ↦ gridSample h N (mmfbmProcess B) ω k) 2 P := fun N k ↦ by
    simp_rw [gridSample_apply]
    exact (hU_gp.hasGaussianLaw_eval _).memLp_two
  let u₃ : Fin N₃ → ℝ := estimatorWeight h H N₃
  let u₂ : Fin N₂ → ℝ := estimatorWeight h H N₂
  have hξ₃ : driftErrorSeq θ α h H B N₃ =
      fun ω ↦ ∑ a : Fin N₃, (α * u₃ a) * gridSample h N₃ (mmfbmProcess B) ω a := by
    ext ω
    rw [driftErrorSeq_eq_mul_mmfbmProcess hh hm hH hN₃,
      thetaHat_eq_sum_estimatorWeight hh hm hH N₃, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by dsimp [u₃]; ring
  have hξ₂ : driftErrorSeq θ α h H B N₂ =
      fun ω ↦ ∑ b : Fin N₂, (α * u₂ b) * gridSample h N₂ (mmfbmProcess B) ω b := by
    ext ω
    rw [driftErrorSeq_eq_mul_mmfbmProcess hh hm hH hN₂,
      thetaHat_eq_sum_estimatorWeight hh hm hH N₂, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by dsimp [u₂]; ring
  rw [hξ₃, hξ₂, covariance_fun_sum_fun_sum
    (fun a ↦ (hmem_U N₃ a).const_mul _) (fun b ↦ (hmem_U N₂ b).const_mul _)]
  have hquad :
      (∑ a : Fin N₃, ∑ b : Fin N₂,
        cov[fun ω ↦ (α * u₃ a) * gridSample h N₃ (mmfbmProcess B) ω a,
            fun ω ↦ (α * u₂ b) * gridSample h N₂ (mmfbmProcess B) ω b; P]) =
        α ^ 2 * (u₃ ⬝ᵥ ((mmfbmCovMatrix h H N₃ * (truncMatrix N₂ N₃)ᵀ) *ᵥ u₂)) := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right,
      cov_gridSample_mmfbmProcess hm hB hh.le hN a b]
    ring
  rw [hquad]
  have hΓ₃_inv : (mmfbmCovMatrix h H N₃)⁻¹ * mmfbmCovMatrix h H N₃ = 1 :=
    Matrix.nonsing_inv_mul _ (posDef_mmfbmCovMatrix hh hm hH N₃).det_pos.ne'.isUnit
  have hsymm₃ : ((mmfbmCovMatrix h H N₃)⁻¹).IsSymm :=
    (posDef_mmfbmCovMatrix hh hm hH N₃).inv.isHermitian.isSymm
  have hmat_assoc :
      u₃ ⬝ᵥ ((mmfbmCovMatrix h H N₃ * (truncMatrix N₂ N₃)ᵀ) *ᵥ u₂) =
        (infoScalar h H N₃)⁻¹ * (obsTimeVec h N₂ ⬝ᵥ u₂) := by
    dsimp [u₃, estimatorWeight]
    rw [smul_dotProduct, smul_eq_mul, ← Matrix.mulVec_mulVec, mulVec_dotProduct, hsymm₃.eq,
      Matrix.mulVec_mulVec, hΓ₃_inv, Matrix.one_mulVec, dotProduct_mulVec_eq,
      Matrix.transpose_transpose, truncMatrix_mulVec_obsTimeVec hN]
  have hu₂_dot : obsTimeVec h N₂ ⬝ᵥ u₂ = 1 := by
    dsimp [u₂, estimatorWeight]
    rw [dotProduct_smul, smul_eq_mul, ← infoScalar_def,
      inv_mul_cancel₀ (infoScalar_pos hh hm hH hN₂).ne']
  rw [hmat_assoc, hu₂_dot, mul_one, thetaVariance_def, div_eq_mul_inv]

/-- **Theorem 4.8 (Eq. (4.7))**: `Cov(ξ_N, ξ_{N'}) = v_{N ∨ N'}` for all `N, N' ≥ 1`. -/
theorem cov_driftErrorSeq {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (θ α : ℝ)
    {N N' : ℕ} (hN : 1 ≤ N) (hN' : 1 ≤ N') :
    cov[driftErrorSeq θ α h H B N, driftErrorSeq θ α h H B N'; P] =
      thetaVariance h H (max N N') α := by
  rcases le_total N' N with hle | hle
  · rw [max_eq_left hle]
    exact cov_driftErrorSeq_of_le hm hH hB hh θ α hN' hle
  · rw [max_eq_right hle, covariance_comm]
    exact cov_driftErrorSeq_of_le hm hH hB hh θ α hN hle

/-- **Theorem 4.8 (Eq. (4.7), expectation form)**:
`E[ξ_N ξ_{N'}] = v_{N ∨ N'}` for all `N, N' ≥ 1`. -/
theorem integral_mul_driftErrorSeq {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (θ α : ℝ)
    {N N' : ℕ} (hN : 1 ≤ N) (hN' : 1 ≤ N') :
    ∫ ω, driftErrorSeq θ α h H B N ω * driftErrorSeq θ α h H B N' ω ∂P =
      thetaVariance h H (max N N') α := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure hm
  have hcov := cov_driftErrorSeq hm hH hB hh θ α hN hN'
  rw [covariance_eq_sub (memLp_driftErrorSeq hm hH hB hh θ α hN)
    (memLp_driftErrorSeq hm hH hB hh θ α hN'),
    integral_driftErrorSeq hm hH hB hh θ α hN,
    integral_driftErrorSeq hm hH hB hh θ α hN', mul_zero, sub_zero] at hcov
  exact hcov

/-- **Theorem 4.8 (Uncorrelatedness of centered increments)**:
for `1 ≤ N₁ ≤ N₂ ≤ N₃ ≤ N₄`, `Cov(ξ_{N₄} - ξ_{N₃}, ξ_{N₂} - ξ_{N₁}) = 0`. -/
theorem cov_driftErrorSeq_incr_eq_zero {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (θ α : ℝ)
    {N₁ N₂ N₃ N₄ : ℕ} (hN₁ : 1 ≤ N₁) (hN₁₂ : N₁ ≤ N₂) (hN₂₃ : N₂ ≤ N₃) (hN₃₄ : N₃ ≤ N₄) :
    cov[driftErrorSeq θ α h H B N₄ - driftErrorSeq θ α h H B N₃,
        driftErrorSeq θ α h H B N₂ - driftErrorSeq θ α h H B N₁; P] = 0 := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure hm
  have hN₂ : 1 ≤ N₂ := hN₁.trans hN₁₂
  have hN₃ : 1 ≤ N₃ := hN₂.trans hN₂₃
  have hN₄ : 1 ≤ N₄ := hN₃.trans hN₃₄
  rw [covariance_sub_sub
    (memLp_driftErrorSeq hm hH hB hh θ α hN₄) (memLp_driftErrorSeq hm hH hB hh θ α hN₃)
    (memLp_driftErrorSeq hm hH hB hh θ α hN₂) (memLp_driftErrorSeq hm hH hB hh θ α hN₁),
    cov_driftErrorSeq hm hH hB hh θ α hN₄ hN₂, cov_driftErrorSeq hm hH hB hh θ α hN₄ hN₁,
    cov_driftErrorSeq hm hH hB hh θ α hN₃ hN₂, cov_driftErrorSeq hm hH hB hh θ α hN₃ hN₁,
    max_eq_left (hN₂₃.trans hN₃₄), max_eq_left ((hN₁₂.trans hN₂₃).trans hN₃₄),
    max_eq_left hN₂₃, max_eq_left (hN₁₂.trans hN₂₃)]
  ring

/-- **Theorem 4.8 (Uncorrelatedness of estimator increments)**:
for `1 ≤ N₁ ≤ N₂ ≤ N₃ ≤ N₄`, `Cov(θ̂^{(N₄)} - θ̂^{(N₃)}, θ̂^{(N₂)} - θ̂^{(N₁)}) = 0`. -/
theorem cov_thetaHat_incr_eq_zero {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (θ α : ℝ)
    {N₁ N₂ N₃ N₄ : ℕ} (hN₁ : 1 ≤ N₁) (hN₁₂ : N₁ ≤ N₂) (hN₂₃ : N₂ ≤ N₃) (hN₃₄ : N₃ ≤ N₄) :
    cov[fun ω ↦ thetaHat h H N₄ (gridSample h N₄ (driftedMmfbmProcess θ α B) ω) -
          thetaHat h H N₃ (gridSample h N₃ (driftedMmfbmProcess θ α B) ω),
        fun ω ↦ thetaHat h H N₂ (gridSample h N₂ (driftedMmfbmProcess θ α B) ω) -
          thetaHat h H N₁ (gridSample h N₁ (driftedMmfbmProcess θ α B) ω); P] = 0 := by
  have h1 : (fun ω ↦ thetaHat h H N₄ (gridSample h N₄ (driftedMmfbmProcess θ α B) ω) -
      thetaHat h H N₃ (gridSample h N₃ (driftedMmfbmProcess θ α B) ω)) =
      driftErrorSeq θ α h H B N₄ - driftErrorSeq θ α h H B N₃ := by
    ext ω; simp [driftErrorSeq_apply]
  have h2 : (fun ω ↦ thetaHat h H N₂ (gridSample h N₂ (driftedMmfbmProcess θ α B) ω) -
      thetaHat h H N₁ (gridSample h N₁ (driftedMmfbmProcess θ α B) ω)) =
      driftErrorSeq θ α h H B N₂ - driftErrorSeq θ α h H B N₁ := by
    ext ω; simp [driftErrorSeq_apply]
  rw [h1, h2]
  exact cov_driftErrorSeq_incr_eq_zero hm hH hB hh θ α hN₁ hN₁₂ hN₂₃ hN₃₄

/-- **Theorem 4.8 (Mutual independence of centered increments)**:
for any finite collection of non-overlapping intervals `1 ≤ a_i ≤ b_i` with `b_i ≤ a_j` for
`i < j`, the increments `(ξ_{b_i} - ξ_{a_i})_{i : Fin k}` are mutually independent. -/
theorem iIndepFun_driftErrorSeq_incr {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (θ α : ℝ)
    {k : ℕ} (a b : Fin k → ℕ) (ha : ∀ i : Fin k, 1 ≤ a i ∧ a i ≤ b i)
    (hdisj : ∀ i j : Fin k, i < j → b i ≤ a j) :
    iIndepFun (fun (i : Fin k) ω ↦
      driftErrorSeq θ α h H B (b i) ω - driftErrorSeq θ α h H B (a i) ω) P := by
  have hξ := isGaussianProcess_driftErrorSeq hm hH hB hh θ α
  let Z : Fin k → Ω → ℝ := fun i ω ↦
    driftErrorSeq θ α h H B (b i) ω - driftErrorSeq θ α h H B (a i) ω
  have hZ_gp : IsGaussianProcess Z P := by
    refine hξ.of_isGaussianProcess fun i ↦ ?_
    let I : Finset ℕ := {a i - 1, b i - 1}
    let L₀ : (I → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x ⟨b i - 1, by simp [I]⟩ - x ⟨a i - 1, by simp [I]⟩
        map_add' := fun x y ↦ by simp only [Pi.add_apply]; ring
        map_smul' := fun c x ↦ by
          simp only [Pi.smul_apply]
          change c * x ⟨b i - 1, _⟩ - c * x ⟨a i - 1, _⟩ =
            c * (x ⟨b i - 1, _⟩ - x ⟨a i - 1, _⟩)
          ring }
    refine ⟨I, L₀.toContinuousLinearMap, fun ω ↦ ?_⟩
    have ha_eq : a i - 1 + 1 = a i := Nat.sub_add_cancel (ha i).1
    have hb_eq : b i - 1 + 1 = b i := Nat.sub_add_cancel ((ha i).1.trans (ha i).2)
    change Z i ω = driftErrorSeq θ α h H B (b i - 1 + 1) ω -
      driftErrorSeq θ α h H B (a i - 1 + 1) ω
    rw [ha_eq, hb_eq]
  have hZ_gauss : HasGaussianLaw (fun ω ↦ (Z · ω)) P := by
    let U : Finset (Fin k) := Finset.univ
    let L₀ : (U → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
      { toFun := fun x i ↦ x ⟨i, Finset.mem_univ i⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hcomp : (fun ω ↦ (Z · ω)) = L₀.toContinuousLinearMap ∘
        (fun ω ↦ U.restrict (Z · ω)) := rfl
    rw [hcomp]
    exact (hZ_gp.hasGaussianLaw U).map L₀.toContinuousLinearMap
  refine hZ_gauss.iIndepFun_of_covariance_eq_zero fun i j hij ↦ ?_
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [covariance_comm]
    exact cov_driftErrorSeq_incr_eq_zero hm hH hB hh θ α
      (ha i).1 (ha i).2 (hdisj i j hlt) (ha j).2
  · exact cov_driftErrorSeq_incr_eq_zero hm hH hB hh θ α
      (ha j).1 (ha j).2 (hdisj j i hgt) (ha i).2

/-- **Theorem 4.8 (Mutual independence of estimator increments)**:
for any finite collection of non-overlapping intervals `1 ≤ a_i ≤ b_i` with `b_i ≤ a_j` for
`i < j`, the increments `(θ̂^{(b_i)} - θ̂^{(a_i)})_{i : Fin k}` are mutually independent. -/
theorem iIndepFun_thetaHat_incr {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (θ α : ℝ)
    {k : ℕ} (a b : Fin k → ℕ) (ha : ∀ i : Fin k, 1 ≤ a i ∧ a i ≤ b i)
    (hdisj : ∀ i j : Fin k, i < j → b i ≤ a j) :
    iIndepFun (fun (i : Fin k) ω ↦
      thetaHat h H (b i) (gridSample h (b i) (driftedMmfbmProcess θ α B) ω) -
        thetaHat h H (a i) (gridSample h (a i) (driftedMmfbmProcess θ α B) ω)) P := by
  have heq : (fun (i : Fin k) ω ↦
      thetaHat h H (b i) (gridSample h (b i) (driftedMmfbmProcess θ α B) ω) -
        thetaHat h H (a i) (gridSample h (a i) (driftedMmfbmProcess θ α B) ω)) =
      fun (i : Fin k) ω ↦ driftErrorSeq θ α h H B (b i) ω - driftErrorSeq θ α h H B (a i) ω := by
    ext i ω; simp [driftErrorSeq_apply]
  rw [heq]
  exact iIndepFun_driftErrorSeq_incr hm hH hB hh θ α a b ha hdisj

/-- **Theorem 4.8 (Pairwise independence of centered increments)**:
for `1 ≤ N₁ ≤ N₂ ≤ N₃ ≤ N₄`, `ξ_{N₄} - ξ_{N₃}` and `ξ_{N₂} - ξ_{N₁}` are independent. -/
theorem indepFun_driftErrorSeq_incr {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (θ α : ℝ)
    {N₁ N₂ N₃ N₄ : ℕ} (hN₁ : 1 ≤ N₁) (hN₁₂ : N₁ ≤ N₂) (hN₂₃ : N₂ ≤ N₃) (hN₃₄ : N₃ ≤ N₄) :
    IndepFun (driftErrorSeq θ α h H B N₄ - driftErrorSeq θ α h H B N₃)
      (driftErrorSeq θ α h H B N₂ - driftErrorSeq θ α h H B N₁) P := by
  let a : Fin 2 → ℕ := ![N₁, N₃]
  let b : Fin 2 → ℕ := ![N₂, N₄]
  have ha : ∀ i : Fin 2, 1 ≤ a i ∧ a i ≤ b i := fun i ↦ by
    fin_cases i
    · exact ⟨hN₁, hN₁₂⟩
    · exact ⟨(hN₁.trans hN₁₂).trans hN₂₃, hN₃₄⟩
  have hdisj : ∀ i j : Fin 2, i < j → b i ≤ a j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij
    exact hN₂₃
  exact (iIndepFun_driftErrorSeq_incr hm hH hB hh θ α a b ha hdisj).indepFun
    (show (1 : Fin 2) ≠ 0 by decide)

/-- **Theorem 4.8 (Pairwise independence of estimator increments)**:
for `1 ≤ N₁ ≤ N₂ ≤ N₃ ≤ N₄`, `θ̂^{(N₄)} - θ̂^{(N₃)}` and `θ̂^{(N₂)} - θ̂^{(N₁)}` are
independent. -/
theorem indepFun_thetaHat_incr {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (θ α : ℝ)
    {N₁ N₂ N₃ N₄ : ℕ} (hN₁ : 1 ≤ N₁) (hN₁₂ : N₁ ≤ N₂) (hN₂₃ : N₂ ≤ N₃) (hN₃₄ : N₃ ≤ N₄) :
    IndepFun
      (fun ω ↦ thetaHat h H N₄ (gridSample h N₄ (driftedMmfbmProcess θ α B) ω) -
        thetaHat h H N₃ (gridSample h N₃ (driftedMmfbmProcess θ α B) ω))
      (fun ω ↦ thetaHat h H N₂ (gridSample h N₂ (driftedMmfbmProcess θ α B) ω) -
        thetaHat h H N₁ (gridSample h N₁ (driftedMmfbmProcess θ α B) ω)) P := by
  have h1 : (fun ω ↦ thetaHat h H N₄ (gridSample h N₄ (driftedMmfbmProcess θ α B) ω) -
      thetaHat h H N₃ (gridSample h N₃ (driftedMmfbmProcess θ α B) ω)) =
      driftErrorSeq θ α h H B N₄ - driftErrorSeq θ α h H B N₃ := by
    ext ω; simp [driftErrorSeq_apply]
  have h2 : (fun ω ↦ thetaHat h H N₂ (gridSample h N₂ (driftedMmfbmProcess θ α B) ω) -
      thetaHat h H N₁ (gridSample h N₁ (driftedMmfbmProcess θ α B) ω)) =
      driftErrorSeq θ α h H B N₂ - driftErrorSeq θ α h H B N₁ := by
    ext ω; simp [driftErrorSeq_apply]
  rw [h1, h2]
  exact indepFun_driftErrorSeq_incr hm hH hB hh θ α hN₁ hN₁₂ hN₂₃ hN₃₄

/-- Backward orthogonal increment property: for `1 ≤ N₁ ≤ N₂`,
`Cov(ξ_{N₁} - ξ_{N₂}, ξ_{N₂}) = 0`. -/
theorem cov_driftErrorSeq_sub_self_eq_zero {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (θ α : ℝ)
    {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N₂) :
    cov[driftErrorSeq θ α h H B N₁ - driftErrorSeq θ α h H B N₂,
        driftErrorSeq θ α h H B N₂; P] = 0 := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure hm
  have hN₂ : 1 ≤ N₂ := hN₁.trans hN
  rw [covariance_sub_left (memLp_driftErrorSeq hm hH hB hh θ α hN₁)
    (memLp_driftErrorSeq hm hH hB hh θ α hN₂) (memLp_driftErrorSeq hm hH hB hh θ α hN₂),
    cov_driftErrorSeq hm hH hB hh θ α hN₁ hN₂, cov_driftErrorSeq hm hH hB hh θ α hN₂ hN₂,
    max_eq_right hN, max_self, sub_self]

/-- Backward independent increment property: for `1 ≤ N₁ ≤ N₂`,
`θ̂^{(N₁)} - θ̂^{(N₂)}` is independent of `θ̂^{(N₂)}`. -/
theorem indepFun_thetaHat_sub_self {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (θ α : ℝ)
    {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N₂) :
    IndepFun
      (fun ω ↦ thetaHat h H N₁ (gridSample h N₁ (driftedMmfbmProcess θ α B) ω) -
        thetaHat h H N₂ (gridSample h N₂ (driftedMmfbmProcess θ α B) ω))
      (fun ω ↦ thetaHat h H N₂ (gridSample h N₂ (driftedMmfbmProcess θ α B) ω)) P := by
  have hξ := isGaussianProcess_driftErrorSeq hm hH hB hh θ α
  have hN₂ : 1 ≤ N₂ := hN₁.trans hN
  let Y : Fin 2 → Ω → ℝ := ![
    driftErrorSeq θ α h H B N₁ - driftErrorSeq θ α h H B N₂,
    driftErrorSeq θ α h H B N₂]
  have hY_gp : IsGaussianProcess Y P := by
    refine hξ.of_isGaussianProcess fun i ↦ ?_
    let I : Finset ℕ := {N₁ - 1, N₂ - 1}
    have h1 : N₁ - 1 + 1 = N₁ := Nat.sub_add_cancel hN₁
    have h2 : N₂ - 1 + 1 = N₂ := Nat.sub_add_cancel hN₂
    fin_cases i
    · let L₀ : (I → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun x ↦ x ⟨N₁ - 1, by simp [I]⟩ - x ⟨N₂ - 1, by simp [I]⟩
          map_add' := fun x y ↦ by simp only [Pi.add_apply]; ring
          map_smul' := fun c x ↦ by
            simp only [Pi.smul_apply]
            change c * x ⟨N₁ - 1, _⟩ - c * x ⟨N₂ - 1, _⟩ =
              c * (x ⟨N₁ - 1, _⟩ - x ⟨N₂ - 1, _⟩)
            ring }
      refine ⟨I, L₀.toContinuousLinearMap, fun ω ↦ ?_⟩
      change driftErrorSeq θ α h H B N₁ ω - driftErrorSeq θ α h H B N₂ ω =
        driftErrorSeq θ α h H B (N₁ - 1 + 1) ω - driftErrorSeq θ α h H B (N₂ - 1 + 1) ω
      rw [h1, h2]
    · let L₀ : (I → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun x ↦ x ⟨N₂ - 1, by simp [I]⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      refine ⟨I, L₀.toContinuousLinearMap, fun ω ↦ ?_⟩
      change driftErrorSeq θ α h H B N₂ ω = driftErrorSeq θ α h H B (N₂ - 1 + 1) ω
      rw [h2]
  have hpair : HasGaussianLaw (fun ω ↦ (Y 0 ω, Y 1 ω)) P := by
    let U : Finset (Fin 2) := Finset.univ
    let L₀ : (U → ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun x ↦ (x ⟨0, Finset.mem_univ _⟩, x ⟨1, Finset.mem_univ _⟩)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hcomp : (fun ω ↦ (Y 0 ω, Y 1 ω)) = L₀.toContinuousLinearMap ∘
        (fun ω ↦ U.restrict (Y · ω)) := rfl
    rw [hcomp]
    exact (hY_gp.hasGaussianLaw U).map L₀.toContinuousLinearMap
  have hind := hpair.indepFun_of_covariance_eq_zero
    (cov_driftErrorSeq_sub_self_eq_zero hm hH hB hh θ α hN₁ hN)
  have hind_add := hind.comp measurable_id (measurable_add_const θ)
  have heq1 : (fun ω ↦ thetaHat h H N₁ (gridSample h N₁ (driftedMmfbmProcess θ α B) ω) -
      thetaHat h H N₂ (gridSample h N₂ (driftedMmfbmProcess θ α B) ω)) = Y 0 := by
    ext ω; simp [Y, driftErrorSeq_apply]
  have heq2 : (fun ω ↦ thetaHat h H N₂ (gridSample h N₂ (driftedMmfbmProcess θ α B) ω)) =
      (fun x : ℝ ↦ x + θ) ∘ Y 1 := by
    ext ω; simp [Y, driftErrorSeq_apply]
  rwa [heq1, heq2]

end IndependentIncrementsTheorem

section BrownianTimeChangeAndSecondProof

/-- **Corollary 4.9 (Increment variance identity)**: for `1 ≤ N₁ ≤ N₂`,
`Var(ξ_{N₂} - ξ_{N₁}) = v_{N₁} - v_{N₂}`. -/
theorem variance_driftErrorSeq_sub {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (θ α : ℝ)
    {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N₂) :
    Var[driftErrorSeq θ α h H B N₂ - driftErrorSeq θ α h H B N₁; P] =
      thetaVariance h H N₁ α - thetaVariance h H N₂ α := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure hm
  have hN₂ : 1 ≤ N₂ := hN₁.trans hN
  have hmem₁ := memLp_driftErrorSeq hm hH hB hh θ α hN₁
  have hmem₂ := memLp_driftErrorSeq hm hH hB hh θ α hN₂
  rw [← covariance_self (hmem₂.sub hmem₁).aemeasurable,
    covariance_sub_sub hmem₂ hmem₁ hmem₂ hmem₁,
    cov_driftErrorSeq hm hH hB hh θ α hN₂ hN₂, cov_driftErrorSeq hm hH hB hh θ α hN₂ hN₁,
    cov_driftErrorSeq hm hH hB hh θ α hN₁ hN₂, cov_driftErrorSeq hm hH hB hh θ α hN₁ hN₁,
    max_self, max_eq_left hN, max_eq_right hN, max_self]
  ring

/-- Monotonicity of the Fisher information scalar: `d_{N₁} ≤ d_{N₂}` for `1 ≤ N₁ ≤ N₂`. -/
theorem infoScalar_mono {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N₂) :
    infoScalar h H N₁ ≤ infoScalar h H N₂ := by
  have hN₂ : 1 ≤ N₂ := hN₁.trans hN
  have hΓ₂ : (mmfbmCovMatrix h H N₂).PosDef := posDef_mmfbmCovMatrix hh hm hH N₂
  have hΓ₂_inv : mmfbmCovMatrix h H N₂ * (mmfbmCovMatrix h H N₂)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hΓ₂.det_pos.ne'.isUnit
  have hΓ₂_inv' : (mmfbmCovMatrix h H N₂)⁻¹ * mmfbmCovMatrix h H N₂ = 1 :=
    Matrix.nonsing_inv_mul _ hΓ₂.det_pos.ne'.isUnit
  have hsymm₂ : ((mmfbmCovMatrix h H N₂)⁻¹).IsSymm := hΓ₂.inv.isHermitian.isSymm
  have hsymm₁ : ((mmfbmCovMatrix h H N₁)⁻¹).IsSymm :=
    (posDef_mmfbmCovMatrix hh hm hH N₁).inv.isHermitian.isSymm
  let J : Matrix (Fin N₁) (Fin N₂) ℝ := truncMatrix N₁ N₂
  let u₂ : Fin N₂ → ℝ := (mmfbmCovMatrix h H N₂)⁻¹ *ᵥ obsTimeVec h N₂
  let u₁ : Fin N₁ → ℝ := (mmfbmCovMatrix h H N₁)⁻¹ *ᵥ obsTimeVec h N₁
  have hquad_nn : 0 ≤ (u₂ - Jᵀ *ᵥ u₁) ⬝ᵥ (mmfbmCovMatrix h H N₂ *ᵥ (u₂ - Jᵀ *ᵥ u₁)) :=
    hΓ₂.posSemidef.dotProduct_mulVec_nonneg _
  have h22 : u₂ ⬝ᵥ (mmfbmCovMatrix h H N₂ *ᵥ u₂) = infoScalar h H N₂ := by
    dsimp [u₂]
    rw [Matrix.mulVec_mulVec, hΓ₂_inv, Matrix.one_mulVec, mulVec_dotProduct, hsymm₂.eq,
      infoScalar_def]
  have h21 : u₂ ⬝ᵥ (mmfbmCovMatrix h H N₂ *ᵥ (Jᵀ *ᵥ u₁)) = infoScalar h H N₁ := by
    dsimp [u₂, u₁]
    rw [dotProduct_mulVec_eq, (isSymm_mmfbmCovMatrix h H N₂).eq, Matrix.mulVec_mulVec,
      hΓ₂_inv, Matrix.one_mulVec, dotProduct_mulVec_eq, Matrix.transpose_transpose,
      truncMatrix_mulVec_obsTimeVec hN, infoScalar_def]
  have h12 : (Jᵀ *ᵥ u₁) ⬝ᵥ (mmfbmCovMatrix h H N₂ *ᵥ u₂) = infoScalar h H N₁ := by
    rw [dotProduct_mulVec_eq, (isSymm_mmfbmCovMatrix h H N₂).eq, dotProduct_comm]
    exact h21
  have h11 : (Jᵀ *ᵥ u₁) ⬝ᵥ (mmfbmCovMatrix h H N₂ *ᵥ (Jᵀ *ᵥ u₁)) = infoScalar h H N₁ := by
    calc (Jᵀ *ᵥ u₁) ⬝ᵥ (mmfbmCovMatrix h H N₂ *ᵥ (Jᵀ *ᵥ u₁))
        = u₁ ⬝ᵥ (Jᵀᵀ *ᵥ (mmfbmCovMatrix h H N₂ *ᵥ (Jᵀ *ᵥ u₁))) := mulVec_dotProduct Jᵀ u₁ _
      _ = u₁ ⬝ᵥ ((J * mmfbmCovMatrix h H N₂ * Jᵀ) *ᵥ u₁) := by
          rw [Matrix.transpose_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = u₁ ⬝ᵥ (mmfbmCovMatrix h H N₁ *ᵥ u₁) := by
          dsimp [J]
          rw [truncMatrix_mul_mmfbmCovMatrix_mul_transpose hN h H]
      _ = infoScalar h H N₁ := by
          dsimp [u₁]
          rw [Matrix.mulVec_mulVec,
            Matrix.mul_nonsing_inv _ (posDef_mmfbmCovMatrix hh hm hH N₁).det_pos.ne'.isUnit,
            Matrix.one_mulVec, mulVec_dotProduct, hsymm₁.eq, infoScalar_def]
  rw [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, dotProduct_sub,
    h22, h21, h12, h11] at hquad_nn
  linarith

/-- **Corollary 4.9 (Monotonicity of `v_N`)**: for `1 ≤ N₁ ≤ N₂`,
`thetaVariance h H N₂ α ≤ thetaVariance h H N₁ α`. -/
theorem thetaVariance_antitone {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N₂)
    (α : ℝ) :
    thetaVariance h H N₂ α ≤ thetaVariance h H N₁ α := by
  rw [thetaVariance_def, thetaVariance_def]
  exact div_le_div_of_nonneg_left (sq_nonneg α) (infoScalar_pos hh hm hH hN₁)
    (infoScalar_mono hh hm hH hN₁ hN)

/-- Nonnegativity of `thetaVariance h H N α` for `1 ≤ N`. -/
lemma thetaVariance_nonneg_of_pos {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (α : ℝ) :
    0 ≤ thetaVariance h H N α := by
  rw [thetaVariance_def]
  exact div_nonneg (sq_nonneg α) (infoScalar_pos hh hm hH hN).le

/-- **Corollary 4.9**: the variance sequence `(v_N)_{N ≥ 1}` is nonincreasing with
`v_N → 0`, and there exists a probability space `(Ω_W, P_W)` and a standard Brownian motion
`W : ℝ≥0 → Ω_W → ℝ` starting identically at `0` with continuous paths such that
`(θ̂^{(N)} - θ)_{N ≥ 1}` has the exact same law on `ℕ → ℝ` (product σ-algebra) as
`(W(v_N))_{N ≥ 1}`. -/
theorem exists_brownian_timeChange_law {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (θ α : ℝ) :
    (∀ ⦃N₁ N₂ : ℕ⦄, 1 ≤ N₁ → N₁ ≤ N₂ → thetaVariance h H N₂ α ≤ thetaVariance h H N₁ α) ∧
    Tendsto (fun N : ℕ ↦ thetaVariance h H N α) atTop (𝓝 0) ∧
    ∃ (Ω_W : Type) (_ : MeasurableSpace Ω_W) (P_W : Measure Ω_W)
      (_ : IsProbabilityMeasure P_W) (W : ℝ≥0 → Ω_W → ℝ),
      IsBrownianReal W P_W ∧
      (∀ ω', W 0 ω' = 0 ∧ Continuous (fun t ↦ W t ω')) ∧
      P.map (fun ω (k : ℕ) ↦
        thetaHat h H (k + 1) (gridSample h (k + 1) (driftedMmfbmProcess θ α B) ω) - θ) =
      P_W.map (fun ω' (k : ℕ) ↦ W ⟨thetaVariance h H (k + 1) α,
        thetaVariance_nonneg_of_pos hh hm hH (Nat.succ_pos k) α⟩ ω') := by
  refine ⟨fun N₁ N₂ hN₁ hN ↦ thetaVariance_antitone hh hm hH hN₁ hN α,
    tendsto_thetaVariance_zero hh hm hH α, ?_⟩
  obtain ⟨Ω_W, mΩ_W, P_W, hP_W, W, hW_bm, hW_path, _, _⟩ :=
    ProbabilityTheory.exists_standard_brownian_motion
  let vNN : ℕ → ℝ≥0 := fun k ↦
    ⟨thetaVariance h H (k + 1) α, thetaVariance_nonneg_of_pos hh hm hH (Nat.succ_pos k) α⟩
  let K : ℕ → ℕ → ℝ := fun k k' ↦ thetaVariance h H (max (k + 1) (k' + 1)) α
  let X : ℕ → Ω → ℝ := fun k ω ↦ driftErrorSeq θ α h H B (k + 1) ω
  have hX_meas : ∀ k : ℕ, Measurable (X k) := fun k ↦
    measurable_driftErrorSeq hB.measurable θ α h H (k + 1)
  have hX_gp : IsGaussianProcess X P := isGaussianProcess_driftErrorSeq hm hH hB hh θ α
  have hX_mean : ∀ k : ℕ, ∫ ω, X k ω ∂P = 0 := fun k ↦
    integral_driftErrorSeq hm hH hB hh θ α (Nat.succ_pos k)
  have hX_cov : ∀ k k' : ℕ, cov[X k, X k'; P] = K k k' := fun k k' ↦
    cov_driftErrorSeq hm hH hB hh θ α (Nat.succ_pos k) (Nat.succ_pos k')
  obtain ⟨hK₁, hlaw₁⟩ :=
    map_eq_gaussianProcessLaw_of_isGaussianProcess hX_meas hX_gp hX_mean hX_cov
  let W_meas : ℕ → Ω_W → ℝ := fun k ↦ (hW_bm.aemeasurable (vNN k)).mk (W (vNN k))
  have hW_ae : ∀ k : ℕ, W (vNN k) =ᵐ[P_W] W_meas k := fun k ↦
    (hW_bm.aemeasurable (vNN k)).ae_eq_mk
  have hWmeas_meas : ∀ k : ℕ, Measurable (W_meas k) := fun k ↦
    (hW_bm.aemeasurable (vNN k)).measurable_mk
  have hWmeas_gp : IsGaussianProcess W_meas P_W :=
    (hW_bm.isGaussianProcess.comp_right vNN).congr hW_ae
  have hWmeas_mean : ∀ k : ℕ, ∫ ω', W_meas k ω' ∂P_W = 0 := fun k ↦ by
    rw [← integral_congr_ae (hW_ae k)]
    exact hW_bm.integral_eval (vNN k)
  have hWmeas_cov : ∀ k k' : ℕ, cov[W_meas k, W_meas k'; P_W] = K k k' := fun k k' ↦ by
    have hmem_meas : ∀ j : ℕ, MemLp (W_meas j) 2 P_W := fun j ↦
      (hWmeas_gp.hasGaussianLaw_eval j).memLp_two
    have hmem_W : ∀ j : ℕ, MemLp (W (vNN j)) 2 P_W := fun j ↦
      (hmem_meas j).ae_eq (hW_ae j).symm
    rw [covariance_eq_sub (hmem_meas k) (hmem_meas k'),
      integral_congr_ae ((hW_ae k).symm.mul (hW_ae k').symm),
      ← integral_congr_ae (hW_ae k), ← integral_congr_ae (hW_ae k'),
      ← covariance_eq_sub (hmem_W k) (hmem_W k'),
      hW_bm.covariance_fun_eval (vNN k) (vNN k')]
    rcases le_total k k' with hle | hle
    · have hle' : k + 1 ≤ k' + 1 := Nat.succ_le_succ hle
      have hv_le : vNN k' ≤ vNN k :=
        Subtype.coe_le_coe.mp (thetaVariance_antitone hh hm hH (Nat.succ_pos k) hle' α)
      have hmax : max (k + 1) (k' + 1) = k' + 1 := Nat.max_eq_right hle'
      dsimp [K]
      rw [hmax, min_eq_right hv_le]
      rfl
    · have hle' : k' + 1 ≤ k + 1 := Nat.succ_le_succ hle
      have hv_le : vNN k ≤ vNN k' :=
        Subtype.coe_le_coe.mp (thetaVariance_antitone hh hm hH (Nat.succ_pos k') hle' α)
      have hmax : max (k + 1) (k' + 1) = k + 1 := Nat.max_eq_left hle'
      dsimp [K]
      rw [hmax, min_eq_left hv_le]
      rfl
  obtain ⟨hK₂, hlaw₂⟩ :=
    map_eq_gaussianProcessLaw_of_isGaussianProcess hWmeas_meas hWmeas_gp hWmeas_mean hWmeas_cov
  have hpath_ae : (fun ω' (k : ℕ) ↦ W (vNN k) ω') =ᵐ[P_W] (fun ω' (k : ℕ) ↦ W_meas k ω') := by
    filter_upwards [ae_all_iff.mpr hW_ae] with ω' hω'
    ext k
    exact hω' k
  refine ⟨Ω_W, mΩ_W, P_W, hP_W, W, hW_bm, hW_path, ?_⟩
  change P.map (fun ω k ↦ X k ω) = P_W.map (fun ω' k ↦ W (vNN k) ω')
  rw [Measure.map_congr hpath_ae, hlaw₁, ← hlaw₂]

/-- Measurability of the convergence-to-zero set `{x : ℕ → ℝ | Tendsto x atTop (𝓝 0)}` in the
product σ-algebra on `ℕ → ℝ` (Remark 4.10). -/
theorem measurableSet_tendsto_zero :
    MeasurableSet {x : ℕ → ℝ | Tendsto x atTop (𝓝 0)} := by
  have heq : {x : ℕ → ℝ | Tendsto x atTop (𝓝 0)} =
      ⋂ n : ℕ, ⋃ M : ℕ, ⋂ k : ℕ, ⋂ (_ : M ≤ k),
        {x : ℕ → ℝ | |x k| < 1 / ((n : ℝ) + 1)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Metric.tendsto_atTop,
      Real.dist_eq, sub_zero]
    constructor
    · intro hx n
      exact hx (1 / ((n : ℝ) + 1)) (by positivity)
    · intro hx ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨M, hM⟩ := hx n
      exact ⟨M, fun k hk ↦ (hM k hk).trans hn⟩
  rw [heq]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun M ↦
    MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ ?_
  have hset : {x : ℕ → ℝ | |x k| < 1 / ((n : ℝ) + 1)} =
      (fun x : ℕ → ℝ ↦ x k) ⁻¹' Metric.ball (0 : ℝ) (1 / ((n : ℝ) + 1)) := by
    ext x; simp
  rw [hset]
  exact measurableSet_ball.preimage (measurable_pi_apply k)

/-- **Remark 4.10**: second, moment-free proof of strong consistency `θ̂^{(N)} → θ`
almost surely as `N → ∞`, deduced directly from the sequence-space Brownian time-change law
identity (Corollary 4.9) and path continuity of Brownian motion at `0`. -/
theorem ae_tendsto_thetaHat_of_brownian_timeChange {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H)
    {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsMultiMixedFbmFamily H B P)
    {h : ℝ} (hh : 0 < h) (θ α : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
      thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω)) atTop (𝓝 θ) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure hm
  obtain ⟨_, hv_tend, Ω_W, mΩ_W, P_W, hP_W, W, hW_bm, hW_path, hlaw⟩ :=
    exists_brownian_timeChange_law hm hH hB hh θ α
  let vNN : ℕ → ℝ≥0 := fun k ↦
    ⟨thetaVariance h H (k + 1) α, thetaVariance_nonneg_of_pos hh hm hH (Nat.succ_pos k) α⟩
  let Φ : Ω → (ℕ → ℝ) := fun ω k ↦
    thetaHat h H (k + 1) (gridSample h (k + 1) (driftedMmfbmProcess θ α B) ω) - θ
  let Ψ : Ω_W → (ℕ → ℝ) := fun ω' k ↦ W (vNN k) ω'
  let Λ : Set (ℕ → ℝ) := {x : ℕ → ℝ | Tendsto x atTop (𝓝 0)}
  have hΛ : MeasurableSet Λ := measurableSet_tendsto_zero
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun k ↦
    measurable_driftErrorSeq hB.measurable θ α h H (k + 1)
  have hΨ_aemeas : AEMeasurable Ψ P_W := aemeasurable_pi_iff.mpr fun k ↦
    hW_bm.aemeasurable (vNN k)
  have hv_nn_tend : Tendsto vNN atTop (𝓝 (0 : ℝ≥0)) := by
    rw [← NNReal.tendsto_coe]
    exact hv_tend.comp (tendsto_add_atTop_nat 1)
  have hΨ_pre : Ψ ⁻¹' Λ = Set.univ := by
    ext ω'
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true, Ψ, Λ]
    have hcont0 : Tendsto (fun t : ℝ≥0 ↦ W t ω') (𝓝 0) (𝓝 (W 0 ω')) :=
      (hW_path ω').2.continuousAt.tendsto
    rw [(hW_path ω').1] at hcont0
    exact hcont0.comp hv_nn_tend
  have hprob : P (Φ ⁻¹' Λ) = 1 := by
    rw [← Measure.map_apply hΦ_meas hΛ, hlaw,
      Measure.map_apply_of_aemeasurable hΨ_aemeas hΛ, hΨ_pre, measure_univ]
  have hae_sub : ∀ᵐ ω ∂P, Tendsto (Φ ω) atTop (𝓝 0) := by
    rw [ae_iff]
    have hcompl : {ω | ¬ Tendsto (Φ ω) atTop (𝓝 0)} = (Φ ⁻¹' Λ)ᶜ := rfl
    rw [hcompl, measure_compl (hΛ.preimage hΦ_meas) (measure_ne_top P _), hprob,
      measure_univ, tsub_self]
  filter_upwards [hae_sub] with ω hω
  have hadd : Tendsto (fun k : ℕ ↦
      thetaHat h H (k + 1) (gridSample h (k + 1) (driftedMmfbmProcess θ α B) ω))
      atTop (𝓝 θ) := by
    have h := hω.add_const θ
    simpa [Φ, sub_add_cancel, zero_add] using h
  exact (tendsto_add_atTop_iff_nat 1).mp hadd

end BrownianTimeChangeAndSecondProof

section DependentDataContrastAndWitness

/-- **Remark 4.11 (Positive lag-1 increment covariance of observed process)**:
under Assumption 2.1 (`H_r ∈ (1/2, 1)`) and `α ≠ 0`, consecutive increments
`Z(t_2) - Z(t_1)` and `Z(t_1) - Z(t_0)` of the observed process are strictly positively
correlated (`Cov > 0`), in contrast to the uncorrelated/independent increments of `θ̂^{(N)}`. -/
theorem cov_observed_incr_pos_of_longMemory {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsLongMemoryHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (θ : ℝ) {α : ℝ} (hα : α ≠ 0)
    {N : ℕ} (hN : 2 ≤ N) :
    0 < cov[fun ω ↦ gridIncr h N (driftedMmfbmProcess θ α B) ω ⟨1, hN⟩,
            fun ω ↦ gridIncr h N (driftedMmfbmProcess θ α B) ω ⟨0, by omega⟩; P] := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure hm
  have hU_gp : IsGaussianProcess (mmfbmProcess B) P := mmfbmProcess_isGaussianProcess hm hB
  have hincr_eq (i : Fin N) :
      (fun ω ↦ gridIncr h N (driftedMmfbmProcess θ α B) ω i) =
        fun ω ↦ θ * h + α * gridIncr h N (mmfbmProcess B) ω i := by
    ext ω
    simp only [gridIncr_apply, driftedMmfbmProcess_apply, coe_obsTimeNN hh.le, obsTime_apply]
    push_cast
    ring
  have hmem_U (i : Fin N) : MemLp (fun ω ↦ gridIncr h N (mmfbmProcess B) ω i) 2 P := by
    simp_rw [gridIncr_apply]
    exact (hU_gp.hasGaussianLaw_eval _).memLp_two.sub (hU_gp.hasGaussianLaw_eval _).memLp_two
  rw [hincr_eq ⟨1, hN⟩, hincr_eq ⟨0, by omega⟩,
    covariance_const_add_left ((hmem_U ⟨1, hN⟩).const_mul α |>.integrable one_le_two),
    covariance_const_add_right ((hmem_U ⟨0, by omega⟩).const_mul α |>.integrable one_le_two),
    covariance_const_mul_left, covariance_const_mul_right,
    cov_gridIncr_mmfbmProcess hm
      (fun r ↦ (isValidHurstVector_iff.mp hH.isValidHurstVector r).1) hB hh.le N
      ⟨1, hN⟩ ⟨0, by omega⟩]
  have hcoeff : incrCovMatrix h H N ⟨1, hN⟩ ⟨0, by omega⟩ =
      (1 / 2 : ℝ) * ∑ r : Fin m, h ^ (2 * H r) * ((2 : ℝ) ^ (2 * H r) - 2) := by
    simp only [incrCovMatrix_apply, incrCovCoeff_def]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hH0 : 2 * H r ≠ 0 := by linarith [(isLongMemoryHurstVector_iff.mp hH r).1]
    have habs : Int.natAbs (((⟨1, hN⟩ : Fin N) : ℤ) - ((⟨0, by omega⟩ : Fin N) : ℤ)) = 1 := rfl
    rw [habs]
    norm_num
    simp [Real.zero_rpow hH0]
  have hsum_pos : 0 < (1 / 2 : ℝ) * ∑ r : Fin m, h ^ (2 * H r) * ((2 : ℝ) ^ (2 * H r) - 2) := by
    have hterm_pos : ∀ r : Fin m, 0 < h ^ (2 * H r) * ((2 : ℝ) ^ (2 * H r) - 2) := fun r ↦ by
      have hexp : (1 : ℝ) < 2 * H r := by linarith [(isLongMemoryHurstVector_iff.mp hH r).1]
      have h2pow : (2 : ℝ) < (2 : ℝ) ^ (2 * H r) := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp
      exact mul_pos (Real.rpow_pos_of_pos hh _) (sub_pos.mpr h2pow)
    have hfin_pos : 0 < ∑ r : Fin m, h ^ (2 * H r) * ((2 : ℝ) ^ (2 * H r) - 2) :=
      Finset.sum_pos (fun r _ ↦ hterm_pos r) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    positivity
  rw [hcoeff]
  have hα2 : 0 < α * α := mul_self_pos.mpr hα
  nlinarith

/-- **Remark 4.11 (Non-independence of observed increments)**:
under Assumption 2.1 and `α ≠ 0`, consecutive increments `Z(t_2) - Z(t_1)` and
`Z(t_1) - Z(t_0)` of the observed process are not independent. -/
theorem not_indepFun_observed_incr_of_longMemory {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (hm : 0 < m) {H : Fin m → ℝ} (hH : IsLongMemoryHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (θ : ℝ)
    {α : ℝ} (hα : α ≠ 0) {N : ℕ} (hN : 2 ≤ N) :
    ¬ IndepFun (fun ω ↦ gridIncr h N (driftedMmfbmProcess θ α B) ω ⟨1, hN⟩)
        (fun ω ↦ gridIncr h N (driftedMmfbmProcess θ α B) ω ⟨0, by omega⟩) P := by
  intro hind
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure hm
  have hU_gp : IsGaussianProcess (mmfbmProcess B) P := mmfbmProcess_isGaussianProcess hm hB
  have hmem (i : Fin N) :
      MemLp (fun ω ↦ gridIncr h N (driftedMmfbmProcess θ α B) ω i) 2 P := by
    have hincr_eq :
        (fun ω ↦ gridIncr h N (driftedMmfbmProcess θ α B) ω i) =
          fun ω ↦ θ * h + α * (mmfbmProcess B (obsTimeNN h (i.1 + 1)) ω -
            mmfbmProcess B (obsTimeNN h i.1) ω) := by
      ext ω
      simp only [gridIncr_apply, driftedMmfbmProcess_apply, coe_obsTimeNN hh.le, obsTime_apply]
      push_cast
      ring
    rw [hincr_eq]
    exact (memLp_const (θ * h)).add
      (((hU_gp.hasGaussianLaw_eval _).memLp_two.sub
        (hU_gp.hasGaussianLaw_eval _).memLp_two).const_mul α)
  have hcov0 := hind.covariance_eq_zero (hmem ⟨1, hN⟩) (hmem ⟨0, by omega⟩)
  have hcov_pos := cov_observed_incr_pos_of_longMemory hm hH hB hh θ hα hN
  linarith

private lemma exists_measurable_isFractionalBrownianMotion {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P)
      (Y : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
      (∀ t : ℝ≥0, Measurable (Y t)) ∧ IsFractionalBrownianMotion H Y P := by
  obtain ⟨P, hP, X, hX_fbm, hX_cont, _, _⟩ := exists_continuous_isFractionalBrownianMotion hH0 hH1
  let qVal : ℕ × ℕ → ℝ≥0 := fun q ↦ ⟨(q.2 : ℝ) / ((q.1 : ℝ) + 1), by positivity⟩
  let g : ℕ × ℕ → (ℝ≥0 → ℝ) → ℝ := fun q ↦ (hX_fbm.aemeasurable (qVal q)).mk (X (qVal q))
  have hg_meas : ∀ q : ℕ × ℕ, Measurable (g q) := fun q ↦
    (hX_fbm.aemeasurable (qVal q)).measurable_mk
  have hg_ae : ∀ᵐ ω ∂P, ∀ q : ℕ × ℕ, g q ω = X (qVal q) ω :=
    ae_all_iff.mpr fun q ↦ (hX_fbm.aemeasurable (qVal q)).ae_eq_mk.symm
  let qIdx : ℝ≥0 → ℕ → ℕ × ℕ := fun t n ↦ (n, Nat.floor (((n : ℝ) + 1) * (t : ℝ)))
  have hqSeq_tendsto : ∀ t : ℝ≥0, Tendsto (fun n ↦ qVal (qIdx t n)) atTop (𝓝 t) := by
    intro t
    rw [← NNReal.tendsto_coe]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (g := fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * (t : ℝ))
    have hlt := Nat.lt_floor_add_one (((n : ℝ) + 1) * (t : ℝ))
    change ‖(Nat.floor (((n : ℝ) + 1) * (t : ℝ)) : ℝ) / ((n : ℝ) + 1) - (t : ℝ)‖ ≤
      1 / ((n : ℝ) + 1)
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg]
    · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn_pos]
      linarith
    · rw [sub_nonneg, div_le_iff₀ hn_pos]
      linarith
  let Y : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦
    (⨅ N : ℕ, ⨆ k : ℕ, (g (qIdx t (k + N)) ω : EReal)).toReal
  have hY_meas : ∀ t : ℝ≥0, Measurable (Y t) := fun t ↦
    measurable_ereal_toReal.comp <|
      Measurable.iInf fun N ↦ Measurable.iSup fun k ↦
        measurable_coe_real_ereal.comp (hg_meas (qIdx t (k + N)))
  have hY_indist : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y t ω = X t ω := by
    filter_upwards [hg_ae] with ω hω t
    have ht_lim : Tendsto (fun n ↦ (g (qIdx t n) ω : EReal)) atTop (𝓝 (X t ω : EReal)) := by
      have heq : (fun n ↦ (g (qIdx t n) ω : EReal)) =
          fun n ↦ (X (qVal (qIdx t n)) ω : EReal) :=
        funext fun n ↦ by rw [hω]
      rw [heq]
      exact (continuous_coe_real_ereal.continuousAt.tendsto).comp
        (((hX_cont ω).continuousAt.tendsto).comp (hqSeq_tendsto t))
    have hls : (⨅ N : ℕ, ⨆ k : ℕ, (g (qIdx t (k + N)) ω : EReal)) = (X t ω : EReal) := by
      have hls' := ht_lim.limsup_eq
      rw [Filter.limsup_eq_iInf_iSup_of_nat'] at hls'
      exact hls'
    simp only [Y, hls, EReal.toReal_coe]
  have hY_mod : IsModification P X Y := isModification_iff.mpr fun t ↦ by
    filter_upwards [hY_indist] with ω hω; exact (hω t).symm
  have hY_cont : ∀ᵐ ω ∂P, Continuous (Y · ω) := by
    filter_upwards [hY_indist] with ω hω
    rw [show (Y · ω) = (X · ω) from funext hω]
    exact hX_cont ω
  exact ⟨P, hP, Y, hY_meas, hX_fbm.congr hY_mod hY_cont⟩

/-- Unconditional nontrivial witness inhabiting Theorem 4.8,
Corollary 4.9, Remark 4.10, and Remark 4.11
simultaneously. -/
theorem exists_witness_independentIncrements :
    ∃ (h : ℝ) (m : ℕ) (H : Fin m → ℝ) (θ α : ℝ),
      0 < h ∧ 0 < m ∧ IsLongMemoryHurstVector H ∧ IsValidHurstVector H ∧ α ≠ 0 ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (B : Fin m → ℝ≥0 → Ω → ℝ),
        IsMultiMixedFbmFamily H B P ∧
        IsGaussianProcess (fun k : ℕ ↦ driftErrorSeq θ α h H B (k + 1)) P ∧
        (∀ {N N' : ℕ}, 1 ≤ N → 1 ≤ N' →
          cov[driftErrorSeq θ α h H B N, driftErrorSeq θ α h H B N'; P] =
            thetaVariance h H (max N N') α) ∧
        IndepFun
          (fun ω ↦ thetaHat h H 4 (gridSample h 4 (driftedMmfbmProcess θ α B) ω) -
            thetaHat h H 3 (gridSample h 3 (driftedMmfbmProcess θ α B) ω))
          (fun ω ↦ thetaHat h H 2 (gridSample h 2 (driftedMmfbmProcess θ α B) ω) -
            thetaHat h H 1 (gridSample h 1 (driftedMmfbmProcess θ α B) ω)) P ∧
        ¬ IndepFun
          (fun ω ↦ gridIncr h 2 (driftedMmfbmProcess θ α B) ω ⟨1, by omega⟩)
          (fun ω ↦ gridIncr h 2 (driftedMmfbmProcess θ α B) ω ⟨0, Nat.zero_lt_two⟩) P ∧
        (∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
          thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω)) atTop (𝓝 θ)) := by
  let H : Fin 1 → ℝ := fun _ ↦ (3 / 4 : ℝ)
  have hh : (0 : ℝ) < 1 := zero_lt_one
  have hm : (0 : ℕ) < 1 := zero_lt_one
  have hH_long : IsLongMemoryHurstVector H := by
    rw [isLongMemoryHurstVector_iff]
    intro _
    norm_num [H]
  have hH_val : IsValidHurstVector H := hH_long.isValidHurstVector
  have hα : (2 : ℝ) ≠ 0 := two_ne_zero
  obtain ⟨P, hP, Y, hY_meas, hY_fbm⟩ :=
    exists_measurable_isFractionalBrownianMotion (by norm_num : (0 : ℝ) < 3 / 4)
      (by norm_num : (3 / 4 : ℝ) ≤ 1)
  let B : Fin 1 → ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun _ ↦ Y
  have hind_B : iIndepFun (fun (r : Fin 1) (ω : ℝ≥0 → ℝ) (t : ℝ≥0) ↦ B r t ω) P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases h0 : (0 : Fin 1) ∈ S
    · have hS : S = {0} := by
        ext r; fin_cases r; simp [h0]
      simp [hS]
    · have hS : S = ∅ := by
        ext r; fin_cases r; simp [h0]
      simp [hS]
  have hB : IsMultiMixedFbmFamily H B P :=
    ⟨fun _ ↦ hY_meas, fun _ ↦ hY_fbm, hind_B⟩
  exact ⟨1, 1, H, 1, 2, hh, hm, hH_long, hH_val, hα,
    ℝ≥0 → ℝ, inferInstance, P, hP, B, hB,
    isGaussianProcess_driftErrorSeq hm hH_val hB hh 1 2,
    fun hN hN' ↦ cov_driftErrorSeq hm hH_val hB hh 1 2 hN hN',
    indepFun_thetaHat_incr hm hH_val hB hh 1 2 le_rfl (by omega) (by omega) (by omega),
    not_indepFun_observed_incr_of_longMemory hm hH_long hB hh 1 hα le_rfl,
    ae_tendsto_thetaHat_of_brownian_timeChange hm hH_val hB hh 1 2⟩

end DependentDataContrastAndWitness

end Papers.arxiv_2609_16976
