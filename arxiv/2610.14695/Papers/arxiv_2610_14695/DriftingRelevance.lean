module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bücker, "The price of a weak shadow
   variable: inference under nonignorable missingness as relevance vanishes", arXiv:2610.14695
   (v3), https://arxiv.org/abs/2610.14695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2610_14695.DriftingInvertibility
public import Papers.arxiv_2610_14695.RepresenterFactorization
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Topology.Instances.Matrix

/-!
# Drifting-Relevance Weak Limit, Non-Degeneracy, and Inconsistency

This module formalizes Parts 3–4 of Section 5.4 (Theorem 5.3,
eq. (20)) of Michael Bücker's "The price of a weak shadow variable: inference under
nonignorable missingness as relevance vanishes" (`arXiv:2610.14695v3`), building on
`Papers.arxiv_2610_14695.DriftingInvertibility`:

- **Local-to-zero limit (Theorem 5.3, eq. (20))**: joint CLT and LLN via
  Slutsky's theorem and continuous mapping on $\{ (M, u) \mid \mathrm{IsUnit}\,M \}$ yielding
  $\hat q_n \Rightarrow [A, c\tilde m + \xi]^{-\mathrm{T}}(v_0, c\tilde v + \zeta)$.
- **Non-degeneracy, $c$-dependence, and inconsistency**: randomness of the limit, dependence of its
  law on $c > 0$, tightness ($\hat\beta_n - \beta_0 = O_p(1)$), and failure of consistency at any
  rate $r_n \ge 1$.

All theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_14695

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped Topology ProbabilityTheory NNReal ENNReal

private lemma continuous_matrix_fromCols {X l m₁ m₂ R : Type*} [TopologicalSpace X]
    [TopologicalSpace R] {A : X → Matrix l m₁ R} {B : X → Matrix l m₂ R}
    (hA : Continuous A) (hB : Continuous B) :
    Continuous fun x ↦ Matrix.fromCols (A x) (B x) :=
  continuous_matrix fun r s ↦ by
    rcases s with j | j
    · exact (continuous_apply j).comp ((continuous_apply r).comp hA)
    · exact (continuous_apply j).comp ((continuous_apply r).comp hB)

private lemma measurable_matrix_inv_transpose_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable fun p : Matrix ι ι ℝ × (ι → ℝ) ↦ p.1⁻¹ᵀ *ᵥ p.2 := by
  refine measurable_pi_iff.mpr fun r ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  have hinv : Measurable fun p : Matrix ι ι ℝ × (ι → ℝ) ↦ p.1⁻¹ᵀ :=
    (continuous_id.matrix_transpose).measurable.comp (TauCeti.measurable_matrix_inv.comp
      measurable_fst)
  exact Finset.measurable_fun_sum _ fun s _ ↦
    ((by fun_prop : Measurable fun M : Matrix ι ι ℝ ↦ M r s).comp hinv).mul
      ((measurable_pi_apply s).comp measurable_snd)

private lemma aemeasurable_matrix_inv_transpose_mulVec {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Matrix ι ι ℝ} {v : Ω → ι → ℝ}
    (hM : AEMeasurable M P) (hv : AEMeasurable v P) :
    AEMeasurable (fun ω ↦ (M ω)⁻¹ᵀ *ᵥ v ω) P := by
  have h_inv : AEMeasurable (fun ω ↦ (M ω)⁻¹ᵀ) P :=
    (continuous_id.matrix_transpose).measurable.comp_aemeasurable
      (TauCeti.measurable_matrix_inv.comp_aemeasurable hM)
  refine aemeasurable_pi_iff.mpr fun r ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.aemeasurable_fun_sum _ fun s _ ↦
    ((by fun_prop : Measurable fun A : Matrix ι ι ℝ ↦ A r s).comp_aemeasurable h_inv).mul
      ((measurable_pi_apply s).comp_aemeasurable hv)

/-! ### 3. Local-to-Zero Convergence Theorem (Theorem 5.3, eq. (20)) -/

section LocalToZeroLimit

/-- Column-partitioned form of `tildeDesignMatrix` matching `[A, m_tilde]`. -/
theorem tildeDesignMatrix_eq_fromCols {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (R : Ω → ℝ) (a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ) (b₀ : Ω → Fin d₁ → ℝ)
    (k : Ω → Fin d₂ → ℝ) (S : Ω → ℝ) :
    tildeDesignMatrix P R a b₀ k S =
      Matrix.fromCols (Matrix.of fun r j ↦ ∫ ω, R ω * a ω r * b₀ ω j ∂P)
        (Matrix.of fun r j ↦ ∫ ω, R ω * a ω r * (S ω * k ω j) ∂P) := by
  rw [tildeDesignMatrix_def]; ext r s; rcases r with i | i <;> rcases s with j | j <;> simp

/-- Local-to-zero limit random vector `[A, c * m_tilde + ξ]⁻¹ᵀ *ᵥ (v₀, c * v_tilde + ζ)`
(eq. (20)). -/
@[expose] noncomputable def driftingLimit {Ω' : Type*} {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁) ℝ) (m_tilde : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₂) ℝ)
    (v₀ : Fin d₁ → ℝ) (v_tilde : Fin d₂ → ℝ) (c : ℝ)
    (ξ : Ω' → Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₂) ℝ) (ζ : Ω' → Fin d₂ → ℝ) (ω' : Ω') :
    Fin d₁ ⊕ Fin d₂ → ℝ :=
  (Matrix.fromCols A (c • m_tilde + ξ ω'))⁻¹ᵀ *ᵥ Sum.elim v₀ (c • v_tilde + ζ ω')

theorem driftingLimit_def {Ω' : Type*} {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁) ℝ) (m_tilde : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₂) ℝ)
    (v₀ : Fin d₁ → ℝ) (v_tilde : Fin d₂ → ℝ) (c : ℝ)
    (ξ : Ω' → Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₂) ℝ) (ζ : Ω' → Fin d₂ → ℝ) :
    driftingLimit A m_tilde v₀ v_tilde c ξ ζ = fun ω' ↦
      (Matrix.fromCols A (c • m_tilde + ξ ω'))⁻¹ᵀ *ᵥ Sum.elim v₀ (c • v_tilde + ζ ω') := rfl

@[simp, grind =]
theorem driftingLimit_apply {Ω' : Type*} {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁) ℝ) (m_tilde : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₂) ℝ)
    (v₀ : Fin d₁ → ℝ) (v_tilde : Fin d₂ → ℝ) (c : ℝ)
    (ξ : Ω' → Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₂) ℝ) (ζ : Ω' → Fin d₂ → ℝ)
    (ω' : Ω') (i : Fin d₁ ⊕ Fin d₂) :
    driftingLimit A m_tilde v₀ v_tilde c ξ ζ ω' i =
      ((Matrix.fromCols A (c • m_tilde + ξ ω'))⁻¹ᵀ *ᵥ Sum.elim v₀ (c • v_tilde + ζ ω')) i := rfl

private lemma aemeasurable_obs_components {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} {R S ν : ℕ → Ω → ℝ} {a : ℕ → Ω → Fin d₁ ⊕ Fin d₂ → ℝ}
    {b₀ : ℕ → Ω → Fin d₁ → ℝ} {k : ℕ → Ω → Fin d₂ → ℝ}
    (hident : ∀ i, IdentDistrib (fun ω ↦ (R i ω, a i ω, b₀ i ω, k i ω, S i ω, ν i ω))
      (fun ω ↦ (R 0 ω, a 0 ω, b₀ 0 ω, k 0 ω, S 0 ω, ν 0 ω)) P P) (i : ℕ) :
    AEMeasurable (R i) P ∧ AEMeasurable (a i) P ∧ AEMeasurable (b₀ i) P ∧
      AEMeasurable (k i) P ∧ AEMeasurable (S i) P ∧ AEMeasurable (ν i) P :=
  have h := (hident i).aemeasurable_fst
  ⟨measurable_fst.comp_aemeasurable h, (measurable_fst.comp measurable_snd).comp_aemeasurable h,
    (by fun_prop : Measurable fun p : ℝ × (Fin d₁ ⊕ Fin d₂ → ℝ) × (Fin d₁ → ℝ) × (Fin d₂ → ℝ) ×
      ℝ × ℝ ↦ p.2.2.1).comp_aemeasurable h,
    (by fun_prop : Measurable fun p : ℝ × (Fin d₁ ⊕ Fin d₂ → ℝ) × (Fin d₁ → ℝ) × (Fin d₂ → ℝ) ×
      ℝ × ℝ ↦ p.2.2.2.1).comp_aemeasurable h,
    (by fun_prop : Measurable fun p : ℝ × (Fin d₁ ⊕ Fin d₂ → ℝ) × (Fin d₁ → ℝ) × (Fin d₂ → ℝ) ×
      ℝ × ℝ ↦ p.2.2.2.2.1).comp_aemeasurable h,
    (by fun_prop : Measurable fun p : ℝ × (Fin d₁ ⊕ Fin d₂ → ℝ) × (Fin d₁ → ℝ) × (Fin d₂ → ℝ) ×
      ℝ × ℝ ↦ p.2.2.2.2.2).comp_aemeasurable h⟩

private lemma memLp_coord_four {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ι → ℝ} (hf : MemLp f 4 P) (i : ι) : MemLp (fun ω ↦ f ω i) 4 P :=
  hf.mono ((measurable_pi_apply i).comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
    (ae_of_all P fun ω ↦ norm_le_pi_norm (f ω) i)

private lemma memLp_coord_two_of_four {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ι → ℝ} (hf : MemLp f 4 P) (i : ι) :
    MemLp (fun ω ↦ f ω i) 2 P :=
  (memLp_coord_four hf i).mono_exponent (by norm_num)

private lemma memLp_two_mul_of_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) : MemLp (fun ω ↦ f ω * g ω) 2 P := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
    norm_num⟩
  exact hf.mul hg

private lemma integrable_mul_of_ae_zero_or_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B f : Ω → ℝ} (hB_aem : AEMeasurable B P) (hB_bin : ∀ᵐ ω ∂P, B ω = 0 ∨ B ω = 1)
    (hf : Integrable f P) : Integrable (fun ω ↦ B ω * f ω) P :=
  hf.mono (hB_aem.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (hB_bin.mono fun ω hω ↦ by rcases hω with h | h <;> simp [h])

private lemma memLp_two_mul_of_ae_zero_or_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B f : Ω → ℝ} (hB_aem : AEMeasurable B P) (hB_bin : ∀ᵐ ω ∂P, B ω = 0 ∨ B ω = 1)
    (hf : MemLp f 2 P) : MemLp (fun ω ↦ B ω * f ω) 2 P :=
  hf.mono (hB_aem.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (hB_bin.mono fun ω hω ↦ by rcases hω with h | h <;> simp [h])

private lemma memLp_two_drifting_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {R ν f g : Ω → ℝ} (hR_aem : AEMeasurable R P)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1) (hf_Lp : MemLp f 4 P) (hg_Lp : MemLp g 4 P)
    (hν_Lp : MemLp ν 4 P) (hν_indep : ν ⟂ᵢ[P] (fun ω ↦ (R ω, f ω, g ω))) :
    MemLp (fun ω ↦ R ω * f ω * ν ω * g ω) 2 P := by
  let u : Ω → ℝ := fun ω ↦ R ω * (f ω * g ω)
  have hu := memLp_two_mul_of_ae_zero_or_one hR_aem hR_bin (memLp_two_mul_of_four hf_Lp hg_Lp)
  have hν_sq := (hν_Lp.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq
  have hind := hν_indep.comp (measurable_id.pow_const 2)
    (by fun_prop : Measurable fun p : ℝ × ℝ × ℝ ↦ (p.1 * (p.2.1 * p.2.2)) ^ 2)
  refine (memLp_two_iff_integrable_sq (((hR_aem.aestronglyMeasurable.mul
    hf_Lp.aestronglyMeasurable).mul hν_Lp.aestronglyMeasurable).mul
    hg_Lp.aestronglyMeasurable)).mpr ?_
  simp_rw [Pi.mul_apply]
  rw [show (fun x ↦ (R x * f x * ν x * g x) ^ 2) = fun ω ↦ ν ω ^ 2 * u ω ^ 2 by
    ext ω; dsimp only [u]; ring]
  exact hind.integrable_mul hν_sq hu.integrable_sq

private lemma memLp_two_drifting_clt_vec {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {R ν : Ω → ℝ} {a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ}
    {b₀ : Ω → Fin d₁ → ℝ} {k : Ω → Fin d₂ → ℝ} (hR_aem : AEMeasurable R P)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1) (ha_Lp : MemLp a 4 P) (hk_Lp : MemLp k 4 P)
    (hν_Lp : MemLp ν 4 P) (hν_indep : ν ⟂ᵢ[P] (fun ω ↦ (R ω, a ω, b₀ ω, k ω))) :
    MemLp (fun ω ↦ WithLp.toLp 2 (Sum.elim
      (Matrix.of fun r j ↦ R ω * a ω r * ν ω * k ω j).vec
      (fun j ↦ (1 - R ω) * ν ω * k ω j))) 2 P := by
  refine MemLp.of_eval_piLp fun idx ↦ ?_
  rcases idx with ⟨j, r⟩ | j
  · exact memLp_two_drifting_noise hR_aem hR_bin (memLp_coord_four ha_Lp r)
      (memLp_coord_four hk_Lp j) hν_Lp (hν_indep.comp measurable_id (by fun_prop : Measurable fun
        p : ℝ × (Fin d₁ ⊕ Fin d₂ → ℝ) × (Fin d₁ → ℝ) × (Fin d₂ → ℝ) ↦ (p.1, p.2.1 r, p.2.2.2 j)))
  · have h1R : ∀ᵐ ω ∂P, (1 - R ω) = 0 ∨ (1 - R ω) = 1 :=
      hR_bin.mono fun ω hω ↦ by rcases hω with h | h <;> simp [h]
    change MemLp (fun ω ↦ (1 - R ω) * ν ω * k ω j) 2 P
    rw [show (fun ω ↦ (1 - R ω) * ν ω * k ω j) = fun ω ↦ (1 - R ω) * (ν ω * k ω j) by
      ext ω; ring]
    exact memLp_two_mul_of_ae_zero_or_one (aemeasurable_const.sub hR_aem) h1R
      (memLp_two_mul_of_four hν_Lp (memLp_coord_four hk_Lp j))

private lemma memLp_two_drifting_xi_vec {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {R ν : Ω → ℝ} {a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ}
    {b₀ : Ω → Fin d₁ → ℝ} {k : Ω → Fin d₂ → ℝ} (hR_aem : AEMeasurable R P)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1) (ha_Lp : MemLp a 4 P) (hk_Lp : MemLp k 4 P)
    (hν_Lp : MemLp ν 4 P) (hν_indep : ν ⟂ᵢ[P] (fun ω ↦ (R ω, a ω, b₀ ω, k ω))) :
    MemLp (fun ω ↦ WithLp.toLp 2 (Matrix.of fun r j ↦ R ω * a ω r * ν ω * k ω j).vec) 2 P :=
  MemLp.of_eval_piLp fun ⟨j, r⟩ ↦
    (memLp_two_drifting_clt_vec hR_aem hR_bin ha_Lp hk_Lp hν_Lp hν_indep).eval_piLp (Sum.inl (j, r))

private lemma integral_drifting_clt_vec_eq_zero {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {R ν : Ω → ℝ} {a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ}
    {b₀ : Ω → Fin d₁ → ℝ} {k : Ω → Fin d₂ → ℝ} (hR_aem : AEMeasurable R P)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1) (ha_Lp : MemLp a 4 P) (hk_Lp : MemLp k 4 P)
    (hν_Lp : MemLp ν 4 P) (hν_indep : ν ⟂ᵢ[P] (fun ω ↦ (R ω, a ω, b₀ ω, k ω)))
    (hν_mean : ∫ ω, ν ω ∂P = 0) :
    ∫ ω, WithLp.toLp 2 (Sum.elim (Matrix.of fun r j ↦ R ω * a ω r * ν ω * k ω j).vec
      (fun j ↦ (1 - R ω) * ν ω * k ω j)) ∂P = 0 := by
  have hX_Lp := memLp_two_drifting_clt_vec hR_aem hR_bin ha_Lp hk_Lp hν_Lp hν_indep
  ext idx
  rw [eval_integral_piLp (fun i ↦ (hX_Lp.integrable one_le_two).eval_piLp i) idx, PiLp.zero_apply]
  have hν_int : Integrable ν P := hν_Lp.integrable (by norm_num)
  rcases idx with ⟨j, r⟩ | j
  · have har_kj_int : Integrable (fun ω ↦ R ω * a ω r * k ω j) P := by
      simpa [mul_assoc] using integrable_mul_of_ae_zero_or_one hR_aem hR_bin
        ((memLp_coord_two_of_four ha_Lp r).integrable_mul (memLp_coord_two_of_four hk_Lp j))
    have h0 := (integral_relevanceNoise_mul_eq_zero hν_indep hν_int hν_mean
      (h := fun p : ℝ × (Fin d₁ ⊕ Fin d₂ → ℝ) × (Fin d₁ → ℝ) × (Fin d₂ → ℝ) ↦
        p.1 * p.2.1 r * p.2.2.2 j) (by fun_prop) har_kj_int).2
    change ∫ ω, R ω * a ω r * ν ω * k ω j ∂P = 0
    rwa [show (fun ω ↦ R ω * a ω r * ν ω * k ω j) = fun ω ↦ ν ω * (R ω * a ω r * k ω j) by
      ext ω; ring]
  · have h1R : ∀ᵐ ω ∂P, (1 - R ω) = 0 ∨ (1 - R ω) = 1 :=
      hR_bin.mono fun ω hω ↦ by rcases hω with h | h <;> simp [h]
    have h1Rk_int := integrable_mul_of_ae_zero_or_one (aemeasurable_const.sub hR_aem) h1R
      ((memLp_coord_two_of_four hk_Lp j).integrable one_le_two)
    have h0 := (integral_relevanceNoise_mul_eq_zero hν_indep hν_int hν_mean
      (h := fun p : ℝ × (Fin d₁ ⊕ Fin d₂ → ℝ) × (Fin d₁ → ℝ) × (Fin d₂ → ℝ) ↦
        (1 - p.1) * p.2.2.2 j) (by fun_prop) h1Rk_int).2
    change ∫ ω, (1 - R ω) * ν ω * k ω j ∂P = 0
    rwa [show (fun ω ↦ (1 - R ω) * ν ω * k ω j) = fun ω ↦ ν ω * ((1 - R ω) * k ω j) by
      ext ω; ring]

private lemma hasLaw_xi_of_driftingJointGaussian {Ω Ω' : Type*} {d₁ d₂ : ℕ}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    {R ν : Ω → ℝ} {a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ} {b₀ : Ω → Fin d₁ → ℝ} {k : Ω → Fin d₂ → ℝ}
    {ξ : Ω' → Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₂) ℝ} {ζ : Ω' → Fin d₂ → ℝ}
    (hR_aem : AEMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (ha_Lp : MemLp a 4 P) (hk_Lp : MemLp k 4 P) (hν_Lp : MemLp ν 4 P)
    (hν_indep : ν ⟂ᵢ[P] (fun ω ↦ (R ω, a ω, b₀ ω, k ω)))
    (hξζ : HasLaw (fun ω' ↦ WithLp.toLp 2 (Sum.elim (ξ ω').vec (ζ ω')))
      (multivariateGaussian 0 (driftingJointCovMatrix P R a ν k)) P') :
    HasLaw (fun ω' ↦ WithLp.toLp 2 (ξ ω').vec)
      (multivariateGaussian 0 (driftingCovMatrix P R a ν k)) P' := by
  let ι₁ := Fin d₂ × (Fin d₁ ⊕ Fin d₂)
  let proj_xi : Matrix ι₁ (ι₁ ⊕ Fin d₂) ℝ := Matrix.of fun i j ↦ if Sum.inl i = j then 1 else 0
  have hX_clt_Lp := memLp_two_drifting_clt_vec hR_aem hR_bin ha_Lp hk_Lp hν_Lp hν_indep
  have hJcov_psd : (driftingJointCovMatrix P R a ν k).PosSemidef := by
    rw [driftingJointCovMatrix_def]; exact posSemidef_covMatrix_map hX_clt_Lp
  have hX_xi_Lp := memLp_two_drifting_xi_vec hR_aem hR_bin ha_Lp hk_Lp hν_Lp hν_indep
  have hcov_eq : proj_xi * driftingJointCovMatrix P R a ν k * proj_xiᵀ =
      driftingCovMatrix P R a ν k := by
    ext p q
    have hmul : (proj_xi * driftingJointCovMatrix P R a ν k * proj_xiᵀ) p q =
        driftingJointCovMatrix P R a ν k (Sum.inl p) (Sum.inl q) := by
      simp [Matrix.mul_apply, proj_xi]
    rw [hmul, driftingJointCovMatrix_def, driftingCovMatrix_def,
      covMatrix_map_apply hX_clt_Lp (Sum.inl p) (Sum.inl q), covMatrix_map_apply hX_xi_Lp p q]; rfl
  have hcomp : (fun ω' ↦ WithLp.toLp 2 (ξ ω').vec) =
      (fun z : EuclideanSpace ℝ (ι₁ ⊕ Fin d₂) ↦ proj_xi.toEuclideanLin z + 0) ∘
        (fun ω' ↦ WithLp.toLp 2 (Sum.elim (ξ ω').vec (ζ ω'))) := by
    ext ω' p; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, proj_xi]
  have haff_meas : Measurable (fun z : EuclideanSpace ℝ (ι₁ ⊕ Fin d₂) ↦
      proj_xi.toEuclideanLin z + 0) :=
    proj_xi.toEuclideanLin.continuous_of_finiteDimensional.measurable.add_const 0
  refine ⟨by rw [hcomp]; exact haff_meas.comp_aemeasurable hξζ.aemeasurable, ?_⟩
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable haff_meas.aemeasurable hξζ.aemeasurable,
    hξζ.map_eq, TauCeti.Probability.map_affine_multivariateGaussian 0 hJcov_psd proj_xi 0,
    map_zero, zero_add, hcov_eq]

/-- **Joint weak convergence of drifting-relevance blocks**: `(A_n, Ψ_n, hatv₀_n, Φ_n)` converges
in distribution to `(A, c • m_tilde + ξ, v₀, c • v_tilde + ζ)`. -/
theorem tendstoInDistribution_drifting_blocks
    {Ω Ω' : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] (c : ℝ)
    {R S ν : ℕ → Ω → ℝ} {a : ℕ → Ω → Fin d₁ ⊕ Fin d₂ → ℝ}
    {b₀ : ℕ → Ω → Fin d₁ → ℝ} {k : ℕ → Ω → Fin d₂ → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (R i ω, a i ω, b₀ i ω, k i ω, S i ω, ν i ω)) P)
    (hident : ∀ i, IdentDistrib
      (fun ω ↦ (R i ω, a i ω, b₀ i ω, k i ω, S i ω, ν i ω))
      (fun ω ↦ (R 0 ω, a 0 ω, b₀ 0 ω, k 0 ω, S 0 ω, ν 0 ω)) P P)
    (hR_bin : ∀ᵐ ω ∂P, R 0 ω = 0 ∨ R 0 ω = 1)
    (hν_indep : ν 0 ⟂ᵢ[P] (fun ω ↦ (R 0 ω, a 0 ω, b₀ 0 ω, k 0 ω)))
    (hν_mean : ∫ ω, ν 0 ω ∂P = 0)
    (ha_Lp : MemLp (a 0) 4 P) (hb_Lp : MemLp (b₀ 0) 4 P)
    (hk_Lp : MemLp (k 0) 4 P) (hS_Lp : MemLp (S 0) 4 P) (hν_Lp : MemLp (ν 0) 4 P)
    {ξ : Ω' → Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₂) ℝ} {ζ : Ω' → Fin d₂ → ℝ}
    (hξζ : HasLaw (fun ω' ↦ WithLp.toLp 2 (Sum.elim (ξ ω').vec (ζ ω')))
      (multivariateGaussian 0 (driftingJointCovMatrix P (R 0) (a 0) (ν 0) (k 0))) P') :
    TendstoInDistribution
      (fun n ω ↦ (Matrix.fromCols (empBaseDesign R a b₀ n ω) (empPsi c R a k S ν n ω),
        Sum.elim (empMissingBase R b₀ n ω) (empPhi c R k S ν n ω)))
      atTop
      (fun ω' ↦ (Matrix.fromCols
        (Matrix.of fun r j ↦ ∫ ω, R 0 ω * a 0 ω r * b₀ 0 ω j ∂P)
        (c • (Matrix.of fun r j ↦ ∫ ω, R 0 ω * a 0 ω r * (S 0 ω * k 0 ω j) ∂P) + ξ ω'),
        Sum.elim (fun j ↦ ∫ ω, (1 - R 0 ω) * b₀ 0 ω j ∂P)
          (c • (fun j ↦ ∫ ω, (1 - R 0 ω) * (S 0 ω * k 0 ω j) ∂P) + ζ ω')))
      (fun _ ↦ P) P' := by
  let obs : ℕ → Ω → ℝ × (Fin d₁ ⊕ Fin d₂ → ℝ) × (Fin d₁ → ℝ) ×
      (Fin d₂ → ℝ) × ℝ × ℝ := fun i ω ↦ (R i ω, a i ω, b₀ i ω, k i ω, S i ω, ν i ω)
  have hR_aem : AEMeasurable (R 0) P := (aemeasurable_obs_components hident 0).1
  let ι_clt := (Fin d₂ × (Fin d₁ ⊕ Fin d₂)) ⊕ Fin d₂
  let g_clt : ℝ × (Fin d₁ ⊕ Fin d₂ → ℝ) × (Fin d₁ → ℝ) × (Fin d₂ → ℝ) × ℝ × ℝ →
      EuclideanSpace ℝ ι_clt := fun p ↦ WithLp.toLp 2 (Sum.elim
    (Matrix.of fun r j ↦ p.1 * p.2.1 r * p.2.2.2.2.2 * p.2.2.2.1 j).vec
    (fun j ↦ (1 - p.1) * p.2.2.2.2.2 * p.2.2.2.1 j))
  have hg_clt_meas : Measurable g_clt := (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun idx ↦ by
      rcases idx with ⟨j, r⟩ | j <;> dsimp only [Sum.elim_inl, Sum.elim_inr, Matrix.vec,
        Matrix.of_apply] <;> fun_prop)
  let X_clt : ℕ → Ω → EuclideanSpace ℝ ι_clt := fun i ↦ g_clt ∘ obs i
  let Z_clt : Ω' → EuclideanSpace ℝ ι_clt := fun ω' ↦ WithLp.toLp 2 (Sum.elim (ξ ω').vec (ζ ω'))
  have hX_clt_Lp := memLp_two_drifting_clt_vec hR_aem hR_bin ha_Lp hk_Lp hν_Lp hν_indep
  have hX_clt_mean := integral_drifting_clt_vec_eq_zero hR_aem hR_bin ha_Lp hk_Lp hν_Lp
    hν_indep hν_mean
  have h_clt' : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, X_clt i ω)
      atTop Z_clt (fun _ ↦ P) P' := by
    have h_clt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
      (hindep.comp (fun _ ↦ g_clt) (fun _ ↦ hg_clt_meas))
      (fun i ↦ (hident i).comp hg_clt_meas) hX_clt_Lp hξζ
    have h0 : (∫ ω', g_clt (obs 0 ω') ∂P) = 0 := hX_clt_mean
    simpa only [X_clt, obs, Function.comp_apply, h0, smul_zero, sub_zero] using h_clt
  let ι_det := (((Fin d₁ ⊕ Fin d₂) × Fin d₁) ⊕ Fin d₁) ⊕
    (((Fin d₁ ⊕ Fin d₂) × Fin d₂) ⊕ Fin d₂)
  let g_det : ℝ × (Fin d₁ ⊕ Fin d₂ → ℝ) × (Fin d₁ → ℝ) × (Fin d₂ → ℝ) × ℝ × ℝ →
      EuclideanSpace ℝ ι_det := fun p ↦ WithLp.toLp 2 (Sum.elim
    (Sum.elim (fun q : (Fin d₁ ⊕ Fin d₂) × Fin d₁ ↦ p.1 * p.2.1 q.1 * p.2.2.1 q.2)
      (fun j : Fin d₁ ↦ (1 - p.1) * p.2.2.1 j))
    (Sum.elim (fun q : (Fin d₁ ⊕ Fin d₂) × Fin d₂ ↦ p.1 * p.2.1 q.1 * (p.2.2.2.2.1 * p.2.2.2.1 q.2))
      (fun j : Fin d₂ ↦ (1 - p.1) * (p.2.2.2.2.1 * p.2.2.2.1 j))))
  have hg_det_meas : Measurable g_det := (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun idx ↦ by
      rcases idx with (⟨r, j⟩ | j) | (⟨r, j⟩ | j) <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;>
        fun_prop)
  let Y_det : ℕ → Ω → EuclideanSpace ℝ ι_det := fun i ↦ g_det ∘ obs i
  have h1R_bin : ∀ᵐ ω ∂P, (1 - R 0 ω) = 0 ∨ (1 - R 0 ω) = 1 :=
    hR_bin.mono fun ω hω ↦ by rcases hω with h | h <;> simp [h]
  have hY_det_coord : ∀ idx, Integrable (fun ω ↦ Y_det 0 ω idx) P := fun idx ↦ by
    rcases idx with (⟨r, j⟩ | j) | (⟨r, j⟩ | j)
    · simpa [Y_det, g_det, obs, mul_assoc] using integrable_mul_of_ae_zero_or_one hR_aem hR_bin
        ((memLp_coord_two_of_four ha_Lp r).integrable_mul (memLp_coord_two_of_four hb_Lp j))
    · simpa [Y_det, g_det, obs] using integrable_mul_of_ae_zero_or_one
        (aemeasurable_const.sub hR_aem) h1R_bin ((memLp_coord_two_of_four hb_Lp j).integrable
          one_le_two)
    · have haSk := (memLp_two_mul_of_four (memLp_coord_four ha_Lp r)
        (memLp_coord_four hk_Lp j)).integrable_mul
          (hS_Lp.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
      simpa [Y_det, g_det, obs, mul_assoc] using integrable_mul_of_ae_zero_or_one hR_aem hR_bin
        (haSk.congr (ae_of_all P fun ω ↦ by dsimp; ring))
    · simpa [Y_det, g_det, obs] using integrable_mul_of_ae_zero_or_one
        (aemeasurable_const.sub hR_aem) h1R_bin ((hS_Lp.mono_exponent
          (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul (memLp_coord_two_of_four hk_Lp j))
  have h_lln := strong_law_ae Y_det (Integrable.of_eval_piLp hY_det_coord)
    (fun i j hij ↦ (hindep.comp (fun _ ↦ g_det) (fun _ ↦ hg_det_meas)).indepFun hij)
    (fun i ↦ (hident i).comp hg_det_meas)
  let μ_det : EuclideanSpace ℝ ι_det := ∫ ω', Y_det 0 ω' ∂P
  let α : ℕ → ℝ := fun n ↦ Real.sqrt (1 - driftingRho c n ^ 2)
  have hα_lim : Tendsto α atTop (𝓝 1) := by
    have hrho : Tendsto (fun n ↦ driftingRho c n) atTop (𝓝 0) := by
      simpa only [driftingRho_apply, Function.comp_apply] using
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [α] using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hrho.pow 2)).sqrt
  let W_det : ℕ → Ω → EuclideanSpace ℝ ι_det × ℝ :=
    fun n ω ↦ ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y_det i ω, α n)
  have hW_det_aem : ∀ n, AEMeasurable (W_det n) P := fun n ↦
    ((measurable_const_smul (n : ℝ)⁻¹).comp_aemeasurable (Finset.aemeasurable_fun_sum _ fun i _ ↦
      hg_det_meas.comp_aemeasurable (hident i).aemeasurable_fst)).prodMk aemeasurable_const
  have hW_det_prob : TendstoInMeasure P W_det atTop (fun _ ↦ (μ_det, 1)) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hW_det_aem n).aestronglyMeasurable)
      (h_lln.mono fun ω hω ↦ hω.prodMk_nhds hα_lim)
  let E_blk := Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ × (Fin d₁ ⊕ Fin d₂ → ℝ)
  let combine : EuclideanSpace ℝ ι_clt × (EuclideanSpace ℝ ι_det × ℝ) → E_blk := fun p ↦
    (Matrix.fromCols (Matrix.of fun r j ↦ p.2.1 (Sum.inl (Sum.inl (r, j))))
      (Matrix.of fun r j ↦ c * p.2.1 (Sum.inr (Sum.inl (r, j))) + p.2.2 * p.1 (Sum.inl (j, r))),
     Sum.elim (fun j ↦ p.2.1 (Sum.inl (Sum.inr j)))
      (fun j ↦ c * p.2.1 (Sum.inr (Sum.inr j)) + p.2.2 * p.1 (Sum.inr j)))
  have hcomb_cont : Continuous combine := (continuous_matrix_fromCols
    (continuous_matrix fun _ _ ↦ by fun_prop) (continuous_matrix fun _ _ ↦ by fun_prop)).prodMk
    (continuous_pi fun s ↦ by
      rcases s with j | j <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop)
  have hlhs_eq : (fun (n : ℕ) ω ↦ combine ((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n,
      X_clt i ω, W_det n ω)) = fun n ω ↦
      (Matrix.fromCols (empBaseDesign R a b₀ n ω) (empPsi c R a k S ν n ω),
        Sum.elim (empMissingBase R b₀ n ω) (empPhi c R k S ν n ω)) := by
    funext n ω; refine Prod.ext (Matrix.ext fun r s ↦ ?_) (funext fun s ↦ ?_) <;>
      rcases s with j | j <;> simp [combine, W_det, Y_det, g_det, X_clt, g_clt, obs, α,
        PiLp.smul_apply, Finset.sum_apply, smul_eq_mul, mul_assoc, Function.flip_def]
  have hrhs_eq : (fun ω' ↦ combine (Z_clt ω', (μ_det, 1))) = fun ω' ↦
      (Matrix.fromCols (Matrix.of fun r j ↦ ∫ ω, R 0 ω * a 0 ω r * b₀ 0 ω j ∂P)
        (c • (Matrix.of fun r j ↦ ∫ ω, R 0 ω * a 0 ω r * (S 0 ω * k 0 ω j) ∂P) + ξ ω'),
       Sum.elim (fun j ↦ ∫ ω, (1 - R 0 ω) * b₀ 0 ω j ∂P)
        (c • (fun j ↦ ∫ ω, (1 - R 0 ω) * (S 0 ω * k 0 ω j) ∂P) + ζ ω')) := by
    funext ω'; refine Prod.ext (Matrix.ext fun r s ↦ ?_) (funext fun s ↦ ?_)
    · rcases s with j | j <;>
        [dsimp only [combine, Matrix.fromCols_apply_inl, Matrix.of_apply, μ_det];
         (dsimp only [combine, Matrix.fromCols_apply_inr, Matrix.add_apply, Matrix.smul_apply,
           Matrix.of_apply, smul_eq_mul, Z_clt, μ_det]; rw [one_mul])] <;>
        (rw [eval_integral_piLp hY_det_coord]; rfl)
    · rcases s with j | j <;>
        [dsimp only [combine, Sum.elim_inl, μ_det];
         (dsimp only [combine, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Z_clt,
           μ_det]; rw [one_mul])] <;> (rw [eval_integral_piLp hY_det_coord]; rfl)
  rw [← hlhs_eq, ← hrhs_eq]
  exact h_clt'.continuous_comp_prodMk_of_tendstoInMeasure_const hcomb_cont hW_det_prob hW_det_aem

/-- **Drifting-relevance asymptotic limit theorem (Theorem 5.3, eq. (20))**:
under i.i.d. observations with fourth moments, `ν₀ ⟂ᵢ (R₀, a₀, b₀₀, k₀)` with `E[ν₀] = 0`, full
column rank of `A = E[R₀ a₀ b₀₀ᵀ]`, and `Ω = driftingCovMatrix P R₀ a₀ ν₀ k₀` positive definite
on `(col A)ᗮ`, the empirical representer weight `driftingRepresenterWeight` converges in
distribution to `[A, c * m_tilde + ξ]⁻¹ᵀ *ᵥ (v₀, c * v_tilde + ζ)`. -/
theorem tendstoInDistribution_drifting_representerWeight
    {Ω Ω' : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] (c : ℝ)
    {R S ν : ℕ → Ω → ℝ} {a : ℕ → Ω → Fin d₁ ⊕ Fin d₂ → ℝ}
    {b₀ : ℕ → Ω → Fin d₁ → ℝ} {k : ℕ → Ω → Fin d₂ → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (R i ω, a i ω, b₀ i ω, k i ω, S i ω, ν i ω)) P)
    (hident : ∀ i, IdentDistrib
      (fun ω ↦ (R i ω, a i ω, b₀ i ω, k i ω, S i ω, ν i ω))
      (fun ω ↦ (R 0 ω, a 0 ω, b₀ 0 ω, k 0 ω, S 0 ω, ν 0 ω)) P P)
    (hR_bin : ∀ᵐ ω ∂P, R 0 ω = 0 ∨ R 0 ω = 1)
    (hν_indep : ν 0 ⟂ᵢ[P] (fun ω ↦ (R 0 ω, a 0 ω, b₀ 0 ω, k 0 ω)))
    (hν_mean : ∫ ω, ν 0 ω ∂P = 0)
    (ha_Lp : MemLp (a 0) 4 P) (hb_Lp : MemLp (b₀ 0) 4 P)
    (hk_Lp : MemLp (k 0) 4 P) (hS_Lp : MemLp (S 0) 4 P) (hν_Lp : MemLp (ν 0) 4 P)
    (hA_rank : Function.Injective
      (Matrix.of fun r j ↦ ∫ ω, R 0 ω * a 0 ω r * b₀ 0 ω j ∂P).mulVec)
    (hCov_perp : ∀ W : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₂) ℝ, W ≠ 0 →
      (Matrix.of fun r j ↦ ∫ ω, R 0 ω * a 0 ω r * b₀ 0 ω j ∂P)ᵀ * W = 0 →
        0 < W.vec ⬝ᵥ driftingCovMatrix P (R 0) (a 0) (ν 0) (k 0) *ᵥ W.vec)
    {ξ : Ω' → Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₂) ℝ} {ζ : Ω' → Fin d₂ → ℝ}
    (hξζ : HasLaw (fun ω' ↦ WithLp.toLp 2 (Sum.elim (ξ ω').vec (ζ ω')))
      (multivariateGaussian 0 (driftingJointCovMatrix P (R 0) (a 0) (ν 0) (k 0))) P') :
    TendstoInDistribution (driftingRepresenterWeight c R a b₀ k S ν) atTop
      (driftingLimit (Matrix.of fun r j ↦ ∫ ω, R 0 ω * a 0 ω r * b₀ 0 ω j ∂P)
        (Matrix.of fun r j ↦ ∫ ω, R 0 ω * a 0 ω r * (S 0 ω * k 0 ω j) ∂P)
        (fun j ↦ ∫ ω, (1 - R 0 ω) * b₀ 0 ω j ∂P)
        (fun j ↦ ∫ ω, (1 - R 0 ω) * (S 0 ω * k 0 ω j) ∂P) c ξ ζ)
      (fun _ ↦ P) P' := by
  let A := Matrix.of fun r (j : Fin d₁) ↦ ∫ ω, R 0 ω * a 0 ω r * b₀ 0 ω j ∂P
  let m_tilde := Matrix.of fun r (j : Fin d₂) ↦ ∫ ω, R 0 ω * a 0 ω r * (S 0 ω * k 0 ω j) ∂P
  let v₀ : Fin d₁ → ℝ := fun j ↦ ∫ ω, (1 - R 0 ω) * b₀ 0 ω j ∂P
  let v_tilde : Fin d₂ → ℝ := fun j ↦ ∫ ω, (1 - R 0 ω) * (S 0 ω * k 0 ω j) ∂P
  have hblk := tendstoInDistribution_drifting_blocks c hindep hident hR_bin hν_indep hν_mean
    ha_Lp hb_Lp hk_Lp hS_Lp hν_Lp hξζ
  let E_blk := Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ × (Fin d₁ ⊕ Fin d₂ → ℝ)
  let U_blk : Set E_blk := {p : E_blk | IsUnit p.1}
  have hU_open : IsOpen U_blk := by
    rw [show U_blk = (Matrix.det ∘ Prod.fst) ⁻¹' {x : ℝ | x ≠ 0} from by
      ext p; simp [U_blk, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; rfl]
    exact isOpen_ne.preimage ((Continuous.matrix_det continuous_id).comp continuous_fst)
  let g_blk : E_blk → (Fin d₁ ⊕ Fin d₂ → ℝ) := fun p ↦ p.1⁻¹ᵀ *ᵥ p.2
  have hg_cont : ContinuousOn g_blk U_blk := fun p hp ↦ ((continuous_fst.matrix_mulVec
    continuous_snd).continuousAt.comp (((continuous_id.matrix_transpose).continuousAt.comp
      (continuousAt_fst.matrix_inv (isUnit_iff_ne_zero.mp
        (p.1.isUnit_iff_isUnit_det.mp hp)))).prodMk continuousAt_snd)).continuousWithinAt
  have hR_aem : AEMeasurable (R 0) P := (aemeasurable_obs_components hident 0).1
  have hCov_psd : (driftingCovMatrix P (R 0) (a 0) (ν 0) (k 0)).PosSemidef := by
    rw [driftingCovMatrix_def]
    exact posSemidef_covMatrix_map (memLp_two_drifting_xi_vec hR_aem hR_bin ha_Lp hk_Lp hν_Lp
      hν_indep)
  let Z_blk : Ω' → E_blk := fun ω' ↦
    (Matrix.fromCols A (c • m_tilde + ξ ω'), Sum.elim v₀ (c • v_tilde + ζ ω'))
  have hZ_null : (P'.map Z_blk) U_blkᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hblk.aemeasurable_limit
      hU_open.isClosed_compl.measurableSet]
    exact ae_isUnit_fromCols_gaussian hA_rank hCov_psd hCov_perp
      (hasLaw_xi_of_driftingJointGaussian hR_aem hR_bin ha_Lp hk_Lp hν_Lp hν_indep hξζ)
      (c • m_tilde)
  have h_cont_dist : TendstoInDistribution
      (fun n ω ↦ g_blk (Matrix.fromCols (empBaseDesign R a b₀ n ω) (empPsi c R a k S ν n ω),
        Sum.elim (empMissingBase R b₀ n ω) (empPhi c R k S ν n ω)))
      atTop (driftingLimit A m_tilde v₀ v_tilde c ξ ζ) (fun _ ↦ P) P' :=
    tendstoInDistribution_continuousOn_open hblk measurable_matrix_inv_transpose_mulVec
      hU_open hg_cont hZ_null
  have hrel_aem (n i : ℕ) (s : Fin d₁ ⊕ Fin d₂) : AEMeasurable
      (fun ω ↦ relevanceSieve (driftingRho c n) (S i) (ν i) (b₀ i) (k i) ω s) P := by
    obtain ⟨_, _, hbi, hki, hSi, hνi⟩ := aemeasurable_obs_components hident i
    rcases s with j | j
    · exact (measurable_pi_apply j).comp_aemeasurable hbi
    · simp only [relevanceSieve_inr, relevanceParam_apply]
      exact ((aemeasurable_const.mul hSi).add (aemeasurable_const.mul hνi)).mul
        ((measurable_pi_apply j).comp_aemeasurable hki)
  have h_w_aem : ∀ n, AEMeasurable (driftingRepresenterWeight c R a b₀ k S ν n) P := fun n ↦ by
    have hM_aem : AEMeasurable (driftingDesignMatrix c R a b₀ k S ν n) P := by
      rw [driftingDesignMatrix_def]
      refine (Matrix.measurable_of _ _ _).comp_aemeasurable
        (aemeasurable_pi_iff.mpr fun r ↦ aemeasurable_pi_iff.mpr fun s ↦
          aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun i _ ↦ ?_))
      obtain ⟨hRi, hai, _, _, _, _⟩ := aemeasurable_obs_components hident i
      exact (hRi.mul ((measurable_pi_apply r).comp_aemeasurable hai)).mul (hrel_aem n i s)
    have hv_aem : AEMeasurable (driftingMissingSieveMean c R b₀ k S ν n) P := by
      rw [driftingMissingSieveMean_def]
      exact aemeasurable_pi_iff.mpr fun s ↦ aemeasurable_const.mul
        (Finset.aemeasurable_fun_sum _ fun i _ ↦
          (aemeasurable_const.sub (aemeasurable_obs_components hident i).1).mul (hrel_aem n i s))
    rw [driftingRepresenterWeight_def]
    exact aemeasurable_matrix_inv_transpose_mulVec hM_aem hv_aem
  let X_blk : ℕ → Ω → E_blk := fun n ω ↦
    (Matrix.fromCols (empBaseDesign R a b₀ n ω) (empPsi c R a k S ν n ω),
      Sum.elim (empMissingBase R b₀ n ω) (empPhi c R k S ν n ω))
  have hsing_tendsto : Tendsto (fun n ↦ P.real (X_blk n ⁻¹' U_blkᶜ)) atTop (𝓝 0) := by
    have h_limsup : atTop.limsup (fun n ↦ (P.map (X_blk n)) U_blkᶜ) = 0 :=
      nonpos_iff_eq_zero.mp ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
        hblk.tendsto hU_open.isClosed_compl).trans hZ_null.le)
    have h_lim_enn : Tendsto (fun n ↦ (P.map (X_blk n)) U_blkᶜ) atTop (𝓝 0) :=
      ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦
        (Filter.eventually_lt_of_limsup_lt (h_limsup.trans_lt hε)).mono fun _ h ↦ h.le
    rw [show (fun n ↦ P.real (X_blk n ⁻¹' U_blkᶜ)) = fun n ↦ ((P.map (X_blk n)) U_blkᶜ).toReal from
      funext fun n ↦ by rw [Measure.map_apply_of_aemeasurable (hblk.forall_aemeasurable n)
        hU_open.isClosed_compl.measurableSet, Measure.real]]
    simpa only [ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_lim_enn
  refine tendstoInDistribution_of_tendsto_measure_dist_ge h_cont_dist h_w_aem fun ε hε ↦
    squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ measureReal_mono fun ω hω ↦ ?_⟩) hsing_tendsto
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, U_blk, X_blk] at hω ⊢
  intro hunit; have heq := ((drifting_block_cancellation c R a b₀ k S ν hn ω).2.2 hunit).2
  change ε ≤ dist (driftingRepresenterWeight c R a b₀ k S ν n ω) (g_blk (X_blk n ω)) at hω
  rw [heq, dist_self] at hω; exact not_le_of_gt hε hω

end LocalToZeroLimit

/-! ### 4. Non-Degeneracy, `c`-Dependence, and Inconsistency (`O_p(1)` and not `o_p(1)`) -/

section NonDegeneracyAndInconsistency

private lemma inner_drifting_clt_vec_u {d₁ d₂ : ℕ} (q₀ : Fin d₁ ⊕ Fin d₂ → ℝ) (j : Fin d₂)
    (M : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₂) ℝ) (v : Fin d₂ → ℝ) :
    inner ℝ (WithLp.toLp 2 (Sum.elim M.vec v)) (WithLp.toLp 2 (Sum.elim
      (fun p : Fin d₂ × (Fin d₁ ⊕ Fin d₂) ↦ if p.1 = j then q₀ p.2 else 0)
      (fun s : Fin d₂ ↦ if s = j then -1 else 0))) = (Mᵀ *ᵥ q₀ - v) j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Fintype.sum_prod_type]; simp [Matrix.vec, mul_comm, sub_eq_add_neg]

/-- **Randomness / non-degeneracy of the drifting limit**: when `[A, c * m_tilde + ξ]` is a.s.
invertible and every solution `q₀` of `Aᵀ *ᵥ q₀ = v₀` leaves positive variance in at least one
coordinate of `ξᵀ *ᵥ q₀ - ζ`, the limit distribution assigns measure zero to every singleton `{q₀}`
and cannot be almost surely constant. -/
theorem driftingLimit_not_const
    {Ω' : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {A : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁) ℝ} {m_tilde : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₂) ℝ}
    {v₀ : Fin d₁ → ℝ} {v_tilde : Fin d₂ → ℝ} (c : ℝ)
    {Jcov : Matrix ((Fin d₂ × (Fin d₁ ⊕ Fin d₂)) ⊕ Fin d₂)
      ((Fin d₂ × (Fin d₁ ⊕ Fin d₂)) ⊕ Fin d₂) ℝ} (hJcov : Jcov.PosSemidef)
    {ξ : Ω' → Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₂) ℝ} {ζ : Ω' → Fin d₂ → ℝ}
    (hξζ : HasLaw (fun ω' ↦ WithLp.toLp 2 (Sum.elim (ξ ω').vec (ζ ω')))
      (multivariateGaussian 0 Jcov) P')
    (h_ae_unit : ∀ᵐ ω' ∂P', IsUnit (Matrix.fromCols A (c • m_tilde + ξ ω')))
    (h_nondeg : ∀ q₀ : Fin d₁ ⊕ Fin d₂ → ℝ, Aᵀ *ᵥ q₀ = v₀ →
      ∃ j : Fin d₂, 0 < Var[fun ω' ↦ ((ξ ω')ᵀ *ᵥ q₀ - ζ ω') j; P']) :
    ∀ q₀ : Fin d₁ ⊕ Fin d₂ → ℝ,
      P' {ω' | driftingLimit A m_tilde v₀ v_tilde c ξ ζ ω' = q₀} = 0 ∧
      P'.real {ω' | driftingLimit A m_tilde v₀ v_tilde c ξ ζ ω' = q₀} < 1 ∧
      ¬ (driftingLimit A m_tilde v₀ v_tilde c ξ ζ =ᵐ[P'] fun _ ↦ q₀) := by
  intro q₀
  have hzero : P' {ω' | driftingLimit A m_tilde v₀ v_tilde c ξ ζ ω' = q₀} = 0 := by
    by_cases h_exists : ∃ ω' : Ω', IsUnit (Matrix.fromCols A (c • m_tilde + ξ ω')) ∧
        driftingLimit A m_tilde v₀ v_tilde c ξ ζ ω' = q₀
    · obtain ⟨ω₀, hunit₀, hq₀⟩ := h_exists
      have hmul_eq (ω' : Ω') (hu : IsUnit (Matrix.fromCols A (c • m_tilde + ξ ω')))
          (hω' : driftingLimit A m_tilde v₀ v_tilde c ξ ζ ω' = q₀) :
          (Matrix.fromCols A (c • m_tilde + ξ ω'))ᵀ *ᵥ q₀ = Sum.elim v₀ (c • v_tilde + ζ ω') := by
        rw [← hω', driftingLimit_def]; dsimp only
        rw [Matrix.transpose_nonsing_inv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
          (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hu),
          Matrix.one_mulVec]
      have hAq₀ : Aᵀ *ᵥ q₀ = v₀ := by
        ext i; have h := congrFun (hmul_eq ω₀ hunit₀ hq₀) (Sum.inl i)
        rwa [Matrix.transpose_fromCols, Matrix.fromRows_mulVec, Sum.elim_inl] at h
      obtain ⟨j, hj_var⟩ := h_nondeg q₀ hAq₀
      let u_j : EuclideanSpace ℝ ((Fin d₂ × (Fin d₁ ⊕ Fin d₂)) ⊕ Fin d₂) :=
        WithLp.toLp 2 (Sum.elim (fun p : Fin d₂ × (Fin d₁ ⊕ Fin d₂) ↦ if p.1 = j then q₀ p.2 else 0)
          (fun j' : Fin d₂ ↦ if j' = j then -1 else 0))
      have hW_law := hasLaw_inner_right_multivariateGaussian hJcov hξζ u_j
      rw [show (fun ω' ↦ inner ℝ (WithLp.toLp 2 (Sum.elim (ξ ω').vec (ζ ω'))) u_j) =
          fun ω' ↦ ((ξ ω')ᵀ *ᵥ q₀ - ζ ω') j from
        funext fun ω' ↦ inner_drifting_clt_vec_u q₀ j (ξ ω') (ζ ω')] at hW_law
      let v_j : ℝ≥0 := ⟨u_j.ofLp ⬝ᵥ Jcov.mulVec u_j.ofLp, hJcov.dotProduct_mulVec_nonneg u_j.ofLp⟩
      have hvj_ne : v_j ≠ 0 := fun h0 ↦ by
        have hv : (v_j : ℝ) = Var[fun ω' ↦ ((ξ ω')ᵀ *ᵥ q₀ - ζ ω') j; P'] := by
          rw [← variance_id_map hW_law.aemeasurable, hW_law.map_eq]
          exact ProbabilityTheory.variance_id_gaussianReal.symm
        rw [h0, NNReal.coe_zero] at hv; linarith
      have : NullSingletonClass (gaussianReal (inner ℝ (0 : EuclideanSpace ℝ _) u_j) v_j) :=
        nullSingletonClass_gaussianReal hvj_ne
      let det_val : ℝ := c * v_tilde j - c * (m_tildeᵀ *ᵥ q₀) j
      have hdet_null : P' {ω' | ((ξ ω')ᵀ *ᵥ q₀ - ζ ω') j = det_val} = 0 := by
        change P' ((fun ω' ↦ ((ξ ω')ᵀ *ᵥ q₀ - ζ ω') j) ⁻¹' {det_val}) = 0
        rw [← Measure.map_apply_of_aemeasurable hW_law.aemeasurable (measurableSet_singleton _),
          hW_law.map_eq, measure_singleton]
      have hsub : {ω' | driftingLimit A m_tilde v₀ v_tilde c ξ ζ ω' = q₀} ⊆
          {ω' | ¬ IsUnit (Matrix.fromCols A (c • m_tilde + ξ ω'))} ∪
            {ω' | ((ξ ω')ᵀ *ᵥ q₀ - ζ ω') j = det_val} := fun ω' hω' ↦ by
        by_cases hu : IsUnit (Matrix.fromCols A (c • m_tilde + ξ ω'))
        · right; have h := congrFun (hmul_eq ω' hu hω') (Sum.inr j)
          rw [Matrix.transpose_fromCols, Matrix.fromRows_mulVec, Sum.elim_inr, Matrix.transpose_add,
            Matrix.transpose_smul, Matrix.add_mulVec, Matrix.smul_mulVec, Sum.elim_inr] at h
          change c * (m_tildeᵀ *ᵥ q₀) j + ((ξ ω')ᵀ *ᵥ q₀) j = c * v_tilde j + ζ ω' j at h
          change ((ξ ω')ᵀ *ᵥ q₀) j - ζ ω' j = det_val; dsimp only [det_val]; linarith
        · exact Or.inl hu
      exact measure_mono_null hsub (measure_union_null (ae_iff.mp h_ae_unit) hdet_null)
    · push Not at h_exists
      exact measure_mono_null
        (fun ω' hω' ↦ show ¬ IsUnit _ from fun hu ↦ h_exists ω' hu hω') (ae_iff.mp h_ae_unit)
  refine ⟨hzero, by simp [Measure.real, hzero], fun hae ↦ ?_⟩
  have huniv : P' Set.univ ≤ P' {ω' | driftingLimit A m_tilde v₀ v_tilde c ξ ζ ω' = q₀} +
      P' {ω' | driftingLimit A m_tilde v₀ v_tilde c ξ ζ ω' ≠ q₀} :=
    (measure_mono fun ω' _ ↦ em _).trans (measure_union_le _ _)
  rw [measure_univ, hzero, ae_iff.mp hae, add_zero] at huniv; simp at huniv

/-- **Verification of Gaussian non-degeneracy from positive definiteness on missingness**:
when `0 < d₂`, `R₀ ∈ {0, 1}` a.s., `ν₀` is independent of `(R₀, a₀, k₀, b₀₀)` with zero mean and
positive variance, fourth moments are finite, and `E[(1 - R₀) k₀ k₀ᵀ]` is positive definite,
every `q₀` yields positive variance in at least one coordinate of `ξᵀ *ᵥ q₀ - ζ`. -/
theorem driftingLimit_nondegen_of_posDef
    {Ω Ω' : Type*} {d₁ d₂ : ℕ} (hd₂ : 0 < d₂) [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    {R₀ ν₀ : Ω → ℝ} {a₀ : Ω → Fin d₁ ⊕ Fin d₂ → ℝ} {b₀₀ : Ω → Fin d₁ → ℝ}
    {k₀ : Ω → Fin d₂ → ℝ} (hR_aem : AEMeasurable R₀ P) (hR_bin : ∀ᵐ ω ∂P, R₀ ω = 0 ∨ R₀ ω = 1)
    (hν_indep : ν₀ ⟂ᵢ[P] (fun ω ↦ (R₀ ω, a₀ ω, b₀₀ ω, k₀ ω)))
    (hν_mean : ∫ ω, ν₀ ω ∂P = 0) (hν_var : 0 < Var[ν₀; P])
    (ha_Lp : MemLp a₀ 4 P) (hk_Lp : MemLp k₀ 4 P) (hν_Lp : MemLp ν₀ 4 P)
    (hMk_pd : (Matrix.of fun i j ↦ ∫ ω, (1 - R₀ ω) * k₀ ω i * k₀ ω j ∂P).PosDef)
    {ξ : Ω' → Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₂) ℝ} {ζ : Ω' → Fin d₂ → ℝ}
    (hξζ : HasLaw (fun ω' ↦ WithLp.toLp 2 (Sum.elim (ξ ω').vec (ζ ω')))
      (multivariateGaussian 0 (driftingJointCovMatrix P R₀ a₀ ν₀ k₀)) P') :
    ∀ q₀ : Fin d₁ ⊕ Fin d₂ → ℝ,
      ∃ j : Fin d₂, 0 < Var[fun ω' ↦ ((ξ ω')ᵀ *ᵥ q₀ - ζ ω') j; P'] := by
  intro q₀; let j : Fin d₂ := ⟨0, hd₂⟩; refine ⟨j, ?_⟩
  let ι_clt := (Fin d₂ × (Fin d₁ ⊕ Fin d₂)) ⊕ Fin d₂
  let X_clt : Ω → EuclideanSpace ℝ ι_clt := fun ω ↦ WithLp.toLp 2 (Sum.elim
    (Matrix.of fun r s ↦ R₀ ω * a₀ ω r * ν₀ ω * k₀ ω s).vec (fun s ↦ (1 - R₀ ω) * ν₀ ω * k₀ ω s))
  let u_j : EuclideanSpace ℝ ι_clt := WithLp.toLp 2 (Sum.elim
    (fun p : Fin d₂ × (Fin d₁ ⊕ Fin d₂) ↦ if p.1 = j then q₀ p.2 else 0)
    (fun s : Fin d₂ ↦ if s = j then -1 else 0))
  have hX_Lp := memLp_two_drifting_clt_vec hR_aem hR_bin ha_Lp hk_Lp hν_Lp hν_indep
  have hJcov_psd : (driftingJointCovMatrix P R₀ a₀ ν₀ k₀).PosSemidef := by
    rw [driftingJointCovMatrix_def]; exact posSemidef_covMatrix_map hX_Lp
  have hW_law := hasLaw_inner_right_multivariateGaussian hJcov_psd hξζ u_j
  rw [show (fun ω' ↦ inner ℝ (WithLp.toLp 2 (Sum.elim (ξ ω').vec (ζ ω'))) u_j) =
      fun ω' ↦ ((ξ ω')ᵀ *ᵥ q₀ - ζ ω') j from
    funext fun ω' ↦ inner_drifting_clt_vec_u q₀ j (ξ ω') (ζ ω')] at hW_law
  have hvar_Z : Var[fun ω' ↦ ((ξ ω')ᵀ *ᵥ q₀ - ζ ω') j; P'] =
      u_j.ofLp ⬝ᵥ (driftingJointCovMatrix P R₀ a₀ ν₀ k₀).mulVec u_j.ofLp := by
    rw [← variance_id_map hW_law.aemeasurable, hW_law.map_eq]
    exact ProbabilityTheory.variance_id_gaussianReal
  have hvar_X : Var[fun ω ↦ inner ℝ (X_clt ω) u_j; P] =
      u_j.ofLp ⬝ᵥ (driftingJointCovMatrix P R₀ a₀ ν₀ k₀).mulVec u_j.ofLp := by
    have hXm := hX_Lp.aestronglyMeasurable.aemeasurable
    have hmap : MemLp id 2 (P.map X_clt) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hXm).mpr hX_Lp
    rw [show (fun ω ↦ inner ℝ (X_clt ω) u_j) = (fun z : EuclideanSpace ℝ ι_clt ↦ inner ℝ u_j z) ∘
      X_clt from funext fun ω ↦ real_inner_comm _ _, ← variance_map (by fun_prop) hXm,
      ← covariance_self (by fun_prop), ← covarianceBilin_apply_eq_cov hmap,
      TauCeti.covarianceBilin_eq_covMatrix (P.map X_clt) hmap u_j u_j, driftingJointCovMatrix_def]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  rw [hvar_Z, ← hvar_X]
  let g : Ω → ℝ := fun ω ↦ R₀ ω * (q₀ ⬝ᵥ a₀ ω) * k₀ ω j - (1 - R₀ ω) * k₀ ω j
  have hinner_X : (fun ω ↦ inner ℝ (X_clt ω) u_j) = fun ω ↦ ν₀ ω * g ω := by
    ext ω
    have h := inner_drifting_clt_vec_u q₀ j
      (Matrix.of fun r s ↦ R₀ ω * a₀ ω r * ν₀ ω * k₀ ω s) (fun s ↦ (1 - R₀ ω) * ν₀ ω * k₀ ω s)
    dsimp only [X_clt, u_j] at h ⊢; rw [h]
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, g]
    have hsum : (∑ r : Fin d₁ ⊕ Fin d₂, R₀ ω * a₀ ω r * ν₀ ω * k₀ ω j * q₀ r) =
        ν₀ ω * (R₀ ω * (∑ r : Fin d₁ ⊕ Fin d₂, q₀ r * a₀ ω r) * k₀ ω j) := by
      simp only [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsum]; ring
  have h1R_bin : ∀ᵐ ω ∂P, (1 - R₀ ω) = 0 ∨ (1 - R₀ ω) = 1 :=
    hR_bin.mono fun ω hω ↦ by rcases hω with h | h <;> simp [h]
  have hg_Lp : MemLp g 2 P := by
    have hdot_Lp : MemLp (fun ω ↦ q₀ ⬝ᵥ a₀ ω) 4 P := by
      rw [show (fun ω ↦ q₀ ⬝ᵥ a₀ ω) = ∑ r, fun ω ↦ q₀ r * a₀ ω r by
        ext ω; simp [dotProduct, Finset.sum_apply]]
      exact memLp_finsetSum' Finset.univ fun r _ ↦ (memLp_coord_four ha_Lp r).const_mul (q₀ r)
    rw [show g = fun ω ↦ R₀ ω * (q₀ ⬝ᵥ a₀ ω * k₀ ω j) - (1 - R₀ ω) * k₀ ω j from
      funext fun ω ↦ by simp [g, mul_assoc]]
    exact (memLp_two_mul_of_ae_zero_or_one hR_aem hR_bin (memLp_two_mul_of_four hdot_Lp
      (memLp_coord_four hk_Lp j))).sub (memLp_two_mul_of_ae_zero_or_one
      (aemeasurable_const.sub hR_aem) h1R_bin (memLp_coord_two_of_four hk_Lp j))
  let h_fn : ℝ × (Fin d₁ ⊕ Fin d₂ → ℝ) × (Fin d₁ → ℝ) × (Fin d₂ → ℝ) → ℝ := fun p ↦
    p.1 * (q₀ ⬝ᵥ p.2.1) * p.2.2.2 j - (1 - p.1) * p.2.2.2 j
  have hνg_indep : ν₀ ⟂ᵢ[P] g := hν_indep.comp measurable_id (by fun_prop : Measurable h_fn)
  have hmean0 : ∫ ω, ν₀ ω * g ω ∂P = 0 :=
    (integral_relevanceNoise_mul_eq_zero hν_indep (hν_Lp.integrable (by norm_num)) hν_mean
      (g := fun ω ↦ (R₀ ω, a₀ ω, b₀₀ ω, k₀ ω)) (h := h_fn) (by fun_prop)
      (hg_Lp.integrable one_le_two)).2
  have hν_sq_int := (hν_Lp.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq
  have hg_sq_int := hg_Lp.integrable_sq
  have hsq_indep : (fun ω ↦ ν₀ ω ^ 2) ⟂ᵢ[P] (fun ω ↦ g ω ^ 2) :=
    hνg_indep.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hinner_Lp : MemLp (fun ω ↦ inner ℝ (X_clt ω) u_j) 2 P := by
    rw [hinner_X]
    refine (memLp_two_iff_integrable_sq
      (hν_Lp.aestronglyMeasurable.mul hg_Lp.aestronglyMeasurable)).mpr ?_
    simp_rw [Pi.mul_apply, mul_pow]; exact hsq_indep.integrable_mul hν_sq_int hg_sq_int
  have hvar_prod : Var[fun ω ↦ inner ℝ (X_clt ω) u_j; P] = Var[ν₀; P] * ∫ ω, g ω ^ 2 ∂P := by
    rw [variance_eq_sub hinner_Lp, variance_eq_sub (hν_Lp.mono_exponent (by norm_num)), hν_mean,
      show (∫ ω, (fun ω ↦ inner ℝ (X_clt ω) u_j) ω ∂P) = 0 by rw [hinner_X, hmean0]]
    simp only [zero_pow two_ne_zero, sub_zero, Pi.pow_apply, hinner_X, mul_pow]
    exact hsq_indep.integral_fun_mul_eq_mul_integral hν_sq_int.aestronglyMeasurable
      hg_sq_int.aestronglyMeasurable
  have hk_sq_int : Integrable (fun ω ↦ (1 - R₀ ω) * k₀ ω j * k₀ ω j) P := by
    simpa [sq, mul_assoc] using integrable_mul_of_ae_zero_or_one (aemeasurable_const.sub hR_aem)
      h1R_bin (memLp_coord_two_of_four hk_Lp j).integrable_sq
  have hdiag_pos : 0 < ∫ ω, (1 - R₀ ω) * k₀ ω j * k₀ ω j ∂P := by
    have hpd := hMk_pd.re_dotProduct_pos
      (Function.ne_iff.mpr ⟨j, by simp⟩ : Pi.single j (1 : ℝ) ≠ 0)
    simpa [Matrix.dotProduct_mulVec, Matrix.mulVec_single, dotProduct_single] using hpd
  have hle_g : ∫ ω, (1 - R₀ ω) * k₀ ω j * k₀ ω j ∂P ≤ ∫ ω, g ω ^ 2 ∂P := by
    refine integral_mono_ae hk_sq_int hg_sq_int (hR_bin.mono fun ω hω ↦ ?_)
    rcases hω with h0 | h1
    · simp [g, h0]; ring_nf; rfl
    · simp only [h1, sub_self, zero_mul]; exact sq_nonneg _
  rw [hvar_prod]; exact mul_pos hν_var (lt_of_lt_of_le hdiag_pos hle_g)

/-- **Dependence of the limit law on `c`**: if `[A, m_tilde]` is invertible and `driftingLimit c₀`
assigns zero probability to every singleton, then `P'.map (driftingLimit ... c)` cannot agree with
`P'.map (driftingLimit ... c₀)` for all `c > c₀` (proved via convergence as `c → ∞` to the
deterministic limit `[A, m_tilde]⁻¹ᵀ (v₀, v_tilde)`). -/
theorem driftingLimit_depends_on_c
    {Ω' : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {A : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁) ℝ} {m_tilde : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₂) ℝ}
    {v₀ : Fin d₁ → ℝ} {v_tilde : Fin d₂ → ℝ}
    {ξ : Ω' → Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₂) ℝ} {ζ : Ω' → Fin d₂ → ℝ}
    (hξ : AEMeasurable ξ P') (hζ : AEMeasurable ζ P')
    (hM_tilde : IsUnit (Matrix.fromCols A m_tilde)) (c₀ : ℝ)
    (h_not_const : ∀ q₀ : Fin d₁ ⊕ Fin d₂ → ℝ,
      P' {ω' | driftingLimit A m_tilde v₀ v_tilde c₀ ξ ζ ω' = q₀} = 0) :
    ∃ c : ℝ, c₀ < c ∧ P'.map (driftingLimit A m_tilde v₀ v_tilde c ξ ζ) ≠
      P'.map (driftingLimit A m_tilde v₀ v_tilde c₀ ξ ζ) := by
  by_contra! hconst
  let q_tilde : Fin d₁ ⊕ Fin d₂ → ℝ := (Matrix.fromCols A m_tilde)⁻¹ᵀ *ᵥ Sum.elim v₀ v_tilde
  let c_seq : ℕ → ℝ := fun n ↦ max c₀ 0 + 1 + (n : ℝ)
  have hc_gt (n : ℕ) : c₀ < c_seq n := by
    dsimp [c_seq]; linarith [le_max_left c₀ 0, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hc_pos (n : ℕ) : 0 < c_seq n := by
    dsimp [c_seq]; linarith [le_max_right c₀ 0, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hscale_eq (c : ℝ) (hc : c ≠ 0) (ω' : Ω') :
      Matrix.fromCols A (c • m_tilde + ξ ω') =
        Matrix.fromCols A (m_tilde + c⁻¹ • ξ ω') * relevanceScaleMatrix d₁ d₂ c ∧
      Sum.elim v₀ (c • v_tilde + ζ ω') =
        relevanceScaleMatrix d₁ d₂ c *ᵥ Sum.elim v₀ (v_tilde + c⁻¹ • ζ ω') := by
    refine ⟨?_, ?_⟩
    · rw [relevanceScaleMatrix_def]; ext r s; rw [Matrix.mul_apply, Fintype.sum_sum_type]
      rcases s with j | j
      · simp [Matrix.fromCols, Matrix.fromBlocks, Matrix.one_apply, Matrix.zero_apply]
      · simp only [Matrix.fromCols_apply_inr, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
          smul_eq_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Finset.sum_const_zero, zero_add, Matrix.add_apply]
        calc c * m_tilde r j + ξ ω' r j
            = m_tilde r j * c + (c⁻¹ * c) * ξ ω' r j := by rw [inv_mul_cancel₀ hc, one_mul]; ring
          _ = (m_tilde r j + c⁻¹ * ξ ω' r j) * c := by ring
    · ext s; rcases s with j | j
      · simp [relevanceScaleMatrix_mulVec_inl]
      · simp [relevanceScaleMatrix_mulVec_inr, mul_add, ← mul_assoc, mul_inv_cancel₀ hc]
  have hlim_pt (ω' : Ω') : Tendsto (fun n ↦ driftingLimit A m_tilde v₀ v_tilde (c_seq n) ξ ζ ω')
      atTop (𝓝 q_tilde) := by
    have hinv_c : Tendsto (fun n : ℕ ↦ (c_seq n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_atTop.mpr fun b ↦
        let ⟨N, _⟩ := exists_nat_gt b
        ⟨N, fun n hn ↦ by
          dsimp [c_seq]; linarith [le_max_right c₀ 0, (Nat.cast_le.mpr hn : (N : ℝ) ≤ n)]⟩)
    let M_n := fun n ↦ Matrix.fromCols A (m_tilde + (c_seq n)⁻¹ • ξ ω')
    let v_n := fun n ↦ Sum.elim v₀ (v_tilde + (c_seq n)⁻¹ • ζ ω')
    have hM_tend : Tendsto M_n atTop (𝓝 (Matrix.fromCols A m_tilde)) :=
      (continuous_matrix_fromCols (continuous_const : Continuous fun _ : Matrix _ _ ℝ ↦ A)
        continuous_id).continuousAt.tendsto.comp
        (by simpa using (tendsto_const_nhds (x := m_tilde)).add (hinv_c.smul_const (ξ ω')))
    have hv_tend : Tendsto v_n atTop (𝓝 (Sum.elim v₀ v_tilde)) := tendsto_pi_nhds.mpr fun s ↦ by
      rcases s with j | j <;>
        [simp [v_n]; simpa [v_n] using tendsto_const_nhds.add (hinv_c.smul_const (ζ ω' j))]
    have hdet_ne : (Matrix.fromCols A m_tilde).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hM_tilde)
    have hprod_tend : Tendsto (fun n ↦ (M_n n)⁻¹ᵀ *ᵥ v_n n) atTop (𝓝 q_tilde) :=
      (continuous_fst.matrix_mulVec continuous_snd).continuousAt.tendsto.comp
        ((((continuous_id.matrix_transpose).continuousAt.comp
          (continuousAt_id.matrix_inv hdet_ne)).tendsto.comp hM_tend).prodMk_nhds hv_tend)
    refine hprod_tend.congr fun n ↦ ?_
    obtain ⟨hM_eq, hv_eq⟩ := hscale_eq (c_seq n) (hc_pos n).ne' ω'
    rw [driftingLimit_def]; dsimp only; rw [hM_eq, hv_eq]
    exact (relevanceScaleMatrix_inv_transpose_mulVec _ _ (hc_pos n).ne').symm
  have hlim_aem (c : ℝ) : AEMeasurable (driftingLimit A m_tilde v₀ v_tilde c ξ ζ) P' := by
    have hM : AEMeasurable (fun ω' ↦ Matrix.fromCols A (c • m_tilde + ξ ω')) P' :=
      (continuous_matrix_fromCols (continuous_const : Continuous fun _ : Matrix _ _ ℝ ↦ A)
        ((continuous_const : Continuous fun _ : Matrix _ _ ℝ ↦ c • m_tilde).add
          continuous_id)).measurable.comp_aemeasurable hξ
    have hv : AEMeasurable (fun ω' ↦ Sum.elim v₀ (c • v_tilde + ζ ω')) P' :=
      aemeasurable_pi_iff.mpr fun s ↦ by
        rcases s with j | j <;>
          [exact aemeasurable_const;
           exact aemeasurable_const.add ((measurable_pi_apply j).comp_aemeasurable hζ)]
    rw [driftingLimit_def]; exact aemeasurable_matrix_inv_transpose_mulVec hM hv
  have h_dist_zero (ε : ℝ) (hε : 0 < ε) :
      P'.real {ω' | ε ≤ dist (driftingLimit A m_tilde v₀ v_tilde c₀ ξ ζ ω') q_tilde} = 0 := by
    have htend := tendsto_measureReal_dist_ge_of_tendsto_ae (fun n ↦ hlim_aem (c_seq n))
      (ae_of_all P' hlim_pt) hε
    let S₀ : Set (Fin d₁ ⊕ Fin d₂ → ℝ) := {q | ε ≤ dist q q_tilde}
    have hS_meas : MeasurableSet S₀ :=
      (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet
    have hconst_n (n : ℕ) :
        P'.real {ω' | ε ≤ dist (driftingLimit A m_tilde v₀ v_tilde (c_seq n) ξ ζ ω') q_tilde} =
        P'.real {ω' | ε ≤ dist (driftingLimit A m_tilde v₀ v_tilde c₀ ξ ζ ω') q_tilde} := by
      simp only [Measure.real]
      change (P' (driftingLimit A m_tilde v₀ v_tilde (c_seq n) ξ ζ ⁻¹' S₀)).toReal =
        (P' (driftingLimit A m_tilde v₀ v_tilde c₀ ξ ζ ⁻¹' S₀)).toReal
      rw [← Measure.map_apply_of_aemeasurable (hlim_aem (c_seq n)) hS_meas,
        ← Measure.map_apply_of_aemeasurable (hlim_aem c₀) hS_meas, hconst (c_seq n) (hc_gt n)]
    simp_rw [hconst_n] at htend; exact (tendsto_nhds_unique htend tendsto_const_nhds).symm
  have h_ne_zero : P' {ω' | driftingLimit A m_tilde v₀ v_tilde c₀ ξ ζ ω' ≠ q_tilde} = 0 := by
    refine measure_mono_null (fun ω' hω' ↦ ?_) (measure_iUnion_null fun k : ℕ ↦
      (measureReal_eq_zero_iff (measure_ne_top P' _)).mp
        (h_dist_zero (1 / ((k : ℝ) + 1)) (by positivity)))
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.mpr hω'); exact Set.mem_iUnion.mpr ⟨k, hk.le⟩
  have huniv : P' Set.univ ≤ P' {ω' | driftingLimit A m_tilde v₀ v_tilde c₀ ξ ζ ω' = q_tilde} +
      P' {ω' | driftingLimit A m_tilde v₀ v_tilde c₀ ξ ζ ω' ≠ q_tilde} :=
    (measure_mono fun ω' _ ↦ em _).trans (measure_union_le _ _)
  rw [measure_univ, h_not_const q_tilde, h_ne_zero, add_zero] at huniv; simp at huniv

private lemma exists_norm_ge_measure_lt {p : ℕ} (μ : Measure (Fin p → ℝ)) [IsFiniteMeasure μ]
    {η : ℝ} (hη : 0 < η) : ∃ k : ℕ, μ {x : Fin p → ℝ | (k : ℝ) ≤ ‖x‖} < ENNReal.ofReal η := by
  have h_inter : ⋂ k : ℕ, {x : Fin p → ℝ | (k : ℝ) ≤ ‖x‖} = ∅ := by
    ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_forall, not_le]; exact exists_nat_gt ‖x‖
  have ht := tendsto_measure_iInter_atTop (fun k ↦ (isClosed_le continuous_const
    continuous_norm).measurableSet.nullMeasurableSet) (fun i j hij x hx ↦
    by simpa only [Set.mem_ofPred_eq] using (Nat.cast_le.mpr hij).trans hx) ⟨0, measure_ne_top μ _⟩
  rw [h_inter, measure_empty] at ht
  exact (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))).exists

/-- **Tightness (`O_p(1)`) and failure of consistency at any rate (`¬ o_p(1)`)**:
from an asymptotic Z-estimator linearization `-H *ᵥ (betaHat n - β₀) = scoreMean0 + r₀ᵀ *ᵥ hatq n +
rem n` with `IsUnit H`, `scoreMean0 + r₀ᵀ *ᵥ q_tilde = 0`, `hatq ⇒ q_lim`, and `rem →_p 0`,
1. `betaHat n - β₀ ⇒ (-H⁻¹) *ᵥ (r₀ᵀ *ᵥ (q_lim - q_tilde))`,
2. `betaHat n - β₀` is uniformly tight (`O_p(1)`), and
3. whenever `0 < P' {ω' | r₀ᵀ *ᵥ (q_lim ω' - q_tilde) ≠ 0}`, `betaHat` is inconsistent and
   `r_n n • (betaHat n - β₀)` does not converge in probability to `0` for any rate `r_n ≥ 1`. -/
theorem drifting_beta_not_consistent
    {Ω Ω' ι : Type*} {p : ℕ} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : IsUnit H)
    {scoreMean0 : Fin p → ℝ} {r₀ : Matrix ι (Fin p) ℝ} {q_tilde : ι → ℝ}
    (h_pop_zero : scoreMean0 + r₀ᵀ *ᵥ q_tilde = 0)
    {betaHat : ℕ → Ω → (Fin p → ℝ)} {β₀ : Fin p → ℝ}
    {hatq : ℕ → Ω → (ι → ℝ)} {rem : ℕ → Ω → (Fin p → ℝ)} {q_lim : Ω' → (ι → ℝ)}
    (h_beta_aem : ∀ n, AEMeasurable (betaHat n) P) (h_rem_aem : ∀ n, AEMeasurable (rem n) P)
    (h_lin : ∀ n ω, -H *ᵥ (betaHat n ω - β₀) = scoreMean0 + r₀ᵀ *ᵥ hatq n ω + rem n ω)
    (hq_dist : TendstoInDistribution hatq atTop q_lim (fun _ ↦ P) P')
    (h_rem_prob : TendstoInMeasure P rem atTop 0) :
    TendstoInDistribution (fun n ω ↦ betaHat n ω - β₀) atTop
      (fun ω' ↦ (-H⁻¹) *ᵥ (r₀ᵀ *ᵥ (q_lim ω' - q_tilde))) (fun _ ↦ P) P' ∧
    (∀ η : ℝ, 0 < η → ∃ R_bd : ℝ, 0 < R_bd ∧
      ∀ n : ℕ, P.real {ω | R_bd ≤ ‖betaHat n ω - β₀‖} < η) ∧
    (0 < P' {ω' | r₀ᵀ *ᵥ (q_lim ω' - q_tilde) ≠ 0} →
      ¬ TendstoInMeasure P betaHat atTop (fun _ ↦ β₀) ∧
      ∀ r_n : ℕ → ℝ, (∀ᶠ n in atTop, 1 ≤ r_n n) →
        ¬ TendstoInMeasure P (fun n ω ↦ r_n n • (betaHat n ω - β₀)) atTop 0) := by
  let g_q : (ι → ℝ) → (Fin p → ℝ) := fun q ↦ (-H⁻¹) *ᵥ (r₀ᵀ *ᵥ (q - q_tilde))
  have h_main_dist := hq_dist.continuous_comp (continuous_const.matrix_mulVec
    (continuous_const.matrix_mulVec (continuous_id.sub continuous_const)) : Continuous g_q)
  let L_H : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ) := (-H⁻¹).mulVecLin.toContinuousLinearMap
  have hL_rem_prob : TendstoInMeasure P (fun n ω ↦ (-H⁻¹) *ᵥ rem n ω) atTop 0 := by
    rw [tendstoInMeasure_iff_norm] at h_rem_prob ⊢; intro ε hε
    let C : ℝ := ‖L_H‖ + 1; have hC_pos : 0 < C := by positivity
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h_rem_prob (ε / C) (div_pos hε hC_pos)) (fun _ ↦ bot_le) fun n ↦ measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢; rw [div_le_iff₀ hC_pos]
    exact hω.trans ((L_H.le_opNorm (rem n ω)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)))
  have hH_det : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det _).mp hH
  have h_decomp (n : ℕ) (ω : Ω) : betaHat n ω - β₀ = g_q (hatq n ω) + (-H⁻¹) *ᵥ rem n ω := by
    have h_inv_mul : (-H⁻¹) * (-H) = 1 := by
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.nonsing_inv_mul _ hH_det]
    have hrhs : -H *ᵥ (betaHat n ω - β₀) = r₀ᵀ *ᵥ (hatq n ω - q_tilde) + rem n ω := by
      rw [h_lin n ω, eq_neg_of_add_eq_zero_left h_pop_zero, Matrix.mulVec_sub]; abel
    rw [← Matrix.one_mulVec (betaHat n ω - β₀), ← h_inv_mul, ← Matrix.mulVec_mulVec, hrhs,
      Matrix.mulVec_add]
  have h_beta_dist : TendstoInDistribution (fun n ω ↦ betaHat n ω - β₀) atTop
      (fun ω' ↦ (-H⁻¹) *ᵥ (r₀ᵀ *ᵥ (q_lim ω' - q_tilde))) (fun _ ↦ P) P' := by
    have h_add := h_main_dist.add_of_tendstoInMeasure_const hL_rem_prob fun n ↦
      L_H.continuous.measurable.comp_aemeasurable (h_rem_aem n)
    rw [show (fun n ω ↦ betaHat n ω - β₀) = fun n ↦ (fun ω ↦ g_q (hatq n ω)) +
        fun ω ↦ (-H⁻¹) *ᵥ rem n ω from funext fun n ↦ funext fun ω ↦ h_decomp n ω,
      show (fun ω' ↦ (-H⁻¹) *ᵥ (r₀ᵀ *ᵥ (q_lim ω' - q_tilde))) =
        fun ω' ↦ g_q (q_lim ω') + 0 from funext fun ω' ↦ by simp [g_q]]
    exact h_add
  refine ⟨h_beta_dist, ?_, ?_⟩
  · intro η hη
    obtain ⟨k₀, hk₀⟩ := exists_norm_ge_measure_lt
      (P'.map fun ω' ↦ (-H⁻¹) *ᵥ (r₀ᵀ *ᵥ (q_lim ω' - q_tilde))) (half_pos hη)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((Filter.eventually_lt_of_limsup_lt
      ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h_beta_dist.tendsto
        (isClosed_le continuous_const continuous_norm : IsClosed {x : Fin p → ℝ |
          (k₀ : ℝ) ≤ ‖x‖})).trans_lt hk₀)).mono fun _ h ↦ h.le)
    choose k_pre hk_pre using fun n : ℕ ↦
      exists_norm_ge_measure_lt (P.map fun ω ↦ betaHat n ω - β₀) (half_pos hη)
    let R_bd : ℝ := max (k₀ : ℝ) (1 + ((Finset.range N).sup k_pre : ℕ))
    refine ⟨R_bd, lt_of_lt_of_le one_pos (le_trans (le_add_of_nonneg_right
      (Nat.cast_nonneg _)) (le_max_right _ _)), fun n ↦ ?_⟩
    have h_bound (k : ℕ) (hk : (k : ℝ) ≤ R_bd) (hm : (P.map fun ω ↦ betaHat n ω - β₀)
        {x : Fin p → ℝ | (k : ℝ) ≤ ‖x‖} ≤ ENNReal.ofReal (η / 2)) :
        P.real {ω | R_bd ≤ ‖betaHat n ω - β₀‖} < η := by
      have h1 : P.real {ω | R_bd ≤ ‖betaHat n ω - β₀‖} ≤
          ((P.map fun ω ↦ betaHat n ω - β₀) {x : Fin p → ℝ | (k : ℝ) ≤ ‖x‖}).toReal := by
        rw [Measure.map_apply_of_aemeasurable ((h_beta_aem n).sub_const β₀)
          (isClosed_le continuous_const continuous_norm).measurableSet, Measure.real]
        exact ENNReal.toReal_mono (measure_ne_top P _)
          (measure_mono fun ω (hω : R_bd ≤ ‖betaHat n ω - β₀‖) ↦ hk.trans hω)
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
      rw [ENNReal.toReal_ofReal (half_pos hη).le] at h2
      exact lt_of_le_of_lt (h1.trans h2) (half_lt_self hη)
    by_cases hnN : n < N
    · refine h_bound (k_pre n) (le_trans (by linarith [show (k_pre n : ℝ) ≤
        ((Finset.range N).sup k_pre : ℕ) from Nat.cast_le.mpr (Finset.le_sup
          (Finset.mem_range.mpr hnN))]) (le_max_right _ _)) (hk_pre n).le
    · exact h_bound k₀ (le_max_left _ _) (hN n (not_lt.mp hnN))
  · intro h_pos
    have h_rate : ∀ r_n : ℕ → ℝ, (∀ᶠ n in atTop, 1 ≤ r_n n) →
        ¬ TendstoInMeasure P (fun n ω ↦ r_n n • (betaHat n ω - β₀)) atTop 0 := by
      intro r_n hr_n hr_lim
      have h_sub_lim : TendstoInMeasure P (fun n ω ↦ betaHat n ω - β₀) atTop 0 := by
        rw [tendstoInMeasure_iff_norm] at hr_lim ⊢; intro ε hε
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hr_lim ε hε)
          (Eventually.of_forall fun _ ↦ bot_le) ?_
        filter_upwards [hr_n] with n hn; refine measure_mono fun ω hω ↦ ?_
        simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, norm_smul, Real.norm_eq_abs] at hω ⊢
        exact hω.trans (le_mul_of_one_le_left (norm_nonneg _) (le_trans hn (le_abs_self _)))
      have hmap_eq := tendstoInDistribution_unique _ h_beta_dist
        (h_sub_lim.tendstoInDistribution_of_aemeasurable
          (fun n ↦ (h_beta_aem n).sub_const β₀) aemeasurable_const)
      have hopen : IsOpen ({x : Fin p → ℝ | x ≠ 0}) := isOpen_ne
      have h_lhs : (P'.map (fun ω' ↦ (-H⁻¹) *ᵥ (r₀ᵀ *ᵥ (q_lim ω' - q_tilde)))) {x | x ≠ 0} =
          P' {ω' | r₀ᵀ *ᵥ (q_lim ω' - q_tilde) ≠ 0} := by
        rw [Measure.map_apply_of_aemeasurable h_beta_dist.aemeasurable_limit hopen.measurableSet]
        congr 1; ext ω'; simp only [Set.mem_preimage, Set.mem_ofPred_eq, ne_eq, not_iff_not]
        refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, Matrix.mulVec_zero]⟩
        calc r₀ᵀ *ᵥ (q_lim ω' - q_tilde) = ((-H) * (-H⁻¹)) *ᵥ (r₀ᵀ *ᵥ (q_lim ω' - q_tilde)) := by
              rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_nonsing_inv _ hH_det,
                Matrix.one_mulVec]
          _ = (-H) *ᵥ ((-H⁻¹) *ᵥ (r₀ᵀ *ᵥ (q_lim ω' - q_tilde))) :=
              (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      have h_rhs : (P.map (0 : Ω → Fin p → ℝ)) {x : Fin p → ℝ | x ≠ 0} = 0 := by
        rw [show (0 : Ω → Fin p → ℝ) = fun _ ↦ 0 from rfl,
          Measure.map_apply measurable_const hopen.measurableSet]; simp
      have hmeas_eq := congrArg (fun μ : Measure (Fin p → ℝ) ↦ μ {x | x ≠ 0}) hmap_eq
      rw [h_lhs, h_rhs] at hmeas_eq; exact h_pos.ne' hmeas_eq
    refine ⟨fun hcons ↦ h_rate (fun _ ↦ 1) (Eventually.of_forall fun _ ↦ le_rfl) ?_, h_rate⟩
    rw [tendstoInMeasure_iff_norm] at hcons ⊢
    intro ε hε; simpa [one_smul, dist_eq_norm] using hcons ε hε

/-- **Inconsistency corollary under full-column-rank `r₀ᵀ` and diffuse limit `q_lim`**:
when `r₀ᵀ.mulVec` is injective and `q_lim` has no atoms, `P' {ω' | r₀ᵀ *ᵥ (q_lim ω' - q_tilde) ≠
0} = 1 > 0`, so `betaHat` is `O_p(1)` and not `o_p(1)` at any rate `r_n ≥ 1`. -/
theorem drifting_beta_not_consistent_of_injective
    {Ω Ω' ι : Type*} {p : ℕ} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : IsUnit H)
    {scoreMean0 : Fin p → ℝ} {r₀ : Matrix ι (Fin p) ℝ} {q_tilde : ι → ℝ}
    (h_pop_zero : scoreMean0 + r₀ᵀ *ᵥ q_tilde = 0)
    (hr₀_inj : Function.Injective r₀ᵀ.mulVec)
    {betaHat : ℕ → Ω → (Fin p → ℝ)} {β₀ : Fin p → ℝ}
    {hatq : ℕ → Ω → (ι → ℝ)} {rem : ℕ → Ω → (Fin p → ℝ)} {q_lim : Ω' → (ι → ℝ)}
    (h_beta_aem : ∀ n, AEMeasurable (betaHat n) P) (h_rem_aem : ∀ n, AEMeasurable (rem n) P)
    (h_lin : ∀ n ω, -H *ᵥ (betaHat n ω - β₀) = scoreMean0 + r₀ᵀ *ᵥ hatq n ω + rem n ω)
    (hq_dist : TendstoInDistribution hatq atTop q_lim (fun _ ↦ P) P')
    (h_rem_prob : TendstoInMeasure P rem atTop 0)
    (hq_atomless : ∀ q₀ : ι → ℝ, P' {ω' | q_lim ω' = q₀} = 0) :
    ¬ TendstoInMeasure P betaHat atTop (fun _ ↦ β₀) ∧
    ∀ r_n : ℕ → ℝ, (∀ᶠ n in atTop, 1 ≤ r_n n) →
      ¬ TendstoInMeasure P (fun n ω ↦ r_n n • (betaHat n ω - β₀)) atTop 0 := by
  refine (drifting_beta_not_consistent hH h_pop_zero h_beta_aem h_rem_aem h_lin hq_dist
    h_rem_prob).2.2 ?_
  have hzero : P' {ω' | r₀ᵀ *ᵥ (q_lim ω' - q_tilde) = 0} = 0 := by
    have heq : {ω' | r₀ᵀ *ᵥ (q_lim ω' - q_tilde) = 0} = {ω' | q_lim ω' = q_tilde} := by
      ext ω'; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h0 ↦ sub_eq_zero.mp (hr₀_inj (h0.trans (Matrix.mulVec_zero _).symm)),
        fun h0 ↦ by rw [h0, sub_self, Matrix.mulVec_zero]⟩
    exact heq ▸ hq_atomless q_tilde
  have huniv : P' Set.univ ≤ P' {ω' | r₀ᵀ *ᵥ (q_lim ω' - q_tilde) = 0} +
      P' {ω' | r₀ᵀ *ᵥ (q_lim ω' - q_tilde) ≠ 0} :=
    (measure_mono fun ω' _ ↦ em _).trans (measure_union_le _ _)
  rw [measure_univ, hzero, zero_add] at huniv
  rw [le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) huniv]
  exact zero_lt_one

end NonDegeneracyAndInconsistency

end Papers.arxiv_2610_14695
