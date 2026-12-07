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

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2610_14695.RepresenterInfluence
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2610_14695.OptimizingSelector
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Z-Estimator Linearization and Asymptotic Normality (Appendix C.9, Theorem 5.2)

This module formalizes Theorem 5.2 (eq. (18)) and Appendix C.9 of Michael Bücker's "The price
of a weak shadow variable: inference under nonignorable missingness as relevance vanishes"
(`arXiv:2610.14695v3`):

- **Complete-data & empirical Jacobians (Appendix C.9)**: `completeDataJacobian`,
  `empEstimatingFnJacobian`, identification `integral_completeDataJacobian_eq` under
  `DerivativeRepresenterInSieve` and `ShadowExclusion`, componentwise mean-value linearization on a
  compact neighborhood of `β₀`, and a countable-modulus uniform law of large numbers on
  `Metric.closedBall β₀ r`.
- **Asymptotic normality of the Z-estimator (Theorem 5.2, eq. (18))**:
  `tendstoInDistribution_zEstimator`, proving
  `√n • (β̂_n - β₀) ⇒ N(0, H⁻¹ Σ_IF H⁻¹ᵀ)` under i.i.d. sampling, standing regularity conditions,
  `0 ≤ λ_n`, `√n λ_n → 0`, and `P{Ĝ_{λ_n}(β̂_n) ≠ 0} → 0`.
- **Joint non-vacuity witnesses**: see `representerIF_joint_witness` (`ErrataCounterexamples.lean`)
  and `binaryThresholdGaussian_witness` (`OptimizingSelectorCoord.lean`).

All theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_14695

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped Topology ProbabilityTheory ENNReal

/-! ### 1. Complete-Data and Empirical Jacobians (Appendix C.9) -/

section Jacobians

/-- Complete-data Jacobian `H = E[∂ψ(β₀)/∂βᵀ]` (Appendix Condition B.5, Appendix C.9). -/
noncomputable def completeDataJacobian {Ω : Type*} {p : ℕ} [MeasurableSpace Ω] (P : Measure Ω)
    (ψ : Ω → (Fin p → ℝ) → (Fin p → ℝ)) (β₀ : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun j k ↦ ∫ ω, fderiv ℝ (fun β' ↦ ψ ω β' j) β₀ (Pi.single k 1) ∂P

theorem completeDataJacobian_def {Ω : Type*} {p : ℕ} [MeasurableSpace Ω] (P : Measure Ω)
    (ψ : Ω → (Fin p → ℝ) → (Fin p → ℝ)) (β₀ : Fin p → ℝ) :
    completeDataJacobian P ψ β₀ =
      Matrix.of fun j k ↦ ∫ ω, fderiv ℝ (fun β' ↦ ψ ω β' j) β₀ (Pi.single k 1) ∂P := by rfl

@[simp, grind =]
theorem completeDataJacobian_apply {Ω : Type*} {p : ℕ} [MeasurableSpace Ω] (P : Measure Ω)
    (ψ : Ω → (Fin p → ℝ) → (Fin p → ℝ)) (β₀ : Fin p → ℝ) (j k : Fin p) :
    completeDataJacobian P ψ β₀ j k =
      ∫ ω, fderiv ℝ (fun β' ↦ ψ ω β' j) β₀ (Pi.single k 1) ∂P := by rfl

/-- Empirical estimating-function Jacobian evaluated rowwise at `βTilde : Fin p → Fin p → ℝ`
(Appendix C.9). -/
noncomputable def empEstimatingFnJacobian {Ω ι : Type*} {p : ℕ} [Fintype ι] [DecidableEq ι]
    (R : ℕ → Ω → ℝ) (a b : ℕ → Ω → ι → ℝ) (ψ : ℕ → Ω → (Fin p → ℝ) → (Fin p → ℝ))
    (lam : ℝ) (n : ℕ) (ω : Ω) (βTilde : Fin p → (Fin p → ℝ)) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun j k ↦
    empMean n (fun i ω' ↦ R i ω' * fderiv ℝ (fun β' ↦ ψ i ω' β' j) (βTilde j) (Pi.single k 1)) ω +
      dotProduct (empRidgeRepresenterWeight R a b lam n ω)
        (fun r ↦ empMean n (fun i ω' ↦ R i ω' * a i ω' r *
          fderiv ℝ (fun β' ↦ ψ i ω' β' j) (βTilde j) (Pi.single k 1)) ω)

theorem empEstimatingFnJacobian_def {Ω ι : Type*} {p : ℕ} [Fintype ι] [DecidableEq ι]
    (R : ℕ → Ω → ℝ) (a b : ℕ → Ω → ι → ℝ) (ψ : ℕ → Ω → (Fin p → ℝ) → (Fin p → ℝ))
    (lam : ℝ) (n : ℕ) (ω : Ω) (βTilde : Fin p → (Fin p → ℝ)) :
    empEstimatingFnJacobian R a b ψ lam n ω βTilde =
      Matrix.of fun j k ↦
        empMean n
          (fun i ω' ↦ R i ω' * fderiv ℝ (fun β' ↦ ψ i ω' β' j) (βTilde j) (Pi.single k 1)) ω +
          dotProduct (empRidgeRepresenterWeight R a b lam n ω)
            (fun r ↦ empMean n (fun i ω' ↦ R i ω' * a i ω' r *
              fderiv ℝ (fun β' ↦ ψ i ω' β' j) (βTilde j) (Pi.single k 1)) ω) := by rfl

@[simp, grind =]
theorem empEstimatingFnJacobian_apply {Ω ι : Type*} {p : ℕ} [Fintype ι] [DecidableEq ι]
    (R : ℕ → Ω → ℝ) (a b : ℕ → Ω → ι → ℝ) (ψ : ℕ → Ω → (Fin p → ℝ) → (Fin p → ℝ))
    (lam : ℝ) (n : ℕ) (ω : Ω) (βTilde : Fin p → (Fin p → ℝ)) (j k : Fin p) :
    empEstimatingFnJacobian R a b ψ lam n ω βTilde j k =
      empMean n
        (fun i ω' ↦ R i ω' * fderiv ℝ (fun β' ↦ ψ i ω' β' j) (βTilde j) (Pi.single k 1)) ω +
        dotProduct (empRidgeRepresenterWeight R a b lam n ω)
          (fun r ↦ empMean n (fun i ω' ↦ R i ω' * a i ω' r *
            fderiv ℝ (fun β' ↦ ψ i ω' β' j) (βTilde j) (Pi.single k 1)) ω) := by rfl

private lemma fderiv_coord_apply_eq {p : ℕ} {f : (Fin p → ℝ) → (Fin p → ℝ)}
    {N : Set (Fin p → ℝ)} (hf : ContDiffOn ℝ 1 f N) {β : Fin p → ℝ} (hβ : β ∈ interior N)
    (j k : Fin p) :
    fderiv ℝ (fun β' ↦ f β' j) β (Pi.single k 1) = fderiv ℝ f β (Pi.single k 1) j := by
  have hda := (hf.contDiffAt (mem_interior_iff_mem_nhds.mp hβ)).differentiableAt one_ne_zero
  let proj : (Fin p → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j
  rw [show (fun β' ↦ f β' j) = proj ∘ f from rfl,
    (proj.hasFDerivAt.comp β hda.hasFDerivAt).fderiv]
  rfl

private lemma norm_fderiv_coord_single_le {p : ℕ} {f : (Fin p → ℝ) → (Fin p → ℝ)}
    {N : Set (Fin p → ℝ)} (hf : ContDiffOn ℝ 1 f N) {β : Fin p → ℝ} (hβ : β ∈ interior N)
    (j k : Fin p) :
    |fderiv ℝ (fun β' ↦ f β' j) β (Pi.single k 1)| ≤ ‖fderiv ℝ f β‖ := by
  rw [fderiv_coord_apply_eq hf hβ j k]
  calc |fderiv ℝ f β (Pi.single k 1) j|
      ≤ ‖fderiv ℝ f β (Pi.single k 1)‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (fderiv ℝ f β (Pi.single k 1)) j
    _ ≤ ‖fderiv ℝ f β‖ * ‖(Pi.single k (1 : ℝ) : Fin p → ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ f β‖ := by simp [Pi.norm_single]

private lemma continuousOn_fderiv_coord_single {p : ℕ} {f : (Fin p → ℝ) → (Fin p → ℝ)}
    {N : Set (Fin p → ℝ)} (hf : ContDiffOn ℝ 1 f N) (j k : Fin p) :
    ContinuousOn (fun β ↦ fderiv ℝ (fun β' ↦ f β' j) β (Pi.single k 1)) (interior N) := by
  have hcont := (hf.mono interior_subset).continuousOn_fderiv_of_isOpen isOpen_interior le_rfl
  exact ((continuous_apply j).comp_continuousOn ((ContinuousLinearMap.apply ℝ (Fin p → ℝ)
    (Pi.single k 1)).continuous.comp_continuousOn hcont)).congr
    fun β hβ ↦ fderiv_coord_apply_eq hf hβ j k

private lemma tendsto_finiteDiff_fderiv {p : ℕ} {f : (Fin p → ℝ) → ℝ}
    {N : Set (Fin p → ℝ)} (hf : DifferentiableOn ℝ f N) {β : Fin p → ℝ} (hβ : β ∈ interior N)
    (e : Fin p → ℝ) (M₀ : ℕ) :
    Tendsto (fun m : ℕ ↦ ((M₀ + m + 1 : ℕ) : ℝ) *
        (f (β + (((M₀ + m + 1 : ℕ) : ℝ)⁻¹) • e) - f β))
      atTop (𝓝 (fderiv ℝ f β e)) := by
  have hda := hf.differentiableAt (mem_interior_iff_mem_nhds.mp hβ)
  have hγ : HasDerivAt (fun t : ℝ ↦ β + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add β
  have hda' : HasFDerivAt f (fderiv ℝ f β) (β + (0 : ℝ) • e) := by simpa using hda.hasFDerivAt
  have hinv : Tendsto (fun m : ℕ ↦ ((M₀ + m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
        ((Filter.tendsto_add_atTop_nat (M₀ + 1)).congr fun _ ↦ by omega)))
      (Eventually.of_forall fun _ ↦ inv_pos.mpr (by positivity))
  refine ((hda'.comp_hasDerivAt 0 hγ).tendsto_slope_zero_right.comp hinv).congr fun m ↦ ?_
  simp [smul_eq_mul, inv_inv]

private lemma stronglyMeasurable_fderiv_coord_of_stronglyMeasurable {Ω : Type*} {p : ℕ}
    {m₀ : MeasurableSpace Ω} {ψ : Ω → (Fin p → ℝ) → (Fin p → ℝ)} {N : Set (Fin p → ℝ)}
    (hcont : ∀ ω, ContDiffOn ℝ 1 (fun β ↦ ψ ω β) N)
    (hmeas : ∀ β ∈ N, ∀ j, StronglyMeasurable[m₀] (fun ω ↦ ψ ω β j))
    {β : Fin p → ℝ} (hβ : β ∈ interior N) (j k : Fin p) :
    StronglyMeasurable[m₀] (fun ω ↦ fderiv ℝ (fun β' ↦ ψ ω β' j) β (Pi.single k 1)) := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior β hβ
  let e : Fin p → ℝ := Pi.single k 1
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (δ⁻¹ * ‖e‖)
  have hin (m : ℕ) : β + (((M₀ + m + 1 : ℕ) : ℝ)⁻¹) • e ∈ N := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have hgt : δ⁻¹ * ‖e‖ < ((M₀ + m + 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le hM₀ (by exact_mod_cast (by omega : M₀ ≤ M₀ + m + 1))
    calc ((M₀ + m + 1 : ℕ) : ℝ)⁻¹ * ‖e‖
        = δ * ((M₀ + m + 1 : ℕ) : ℝ)⁻¹ * (δ⁻¹ * ‖e‖) := by field_simp [hδ_pos.ne']
      _ < δ * ((M₀ + m + 1 : ℕ) : ℝ)⁻¹ * ((M₀ + m + 1 : ℕ) : ℝ) :=
        mul_lt_mul_of_pos_left hgt (by positivity)
      _ = δ := by field_simp
  refine stronglyMeasurable_of_tendsto (m := m₀) atTop
    (fun m ↦ ((hmeas _ (hin m) j).sub (hmeas β (interior_subset hβ) j)).const_mul _)
    (tendsto_pi_nhds.mpr fun ω ↦ tendsto_finiteDiff_fderiv
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).contDiff.comp_contDiffOn
        (hcont ω)).differentiableOn one_ne_zero) hβ e M₀)

private lemma memLp_comp_pi_ze {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {f : Ω → ι → ℝ} {p : ℝ≥0∞} (hf : MemLp f p P) (i : ι) : MemLp (fun ω ↦ f ω i) p P :=
  hf.mono ((measurable_pi_apply i).comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
    (ae_of_all P fun ω ↦ norm_le_pi_norm (f ω) i)

private lemma memLp_two_mul_four_ze {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) : MemLp (fun ω ↦ f ω * g ω) 2 P :=
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
    norm_num⟩
  hf.mul hg

private lemma memLp_mul_bin_ze {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞}
    {B f : Ω → ℝ} (hB_aem : AEMeasurable B P) (hB_bin : ∀ᵐ ω ∂P, B ω = 0 ∨ B ω = 1)
    (hf : MemLp f p P) : MemLp (fun ω ↦ B ω * f ω) p P :=
  hf.mono (hB_aem.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (hB_bin.mono fun ω hω ↦ by rcases hω with h | h <;> simp [h])

private lemma memLp_two_of_coord_memLp_ze {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {f : Ω → ι → ℝ} (hcomp : ∀ j : ι, MemLp (fun ω ↦ f ω j) 2 P) :
    MemLp f 2 P :=
  (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toContinuousLinearMap.comp_memLp' (MemLp.of_eval_piLp hcomp)

private lemma memLp_two_bin_mul_four_prod_ze {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁]
    [Fintype ι₂] {P : Measure Ω} {R : Ω → ℝ} {f : Ω → ι₁ → ℝ} {g : Ω → ι₂ → ℝ}
    (hR_ae : AEMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hf : MemLp f 4 P) (hg : MemLp g 4 P) :
    MemLp (fun ω (p : ι₁ × ι₂) ↦ R ω * f ω p.1 * g ω p.2) 2 P :=
  memLp_two_of_coord_memLp_ze fun p ↦ (memLp_mul_bin_ze hR_ae hR_bin
    (memLp_two_mul_four_ze (memLp_comp_pi_ze hf p.1) (memLp_comp_pi_ze hg p.2))).ae_eq
    (Eventually.of_forall fun _ ↦ by simp [mul_assoc])

private lemma spectralNorm_empMatrix_le_toLp_ze {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {P : Measure Ω} (X : ℕ → Ω → (ι₁ × ι₂) → ℝ)
    (hX_int : Integrable (X 0) P) (n : ℕ) (ω : Ω) :
    Matrix.spectralNorm (Matrix.of (fun r s ↦ empMean n (fun i ω' ↦ X i ω' (r, s)) ω) -
        Matrix.of (fun r s ↦ ∫ ω', X 0 ω' (r, s) ∂P)) ≤
      ‖WithLp.toLp 2 (empMean n X ω - ∫ ω', X 0 ω' ∂P)‖ := by
  let D : Matrix ι₁ ι₂ ℝ := Matrix.of (fun r s ↦ empMean n (fun i ω' ↦ X i ω' (r, s)) ω) -
    Matrix.of (fun r s ↦ ∫ ω', X 0 ω' (r, s) ∂P)
  refine (Matrix.spectralNorm_le_frobenius_norm D).trans_eq ?_
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have hμ := ((ContinuousLinearMap.proj (R := ℝ) (r, s)).integral_comp_comm hX_int).symm
  rw [ContinuousLinearMap.proj_apply] at hμ
  have hDrs : D r s = (empMean n X ω - ∫ ω', X 0 ω' ∂P) (r, s) := by
    simp only [D, Matrix.sub_apply, Matrix.of_apply, Pi.sub_apply, hμ, empMean_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply]; rfl
  rw [Real.rpow_two, hDrs, WithLp.ofLp_toLp]

/-- **Complete-data Jacobian identity** (Appendix C.9): under `DerivativeRepresenterInSieve`,
`ShadowExclusion`, `0 < π₀` a.s., `NonSingularDesign`, `(Y, X)`-measurability, and $L^4$ bounds,
`E[R ∂_k ψ(β₀)_j] + q₀ ⬝ᵥ E[R a ∂_k ψ(β₀)_j] = completeDataJacobian P ψ β₀ j k`. -/
theorem integral_completeDataJacobian_eq {Ω 𝓨 𝓧 𝓩 ι : Type*} {p : ℕ} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace 𝓨] [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → 𝓨} {X : Ω → 𝓧} {Z : Ω → 𝓩} {R : Ω → ℝ} {a b : Ω → ι → ℝ}
    {ψ : Ω → (Fin p → ℝ) → (Fin p → ℝ)} {β₀ : Fin p → ℝ}
    (hYX : Measurable (fun ω ↦ (Y ω, X ω))) (hZ : Measurable Z) (hR : Measurable R)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hExcl : ShadowExclusion P Y X Z R hYX)
    (hπ_pos : ∀ᵐ ω ∂P,
      0 < P[R | MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance] ω)
    (ha_meas : ∀ i, StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance]
      (fun ω ↦ a ω i))
    (hb_meas : ∀ i, StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance ⊔
      MeasurableSpace.comap Z inferInstance] (fun ω ↦ b ω i))
    (ha_mem : MemLp a 4 P) (hb_mem : MemLp b 4 P)
    (hM : NonSingularDesign (designMatrix P R a b))
    (hdrep : DerivativeRepresenterInSieve P R Y X b ψ β₀)
    (hdiff : EstimatingFnDifferentiable P ψ β₀)
    (hψ_diff_meas : ∀ j k,
      StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance]
        (fun ω ↦ fderiv ℝ (fun β' ↦ ψ ω β' j) β₀ (Pi.single k 1)))
    (j k : Fin p) :
    ∫ ω, R ω * fderiv ℝ (fun β' ↦ ψ ω β' j) β₀ (Pi.single k 1) ∂P +
      dotProduct (representerWeight P R a b)
        (fun r ↦ ∫ ω, R ω * a ω r * fderiv ℝ (fun β' ↦ ψ ω β' j) β₀ (Pi.single k 1) ∂P) =
      completeDataJacobian P ψ β₀ j k := by
  obtain ⟨N_rep, hN_rep, hdrep_on⟩ := hdrep
  obtain ⟨N_diff, D, hN_diff, hcont, hD_mem, hD_bd, _⟩ := hdiff
  have hβ_diff := mem_interior_iff_mem_nhds.mpr hN_diff
  obtain ⟨C, hC_int, hC_rep⟩ := hdrep_on β₀ (mem_of_mem_nhds hN_rep) k
  have h1R_bin : ∀ᵐ ω ∂P, 1 - R ω = 0 ∨ 1 - R ω = 1 :=
    hR_bin.mono fun _ hω ↦ by rcases hω with h | h <;> simp [h]
  have hdψ_mem (j' : Fin p) :
      MemLp (fun ω ↦ fderiv ℝ (fun β' ↦ ψ ω β' j') β₀ (Pi.single k 1)) 4 P :=
    hD_mem.mono ((hψ_diff_meas j' k).mono hYX.comap_le).aestronglyMeasurable <|
      Eventually.of_forall fun ω ↦ by
        have hbd := hD_bd ω β₀ (mem_of_mem_nhds hN_diff)
        rw [Real.norm_eq_abs, Real.norm_of_nonneg ((norm_nonneg _).trans hbd)]
        exact (norm_fderiv_coord_single_le (hcont ω) hβ_diff j' k).trans hbd
  let ψ' : Ω → PUnit.{1} → Fin p → ℝ :=
    fun ω _ j' ↦ fderiv ℝ (fun β' ↦ ψ ω β' j') β₀ (Pi.single k 1)
  have hab_int (i s : ι) : Integrable (fun ω ↦ R ω * a ω i * b ω s) P :=
    ((memLp_mul_bin_ze hR.aemeasurable hR_bin (memLp_two_mul_four_ze (memLp_comp_pi_ze ha_mem i)
      (memLp_comp_pi_ze hb_mem s))).integrable one_le_two).congr
        (Eventually.of_forall fun _ ↦ by ring)
  have hCb4 (j' : Fin p) : MemLp (fun ω ↦ (Cᵀ *ᵥ b ω) j') 4 P :=
    (memLp_finsetSum Finset.univ fun i _ ↦ (memLp_comp_pi_ze hb_mem i).const_mul (C i j')).ae_eq
      (Eventually.of_forall fun _ ↦ by simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply])
  have hRaC_int (i : ι) (j' : Fin p) : Integrable (fun ω ↦ R ω * a ω i * (Cᵀ *ᵥ b ω) j') P :=
    ((memLp_mul_bin_ze hR.aemeasurable hR_bin (memLp_two_mul_four_ze (memLp_comp_pi_ze ha_mem i)
      (hCb4 j'))).integrable one_le_two).congr (Eventually.of_forall fun _ ↦ by ring)
  have hC_eq : C = representerCoeff P R a b ψ' PUnit.unit :=
    representerCoeff_eq_of_repEq hR hYX hR_bin ha_meas hab_int hC_int hRaC_int
      (ψ := ψ') (β₀ := PUnit.unit) hC_rep hM
  have h1Rb_int (i : ι) : Integrable (fun ω ↦ (1 - R ω) * b ω i) P :=
    (memLp_mul_bin_ze (aemeasurable_const.sub hR.aemeasurable) h1R_bin
      ((memLp_comp_pi_ze hb_mem i).mono_exponent (by norm_num))).integrable one_le_two
  have hterm : dotProduct (representerWeight P R a b)
        (fun r ↦ ∫ ω, R ω * a ω r * fderiv ℝ (fun β' ↦ ψ ω β' j) β₀ (Pi.single k 1) ∂P) =
      ∫ ω, (1 - R ω) * (Cᵀ *ᵥ b ω) j ∂P := by
    have hdot : dotProduct (representerWeight P R a b)
          (fun r ↦ ∫ ω, R ω * a ω r * fderiv ℝ (fun β' ↦ ψ ω β' j) β₀ (Pi.single k 1) ∂P) =
        (Cᵀ *ᵥ missingSieveMean P R b) j := by
      have hC_mat : (Cᵀ *ᵥ missingSieveMean P R b) j = dotProduct (missingSieveMean P R b)
          (fun i ↦ ((designMatrix P R a b)⁻¹ * rhsMatrix P R a ψ' PUnit.unit) i j) := by
        rw [hC_eq, representerCoeff_def, Matrix.mulVec, dotProduct]
        simp only [Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hC_mat, representerWeight_def]
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.mul_apply,
        rhsMatrix_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by dsimp [ψ']; ring
    rw [hdot]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, missingSieveMean_apply]
    have hsum_int : ∑ i : ι, C i j * ∫ ω, (1 - R ω) * b ω i ∂P =
        ∫ ω, ∑ i : ι, C i j * ((1 - R ω) * b ω i) ∂P := by
      simp_rw [← integral_const_mul]
      exact (integral_finsetSum Finset.univ fun i _ ↦ (h1Rb_int i).const_mul (C i j)).symm
    rw [hsum_int]
    refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hδ_meas : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (Y ω, X ω)) inferInstance ⊔
      MeasurableSpace.comap Z inferInstance] (fun ω ↦ (Cᵀ *ᵥ b ω) j) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hb_meas i).const_mul _
  have hid := (integral_representer_eq_of_shadowExclusion hYX hZ hR hR_bin hExcl hπ_pos
    (hψ_diff_meas j k) hδ_meas ((hdψ_mem j).mono_exponent (by norm_num) |>.integrable one_le_two)
    (hC_int j) (hC_rep j)).2
  have hRψ_int := (memLp_mul_bin_ze hR.aemeasurable hR_bin
    ((hdψ_mem j).mono_exponent (by norm_num))).integrable one_le_two
  have h1Rδ_int : Integrable (fun ω ↦ (1 - R ω) * (Cᵀ *ᵥ b ω) j) P :=
    (memLp_mul_bin_ze (aemeasurable_const.sub hR.aemeasurable) h1R_bin
      ((hCb4 j).mono_exponent (by norm_num))).integrable one_le_two
  rw [hterm, ← integral_add hRψ_int h1Rδ_int]
  simpa [completeDataJacobian_apply, ψ'] using hid

private lemma sum_empRidgeWeight_mul_eq {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ℕ → Ω → ℝ) (a b : ℕ → Ω → ι → ℝ) (lam : ℝ) (n : ℕ) (ω : Ω) (f : ℕ → Ω → ℝ) :
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (R i ω + ∑ s : ι, empRidgeRepresenterWeight R a b lam n ω s * (R i ω * a i ω s)) *
          f i ω =
      empMean n (fun i ω' ↦ R i ω' * f i ω') ω +
        ∑ s : ι, empRidgeRepresenterWeight R a b lam n ω s *
          empMean n (fun i ω' ↦ R i ω' * a i ω' s * f i ω') ω := by
  simp only [empMean_apply, smul_eq_mul]
  have hswap : ∑ s : ι, empRidgeRepresenterWeight R a b lam n ω s *
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, R i ω * a i ω s * f i ω) =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∑ s : ι,
        empRidgeRepresenterWeight R a b lam n ω s * (R i ω * a i ω s) * f i ω := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hswap, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ ?_)
  rw [add_mul, Finset.sum_mul]

private lemma hasFDerivAt_empEstimatingFn {Ω ι : Type*} {p : ℕ} [Fintype ι] [DecidableEq ι]
    {R : ℕ → Ω → ℝ} {a b : ℕ → Ω → ι → ℝ} {ψ : ℕ → Ω → (Fin p → ℝ) → (Fin p → ℝ)}
    {N : Set (Fin p → ℝ)} (hcont : ∀ i ω, ContDiffOn ℝ 1 (fun β ↦ ψ i ω β) N)
    (lam : ℝ) (n : ℕ) (ω : Ω) {β : Fin p → ℝ} (hβ : β ∈ interior N) (j : Fin p) :
    HasFDerivAt (fun β' ↦ empEstimatingFn R a b ψ lam β' n ω j)
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        (R i ω + ∑ s : ι, empRidgeRepresenterWeight R a b lam n ω s * (R i ω * a i ω s)) •
          fderiv ℝ (fun β' ↦ ψ i ω β' j) β) β := by
  have hψ_fderiv (i : ℕ) : HasFDerivAt (fun β' ↦ ψ i ω β' j)
      (fderiv ℝ (fun β' ↦ ψ i ω β' j) β) β :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).differentiableAt.comp β
      (((hcont i ω).contDiffAt (mem_interior_iff_mem_nhds.mp hβ)).differentiableAt
        one_ne_zero)).hasFDerivAt
  have heq : (fun β' ↦ empEstimatingFn R a b ψ lam β' n ω j) = fun β' ↦ (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, (R i ω + ∑ s : ι,
        empRidgeRepresenterWeight R a b lam n ω s * (R i ω * a i ω s)) * ψ i ω β' j := by
    ext β'; rw [empEstimatingFn_apply, empEstimatingFn_second_term_eq_mulVec]
    simp_rw [Matrix.mulVec, Matrix.transpose_apply, dotProduct, empRhsMatrix_apply,
      mul_comm _ (empRidgeRepresenterWeight R a b lam n ω _)]
    exact (sum_empRidgeWeight_mul_eq R a b lam n ω (fun i ω' ↦ ψ i ω' β' j)).symm
  rw [heq]
  simpa only [smul_eq_mul, Finset.smul_sum] using
    ((HasFDerivAt.fun_sum fun i _ ↦ (hψ_fderiv i).const_mul _).const_mul (n : ℝ)⁻¹)

/-- **Componentwise mean-value linearization** (Appendix C.9): for `β ∈ closedBall β₀ r ⊆
interior N`, there exist coordinate-wise intermediate points `βTilde : Fin p → (Fin p → ℝ)` in
`closedBall β₀ r` satisfying `Ĝ_λ(β) - Ĝ_λ(β₀) = Ĥ_λ(βTilde) *ᵥ (β - β₀)`. -/
theorem empEstimatingFn_sub_eq_empEstimatingFnJacobian_mulVec {Ω ι : Type*} {p : ℕ} [Fintype ι]
    [DecidableEq ι] {R : ℕ → Ω → ℝ} {a b : ℕ → Ω → ι → ℝ}
    {ψ : ℕ → Ω → (Fin p → ℝ) → (Fin p → ℝ)} {N : Set (Fin p → ℝ)}
    (hcont : ∀ i ω, ContDiffOn ℝ 1 (fun β ↦ ψ i ω β) N)
    {β₀ β : Fin p → ℝ} {r : ℝ} (hball : Metric.closedBall β₀ r ⊆ interior N)
    (hβ : β ∈ Metric.closedBall β₀ r) (lam : ℝ) (n : ℕ) (ω : Ω) :
    ∃ βTilde : Fin p → (Fin p → ℝ), (∀ j, βTilde j ∈ Metric.closedBall β₀ r) ∧
      empEstimatingFn R a b ψ lam β n ω - empEstimatingFn R a b ψ lam β₀ n ω =
        empEstimatingFnJacobian R a b ψ lam n ω βTilde *ᵥ (β - β₀) := by
  let γ : ℝ → (Fin p → ℝ) := fun t ↦ β₀ + t • (β - β₀)
  have hγ_mem (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : γ t ∈ Metric.closedBall β₀ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, show γ t - β₀ = t • (β - β₀) by dsimp [γ]; abel,
      norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul ht.2 (by rwa [Metric.mem_closedBall, dist_eq_norm] at hβ)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul r)
  have hγ_deriv (t : ℝ) : HasDerivAt γ (β - β₀) t := by
    simpa [γ] using ((hasDerivAt_id t).smul_const (β - β₀)).const_add β₀
  have hcoord (j : Fin p) : ∃ x ∈ Metric.closedBall β₀ r,
      empEstimatingFn R a b ψ lam β n ω j - empEstimatingFn R a b ψ lam β₀ n ω j =
        ∑ k : Fin p, empEstimatingFnJacobian R a b ψ lam n ω (fun _ ↦ x) j k * (β k - β₀ k) := by
    let φ : ℝ → ℝ := fun t ↦ empEstimatingFn R a b ψ lam (γ t) n ω j
    let L (x : Fin p → ℝ) : (Fin p → ℝ) →L[ℝ] ℝ :=
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        (R i ω + ∑ s : ι, empRidgeRepresenterWeight R a b lam n ω s * (R i ω * a i ω s)) •
          fderiv ℝ (fun β' ↦ ψ i ω β' j) x
    have hφ_deriv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt φ (L (γ t) (β - β₀)) t :=
      (hasFDerivAt_empEstimatingFn hcont lam n ω (hball (hγ_mem t ht)) j).comp_hasDerivAt t
        (hγ_deriv t)
    obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun t ↦ L (γ t) (β - β₀))
      zero_lt_one (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
      fun t ht ↦ hφ_deriv t (Set.Ioo_subset_Icc_self ht)
    refine ⟨γ t, hγ_mem t (Set.Ioo_subset_Icc_self ht), ?_⟩
    rw [show φ 1 = empEstimatingFn R a b ψ lam β n ω j by simp [φ, γ],
      show φ 0 = empEstimatingFn R a b ψ lam β₀ n ω j by simp [φ, γ], sub_zero, div_one] at hslope
    rw [← hslope]
    have hdecomp : β - β₀ = ∑ k : Fin p, (β k - β₀ k) • (Pi.single k (1 : ℝ) : Fin p → ℝ) := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp]; simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm (β k - β₀ k)]; congr 1
    simp only [L, empEstimatingFnJacobian_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_eq_mul, dotProduct]
    exact sum_empRidgeWeight_mul_eq R a b lam n ω
      (fun i ω' ↦ fderiv ℝ (fun β' ↦ ψ i ω' β' j) (γ t) (Pi.single k 1))
  choose βTilde hβTilde_mem hβTilde_eq using hcoord
  refine ⟨βTilde, hβTilde_mem, ?_⟩
  ext j; rw [Pi.sub_apply, hβTilde_eq j, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [empEstimatingFnJacobian_apply]

end Jacobians

/-! ### 2. Uniform Law of Large Numbers on Compact Balls -/

section UniformLLN

private lemma tendsto_measureReal_empMean_abs_sub_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (h_indep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (h_ident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX_mem : MemLp (X 0) 2 P)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ P.real {ω | δ ≤ |empMean n X ω - ∫ ω', X 0 ω' ∂P|}) atTop (𝓝 0) := by
  let g : ℝ → Fin 1 → ℝ := fun x _ ↦ x
  have hg : Measurable g := measurable_pi_iff.mpr fun _ ↦ measurable_id
  let Y : ℕ → Ω → Fin 1 → ℝ := fun i ↦ g ∘ X i
  have hY_mem : MemLp (Y 0) 2 P := hX_mem.mono
    (hg.comp_aemeasurable hX_mem.aemeasurable).aestronglyMeasurable
    (ae_of_all P fun _ ↦ (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ ↦ le_rfl)
  have ht := (tendsto_measureReal_norm_empMean_sub_gt
    (fun _ _ hne ↦ (h_indep hne).comp hg hg) (fun i ↦ (h_ident i).comp hg) hY_mem).2
    (δ / 2) (by positivity)
  rw [show (fun i ↦ g ∘ X i) = Y from rfl] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦
      measureReal_mono fun ω hω ↦ ?_)
  have hμ : (∫ ω', Y 0 ω' ∂P) 0 = ∫ ω', X 0 ω' ∂P := by
    simpa [Y, g] using ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).integral_comp_comm
      (hY_mem.integrable one_le_two)).symm
  have hnorm : ‖WithLp.toLp 2 (empMean n Y ω - ∫ ω', Y 0 ω' ∂P)‖ =
      |empMean n X ω - ∫ ω', X 0 ω' ∂P| := by
    rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    dsimp only
    rw [Pi.sub_apply, hμ]
    simp [Y, g, empMean_apply]
  rw [Set.mem_ofPred, hnorm]; linarith [Set.mem_ofPred.mp hω]

/-- **Uniform law of large numbers on compact balls** (Appendix C.9): for i.i.d. observations
`O : ℕ → Ω → Ξ` and `g : Ξ → (Fin p → ℝ) → ℝ` continuous in `β` on `K = closedBall β₀ r`,
measurable in `ξ` at each `β ∈ K`, and dominated by `Env` with `MemLp (Env ∘ O 0) 2 P`,
`sup_{β ∈ K} |empMean n (g · β) - E[g · β]| → 0` in probability. -/
theorem tendsto_measureReal_uniform_empMean_closedBall {Ω Ξ : Type*} {p : ℕ} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P] {O : ℕ → Ω → Ξ}
    (hO_meas : ∀ i, Measurable (O i))
    (hO_indep : Pairwise fun i j ↦ IndepFun (O i) (O j) P)
    (hO_ident : ∀ i, IdentDistrib (O i) (O 0) P P)
    {β₀ : Fin p → ℝ} {r : ℝ} (hr : 0 < r) {g : Ξ → (Fin p → ℝ) → ℝ} {Env : Ξ → ℝ}
    (hg_cont : ∀ ξ, ContinuousOn (g ξ) (Metric.closedBall β₀ r))
    (hg_meas : ∀ β ∈ Metric.closedBall β₀ r, Measurable (fun ξ ↦ g ξ β))
    (hEnv_mem : MemLp (Env ∘ O 0) 2 P)
    (hg_dom : ∀ ξ, ∀ β ∈ Metric.closedBall β₀ r, |g ξ β| ≤ Env ξ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ∃ β ∈ Metric.closedBall β₀ r,
        ε ≤ |empMean n (fun i ω' ↦ g (O i ω') β) ω - ∫ ω', g (O 0 ω') β ∂P|})
      atTop (𝓝 0) := by
  let K := Metric.closedBall β₀ r
  have hK_cpct : IsCompact K := isCompact_closedBall β₀ r
  have hβ₀_mem : β₀ ∈ K := Metric.mem_closedBall_self hr.le
  obtain ⟨S₀, hS₀_cnt, hS₀_dense⟩ := TopologicalSpace.exists_countable_dense K
  have : Countable S₀ := hS₀_cnt.to_subtype
  let val : S₀ → Fin p → ℝ := fun q ↦ q.1.1
  have hval_mem (q : S₀) : val q ∈ K := q.1.2
  have hEnv_nn (ξ : Ξ) : 0 ≤ Env ξ := (abs_nonneg _).trans (hg_dom ξ β₀ hβ₀_mem)
  let osc : ℕ → Ξ → ℝ≥0∞ := fun m ξ ↦ ⨆ (q₁ : S₀) (q₂ : S₀),
    if dist (val q₁) (val q₂) < ((m : ℝ) + 1)⁻¹ then
      ENNReal.ofReal |g ξ (val q₁) - g ξ (val q₂)| else 0
  let oscReal : ℕ → Ξ → ℝ := fun m ξ ↦ (osc m ξ).toReal
  have hosc_meas (m : ℕ) : Measurable (osc m) :=
    Measurable.iSup fun q₁ ↦ Measurable.iSup fun q₂ ↦ by
      by_cases h : dist (val q₁) (val q₂) < ((m : ℝ) + 1)⁻¹
      · simp only [h, ↓reduceIte]
        exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
          ((hg_meas _ (hval_mem q₁)).sub (hg_meas _ (hval_mem q₂))))
      · simp only [h, ↓reduceIte]; exact measurable_const
  have hoscReal_meas (m : ℕ) : Measurable (oscReal m) :=
    ENNReal.measurable_toReal.comp (hosc_meas m)
  have hosc_le (m : ℕ) (ξ : Ξ) : osc m ξ ≤ ENNReal.ofReal (2 * Env ξ) :=
    iSup_le fun q₁ ↦ iSup_le fun q₂ ↦ by
      split_ifs
      · exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans
          (by linarith [hg_dom ξ _ (hval_mem q₁), hg_dom ξ _ (hval_mem q₂)]))
      · exact zero_le
  have hoscReal_le (m : ℕ) (ξ : Ξ) : oscReal m ξ ≤ 2 * Env ξ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hosc_le m ξ)).trans_eq
      (ENNReal.toReal_ofReal (by linarith [hEnv_nn ξ]))
  have hoscReal_tendsto (ξ : Ξ) : Tendsto (fun m ↦ oscReal m ξ) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (hK_cpct.uniformContinuousOn_of_continuous (hg_cont ξ)) (η / 2) (by positivity)
    obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hδ_pos
    refine eventually_atTop.mpr ⟨M₀, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    have hm_lt : ((m : ℝ) + 1)⁻¹ < δ := by
      have hM_le : (M₀ : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm
      exact (inv_anti₀ (by positivity) hM_le).trans_lt (by simpa [one_div] using hM₀)
    have hle_of : osc m ξ ≤ ENNReal.ofReal (η / 2) := iSup_le fun q₁ ↦ iSup_le fun q₂ ↦ by
      split_ifs with hd
      · exact ENNReal.ofReal_le_ofReal
          (le_of_lt (hδ (val q₁) (hval_mem q₁) (val q₂) (hval_mem q₂) (hd.trans hm_lt)))
      · exact zero_le
    exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_of).trans_eq
      (ENNReal.toReal_ofReal (by positivity))).trans_lt (by linarith)
  have hint_tendsto : Tendsto (fun m ↦ ∫ ω, oscReal m (O 0 ω) ∂P) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun ω ↦ 2 * Env (O 0 ω))
      (fun m ↦ ((hoscReal_meas m).comp (hO_meas 0)).aestronglyMeasurable)
      ((hEnv_mem.integrable one_le_two).const_mul 2)
      (fun m ↦ ae_of_all P fun ω ↦ by
        change ‖oscReal m (O 0 ω)‖ ≤ 2 * Env (O 0 ω)
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hoscReal_le m _)
      (ae_of_all P fun ω ↦ hoscReal_tendsto (O 0 ω))
  obtain ⟨m, hm_int⟩ := (hint_tendsto.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))).exists
  let δ_cov : ℝ := (2 * ((m : ℝ) + 1))⁻¹
  have hδ_cov : 0 < δ_cov := by positivity
  obtain ⟨F, hF⟩ := hK_cpct.elim_finite_subcover (fun q : S₀ ↦ Metric.ball (val q) δ_cov)
    (fun _ ↦ Metric.isOpen_ball) fun β hβ ↦ by
      obtain ⟨q, hqS, hdist⟩ := Metric.mem_closure_iff.mp (hS₀_dense ⟨β, hβ⟩) δ_cov hδ_cov
      exact Set.mem_iUnion.mpr ⟨⟨q, hqS⟩,
        Metric.mem_ball.mpr (by simpa [Subtype.dist_eq] using hdist)⟩
  have hosc_pt (ξ : Ξ) (β : Fin p → ℝ) (hβ : β ∈ K) (q : S₀) (hdist : dist β (val q) < δ_cov) :
      |g ξ β - g ξ (val q)| ≤ oscReal m ξ := by
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hS₀_dense ⟨β, hβ⟩)
    have hu_val := (continuous_subtype_val.tendsto ⟨β, hβ⟩).comp hu_lim
    refine le_of_tendsto
      (((continuous_abs.comp (continuous_id.sub continuous_const)).tendsto _).comp
        ((hg_cont ξ β hβ).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          hu_val (Eventually.of_forall fun k ↦ (u k).2)))) ?_
    refine ((tendsto_iff_dist_tendsto_zero.mp hu_val).eventually (gt_mem_nhds hδ_cov)).mono
      fun k hk ↦ ?_
    have hlt : dist (val ⟨u k, hu_mem k⟩) (val q) < ((m : ℝ) + 1)⁻¹ :=
      (dist_triangle _ β _).trans_lt
        ((add_lt_add hk hdist).trans_eq (by dsimp [δ_cov]; field_simp; ring))
    have hmem := le_iSup₂ (f := fun (q₁ q₂ : S₀) ↦ if dist (val q₁) (val q₂) < ((m : ℝ) + 1)⁻¹ then
      ENNReal.ofReal |g ξ (val q₁) - g ξ (val q₂)| else 0) ⟨u k, hu_mem k⟩ q
    simp only [hlt, ↓reduceIte] at hmem
    exact (ENNReal.ofReal_le_iff_le_toReal
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hosc_le m ξ))).mp hmem
  have hg_mem_q (q : S₀) : MemLp (fun ω ↦ g (O 0 ω) (val q)) 2 P :=
    hEnv_mem.mono ((hg_meas _ (hval_mem q)).comp (hO_meas 0)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        dsimp only [Function.comp_apply]
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (hEnv_nn _)]; exact hg_dom _ _ (hval_mem q))
  have hosc_mem : MemLp (fun ω ↦ oscReal m (O 0 ω)) 2 P :=
    (hEnv_mem.const_mul 2).mono ((hoscReal_meas m).comp (hO_meas 0)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        dsimp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg,
          Real.norm_of_nonneg (by linarith [hEnv_nn (O 0 ω)])]; exact hoscReal_le m _)
  have h_osc_lim := tendsto_measureReal_empMean_abs_sub_gt
    (fun _ _ hne ↦ (hO_indep hne).comp (hoscReal_meas m) (hoscReal_meas m))
    (fun i ↦ (hO_ident i).comp (hoscReal_meas m)) hosc_mem (by positivity : 0 < ε / 4)
  have h_q_lim (q : S₀) (_ : q ∈ F) := tendsto_measureReal_empMean_abs_sub_gt
    (fun _ _ hne ↦ (hO_indep hne).comp (hg_meas _ (hval_mem q)) (hg_meas _ (hval_mem q)))
    (fun i ↦ (hO_ident i).comp (hg_meas _ (hval_mem q))) (hg_mem_q q) (by positivity : 0 < ε / 4)
  have h_union_lim : Tendsto (fun n ↦
      P.real {ω | ε / 4 ≤ |empMean n (fun i ω' ↦ oscReal m (O i ω')) ω -
          ∫ ω', oscReal m (O 0 ω') ∂P|} +
        ∑ q ∈ F, P.real {ω | ε / 4 ≤ |empMean n (fun i ω' ↦ g (O i ω') (val q)) ω -
          ∫ ω', g (O 0 ω') (val q) ∂P|}) atTop (𝓝 0) := by
    simpa using h_osc_lim.add (tendsto_finsetSum F h_q_lim)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_union_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
  have hsub : {ω | ∃ β ∈ K, ε ≤ |empMean n (fun i ω' ↦ g (O i ω') β) ω - ∫ ω', g (O 0 ω') β ∂P|} ⊆
      {ω | ε / 4 ≤ |empMean n (fun i ω' ↦ oscReal m (O i ω')) ω -
          ∫ ω', oscReal m (O 0 ω') ∂P|} ∪
        ⋃ q ∈ F, {ω | ε / 4 ≤ |empMean n (fun i ω' ↦ g (O i ω') (val q)) ω -
          ∫ ω', g (O 0 ω') (val q) ∂P|} := by
    intro ω hω; by_contra hnot
    have hosc_lt : |empMean n (fun i ω' ↦ oscReal m (O i ω')) ω -
        ∫ ω', oscReal m (O 0 ω') ∂P| < ε / 4 := not_le.mp fun h ↦ hnot (Or.inl h)
    have hq_lt (q : S₀) (hq : q ∈ F) : |empMean n (fun i ω' ↦ g (O i ω') (val q)) ω -
        ∫ ω', g (O 0 ω') (val q) ∂P| < ε / 4 :=
      not_le.mp fun h ↦ hnot (Or.inr (Set.mem_iUnion₂.mpr ⟨q, hq, h⟩))
    obtain ⟨β, hβ, hβ_ge⟩ := Set.mem_ofPred.mp hω
    obtain ⟨q, hqF, hq_ball⟩ := Set.mem_iUnion₂.mp (hF hβ)
    have h_emp_diff : |empMean n (fun i ω' ↦ g (O i ω') β) ω -
          empMean n (fun i ω' ↦ g (O i ω') (val q)) ω| ≤
        empMean n (fun i ω' ↦ oscReal m (O i ω')) ω := by
      have hn_inv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
      simp only [empMean_apply, smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg hn_inv]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ hosc_pt (O i ω) β hβ q hq_ball)) hn_inv
    have h_pop_diff : |∫ ω', g (O 0 ω') (val q) ∂P - ∫ ω', g (O 0 ω') β ∂P| ≤
        ∫ ω', oscReal m (O 0 ω') ∂P := by
      have hgβ_int : Integrable (fun ω' ↦ g (O 0 ω') β) P :=
        (hEnv_mem.integrable one_le_two).mono'
          ((hg_meas β hβ).comp (hO_meas 0)).aestronglyMeasurable
          (ae_of_all P fun _ ↦ by rw [Function.comp_apply, Real.norm_eq_abs]; exact hg_dom _ β hβ)
      rw [← integral_sub ((hg_mem_q q).integrable one_le_two) hgβ_int]
      refine (norm_integral_le_integral_norm _).trans (integral_mono
        (((hg_mem_q q).integrable one_le_two).sub hgβ_int).norm
        (hosc_mem.integrable one_le_two) fun _ ↦ ?_)
      rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_comm]; exact hosc_pt _ β hβ q hq_ball
    have htri := abs_sub_le (empMean n (fun i ω' ↦ g (O i ω') β) ω)
      (empMean n (fun i ω' ↦ g (O i ω') (val q)) ω) (∫ ω', g (O 0 ω') β ∂P)
    have htri2 := abs_sub_le (empMean n (fun i ω' ↦ g (O i ω') (val q)) ω)
      (∫ ω', g (O 0 ω') (val q) ∂P) (∫ ω', g (O 0 ω') β ∂P)
    linarith [hq_lt q hqF, (abs_lt.mp hosc_lt).2]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_biUnion_finset_le F _)))

end UniformLLN

/-! ### 3. Z-Estimator Linearization and Asymptotic Normality (Theorem 5.2) -/

section ZEstimatorCLT

private lemma exists_fderiv_envelope_closedBall {Ω Ξ : Type*} {p : ℕ} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} {O₀ : Ω → Ξ} (hO₀ : Measurable O₀)
    {ψ₀ : Ξ → (Fin p → ℝ) → (Fin p → ℝ)} {β₀ : Fin p → ℝ} {N₀ N₁ : Set (Fin p → ℝ)}
    {D₁ : Ω → ℝ} (hN₀ : N₀ ∈ 𝓝 β₀) (hN₁ : N₁ ∈ 𝓝 β₀)
    (hψ₀_cont : ∀ ξ, ContDiffOn ℝ 1 (ψ₀ ξ) N₀)
    (hψ₀_meas : ∀ β ∈ N₀, ∀ j, Measurable (fun ξ ↦ ψ₀ ξ β j))
    (hω_cont : ∀ ω, ContDiffOn ℝ 1 (fun β ↦ ψ₀ (O₀ ω) β) N₁)
    (hD₁_mem : MemLp D₁ 4 P)
    (hD₁_bd : ∀ ω, ∀ β ∈ N₁, ‖fderiv ℝ (fun β' ↦ ψ₀ (O₀ ω) β') β‖ ≤ D₁ ω) :
    ∃ r₀ > 0, Metric.closedBall β₀ r₀ ⊆ interior (N₀ ∩ N₁) ∧
      ∀ j k : Fin p, ∃ D_jk : Ξ → ℝ,
        Measurable D_jk ∧ (∀ ξ, 0 ≤ D_jk ξ) ∧ MemLp (D_jk ∘ O₀) 4 P ∧
        ∀ ξ, ∀ β ∈ Metric.closedBall β₀ r₀,
          |fderiv ℝ (fun β' ↦ ψ₀ ξ β' j) β (Pi.single k 1)| ≤ D_jk ξ := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ :=
    Metric.mem_nhds_iff.mp (interior_mem_nhds.mpr (Filter.inter_mem hN₀ hN₁))
  let r₀ : ℝ := δ₀ / 2
  have hcb_sub : Metric.closedBall β₀ r₀ ⊆ interior (N₀ ∩ N₁) := fun β hβ ↦
    hδ₀_ball (lt_of_le_of_lt (Metric.mem_closedBall.mp hβ) (half_lt_self hδ₀_pos))
  let K₀ := Metric.closedBall β₀ r₀
  have hK₀_int₀ : K₀ ⊆ interior N₀ := hcb_sub.trans (interior_mono inter_subset_left)
  have hK₀_int₁ : K₀ ⊆ interior N₁ := hcb_sub.trans (interior_mono inter_subset_right)
  obtain ⟨S₀, hS₀_cnt, hS₀_dense⟩ := TopologicalSpace.exists_countable_dense K₀
  have : Countable S₀ := hS₀_cnt.to_subtype
  refine ⟨r₀, half_pos hδ₀_pos, hcb_sub, fun j k ↦ ?_⟩
  let D_enn : Ξ → ℝ≥0∞ := fun ξ ↦
    ⨆ q : S₀, ENNReal.ofReal |fderiv ℝ (fun β' ↦ ψ₀ ξ β' j) q.1.1 (Pi.single k 1)|
  let D_jk : Ξ → ℝ := fun ξ ↦ (D_enn ξ).toReal
  have hD_meas : Measurable D_jk := by
    refine ENNReal.measurable_toReal.comp
      (Measurable.iSup fun q ↦ ENNReal.measurable_ofReal.comp ?_)
    have hsm := stronglyMeasurable_fderiv_coord_of_stronglyMeasurable hψ₀_cont
      (fun β' hβ' j' ↦ (hψ₀_meas β' hβ' j').stronglyMeasurable) (hK₀_int₀ q.1.2) j k
    exact continuous_abs.measurable.comp hsm.measurable
  have hD_enn_ne_top : ∀ ξ, D_enn ξ ≠ ⊤ := fun ξ ↦ by
    obtain ⟨C, hC⟩ := (isCompact_closedBall β₀ r₀).exists_bound_of_continuousOn
      ((continuousOn_fderiv_coord_single (hψ₀_cont ξ) j k).mono hK₀_int₀)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (iSup_le fun q ↦ ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hC q.1.1 q.1.2))
  have hD_bd : ∀ ξ, ∀ β ∈ K₀, |fderiv ℝ (fun β' ↦ ψ₀ ξ β' j) β (Pi.single k 1)| ≤ D_jk ξ :=
    fun ξ β hβ ↦ by
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hS₀_dense ⟨β, hβ⟩)
    have hlim_abs : Tendsto (fun m ↦ |fderiv ℝ (fun β'' ↦ ψ₀ ξ β'' j) (u m).1 (Pi.single k 1)|)
        atTop (𝓝 |fderiv ℝ (fun β'' ↦ ψ₀ ξ β'' j) β (Pi.single k 1)|) :=
      (continuous_abs.continuousAt.comp_continuousWithinAt
        ((continuousOn_fderiv_coord_single (hψ₀_cont ξ) j k).mono hK₀_int₀ β hβ)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_subtype_val.tendsto ⟨β, hβ⟩).comp hu_lim)
          (Eventually.of_forall fun m ↦ (u m).2))
    exact le_of_tendsto hlim_abs (Eventually.of_forall fun m ↦
      (ENNReal.ofReal_le_iff_le_toReal (hD_enn_ne_top ξ)).mp
        (le_iSup (fun q : S₀ ↦
          ENNReal.ofReal |fderiv ℝ (fun β'' ↦ ψ₀ ξ β'' j) q.1.1 (Pi.single k 1)|)
          ⟨u m, hu_mem m⟩))
  have hD_mem : MemLp (D_jk ∘ O₀) 4 P := by
    refine hD₁_mem.mono (hD_meas.comp hO₀).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hD₁_nn : 0 ≤ D₁ ω := (norm_nonneg _).trans (hD₁_bd ω β₀ (mem_of_mem_nhds hN₁))
    have hle : D_enn (O₀ ω) ≤ ENNReal.ofReal (D₁ ω) := iSup_le fun q ↦ ENNReal.ofReal_le_ofReal
      ((norm_fderiv_coord_single_le (hω_cont ω) (hK₀_int₁ q.1.2) j k).trans
        (hD₁_bd ω q.1.1 (interior_subset (hK₀_int₁ q.1.2))))
    dsimp only [Function.comp_apply]
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg hD₁_nn]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hD₁_nn)
  exact ⟨D_jk, hD_meas, fun _ ↦ ENNReal.toReal_nonneg, hD_mem, hD_bd⟩

private lemma continuousAt_integral_closedBall {Ω Ξ : Type*} {p : ℕ} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} [IsFiniteMeasure P] {O₀ : Ω → Ξ} (hO₀ : Measurable O₀)
    {ψ₀ : Ξ → (Fin p → ℝ) → (Fin p → ℝ)} {β₀ : Fin p → ℝ} {N₀ : Set (Fin p → ℝ)}
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : Metric.closedBall β₀ r₀ ⊆ interior N₀)
    (hψ₀_cont : ∀ ξ, ContDiffOn ℝ 1 (ψ₀ ξ) N₀)
    (hψ₀_meas : ∀ β ∈ N₀, ∀ j, Measurable (fun ξ ↦ ψ₀ ξ β j))
    {W : Ω → ℝ} (hW_mem : MemLp W 4 P) {j k : Fin p} {D_jk : Ξ → ℝ}
    (hD_mem : MemLp (D_jk ∘ O₀) 4 P)
    (hD_bd : ∀ ξ, ∀ β ∈ Metric.closedBall β₀ r₀,
      |fderiv ℝ (fun β' ↦ ψ₀ ξ β' j) β (Pi.single k 1)| ≤ D_jk ξ) :
    ContinuousAt
      (fun β ↦ ∫ ω, W ω * fderiv ℝ (fun β' ↦ ψ₀ (O₀ ω) β' j) β (Pi.single k 1) ∂P) β₀ := by
  have hbound_int : Integrable (fun ω ↦ |W ω| * D_jk (O₀ ω)) P :=
    (memLp_two_mul_four_ze hW_mem.norm hD_mem).integrable one_le_two
  have hball_nhds : Metric.ball β₀ r₀ ∈ 𝓝 β₀ := Metric.ball_mem_nhds β₀ hr₀
  refine MeasureTheory.continuousAt_of_dominated ?_ ?_ hbound_int ?_
  · refine Filter.eventually_of_mem hball_nhds fun β hβ ↦ ?_
    have hsm := stronglyMeasurable_fderiv_coord_of_stronglyMeasurable hψ₀_cont
      (fun β' hβ' j' ↦ (hψ₀_meas β' hβ' j').stronglyMeasurable)
      (hball (Metric.ball_subset_closedBall hβ)) j k
    exact hW_mem.aestronglyMeasurable.mul (hsm.aestronglyMeasurable.comp_measurable hO₀)
  · refine Filter.eventually_of_mem hball_nhds fun β hβ ↦ Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hD_bd (O₀ ω) β (Metric.ball_subset_closedBall hβ))
      (abs_nonneg _)
  · refine Eventually.of_forall fun ω ↦ continuousAt_const.mul
      ((continuousOn_fderiv_coord_single (hψ₀_cont (O₀ ω)) j k).continuousAt
        (isOpen_interior.mem_nhds (hball (Metric.mem_closedBall_self hr₀.le))))

private lemma tendsto_measureReal_empRidgeRepresenterWeight_sub {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {R : ℕ → Ω → ℝ} {a b : ℕ → Ω → ι → ℝ}
    (h_indep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (R i ω, a i ω, b i ω)) (fun ω ↦ (R j ω, a j ω, b j ω)) P)
    (h_ident : ∀ i, IdentDistrib (fun ω ↦ (R i ω, a i ω, b i ω))
      (fun ω ↦ (R 0 ω, a 0 ω, b 0 ω)) P P)
    (hR_bin : ∀ᵐ ω ∂P, R 0 ω = 0 ∨ R 0 ω = 1)
    (ha_mem : MemLp (a 0) 4 P) (hb_mem : MemLp (b 0) 4 P)
    (hM : NonSingularDesign (designMatrix P (R 0) (a 0) (b 0)))
    {lam : ℕ → ℝ} (hlam_nn : ∀ n, 0 ≤ lam n) (hlam_zero : Tendsto lam atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ P.real {ω | δ ≤ ‖WithLp.toLp 2
        (empRidgeRepresenterWeight R a b (lam n) n ω -
          representerWeight P (R 0) (a 0) (b 0))‖})
      atTop (𝓝 0) := by
  set M := designMatrix P (R 0) (a 0) (b 0)
  set v := missingSieveMean P (R 0) (b 0)
  set q := representerWeight P (R 0) (a 0) (b 0)
  set s := M.singularValue (Fintype.card ι - 1)
  have hs_eq : s = (Matrix.spectralNorm M⁻¹)⁻¹ := singularValue_min_eq_inv_spectralNorm_inv hM
  have hs_nn : 0 ≤ s / 4 := div_nonneg (Matrix.singularValue_nonneg M _) (by norm_num)
  have hs_pos : 0 < s := (neumann_remainder_bound (M := M) (ΔM := 0) (0 : Matrix ι ι ℝ) 0 hM
    le_rfl (div_nonneg (Matrix.singularValue_nonneg M _) (by norm_num))
    (by simpa [Matrix.spectralNorm_zero] using hs_nn)).1
  have hMinv_spec : Matrix.spectralNorm M⁻¹ = s⁻¹ := by rw [hs_eq, inv_inv]
  have hone_spec : Matrix.spectralNorm (1 : Matrix ι ι ℝ) ≤ 1 :=
    (Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ by
      rw [one_mul, show (1 : Matrix ι ι ℝ).toEuclideanLin x = x from by ext i; simp]
  let ε_v : ℝ := δ * s / 4
  have hε_v_pos : 0 < ε_v := by positivity
  let v_bd : ℝ := ‖WithLp.toLp 2 v‖ + ε_v
  have hv_bd_pos : 0 < v_bd := by positivity
  let ε_M : ℝ := min (s / 4) (δ * s ^ 2 / (32 * v_bd))
  have hε_M_pos : 0 < ε_M := lt_min (by positivity) (by positivity)
  have hR_ae : AEMeasurable (R 0) P := measurable_fst.comp_aemeasurable (h_ident 0).aemeasurable_snd
  let φM : ℝ × (ι → ℝ) × (ι → ℝ) → (ι × ι) → ℝ := fun t p ↦ t.1 * t.2.1 p.1 * t.2.2 p.2
  let φv : ℝ × (ι → ℝ) × (ι → ℝ) → ι → ℝ := fun t j ↦ (1 - t.1) * t.2.2 j
  have hφM : Measurable φM := Measurable.of_eval fun _ ↦ by dsimp only [φM]; fun_prop
  have hφv : Measurable φv := Measurable.of_eval fun _ ↦ by dsimp only [φv]; fun_prop
  let XM : ℕ → Ω → (ι × ι) → ℝ := fun i ω ↦ φM (R i ω, a i ω, b i ω)
  let Xv : ℕ → Ω → ι → ℝ := fun i ω ↦ φv (R i ω, a i ω, b i ω)
  have hXM_mem : MemLp (XM 0) 2 P := memLp_two_bin_mul_four_prod_ze hR_ae hR_bin ha_mem hb_mem
  have hXv_mem : MemLp (Xv 0) 2 P := memLp_two_of_coord_memLp_ze fun j ↦
    memLp_mul_bin_ze (aemeasurable_const.sub hR_ae)
      (hR_bin.mono fun ω hω ↦ by rcases hω with h | h <;> simp [h])
      ((memLp_comp_pi_ze hb_mem j).mono_exponent (by norm_num))
  have hM_int : M = Matrix.of (fun r s ↦ ∫ ω', XM 0 ω' (r, s) ∂P) := by
    ext r s; simp [M, designMatrix_apply, XM, φM]
  have hv_int : v = ∫ ω', Xv 0 ω' ∂P := by
    ext j
    have h := ((ContinuousLinearMap.proj (R := ℝ) j).integral_comp_comm
      (hXv_mem.integrable one_le_two)).symm
    simpa [v, missingSieveMean_apply, Xv, φv, ContinuousLinearMap.proj_apply] using h.symm
  have htM := (tendsto_measureReal_norm_empMean_sub_gt (X := XM)
    (fun _ _ hne ↦ (h_indep hne).comp hφM hφM) (fun i ↦ (h_ident i).comp hφM) hXM_mem).2
    ε_M hε_M_pos
  have htv := (tendsto_measureReal_norm_empMean_sub_gt (X := Xv)
    (fun _ _ hne ↦ (h_indep hne).comp hφv hφv) (fun i ↦ (h_ident i).comp hφv) hXv_mem).2
    ε_v hε_v_pos
  have hB1_lim : Tendsto (fun n ↦ P.real {ω | ε_M < Matrix.spectralNorm
      (empDesignMatrix R a b n ω - M)}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htM
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦
        measureReal_mono fun ω hω ↦ lt_of_lt_of_le (Set.mem_ofPred.mp hω) (by
          simpa only [hM_int, empDesignMatrix_def, XM, φM] using
            spectralNorm_empMatrix_le_toLp_ze XM (hXM_mem.integrable one_le_two) n ω))
  have hB2_lim : Tendsto (fun n ↦ P.real {ω | ε_v < ‖WithLp.toLp 2
      (empMissingSieveMean R b n ω - v)‖}) atTop (𝓝 0) := by
    refine htv.congr fun n ↦ ?_; congr 2; ext ω
    have hXv_emp : empMean n Xv ω = empMissingSieveMean R b n ω := by
      ext j; simp [empMean_apply, empMissingSieveMean_apply, Finset.sum_apply, Xv, φv]
    rw [hXv_emp, ← hv_int]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hB1_lim.add hB2_lim) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hlam_zero.eventually (Iic_mem_nhds hε_M_pos)] with n hn_lam
  have hsub : {ω | δ ≤ ‖WithLp.toLp 2 (empRidgeRepresenterWeight R a b (lam n) n ω - q)‖} ⊆
      {ω | ε_M < Matrix.spectralNorm (empDesignMatrix R a b n ω - M)} ∪
      {ω | ε_v < ‖WithLp.toLp 2 (empMissingSieveMean R b n ω - v)‖} := by
    intro ω hω; by_contra hnot
    have hΔM_le : Matrix.spectralNorm (empDesignMatrix R a b n ω - M) ≤ ε_M :=
      not_lt.mp fun h ↦ hnot (Or.inl h)
    have hΔv_le : ‖WithLp.toLp 2 (empMissingSieveMean R b n ω - v)‖ ≤ ε_v :=
      not_lt.mp fun h ↦ hnot (Or.inr h)
    have hlam_s2 : lam n ≤ s / 2 := hn_lam.trans (min_le_left _ _ |>.trans (by linarith))
    obtain ⟨_, _, _, hhatA_unit, hhatA_inv, _⟩ := neumann_remainder_bound
      (M := M) (ΔM := empDesignMatrix R a b n ω - M) (0 : Matrix ι ι ℝ) 0 hM
      (hlam_nn n) hlam_s2 (hΔM_le.trans (min_le_left _ _))
    let E := (empDesignMatrix R a b n ω - M) + lam n • (1 : Matrix ι ι ℝ)
    let hatA := M + E
    have hhatA_eq : hatA = M + lam n • (1 : Matrix ι ι ℝ) + (empDesignMatrix R a b n ω - M) := by
      dsimp [hatA, E]; abel
    have hhatA_emp : hatA = empDesignMatrix R a b n ω + lam n • (1 : Matrix ι ι ℝ) := by
      dsimp [hatA, E]; abel
    rw [← hhatA_eq] at hhatA_unit hhatA_inv
    have hE_le : Matrix.spectralNorm E ≤ 2 * ε_M := (Matrix.spectralNorm_add_le _ _).trans <| by
      have hlam_s : Matrix.spectralNorm (lam n • (1 : Matrix ι ι ℝ)) ≤ ε_M := by
        rw [Matrix.spectralNorm_smul, abs_of_nonneg (hlam_nn n)]
        exact (mul_le_of_le_one_right (hlam_nn n) hone_spec).trans hn_lam
      linarith
    have hinv_diff : hatA⁻¹ - M⁻¹ = hatA⁻¹ * (-E) * M⁻¹ := by
      have hh := Matrix.nonsing_inv_mul hatA (hatA.isUnit_iff_isUnit_det.mp hhatA_unit)
      have hm := Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM)
      calc hatA⁻¹ - M⁻¹ = hatA⁻¹ * (M * M⁻¹) - (hatA⁻¹ * hatA) * M⁻¹ := by
            rw [hm, hh, Matrix.mul_one, Matrix.one_mul]
        _ = hatA⁻¹ * (M - hatA) * M⁻¹ := by
            simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
        _ = hatA⁻¹ * (-E) * M⁻¹ := by congr 2; dsimp [hatA]; abel
    have hinv_spec : Matrix.spectralNorm (hatA⁻¹ - M⁻¹) ≤ 8 * s⁻¹ ^ 2 * ε_M := by
      rw [hinv_diff]
      have h_negE : Matrix.spectralNorm (-E) ≤ 2 * ε_M := by
        rw [Matrix.spectralNorm_neg]; exact hE_le
      have h1 := (Matrix.spectralNorm_mul_le (hatA⁻¹ * (-E)) M⁻¹).trans
        (mul_le_mul_of_nonneg_right ((Matrix.spectralNorm_mul_le hatA⁻¹ (-E)).trans
          (mul_le_mul hhatA_inv h_negE (Matrix.spectralNorm_nonneg _) (by positivity)))
          (Matrix.spectralNorm_nonneg _))
      rw [hMinv_spec] at h1; exact h1.trans_eq (by ring)
    have hv_hat_le : ‖WithLp.toLp 2 (empMissingSieveMean R b n ω)‖ ≤ v_bd := by
      have h1 := norm_add_le (WithLp.toLp 2 v) (WithLp.toLp 2 (empMissingSieveMean R b n ω - v))
      simp only [← WithLp.toLp_add, add_sub_cancel] at h1; linarith
    have hdecomp : empRidgeRepresenterWeight R a b (lam n) n ω - q =
        (hatA⁻¹ᵀ - M⁻¹ᵀ) *ᵥ empMissingSieveMean R b n ω +
          M⁻¹ᵀ *ᵥ (empMissingSieveMean R b n ω - v) := by
      rw [empRidgeRepresenterWeight_def]; dsimp only; rw [← hhatA_emp]
      dsimp [q]; rw [representerWeight_def, Matrix.sub_mulVec, Matrix.mulVec_sub]; abel
    have ht1 : ‖WithLp.toLp 2 ((hatA⁻¹ᵀ - M⁻¹ᵀ) *ᵥ empMissingSieveMean R b n ω)‖ ≤ δ / 4 := by
      have h1 := Matrix.norm_toEuclideanLin_le_spectralNorm (hatA⁻¹ - M⁻¹)ᵀ
        (WithLp.toLp 2 (empMissingSieveMean R b n ω))
      rw [Matrix.spectralNorm_transpose, ← Matrix.transpose_sub] at *
      have h2 : 8 * s⁻¹ ^ 2 * ε_M * v_bd ≤ δ / 4 := by
        calc 8 * s⁻¹ ^ 2 * ε_M * v_bd
            ≤ 8 * s⁻¹ ^ 2 * (δ * s ^ 2 / (32 * v_bd)) * v_bd := by gcongr; exact min_le_right _ _
          _ = δ / 4 := by field_simp [hs_pos.ne', hv_bd_pos.ne']; ring
      exact h1.trans ((mul_le_mul hinv_spec hv_hat_le (norm_nonneg _) (by positivity)).trans h2)
    have ht2 : ‖WithLp.toLp 2 (M⁻¹ᵀ *ᵥ (empMissingSieveMean R b n ω - v))‖ ≤ δ / 4 := by
      have h1 := Matrix.norm_toEuclideanLin_le_spectralNorm M⁻¹ᵀ
        (WithLp.toLp 2 (empMissingSieveMean R b n ω - v))
      rw [Matrix.spectralNorm_transpose, hMinv_spec] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hΔv_le (by positivity)).trans_eq
        (by dsimp [ε_v]; field_simp [hs_pos.ne']))
    have hnorm_tot : ‖WithLp.toLp 2 (empRidgeRepresenterWeight R a b (lam n) n ω - q)‖ ≤ δ / 2 := by
      rw [hdecomp, WithLp.toLp_add]; exact (norm_add_le _ _).trans (by linarith)
    linarith [Set.mem_ofPred.mp hω]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

private lemma exists_eventually_measureReal_norm_ge_lt {Ω Ω' : Type*} {p : ℕ} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {U : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {Z : Ω' → EuclideanSpace ℝ (Fin p)}
    (hU : TendstoInDistribution U atTop Z (fun _ ↦ P) P') {η : ℝ} (hη : 0 < η) :
    ∃ M_U > 0, ∀ᶠ n : ℕ in atTop, P.real {ω | M_U ≤ ‖U n ω‖} < η := by
  have hZ_aem : AEMeasurable Z P' := hU.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Z) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hZ_aem MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  let g : ℕ → C(EuclideanSpace ℝ (Fin p), ℝ) := fun m ↦
    ⟨fun x ↦ max 0 (min 1 (‖x‖ - (m : ℝ))),
      continuous_const.max (continuous_const.min (continuous_norm.sub continuous_const))⟩
  have hg_bd : ∀ m x, 0 ≤ g m x ∧ g m x ≤ 1 := fun m x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let f : ℕ → BoundedContinuousFunction (EuclideanSpace ℝ (Fin p)) ℝ := fun m ↦
    BoundedContinuousFunction.mkOfBound (g m) 1 fun x y ↦ by
      rw [Real.dist_eq, abs_sub_le_iff]; constructor <;> linarith [hg_bd m x, hg_bd m y]
  have hf_eq : ∀ m x, f m x = g m x := fun _ _ ↦ rfl
  have hlim_Z : Tendsto (fun m : ℕ ↦ ∫ x, f m x ∂(P'.map Z)) atTop (𝓝 0) := by
    have h0 := tendsto_integral_of_dominated_convergence (F := fun m x ↦ f m x)
      (f := fun _ ↦ (0 : ℝ)) (bound := fun _ ↦ (1 : ℝ)) (μ := P'.map Z)
      (fun m ↦ (f m).continuous.aestronglyMeasurable) (integrable_const (1 : ℝ))
      (fun m ↦ Eventually.of_forall fun x ↦ by
        rw [hf_eq, Real.norm_of_nonneg (hg_bd m x).1]; exact (hg_bd m x).2)
      (Eventually.of_forall fun x ↦ by
        obtain ⟨M₀, hM₀⟩ := exists_nat_ge ‖x‖
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M₀, fun m hm ↦ ?_⟩)
        have hle0 : ‖x‖ - (m : ℝ) ≤ 0 := by linarith [show (M₀ : ℝ) ≤ m from by exact_mod_cast hm]
        change (0 : ℝ) = g m x
        exact (max_eq_left ((min_le_right _ _).trans hle0)).symm)
    simpa using h0
  obtain ⟨m, hm⟩ := (hlim_Z.eventually (gt_mem_nhds (by positivity : 0 < η / 2))).exists
  have hlim_U : Tendsto (fun n ↦ ∫ x, f m x ∂(P.map (U n))) atTop
      (𝓝 (∫ x, f m x ∂(P'.map Z))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hU.tendsto (f m)
  refine ⟨(m : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [hlim_U.eventually (gt_mem_nhds (by linarith : ∫ x, f m x ∂(P'.map Z) < η))]
    with n hn
  have hfm_int : Integrable (fun ω ↦ f m (U n ω)) P :=
    (integrable_const (1 : ℝ)).mono'
      ((f m).continuous.measurable.comp_aemeasurable
        (hU.forall_aemeasurable n)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [hf_eq, Real.norm_of_nonneg (hg_bd m _).1]; exact (hg_bd m _).2)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ by rw [hf_eq]; exact (hg_bd m _).1) hfm_int 1
  rw [one_mul, (integral_map (hU.forall_aemeasurable n)
    (f m).continuous.aestronglyMeasurable).symm] at hmarkov
  have hsub : {ω | (m : ℝ) + 1 ≤ ‖U n ω‖} ⊆ {ω | 1 ≤ f m (U n ω)} := fun ω hω ↦ by
    change 1 ≤ g m (U n ω)
    change 1 ≤ max (0 : ℝ) (min 1 (‖U n ω‖ - (m : ℝ)))
    rw [min_eq_left (by linarith [Set.mem_ofPred.mp hω]), max_eq_right zero_le_one]
  exact ((measureReal_mono hsub).trans hmarkov).trans_lt hn

private lemma tendsto_uniform_empMean_fderiv_weighted {Ω Ξ : Type*} {p : ℕ} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P] {O : ℕ → Ω → Ξ}
    (hO_meas : ∀ i, Measurable (O i)) (hO_indep : iIndepFun O P)
    (hO_ident : ∀ i, IdentDistrib (O i) (O 0) P P)
    {ψ₀ : Ξ → (Fin p → ℝ) → (Fin p → ℝ)} {β₀ : Fin p → ℝ} {N₀ : Set (Fin p → ℝ)}
    {r r₀ : ℝ} (hr : 0 < r) (hr_le : r ≤ r₀)
    (hr_sub : Metric.closedBall β₀ r ⊆ interior N₀)
    (hψ₀_cont : ∀ ξ, ContDiffOn ℝ 1 (ψ₀ ξ) N₀)
    (hψ₀_meas : ∀ β ∈ N₀, ∀ j, Measurable (fun ξ ↦ ψ₀ ξ β j))
    {W₀ : Ξ → ℝ} (hW₀_meas : Measurable W₀) (hW₀_mem : MemLp (W₀ ∘ O 0) 4 P)
    {j k : Fin p} {D_jk : Ξ → ℝ} (hD_mem : MemLp (D_jk ∘ O 0) 4 P)
    (hD_bd : ∀ ξ, ∀ β ∈ Metric.closedBall β₀ r₀,
      |fderiv ℝ (fun β' ↦ ψ₀ ξ β' j) β (Pi.single k 1)| ≤ D_jk ξ)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ∃ β ∈ Metric.closedBall β₀ r,
      ε ≤ |empMean n (fun i ω' ↦
          W₀ (O i ω') * fderiv ℝ (fun β' ↦ ψ₀ (O i ω') β' j) β (Pi.single k 1)) ω -
        ∫ ω', W₀ (O 0 ω') *
          fderiv ℝ (fun β' ↦ ψ₀ (O 0 ω') β' j) β (Pi.single k 1) ∂P|})
      atTop (𝓝 0) :=
  tendsto_measureReal_uniform_empMean_closedBall hO_meas (fun _ _ hne ↦ hO_indep.indepFun hne)
    hO_ident hr
    (g := fun ξ β ↦ W₀ ξ * fderiv ℝ (fun β' ↦ ψ₀ ξ β' j) β (Pi.single k 1))
    (Env := fun ξ ↦ |W₀ ξ| * D_jk ξ)
    (fun ξ ↦ continuousOn_const.mul
      ((continuousOn_fderiv_coord_single (hψ₀_cont ξ) j k).mono hr_sub))
    (fun β hβ ↦ hW₀_meas.mul (stronglyMeasurable_fderiv_coord_of_stronglyMeasurable hψ₀_cont
      (fun β' hβ' j' ↦ (hψ₀_meas β' hβ' j').stronglyMeasurable) (hr_sub hβ) j k).measurable)
    (memLp_two_mul_four_ze hW₀_mem.norm hD_mem)
    (fun ξ β hβ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        (hD_bd ξ β (Metric.closedBall_subset_closedBall hr_le hβ)) (abs_nonneg _))
    hε

private lemma spectralNorm_Hhat_sub_H_le {ι : Type*} {p : ℕ} [Fintype ι]
    (hp_pos : 0 < p) {Hhat H : Matrix (Fin p) (Fin p) ℝ} {qhat q : ι → ℝ}
    {e₁ : Fin p → Fin p → ℝ} {emp₂ μ₂₀ : ι → Fin p → Fin p → ℝ}
    {δ_H δ_m η_q M_μ₂ : ℝ} (hδ_H : 0 < δ_H) (hη_q : 0 < η_q)
    (hη_le : η_q ≤ 1) (hM_μ₂ : ∀ s j k, |μ₂₀ s j k| ≤ M_μ₂)
    (hq_lt : ‖WithLp.toLp 2 (qhat - q)‖ < η_q)
    (he₁ : ∀ j k, |e₁ j k| ≤ δ_m) (he₂ : ∀ s j k, |emp₂ s j k - μ₂₀ s j k| ≤ δ_m)
    (hdiff : ∀ j k, Hhat j k - H j k = e₁ j k + ∑ s : ι, (qhat s * emp₂ s j k - q s * μ₂₀ s j k))
    (hpart1 : (p : ℝ) * (1 + ∑ s : ι, (|q s| + 1)) * δ_m ≤ δ_H / 2)
    (hpart2 : (p : ℝ) * (Fintype.card ι : ℝ) * M_μ₂ * η_q ≤ δ_H / 2) :
    Matrix.spectralNorm (Hhat - H) ≤ δ_H := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have hqhat_s : ∀ s : ι, |qhat s - q s| < η_q := fun s ↦
    (by simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (p := 2) (WithLp.toLp 2 (qhat - q)) s :
      |qhat s - q s| ≤ ‖WithLp.toLp 2 (qhat - q)‖).trans_lt hq_lt
  have hqhat_abs : ∀ s : ι, |qhat s| ≤ |q s| + 1 := fun s ↦ by
    linarith [abs_sub_abs_le_abs_sub (qhat s) (q s), hqhat_s s, hη_le]
  have h_entry : ∀ j k : Fin p, |Hhat j k - H j k| ≤ δ_H / (p : ℝ) := fun j k ↦ by
    have hsum_bd : |∑ s : ι, (qhat s * emp₂ s j k - q s * μ₂₀ s j k)| ≤
        (∑ s : ι, (|q s| + 1)) * δ_m + η_q * ((Fintype.card ι : ℝ) * M_μ₂) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ s : ι, |qhat s * emp₂ s j k - q s * μ₂₀ s j k|
          ≤ ∑ s : ι, ((|q s| + 1) * δ_m + η_q * M_μ₂) := Finset.sum_le_sum fun s _ ↦ by
            rw [show qhat s * emp₂ s j k - q s * μ₂₀ s j k =
              qhat s * (emp₂ s j k - μ₂₀ s j k) + (qhat s - q s) * μ₂₀ s j k by ring]
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul]
            exact add_le_add (mul_le_mul (hqhat_abs s) (he₂ s j k) (abs_nonneg _) (by positivity))
              (mul_le_mul (hqhat_s s).le (hM_μ₂ s j k) (abs_nonneg _) hη_q.le)
        _ = (∑ s : ι, (|q s| + 1)) * δ_m + η_q * ((Fintype.card ι : ℝ) * M_μ₂) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul]; ring
    have hp1 : δ_m + (∑ s : ι, (|q s| + 1)) * δ_m ≤ δ_H / (2 * (p : ℝ)) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hp2 : η_q * ((Fintype.card ι : ℝ) * M_μ₂) ≤ δ_H / (2 * (p : ℝ)) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hhalf : δ_H / (2 * (p : ℝ)) + δ_H / (2 * (p : ℝ)) = δ_H / (p : ℝ) := by
      field_simp [hp_ne]; ring
    rw [hdiff j k]
    exact (abs_add_le _ _).trans (by linarith [he₁ j k, hsum_bd, hp1, hp2, hhalf])
  refine (Matrix.spectralNorm_le_frobenius_norm (Hhat - H)).trans ?_
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]
  have hsq : ∑ j : Fin p, ∑ k : Fin p, ‖(Hhat - H) j k‖ ^ 2 ≤ δ_H ^ 2 := by
    calc ∑ j : Fin p, ∑ k : Fin p, ‖(Hhat - H) j k‖ ^ 2
        ≤ ∑ _j : Fin p, ∑ _k : Fin p, (δ_H / (p : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ by
            rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h_entry j k) 2
      _ = δ_H ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow]
          field_simp [hp_ne]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hδ_H.le)

private lemma zest_linearization_norm_bound {Ω ι : Type*} {p : ℕ} [Fintype ι] [DecidableEq ι]
    (hp_pos : 0 < p) {R : ℕ → Ω → ℝ} {a b : ℕ → Ω → ι → ℝ}
    {ψ : ℕ → Ω → (Fin p → ℝ) → (Fin p → ℝ)} {N₀ : Set (Fin p → ℝ)}
    (hψ_cont : ∀ i ω, ContDiffOn ℝ 1 (fun β ↦ ψ i ω β) N₀)
    {β₀ : Fin p → ℝ} {r : ℝ} (hr_sub : Metric.closedBall β₀ r ⊆ interior N₀)
    (H : Matrix (Fin p) (Fin p) ℝ) (hH_unit : IsUnit H) (q : ι → ℝ)
    (μ₁ : Fin p → Fin p → (Fin p → ℝ) → ℝ) (μ₂ : ι → Fin p → Fin p → (Fin p → ℝ) → ℝ)
    (hH_eq : ∀ j k, H j k = μ₁ j k β₀ + dotProduct q (fun s ↦ μ₂ s j k β₀))
    {M_U ε δ_H δ_m η_q M_μ₂ : ℝ} (hδ_H : 0 < δ_H) (hη_q : 0 < η_q) (hη_le : η_q ≤ 1)
    (hH_δ : Matrix.spectralNorm H⁻¹ * δ_H ≤ 1 / 2)
    (hH_err : Matrix.spectralNorm H⁻¹ * δ_H * (2 * Matrix.spectralNorm H⁻¹ * M_U) ≤ ε / 2)
    (hpart1 : (p : ℝ) * (1 + ∑ s : ι, (|q s| + 1)) * δ_m ≤ δ_H / 2)
    (hpart2 : (p : ℝ) * (Fintype.card ι : ℝ) * M_μ₂ * η_q ≤ δ_H / 2)
    (hM_μ₂ : ∀ s j k, |μ₂ s j k β₀| ≤ M_μ₂)
    (hr₁ : ∀ j k, ∀ β ∈ Metric.closedBall β₀ r, |μ₁ j k β - μ₁ j k β₀| ≤ δ_m / 2)
    (hr₂ : ∀ s j k, ∀ β ∈ Metric.closedBall β₀ r, |μ₂ s j k β - μ₂ s j k β₀| ≤ δ_m / 2)
    {lam : ℝ} {n : ℕ} {ω : Ω} {βhat : Fin p → ℝ} (hε : 0 < ε)
    (hroot : empEstimatingFn R a b ψ lam βhat n ω = 0)
    (hU_lt : ‖√(n : ℝ) • WithLp.toLp 2 (empEstimatingFn R a b ψ lam β₀ n ω)‖ < M_U)
    (hβ_mem : βhat ∈ Metric.closedBall β₀ r)
    (hq_lt : ‖WithLp.toLp 2 (empRidgeRepresenterWeight R a b lam n ω - q)‖ < η_q)
    (hg₁_lt : ∀ j k, ∀ β ∈ Metric.closedBall β₀ r,
      |empMean n (fun i ω' ↦ R i ω' * fderiv ℝ (fun β' ↦ ψ i ω' β' j) β (Pi.single k 1)) ω -
        μ₁ j k β| < δ_m / 2)
    (hg₂_lt : ∀ s j k, ∀ β ∈ Metric.closedBall β₀ r,
      |empMean n (fun i ω' ↦
        R i ω' * a i ω' s * fderiv ℝ (fun β' ↦ ψ i ω' β' j) β (Pi.single k 1)) ω -
        μ₂ s j k β| < δ_m / 2) :
    dist (√(n : ℝ) • WithLp.toLp 2 (βhat - β₀))
      ((-H⁻¹).toEuclideanLin (√(n : ℝ) • WithLp.toLp 2 (empEstimatingFn R a b ψ lam β₀ n ω))) <
      ε := by
  let U_ω := √(n : ℝ) • WithLp.toLp 2 (empEstimatingFn R a b ψ lam β₀ n ω)
  let Y_ω := √(n : ℝ) • WithLp.toLp 2 (βhat - β₀)
  let X_ω := (-H⁻¹).toEuclideanLin U_ω
  obtain ⟨βTilde, hβTilde_mem, hmvt⟩ :=
    empEstimatingFn_sub_eq_empEstimatingFnJacobian_mulVec (R := R) (a := a) (b := b)
      hψ_cont hr_sub hβ_mem lam n ω
  let Hhat := empEstimatingFnJacobian R a b ψ lam n ω βTilde
  have hlin_y : Hhat.toEuclideanLin Y_ω = -U_ω := by
    ext j
    simp only [Y_ω, U_ω, Matrix.toLpLin_apply, PiLp.smul_apply, PiLp.neg_apply,
      WithLp.ofLp_toLp, WithLp.ofLp_smul, smul_eq_mul, Matrix.mulVec_smul, Pi.smul_apply]
    rw [← mul_neg, ← hmvt, hroot, Pi.sub_apply, Pi.zero_apply, zero_sub]
  have hHy : Y_ω = H⁻¹.toEuclideanLin ((H - Hhat).toEuclideanLin Y_ω) + X_ω := by
    have h1 : H.toEuclideanLin Y_ω = (H - Hhat).toEuclideanLin Y_ω + (-U_ω) := by
      rw [← hlin_y]; ext j; simp [Matrix.toLpLin_apply]
    have hinvH : H⁻¹.toEuclideanLin (H.toEuclideanLin Y_ω) = Y_ω := by
      ext j
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul H (H.isUnit_iff_isUnit_det.mp hH_unit)]
    have hneg : H⁻¹.toEuclideanLin (-U_ω) = X_ω := by
      ext j; simp [X_ω, Matrix.toLpLin_apply, Matrix.mulVec_neg, Matrix.neg_mulVec]
    conv_lhs => rw [← hinvH, h1, map_add, hneg]
  have hHhat_spec : Matrix.spectralNorm (Hhat - H) ≤ δ_H := by
    refine spectralNorm_Hhat_sub_H_le hp_pos hδ_H hη_q hη_le hM_μ₂ hq_lt
      (e₁ := fun j k ↦ empMean n (fun i ω' ↦
        R i ω' * fderiv ℝ (fun β' ↦ ψ i ω' β' j) (βTilde j) (Pi.single k 1)) ω - μ₁ j k β₀)
      (emp₂ := fun s j k ↦ empMean n (fun i ω' ↦
        R i ω' * a i ω' s * fderiv ℝ (fun β' ↦ ψ i ω' β' j) (βTilde j) (Pi.single k 1)) ω)
      (μ₂₀ := fun s j k ↦ μ₂ s j k β₀)
      (fun j k ↦ by
        have htri := abs_sub_le (empMean n (fun i ω' ↦
          R i ω' * fderiv ℝ (fun β' ↦ ψ i ω' β' j) (βTilde j) (Pi.single k 1)) ω)
          (μ₁ j k (βTilde j)) (μ₁ j k β₀)
        linarith [hg₁_lt j k (βTilde j) (hβTilde_mem j), hr₁ j k (βTilde j) (hβTilde_mem j)])
      (fun s j k ↦ by
        have htri := abs_sub_le (empMean n (fun i ω' ↦
          R i ω' * a i ω' s * fderiv ℝ (fun β' ↦ ψ i ω' β' j) (βTilde j) (Pi.single k 1)) ω)
          (μ₂ s j k (βTilde j)) (μ₂ s j k β₀)
        linarith [hg₂_lt s j k (βTilde j) (hβTilde_mem j), hr₂ s j k (βTilde j) (hβTilde_mem j)])
      (fun j k ↦ by
        simp only [Hhat, empEstimatingFnJacobian_apply, hH_eq j k, dotProduct,
          Finset.sum_sub_distrib]
        ring)
      hpart1 hpart2
  have hdiff_norm : ‖Y_ω - X_ω‖ ≤
      Matrix.spectralNorm H⁻¹ * Matrix.spectralNorm (Hhat - H) * ‖Y_ω‖ := by
    rw [sub_eq_of_eq_add hHy]
    have h1 := Matrix.norm_toEuclideanLin_le_spectralNorm H⁻¹ ((H - Hhat).toEuclideanLin Y_ω)
    have h2 : ‖(H - Hhat).toEuclideanLin Y_ω‖ ≤ Matrix.spectralNorm (Hhat - H) * ‖Y_ω‖ :=
      (Matrix.norm_toEuclideanLin_le_spectralNorm (H - Hhat) Y_ω).trans_eq
        (by rw [show H - Hhat = -(Hhat - H) by abel, Matrix.spectralNorm_neg])
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 (Matrix.spectralNorm_nonneg _))).trans_eq
      (by ring)
  have hy_bound : ‖Y_ω‖ ≤ 2 * Matrix.spectralNorm H⁻¹ * M_U := by
    have h1 : ‖Y_ω‖ ≤ ‖Y_ω - X_ω‖ + ‖X_ω‖ := by
      simpa [sub_add_cancel] using norm_add_le (Y_ω - X_ω) X_ω
    have hX_le : ‖X_ω‖ ≤ Matrix.spectralNorm H⁻¹ * M_U := by
      have hx1 := Matrix.norm_toEuclideanLin_le_spectralNorm (-H⁻¹) U_ω
      rw [Matrix.spectralNorm_neg] at hx1
      exact hx1.trans (mul_le_mul_of_nonneg_left hU_lt.le (Matrix.spectralNorm_nonneg _))
    have hdy : ‖Y_ω - X_ω‖ ≤ (1 / 2) * ‖Y_ω‖ := hdiff_norm.trans
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hHhat_spec
        (Matrix.spectralNorm_nonneg _)).trans hH_δ) (norm_nonneg _))
    linarith
  rw [dist_eq_norm]
  exact ((hdiff_norm.trans (mul_le_mul (mul_le_mul_of_nonneg_left hHhat_spec
    (Matrix.spectralNorm_nonneg _)) hy_bound (norm_nonneg _)
    (mul_nonneg (Matrix.spectralNorm_nonneg _) hδ_H.le))).trans
    hH_err).trans_lt (half_lt_self hε)

/-- **Asymptotic normality of the regularized representer Z-estimator** (Theorem 5.2,
eq. (18), Appendix C.9): under i.i.d. sampling, `ShadowExclusion`, `0 < π₀` a.s.,
standing regularity conditions (`NonSingularDesign`, `RepresenterInSieve`,
`DerivativeRepresenterInSieve`, `FourthMomentsFinite`, `EstimatingFnDifferentiable`,
`EstimatorConsistent`), `E[ψ(β₀)] = 0`, `0 ≤ λ_n`, `√n λ_n → 0`, and high-probability
estimating-equation roots `P{Ĝ_{λ_n}(β̂_n) ≠ 0} → 0`, the complete-data Jacobian `H` is
invertible and `√n • (β̂_n - β₀) ⇒ N(0, H⁻¹ Σ_IF H⁻¹ᵀ)`. -/
theorem tendstoInDistribution_zEstimator {Ω Ω' Ξ 𝓨 𝓧 𝓩 ι : Type*} {p : ℕ} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ξ] [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {O : ℕ → Ω → Ξ} (hO_meas : ∀ i, Measurable (O i))
    (hO_indep : iIndepFun O P) (hO_ident : ∀ i, IdentDistrib (O i) (O 0) P P)
    {Y₀ : Ξ → 𝓨} {X₀ : Ξ → 𝓧} {Z₀ : Ξ → 𝓩} {R₀ : Ξ → ℝ} {a₀ b₀ : Ξ → ι → ℝ}
    {ψ₀ : Ξ → (Fin p → ℝ) → (Fin p → ℝ)} {β₀ : Fin p → ℝ} {δ₀ : Ω → Fin p → ℝ}
    {N₀ : Set (Fin p → ℝ)}
    (hYX₀ : Measurable (fun ξ ↦ (Y₀ ξ, X₀ ξ))) (hZ₀ : Measurable Z₀) (hR₀ : Measurable R₀)
    (ha₀ : Measurable a₀) (hb₀ : Measurable b₀)
    (hN₀ : N₀ ∈ 𝓝 β₀) (hψ₀_cont : ∀ ξ, ContDiffOn ℝ 1 (ψ₀ ξ) N₀)
    (hψ₀_meas : ∀ β ∈ N₀, ∀ j, Measurable (fun ξ ↦ ψ₀ ξ β j))
    (hR_bin : ∀ᵐ ω ∂P, R₀ (O 0 ω) = 0 ∨ R₀ (O 0 ω) = 1)
    (hExcl : ShadowExclusion P (Y₀ ∘ O 0) (X₀ ∘ O 0) (Z₀ ∘ O 0) (R₀ ∘ O 0)
      (hYX₀.comp (hO_meas 0)))
    (hπ_pos : ∀ᵐ ω ∂P,
      0 < P[R₀ ∘ O 0 | MeasurableSpace.comap (fun ω ↦ (Y₀ (O 0 ω), X₀ (O 0 ω))) inferInstance] ω)
    (ha_meas : ∀ r, StronglyMeasurable[MeasurableSpace.comap
      (fun ω ↦ (Y₀ (O 0 ω), X₀ (O 0 ω))) inferInstance] (fun ω ↦ a₀ (O 0 ω) r))
    (hb_meas : ∀ r, StronglyMeasurable[MeasurableSpace.comap
      (fun ω ↦ (Y₀ (O 0 ω), X₀ (O 0 ω))) inferInstance ⊔
      MeasurableSpace.comap (Z₀ ∘ O 0) inferInstance] (fun ω ↦ b₀ (O 0 ω) r))
    (hψ_meas : ∀ j, StronglyMeasurable[MeasurableSpace.comap
      (fun ω ↦ (Y₀ (O 0 ω), X₀ (O 0 ω))) inferInstance] (fun ω ↦ ψ₀ (O 0 ω) β₀ j))
    (hψ_diff_meas : ∀ j k, StronglyMeasurable[MeasurableSpace.comap
      (fun ω ↦ (Y₀ (O 0 ω), X₀ (O 0 ω))) inferInstance]
      (fun ω ↦ fderiv ℝ (fun β' ↦ ψ₀ (O 0 ω) β' j) β₀ (Pi.single k 1)))
    (hM : NonSingularDesign (designMatrix P (R₀ ∘ O 0) (a₀ ∘ O 0) (b₀ ∘ O 0)))
    (hrep : RepresenterInSieve P (R₀ ∘ O 0) (Y₀ ∘ O 0) (X₀ ∘ O 0) (b₀ ∘ O 0)
      (fun ω ↦ ψ₀ (O 0 ω) β₀))
    (hdrep : DerivativeRepresenterInSieve P (R₀ ∘ O 0) (Y₀ ∘ O 0) (X₀ ∘ O 0) (b₀ ∘ O 0)
      (fun ω ↦ ψ₀ (O 0 ω)) β₀)
    (hmom : FourthMomentsFinite P (a₀ ∘ O 0) (b₀ ∘ O 0) (fun ω ↦ ψ₀ (O 0 ω) β₀) δ₀)
    (hdiff : EstimatingFnDifferentiable P (fun ω ↦ ψ₀ (O 0 ω)) β₀)
    (hψ_zero : ∫ ω, ψ₀ (O 0 ω) β₀ ∂P = 0)
    {βHat : ℕ → Ω → Fin p → ℝ} (hβ_meas : ∀ n, AEMeasurable (βHat n) P)
    (hcons : EstimatorConsistent P βHat β₀)
    {lam : ℕ → ℝ} (hlam_nn : ∀ n, 0 ≤ lam n)
    (hlam_sqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ) * lam n) atTop (𝓝 0))
    (hroot : Tendsto (fun n ↦ P.real {ω | empEstimatingFn (fun i ↦ R₀ ∘ O i) (fun i ↦ a₀ ∘ O i)
      (fun i ↦ b₀ ∘ O i) (fun i ω' ↦ ψ₀ (O i ω')) (lam n) (βHat n ω) n ω ≠ 0}) atTop (𝓝 0))
    {W : Ω' → EuclideanSpace ℝ (Fin p)}
    (hW : HasLaw W (multivariateGaussian 0
      ((completeDataJacobian P (fun ω ↦ ψ₀ (O 0 ω)) β₀)⁻¹ *
        TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (representerIF P (R₀ ∘ O 0) (a₀ ∘ O 0)
          (b₀ ∘ O 0) (fun ω' ↦ ψ₀ (O 0 ω')) β₀ ω)) *
        (completeDataJacobian P (fun ω ↦ ψ₀ (O 0 ω)) β₀)⁻¹ᵀ)) P') :
    IsUnit (completeDataJacobian P (fun ω ↦ ψ₀ (O 0 ω)) β₀) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • WithLp.toLp 2 (βHat n ω - β₀))
        atTop W (fun _ ↦ P) P' := by
  let R : ℕ → Ω → ℝ := fun i ↦ R₀ ∘ O i
  let a : ℕ → Ω → ι → ℝ := fun i ↦ a₀ ∘ O i
  let b : ℕ → Ω → ι → ℝ := fun i ↦ b₀ ∘ O i
  let ψ : ℕ → Ω → (Fin p → ℝ) → (Fin p → ℝ) := fun i ω' ↦ ψ₀ (O i ω')
  set H := completeDataJacobian P (ψ 0) β₀
  have hH_unit : IsUnit H := by obtain ⟨_, _, _, _, _, _, hunit⟩ := hdiff; exact hunit
  refine ⟨hH_unit, ?_⟩
  have hYX : Measurable (fun ω ↦ (Y₀ (O 0 ω), X₀ (O 0 ω))) := hYX₀.comp (hO_meas 0)
  have hZ : Measurable (Z₀ ∘ O 0) := hZ₀.comp (hO_meas 0)
  have hR : Measurable (R 0) := hR₀.comp (hO_meas 0)
  have hG0 : popEstimatingFn P (R 0) (a 0) (b 0) (ψ 0) 0 β₀ = 0 :=
    popEstimatingFn_zero_eq_zero hYX hZ hR hR_bin hExcl hπ_pos ha_meas hb_meas hψ_meas hrep hM
      hmom hψ_zero
  let coord : Ξ → ℝ × (ι → ℝ) × (ι → ℝ) × (Fin p → ℝ) := fun ξ ↦ (R₀ ξ, a₀ ξ, b₀ ξ, ψ₀ ξ β₀)
  have hcoord_meas : Measurable coord :=
    hR₀.prodMk (ha₀.prodMk (hb₀.prodMk (measurable_pi_iff.mpr (hψ₀_meas β₀ (mem_of_mem_nhds hN₀)))))
  have h_indep : iIndepFun (fun i ω ↦ (R i ω, a i ω, b i ω, ψ i ω β₀)) P :=
    hO_indep.comp (fun _ ↦ coord) (fun _ ↦ hcoord_meas)
  have h_ident : ∀ i, IdentDistrib (fun ω ↦ (R i ω, a i ω, b i ω, ψ i ω β₀))
      (fun ω ↦ (R 0 ω, a 0 ω, b 0 ω, ψ 0 ω β₀)) P P := fun i ↦
    (hO_ident i).comp hcoord_meas
  set IF_vec : Ω → EuclideanSpace ℝ (Fin p) :=
    fun ω ↦ WithLp.toLp 2 (representerIF P (R 0) (a 0) (b 0) (ψ 0) β₀ ω)
  set SigmaIF := TauCeti.covMatrix (P.map IF_vec)
  have hSigma_psd : SigmaIF.PosSemidef :=
    posSemidef_covMatrix_map (memLp_two_representerIF β₀ hR.aemeasurable hR_bin hmom)
  set U : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun n ω ↦ √(n : ℝ) • WithLp.toLp 2 (empEstimatingFn R a b ψ (lam n) β₀ n ω)
  have hU_dist : TendstoInDistribution U atTop (id : EuclideanSpace ℝ (Fin p) → _)
      (fun _ ↦ P) (multivariateGaussian 0 SigmaIF) :=
    tendstoInDistribution_sqrt_empEstimatingFn β₀ h_indep h_ident hR_bin hmom hM hG0 hlam_nn
      hlam_sqrt HasLaw.id
  set X_lin : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ω ↦ (-H⁻¹).toEuclideanLin (U n ω)
  set Y_est : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun n ω ↦ √(n : ℝ) • WithLp.toLp 2 (βHat n ω - β₀)
  have hX_dist : TendstoInDistribution X_lin atTop W (fun _ ↦ P) P' := by
    let g_lin : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
      fun x ↦ (-H⁻¹).toEuclideanLin x
    have h1 := hU_dist.continuous_comp ((-H⁻¹).toEuclideanLin.continuous_of_finiteDimensional)
    have hmap : (multivariateGaussian 0 SigmaIF).map (g_lin ∘ id) = P'.map W := by
      have hcomp : g_lin ∘ id = fun x ↦ (-H⁻¹).toEuclideanLin x + 0 := by ext x i; simp [g_lin]
      rw [hcomp, TauCeti.Probability.map_affine_multivariateGaussian 0 hSigma_psd (-H⁻¹) 0]
      simp [hW.map_eq, H, SigmaIF, IF_vec, R, a, b, ψ]
    exact ⟨h1.forall_aemeasurable, hW.aemeasurable,
      (ProbabilityMeasure.toMeasure_injective hmap :
        (⟨(multivariateGaussian 0 SigmaIF).map (g_lin ∘ id), inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin p))) = ⟨P'.map W, inferInstance⟩) ▸
        h1.tendsto⟩
  have hY_aem : ∀ n, AEMeasurable (Y_est n) P := fun n ↦
    (measurable_const_smul √(n : ℝ)).comp_aemeasurable
      ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable ((hβ_meas n).sub_const β₀))
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hX_dist hY_aem fun ε hε ↦ ?_
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨M_U, hM_U_pos, hM_U_ev⟩ := exists_eventually_measureReal_norm_ge_lt hU_dist
    (by positivity : 0 < η / 6)
  set S_H := Matrix.spectralNorm H⁻¹ + 1
  have hS : 0 < S_H := add_pos_of_nonneg_of_pos (Matrix.spectralNorm_nonneg _) zero_lt_one
  set δ_H : ℝ := min ((2 * S_H)⁻¹) (ε / (4 * S_H ^ 2 * M_U))
  have hδ_H_pos : 0 < δ_H := lt_min (by positivity) (by positivity)
  have hH_δ : Matrix.spectralNorm H⁻¹ * δ_H ≤ 1 / 2 := by
    calc Matrix.spectralNorm H⁻¹ * δ_H
        ≤ S_H * (2 * S_H)⁻¹ := mul_le_mul (by linarith [Matrix.spectralNorm_nonneg H⁻¹])
          (min_le_left _ _) hδ_H_pos.le hS.le
      _ = 1 / 2 := by field_simp [hS.ne']
  have hH_err : Matrix.spectralNorm H⁻¹ * δ_H * (2 * Matrix.spectralNorm H⁻¹ * M_U) ≤ ε / 2 := by
    have h1 : Matrix.spectralNorm H⁻¹ ≤ S_H := le_add_of_nonneg_right zero_le_one
    calc Matrix.spectralNorm H⁻¹ * δ_H * (2 * Matrix.spectralNorm H⁻¹ * M_U)
        ≤ S_H * (ε / (4 * S_H ^ 2 * M_U)) * (2 * S_H * M_U) :=
          mul_le_mul (mul_le_mul h1 (min_le_right _ _) hδ_H_pos.le hS.le)
            (by nlinarith) (mul_nonneg (mul_nonneg (by norm_num) (Matrix.spectralNorm_nonneg _))
              hM_U_pos.le) (by positivity)
      _ = ε / 2 := by field_simp [hS.ne', hM_U_pos.ne']; ring
  by_cases hp0 : p = 0
  · subst hp0; refine eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩
    have hemp : {ω | ε ≤ dist (Y_est n ω) (X_lin n ω)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω ↦ by
        have h : Y_est n ω = X_lin n ω := by ext i; exact Fin.elim0 i
        rw [Set.mem_ofPred, h, dist_self] at hω; linarith
    simpa [hemp, Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hη
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
  have : Nonempty (Fin p) := ⟨⟨0, hp_pos⟩⟩
  have ⟨N₁, D₁, hN₁, hω_cont, hD₁_mem, hD₁_bd, _⟩ := hdiff
  obtain ⟨r₀, hr₀_pos, hcb_sub, hEnv_all⟩ := exists_fderiv_envelope_closedBall (hO_meas 0)
    hN₀ hN₁ hψ₀_cont hψ₀_meas hω_cont hD₁_mem hD₁_bd
  have hcb_int₀ : Metric.closedBall β₀ r₀ ⊆ interior N₀ :=
    hcb_sub.trans (interior_mono inter_subset_left)
  set q := representerWeight P (R 0) (a 0) (b 0)
  set C_mat : ℝ := (p : ℝ) * (1 + ∑ s : ι, (|q s| + 1))
  have hC_mat_pos : 0 < C_mat := by
    have : 0 ≤ ∑ s : ι, (|q s| + 1) := Finset.sum_nonneg fun _ _ ↦ by positivity
    positivity
  set δ_m : ℝ := δ_H / (2 * C_mat)
  have hδ_m_pos : 0 < δ_m := by positivity
  have hW₁_mem : MemLp (R₀ ∘ O 0) 4 P :=
    (memLp_const (1 : ℝ)).mono hR.aemeasurable.aestronglyMeasurable
      (hR_bin.mono fun ω hω ↦ by rcases hω with h | h <;> rw [Function.comp_apply, h]; norm_num)
  have hW₂_mem : ∀ s : ι, MemLp (fun ω ↦ (R₀ ∘ O 0) ω * (a₀ ∘ O 0) ω s) 4 P := fun s ↦
    memLp_mul_bin_ze hR.aemeasurable hR_bin (memLp_comp_pi_ze hmom.1 s)
  let g₁ : Fin p → Fin p → Ξ → (Fin p → ℝ) → ℝ := fun j k ξ β ↦
    R₀ ξ * fderiv ℝ (fun β' ↦ ψ₀ ξ β' j) β (Pi.single k 1)
  let g₂ : ι → Fin p → Fin p → Ξ → (Fin p → ℝ) → ℝ := fun s j k ξ β ↦
    R₀ ξ * a₀ ξ s * fderiv ℝ (fun β' ↦ ψ₀ ξ β' j) β (Pi.single k 1)
  let μ₁ : Fin p → Fin p → (Fin p → ℝ) → ℝ := fun j k β ↦ ∫ ω', g₁ j k (O 0 ω') β ∂P
  let μ₂ : ι → Fin p → Fin p → (Fin p → ℝ) → ℝ := fun s j k β ↦ ∫ ω', g₂ s j k (O 0 ω') β ∂P
  have h_r_each : ∀ j k : Fin p, ∃ rjk > 0, rjk ≤ r₀ ∧
      (∀ β ∈ Metric.closedBall β₀ rjk, |μ₁ j k β - μ₁ j k β₀| ≤ δ_m / 2) ∧
      (∀ s : ι, ∀ β ∈ Metric.closedBall β₀ rjk, |μ₂ s j k β - μ₂ s j k β₀| ≤ δ_m / 2) := by
    intro j k; obtain ⟨D_jk, _, _, hD_mem, hD_bd⟩ := hEnv_all j k
    have hc₁ : ContinuousAt (μ₁ j k) β₀ :=
      (continuousAt_integral_closedBall (hO_meas 0) hr₀_pos hcb_int₀ hψ₀_cont hψ₀_meas
        hW₁_mem hD_mem hD_bd).congr (Eventually.of_forall fun β ↦
          integral_congr_ae (Eventually.of_forall fun ω ↦ by simp only [Function.comp_apply, g₁]))
    have hc₂ : ∀ s : ι, ContinuousAt (μ₂ s j k) β₀ := fun s ↦
      (continuousAt_integral_closedBall (hO_meas 0) hr₀_pos hcb_int₀ hψ₀_cont hψ₀_meas
        (hW₂_mem s) hD_mem hD_bd).congr (Eventually.of_forall fun β ↦
          integral_congr_ae (Eventually.of_forall fun ω ↦ by simp only [Function.comp_apply, g₂]))
    obtain ⟨δ_jk, hδ_jk_pos, hδ_jk_ball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
      (hc₁.eventually (Metric.closedBall_mem_nhds (μ₁ j k β₀) (half_pos hδ_m_pos)))
      ((Filter.biInter_finset_mem Finset.univ).mpr fun s _ ↦
        (hc₂ s).eventually (Metric.closedBall_mem_nhds (μ₂ s j k β₀) (half_pos hδ_m_pos))))
    refine ⟨min r₀ (δ_jk / 2), lt_min hr₀_pos (half_pos hδ_jk_pos), min_le_left _ _,
      fun β hβ ↦ ?_, fun s β hβ ↦ ?_⟩ <;>
      have h_in := hδ_jk_ball (lt_of_le_of_lt
        ((Metric.mem_closedBall.mp hβ).trans (min_le_right _ _)) (half_lt_self hδ_jk_pos))
    · rw [← Real.dist_eq, ← Metric.mem_closedBall]; exact h_in.1
    · rw [← Real.dist_eq, ← Metric.mem_closedBall]
      exact Set.mem_iInter₂.mp h_in.2 s (Finset.mem_univ s)
  choose rjk hrjk_pos hrjk_le hrjk_1 hrjk_2 using h_r_each
  set r : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun jk : Fin p × Fin p ↦ rjk jk.1 jk.2)
  have hr_pos : 0 < r := (Finset.lt_inf'_iff _).mpr fun jk _ ↦ hrjk_pos jk.1 jk.2
  have hr_le_rjk : ∀ j k, r ≤ rjk j k := fun j k ↦ Finset.inf'_le _ (Finset.mem_univ (j, k))
  have hr_le_r₀ : r ≤ r₀ := (hr_le_rjk ⟨0, hp_pos⟩ ⟨0, hp_pos⟩).trans (hrjk_le _ _)
  have hr_sub_int₀ : Metric.closedBall β₀ r ⊆ interior N₀ :=
    ((Metric.closedBall_subset_closedBall hr_le_r₀).trans hcb_sub).trans
      (interior_mono inter_subset_left)
  have hB_cons : Tendsto (fun n ↦ P.real {ω | βHat n ω ∉ Metric.closedBall β₀ r}) atTop (𝓝 0) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (hcons (ENNReal.ofReal r) (ENNReal.ofReal_pos.mpr hr_pos))
    simp only [ENNReal.toReal_zero, Function.comp_def] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦
        ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω hω ↦ ?_))
    have hlt : r < dist (βHat n ω) β₀ := by simpa [Metric.mem_closedBall] using hω
    simpa [edist_dist] using ENNReal.ofReal_le_ofReal hlt.le
  set M_μ₂ : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun t : ι × Fin p × Fin p ↦ |μ₂ t.1 t.2.1 t.2.2 β₀|)
  have hM_μ₂_nn : 0 ≤ M_μ₂ := (abs_nonneg _).trans (Finset.le_sup'
    (fun t : ι × Fin p × Fin p ↦ |μ₂ t.1 t.2.1 t.2.2 β₀|)
    (Finset.mem_univ (Classical.arbitrary _, ⟨0, hp_pos⟩, ⟨0, hp_pos⟩)))
  set η_q : ℝ := min 1 (δ_H / (2 * (p : ℝ) * ((Fintype.card ι : ℝ) * M_μ₂ + 1)))
  have hη_q_pos : 0 < η_q := lt_min zero_lt_one (by positivity)
  have hlam_zero : Tendsto lam atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlam_sqrt
      (Eventually.of_forall hlam_nn) (eventually_atTop.mpr ⟨1, fun n hn ↦ le_mul_of_one_le_left
        (hlam_nn n) (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn))⟩)
  let dropψ : ℝ × (ι → ℝ) × (ι → ℝ) × (Fin p → ℝ) → ℝ × (ι → ℝ) × (ι → ℝ) :=
    fun t ↦ (t.1, t.2.1, t.2.2.1)
  have hdropψ : Measurable dropψ := by dsimp [dropψ]; fun_prop
  have hB_q : Tendsto (fun n ↦ P.real {ω | η_q ≤ ‖WithLp.toLp 2
      (empRidgeRepresenterWeight R a b (lam n) n ω - q)‖}) atTop (𝓝 0) :=
    tendsto_measureReal_empRidgeRepresenterWeight_sub
      (fun _ _ hne ↦ (h_indep.indepFun hne).comp hdropψ hdropψ)
      (fun i ↦ (h_ident i).comp hdropψ) hR_bin hmom.1 hmom.2.1 hM hlam_nn hlam_zero hη_q_pos
  have hB_g₁ : ∀ j k : Fin p, Tendsto (fun n ↦ P.real {ω | ∃ β ∈ Metric.closedBall β₀ r,
      δ_m / 2 ≤ |empMean n (fun i ω' ↦ g₁ j k (O i ω') β) ω - μ₁ j k β|}) atTop (𝓝 0) := by
    intro j k; obtain ⟨_, _, _, hD_mem, hD_bd⟩ := hEnv_all j k
    exact tendsto_uniform_empMean_fderiv_weighted hO_meas hO_indep hO_ident hr_pos hr_le_r₀
      hr_sub_int₀ hψ₀_cont hψ₀_meas hR₀ hW₁_mem hD_mem hD_bd (δ_m / 2) (half_pos hδ_m_pos)
  have hB_g₂ : ∀ s : ι, ∀ j k : Fin p, Tendsto (fun n ↦ P.real {ω | ∃ β ∈ Metric.closedBall β₀ r,
      δ_m / 2 ≤ |empMean n (fun i ω' ↦ g₂ s j k (O i ω') β) ω - μ₂ s j k β|}) atTop (𝓝 0) := by
    intro s j k; obtain ⟨_, _, _, hD_mem, hD_bd⟩ := hEnv_all j k
    refine (tendsto_uniform_empMean_fderiv_weighted hO_meas hO_indep hO_ident hr_pos hr_le_r₀
      hr_sub_int₀ hψ₀_cont hψ₀_meas (hR₀.mul ((measurable_pi_apply s).comp ha₀)) (hW₂_mem s)
      hD_mem hD_bd (δ_m / 2) (half_pos hδ_m_pos)).congr fun n ↦ ?_
    congr 2
  have hB5_tend : Tendsto (fun n ↦ ∑ jk : Fin p × Fin p,
      P.real {ω | ∃ β ∈ Metric.closedBall β₀ r,
        δ_m / 2 ≤ |empMean n (fun i ω' ↦ g₁ jk.1 jk.2 (O i ω') β) ω - μ₁ jk.1 jk.2 β|})
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin p × Fin p))
      fun jk _ ↦ hB_g₁ jk.1 jk.2
  have hB5_ev := hB5_tend.eventually (gt_mem_nhds (by positivity : 0 < η / 6))
  have hB6_tend : Tendsto (fun n ↦ ∑ t : ι × Fin p × Fin p,
      P.real {ω | ∃ β ∈ Metric.closedBall β₀ r,
        δ_m / 2 ≤ |empMean n (fun i ω' ↦ g₂ t.1 t.2.1 t.2.2 (O i ω') β) ω -
          μ₂ t.1 t.2.1 t.2.2 β|})
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (ι × Fin p × Fin p))
      fun t _ ↦ hB_g₂ t.1 t.2.1 t.2.2
  have hB6_ev := hB6_tend.eventually (gt_mem_nhds (by positivity : 0 < η / 6))
  have hH_eq : ∀ j k, H j k = μ₁ j k β₀ + dotProduct q (fun s ↦ μ₂ s j k β₀) := fun j k ↦
    (integral_completeDataJacobian_eq hYX hZ hR hR_bin hExcl hπ_pos ha_meas hb_meas
      hmom.1 hmom.2.1 hM hdrep hdiff hψ_diff_meas j k).symm
  have hpart1 : (p : ℝ) * (1 + ∑ s : ι, (|q s| + 1)) * δ_m ≤ δ_H / 2 := by
    change C_mat * (δ_H / (2 * C_mat)) ≤ δ_H / 2
    rw [show C_mat * (δ_H / (2 * C_mat)) = δ_H / 2 by field_simp [hC_mat_pos.ne']]
  have hpart2 : (p : ℝ) * (Fintype.card ι : ℝ) * M_μ₂ * η_q ≤ δ_H / 2 := by
    have hd_pos : 0 < 2 * (p : ℝ) * ((Fintype.card ι : ℝ) * M_μ₂ + 1) := by positivity
    calc (p : ℝ) * (Fintype.card ι : ℝ) * M_μ₂ * η_q
        ≤ (p : ℝ) * ((Fintype.card ι : ℝ) * M_μ₂ + 1) *
            (δ_H / (2 * (p : ℝ) * ((Fintype.card ι : ℝ) * M_μ₂ + 1))) :=
          mul_le_mul (by nlinarith) (min_le_right _ _) hη_q_pos.le (by positivity)
      _ = δ_H / 2 := by field_simp [hp_pos.ne', hd_pos.ne']
  filter_upwards [hroot.eventually (gt_mem_nhds (by positivity : 0 < η / 6)), hM_U_ev,
    hB_cons.eventually (gt_mem_nhds (by positivity : 0 < η / 6)),
    hB_q.eventually (gt_mem_nhds (by positivity : 0 < η / 6)), hB5_ev, hB6_ev]
    with n hn1 hn2 hn3 hn4 hn5 hn6
  let B₁ : Set Ω := {ω | empEstimatingFn R a b ψ (lam n) (βHat n ω) n ω ≠ 0}
  let B₂ : Set Ω := {ω | M_U ≤ ‖U n ω‖}
  let B₃ : Set Ω := {ω | βHat n ω ∉ Metric.closedBall β₀ r}
  let B₄ : Set Ω := {ω | η_q ≤ ‖WithLp.toLp 2 (empRidgeRepresenterWeight R a b (lam n) n ω - q)‖}
  let B₅ : Set Ω := ⋃ jk : Fin p × Fin p, {ω | ∃ β ∈ Metric.closedBall β₀ r,
    δ_m / 2 ≤ |empMean n (fun i ω' ↦ g₁ jk.1 jk.2 (O i ω') β) ω - μ₁ jk.1 jk.2 β|}
  let B₆ : Set Ω := ⋃ t : ι × Fin p × Fin p, {ω | ∃ β ∈ Metric.closedBall β₀ r,
    δ_m / 2 ≤ |empMean n (fun i ω' ↦ g₂ t.1 t.2.1 t.2.2 (O i ω') β) ω - μ₂ t.1 t.2.1 t.2.2 β|}
  have hsub : {ω | ε ≤ dist (Y_est n ω) (X_lin n ω)} ⊆ B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆ := by
    intro ω hω; by_contra hnot
    have hdist_lt : dist (Y_est n ω) (X_lin n ω) < ε :=
      zest_linearization_norm_bound hp_pos (fun _ _ ↦ hψ₀_cont _) hr_sub_int₀ H hH_unit q μ₁ μ₂
        hH_eq hδ_H_pos hη_q_pos (min_le_left _ _) hH_δ hH_err hpart1 hpart2
        (fun s j k ↦ Finset.le_sup' (fun t : ι × Fin p × Fin p ↦ |μ₂ t.1 t.2.1 t.2.2 β₀|)
          (Finset.mem_univ (s, j, k)))
        (fun j k β hβ ↦ hrjk_1 j k β
          (Metric.closedBall_subset_closedBall (hr_le_rjk j k) hβ))
        (fun s j k β hβ ↦ hrjk_2 j k s β
          (Metric.closedBall_subset_closedBall (hr_le_rjk j k) hβ))
        hε (not_ne_iff.mp fun h ↦ hnot (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
        (not_le.mp fun h ↦ hnot (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
        (not_not.mp fun h ↦ hnot (Or.inl (Or.inl (Or.inl (Or.inr h)))))
        (not_le.mp fun h ↦ hnot (Or.inl (Or.inl (Or.inr h))))
        (fun j k β hβ ↦ by_contra fun hle ↦ hnot (Or.inl (Or.inr
          (Set.mem_iUnion.mpr ⟨(j, k), ⟨β, hβ, not_lt.mp hle⟩⟩))))
        (fun s j k β hβ ↦ by_contra fun hle ↦ hnot (Or.inr
          (Set.mem_iUnion.mpr ⟨(s, j, k), ⟨β, hβ, not_lt.mp hle⟩⟩)))
    linarith [Set.mem_ofPred.mp hω]
  have hB5_le : P.real B₅ < η / 6 := by
    have hle : P.real B₅ ≤ ∑ jk : Fin p × Fin p, P.real {ω | ∃ β ∈ Metric.closedBall β₀ r,
        δ_m / 2 ≤ |empMean n (fun i ω' ↦ g₁ jk.1 jk.2 (O i ω') β) ω - μ₁ jk.1 jk.2 β|} := by
      simpa [B₅] using measureReal_biUnion_finset_le (μ := P)
        (Finset.univ : Finset (Fin p × Fin p))
        fun jk ↦ {ω | ∃ β ∈ Metric.closedBall β₀ r,
          δ_m / 2 ≤ |empMean n (fun i ω' ↦ g₁ jk.1 jk.2 (O i ω') β) ω - μ₁ jk.1 jk.2 β|}
    exact hle.trans_lt hn5
  have hB6_le : P.real B₆ < η / 6 := by
    have hle : P.real B₆ ≤ ∑ t : ι × Fin p × Fin p, P.real {ω | ∃ β ∈ Metric.closedBall β₀ r,
        δ_m / 2 ≤ |empMean n (fun i ω' ↦ g₂ t.1 t.2.1 t.2.2 (O i ω') β) ω -
          μ₂ t.1 t.2.1 t.2.2 β|} := by
      simpa [B₆] using measureReal_biUnion_finset_le (μ := P)
        (Finset.univ : Finset (ι × Fin p × Fin p))
        fun t ↦ {ω | ∃ β ∈ Metric.closedBall β₀ r,
          δ_m / 2 ≤ |empMean n (fun i ω' ↦ g₂ t.1 t.2.1 t.2.2 (O i ω') β) ω -
            μ₂ t.1 t.2.1 t.2.2 β|}
    exact hle.trans_lt hn6
  have hn1' : P.real B₁ < η / 6 := hn1
  have hu : P.real {ω | ε ≤ dist (Y_est n ω) (X_lin n ω)} ≤
      P.real B₁ + P.real B₂ + P.real B₃ + P.real B₄ + P.real B₅ + P.real B₆ :=
    calc P.real {ω | ε ≤ dist (Y_est n ω) (X_lin n ω)}
        ≤ P.real (B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆) := measureReal_mono hsub
      _ ≤ P.real (B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅) + P.real B₆ := measureReal_union_le _ _
      _ ≤ P.real (B₁ ∪ B₂ ∪ B₃ ∪ B₄) + P.real B₅ + P.real B₆ :=
          add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ P.real (B₁ ∪ B₂ ∪ B₃) + P.real B₄ + P.real B₅ + P.real B₆ :=
          add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl
      _ ≤ P.real (B₁ ∪ B₂) + P.real B₃ + P.real B₄ + P.real B₅ + P.real B₆ :=
          add_le_add (add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl) le_rfl
      _ ≤ P.real B₁ + P.real B₂ + P.real B₃ + P.real B₄ + P.real B₅ + P.real B₆ := by
          linarith [measureReal_union_le (μ := P) B₁ B₂]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith [hu, hn1', hn2, hn3, hn4, hB5_le, hB6_le]

end ZEstimatorCLT

end Papers.arxiv_2610_14695
