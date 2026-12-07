module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Archakov, Peter Reinhard Hansen, "The
   Generalized Fisher Transformation: Finite-Sample Properties and Inference", arXiv:2606.13864
   (v1), https://arxiv.org/abs/2606.13864. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Multivariate Gaussian Central Limit, Delta Method, and Matrix Slutsky Support

This module provides self-contained probabilistic limit theorems, the Fréchet stochastic delta
method, Hermitian positive-definite inverse matrix square-root continuity, and forward matrix
Slutsky convergence supporting the asymptotic inference results of `arXiv:2606.13864v1`
(*The Generalized Fisher Transformation: Finite-Sample Properties and Inference* by Ilya Archakov
and Peter Reinhard Hansen) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.13864».covMatrix_map_apply`,
  `Papers.«arxiv-2606.13864».posSemidef_covMatrix_map`,
  `Papers.«arxiv-2606.13864».posSemidef_mul_mul_transpose`: coordinatewise identification and
  positive semidefiniteness of pushforward covariance matrices and congruences `D * S * Dᵀ`.
* `Papers.«arxiv-2606.13864».tendstoInDistribution_of_tendsto_measure_dist_ge`: metric Slutsky
  perturbation across varying probability spaces.
* `Papers.«arxiv-2606.13864».tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian`:
  multivariate i.i.d. Lindeberg–Lévy central limit theorem via Cramér–Wold projections.
* `Papers.«arxiv-2606.13864».tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul`,
  `Papers.«arxiv-2606.13864».tendstoInDistribution_smul_sub_multivariateGaussian_toEuclideanLin`:
  consistency in probability and the multivariate Gaussian Jacobian delta method.
* `Papers.«arxiv-2606.13864».posDef_tendsto_inv_cfc_sqrt_of_isHermitian`: continuity of
  `(CFC.sqrt ·)⁻¹` along Hermitian limits of a positive-definite matrix.
* `tendstoInDistribution_matrix_toEuclideanLin_of_tendsto_measure_entrywise` (in
  `namespace Papers.«arxiv-2606.13864»`): forward entrywise rectangular matrix Slutsky convergence.

## Source correspondence

* `GFTfinitesample.tex` (`arXiv:2606.13864v1`):
  * Supporting multivariate CLT, delta-method, and Slutsky infrastructure for Section 2
    (Eq. (1)), Appendix A (Eq. (6)), Appendix B
    (lines 893–932), and Section 5 (Eq. (3) and Wald tests).

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2606_13864

/-! ### 1. Covariance Matrices and Congruence Positive Semidefiniteness -/

section CovarianceMatrix

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}

/-- For a square-integrable random vector `X : Ω → EuclideanSpace ℝ ι`, the `(a, b)` entry of
`TauCeti.covMatrix (P.map X)` equals `cov[fun ω ↦ X ω a, fun ω ↦ X ω b; P]`. -/
theorem covMatrix_map_apply {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P) (a b : ι) :
    TauCeti.covMatrix (P.map X) a b = cov[fun ω ↦ X ω a, fun ω ↦ X ω b; P] := by
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  rw [TauCeti.covMatrix_apply, covariance_map_fun (by fun_prop) (by fun_prop) hXm]

/-- For a square-integrable random vector `X : Ω → EuclideanSpace ℝ ι` on a finite measure space,
`TauCeti.covMatrix (P.map X)` is symmetric positive semidefinite. -/
theorem posSemidef_covMatrix_map [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ ι}
    (hX : MemLp X 2 P) : (TauCeti.covMatrix (P.map X)).PosSemidef :=
  TauCeti.posSemidef_covMatrix (P.map X)
    ((memLp_map_measure_iff aestronglyMeasurable_id hX.aestronglyMeasurable.aemeasurable).mpr hX)

/-- For any positive semidefinite `S : Matrix ι ι ℝ` and `D : Matrix κ ι ℝ`, `D * S * D.transpose`
is positive semidefinite. -/
theorem posSemidef_mul_mul_transpose {κ : Type*} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (D : Matrix κ ι ℝ) : (D * S * D.transpose).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same D

end CovarianceMatrix

/-! ### 2. Varying-Space Metric Slutsky Perturbation -/

section MetricSlutsky

variable {ι E Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {X Y : (i : ι) → Ω i → E} {Z : Ω' → E} {l : Filter ι}

/-- **Metric Slutsky perturbation across varying probability spaces**: on a second-countable
pseudometric space `E` with measurable open sets, if `X i → Z` in distribution along a countably
generated filter `l`, each `Y i` is `(P i)`-a.e. measurable, and
`(P i).real {ω | ε ≤ dist (Y i ω) (X i ω)} → 0` for every `ε > 0`, then `Y i → Z` in
distribution along `l`. -/
theorem tendstoInDistribution_of_tendsto_measure_dist_ge
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [l.IsCountablyGenerated] (hXZ : TendstoInDistribution X l Z P P')
    (hY : ∀ i, AEMeasurable (Y i) (P i))
    (hdist : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (Y i ω) (X i ω)}) l (𝓝 0)) :
    TendstoInDistribution Y l Z P P' := by
  by_cases hE : IsEmpty E
  · exact absurd (by rw [← measure_univ (μ := P'),
      Set.eq_empty_of_forall_notMem (s := (Set.univ : Set Ω')) fun ω' _ ↦ hE.false (Z ω'),
      measure_empty] : (1 : ℝ≥0∞) = 0) one_ne_zero
  · obtain ⟨x₀⟩ := not_isEmpty_iff.mp hE
    have hX : ∀ i, AEMeasurable (X i) (P i) := hXZ.forall_aemeasurable
    refine ⟨hY, hXZ.aemeasurable_limit, tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
    rintro F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
    have hF_cont : Continuous F := hF_lip.continuous
    rcases eq_zero_or_pos L with rfl | hL
    · obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ x, F x = c :=
        ⟨F x₀, fun x ↦ dist_le_zero.mp (by simpa using hF_lip.dist_le_mul x x₀)⟩
      simp_rw [ProbabilityMeasure.coe_mk, funext hc, integral_const, probReal_univ, one_smul]
      exact tendsto_const_nhds
    · have hL_pos : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
      have hXZ_int : Tendsto (fun i ↦ ∫ x, F x ∂((P i).map (X i))) l
          (𝓝 (∫ x, F x ∂(P'.map Z))) := by
        simpa only [ProbabilityMeasure.coe_mk] using
          (tendsto_iff_forall_lipschitz_integral_tendsto.mp hXZ.tendsto) F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
      rw [Metric.tendsto_nhds]; intro ε hε
      let δ : ℝ := ε / (2 * (L : ℝ))
      have hδ_pos : 0 < δ := by positivity
      have h_le (i : ι) : |∫ x, F x ∂((P i).map (Y i)) - ∫ x, F x ∂(P'.map Z)| ≤
          ε / 2 + M * (P i).real {ω | δ ≤ dist (Y i ω) (X i ω)} +
            |∫ x, F x ∂((P i).map (X i)) - ∫ x, F x ∂(P'.map Z)| := by
        refine (abs_sub_le (∫ x, F x ∂((P i).map (Y i))) (∫ x, F x ∂((P i).map (X i)))
          (∫ x, F x ∂(P'.map Z))).trans (add_le_add ?_ le_rfl)
        have h_int {W : Ω i → E} (hW : AEMeasurable W (P i)) : Integrable (fun ω ↦ F (W ω)) (P i) :=
          Integrable.of_bound (hF_cont.measurable.comp_aemeasurable hW).aestronglyMeasurable
            (‖F x₀‖ + M) (ae_of_all _ fun ω ↦ by
              simp only [Real.norm_eq_abs]
              linarith [Real.dist_eq (F (W ω)) (F x₀) ▸ hF_bdd (W ω) x₀,
                abs_sub_abs_le_abs_sub (F (W ω)) (F x₀)])
        have h_int_diff := ((h_int (hY i)).sub (h_int (hX i))).norm
        have hS_meas : NullMeasurableSet {ω | dist (Y i ω) (X i ω) < δ} (P i) :=
          nullMeasurableSet_lt
            (continuous_dist.measurable.comp_aemeasurable ((hY i).prodMk (hX i))) aemeasurable_const
        rw [integral_map (hY i) hF_cont.aestronglyMeasurable,
          integral_map (hX i) hF_cont.aestronglyMeasurable,
          ← integral_sub (h_int (hY i)) (h_int (hX i)), ← Real.norm_eq_abs]
        calc ‖∫ ω, F (Y i ω) - F (X i ω) ∂(P i)‖
            ≤ ∫ ω, |F (Y i ω) - F (X i ω)| ∂(P i) := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun ω ↦ F (Y i ω) - F (X i ω))
          _ = (∫ ω in {ω | dist (Y i ω) (X i ω) < δ}, |F (Y i ω) - F (X i ω)| ∂(P i)) +
                ∫ ω in {ω | δ ≤ dist (Y i ω) (X i ω)}, |F (Y i ω) - F (X i ω)| ∂(P i) := by
              rw [show {ω | δ ≤ dist (Y i ω) (X i ω)} = {ω | dist (Y i ω) (X i ω) < δ}ᶜ by
                ext ω; simp [not_lt]]
              exact (integral_add_compl₀ hS_meas h_int_diff).symm
          _ ≤ (∫ _ in {ω | dist (Y i ω) (X i ω) < δ}, (ε / 2) ∂(P i)) +
                ∫ _ in {ω | δ ≤ dist (Y i ω) (X i ω)}, M ∂(P i) :=
              add_le_add
                (setIntegral_mono_on₀ h_int_diff.integrableOn integrableOn_const hS_meas fun ω hω ↦
                  (Real.dist_eq (F (Y i ω)) (F (X i ω)) ▸ hF_lip.dist_le_mul (Y i ω) (X i ω)).trans
                    ((mul_le_mul_of_nonneg_left (le_of_lt hω) hL_pos.le).trans_eq
                      (by dsimp [δ]; field_simp [hL_pos.ne'])))
                (setIntegral_mono h_int_diff.integrableOn integrableOn_const fun ω ↦ by
                  simpa only [Real.dist_eq] using hF_bdd (Y i ω) (X i ω))
          _ = (ε / 2) * (P i).real {ω | dist (Y i ω) (X i ω) < δ} +
                M * (P i).real {ω | δ ≤ dist (Y i ω) (X i ω)} := by
              simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
                Set.univ_inter, smul_eq_mul]; ring
          _ ≤ ε / 2 + M * (P i).real {ω | δ ≤ dist (Y i ω) (X i ω)} := by
              nlinarith [measureReal_le_one (μ := P i) (s := {ω | dist (Y i ω) (X i ω) < δ})]
      have h_rem : Tendsto (fun i ↦ M * (P i).real {ω | δ ≤ dist (Y i ω) (X i ω)} +
          |∫ x, F x ∂((P i).map (X i)) - ∫ x, F x ∂(P'.map Z)|) l (𝓝 0) := by
        simpa using ((hdist δ hδ_pos).const_mul M).add
          (tendsto_iff_norm_sub_tendsto_zero.mp hXZ_int)
      filter_upwards [h_rem.eventually (gt_mem_nhds (half_pos hε))] with i hi
      simp only [ProbabilityMeasure.coe_mk, Real.dist_eq]; linarith [h_le i]

end MetricSlutsky

/-! ### 3. Cramér–Wold and Multivariate i.i.d. Central Limit Theorem -/

section MultivariateIIDCLT

open scoped NNReal

private lemma tendstoInDistribution_congr_target_law {J E Ω₁ Ω₂ : Type*} {Ω : J → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : (i : J) → Ω i → E} {Z₁ : Ω₁ → E} {Z₂ : Ω₂ → E} {l : Filter J}
    (hZ₁ : AEMeasurable Z₁ P₁) (hZ₂ : AEMeasurable Z₂ P₂) (hmap : P₁.map Z₁ = P₂.map Z₂) :
    TendstoInDistribution X l Z₁ P P₁ ↔ TendstoInDistribution X l Z₂ P P₂ := by
  have hpm : (⟨P₁.map Z₁, inferInstance⟩ : ProbabilityMeasure E) = ⟨P₂.map Z₂, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hmap
  exact ⟨fun h ↦ ⟨h.forall_aemeasurable, hZ₂, hpm ▸ h.tendsto⟩,
    fun h ↦ ⟨h.forall_aemeasurable, hZ₁, hpm.symm ▸ h.tendsto⟩⟩

private lemma tendstoInDistribution_iff_forall_inner {J E Ω' : Type*} {Ω : J → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {l : Filter J} [l.IsCountablyGenerated]
    {X : (i : J) → Ω i → E} {Z : Ω' → E}
    (hX : ∀ i, AEMeasurable (X i) (P i)) (hZ : AEMeasurable Z P') :
    TendstoInDistribution X l Z P P' ↔
      ∀ u : E, TendstoInDistribution (fun i ω ↦ ⟪X i ω, u⟫) l (fun ω' ↦ ⟪Z ω', u⟫) P P' := by
  refine ⟨fun h u ↦ h.continuous_comp (g := fun x : E ↦ ⟪x, u⟫)
      (continuous_id.inner continuous_const), fun h ↦ ?_⟩
  rw [tendstoInDistribution_iff_forall_seq_tendsto hX hZ]
  intro s hs
  refine TendstoInDistribution.of_tendsto_charFun (fun n ↦ hX (s n)) hZ fun u ↦ ?_
  rw [charFun_map_eq_charFun_map_inner_one hZ]
  exact (((h u).comp_tendsto hs).tendsto_charFun 1).congr fun n ↦
    (charFun_map_eq_charFun_map_inner_one (hX (s n)) u).symm

private lemma hasLaw_inner_right_multivariateGaussian {ι Ω' : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω'] {P' : Measure Ω'} {Z : Ω' → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian m S) P') (u : EuclideanSpace ℝ ι) :
    HasLaw (fun ω' ↦ ⟪Z ω', u⟫)
      (gaussianReal ⟪m, u⟫ ⟨u.ofLp ⬝ᵥ S.mulVec u.ofLp, hS.dotProduct_mulVec_nonneg u.ofLp⟩) P' := by
  let proj : EuclideanSpace ℝ ι → ℝ := fun z ↦ ⟪z, u⟫
  have hmeas : Measurable proj := (continuous_id.inner continuous_const).measurable
  refine ⟨hmeas.comp_aemeasurable hZ.aemeasurable, ?_⟩
  change P'.map (proj ∘ Z) = _
  have hcomm : proj = fun z ↦ ⟪u, z⟫ := by ext z; exact real_inner_comm u z
  have hv : ⟪u, S.toEuclideanLin u⟫.toNNReal =
      ⟨u.ofLp ⬝ᵥ S.mulVec u.ofLp, hS.dotProduct_mulVec_nonneg u.ofLp⟩ := by
    apply NNReal.coe_injective
    have heq : ⟪u, S.toEuclideanLin u⟫ = u.ofLp ⬝ᵥ S.mulVec u.ofLp := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, mul_comm]
    have hnn : 0 ≤ u.ofLp ⬝ᵥ S.mulVec u.ofLp := hS.dotProduct_mulVec_nonneg u.ofLp
    rw [heq, Real.coe_toNNReal _ hnn]; rfl
  rw [← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hZ.aemeasurable, hZ.map_eq, hcomm,
    TauCeti.Probability.map_inner_multivariateGaussian m u hS, real_inner_comm m u, hv]

private lemma variance_inner_right_eq_dotProduct_covMatrix_map {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P) (u : EuclideanSpace ℝ ι) :
    Var[fun ω ↦ ⟪X ω, u⟫; P] = u.ofLp ⬝ᵥ (TauCeti.covMatrix (P.map X)).mulVec u.ofLp := by
  classical
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hmap : MemLp id 2 (P.map X) := (memLp_map_measure_iff aestronglyMeasurable_id hXm).mpr hX
  have hcomm : (fun ω ↦ ⟪X ω, u⟫) = (fun z : EuclideanSpace ℝ ι ↦ ⟪u, z⟫) ∘ X := by
    ext ω; exact real_inner_comm u (X ω)
  rw [hcomm, ← variance_map (by fun_prop) hXm, ← covariance_self (by fun_prop),
    ← covarianceBilin_apply_eq_cov hmap, TauCeti.covarianceBilin_eq_covMatrix (P.map X) hmap u u]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, mul_comm]

/-- **Multivariate i.i.d. Lindeberg–Lévy central limit theorem**: for mutually independent,
identically distributed random vectors `X : ℕ → Ω → EuclideanSpace ℝ ι` on `(Ω, P)` with
`MemLp (X 0) 2 P`, `(√n)⁻¹ • (∑ k < n, X k - n • 𝔼[X 0])` converges in distribution to any `Z`
with law `multivariateGaussian 0 (TauCeti.covMatrix (P.map (X 0)))`. -/
theorem tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} [DecidableEq ι] [IsProbabilityMeasure P] {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {Z : Ω' → EuclideanSpace ℝ ι} (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hLp : MemLp (X 0) 2 P)
    (hZ : HasLaw Z (multivariateGaussian 0 (TauCeti.covMatrix (P.map (X 0)))) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • ∫ ω', X 0 ω' ∂P))
      atTop Z (fun _ ↦ P) P' := by
  have hS : (TauCeti.covMatrix (P.map (X 0))).PosSemidef := posSemidef_covMatrix_map hLp
  have hmeas_sum (n : ℕ) :
      AEMeasurable (fun ω ↦ (√(n : ℝ))⁻¹ •
        (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • ∫ ω', X 0 ω' ∂P)) P :=
    (measurable_const_smul (√(n : ℝ))⁻¹).comp_aemeasurable
      ((Finset.aemeasurable_fun_sum (Finset.range n) fun k _ ↦
        (hident k).aemeasurable_fst).sub_const ((n : ℝ) • ∫ ω', X 0 ω' ∂P))
  rw [tendstoInDistribution_iff_forall_inner hmeas_sum hZ.aemeasurable]
  intro u
  let Y : ℕ → Ω → ℝ := fun k ω ↦ ⟪X k ω, u⟫
  have hproj_meas : Measurable (fun z : EuclideanSpace ℝ ι ↦ ⟪z, u⟫) :=
    (continuous_id.inner continuous_const).measurable
  have hY_eq : Y 0 = ⇑(innerSL ℝ u) ∘ X 0 := funext fun ω ↦ real_inner_comm u (X 0 ω)
  have hY_mean : ∫ ω', Y 0 ω' ∂P = ⟪∫ ω', X 0 ω' ∂P, u⟫ := by
    rw [hY_eq, Function.comp_def, (innerSL ℝ u).integral_comp_comm (hLp.integrable one_le_two),
      innerSL_apply_apply, real_inner_comm]
  let vu : ℝ≥0 := NNReal.mk (u.ofLp ⬝ᵥ (TauCeti.covMatrix (P.map (X 0))).mulVec u.ofLp)
    (hS.dotProduct_mulVec_nonneg u.ofLp)
  have hv_eq : Var[Y 0; P].toNNReal = vu := by
    apply NNReal.coe_injective
    have hnn : 0 ≤ u.ofLp ⬝ᵥ (TauCeti.covMatrix (P.map (X 0))).mulVec u.ofLp :=
      hS.dotProduct_mulVec_nonneg u.ofLp
    rw [variance_inner_right_eq_dotProduct_covMatrix_map hLp u, Real.coe_toNNReal _ hnn]; rfl
  have h1d := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := Y) (P' := gaussianReal 0 vu)
    (Y := id) (hv_eq ▸ HasLaw.id) (hY_eq ▸ (innerSL ℝ u).comp_memLp' hLp)
    (hindep.comp (fun _ z ↦ ⟪z, u⟫) (fun _ ↦ hproj_meas)) fun k ↦ (hident k).comp hproj_meas
  have hZu := hasLaw_inner_right_multivariateGaussian hS hZ u
  rw [inner_zero_left] at hZu
  have h1d' := (tendstoInDistribution_congr_target_law (P₁ := gaussianReal 0 vu)
    aemeasurable_id hZu.aemeasurable (Measure.map_id.trans hZu.map_eq.symm)).mp h1d
  have hpt (n : ℕ) (ω : Ω) :
      (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) * ∫ ω', Y 0 ω' ∂P) =
        ⟪(√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • ∫ ω', X 0 ω' ∂P), u⟫ := by
    rw [real_inner_smul_left, inner_sub_left, sum_inner, real_inner_smul_left, hY_mean]
  simpa only [hpt] using h1d'

end MultivariateIIDCLT

/-! ### 4. Normed-Space and Multivariate Gaussian Delta Methods -/

section DeltaMethod

variable {J E Ω' : Type*} {Ω : J → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {l : Filter J} {r : J → ℝ} {Y : (i : J) → Ω i → E} {θ : E} {Z : Ω' → E}

private lemma exists_eventually_measureReal_norm_ge_lt
    (hXZ : TendstoInDistribution (fun i ω ↦ r i • (Y i ω - θ)) l Z P P')
    {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ i in l, (P i).real {ω | R ≤ ‖r i • (Y i ω - θ)‖} < η := by
  have hZ : AEMeasurable Z P' := hXZ.aemeasurable_limit
  let μZ : ProbabilityMeasure E := ⟨P'.map Z, inferInstance⟩
  let C : ℕ → Set E := fun M ↦ {x : E | ((M : ℝ) + 1) ≤ ‖x‖}
  have hC_closed (M : ℕ) : IsClosed (C M) := isClosed_le continuous_const continuous_norm
  have hC_inter : (⋂ M : ℕ, C M) = ∅ := by
    ext x; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, C,
      Set.mem_ofPred_eq, not_le]
    obtain ⟨M, hM⟩ := exists_nat_gt ‖x‖; exact ⟨M, by linarith⟩
  have htend : Tendsto (fun M : ℕ ↦ (μZ : Measure E) (C M)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hC_inter, measure_empty] using
      tendsto_measure_iInter_atTop (fun M ↦ (hC_closed M).nullMeasurableSet)
        (fun a b hab x (hx : ((b : ℝ) + 1) ≤ ‖x‖) ↦ show ((a : ℝ) + 1) ≤ ‖x‖ by
          linarith [show (a : ℝ) ≤ (b : ℝ) from Nat.cast_le.mpr hab])
        ⟨0, measure_ne_top (μZ : Measure E) _⟩
  obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hη)))).exists
  have hlt : (l.limsup fun i ↦ ((P i).map (fun ω ↦ r i • (Y i ω - θ))) (C M)) <
      ENNReal.ofReal η :=
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hXZ.tendsto (hC_closed M)).trans_lt
      (hM.trans ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη)))
  refine ⟨(M : ℝ) + 1, le_add_of_nonneg_left (Nat.cast_nonneg M), ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hlt] with i hi
  rw [Measure.map_apply_of_aemeasurable (hXZ.forall_aemeasurable i)
    (hC_closed M).measurableSet] at hi
  exact ENNReal.toReal_lt_of_lt_ofReal hi

/-- **Consistency in probability from scaled distributional convergence**: if `r i → +∞` along `l`
and `r i • (Y i - θ)` converges in distribution along `l`, then `(P i).real {ω | ε ≤ ‖Y i ω - θ‖}`
tends to `0` along `l` for every `ε > 0`. -/
theorem tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
    (hr : Tendsto r l atTop)
    (hXZ : TendstoInDistribution (fun i ω ↦ r i • (Y i ω - θ)) l Z P P')
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖Y i ω - θ‖}) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨R, hR1, hev⟩ := exists_eventually_measureReal_norm_ge_lt hXZ hη
  filter_upwards [hev, hr.eventually (eventually_gt_atTop (R / ε))] with i hi hri
  have hri_pos : 0 < r i := (div_pos (zero_lt_one.trans_le hR1) hε).trans hri
  have hsub : {ω : Ω i | ε ≤ ‖Y i ω - θ‖} ⊆ {ω : Ω i | R ≤ ‖r i • (Y i ω - θ)‖} :=
    fun ω (hω : ε ≤ ‖Y i ω - θ‖) ↦ by
      change R ≤ ‖r i • (Y i ω - θ)‖
      rw [norm_smul, Real.norm_of_nonneg hri_pos.le]
      exact ((div_lt_iff₀ hε).mp hri).le.trans (mul_le_mul_of_nonneg_left hω hri_pos.le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono hsub).trans_lt hi

private lemma tendsto_measureReal_norm_smul_sub_fderiv_ge
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {g' : E →L[ℝ] F} (hr : Tendsto r l atTop)
    (hXZ : TendstoInDistribution (fun i ω ↦ r i • (Y i ω - θ)) l Z P P')
    (hg : HasFDerivAt g g' θ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖r i • (g (Y i ω) - g θ) - g' (r i • (Y i ω - θ))‖}) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨R, hR1, hev⟩ := exists_eventually_measureReal_norm_ge_lt hXZ hη
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hc_pos : 0 < ε / (2 * R) := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hg.isLittleO.bound hc_pos)
  filter_upwards [hev, hr.eventually (eventually_gt_atTop (R / δ))] with i hi hri
  have hri_pos : 0 < r i := (div_pos hR_pos hδ_pos).trans hri
  have hsub : {ω : Ω i | ε ≤ ‖r i • (g (Y i ω) - g θ) - g' (r i • (Y i ω - θ))‖} ⊆
      {ω : Ω i | R ≤ ‖r i • (Y i ω - θ)‖} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra! hlt
    have hnorm_Y : ‖Y i ω - θ‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg hri_pos.le] at hlt
      exact lt_of_mul_lt_mul_left (hlt.trans ((div_lt_iff₀ hδ_pos).mp hri)) hri_pos.le
    have hbound : ‖r i • (g (Y i ω) - g θ) - g' (r i • (Y i ω - θ))‖ < ε := by
      rw [show r i • (g (Y i ω) - g θ) - g' (r i • (Y i ω - θ)) =
          r i • (g (Y i ω) - g θ - g' (Y i ω - θ)) by rw [map_smul, ← smul_sub],
        norm_smul, Real.norm_of_nonneg hri_pos.le]
      calc r i * ‖g (Y i ω) - g θ - g' (Y i ω - θ)‖
          ≤ r i * (ε / (2 * R) * ‖Y i ω - θ‖) := mul_le_mul_of_nonneg_left
            (hδ (by rwa [dist_eq_norm] : dist (Y i ω) θ < δ)) hri_pos.le
        _ = ε / (2 * R) * ‖r i • (Y i ω - θ)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hri_pos.le]; ring
        _ ≤ ε / (2 * R) * R := mul_le_mul_of_nonneg_left hlt.le hc_pos.le
        _ < ε := by rw [show ε / (2 * R) * R =
          ε / 2 by field_simp [hR_pos.ne']]; exact half_lt_self hε
    exact not_le_of_gt hbound hω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono hsub).trans_lt hi

end DeltaMethod

section MultivariateGaussianDelta

variable {J ι Ω' : Type*} [Fintype ι] [DecidableEq ι]
  {Ω : J → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {l : Filter J} [l.IsCountablyGenerated]

/-- **Vector-codomain multivariate Gaussian delta method (rectangular Jacobian `D`)**: if
`r i → +∞`, `r i • (Y i - θ) → Z` in distribution with `HasLaw Z (multivariateGaussian 0 S) P'`
(`S.PosSemidef`), `g : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ` has Fréchet derivative
`LinearMap.toContinuousLinearMap D.toEuclideanLin` at `θ` for `D : Matrix κ ι ℝ`, and `W` has law
`multivariateGaussian 0 (D * S * D.transpose)`, then `r i • (g (Y i ω) - g θ) → W` in
distribution along `l`. -/
theorem tendstoInDistribution_smul_sub_multivariateGaussian_toEuclideanLin
    {κ Ω'' : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {r : J → ℝ} {Y : (i : J) → Ω i → EuclideanSpace ℝ ι}
    {θ : EuclideanSpace ℝ ι} {Z : Ω' → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} {D : Matrix κ ι ℝ}
    {W : Ω'' → EuclideanSpace ℝ κ} (hS : S.PosSemidef) (hr : Tendsto r l atTop)
    (hXZ : TendstoInDistribution (fun i ω ↦ r i • (Y i ω - θ)) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hgY : ∀ i, AEMeasurable (fun ω ↦ g (Y i ω)) (P i))
    (hg : HasFDerivAt g (LinearMap.toContinuousLinearMap D.toEuclideanLin) θ)
    (hW : HasLaw W (multivariateGaussian 0 (D * S * D.transpose)) P'') :
    TendstoInDistribution (fun i ω ↦ r i • (g (Y i ω) - g θ)) l W P P'' := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
    LinearMap.toContinuousLinearMap D.toEuclideanLin
  have hdelta : TendstoInDistribution (fun i ω ↦ r i • (g (Y i ω) - g θ)) l
      (fun ω' ↦ L (Z ω')) P P' :=
    tendstoInDistribution_of_tendsto_measure_dist_ge (hXZ.continuous_comp L.continuous)
      (fun i ↦ (measurable_const_smul (r i)).comp_aemeasurable ((hgY i).sub_const (g θ)))
      fun ε hε ↦ by
        simpa only [Function.comp_def, dist_eq_norm] using
          tendsto_measureReal_norm_smul_sub_fderiv_ge hr hXZ hg hε
  have hLZ_map : P'.map (fun ω' ↦ L (Z ω')) = multivariateGaussian 0 (D * S * D.transpose) := by
    rw [show (fun ω' ↦ L (Z ω')) = (fun x ↦ D.toEuclideanLin x + 0) ∘ Z by ext ω'; simp [L],
      ← AEMeasurable.map_map_of_aemeasurable
        (by fun_prop : Measurable (fun x ↦ D.toEuclideanLin x + 0)).aemeasurable hZ.aemeasurable,
      hZ.map_eq, TauCeti.Probability.map_affine_multivariateGaussian 0 hS D 0, map_zero, add_zero]
  exact (tendstoInDistribution_congr_target_law (L.measurable.comp_aemeasurable hZ.aemeasurable)
    hW.aemeasurable (hLZ_map.trans hW.map_eq.symm)).mp hdelta

end MultivariateGaussianDelta

/-! ### 5. Positive-Definite Matrix Inverse Square-Root Continuity -/

section MatrixSqrtContinuity

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- **Continuity of `(CFC.sqrt ·)⁻¹` along a filter of Hermitian matrices converging to a
positive-definite limit**: if `M_seq → M` along `l` with `M.PosDef` and eventually
`(M_seq n).IsHermitian`, then `(CFC.sqrt (M_seq n))⁻¹ → (CFC.sqrt M)⁻¹` along `l`. -/
theorem posDef_tendsto_inv_cfc_sqrt_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} {l : Filter α} {M_seq : α → Matrix ι ι ℝ} {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (hlim : Tendsto M_seq l (𝓝 M)) (hherm : ∀ᶠ n in l, (M_seq n).IsHermitian) :
    Tendsto (fun n ↦ (CFC.sqrt (M_seq n))⁻¹) l (𝓝 ((CFC.sqrt M)⁻¹)) := by
  have hev_pd : ∀ᶠ n in l, (M_seq n).PosDef := by
    have hopen := TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := ι) (𝕜 := ℝ)
    have hmem : M ∈ {N : Matrix ι ι ℝ | ∀ x : ι → ℝ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ N *ᵥ x)} :=
      fun x hx ↦ hM.re_dotProduct_pos hx
    filter_upwards [hherm, hlim.eventually (hopen.mem_nhds hmem)] with n hn_herm hn_pos
    exact PosDef.of_dotProduct_mulVec_pos hn_herm fun x hx ↦ by
      simpa only [RCLike.re_to_real] using hn_pos x hx
  have hsqrt_pd : (CFC.sqrt M).PosDef := by
    have hsq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
    refine (CFC.sqrt_nonneg M).posSemidef.posDef_iff_det_ne_zero.mpr fun h0 ↦ ?_
    have hpos := hM.det_pos
    rw [← hsq, Matrix.det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hcont_inv : ContinuousAt Inv.inv (CFC.sqrt M) := by
    apply continuousAt_matrix_inv (CFC.sqrt M)
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hsqrt_pd.det_pos.ne'
  exact hcont_inv.tendsto.comp ((CFC.continuousOn_sqrt M hM.posSemidef.nonneg).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within M_seq hlim
      (hev_pd.mono fun _ h ↦ h.posSemidef.nonneg)))

end MatrixSqrtContinuity

/-! ### 6. Forward Rectangular Matrix Slutsky Theorem -/

section ForwardMatrixSlutsky

private lemma continuous_uncurry_euclideanMatrix_toEuclideanLin {κ ι : Type*}
    [Fintype ι] [DecidableEq ι] :
    Continuous (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ (κ × ι) ↦
      (Matrix.of (fun r c ↦ q.2.ofLp (r, c))).toEuclideanLin q.1) := by
  rw [show (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ (κ × ι) ↦
      (Matrix.of (fun r c ↦ q.2.ofLp (r, c))).toEuclideanLin q.1) =
      fun q ↦ WithLp.toLp 2 (fun k : κ ↦ ∑ j : ι, q.2.ofLp (k, j) * q.1.ofLp j) by
    ext ⟨x, A⟩ k; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]]
  refine (PiLp.continuous_toLp 2 (fun _ : κ ↦ ℝ)).comp
    (continuous_pi fun k ↦ continuous_finsetSum Finset.univ fun j _ ↦ ?_)
  exact ((continuous_apply (k, j)).comp
      ((PiLp.continuous_ofLp 2 (fun _ : κ × ι ↦ ℝ)).comp continuous_snd)).mul
    ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)).comp continuous_fst))

/-- **Forward rectangular matrix Slutsky theorem (entrywise convergence in probability across
varying probability spaces)**: if `W i → Z` in distribution in `EuclideanSpace ℝ ι` along a
countably generated filter `l`, each `A i : Ω i → Matrix κ ι ℝ` is `(P i)`-a.e. measurable, and
`A i → A₀` entrywise in `(P i).real`-probability, then `(A i ω).toEuclideanLin (W i ω)` converges
in distribution to `A₀.toEuclideanLin (Z ω')` along `l`. -/
theorem tendstoInDistribution_matrix_toEuclideanLin_of_tendsto_measure_entrywise
    {J κ ι Ω' : Type*} [Finite κ] [Fintype ι] [DecidableEq ι]
    {Ω : J → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter J} [l.IsCountablyGenerated]
    {W : (i : J) → Ω i → EuclideanSpace ℝ ι} {Z : Ω' → EuclideanSpace ℝ ι}
    {A : (i : J) → Ω i → Matrix κ ι ℝ} {A₀ : Matrix κ ι ℝ}
    (hWZ : TendstoInDistribution W l Z P P') (hA : ∀ i, AEMeasurable (A i) (P i))
    (hA_prob : ∀ r : κ, ∀ c : ι, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |A i ω r c - A₀ r c|}) l (𝓝 0)) :
    TendstoInDistribution (fun i ω ↦ (A i ω).toEuclideanLin (W i ω)) l
      (fun ω' ↦ A₀.toEuclideanLin (Z ω')) P P' := by
  cases nonempty_fintype κ
  let φ (M : Matrix κ ι ℝ) : EuclideanSpace ℝ (κ × ι) :=
    WithLp.toLp 2 (fun p : κ × ι ↦ M p.1 p.2)
  have hφ_meas : Measurable φ := (PiLp.continuous_toLp 2 (fun _ : κ × ι ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun p ↦ Matrix.measurable_apply)
  have hφ_dist : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (φ (A i ω)) (φ A₀)}) l (𝓝 0) := fun ε hε ↦ by
    have hN_pos : (0 : ℝ) < (Fintype.card (κ × ι) : ℝ) + 1 := by positivity
    let δ : ℝ := ε / Real.sqrt ((Fintype.card (κ × ι) : ℝ) + 1)
    have hsub (i : J) : {ω : Ω i | ε ≤ dist (φ (A i ω)) (φ A₀)} ⊆
        ⋃ p : κ × ι, {ω : Ω i | δ ≤ |A i ω p.1 p.2 - A₀ p.1 p.2|} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
      by_contra! hlt
      have hsq : dist (φ (A i ω)) (φ A₀) ^ 2 < ε ^ 2 := by
        rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        calc ∑ p : κ × ι, dist (A i ω p.1 p.2) (A₀ p.1 p.2) ^ 2
            ≤ ∑ _ : κ × ι, δ ^ 2 := Finset.sum_le_sum fun p _ ↦
              pow_le_pow_left₀ dist_nonneg (by simpa only [Real.dist_eq] using (hlt p).le) 2
          _ = (Fintype.card (κ × ι) : ℝ) * δ ^ 2 := by simp [nsmul_eq_mul]
          _ < ε ^ 2 := by
            dsimp [δ]; rw [div_pow, Real.sq_sqrt hN_pos.le, mul_div_assoc', div_lt_iff₀ hN_pos]
            nlinarith [sq_pos_of_pos hε]
      exact not_le_of_gt (by nlinarith [dist_nonneg (x := φ (A i ω)) (y := φ A₀)]) hω
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ (measureReal_mono (hsub i)).trans
      (measureReal_iUnion_fintype_le _)) ?_
    simpa only [Finset.sum_const, nsmul_zero] using tendsto_finsetSum (Finset.univ : Finset (κ × ι))
      fun p _ ↦ hA_prob p.1 p.2 δ (div_pos hε (Real.sqrt_pos.mpr hN_pos))
  have hprod : TendstoInDistribution (fun i ω ↦ (W i ω, φ (A i ω))) l
      (fun ω' ↦ (Z ω', φ A₀)) P P' := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge (X := fun i ω ↦ (W i ω, φ A₀))
      (hWZ.continuous_comp (g := fun x : EuclideanSpace ℝ ι ↦ (x, φ A₀)) (by fun_prop))
      (fun i ↦ (hWZ.forall_aemeasurable i).prodMk (hφ_meas.comp_aemeasurable (hA i)))
      fun ε hε ↦ (hφ_dist ε hε).congr fun i ↦ ?_
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  have hres := hprod.continuous_comp
    (continuous_uncurry_euclideanMatrix_toEuclideanLin (κ := κ) (ι := ι))
  exact hres

end ForwardMatrixSlutsky

end Papers.arxiv_2606_13864
