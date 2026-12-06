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

public import PaperLib.Analysis.Fourier.MaternKernel
public import PaperLib.Probability.BrownianMotion.Integrated
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Papers.arxiv_2601_00284.SimulationModels
public import Papers.arxiv_2601_00284.UniversalApproximation
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax

/-!
# Spatial Innovation Covariance Kernels and Joint FAR(1) Non-Vacuity

Formalizes Brownian sheet, integrated Brownian sheet (`ProbabilityTheory.integratedBrownian`),
and Matérn (`Real.maternCorrelation`, `Real.maternSpectralDensity`) covariance kernels on
$[0, 1]^d$, plus the concrete infinite-dimensional Gaussian FAR(1) witness `witnessFAR1`
(`spectral_NN.tex`, Section 5, lines 912–946, 972–973; Assumptions 2.1, 3.1, and 3.3).
Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2601_00284

open MeasureTheory ProbabilityTheory Complex Filter
open scoped InnerProductSpace ENNReal NNReal Topology BigOperators

/-! ### Section 1: Unit-Cube Kernel Integration and Non-Negative Definiteness Helpers -/
private abbrev Euc (d : ℕ) := EuclideanDomain d
private noncomputable abbrev μQ (d : ℕ) := qMeasure (unitCubeDomain d)
private noncomputable abbrev μQQ (d : ℕ) := (μQ d).prod (μQ d)
private abbrev IsContCubeK {d : ℕ} (K : Euc d → Euc d → ℝ) : Prop :=
  ContinuousOn (fun p ↦ K p.1 p.2) (unitCubeDomain d ×ˢ unitCubeDomain d)
private abbrev IsSymmCubeK {d : ℕ} (K : Euc d → Euc d → ℝ) : Prop :=
  ∀ u ∈ unitCubeDomain d, ∀ v ∈ unitCubeDomain d, K u v = K v u
private lemma msUC (d : ℕ) : MeasurableSet (unitCubeDomain d) := measurableSet_unitCubeDomain d
private lemma isProbQ (d : ℕ) : IsProbabilityMeasure (μQ d) :=
  isProbabilityMeasure_qMeasure_unitCubeDomain d
private lemma continuous_ofLp (d : ℕ) : Continuous (fun u : Euc d ↦ u.ofLp) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).continuous
private lemma ae_mem_unitCubeProd (d : ℕ) : ∀ᵐ p ∂(μQQ d),
    p ∈ unitCubeDomain d ×ˢ unitCubeDomain d := by
  rw [μQQ, μQ, qMeasure_def, Measure.prod_restrict]
  exact ae_restrict_mem ((msUC d).prod (msUC d))
private theorem setIntegral_unitCubeDomain_prod {d : ℕ} (g : Fin d → ℝ → ℝ) :
    ∫ x in unitCubeDomain d, (∏ i : Fin d, g i (x.ofLp i)) =
      ∏ i : Fin d, ∫ r in Set.Icc (0 : ℝ) 1, g i r := by
  let I := Set.Icc (0 : ℝ) 1; let P := Set.univ.pi fun _ : Fin d ↦ I
  have hind : Set.indicator P (fun y : Fin d → ℝ ↦ ∏ i, g i (y i)) =
      fun y ↦ ∏ i, Set.indicator I (g i) (y i) := funext fun y ↦ by
    by_cases hy : y ∈ P
    · rw [Set.indicator_of_mem hy]; exact Finset.prod_congr rfl fun i _ ↦
        (Set.indicator_of_mem (hy i trivial) _).symm
    · rw [Set.indicator_of_notMem hy]; simp only [P, Set.mem_pi, Set.mem_univ, forall_const,
        not_forall] at hy; exact (Finset.prod_eq_zero (Finset.mem_univ hy.choose)
        (Set.indicator_of_notMem hy.choose_spec _)).symm
  rw [← integral_indicator (msUC d), show Set.indicator (unitCubeDomain d) (fun x : Euc d ↦
      ∏ i, g i (x.ofLp i)) = fun x ↦ Set.indicator P (fun y ↦ ∏ i, g i (y i))
      ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm x) from funext fun x ↦ by
    rw [unitCubeDomain_def]; rfl, (PiLp.volume_preserving_ofLp (Fin d)).integral_comp'
    (g := _), hind, integral_fin_nat_prod_volume_eq_prod]
  exact Finset.prod_congr rfl fun i _ ↦ integral_indicator measurableSet_Icc
private theorem memLp_unitCubeKernel {d : ℕ} (K : Euc d → Euc d → ℝ) (hK : IsContCubeK K) :
    MemLp (fun p : Euc d × Euc d ↦ (K p.1 p.2 : ℂ)) 2 (μQQ d) := by
  have := isProbQ d; have hm := (msUC d).prod (msUC d); have hc := isCompact_unitCubeDomain d
  have hprod : μQQ d = (volume.prod volume).restrict (unitCubeDomain d ×ˢ unitCubeDomain d) :=
    by simp only [μQQ, μQ, qMeasure_def, Measure.prod_restrict]
  obtain ⟨B, hB⟩ := (hc.prod hc).exists_bound_of_continuousOn
    (Complex.continuous_ofReal.comp_continuousOn hK)
  exact MemLp.of_bound (hprod ▸ (Complex.continuous_ofReal.comp_continuousOn
    hK).aestronglyMeasurable hm) B (hprod ▸ (ae_restrict_mem hm).mono fun p hp ↦ hB p hp)
private noncomputable def unitCubeKernelL2QQ {d : ℕ} (K : Euc d → Euc d → ℝ)
    (hK : IsContCubeK K) : L2QQ (unitCubeDomain d) :=
  (memLp_unitCubeKernel K hK).toLp fun p ↦ (K p.1 p.2 : ℂ)
private theorem coeFn_unitCubeKernelL2QQ {d : ℕ} (K : Euc d → Euc d → ℝ) (hK : IsContCubeK K) :
    ⇑(unitCubeKernelL2QQ K hK) =ᵐ[μQQ d] fun p ↦ (K p.1 p.2 : ℂ) :=
  (memLp_unitCubeKernel K hK).coeFn_toLp
private lemma ae_inner_tensorKernel_unitCubeKernel {d : ℕ} (K : Euc d → Euc d → ℝ)
    (hK : IsContCubeK K) (f g : L2Q (unitCubeDomain d)) :
    (fun p : Euc d × Euc d ↦ ⟪⇑(tensorKernel f g) p, ⇑(unitCubeKernelL2QQ K hK) p⟫_ℂ) =ᵐ[μQQ d]
      fun p ↦ g p.2 * star (f p.1) * (K p.1 p.2 : ℂ) := by
  rw [tensorKernel_def]; filter_upwards [Lp.coeFn_prodMul f (star g),
    (Measure.quasiMeasurePreserving_snd (μ := μQ d) (ν := μQ d)).tendsto_ae.eventually
      (Lp.coeFn_star g), coeFn_unitCubeKernelL2QQ K hK] with p hp hsg hKp
  rw [hp, hsg, Pi.star_apply, hKp, RCLike.inner_apply, starRingEnd_apply, star_mul',
    star_star]; ring
private theorem l2Inner_kernelCLM_unitCubeKernel {d : ℕ} (K : Euc d → Euc d → ℝ)
    (hK : IsContCubeK K) (f g : L2Q (unitCubeDomain d)) : l2Inner (kernelCLM
      (unitCubeKernelL2QQ K hK) f) g = ∫ p : Euc d × Euc d, f p.2 * star (g p.1) * (K p.1 p.2 : ℂ)
      ∂(μQQ d) := by
  rw [l2Inner_kernelCLM, hsInner_def, L2.inner_def]
  exact integral_congr_ae (ae_inner_tensorKernel_unitCubeKernel K hK g f)
private theorem isSelfAdjointKernel_unitCubeKernel {d : ℕ} (K : Euc d → Euc d → ℝ)
    (hK : IsContCubeK K) (hK_symm : IsSymmCubeK K) :
    IsSelfAdjointKernel (unitCubeKernelL2QQ K hK) := by
  have := isProbQ d; rw [isSelfAdjointKernel_iff]; intro f g
  rw [l2Inner_kernelCLM_unitCubeKernel, ← star_l2Inner (kernelCLM _ g) f,
    l2Inner_kernelCLM_unitCubeKernel]
  have hint := (L2.integrable_inner (𝕜 := ℂ) (tensorKernel f g)
    (unitCubeKernelL2QQ K hK)).congr (ae_inner_tensorKernel_unitCubeKernel K hK f g)
  let c : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap; change _ = c _
  rw [← c.integral_comp_comm hint, ← integral_prod_swap (fun p : Euc d × Euc d ↦
    c (g p.2 * star (f p.1) * (K p.1 p.2 : ℂ))) (μ := μQ d) (ν := μQ d)]
  refine integral_congr_ae ((ae_mem_unitCubeProd d).mono fun p hp ↦ ?_)
  simp only [c, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
  rw [Prod.fst_swap, Prod.snd_swap, starRingEnd_apply, star_mul', star_mul', star_star,
    Complex.star_def, Complex.conj_ofReal, hK_symm p.2 hp.2 p.1 hp.1]; ring
private theorem isNonnegDefiniteKernel_of_feature {d : ℕ} {K : Euc d → Euc d → ℝ}
    (hK : IsContCubeK K) (hK_symm : IsSymmCubeK K) {W : Type*} [MeasurableSpace W] (ν : Measure W)
    [SFinite ν] (w : W → ℝ) (ψ : Euc d → W → ℂ) (C : ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hw_int : Integrable w ν) (hψ_m : Measurable (Function.uncurry ψ)) (hψ_bd : ∀ u ∈
      unitCubeDomain d, ∀ x, ‖ψ u x‖ ≤ C) (hK_eq : ∀ u ∈ unitCubeDomain d, ∀ v ∈ unitCubeDomain d,
      (K u v : ℂ) = ∫ x, (w x : ℂ) * (ψ u x * star (ψ v x)) ∂ν) :
    IsNonnegDefiniteKernel (unitCubeKernelL2QQ K hK) := by
  have := isProbQ d; refine ⟨isSelfAdjointKernel_unitCubeKernel K hK hK_symm, fun f ↦ ?_⟩
  have hf1 : Integrable (⇑f) (μQ d) := (Lp.memLp f).integrable one_le_two
  let G : (Euc d × Euc d) → W → ℂ := fun p x ↦ f p.2 * star (f p.1) * ((w x : ℂ) * (ψ p.1 x *
    star (ψ p.2 x))); have q1 := Measure.quasiMeasurePreserving_fst (μ := μQQ d) (ν := ν)
  have hG_m : AEStronglyMeasurable (Function.uncurry G) ((μQQ d).prod ν) :=
    have fm := Lp.aestronglyMeasurable f
    have q2 := Measure.quasiMeasurePreserving_snd (μ := μQQ d) (ν := ν)
    have hψ (g : (Euc d × Euc d) × W → Euc d) (hg : Measurable g) :=
      (hψ_m.comp (hg.prodMk measurable_snd)).aestronglyMeasurable
    ((fm.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd.comp q1)).mul
      (continuous_star.comp_aestronglyMeasurable (fm.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst.comp q1)))).mul (((Complex.continuous_ofReal
      |>.comp_aestronglyMeasurable hw_int.aestronglyMeasurable).comp_quasiMeasurePreserving
      q2).mul ((hψ _ (measurable_fst.comp measurable_fst)).mul
      (continuous_star.comp_aestronglyMeasurable (hψ _ (measurable_snd.comp measurable_fst)))))
  have hG_i : Integrable (Function.uncurry G) ((μQQ d).prod ν) := by
    refine ((hf1.norm.mul_prod hf1.norm).mul_prod (hw_int.const_mul (max C 0 ^ 2))).mono' hG_m
      ((q1.tendsto_ae.eventually (ae_mem_unitCubeProd d)).mono fun z hz ↦ ?_)
    have hmul : ‖ψ z.1.1 z.2‖ * ‖ψ z.1.2 z.2‖ ≤ max C 0 ^ 2 :=
      (mul_le_mul ((hψ_bd _ hz.1 z.2).trans (le_max_left _ 0)) ((hψ_bd _ hz.2 z.2).trans
        (le_max_left _ 0)) (norm_nonneg _) (le_max_right _ _)).trans_eq (sq _).symm
    simp only [Function.uncurry, G, norm_mul, norm_star, Complex.norm_real]
    rw [Real.norm_of_nonneg (hw0 z.2), mul_comm ‖f z.1.2‖ ‖f z.1.1‖, mul_comm (w z.2) _]
    gcongr; exact hw0 z.2
  let c : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hrhs (x : W) : (∫ p, G p x ∂(μQQ d)) =
      ((w x * ‖∫ v, f v * star (ψ v x) ∂(μQ d)‖ ^ 2 : ℝ) : ℂ) := by
    have hv : Integrable (fun v ↦ f v * star (ψ v x)) (μQ d) :=
      (hf1.norm.mul_const (max C 0)).mono' ((Lp.aestronglyMeasurable f).mul
        (continuous_star.measurable.comp (hψ_m.comp (measurable_id.prodMk
          measurable_const))).aestronglyMeasurable) ((ae_restrict_mem (msUC d)).mono fun v hv ↦ by
        rw [norm_mul, norm_star]; exact mul_le_mul_of_nonneg_left
          ((hψ_bd v hv x).trans (le_max_left _ _)) (norm_nonneg _))
    have hc : (∫ u, star (f u) * ψ u x ∂(μQ d)) = star (∫ v, f v * star (ψ v x) ∂(μQ d)) := by
      change _ = c _; rw [← c.integral_comp_comm hv]
      exact integral_congr_ae (Eventually.of_forall fun u ↦ by simp [c])
    rw [show (fun p : Euc d × Euc d ↦ G p x) = fun p ↦ (w x : ℂ) * ((star (f p.1) * ψ p.1 x) *
        (f p.2 * star (ψ p.2 x))) from funext fun p ↦ by dsimp only [G]; ring, integral_const_mul,
      μQQ, integral_prod_mul (fun u ↦ star (f u) * ψ u x) (fun v ↦ f v * star (ψ v x)), hc,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  rw [l2Inner_kernelCLM_unitCubeKernel, integral_congr_ae ((ae_mem_unitCubeProd d).mono fun p hp ↦
      by rw [hK_eq p.1 hp.1 p.2 hp.2, ← integral_const_mul]), integral_integral_swap hG_i,
    integral_congr_ae (Eventually.of_forall hrhs), ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (hG_i.integral_prod_right.congr
      (Eventually.of_forall hrhs))]
  simp only [Complex.reCLM_apply, Complex.ofReal_re]
  exact integral_nonneg fun x ↦ mul_nonneg (hw0 x) (sq_nonneg _)
private theorem isNonnegDefiniteKernel_prod_feature {d : ℕ} {K : Euc d → Euc d → ℝ}
    (hK : IsContCubeK K) (hK_symm : IsSymmCubeK K) (φ : ℝ → ℝ → ℝ)
    (hφ_m : Measurable (Function.uncurry φ)) (hφ_bd : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈
      Set.Icc (0 : ℝ) 1, |φ a r| ≤ 1) (hK_eq : ∀ u ∈ unitCubeDomain d, ∀ v ∈ unitCubeDomain d,
      K u v = ∏ i : Fin d, ∫ r in Set.Icc (0 : ℝ) 1, φ (u.ofLp i) r * φ (v.ofLp i) r) :
    IsNonnegDefiniteKernel (unitCubeKernelL2QQ K hK) := by
  classical
  have := isProbQ d; let ψ : Euc d → Euc d → ℂ := fun u x ↦
    if x ∈ unitCubeDomain d then ((∏ i : Fin d, φ (u.ofLp i) (x.ofLp i) : ℝ) : ℂ) else 0
  let cd (g : (Euc d × Euc d) → Euc d) (hg : Continuous g) (i : Fin d) :=
    ((continuous_apply i).comp ((continuous_ofLp d).comp hg)).measurable
  have hψ_m : Measurable (Function.uncurry ψ) := Measurable.ite ((msUC d).preimage measurable_snd)
    (Complex.continuous_ofReal.measurable.comp (Finset.measurable_prod Finset.univ fun i _ ↦
      hφ_m.comp ((cd _ continuous_fst i).prodMk (cd _ continuous_snd i)))) measurable_const
  have hψ_bd : ∀ u ∈ unitCubeDomain d, ∀ x, ‖ψ u x‖ ≤ 1 := fun u hu x ↦ by
    dsimp only [ψ]; split_ifs with hx
    · rw [Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]; exact Finset.prod_le_one₀
        (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hφ_bd _ (mem_unitCubeDomain_iff.mp hu i) _
        (mem_unitCubeDomain_iff.mp hx i)
    · simp
  refine isNonnegDefiniteKernel_of_feature hK hK_symm (μQ d) (fun _ ↦ 1) ψ 1
    (fun _ ↦ zero_le_one) (integrable_const 1) hψ_m hψ_bd fun u hu v hv ↦ ?_
  have hae : ∀ᵐ x ∂(μQ d), ((1 : ℝ) : ℂ) * (ψ u x * star (ψ v x)) = ((∏ i : Fin d,
      φ (u.ofLp i) (x.ofLp i) * φ (v.ofLp i) (x.ofLp i) : ℝ) : ℂ) := (ae_restrict_mem
    (msUC d)).mono fun x hx ↦ by simp only [ψ, ite_eq_left_iff.mpr fun h ↦ (h hx).elim,
      Complex.ofReal_one, one_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Finset.prod_mul_distrib]
  rw [integral_congr_ae hae, integral_complex_ofReal, Complex.ofReal_inj, μQ, qMeasure_def,
    setIntegral_unitCubeDomain_prod (fun i r ↦ φ (u.ofLp i) r * φ (v.ofLp i) r),
    hK_eq u hu v hv]
private theorem norm_unitCubeKernelL2QQ_pos {d : ℕ} {K : Euc d → Euc d → ℝ} (hK : IsContCubeK K)
    (hmid : 0 < K (WithLp.toLp 2 fun _ ↦ 1 / 2) (WithLp.toLp 2 fun _ ↦ 1 / 2)) :
    0 < ‖unitCubeKernelL2QQ K hK‖ := by
  refine norm_pos_iff.mpr fun hL0 ↦ ?_; let u₀ : Euc d := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  have hbu {u : Euc d} (hu : dist u u₀ < 1 / 2) : u ∈ unitCubeDomain d :=
    mem_unitCubeDomain_iff.mpr fun i ↦ by
      have hi : |u.ofLp i - 1 / 2| < 1 / 2 :=
        (PiLp.norm_apply_le (u - u₀) i).trans_lt (by simpa [dist_eq_norm] using hu)
      rcases abs_sub_lt_iff.mp hi with ⟨h1, h2⟩; constructor <;> linarith
  have hbp : Metric.ball (u₀, u₀) (1 / 2) ⊆ unitCubeDomain d ×ˢ unitCubeDomain d := fun _ hp ↦
    ⟨hbu (lt_of_le_of_lt (le_max_left _ _) hp), hbu (lt_of_le_of_lt (le_max_right _ _) hp)⟩
  obtain ⟨r, hr0, hrs⟩ := Metric.mem_nhds_iff.mp (((hK (u₀, u₀) (hbp (Metric.mem_ball_self
    (by norm_num)))).continuousAt (Filter.mem_of_superset (Metric.ball_mem_nhds (u₀, u₀)
    (by norm_num)) hbp)).preimage_mem_nhds (Ioi_mem_nhds hmid))
  have hae := coeFn_unitCubeKernelL2QQ K hK; rw [hL0] at hae
  exact (by
    rw [μQQ, μQ, qMeasure_def, Measure.prod_restrict, Measure.restrict_apply' ((msUC d).prod
      (msUC d)), Set.inter_eq_left.mpr ((Metric.ball_subset_ball (min_le_right _ _)).trans hbp)]
    exact Metric.isOpen_ball.measure_pos _ (Metric.nonempty_ball.mpr (lt_min hr0 (by norm_num)))
    : 0 < μQQ d (Metric.ball (u₀, u₀) (min r (1 / 2)))).ne' (measure_mono_null
    (fun p hp ↦ Complex.ofReal_ne_zero.mpr (hrs ((Metric.ball_subset_ball (min_le_left _ _)) hp
      )).ne') (ae_iff.mp (hae.symm.trans (Lp.coeFn_zero ℂ 2 (μQQ d)))))

/-! ### Section 2: Brownian Sheet Covariance Kernel -/
/-- **Brownian sheet covariance kernel** (`spectral_NN.tex`, line 940):
$c_0^Z(u, v) = \prod_{i=1}^d \min(u_i, v_i)$. -/
noncomputable def brownianSheetCov (d : ℕ) (u v : EuclideanDomain d) : ℝ :=
  ∏ i : Fin d, min (u.ofLp i) (v.ofLp i)
@[simp] theorem brownianSheetCov_apply (d : ℕ) (u v : EuclideanDomain d) :
    brownianSheetCov d u v = ∏ i : Fin d, min (u.ofLp i) (v.ofLp i) := by
  dsimp only [brownianSheetCov]
theorem brownianSheetCov_def (d : ℕ) :
    brownianSheetCov d = fun u v ↦ ∏ i : Fin d, min (u.ofLp i) (v.ofLp i) := by ext; simp
theorem brownianSheetCov_symm (d : ℕ) (u v : EuclideanDomain d) :
    brownianSheetCov d u v = brownianSheetCov d v u := by
  simp only [brownianSheetCov_apply]; exact Finset.prod_congr rfl fun i _ ↦ min_comm _ _
theorem continuous_brownianSheetCov (d : ℕ) : Continuous (fun p : EuclideanDomain d ×
    EuclideanDomain d ↦ brownianSheetCov d p.1 p.2) := by
  simp_rw [brownianSheetCov_apply]; fun_prop
/-- Canonical $L^2([0, 1]^d \times [0, 1]^d)$ element representing `brownianSheetCov d`. -/
noncomputable def brownianSheetKernelL2QQ (d : ℕ) : L2QQ (unitCubeDomain d) :=
  unitCubeKernelL2QQ (brownianSheetCov d) (continuous_brownianSheetCov d).continuousOn
theorem coeFn_brownianSheetKernelL2QQ (d : ℕ) : ⇑(brownianSheetKernelL2QQ d) =ᵐ[
    (qMeasure (unitCubeDomain d)).prod (qMeasure (unitCubeDomain d))]
    fun p ↦ (brownianSheetCov d p.1 p.2 : ℂ) := coeFn_unitCubeKernelL2QQ _ _
private theorem isCovarianceKernel_brownianSheetCov_aux (d : ℕ) : IsCovarianceKernel
    (fun u v : unitCubeDomain d ↦ brownianSheetCov d u.1 v.1) := fun I ↦ by
  simp only [brownianSheetCov_apply]; exact TauCeti.posSemidef_schur_finset_prod
    (𝕜 := ℝ) (s := Finset.univ) fun i _ ↦ (isCovarianceKernel_min.comp fun u :
      unitCubeDomain d ↦ ⟨u.1.ofLp i, (mem_unitCubeDomain_iff.mp u.2 i).1⟩) I

/-- The Brownian sheet kernel on $[0, 1]^d$ is a positive-semidefinite covariance kernel. -/
theorem isCovarianceKernel_brownianSheetCov (d : ℕ) : IsCovarianceKernel
    (fun u v : unitCubeDomain d ↦ brownianSheetCov d u.1 v.1) := by
  intro I
  have hpsd := isCovarianceKernel_brownianSheetCov_aux d I
  exact hpsd
/-- The Brownian sheet $L^2([0, 1]^d \times [0, 1]^d)$ kernel is non-negative definite. -/
theorem isNonnegDefiniteKernel_brownianSheetKernel (d : ℕ) :
    IsNonnegDefiniteKernel (brownianSheetKernelL2QQ d) := by
  refine isNonnegDefiniteKernel_prod_feature (continuous_brownianSheetCov d).continuousOn
    (fun u _ v _ ↦ brownianSheetCov_symm d u v) (fun a r ↦ if r ≤ a then 1 else 0)
    (Measurable.ite (isClosed_le continuous_snd continuous_fst).measurableSet measurable_const
      measurable_const) (fun a _ r _ ↦ by split_ifs <;> norm_num) fun u hu v hv ↦ ?_
  rw [brownianSheetCov_apply]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  let m := min (u.ofLp i) (v.ofLp i); have hu' := mem_unitCubeDomain_iff.mp hu i
  rw [show (fun r : ℝ ↦ (if r ≤ u.ofLp i then (1 : ℝ) else 0) * if r ≤ v.ofLp i then 1 else 0) =
      Set.indicator (Set.Iic m) (fun _ ↦ 1) from funext fun r ↦ (by
        split_ifs with h1 h2 <;> simp [m, le_min_iff, *]),
    setIntegral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
    show Set.Icc (0 : ℝ) 1 ∩ Set.Iic m = Set.Icc 0 m from Set.ext fun r ↦
      ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans ((min_le_left _ _).trans hu'.2)⟩, h.2⟩⟩,
    Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal
      (le_min hu'.1 (mem_unitCubeDomain_iff.mp hv i).1)]
theorem norm_brownianSheetKernelL2QQ_pos (d : ℕ) : 0 < ‖brownianSheetKernelL2QQ d‖ :=
  norm_unitCubeKernelL2QQ_pos (continuous_brownianSheetCov d).continuousOn <| by simp

/-! ### Section 3: Integrated Brownian Sheet Covariance Kernel -/
/-- 1D integrated Brownian motion covariance kernel (`spectral_NN.tex`, lines 941–942):
$c_{\mathrm{ibm}}(u, v) = \frac{1}{6} \min(u, v)^2 (3\max(u, v) - \min(u, v))$. -/
noncomputable def integratedBrownianCov1D (u v : ℝ) : ℝ :=
  (min u v) ^ 2 * (3 * max u v - min u v) / 6
@[simp] theorem integratedBrownianCov1D_apply (u v : ℝ) : integratedBrownianCov1D u v =
    (min u v) ^ 2 * (3 * max u v - min u v) / 6 := by dsimp only [integratedBrownianCov1D]
theorem integratedBrownianCov1D_def : integratedBrownianCov1D = fun u v ↦
    (min u v) ^ 2 * (3 * max u v - min u v) / 6 := by ext; simp
theorem integratedBrownianCov1D_symm (u v : ℝ) : integratedBrownianCov1D u v =
    integratedBrownianCov1D v u := by simp [min_comm, max_comm]
theorem continuous_integratedBrownianCov1D : Continuous (fun p : ℝ × ℝ ↦
    integratedBrownianCov1D p.1 p.2) := by simp only [integratedBrownianCov1D_apply]; fun_prop
private lemma integral_quad_zero_to (a b c u : ℝ) :
    ∫ r in (0 : ℝ)..u, (a + b * r + c * r ^ 2) = a * u + b * u ^ 2 / 2 + c * u ^ 3 / 3 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ a * x + b * x ^ 2 / 2 +
    c * x ^ 3 / 3) (fun r _ ↦ ((((hasDerivAt_id r).const_mul a).add (((hasDerivAt_pow 2
      r).const_mul b).div_const 2)).add (((hasDerivAt_pow 3 r).const_mul c).div_const
      3)).congr_deriv (by ring)) (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring
private lemma intervalIntegral_min_of_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (∫ s in (0 : ℝ)..u, ∫ t in (0 : ℝ)..v, min s t) = u ^ 2 * (3 * v - u) / 6 := by
  have hinner (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) u) :
      (∫ t in (0 : ℝ)..v, min s t) = 0 + v * s + (-1 / 2) * s ^ 2 := by
    rw [Set.uIcc_of_le hu] at hs; have hc : Continuous (fun t : ℝ ↦ min s t) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 s)
        (hc.intervalIntegrable s v), intervalIntegral.integral_congr (g := fun t ↦ t)
        fun t ht ↦ min_eq_right (Set.uIcc_of_le hs.1 ▸ ht).2, intervalIntegral.integral_congr
        (g := fun _ ↦ s) fun t ht ↦ min_eq_left (Set.uIcc_of_le (hs.2.trans huv) ▸ ht).1,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [intervalIntegral.integral_congr hinner, integral_quad_zero_to]; ring
/-- Double-integral characterization (`spectral_NN.tex`, line 941):
$c_{\mathrm{ibm}}(u, v) = \int_0^u \int_0^v \min(s, t)\,dt\,ds$ for $u, v \ge 0$. -/
theorem integratedBrownianCov1D_eq_double_integral {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    integratedBrownianCov1D u v = ∫ s in (0 : ℝ)..u, ∫ t in (0 : ℝ)..v, min s t := by
  rcases le_total u v with huv | hvu
  · rw [integratedBrownianCov1D_apply, min_eq_left huv, max_eq_right huv,
      intervalIntegral_min_of_le hu huv]
  · rw [show (∫ s in (0 : ℝ)..u, ∫ t in (0 : ℝ)..v, min s t) =
        ∫ t in (0 : ℝ)..v, ∫ s in (0 : ℝ)..u, min t s from by
      simp_rw [intervalIntegral.integral_of_le hu, intervalIntegral.integral_of_le hv]
      rw [MeasureTheory.integral_integral_swap (by
        rw [Measure.prod_restrict]
        exact ((continuous_fst.min continuous_snd).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))]
      exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦
        setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ min_comm s t,
      integratedBrownianCov1D_apply, min_eq_right hvu, max_eq_left hvu,
      intervalIntegral_min_of_le hv hvu]
/-- Connection to `PaperLib.Probability.BrownianMotion.Integrated`. -/
theorem integratedBrownianCov1D_eq_covariance_integratedBrownian {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (s t : ℝ≥0) : integratedBrownianCov1D s t =
      cov[integratedBrownian B s, integratedBrownian B t; P] :=
  (hB.covariance_integratedBrownian s t).symm
/-- Piecewise closed form (`spectral_NN.tex`, commented line 942):
$c_{\mathrm{ibm}}(u, v) = \frac{u^2}{2}\left(v - \frac{u}{3}\right)$ for $u \le v$. -/
theorem integratedBrownianCov1D_eq_piecewise {u v : ℝ} (huv : u ≤ v) :
    integratedBrownianCov1D u v = (u ^ 2 / 2) * (v - u / 3) := by
  rw [integratedBrownianCov1D_apply, min_eq_left huv, max_eq_right huv]; ring
/-- **Integrated Brownian sheet covariance kernel** (`spectral_NN.tex`, line 941):
$c_0^Z(u, v) = \prod_{i=1}^d c_{\mathrm{ibm}}(u_i, v_i)$. -/
noncomputable def integratedBrownianSheetCov (d : ℕ) (u v : EuclideanDomain d) : ℝ :=
  ∏ i : Fin d, integratedBrownianCov1D (u.ofLp i) (v.ofLp i)
@[simp] theorem integratedBrownianSheetCov_apply (d : ℕ) (u v : EuclideanDomain d) :
    integratedBrownianSheetCov d u v =
      ∏ i : Fin d, integratedBrownianCov1D (u.ofLp i) (v.ofLp i) := by
  dsimp only [integratedBrownianSheetCov]
theorem integratedBrownianSheetCov_def (d : ℕ) : integratedBrownianSheetCov d = fun u v ↦
    ∏ i : Fin d, integratedBrownianCov1D (u.ofLp i) (v.ofLp i) := by ext; simp
theorem integratedBrownianSheetCov_symm (d : ℕ) (u v : EuclideanDomain d) :
    integratedBrownianSheetCov d u v = integratedBrownianSheetCov d v u :=
  Finset.prod_congr rfl fun _ _ ↦ integratedBrownianCov1D_symm _ _
theorem continuous_integratedBrownianSheetCov (d : ℕ) : Continuous
    (fun p : EuclideanDomain d × EuclideanDomain d ↦ integratedBrownianSheetCov d p.1 p.2) := by
  simp_rw [integratedBrownianSheetCov_apply, integratedBrownianCov1D_apply]; fun_prop
/-- Canonical $L^2([0, 1]^d \times [0, 1]^d)$ element representing
`integratedBrownianSheetCov d`. -/
noncomputable def integratedBrownianSheetKernelL2QQ (d : ℕ) : L2QQ (unitCubeDomain d) :=
  unitCubeKernelL2QQ (integratedBrownianSheetCov d)
    (continuous_integratedBrownianSheetCov d).continuousOn
theorem coeFn_integratedBrownianSheetKernelL2QQ (d : ℕ) : ⇑(integratedBrownianSheetKernelL2QQ d)
    =ᵐ[(qMeasure (unitCubeDomain d)).prod (qMeasure (unitCubeDomain d))] fun p ↦
    (integratedBrownianSheetCov d p.1 p.2 : ℂ) := coeFn_unitCubeKernelL2QQ _ _
/-- The integrated Brownian sheet kernel on $[0, 1]^d$ is a positive-semidefinite covariance
kernel via `exists_gluedWiener_integratedBrownian_witness` and Schur products. -/
theorem isCovarianceKernel_integratedBrownianSheetCov (d : ℕ) : IsCovarianceKernel
    (fun u v : unitCubeDomain d ↦ integratedBrownianSheetCov d u.1 v.1) := fun I ↦ by
  have hcov : IsCovarianceKernel (fun s t : ℝ≥0 ↦ integratedBrownianCov1D s t) := by
    simpa only [← (exists_gluedWiener_integratedBrownian_witness).2.2.2.1,
      integratedBrownianCov1D_apply] using isCovarianceKernel_covariance stdWienerInfinitePi
        fun t ↦ isBrownianReal_gluedWienerProcess.memLp_integratedBrownian t
  simp only [integratedBrownianSheetCov_apply]; exact TauCeti.posSemidef_schur_finset_prod
    (𝕜 := ℝ) (s := Finset.univ) fun i _ ↦ (hcov.comp fun u : unitCubeDomain d ↦
      ⟨u.1.ofLp i, (mem_unitCubeDomain_iff.mp u.2 i).1⟩) I
private lemma integral_posPart_mul_posPart_of_le {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (huv : u ≤ v) : ∫ r in Set.Icc (0 : ℝ) 1, max (u - r) 0 * max (v - r) 0 =
      integratedBrownianCov1D u v := by
  have hc : Continuous (fun r : ℝ ↦ max (u - r) 0 * max (v - r) 0) := by fun_prop
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 u)
      (hc.intervalIntegrable u 1), intervalIntegral.integral_congr
      (g := fun r ↦ u * v + (-(u + v)) * r + 1 * r ^ 2) fun r hr ↦ by
      rw [Set.uIcc_of_le hu0] at hr
      rw [max_eq_left (sub_nonneg.mpr hr.2), max_eq_left (sub_nonneg.mpr (hr.2.trans huv))]; ring,
    intervalIntegral.integral_congr (a := u) (b := 1) (g := fun _ ↦ 0) fun r hr ↦ by
      rw [Set.uIcc_of_le hu1] at hr; rw [max_eq_right (sub_nonpos.mpr hr.1), zero_mul],
    intervalIntegral.integral_zero, add_zero, integral_quad_zero_to,
    integratedBrownianCov1D_eq_piecewise huv]; ring
/-- The integrated Brownian sheet $L^2([0, 1]^d \times [0, 1]^d)$ kernel is non-negative
definite via the truncated-linear feature $\psi_d(u, x) = \prod_i \max(u_i - x_i, 0)$. -/
theorem isNonnegDefiniteKernel_integratedBrownianSheetKernel (d : ℕ) :
    IsNonnegDefiniteKernel (integratedBrownianSheetKernelL2QQ d) := by
  refine isNonnegDefiniteKernel_prod_feature (continuous_integratedBrownianSheetCov d
    ).continuousOn (fun u _ v _ ↦ integratedBrownianSheetCov_symm d u v) (fun a r ↦ max (a - r) 0)
    (by fun_prop) (fun a ha r hr ↦ abs_le.mpr ⟨by linarith [le_max_right (a - r) 0],
      max_le (by linarith [ha.2, hr.1]) zero_le_one⟩) fun u hu v hv ↦ ?_
  rw [integratedBrownianSheetCov_apply]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases le_total (u.ofLp i) (v.ofLp i) with huv | hvu
  · exact (integral_posPart_mul_posPart_of_le (mem_unitCubeDomain_iff.mp hu i).1
      (mem_unitCubeDomain_iff.mp hu i).2 huv).symm
  · rw [integratedBrownianCov1D_symm, ← integral_posPart_mul_posPart_of_le
      (mem_unitCubeDomain_iff.mp hv i).1 (mem_unitCubeDomain_iff.mp hv i).2 hvu]
    exact setIntegral_congr_fun measurableSet_Icc fun r _ ↦ mul_comm _ _
theorem norm_integratedBrownianSheetKernelL2QQ_pos (d : ℕ) :
    0 < ‖integratedBrownianSheetKernelL2QQ d‖ := norm_unitCubeKernelL2QQ_pos _ <| by
  simp only [integratedBrownianSheetCov_apply, integratedBrownianCov1D_apply]; norm_num

/-! ### Section 4: Matérn Covariance Kernel -/
/-- **Matérn covariance kernel** (`spectral_NN.tex`, line 943):
$c_0^Z(u, v) = \frac{2^{1-\nu}}{\Gamma(\nu)} (\sqrt{2\nu}\|u - v\|_d)^\nu
K_\nu(\sqrt{2\nu}\|u - v\|_d)$. -/
noncomputable def maternCov (d : ℕ) (ν : ℝ) (u v : EuclideanDomain d) : ℝ :=
  Real.maternCorrelation ν (Real.sqrt (2 * ν)) (u - v)
@[simp] theorem maternCov_apply (d : ℕ) (ν : ℝ) (u v : EuclideanDomain d) : maternCov d ν u v =
    Real.maternCorrelation ν (Real.sqrt (2 * ν)) (u - v) := by dsimp only [maternCov]
theorem maternCov_def (d : ℕ) (ν : ℝ) : maternCov d ν = fun u v ↦
    Real.maternCorrelation ν (Real.sqrt (2 * ν)) (u - v) := by ext; simp
theorem maternCov_symm (d : ℕ) (ν : ℝ) (u v : EuclideanDomain d) :
    maternCov d ν u v = maternCov d ν v u := by
  rw [maternCov_apply, maternCov_apply, ← neg_sub u v, Real.maternCorrelation_neg]
theorem maternCov_of_ne (d : ℕ) (ν : ℝ) {u v : EuclideanDomain d} (huv : u ≠ v) :
    maternCov d ν u v = (2 ^ (1 - ν) / Real.Gamma ν) *
      (Real.sqrt (2 * ν) * ‖u - v‖) ^ ν * Real.besselK ν (Real.sqrt (2 * ν) * ‖u - v‖) := by
  rw [maternCov_apply]; exact Real.maternCorrelation_of_ne_zero ν _ (sub_ne_zero.mpr huv)
theorem continuous_maternCov (d : ℕ) {ν : ℝ} (hν : 0 < ν) :
    Continuous (fun p : EuclideanDomain d × EuclideanDomain d ↦ maternCov d ν p.1 p.2) := by
  simp_rw [maternCov_apply]; exact (Real.continuous_maternCorrelation hν
    (Real.sqrt_pos.mpr (by positivity))).comp (continuous_fst.sub continuous_snd)
/-- Canonical $L^2([0, 1]^d \times [0, 1]^d)$ element representing `maternCov d ν`. -/
noncomputable def maternKernelL2QQ (d : ℕ) {ν : ℝ} (hν : 0 < ν) : L2QQ (unitCubeDomain d) :=
  unitCubeKernelL2QQ (maternCov d ν) (continuous_maternCov d hν).continuousOn
theorem coeFn_maternKernelL2QQ (d : ℕ) {ν : ℝ} (hν : 0 < ν) : ⇑(maternKernelL2QQ d hν) =ᵐ[
    (qMeasure (unitCubeDomain d)).prod (qMeasure (unitCubeDomain d))]
    fun p ↦ (maternCov d ν p.1 p.2 : ℂ) := coeFn_unitCubeKernelL2QQ _ _
/-- The Matérn kernel on $[0, 1]^d$ is a positive-semidefinite covariance kernel for $\nu > 0$. -/
theorem isCovarianceKernel_maternCov (d : ℕ) {ν : ℝ} (hν : 0 < ν) :
    IsCovarianceKernel (fun u v : unitCubeDomain d ↦ maternCov d ν u.1 v.1) := fun I ↦ by
  have hpd := Real.isPositiveDefiniteSub_maternCorrelation (E := EuclideanDomain d) hν
    (a := Real.sqrt (2 * ν)) (Real.sqrt_pos.mpr (by positivity))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j ↦ by
    simp only [Matrix.of_apply, star_trivial, maternCov_symm]) fun c ↦
    (RCLike.ofReal_nonneg (K := ℂ)).mp ?_
  have hsum := hpd.sum_nonneg (fun i : I ↦ (c i : ℂ)) (fun i : I ↦ i.1.1)
  rwa [show (∑ i : I, ∑ j : I, (c i : ℂ) * starRingEnd ℂ (c j : ℂ) *
      (Real.maternCorrelation ν (Real.sqrt (2 * ν)) (i.1.1 - j.1.1) : ℂ)) =
      ((dotProduct (star c) (Matrix.mulVec (Matrix.of fun i j : I ↦
        maternCov d ν i.1.1 j.1.1) c) : ℝ) : ℂ) from by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum, Complex.conj_ofReal, maternCov_apply]; push_cast
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring] at hsum
/-- The Matérn $L^2([0, 1]^d \times [0, 1]^d)$ kernel is non-negative definite via Bochner's
Fourier spectral representation against `Real.maternSpectralDensity`. -/
theorem isNonnegDefiniteKernel_maternKernel (d : ℕ) {ν : ℝ} (hν : 0 < ν) :
    IsNonnegDefiniteKernel (maternKernelL2QQ d hν) := by
  let a := Real.sqrt (2 * ν); have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  refine isNonnegDefiniteKernel_of_feature (continuous_maternCov d hν).continuousOn
    (fun u _ v _ ↦ maternCov_symm d ν u v) volume (Real.maternSpectralDensity d ν a)
    (fun u ω ↦ Complex.exp ((⟪ω, u⟫_ℝ : ℂ) * Complex.I)) 1
    (fun ω ↦ (Real.maternSpectralDensity_pos d hν ha ω).le) (by
      simpa only [finrank_euclideanSpace_fin] using
        Real.integrable_maternSpectralDensity (E := Euc d) hν ha)
    ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_snd.inner continuous_fst)).mul continuous_const)).measurable)
    (fun _ _ ω ↦ by rw [Complex.norm_exp_ofReal_mul_I]) fun u _ v _ ↦ ?_
  rw [maternCov_apply,
    ← Real.integral_cexp_inner_mul_maternSpectralDensity_euclideanSpace d hν ha (u - v)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_); dsimp only
  rw [show star (Complex.exp ((⟪ω, v⟫_ℝ : ℂ) * Complex.I)) = Complex.exp
    (-((⟪ω, v⟫_ℝ : ℂ) * Complex.I)) from by rw [RCLike.star_def, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I]; congr 1; ring, ← Complex.exp_add, inner_sub_right,
    Complex.ofReal_sub, sub_mul, sub_eq_add_neg, mul_comm]
theorem norm_maternKernelL2QQ_pos (d : ℕ) {ν : ℝ} (hν : 0 < ν) : 0 < ‖maternKernelL2QQ d hν‖ :=
  norm_unitCubeKernelL2QQ_pos _ <| by simp [maternCov_apply, Real.maternCorrelation_zero]

/-! ### Section 5: Concrete Infinite-Dimensional Gaussian FAR(1) Joint Non-Vacuity Witness -/
/-- Scalar orthonormal cosine mode $e_0(x) = 1$, $e_{m+1}(x) = \sqrt{2} \cos((m+1)\pi x)$. -/
noncomputable def cosineModeFun (m : ℕ) (x : ℝ) : ℝ :=
  if m = 0 then 1 else Real.sqrt 2 * Real.cos ((m : ℝ) * Real.pi * x)
@[simp] theorem cosineModeFun_apply (m : ℕ) (x : ℝ) : cosineModeFun m x =
    if m = 0 then 1 else Real.sqrt 2 * Real.cos ((m : ℝ) * Real.pi * x) := by
  dsimp only [cosineModeFun]
theorem cosineModeFun_def (m : ℕ) : cosineModeFun m = fun x ↦
    if m = 0 then 1 else Real.sqrt 2 * Real.cos ((m : ℝ) * Real.pi * x) := by ext; simp
private theorem memLp_cosineMode (m : ℕ) :
    MemLp (fun u : Euc 1 ↦ (cosineModeFun m (u.ofLp 0) : ℂ)) 2 (μQ 1) := by
  have := isProbQ 1; have h0 := (continuous_apply 0).comp (continuous_ofLp 1)
  have hcont : Continuous (fun u : Euc 1 ↦ (cosineModeFun m (u.ofLp 0) : ℂ)) := by
    simp only [cosineModeFun_apply]; split_ifs <;> fun_prop
  refine MemLp.of_bound hcont.aestronglyMeasurable (Real.sqrt 2) (Eventually.of_forall fun u ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, cosineModeFun_apply]; split_ifs
  · rw [abs_one]; exact Real.one_le_sqrt.mpr (by norm_num)
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _)
/-- Orthonormal cosine basis element $e_m \in L^2([0, 1])$. -/
noncomputable def cosineMode (m : ℕ) : L2Q (unitCubeDomain 1) :=
  (memLp_cosineMode m).toLp (fun u : EuclideanDomain 1 ↦ (cosineModeFun m (u.ofLp 0) : ℂ))
theorem coeFn_cosineMode (m : ℕ) : ⇑(cosineMode m) =ᵐ[qMeasure (unitCubeDomain 1)]
    fun u ↦ (cosineModeFun m (u.ofLp 0) : ℂ) := (memLp_cosineMode m).coeFn_toLp
theorem star_cosineMode (m : ℕ) : star (cosineMode m) = cosineMode m := by
  rw [Lp.ext_iff]; filter_upwards [Lp.coeFn_star (cosineMode m), coeFn_cosineMode m] with u h1 h2
  rw [h1, Pi.star_apply, h2, Complex.star_def, Complex.conj_ofReal]
private lemma intervalIntegral_cos_int_mul_pi {k : ℤ} (hk : k ≠ 0) :
    ∫ r in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * r) = 0 := by
  have hsub := intervalIntegral.integral_comp_mul_left Real.cos (a := (0 : ℝ)) (b := 1)
    (mul_ne_zero (Int.cast_ne_zero.mpr hk) Real.pi_ne_zero)
  simp only [mul_zero, mul_one, smul_eq_mul, integral_cos, Real.sin_int_mul_pi, Real.sin_zero,
    sub_self, mul_zero] at hsub; simpa only [mul_assoc] using hsub
theorem orthonormal_cosineMode : Orthonormal ℂ cosineMode := by
  rw [orthonormal_iff_ite]; intro m n
  have hprod := setIntegral_unitCubeDomain_prod (d := 1)
    (fun _ r ↦ cosineModeFun m r * cosineModeFun n r); simp only [Fin.prod_univ_one] at hprod
  have h0k {k : ℕ} (hk : k ≠ 0) :
      ∫ r in (0 : ℝ)..1, cosineModeFun 0 r * cosineModeFun k r = 0 := by
    rw [show (fun r ↦ cosineModeFun 0 r * cosineModeFun k r) = fun r ↦ Real.sqrt 2 *
        Real.cos (((k : ℤ) : ℝ) * Real.pi * r) from funext fun r ↦ by simp [hk],
      intervalIntegral.integral_const_mul,
      intervalIntegral_cos_int_mul_pi (Int.natCast_ne_zero.mpr hk), mul_zero]
  have hint_real : ∫ r in (0 : ℝ)..1, cosineModeFun m r * cosineModeFun n r =
      if m = n then 1 else 0 := by
    rcases eq_or_ne m 0 with rfl | hm <;> rcases eq_or_ne n 0 with rfl | hn
    · simp [cosineModeFun_apply]
    · rw [h0k hn, ite_eq_right_iff.mpr fun h ↦ (hn h.symm).elim]
    · simp_rw [mul_comm (cosineModeFun m _)]
      rw [h0k hm, ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
    · rw [show (fun r : ℝ ↦ cosineModeFun m r * cosineModeFun n r) = fun r ↦ Real.cos ((((m : ℤ)
            - n : ℤ) : ℝ) * Real.pi * r) + Real.cos ((((m : ℤ) + n : ℤ) : ℝ) * Real.pi * r)
          from funext fun r ↦ by simp only [cosineModeFun_apply, hm, hn, ↓reduceIte]; rw [
            mul_mul_mul_comm, Real.mul_self_sqrt zero_le_two, ← mul_assoc,
            Real.two_mul_cos_mul_cos]; push_cast; ring_nf,
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral_cos_int_mul_pi (by omega : (m : ℤ) + n ≠ 0), add_zero]
      rcases eq_or_ne m n with rfl | hmn; · simp
      · rw [intervalIntegral_cos_int_mul_pi (by omega : (m : ℤ) - n ≠ 0),
          ite_eq_right_iff.mpr fun h ↦ (hmn h).elim]
  rw [L2.inner_def, integral_congr_ae (by
      filter_upwards [coeFn_cosineMode m, coeFn_cosineMode n] with u hm hn
      rw [hm, hn, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]),
    integral_complex_ofReal, qMeasure_def, hprod, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, hint_real]; split_ifs <;> simp
private lemma norm_smul_cosineMode (r : ℝ) (m : ℕ) : ‖(r : ℂ) • cosineMode m‖ = |r| := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, orthonormal_cosineMode.1 m, mul_one]
private lemma norm_tensorKernel_cosineMode (m n : ℕ) :
    ‖tensorKernel (cosineMode m) (cosineMode n)‖ = 1 := by
  rw [norm_tensorKernel, orthonormal_cosineMode.1 m, orthonormal_cosineMode.1 n, mul_one]
/-- $L^2([0, 1])$ is infinite-dimensional. -/
theorem infiniteDimensional_L2Q_unitCubeOne : ¬ FiniteDimensional ℂ (L2Q (unitCubeDomain 1)) := by
  intro _; let N := Module.finrank ℂ (L2Q (unitCubeDomain 1)) + 1
  have hle : N ≤ Module.finrank ℂ (L2Q (unitCubeDomain 1)) := by simpa [Fintype.card_fin] using
    (orthonormal_cosineMode.linearIndependent.comp _ Fin.val_injective).fintype_card_le_finrank
  omega
/-- Diagonal Gaussian white-noise covariance kernel on $\mathbb{Z} \times \mathbb{N}$ with
modal variances $\sigma_m^2 = 4^{-m}$. -/
noncomputable def witnessCovKernel (p q : ℤ × ℕ) : ℝ := if p = q then (4 : ℝ)⁻¹ ^ p.2 else 0
@[simp] theorem witnessCovKernel_apply (p q : ℤ × ℕ) :
    witnessCovKernel p q = if p = q then (4 : ℝ)⁻¹ ^ p.2 else 0 := by
  dsimp only [witnessCovKernel]
theorem witnessCovKernel_def : witnessCovKernel =
    fun p q : ℤ × ℕ ↦ if p = q then (4 : ℝ)⁻¹ ^ p.2 else 0 := by ext; simp
theorem isCovarianceKernel_witnessCovKernel : IsCovarianceKernel witnessCovKernel := fun I ↦ by
  rw [show (Matrix.of fun i j : I ↦ witnessCovKernel i j) = Matrix.diagonal fun i : I ↦
    (4 : ℝ)⁻¹ ^ i.1.2 from Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [hij]]
  exact Matrix.PosSemidef.diagonal fun _ ↦ by positivity
/-- Canonical Gaussian product probability measure on $\Omega = (\mathbb{Z} \times \mathbb{N} \to
\mathbb{R})$ with zero mean and diagonal covariance `witnessCovKernel`. -/
noncomputable def witnessMeasure : Measure (ℤ × ℕ → ℝ) :=
  ProbabilityTheory.gaussianProcessLaw (fun _ ↦ 0) witnessCovKernel
    isCovarianceKernel_witnessCovKernel
theorem witnessMeasure_def : witnessMeasure = ProbabilityTheory.gaussianProcessLaw (fun _ ↦ 0)
    witnessCovKernel isCovarianceKernel_witnessCovKernel := by dsimp only [witnessMeasure]
scoped instance instIsProbabilityMeasureWitnessMeasure :
    IsProbabilityMeasure witnessMeasure := by
  rw [witnessMeasure_def]; infer_instance
private abbrev ΩW := ℤ × ℕ → ℝ
private noncomputable abbrev μW := witnessMeasure
private noncomputable abbrev L2Q1 := L2Q (unitCubeDomain 1)
private noncomputable abbrev L2QQ1 := L2QQ (unitCubeDomain 1)
private noncomputable def witnessModeMap (m : ℕ) : ℝ →L[ℝ] L2Q1 :=
  (ContinuousLinearMap.smulRight (.id ℝ ℂ) (cosineMode m)).comp Complex.ofRealCLM
private lemma memLp_witnessCoord (p : ℤ × ℕ) : MemLp (fun ω : ΩW ↦ ω p) 2 μW :=
  (hasLaw_eval_gaussianProcessLaw (fun _ ↦ 0) witnessCovKernel
    isCovarianceKernel_witnessCovKernel p).memLp (memLp_id_gaussianReal 2)
private lemma integral_witnessCoord (p : ℤ × ℕ) : ∫ ω : ΩW, ω p ∂μW = 0 :=
  integral_eval_gaussianProcessLaw (fun _ ↦ 0) _ isCovarianceKernel_witnessCovKernel p
private lemma integral_witnessCoord_mul (p q : ℤ × ℕ) :
    ∫ ω : ΩW, ω p * ω q ∂μW = witnessCovKernel p q := by
  simpa only [← witnessMeasure_def, covariance, integral_witnessCoord, sub_zero] using
    covariance_eval_gaussianProcessLaw (fun _ ↦ 0) _ isCovarianceKernel_witnessCovKernel p q
private lemma integral_sq_witnessCoord (p : ℤ × ℕ) : ∫ ω : ΩW, ω p ^ 2 ∂μW = (4 : ℝ)⁻¹ ^ p.2 := by
  simpa only [sq, witnessCovKernel_apply, ↓reduceIte] using integral_witnessCoord_mul p p
private lemma half_pow_sq (m : ℕ) : ((2 : ℝ)⁻¹ ^ m) ^ 2 = (4 : ℝ)⁻¹ ^ m := by
  rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
private lemma integral_abs_mul_le_of_sq {f g : ΩW → ℝ} (hf : MemLp f 2 μW) (hg : MemLp g 2 μW)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hf2 : ∫ ω, f ω ^ 2 ∂μW = r ^ 2)
    (hg2 : ∫ ω, g ω ^ 2 ∂μW = s ^ 2) : ∫ ω, |f ω * g ω| ∂μW ≤ r * s := by
  have hle : ∫ ω, 2 * (r * s) * |f ω * g ω| ∂μW ≤
      ∫ ω, s ^ 2 * f ω ^ 2 + r ^ 2 * g ω ^ 2 ∂μW :=
    integral_mono ((hf.integrable_mul hg).abs.const_mul _) ((hf.integrable_sq.const_mul _).add
      (hg.integrable_sq.const_mul _)) fun ω ↦ by
      rw [abs_mul]; nlinarith [sq_nonneg (s * |f ω| - r * |g ω|), sq_abs (f ω), sq_abs (g ω)]
  rw [integral_const_mul, integral_add (hf.integrable_sq.const_mul _)
    (hg.integrable_sq.const_mul _), integral_const_mul, integral_const_mul, hf2, hg2] at hle
  exact le_of_mul_le_mul_left (hle.trans_eq (by ring)) (by positivity)
private lemma integral_abs_witnessCoord_le (t : ℤ) (m : ℕ) :
    ∫ ω : ΩW, |ω (t, m)| ∂μW ≤ (2 : ℝ)⁻¹ ^ m := by
  simpa only [mul_one] using integral_abs_mul_le_of_sq (memLp_witnessCoord (t, m))
    (memLp_const (1 : ℝ)) (by positivity) one_pos ((integral_sq_witnessCoord (t, m)).trans
      (half_pow_sq m).symm) (by simp [Measure.real, IsProbabilityMeasure.measure_univ])
private lemma tsum_lintegral_enorm_ne_top {ι E : Type*} [NormedAddCommGroup E] {f : ι → ΩW → E}
    {b : ι → ℝ} (hb0 : ∀ i, 0 ≤ b i) (hbs : Summable b) (hf : ∀ i, Integrable (f i) μW)
    (hle : ∀ i, ∫ ω, ‖f i ω‖ ∂μW ≤ b i) : ∑' i, ∫⁻ ω, ‖f i ω‖ₑ ∂μW ≠ ∞ :=
  ne_top_of_le_ne_top
    (by rw [← ENNReal.ofReal_tsum_of_nonneg hb0 hbs]; exact ENNReal.ofReal_ne_top)
    (tsum_le_tsum fun i ↦ ofReal_integral_norm_eq_lintegral_eNorm (hf i) ▸
      ENNReal.ofReal_le_ofReal (hle i))
private lemma hae_summable_abs_witnessCoord (t : ℤ) :
    ∀ᵐ ω ∂μW, Summable (fun m : ℕ ↦ |ω (t, m)|) := by
  have hm (m : ℕ) := (measurable_pi_apply (t, m)).aestronglyMeasurable (μ := μW)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun m ↦ (hm m).eNorm) (by
    rw [lintegral_tsum fun m ↦ (hm m).eNorm]
    exact tsum_lintegral_enorm_ne_top (b := fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) (fun _ ↦ by positivity)
      (by simpa only [one_div] using summable_geometric_two) (fun m ↦
        (memLp_witnessCoord (t, m)).integrable one_le_two) fun m ↦ by
        simpa only [Real.norm_eq_abs] using integral_abs_witnessCoord_le t m)] with ω hω
  have hc : (fun m : ℕ ↦ ((|ω (t, m)|.toNNReal : ℝ≥0) : ℝ≥0∞)) = fun m ↦ ‖ω (t, m)‖ₑ :=
    funext fun m ↦ by rw [← Real.norm_eq_abs, ← ofReal_norm, ENNReal.ofReal]
  exact (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp
    (hc ▸ hω.ne))).congr fun m ↦ Real.coe_toNNReal _ (abs_nonneg _)
private lemma hae_sum_witnessWhiteNoiseField (t : ℤ) :
    ∀ᵐ ω ∂μW, Summable (fun m : ℕ ↦ (ω (t, m) : ℂ) • cosineMode m) :=
  (hae_summable_abs_witnessCoord t).mono fun _ h ↦
    (h.congr fun m ↦ (norm_smul_cosineMode _ m).symm).of_norm
private noncomputable def witnessModeL2 (t : ℤ) (m : ℕ) : Lp L2Q1 2 μW :=
  ((witnessModeMap m).comp_memLp' (memLp_witnessCoord (t, m))).toLp
    (fun ω ↦ (ω (t, m) : ℂ) • cosineMode m)
private lemma coeFn_witnessModeL2 (t : ℤ) (m : ℕ) :
    ⇑(witnessModeL2 t m) =ᵐ[μW] fun ω ↦ (ω (t, m) : ℂ) • cosineMode m :=
  ((witnessModeMap m).comp_memLp' (memLp_witnessCoord (t, m))).coeFn_toLp
private lemma norm_witnessModeL2 (t : ℤ) (m : ℕ) : ‖witnessModeL2 t m‖ = (2 : ℝ)⁻¹ ^ m :=
  (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp <| by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_congr_ae ((coeFn_witnessModeL2 t m
      ).mono fun ω hω ↦ by rw [hω, real_inner_self_eq_norm_sq, norm_smul_cosineMode, sq_abs]),
      integral_sq_witnessCoord, half_pow_sq]
private noncomputable def witnessWhiteNoiseL2 (t : ℤ) : Lp L2Q1 2 μW := ∑' m, witnessModeL2 t m
private lemma witnessWhiteNoiseField_ae_eq (t : ℤ) :
    (fun ω : ΩW ↦ ∑' m : ℕ, (ω (t, m) : ℂ) • cosineMode m) =ᵐ[μW] ⇑(witnessWhiteNoiseL2 t) := by
  have hsum : HasSum (witnessModeL2 t) (witnessWhiteNoiseL2 t) := Summable.hasSum <|
    .of_norm_bounded summable_geometric_two fun m ↦ by rw [norm_witnessModeL2, one_div]
  let S : ℕ → Lp L2Q1 2 μW := fun N ↦ ∑ m ∈ Finset.range N, witnessModeL2 t m
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hsum.tendsto_sum_nat).exists_seq_tendsto_ae
  have hS_coe (N : ℕ) :
      ⇑(S N) =ᵐ[μW] fun ω ↦ ∑ m ∈ Finset.range N, (ω (t, m) : ℂ) • cosineMode m := by
    induction N with
    | zero => filter_upwards [Lp.coeFn_zero L2Q1 2 μW] with ω hω
              rw [show S 0 = 0 from Finset.sum_range_zero _, hω]; simp
    | succ N ih =>
      filter_upwards [ih, Lp.coeFn_add (S N) (witnessModeL2 t N), coeFn_witnessModeL2 t N] with
        ω h1 h2 h3; simp only [S, Finset.sum_range_succ, h2, Pi.add_apply, h1, h3]
  filter_upwards [hae_sum_witnessWhiteNoiseField t, hφ_ae, ae_all_iff.mpr hS_coe] with ω hs hl hS
  exact tendsto_nhds_unique ((hs.hasSum.tendsto_sum_nat.comp hφ_mono.tendsto_atTop).congr
    fun i ↦ (hS (φ i)).symm) hl
private lemma tensorKernel_tsum_tsum {u v : ℕ → L2Q1}
    (hu : Summable fun m ↦ ‖u m‖) (hv : Summable fun n ↦ ‖v n‖) :
    tensorKernel (∑' m, u m) (∑' n, v n) = ∑' p : ℕ × ℕ, tensorKernel (u p.1) (v p.2) := by
  let P := MeasureTheory.Lp.prodMulL (𝕜 := ℂ) (μ := μQ 1) (ν := μQ 1)
  have hML : tensorKernel (∑' m, u m) (∑' n, v n) = ∑' m, tensorKernel (u m) (∑' n, v n) := by
    have happ (x : L2Q1) : P.flip (star (∑' n, v n)) x = tensorKernel x (∑' n, v n) := by
      rw [ContinuousLinearMap.flip_apply, MeasureTheory.Lp.prodMulL_apply, tensorKernel_def]
    simpa only [happ] using (P.flip (star (∑' n, v n))).map_tsum hu.of_norm
  have hMR (m : ℕ) : tensorKernel (u m) (∑' n, v n) = ∑' n, tensorKernel (u m) (v n) := by
    rw [tensorKernel_def, ← MeasureTheory.Lp.prodMulL_apply (𝕜 := ℂ) (μ := μQ 1) (ν := μQ 1)]
    have hst : Summable fun n ↦ (starL' ℝ (A := L2Q1)) (v n) :=
      (starL' ℝ (A := L2Q1)).toContinuousLinearMap.summable hv.of_norm
    change (P (u m)) ((starL' ℝ (A := L2Q1)) (∑' n, v n)) = _
    rw [(starL' ℝ (A := L2Q1)).map_tsum, (P (u m)).map_tsum hst]
    exact tsum_congr fun n ↦ by rw [MeasureTheory.Lp.prodMulL_apply, tensorKernel_def]; rfl
  have hprod : Summable (fun p : ℕ × ℕ ↦ tensorKernel (u p.1) (v p.2)) :=
    ((hu.mul_of_nonneg hv (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr fun p ↦
      (norm_tensorKernel _ _).symm).of_norm
  rw [hML]; simp_rw [hMR]; exact (hprod.tsum_prod' fun m ↦ hprod.comp_injective
    fun _ _ h ↦ (Prod.mk.inj h).2).symm

/-- Concrete infinite-dimensional mean-zero real-valued Gaussian white-noise innovation process
$Z_t(\omega) = \sum_{m=0}^\infty \omega(t, m) e_m$ on $L^2([0, 1])$. -/
noncomputable def witnessWhiteNoise :
    L2QProcess (unitCubeDomain 1) (ℤ × ℕ → ℝ) witnessMeasure where
  X t ω := ∑' m : ℕ, (ω (t, m) : ℂ) • cosineMode m
  memLp_X t := (Lp.memLp (witnessWhiteNoiseL2 t)).ae_eq (witnessWhiteNoiseField_ae_eq t).symm
  mean := 0
  integral_X t := by
    have hi (m : ℕ) := (memLp_witnessCoord (t, m)).integrable one_le_two
    change ∫ ω, ∑' m : ℕ, witnessModeMap m (ω (t, m)) ∂μW = 0
    rw [MeasureTheory.integral_tsum
      (fun m ↦ (witnessModeMap m).continuous.comp_aestronglyMeasurable
        (measurable_pi_apply (t, m)).aestronglyMeasurable)
      (tsum_lintegral_enorm_ne_top (b := fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) (fun _ ↦ by positivity)
        (by simpa only [one_div] using summable_geometric_two)
        (fun m ↦ (witnessModeMap m).integrable_comp (hi m)) fun m ↦ by
          simpa only [show ∀ ω : ΩW, ‖witnessModeMap m (ω (t, m))‖ = |ω (t, m)| from fun ω ↦
            norm_smul_cosineMode _ m] using integral_abs_witnessCoord_le t m)]
    simp_rw [fun m ↦ (witnessModeMap m).integral_comp_comm (hi m), integral_witnessCoord,
      map_zero, tsum_zero]
  autocov h := if h = 0 then
    ∑' m : ℕ, ((4 : ℝ)⁻¹ ^ m : ℂ) • tensorKernel (cosineMode m) (cosineMode m) else 0
  autocov_eq_integral t h := by
    let T (p : ℕ × ℕ) := tensorKernel (cosineMode p.1) (cosineMode p.2)
    let L (p : ℕ × ℕ) : ℝ →L[ℝ] L2QQ1 :=
      (ContinuousLinearMap.smulRight (.id ℝ ℂ) (T p)).comp Complex.ofRealCLM
    let F : ℕ × ℕ → ΩW → L2QQ1 := fun p ω ↦ L p (ω (t + h, p.1) * ω (t, p.2))
    have hi (p : ℕ × ℕ) : Integrable (fun ω : ΩW ↦ ω (t + h, p.1) * ω (t, p.2)) μW := by
      simpa only [Pi.mul_def] using (memLp_witnessCoord _).integrable_mul (memLp_witnessCoord _)
    have hsum_geom : Summable (fun p : ℕ × ℕ ↦ (2 : ℝ)⁻¹ ^ p.1 * (2 : ℝ)⁻¹ ^ p.2) := by
      simpa only [one_div] using Summable.mul_of_nonneg summable_geometric_two
        summable_geometric_two (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    have hF_sum := tsum_lintegral_enorm_ne_top (f := F) (fun _ ↦ by positivity) hsum_geom
      (fun p ↦ (L p).integrable_comp (hi p)) fun p ↦ by
      have heq (ω : ΩW) : ‖F p ω‖ = |ω (t + h, p.1) * ω (t, p.2)| := by
        change ‖((ω (t + h, p.1) * ω (t, p.2) : ℝ) : ℂ) • T p‖ = _
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_tensorKernel_cosineMode, mul_one]
      simpa only [heq] using integral_abs_mul_le_of_sq (memLp_witnessCoord (t + h, p.1))
        (memLp_witnessCoord (t, p.2)) (by positivity) (by positivity)
        ((integral_sq_witnessCoord _).trans (half_pow_sq _).symm)
        ((integral_sq_witnessCoord _).trans (half_pow_sq _).symm)
    have hae_eq : (fun ω ↦ tensorKernel (∑' m, (ω (t + h, m) : ℂ) • cosineMode m)
          (∑' n, (ω (t, n) : ℂ) • cosineMode n)) =ᵐ[μW] fun ω ↦ ∑' p : ℕ × ℕ, F p ω := by
      filter_upwards [hae_summable_abs_witnessCoord (t + h), hae_summable_abs_witnessCoord t]
        with ω h1 h2
      rw [tensorKernel_tsum_tsum (h1.congr fun m ↦ (norm_smul_cosineMode _ m).symm)
        (h2.congr fun n ↦ (norm_smul_cosineMode _ n).symm)]
      exact tsum_congr fun p ↦ by
        rw [tensorKernel_smul_left, tensorKernel_smul_right, smul_smul, Complex.star_def,
          Complex.conj_ofReal, ← Complex.ofReal_mul]; rfl
    simp only [sub_zero]; rw [integral_congr_ae hae_eq, MeasureTheory.integral_tsum (f := F)
      (fun p ↦ (L p).continuous.comp_aestronglyMeasurable ((measurable_pi_apply (t + h, p.1)).mul
        (measurable_pi_apply (t, p.2))).aestronglyMeasurable) hF_sum]
    simp_rw [show ∀ p : ℕ × ℕ, ∫ ω, F p ω ∂μW =
        ((witnessCovKernel (t + h, p.1) (t, p.2) : ℝ) : ℂ) • T p from fun p ↦ by
      rw [(L p).integral_comp_comm (hi p), integral_witnessCoord_mul]; rfl]
    by_cases hh : h = 0
    · subst hh; simp only [add_zero, witnessCovKernel_apply, ↓reduceIte, Prod.mk.injEq, true_and]
      have hss : Summable fun p : ℕ × ℕ ↦
          ((if p.1 = p.2 then (4 : ℝ)⁻¹ ^ p.1 else 0 : ℝ) : ℂ) • T p :=
        .of_norm_bounded hsum_geom fun p ↦ by
          rw [norm_smul, Complex.norm_real, norm_tensorKernel_cosineMode, mul_one]
          split_ifs with h12
          · rw [h12, Real.norm_of_nonneg (by positivity), ← mul_pow]; norm_num
          · rw [norm_zero]; positivity
      rw [hss.tsum_prod' fun m ↦ hss.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2]
      exact (tsum_congr fun m ↦ by rw [show (fun n ↦ ((if m = n then (4 : ℝ)⁻¹ ^ m else 0 : ℝ) :
        ℂ) • T (m, n)) = fun n ↦ if n = m then ((4 : ℝ)⁻¹ ^ m : ℂ) • T (m, m) else 0 from
        funext fun n ↦ by split_ifs <;> simp_all, tsum_ite_eq]).symm
    · simp [hh]
  integrable_tensorKernel t h := by
    let P := MeasureTheory.Lp.prodMulL (𝕜 := ℂ) (μ := μQ 1) (ν := μQ 1)
    have hm (s : ℤ) :=
      (Lp.memLp (witnessWhiteNoiseL2 s)).ae_eq (witnessWhiteNoiseField_ae_eq s).symm
    have hprod : Continuous (fun p : L2Q1 × L2Q1 ↦ tensorKernel p.1 p.2) := by
      rw [show (fun p : L2Q1 × L2Q1 ↦ tensorKernel p.1 p.2) = fun p ↦ P p.1 (star p.2) from
        funext fun p ↦ by rw [MeasureTheory.Lp.prodMulL_apply, tensorKernel_def]]
      exact P.continuous₂.comp₂ continuous_fst (continuous_star.comp continuous_snd)
    simp only [sub_zero]; exact ((hm (t + h)).norm.integrable_mul (hm t).norm).mono'
      (hprod.comp_aestronglyMeasurable ((hm (t + h)).aestronglyMeasurable.prodMk
        (hm t).aestronglyMeasurable)) (Eventually.of_forall fun ω ↦ by simp [norm_tensorKernel])
theorem witnessWhiteNoise_mean : witnessWhiteNoise.mean = 0 := by dsimp only [witnessWhiteNoise]
theorem witnessWhiteNoise_X_apply (t : ℤ) (ω : ℤ × ℕ → ℝ) : witnessWhiteNoise.X t ω =
    ∑' m : ℕ, (ω (t, m) : ℂ) • cosineMode m := by dsimp only [witnessWhiteNoise]
theorem witnessWhiteNoise_autocov_apply (h : ℤ) : autocovKernel witnessWhiteNoise h =
    if h = 0 then ∑' m : ℕ, ((4 : ℝ)⁻¹ ^ m : ℂ) • tensorKernel (cosineMode m) (cosineMode m)
    else 0 := by rw [autocovKernel_def]; dsimp only [witnessWhiteNoise]
theorem isMeanZeroWeaklyStationary_witnessWhiteNoise :
    IsMeanZeroWeaklyStationary witnessWhiteNoise := witnessWhiteNoise_mean
theorem isRealValuedProcess_witnessWhiteNoise : IsRealValuedProcess witnessWhiteNoise :=
  fun t ω ↦ by
    rw [witnessWhiteNoise_X_apply]; change (starL' ℝ (A := L2Q1)) _ = _
    rw [(starL' ℝ (A := L2Q1)).map_tsum]; exact tsum_congr fun m ↦ (star_smul _ _).trans (by
      rw [Complex.star_def, Complex.conj_ofReal, star_cosineMode])
theorem isWhiteNoiseProcess_witnessWhiteNoise : IsWhiteNoiseProcess witnessWhiteNoise := by
  rw [isWhiteNoiseProcess_iff]; exact ⟨isMeanZeroWeaklyStationary_witnessWhiteNoise, fun h hh ↦ by
    rw [witnessWhiteNoise_autocov_apply, ite_eq_right_iff.mpr fun heq ↦ (hh heq).elim]⟩
theorem hasSum_autocovKernel_witnessWhiteNoise_zero :
    HasSum (fun m : ℕ ↦ ((4 : ℝ)⁻¹ ^ m : ℂ) • tensorKernel (cosineMode m) (cosineMode m))
      (autocovKernel witnessWhiteNoise 0) := by
  rw [witnessWhiteNoise_autocov_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  exact Summable.hasSum (.of_norm_bounded (summable_geometric_of_lt_one (by positivity)
    (by norm_num : (4 : ℝ)⁻¹ < 1)) fun m ↦ by rw [norm_smul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), norm_tensorKernel_cosineMode, mul_one])

/-- Concrete infinite-dimensional Gaussian FAR(1) process on $[0, 1]$:
$X_t = \gamma X_{t-1} + Z_t$ with $|\gamma| < 1$ driven by `witnessWhiteNoise`. -/
noncomputable def witnessFAR1 (γ : ℝ) (hγ : |γ| < 1) :
    L2QProcess (unitCubeDomain 1) (ℤ × ℕ → ℝ) witnessMeasure :=
  far1Process witnessWhiteNoise isWhiteNoiseProcess_witnessWhiteNoise hγ
theorem witnessFAR1_def (γ : ℝ) (hγ : |γ| < 1) : witnessFAR1 γ hγ = far1Process
    witnessWhiteNoise isWhiteNoiseProcess_witnessWhiteNoise hγ := by dsimp only [witnessFAR1]
private theorem autocovOp_witnessWhiteNoise_zero_cosineMode (k : ℕ) :
    autocovOp witnessWhiteNoise 0 (cosineMode k) = ((4 : ℝ)⁻¹ ^ k : ℂ) • cosineMode k := by
  refine ((hasSum_autocovKernel_witnessWhiteNoise_zero.mapL (kernelCLMMap
    (Q := unitCubeDomain 1))).mapL (ContinuousLinearMap.apply ℂ L2Q1 (cosineMode k))).unique
    ((hasSum_ite_eq k (((4 : ℝ)⁻¹ ^ k : ℂ) • cosineMode k)).congr_fun fun j ↦ ?_)
  simp only [ContinuousLinearMap.apply_apply, kernelCLMMap_apply, kernelCLM_smul, smul_apply,
    kernelCLM_tensorKernel]
  rcases eq_or_ne j k with rfl | hjk; · simp [l2Inner_self, orthonormal_cosineMode.1 j]
  · simp [hjk, l2Inner_def, orthonormal_cosineMode.2 hjk]
private theorem one_add_sq_sub_two_cos_pos {γ : ℝ} (hγ : |γ| < 1) (θ : ℝ) :
    0 < 1 + γ ^ 2 - 2 * γ * Real.cos θ := by
  have h1 : γ * Real.cos θ ≤ |γ| := (le_abs_self _).trans <|
    (abs_mul γ (Real.cos θ)).symm ▸ mul_le_of_le_one_right (abs_nonneg γ) (Real.abs_cos_le_one θ)
  nlinarith [sq_pos_of_pos (sub_pos.mpr hγ), sq_abs γ]
/-- Every singular value $\sigma_m(F^X(\theta))$ of the concrete Gaussian FAR(1) spectral density
operator is strictly positive at every frequency $\theta \in \mathbb{R}$ and mode $m \in
\mathbb{N}$ (in particular $F^X(\theta)$ has infinite rank everywhere). -/
theorem singularValue_spectralDensityOp_witnessFAR1_pos {γ : ℝ} (hγ : |γ| < 1) (θ : ℝ) (m : ℕ) :
    0 < ((spectralDensityOp (witnessFAR1 γ hγ) θ).singularValue m : ℝ) := by
  let c := (2 * Real.pi * (1 + γ ^ 2 - 2 * γ * Real.cos θ))⁻¹; let lam : ℕ → ℝ := fun k ↦
    c * (4 : ℝ)⁻¹ ^ k; have hc_pos : 0 < c := inv_pos.mpr (mul_pos (mul_pos two_pos
    Real.pi_pos) (one_add_sq_sub_two_cos_pos hγ θ))
  have hlam_pos (k : ℕ) : 0 < lam k := mul_pos hc_pos (by positivity)
  let v : Fin (m + 1) → L2Q1 := fun i ↦ cosineMode i.1; have hv_orth : Orthonormal ℂ v :=
    orthonormal_cosineMode.comp _ Fin.val_injective
  have hpair (b : Fin (m + 1) → ℂ) : Pairwise fun i j ↦ ⟪b i • v i, b j • v j⟫_ℂ = 0 :=
    fun i j hij ↦ by simp [inner_smul_left, inner_smul_right, hv_orth.2 hij]
  refine (hlam_pos m).trans_le <| (spectralDensityOp (witnessFAR1 γ hγ) θ
    ).le_singularValue_of_linearIndependent hv_orth.linearIndependent (c := lam m) fun x hx ↦ ?_
  obtain ⟨a, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.mp hx
  have hTx : spectralDensityOp (witnessFAR1 γ hγ) θ (∑ i, a i • v i) =
      ∑ i, (a i * (lam i.1 : ℂ)) • v i := by
    simp only [map_sum, map_smul]; exact Finset.sum_congr rfl fun i _ ↦ (by
      rw [witnessFAR1_def, spectralDensityOp_far1Process, smul_apply,
        autocovOp_witnessWhiteNoise_zero_cosineMode, smul_smul, smul_smul]
      congr 1; dsimp only [c, lam]; push_cast; ring)
  refine (pow_le_pow_iff_left₀ (mul_nonneg (hlam_pos m).le (norm_nonneg _)) (norm_nonneg _)
    two_ne_zero).mp ?_
  rw [mul_pow, hTx,
    TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero ((hpair a).set_pairwise _),
    TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero
      ((hpair fun i ↦ a i * (lam i.1 : ℂ)).set_pairwise _), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ by
    rw [norm_smul, norm_smul, hv_orth.1 i, mul_one, mul_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hlam_pos i.1).le]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hlam_pos m).le (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_of_lt_succ i.2)) hc_pos.le) 2)
      (sq_nonneg _)).trans_eq (by ring)
/-- Positive total $L^2$ variance `0 < varianceL2Q (witnessFAR1 γ hγ)`. -/
theorem varianceL2Q_witnessFAR1_pos {γ : ℝ} (hγ : |γ| < 1) :
    0 < varianceL2Q (witnessFAR1 γ hγ) := by
  let P := witnessFAR1 γ hγ; have h0 : IsMeanZeroWeaklyStationary P :=
    isMeanZeroWeaklyStationary_far1Process _ _ hγ
  have hP0 : l2Inner (autocovOp P 0 (cosineMode 0)) (cosineMode 0) =
      (((1 - γ ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [show P = witnessFAR1 γ hγ from rfl, witnessFAR1_def, autocovOp_far1Process]
    simp only [Int.natAbs_zero, pow_zero, one_div, smul_apply,
      autocovOp_witnessWhiteNoise_zero_cosineMode, l2Inner_smul_left, l2Inner_self,
      orthonormal_cosineMode.1 0, Complex.ofReal_one, one_pow, mul_one]
  refine lt_of_le_of_ne (by rw [varianceL2Q_def]; exact integral_nonneg fun _ ↦ sq_nonneg _)
    fun hzero ↦ ?_
  have hX0 : (fun ω ↦ ‖P.X 0 ω‖ ^ 2) =ᵐ[witnessMeasure] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (integrable_norm_sq_X P 0)).mp (by rw [show witnessFAR1 γ hγ = P from rfl,
      varianceL2Q_def, show P.mean = 0 from h0] at hzero; simpa only [sub_zero] using hzero.symm)
  rw [l2Inner_autocovOp_eq_integral_of_mean_zero h0 0 0 (cosineMode 0) (cosineMode 0),
    integral_congr_ae (show (fun ω ↦ l2Inner (P.X (0 + 0) ω) (cosineMode 0) * l2Inner
      (cosineMode 0) (P.X 0 ω)) =ᵐ[witnessMeasure] fun _ ↦ 0 from hX0.mono fun ω hω ↦ by
      simp [norm_eq_zero.mp (sq_eq_zero_iff.mp hω)]), integral_zero] at hP0
  exact inv_ne_zero (by nlinarith [abs_nonneg γ, sq_abs γ]) (Complex.ofReal_eq_zero.mp hP0.symm)
/-- Modal coordinates of `witnessWhiteNoise` are centered real Gaussian random variables with
variance $4^{-m}$. -/
theorem hasGaussianLaw_cosineMode_witnessWhiteNoise (t : ℤ) (m : ℕ) :
    HasGaussianLaw (fun ω ↦ (l2Inner (witnessWhiteNoise.X t ω) (cosineMode m)).re)
      witnessMeasure := by
  refine ((hasLaw_eval_gaussianProcessLaw (fun _ ↦ 0) witnessCovKernel
    isCovarianceKernel_witnessCovKernel (t, m)).congr ?_).hasGaussianLaw
  filter_upwards [hae_sum_witnessWhiteNoiseField t] with ω hsum
  have hcoord : l2Inner (witnessWhiteNoise.X t ω) (cosineMode m) = (ω (t, m) : ℂ) := by
    rw [witnessWhiteNoise_X_apply, l2Inner_def]
    refine ((innerSL ℂ (cosineMode m)).hasSum hsum.hasSum).unique ((hasSum_ite_eq m
      (ω (t, m) : ℂ)).congr_fun fun k ↦ ?_)
    change ⟪cosineMode m, (ω (t, k) : ℂ) • cosineMode k⟫_ℂ = _; rw [inner_smul_right]
    rcases eq_or_ne k m with rfl | hkm; · simp [orthonormal_cosineMode.1 k]
    · simp [hkm, orthonormal_cosineMode.2 (Ne.symm hkm)]
  rw [hcoord, Complex.ofReal_re]
/-- **Joint Intended-Domain Non-Vacuity Witness** (`spectral_NN.tex`, lines 305–311, 550–555,
673–679, 912–946, 972–973):
`witnessFAR1 (1 / 2)` on $[0, 1]$ satisfies weak stationarity, real-valuedness, Assumption 2.1
(`SummableAutocovKernel`), Assumption 3.1 (`HasUniversalApprox` for `Real.sigmoid`), Assumption 3.3
(for $\alpha \in (0, 1]$), positive $L^2$ variance, positive singular values at
every frequency $\theta$ and mode $m$, and infinite dimensionality of $L^2([0, 1])$. -/
theorem exists_joint_nonvacuity_far1_witness :
    let Q := unitCubeDomain 1; let P := witnessFAR1 (1 / 2) (by norm_num)
    IsMeanZeroWeaklyStationary P ∧ IsRealValuedProcess P ∧ SummableAutocovKernel P ∧
      (HasUniversalApprox .sh Real.sigmoid Q ∧ HasUniversalApprox .d Real.sigmoid Q) ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) 1, Summable fun h : ℤ ↦
        (h.natAbs : ℝ) ^ α * (autocovOp P h).hilbertSchmidtNorm) ∧ 0 < varianceL2Q P ∧
      (∀ θ : ℝ, ∀ m : ℕ, 0 < ((spectralDensityOp P θ).singularValue m : ℝ)) ∧
      ¬ FiniteDimensional ℂ (L2Q Q) :=
  ⟨isMeanZeroWeaklyStationary_far1Process _ _ _,
    isRealValuedProcess_far1Process _ _ isRealValuedProcess_witnessWhiteNoise _,
    summableAutocovKernel_far1Process _ _ _,
    ⟨hasUniversalApprox_sh_sigmoid (isCompact_unitCubeDomain 1),
      hasUniversalApprox_of_sh .d (hasUniversalApprox_sh_sigmoid (isCompact_unitCubeDomain 1))⟩,
    fun _ hα ↦ summable_rpow_natAbs_mul_hilbertSchmidtNorm_far1Process _ _ _ hα.1.le,
    varianceL2Q_witnessFAR1_pos (by norm_num),
    singularValue_spectralDensityOp_witnessFAR1_pos (by norm_num),
    infiniteDimensional_L2Q_unitCubeOne⟩

end Papers.arxiv_2601_00284
