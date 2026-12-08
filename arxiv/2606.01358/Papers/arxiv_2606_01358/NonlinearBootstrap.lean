module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01358.Prerequisites.Analysis.PDE.PhononBoltzmann
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2606_01358.LocalWellPosedness
public import Papers.arxiv_2606_01358.PointwiseDecayBounds
public import Papers.arxiv_2606_01358.WeightedCollisionBounds

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2606_01358.LinearizedDuhamel
import Papers.arxiv_2606_01358.LinearizedOperatorL2
import Papers.arxiv_2606_01358.NonlinearDuhamel
import Papers.arxiv_2606_01358.PerturbationNonlinearity
import Papers.arxiv_2606_01358.PointwiseDecay

/-!
# Bootstrap Norm, Time-Convolution Estimates, and Bootstrap Inequality

Formalizes the weighted dispersion multiplier, the $\mathcal{B}_t$ bootstrap norm
(`\eqref{def:B_t norm}`), time-convolution estimates, and the closed bootstrap inequality
(`\eqref{bootstrap}`) from Section 8.5 of Pierre Germain, Joonhyun La, and Angeliki Menegaki,
*A review on the kinetic theory of oscillator chains* (`arXiv:2606.01358v1`), under standard Lean
axioms:

* `multDispLp`, `bootstrapNorm`, `bootstrapNorm_continuousOn`, `bootstrapNorm_nonneg`.
* `exists_integral_timeBracket_conv_le`: convolution bound
  $\int_0^t \langle t - s \rangle^{-p} \langle s \rangle^{-q}\,\mathrm{d}s \lesssim
  \langle t \rangle^{-p}$ for $0 < p < 1$ and $1 < q$.
* `bootstrap_inequality`: $\|g\|_{\mathcal{B}_{T_0}} \le C_0 (\|\omega^{-1/2} g_0\|_{L^\infty} +
  \|g\|_{\mathcal{B}_{T_0}}^2 + \|g\|_{\mathcal{B}_{T_0}}^3)$ uniformly in $T_0 \ge 0$.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory PhononBoltzmann NormedSpace
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2606_01358

private abbrev T := AddCircle (2 * Real.pi)
local notation "μB" => brillouinMeasure
local instance instFactTwoPiPosBootstrap : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance instFactOneLeTwoBootstrap : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma hpos_nb {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    ∀ ξ : T, 0 < β * fputDispersion ξ + γ :=
  fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ

private lemma continuous_timeBracket_nb : Continuous timeBracket := by
  rw [timeBracket_def]; fun_prop

private lemma continuous_fputLinearizedSemigroupLinf_nb (β γ : ℝ)
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    Continuous (fputLinearizedSemigroupLinf β γ hpos) :=
  continuous_iff_continuousAt.mpr fun t ↦ by
    rw [show fputLinearizedSemigroupLinf β γ hpos =
      fun r ↦ NormedSpace.exp (r • fputLinearizedOpLinf β γ hpos) from
        funext (fputLinearizedSemigroupLinf_def β γ hpos)]
    exact (hasDerivAt_exp_smul_const' (fputLinearizedOpLinf β γ hpos) t).continuousAt

/-! ### 1. Weighted Multiplier and Bootstrap Space Norm -/

section BootstrapNorm

private lemma memLp_multDisp {μ : ℝ} (hμ : 0 ≤ μ) (u : Lp ℝ ⊤ μB) :
    MemLp (fun ξ : T ↦ fputDispersion ξ ^ μ * (u : T → ℝ) ξ) ⊤ μB := by
  refine (Lp.memLp u).mono ((measurable_fputDispersion.pow_const μ).aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable u)) (Eventually.of_forall fun ξ ↦ ?_)
  have hω1 : fputDispersion ξ ^ μ ≤ 1 :=
    Real.rpow_le_one (fputDispersion_nonneg ξ) (fputDispersion_le_one ξ) hμ
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (fputDispersion_nonneg ξ) μ),
    Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) hω1

/-- Multiplication by $\omega^\mu$ ($\mu \ge 0$) as a contraction on `Lp ℝ ⊤ brillouinMeasure`. -/
def multDispLp (μ : ℝ) (hμ : 0 ≤ μ) :
    Lp ℝ ⊤ brillouinMeasure →L[ℝ] Lp ℝ ⊤ brillouinMeasure :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_multDisp hμ u).toLp _
      map_add' := fun u v ↦ by
        rw [Lp.ext_iff]
        filter_upwards [MemLp.coeFn_toLp (memLp_multDisp hμ (u + v)),
          Lp.coeFn_add ((memLp_multDisp hμ u).toLp _) ((memLp_multDisp hμ v).toLp _),
          MemLp.coeFn_toLp (memLp_multDisp hμ u), MemLp.coeFn_toLp (memLp_multDisp hμ v),
          Lp.coeFn_add u v] with ξ h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢; rw [h1, h2, h3, h4, h5, mul_add]
      map_smul' := fun c u ↦ by
        rw [Lp.ext_iff]
        filter_upwards [MemLp.coeFn_toLp (memLp_multDisp hμ (c • u)),
          Lp.coeFn_smul c ((memLp_multDisp hμ u).toLp _), MemLp.coeFn_toLp (memLp_multDisp hμ u),
          Lp.coeFn_smul c u] with ξ h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢
        rw [h1, h2, h3, h4]; ring }
    1 fun u ↦ by
      rw [one_mul]; change ‖(memLp_multDisp hμ u).toLp _‖ ≤ ‖u‖
      rw [Lp.norm_toLp, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.memLp u).eLpNorm_lt_top.ne
        (eLpNorm_mono_ae (memLp_multDisp hμ u).aestronglyMeasurable
          (Eventually.of_forall fun ξ ↦ ?_))
      have hω1 : fputDispersion ξ ^ μ ≤ 1 :=
        Real.rpow_le_one (fputDispersion_nonneg ξ) (fputDispersion_le_one ξ) hμ
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (fputDispersion_nonneg ξ) μ)]
      exact mul_le_of_le_one_left (abs_nonneg _) hω1

theorem multDispLp_coeFn {μ : ℝ} (hμ : 0 ≤ μ) (u : Lp ℝ ⊤ brillouinMeasure) :
    (multDispLp μ hμ u : AddCircle (2 * Real.pi) → ℝ) =ᵐ[brillouinMeasure]
      fun ξ ↦ fputDispersion ξ ^ μ * (u : AddCircle (2 * Real.pi) → ℝ) ξ :=
  MemLp.coeFn_toLp (memLp_multDisp hμ u)

theorem multDispLp_weightedLpLift_zero {μ : ℝ} (hμ : 0 ≤ μ) {h : AddCircle (2 * Real.pi) → ℝ}
    (hh : MemWeightedLinfty 0 h) :
    multDispLp μ hμ (weightedLpLift 0 h) = weightedLpLift (-μ) h := by
  have hhμ : MemWeightedLinfty (-μ) h := hh.mono (by linarith)
  ext1
  filter_upwards [multDispLp_coeFn hμ (weightedLpLift 0 h), coeFn_weightedLpLift hh,
    coeFn_weightedLpLift hhμ] with ξ h1 h2 h3
  rw [h1, h2, neg_zero, Real.rpow_zero, one_mul, h3, neg_neg]

theorem norm_multDispLp_eq {μ : ℝ} (hμ : 0 ≤ μ) (u : Lp ℝ ⊤ brillouinMeasure) :
    MemWeightedLinfty (-μ) (u : AddCircle (2 * Real.pi) → ℝ) ∧
      ‖multDispLp μ hμ u‖ = weightedLinftyNorm (-μ) (u : AddCircle (2 * Real.pi) → ℝ) := by
  have hmem0 : MemWeightedLinfty 0 (u : T → ℝ) :=
    (memWeightedLinfty_iff 0 _).mpr ⟨Lp.aestronglyMeasurable u, by
      simpa [weightedLinftyENorm_zero_left] using (Lp.memLp u).eLpNorm_lt_top⟩
  have hmem : MemWeightedLinfty (-μ) (u : T → ℝ) := hmem0.mono (by linarith)
  refine ⟨hmem, ?_⟩
  rw [← norm_weightedLpLift hmem]
  congr 1; ext1
  filter_upwards [multDispLp_coeFn hμ u, coeFn_weightedLpLift hmem] with ξ h1 h2
  rw [h1, h2, neg_neg]

/-- Bootstrap norm $\|g\|_{\mathcal{B}_{T_0}}$ (`\eqref{def:B_t norm}`, lines 3253–3255):
$\sup_{t \in [0, T_0]} \langle t \rangle^{2/5 - \delta} \|\omega^{1/6} g(t)\|_{L^\infty} +
\sup_{t \in [0, T_0]} \langle t \rangle^{3/5 - \delta} \|\omega^{1/2} g(t)\|_{L^\infty}$. -/
def bootstrapNorm (δ T₀ : ℝ) (g : ℝ → AddCircle (2 * Real.pi) → ℝ) : ℝ :=
  sSup ((fun t : ℝ ↦ timeBracket t ^ (2 / 5 - δ) *
      weightedLinftyNorm (-(1 / 6 : ℝ)) (g t)) '' Icc 0 T₀) +
    sSup ((fun t : ℝ ↦ timeBracket t ^ (3 / 5 - δ) *
      weightedLinftyNorm (-(1 / 2 : ℝ)) (g t)) '' Icc 0 T₀)

theorem bootstrapNorm_def (δ T₀ : ℝ) (g : ℝ → AddCircle (2 * Real.pi) → ℝ) :
    bootstrapNorm δ T₀ g =
      sSup ((fun t : ℝ ↦ timeBracket t ^ (2 / 5 - δ) *
          weightedLinftyNorm (-(1 / 6 : ℝ)) (g t)) '' Icc 0 T₀) +
        sSup ((fun t : ℝ ↦ timeBracket t ^ (3 / 5 - δ) *
          weightedLinftyNorm (-(1 / 2 : ℝ)) (g t)) '' Icc 0 T₀) := by rfl

theorem bootstrapNorm_congr_on {δ T₀ : ℝ} {g₁ g₂ : ℝ → AddCircle (2 * Real.pi) → ℝ}
    (heq : ∀ t ∈ Icc 0 T₀, g₁ t = g₂ t) :
    bootstrapNorm δ T₀ g₁ = bootstrapNorm δ T₀ g₂ := by
  dsimp only [bootstrapNorm]
  congr 1
  · exact congrArg sSup (Set.image_congr fun t ht ↦ by rw [heq t ht])
  · exact congrArg sSup (Set.image_congr fun t ht ↦ by rw [heq t ht])

private lemma continuousOn_sSup_image_Icc {φ : ℝ → ℝ} {B : ℝ}
    (hφ : ContinuousOn φ (Icc 0 B)) :
    ContinuousOn (fun T : ℝ ↦ sSup (φ '' Icc 0 T)) (Icc 0 B) := by
  rw [Metric.continuousOn_iff]; intro T₀ hT₀ ε hε
  obtain ⟨δ, hδ, hφ_c⟩ := Metric.continuousOn_iff.mp hφ T₀ hT₀ (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun T hT hTT₀ ↦ ?_⟩
  rw [Real.dist_eq] at hTT₀ ⊢
  have hbdd : ∀ t ∈ Icc 0 B, BddAbove (φ '' Icc 0 t) := fun t ht ↦
    isCompact_Icc.bddAbove_image (hφ.mono (Icc_subset_Icc_right ht.2))
  have hne : ∀ t ∈ Icc 0 B, (φ '' Icc 0 t).Nonempty := fun t ht ↦
    ⟨φ 0, mem_image_of_mem φ ⟨le_rfl, ht.1⟩⟩
  have hstep : ∀ {a b : ℝ}, a ∈ Icc 0 B → b ∈ Icc 0 B → a ≤ b →
      |a - T₀| < δ → |b - T₀| < δ →
      sSup (φ '' Icc 0 a) ≤ sSup (φ '' Icc 0 b) ∧
        sSup (φ '' Icc 0 b) < sSup (φ '' Icc 0 a) + ε := fun {a b} ha hb hab haδ hbδ ↦ by
    refine ⟨csSup_le_csSup (hbdd b hb) (hne a ha)
        (Set.image_mono (Icc_subset_Icc_right hab)), ?_⟩
    obtain ⟨x, hx, hxmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hb.1⟩
      (hφ.mono (Icc_subset_Icc_right hb.2))
    have hsup_eq : sSup (φ '' Icc 0 b) = φ x :=
      le_antisymm (csSup_le (hne b hb) fun _ ⟨z, hz, hz_eq⟩ ↦ hz_eq ▸ hxmax hz)
        (le_csSup (hbdd b hb) (mem_image_of_mem φ hx))
    rw [hsup_eq]
    by_cases hxa : x ≤ a
    · exact (le_csSup (hbdd a ha) (mem_image_of_mem φ ⟨hx.1, hxa⟩)).trans_lt
        (lt_add_of_pos_right _ hε)
    · push Not at hxa
      have hxB : x ∈ Icc 0 B := ⟨hx.1, hx.2.trans hb.2⟩
      have hxδ : |x - T₀| < δ := by
        rw [abs_lt] at haδ hbδ ⊢; exact ⟨by linarith [haδ.1], by linarith [hbδ.2, hx.2]⟩
      have h1 : |φ x - φ T₀| < ε / 2 := by simpa [Real.dist_eq] using hφ_c x hxB hxδ
      have h2 : |φ a - φ T₀| < ε / 2 := by simpa [Real.dist_eq] using hφ_c a ha haδ
      have hxa_lt : φ x < φ a + ε := by linarith [abs_lt.mp h1, abs_lt.mp h2]
      linarith [le_csSup (hbdd a ha) (mem_image_of_mem φ ⟨ha.1, le_rfl⟩)]
  rcases le_or_gt T T₀ with hle | hlt
  · obtain ⟨h1, h2⟩ := hstep hT hT₀ hle hTT₀ (by simpa [sub_self, abs_zero] using hδ)
    rw [abs_sub_comm, abs_lt]; constructor <;> linarith
  · obtain ⟨h1, h2⟩ := hstep hT₀ hT hlt.le (by simpa [sub_self, abs_zero] using hδ) hTT₀
    rw [abs_lt]; constructor <;> linarith

/-- Continuity of the weighted $L^\infty$ norm along a continuous curve in $L^\infty(\mathbb{T})$.
-/
theorem continuousOn_weightedLinftyNorm_of_cont_zero {μ T₀ : ℝ} (hμ : 0 ≤ μ)
    {g : ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hg_mem : ∀ t ∈ Icc 0 T₀, MemWeightedLinfty 0 (g t))
    (hg_cont : ContinuousOn (fun t ↦ weightedLpLift 0 (g t)) (Icc 0 T₀)) :
    ContinuousOn (fun t ↦ weightedLinftyNorm (-μ) (g t)) (Icc 0 T₀) :=
  ((multDispLp μ hμ).continuous.comp_continuousOn hg_cont).norm.congr fun t ht ↦ by
    dsimp only [Function.comp_apply]
    rw [multDispLp_weightedLpLift_zero hμ (hg_mem t ht),
      norm_weightedLpLift ((hg_mem t ht).mono (by linarith))]

theorem bootstrapNorm_continuousOn {δ T₀ : ℝ} (_hT : 0 ≤ T₀) {g : ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hg_mem : ∀ t ∈ Icc 0 T₀, MemWeightedLinfty 0 (g t))
    (hg_cont : ContinuousOn (fun t ↦ weightedLpLift 0 (g t)) (Icc 0 T₀)) :
    ContinuousOn (fun T ↦ bootstrapNorm δ T g) (Icc 0 T₀) := by
  have hc1 : ContinuousOn (fun t ↦ timeBracket t ^ (2 / 5 - δ) *
      weightedLinftyNorm (-(1 / 6 : ℝ)) (g t)) (Icc 0 T₀) :=
    ((continuous_timeBracket_nb.rpow continuous_const
      fun s ↦ Or.inl (timeBracket_pos s).ne').continuousOn).mul
      (continuousOn_weightedLinftyNorm_of_cont_zero (by norm_num) hg_mem hg_cont)
  have hc2 : ContinuousOn (fun t ↦ timeBracket t ^ (3 / 5 - δ) *
      weightedLinftyNorm (-(1 / 2 : ℝ)) (g t)) (Icc 0 T₀) :=
    ((continuous_timeBracket_nb.rpow continuous_const
      fun s ↦ Or.inl (timeBracket_pos s).ne').continuousOn).mul
      (continuousOn_weightedLinftyNorm_of_cont_zero (by norm_num) hg_mem hg_cont)
  exact (continuousOn_sSup_image_Icc hc1).add (continuousOn_sSup_image_Icc hc2)

theorem bootstrapNorm_nonneg {δ T₀ : ℝ} (hT : 0 ≤ T₀) {g : ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hg_mem : ∀ t ∈ Icc 0 T₀, MemWeightedLinfty 0 (g t))
    (hg_cont : ContinuousOn (fun t ↦ weightedLpLift 0 (g t)) (Icc 0 T₀)) :
    0 ≤ bootstrapNorm δ T₀ g := by
  have hc1 : ContinuousOn (fun t ↦ timeBracket t ^ (2 / 5 - δ) *
      weightedLinftyNorm (-(1 / 6 : ℝ)) (g t)) (Icc 0 T₀) :=
    ((continuous_timeBracket_nb.rpow continuous_const
      fun s ↦ Or.inl (timeBracket_pos s).ne').continuousOn).mul
      (continuousOn_weightedLinftyNorm_of_cont_zero (by norm_num) hg_mem hg_cont)
  have hc2 : ContinuousOn (fun t ↦ timeBracket t ^ (3 / 5 - δ) *
      weightedLinftyNorm (-(1 / 2 : ℝ)) (g t)) (Icc 0 T₀) :=
    ((continuous_timeBracket_nb.rpow continuous_const
      fun s ↦ Or.inl (timeBracket_pos s).ne').continuousOn).mul
      (continuousOn_weightedLinftyNorm_of_cont_zero (by norm_num) hg_mem hg_cont)
  have h1 : 0 ≤ sSup ((fun t : ℝ ↦ timeBracket t ^ (2 / 5 - δ) *
      weightedLinftyNorm (-(1 / 6 : ℝ)) (g t)) '' Icc 0 T₀) :=
    le_trans (mul_nonneg (Real.rpow_nonneg (timeBracket_nonneg 0) _)
      (weightedLinftyNorm_nonneg _ _))
      (le_csSup (isCompact_Icc.bddAbove_image hc1) (mem_image_of_mem _ ⟨le_rfl, hT⟩))
  have h2 : 0 ≤ sSup ((fun t : ℝ ↦ timeBracket t ^ (3 / 5 - δ) *
      weightedLinftyNorm (-(1 / 2 : ℝ)) (g t)) '' Icc 0 T₀) :=
    le_trans (mul_nonneg (Real.rpow_nonneg (timeBracket_nonneg 0) _)
      (weightedLinftyNorm_nonneg _ _))
      (le_csSup (isCompact_Icc.bddAbove_image hc2) (mem_image_of_mem _ ⟨le_rfl, hT⟩))
  exact add_nonneg h1 h2

private lemma bootstrapNorm_zero_eq (δ : ℝ) (g : ℝ → T → ℝ) :
    bootstrapNorm δ 0 g =
      timeBracket 0 ^ (2 / 5 - δ) * weightedLinftyNorm (-(1 / 6 : ℝ)) (g 0) +
      timeBracket 0 ^ (3 / 5 - δ) * weightedLinftyNorm (-(1 / 2 : ℝ)) (g 0) := by
  simp only [bootstrapNorm, Icc_self, Set.image_singleton, csSup_singleton]

theorem weightedLinftyNorm_neg_one_sixth_le_bootstrapNorm {δ T₀ : ℝ}
    {g : ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hg_mem : ∀ t ∈ Icc 0 T₀, MemWeightedLinfty 0 (g t))
    (hg_cont : ContinuousOn (fun t ↦ weightedLpLift 0 (g t)) (Icc 0 T₀))
    {t : ℝ} (ht : t ∈ Icc 0 T₀) :
    weightedLinftyNorm (-(1 / 6 : ℝ)) (g t) ≤
      bootstrapNorm δ T₀ g * timeBracket t ^ (-(2 / 5 - δ)) := by
  have hc1 : ContinuousOn (fun s ↦ timeBracket s ^ (2 / 5 - δ) *
      weightedLinftyNorm (-(1 / 6 : ℝ)) (g s)) (Icc 0 T₀) :=
    ((continuous_timeBracket_nb.rpow continuous_const
      fun s ↦ Or.inl (timeBracket_pos s).ne').continuousOn).mul
      (continuousOn_weightedLinftyNorm_of_cont_zero (by norm_num) hg_mem hg_cont)
  have hc2 : ContinuousOn (fun s ↦ timeBracket s ^ (3 / 5 - δ) *
      weightedLinftyNorm (-(1 / 2 : ℝ)) (g s)) (Icc 0 T₀) :=
    ((continuous_timeBracket_nb.rpow continuous_const
      fun s ↦ Or.inl (timeBracket_pos s).ne').continuousOn).mul
      (continuousOn_weightedLinftyNorm_of_cont_zero (by norm_num) hg_mem hg_cont)
  have h1 : timeBracket t ^ (2 / 5 - δ) * weightedLinftyNorm (-(1 / 6 : ℝ)) (g t) ≤
      sSup ((fun s : ℝ ↦ timeBracket s ^ (2 / 5 - δ) *
        weightedLinftyNorm (-(1 / 6 : ℝ)) (g s)) '' Icc 0 T₀) :=
    le_csSup (isCompact_Icc.bddAbove_image hc1) (mem_image_of_mem _ ht)
  have h2 : 0 ≤ sSup ((fun s : ℝ ↦ timeBracket s ^ (3 / 5 - δ) *
      weightedLinftyNorm (-(1 / 2 : ℝ)) (g s)) '' Icc 0 T₀) :=
    le_trans (mul_nonneg (Real.rpow_nonneg (timeBracket_nonneg 0) _)
      (weightedLinftyNorm_nonneg _ _))
      (le_csSup (isCompact_Icc.bddAbove_image hc2) (mem_image_of_mem _ ⟨le_rfl, ht.1.trans ht.2⟩))
  have hmul : timeBracket t ^ (2 / 5 - δ) * weightedLinftyNorm (-(1 / 6 : ℝ)) (g t) ≤
      bootstrapNorm δ T₀ g := by dsimp only [bootstrapNorm]; linarith
  have htp := Real.rpow_pos_of_pos (timeBracket_pos t) (-(2 / 5 - δ))
  have hcan : timeBracket t ^ (-(2 / 5 - δ)) * timeBracket t ^ (2 / 5 - δ) = 1 := by
    rw [← Real.rpow_add (timeBracket_pos t), neg_add_cancel, Real.rpow_zero]
  calc weightedLinftyNorm (-(1 / 6 : ℝ)) (g t)
      = timeBracket t ^ (-(2 / 5 - δ)) *
          (timeBracket t ^ (2 / 5 - δ) * weightedLinftyNorm (-(1 / 6 : ℝ)) (g t)) := by
        linear_combination weightedLinftyNorm (-(1 / 6 : ℝ)) (g t) * hcan.symm
    _ ≤ timeBracket t ^ (-(2 / 5 - δ)) * bootstrapNorm δ T₀ g :=
        mul_le_mul_of_nonneg_left hmul htp.le
    _ = _ := mul_comm _ _

theorem weightedLinftyNorm_neg_one_half_le_bootstrapNorm {δ T₀ : ℝ}
    {g : ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hg_mem : ∀ t ∈ Icc 0 T₀, MemWeightedLinfty 0 (g t))
    (hg_cont : ContinuousOn (fun t ↦ weightedLpLift 0 (g t)) (Icc 0 T₀))
    {t : ℝ} (ht : t ∈ Icc 0 T₀) :
    weightedLinftyNorm (-(1 / 2 : ℝ)) (g t) ≤
      bootstrapNorm δ T₀ g * timeBracket t ^ (-(3 / 5 - δ)) := by
  have hc1 : ContinuousOn (fun s ↦ timeBracket s ^ (2 / 5 - δ) *
      weightedLinftyNorm (-(1 / 6 : ℝ)) (g s)) (Icc 0 T₀) :=
    ((continuous_timeBracket_nb.rpow continuous_const
      fun s ↦ Or.inl (timeBracket_pos s).ne').continuousOn).mul
      (continuousOn_weightedLinftyNorm_of_cont_zero (by norm_num) hg_mem hg_cont)
  have hc2 : ContinuousOn (fun s ↦ timeBracket s ^ (3 / 5 - δ) *
      weightedLinftyNorm (-(1 / 2 : ℝ)) (g s)) (Icc 0 T₀) :=
    ((continuous_timeBracket_nb.rpow continuous_const
      fun s ↦ Or.inl (timeBracket_pos s).ne').continuousOn).mul
      (continuousOn_weightedLinftyNorm_of_cont_zero (by norm_num) hg_mem hg_cont)
  have h1 : 0 ≤ sSup ((fun s : ℝ ↦ timeBracket s ^ (2 / 5 - δ) *
      weightedLinftyNorm (-(1 / 6 : ℝ)) (g s)) '' Icc 0 T₀) :=
    le_trans (mul_nonneg (Real.rpow_nonneg (timeBracket_nonneg 0) _)
      (weightedLinftyNorm_nonneg _ _))
      (le_csSup (isCompact_Icc.bddAbove_image hc1) (mem_image_of_mem _ ⟨le_rfl, ht.1.trans ht.2⟩))
  have h2 : timeBracket t ^ (3 / 5 - δ) * weightedLinftyNorm (-(1 / 2 : ℝ)) (g t) ≤
      sSup ((fun s : ℝ ↦ timeBracket s ^ (3 / 5 - δ) *
        weightedLinftyNorm (-(1 / 2 : ℝ)) (g s)) '' Icc 0 T₀) :=
    le_csSup (isCompact_Icc.bddAbove_image hc2) (mem_image_of_mem _ ht)
  have hmul : timeBracket t ^ (3 / 5 - δ) * weightedLinftyNorm (-(1 / 2 : ℝ)) (g t) ≤
      bootstrapNorm δ T₀ g := by dsimp only [bootstrapNorm]; linarith
  have htp := Real.rpow_pos_of_pos (timeBracket_pos t) (-(3 / 5 - δ))
  have hcan : timeBracket t ^ (-(3 / 5 - δ)) * timeBracket t ^ (3 / 5 - δ) = 1 := by
    rw [← Real.rpow_add (timeBracket_pos t), neg_add_cancel, Real.rpow_zero]
  calc weightedLinftyNorm (-(1 / 2 : ℝ)) (g t)
      = timeBracket t ^ (-(3 / 5 - δ)) *
          (timeBracket t ^ (3 / 5 - δ) * weightedLinftyNorm (-(1 / 2 : ℝ)) (g t)) := by
        linear_combination weightedLinftyNorm (-(1 / 2 : ℝ)) (g t) * hcan.symm
    _ ≤ timeBracket t ^ (-(3 / 5 - δ)) * bootstrapNorm δ T₀ g :=
        mul_le_mul_of_nonneg_left hmul htp.le
    _ = _ := mul_comm _ _

end BootstrapNorm

/-! ### 2. Time-Convolution Estimate and Bootstrap Inequality `\eqref{bootstrap}` -/

section BootstrapInequality

/-- Elementary time-bracket convolution estimate: for $0 < p < 1$ and $1 < q$,
$\int_0^t \langle t - s \rangle^{-p} \langle s \rangle^{-q}\,\mathrm{d}s \lesssim_{p,q}
\langle t \rangle^{-p}$ uniformly for all $t \ge 0$. -/
theorem exists_integral_timeBracket_conv_le {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ∫ s in (0 : ℝ)..t, timeBracket (t - s) ^ (-p) * timeBracket s ^ (-q) ≤
        C * timeBracket t ^ (-p) := by
  refine ⟨2 ^ p * ((10 : ℝ) ^ (1 - q) / (q - 1)) + 2 ^ q / (1 - p), by positivity, fun t ht ↦ ?_⟩
  have hm0 : 0 ≤ t / 2 := by linarith
  have hm1 : t / 2 ≤ t := by linarith
  have hc : Continuous fun s : ℝ ↦ timeBracket (t - s) ^ (-p) * timeBracket s ^ (-q) :=
    ((continuous_timeBracket_nb.comp (continuous_const.sub continuous_id)).rpow continuous_const
      fun s ↦ Or.inl (timeBracket_pos (t - s)).ne').mul
      (continuous_timeBracket_nb.rpow continuous_const fun s ↦ Or.inl (timeBracket_pos s).ne')
  have hint1 : IntervalIntegrable
      (fun s ↦ timeBracket (t - s) ^ (-p) * timeBracket s ^ (-q)) volume 0 (t / 2) :=
    hc.intervalIntegrable 0 (t / 2)
  have hint2 : IntervalIntegrable
      (fun s ↦ timeBracket (t - s) ^ (-p) * timeBracket s ^ (-q)) volume (t / 2) t :=
    hc.intervalIntegrable (t / 2) t
  have hsplit : ∫ s in (0 : ℝ)..t, timeBracket (t - s) ^ (-p) * timeBracket s ^ (-q) =
      (∫ s in (0 : ℝ)..(t / 2), timeBracket (t - s) ^ (-p) * timeBracket s ^ (-q)) +
      ∫ s in (t / 2)..t, timeBracket (t - s) ^ (-p) * timeBracket s ^ (-q) :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hq_int : IntervalIntegrable (fun s : ℝ ↦ (10 + s) ^ (-q)) volume 0 (t / 2) := by
    have hc_q : ContinuousOn (fun s : ℝ ↦ (10 : ℝ) + s) (uIcc 0 (t / 2)) :=
      continuousOn_const.add continuousOn_id
    refine (hc_q.rpow continuousOn_const fun s hs ↦ Or.inl ?_).intervalIntegrable
    rw [uIcc_of_le hm0] at hs; linarith [hs.1]
  have hI1_ftc : ∫ s in (0 : ℝ)..(t / 2), (10 + s) ^ (-q) =
      ((10 : ℝ) ^ (1 - q) - (10 + t / 2) ^ (1 - q)) / (q - 1) := by
    let F : ℝ → ℝ := fun s ↦ (10 + s) ^ (1 - q) / (1 - q)
    have hc_base : ContinuousOn (fun s : ℝ ↦ (10 : ℝ) + s) (Icc 0 (t / 2)) :=
      continuousOn_const.add continuousOn_id
    have hF_cont : ContinuousOn F (Icc 0 (t / 2)) :=
      (hc_base.rpow continuousOn_const fun s hs ↦ Or.inl (by linarith [hs.1])).div_const (1 - q)
    have hF_deriv : ∀ s ∈ Ioo 0 (t / 2), HasDerivAt F ((10 + s) ^ (-q)) s := fun s hs ↦ by
      have hd := (Real.hasDerivAt_rpow_const (p := 1 - q)
        (Or.inl (by linarith [hs.1] : 10 + s ≠ 0))).comp s
        ((hasDerivAt_id s).const_add 10)
      refine (hd.div_const (1 - q)).congr_deriv ?_
      rw [show 1 - q - 1 = -q by ring]; field_simp [show (1 - q : ℝ) ≠ 0 by linarith]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hm0 hF_cont hF_deriv hq_int
    rw [hftc]; dsimp only [F]; rw [add_zero]
    field_simp [show (1 - q : ℝ) ≠ 0 by linarith, show (q - 1 : ℝ) ≠ 0 by linarith]; ring
  have hI1_le : ∫ s in (0 : ℝ)..(t / 2), timeBracket (t - s) ^ (-p) * timeBracket s ^ (-q) ≤
      2 ^ p * ((10 : ℝ) ^ (1 - q) / (q - 1)) * timeBracket t ^ (-p) := by
    have hmaj : ∫ s in (0 : ℝ)..(t / 2), timeBracket (t - s) ^ (-p) * timeBracket s ^ (-q) ≤
        ∫ s in (0 : ℝ)..(t / 2), (2 ^ p * timeBracket t ^ (-p)) * (10 + s) ^ (-q) := by
      refine intervalIntegral.integral_mono_on hm0 hint1 (hq_int.const_mul _) fun s hs ↦ ?_
      have hts_nn : 0 ≤ t - s := by linarith [hs.2]
      have htb_ge : (1 / 2 : ℝ) * timeBracket t ≤ timeBracket (t - s) := by
        rw [timeBracket_eq_of_nonneg hts_nn, timeBracket_eq_of_nonneg ht]; linarith [hs.2]
      have hpow_le : timeBracket (t - s) ^ (-p) ≤ 2 ^ p * timeBracket t ^ (-p) := by
        have h1 := Real.rpow_le_rpow_of_nonpos
          (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (timeBracket_pos t))
          htb_ge (by linarith : -p ≤ 0)
        rw [Real.mul_rpow (by norm_num) (timeBracket_nonneg t), one_div,
          Real.inv_rpow (by norm_num), Real.rpow_neg zero_le_two, inv_inv] at h1
        exact h1
      rw [timeBracket_eq_of_nonneg hs.1, mul_assoc]
      exact (mul_le_mul_of_nonneg_right hpow_le
        (Real.rpow_nonneg (by linarith [hs.1] : 0 ≤ 10 + s) (-q))).trans_eq (mul_assoc _ _ _)
    rw [intervalIntegral.integral_const_mul, hI1_ftc] at hmaj
    have hfrac_le : ((10 : ℝ) ^ (1 - q) - (10 + t / 2) ^ (1 - q)) / (q - 1) ≤
        (10 : ℝ) ^ (1 - q) / (q - 1) :=
      div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (by linarith) _)) (by linarith)
    exact hmaj.trans ((mul_le_mul_of_nonneg_left hfrac_le
      (mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (Real.rpow_nonneg (timeBracket_nonneg t) _))).trans_eq (by ring))
  have hp_int : IntervalIntegrable (fun s : ℝ ↦ (10 + t - s) ^ (-p)) volume (t / 2) t := by
    have hc_p : ContinuousOn (fun s : ℝ ↦ (10 + t) - s) (uIcc (t / 2) t) :=
      continuousOn_const.sub continuousOn_id
    refine (hc_p.rpow continuousOn_const fun s hs ↦ Or.inl ?_).intervalIntegrable
    rw [uIcc_of_le hm1] at hs; linarith [hs.2]
  have hI2_ftc : ∫ s in (t / 2)..t, (10 + t - s) ^ (-p) =
      ((10 + t / 2) ^ (1 - p) - (10 : ℝ) ^ (1 - p)) / (1 - p) := by
    let G : ℝ → ℝ := fun s ↦ -((10 + t - s) ^ (1 - p) / (1 - p))
    have hc_sub : ContinuousOn (fun s : ℝ ↦ 10 + t - s) (Icc (t / 2) t) :=
      continuousOn_const.sub continuousOn_id
    have hG_cont : ContinuousOn G (Icc (t / 2) t) :=
      ((hc_sub.rpow continuousOn_const fun s hs ↦ Or.inl (by linarith [hs.2])).div_const
        (1 - p)).neg
    have hG_deriv : ∀ s ∈ Ioo (t / 2) t, HasDerivAt G ((10 + t - s) ^ (-p)) s := fun s hs ↦ by
      have hd := (Real.hasDerivAt_rpow_const (p := 1 - p)
        (Or.inl (by linarith [hs.2] : 10 + t - s ≠ 0))).comp s
        ((hasDerivAt_id s).const_sub (10 + t))
      refine ((hd.div_const (1 - p)).neg).congr_deriv ?_
      rw [show 1 - p - 1 = -p by ring]; field_simp [show (1 - p : ℝ) ≠ 0 by linarith]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hm1 hG_cont hG_deriv hp_int
    rw [hftc]; dsimp only [G]; rw [show 10 + t - t = (10 : ℝ) by ring,
      show 10 + t - t / 2 = 10 + t / 2 by ring]; ring
  have hI2_le : ∫ s in (t / 2)..t, timeBracket (t - s) ^ (-p) * timeBracket s ^ (-q) ≤
      (2 ^ q / (1 - p)) * timeBracket t ^ (-p) := by
    have hmaj : ∫ s in (t / 2)..t, timeBracket (t - s) ^ (-p) * timeBracket s ^ (-q) ≤
        ∫ s in (t / 2)..t, (2 ^ q * timeBracket t ^ (-q)) * (10 + t - s) ^ (-p) := by
      refine intervalIntegral.integral_mono_on hm1 hint2 (hp_int.const_mul _) fun s hs ↦ ?_
      have hs_nn : 0 ≤ s := hm0.trans hs.1
      have htb_ge : (1 / 2 : ℝ) * timeBracket t ≤ timeBracket s := by
        rw [timeBracket_eq_of_nonneg hs_nn, timeBracket_eq_of_nonneg ht]; linarith [hs.1]
      have hpow_le : timeBracket s ^ (-q) ≤ 2 ^ q * timeBracket t ^ (-q) := by
        have h1 := Real.rpow_le_rpow_of_nonpos
          (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (timeBracket_pos t))
          htb_ge (by linarith : -q ≤ 0)
        rw [Real.mul_rpow (by norm_num) (timeBracket_nonneg t), one_div,
          Real.inv_rpow (by norm_num), Real.rpow_neg zero_le_two, inv_inv] at h1
        exact h1
      rw [timeBracket_eq_of_nonneg (sub_nonneg.mpr hs.2), show 10 + (t - s) = 10 + t - s by ring,
        mul_comm _ (timeBracket s ^ (-q)), mul_assoc]
      exact (mul_le_mul_of_nonneg_right hpow_le
        (Real.rpow_nonneg (by linarith [hs.2] : 0 ≤ 10 + t - s) (-p))).trans_eq
        (mul_assoc _ _ _)
    rw [intervalIntegral.integral_const_mul, hI2_ftc] at hmaj
    have hnum_le : (10 + t / 2) ^ (1 - p) - (10 : ℝ) ^ (1 - p) ≤ timeBracket t ^ (1 - p) := by
      refine (sub_le_self _ (Real.rpow_nonneg (by norm_num) _)).trans ?_
      rw [timeBracket_eq_of_nonneg ht]
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have hfrac_le : ((10 + t / 2) ^ (1 - p) - (10 : ℝ) ^ (1 - p)) / (1 - p) ≤
        timeBracket t ^ (1 - p) / (1 - p) := div_le_div_of_nonneg_right hnum_le (by linarith)
    have htb_prod : timeBracket t ^ (-q) * timeBracket t ^ (1 - p) ≤ timeBracket t ^ (-p) := by
      have h1 : timeBracket t ^ (1 - q) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [ten_le_timeBracket t]) (by linarith)
      calc timeBracket t ^ (-q) * timeBracket t ^ (1 - p)
          = timeBracket t ^ (1 - q) * timeBracket t ^ (-p) := by
            rw [← Real.rpow_add (timeBracket_pos t), ← Real.rpow_add (timeBracket_pos t)]
            congr 1; ring
        _ ≤ 1 * timeBracket t ^ (-p) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (timeBracket_nonneg t) _)
        _ = timeBracket t ^ (-p) := one_mul _
    calc ∫ s in (t / 2)..t, timeBracket (t - s) ^ (-p) * timeBracket s ^ (-q)
        ≤ (2 ^ q * timeBracket t ^ (-q)) * (timeBracket t ^ (1 - p) / (1 - p)) :=
          hmaj.trans (mul_le_mul_of_nonneg_left hfrac_le
            (mul_nonneg (Real.rpow_nonneg zero_le_two _)
              (Real.rpow_nonneg (timeBracket_nonneg t) _)))
      _ = (2 ^ q / (1 - p)) * (timeBracket t ^ (-q) * timeBracket t ^ (1 - p)) := by ring
      _ ≤ (2 ^ q / (1 - p)) * timeBracket t ^ (-p) :=
          mul_le_mul_of_nonneg_left htb_prod (by positivity)
  linarith

/-- **Nonlinear bootstrap estimate** (`arXiv:2606.01358v1`, Section 8.5, `\eqref{bootstrap}`,
lines 3257–3327): for any $\beta \ge 0$, $\gamma > 0$, and $\delta \in (0, 1/10)$, there exists
a constant $C_0 > 0$ (independent of $T_0$, $g_0$, and $f$) such that every solution
$f \in \mathcal{C}([0, T_0], \omega^{-1/6} L^\infty(\mathbb{T}))$ starting from
$\mathfrak{f}_{\beta,\gamma}(1 + g_0)$ with $g_0 \in \omega^{1/2} L^\infty(\mathbb{T}) \cap
(\ker L)^\perp$ satisfies $\|g\|_{\mathcal{B}_0} \le C_0 \|\omega^{-1/2} g_0\|_{L^\infty}$ and
$\|g\|_{\mathcal{B}_{T_0}} \le C_0 (\|\omega^{-1/2} g_0\|_{L^\infty} +
\|g\|_{\mathcal{B}_{T_0}}^2 + \|g\|_{\mathcal{B}_{T_0}}^3)$, where
$g(t) = \mathfrak{f}_{\beta,\gamma}^{-1} f(t) - 1$. -/
theorem bootstrap_inequality {β γ δ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {T₀ : ℝ}, 0 ≤ T₀ → ∀ {g₀ : AddCircle (2 * Real.pi) → ℝ},
        MemWeightedLinfty (1 / 2 : ℝ) g₀ →
        (∫ ξ, rayleighJeans fputDispersion β γ ξ * g₀ ξ ∂brillouinMeasure = 0) →
        (∫ ξ, fputDispersion ξ * rayleighJeans fputDispersion β γ ξ * g₀ ξ
          ∂brillouinMeasure = 0) →
        ∀ {f : ℝ → AddCircle (2 * Real.pi) → ℝ},
        IsHomogeneousFputSolutionOn (-(1 / 6 : ℝ))
          (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * (1 + g₀ ξ)) f T₀ →
        let g : ℝ → AddCircle (2 * Real.pi) → ℝ :=
          fun t ξ ↦ (rayleighJeans fputDispersion β γ ξ)⁻¹ * f t ξ - 1
        bootstrapNorm δ 0 g ≤ C₀ * weightedLinftyNorm (1 / 2 : ℝ) g₀ ∧
          bootstrapNorm δ T₀ g ≤ C₀ * (weightedLinftyNorm (1 / 2 : ℝ) g₀ +
            bootstrapNorm δ T₀ g ^ 2 + bootstrapNorm δ T₀ g ^ 3) := by
  let hpos := hpos_nb hβ hγ
  obtain ⟨Clin1, hClin1, hdec1⟩ := fputLinearizedSemigroup_pointwise_decay hβ hγ
    (⟨le_rfl, by norm_num⟩ : (1 / 6 : ℝ) ∈ Icc (1 / 6) (1 / 2))
    (⟨by norm_num, le_rfl⟩ : (1 / 2 : ℝ) ∈ Icc (1 / 6) (1 / 2)) hδ0
  obtain ⟨Clin2, hClin2, hdec2⟩ := fputLinearizedSemigroup_pointwise_decay hβ hγ
    (⟨by norm_num, le_rfl⟩ : (1 / 2 : ℝ) ∈ Icc (1 / 6) (1 / 2))
    (⟨by norm_num, le_rfl⟩ : (1 / 2 : ℝ) ∈ Icc (1 / 6) (1 / 2)) hδ0
  obtain ⟨CQ, hCQ, hQbd⟩ := exists_fputPerturbQuad_weighted_bound hpos
  obtain ⟨CC, hCC, hCbd⟩ := exists_fputPerturbCubic_weighted_bound hpos
  obtain ⟨I1Q, hI1Q, hconv1Q⟩ := exists_integral_timeBracket_conv_le (p := 2 / 5 - δ)
    (q := 6 / 5 - 2 * δ) (by linarith) (by linarith) (by linarith)
  obtain ⟨I1C, hI1C, hconv1C⟩ := exists_integral_timeBracket_conv_le (p := 2 / 5 - δ)
    (q := 3 / 2 - 3 * δ) (by linarith) (by linarith) (by linarith)
  obtain ⟨I2Q, hI2Q, hconv2Q⟩ := exists_integral_timeBracket_conv_le (p := 3 / 5 - δ)
    (q := 6 / 5 - 2 * δ) (by linarith) (by linarith) (by linarith)
  obtain ⟨I2C, hI2C, hconv2C⟩ := exists_integral_timeBracket_conv_le (p := 3 / 5 - δ)
    (q := 3 / 2 - 3 * δ) (by linarith) (by linarith) (by linarith)
  let Clin := max Clin1 Clin2
  let Cinit := timeBracket 0 ^ (2 / 5 - δ) + timeBracket 0 ^ (3 / 5 - δ)
  let C₀ := max Cinit (2 * Clin * max 1 (max (CQ * max I1Q I2Q) (CC * max I1C I2C)))
  refine ⟨C₀, by positivity, fun {T₀} hT {g₀} hg₀ hmass henergy {f} hsol ↦ ?_⟩
  set fRJ := rayleighJeans fputDispersion β γ
  set SL := fputLinearizedSemigroupLinf β γ hpos
  set g : ℝ → T → ℝ := fun t ξ ↦ (fRJ ξ)⁻¹ * f t ξ - 1
  set N : ℝ → T → ℝ := fun t ↦ fputPerturbQuad β γ (g t) + fputPerturbCubic β γ (g t)
  have hg₀_0 : MemWeightedLinfty 0 g₀ := hg₀.mono (by norm_num)
  have horth₀ : lpTopToTwo (weightedLpLift 0 g₀) ∈ (rayleighJeansSpanL2 β γ hpos)ᗮ := by
    rw [mem_orthogonal_rayleighJeansSpanL2_iff_integrals]
    have hae : (lpTopToTwo (weightedLpLift 0 g₀) : T → ℝ) =ᵐ[μB] g₀ := by
      filter_upwards [lpTopToTwo_coeFn (weightedLpLift 0 g₀), coeFn_weightedLpLift hg₀_0]
        with ξ h1 h2; rw [h1, h2, neg_zero, Real.rpow_zero, one_mul]
    exact ⟨(integral_congr_ae (hae.mono fun ξ h ↦ by rw [h])).trans hmass,
      (integral_congr_ae (hae.mono fun ξ h ↦ by rw [h])).trans henergy⟩
  have hf0_ae := ((isHomogeneousFputSolutionOn_iff (-(1 / 6 : ℝ)) _ f T₀).mp hsol).2.2.1
  have hg0_ae : g 0 =ᵐ[μB] g₀ := by
    filter_upwards [hf0_ae] with ξ hξ
    dsimp only [g]; rw [hξ, inv_mul_cancel_left₀ (rayleighJeans_fput_pos hpos ξ).ne',
      add_sub_cancel_left]
  have hboot0 : bootstrapNorm δ 0 g ≤ C₀ * weightedLinftyNorm (1 / 2 : ℝ) g₀ := by
    rw [bootstrapNorm_zero_eq, weightedLinftyNorm_congr_ae hg0_ae,
      weightedLinftyNorm_congr_ae hg0_ae]
    have h16 := weightedLinftyNorm_mono_exponent (by norm_num : -(1 / 6 : ℝ) ≤ 1 / 2) hg₀
    have h12 := weightedLinftyNorm_mono_exponent (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2) hg₀
    have hCinit : Cinit ≤ C₀ := le_max_left _ _
    have hp1 : 0 ≤ timeBracket 0 ^ (2 / 5 - δ) := Real.rpow_nonneg (timeBracket_nonneg 0) _
    have hp2 : 0 ≤ timeBracket 0 ^ (3 / 5 - δ) := Real.rpow_nonneg (timeBracket_nonneg 0) _
    calc timeBracket 0 ^ (2 / 5 - δ) * weightedLinftyNorm (-(1 / 6 : ℝ)) g₀ +
          timeBracket 0 ^ (3 / 5 - δ) * weightedLinftyNorm (-(1 / 2 : ℝ)) g₀
        ≤ timeBracket 0 ^ (2 / 5 - δ) * weightedLinftyNorm (1 / 2 : ℝ) g₀ +
            timeBracket 0 ^ (3 / 5 - δ) * weightedLinftyNorm (1 / 2 : ℝ) g₀ := by gcongr
      _ = Cinit * weightedLinftyNorm (1 / 2 : ℝ) g₀ := by dsimp only [Cinit]; ring
      _ ≤ C₀ * weightedLinftyNorm (1 / 2 : ℝ) g₀ :=
          mul_le_mul_of_nonneg_right hCinit (weightedLinftyNorm_nonneg _ _)
  obtain ⟨hg_mem0, hg_cont, hN_mem, hN_cont, hN_orth, hduh⟩ :=
    isHomogeneousFputSolutionOn_perturbation_duhamel (by norm_num) (by norm_num) hpos hT
      hg₀_0 hsol
  set B := bootstrapNorm δ T₀ g
  have hB_nn : 0 ≤ B := bootstrapNorm_nonneg hT hg_mem0 hg_cont
  have hN_bd : ∀ s ∈ Icc 0 T₀, weightedLinftyNorm (1 / 2 : ℝ) (N s) ≤
      CQ * B ^ 2 * timeBracket s ^ (-(6 / 5 - 2 * δ)) +
        CC * B ^ 3 * timeBracket s ^ (-(3 / 2 - 3 * δ)) := fun s hs ↦ by
    have hg16_m : MemWeightedLinfty (-(1 / 6 : ℝ)) (g s) := (hg_mem0 s hs).mono (by norm_num)
    have hg12_m : MemWeightedLinfty (-(1 / 2 : ℝ)) (g s) := hg16_m.mono (by norm_num)
    have hb16 := weightedLinftyNorm_neg_one_sixth_le_bootstrapNorm hg_mem0 hg_cont hs (δ := δ)
    have hb12 := weightedLinftyNorm_neg_one_half_le_bootstrapNorm hg_mem0 hg_cont hs (δ := δ)
    have htb_p := timeBracket_pos s
    have hb13 : weightedLinftyNorm (-(1 / 3 : ℝ)) (g s) ≤
        B * timeBracket s ^ (-(1 / 2 - δ)) := by
      have hi := weightedLinftyNorm_neg_one_third_le hg16_m
      have hp12 : (B * timeBracket s ^ (-(2 / 5 - δ))) ^ (1 / 2 : ℝ) *
          (B * timeBracket s ^ (-(3 / 5 - δ))) ^ (1 / 2 : ℝ) =
          B * timeBracket s ^ (-(1 / 2 - δ)) := by
        rw [Real.mul_rpow hB_nn (Real.rpow_nonneg htb_p.le _),
          Real.mul_rpow hB_nn (Real.rpow_nonneg htb_p.le _),
          ← Real.rpow_mul htb_p.le, ← Real.rpow_mul htb_p.le]
        calc (B ^ (1 / 2 : ℝ) * timeBracket s ^ (-(2 / 5 - δ) * (1 / 2))) *
              (B ^ (1 / 2 : ℝ) * timeBracket s ^ (-(3 / 5 - δ) * (1 / 2)))
            = (B ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) *
                (timeBracket s ^ (-(2 / 5 - δ) * (1 / 2)) *
                  timeBracket s ^ (-(3 / 5 - δ) * (1 / 2))) := by ring
          _ = B * timeBracket s ^ (-(1 / 2 - δ)) := by
              rw [← Real.rpow_add' hB_nn (by norm_num : (1 / 2 : ℝ) + 1 / 2 ≠ 0),
                show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one,
                ← Real.rpow_add htb_p]; congr 2; ring
      exact hi.trans ((mul_le_mul
        (Real.rpow_le_rpow (weightedLinftyNorm_nonneg _ _) hb16 (by norm_num))
        (Real.rpow_le_rpow (weightedLinftyNorm_nonneg _ _) hb12 (by norm_num))
        (Real.rpow_nonneg (weightedLinftyNorm_nonneg _ _) _) (by positivity)).trans_eq hp12)
    have hQ := (hQbd (g s) hg12_m).2
    have hQ2 : CQ * weightedLinftyNorm (-(1 / 2 : ℝ)) (g s) ^ 2 ≤
        CQ * B ^ 2 * timeBracket s ^ (-(6 / 5 - 2 * δ)) := by
      have hsq : weightedLinftyNorm (-(1 / 2 : ℝ)) (g s) ^ 2 ≤
          B ^ 2 * timeBracket s ^ (-(6 / 5 - 2 * δ)) := by
        calc weightedLinftyNorm (-(1 / 2 : ℝ)) (g s) ^ 2
            ≤ (B * timeBracket s ^ (-(3 / 5 - δ))) ^ 2 :=
              pow_le_pow_left₀ (weightedLinftyNorm_nonneg _ _) hb12 2
          _ = B ^ 2 * ((timeBracket s ^ (-(3 / 5 - δ))) ^ (2 : ℕ)) := by ring
          _ = B ^ 2 * timeBracket s ^ (-(6 / 5 - 2 * δ)) := by
              rw [← Real.rpow_natCast (timeBracket s ^ _), ← Real.rpow_mul htb_p.le]
              congr 2; norm_num; ring
      exact (mul_le_mul_of_nonneg_left hsq hCQ.le).trans_eq (by ring)
    have hC := (hCbd (g s) hg16_m).2
    have hC3 : CC * weightedLinftyNorm (-(1 / 6 : ℝ)) (g s) *
          weightedLinftyNorm (-(1 / 3 : ℝ)) (g s) * weightedLinftyNorm (-(1 / 2 : ℝ)) (g s) ≤
        CC * B ^ 3 * timeBracket s ^ (-(3 / 2 - 3 * δ)) := by
      have hprod : weightedLinftyNorm (-(1 / 6 : ℝ)) (g s) *
            weightedLinftyNorm (-(1 / 3 : ℝ)) (g s) * weightedLinftyNorm (-(1 / 2 : ℝ)) (g s) ≤
          B ^ 3 * timeBracket s ^ (-(3 / 2 - 3 * δ)) := by
        calc weightedLinftyNorm (-(1 / 6 : ℝ)) (g s) *
              weightedLinftyNorm (-(1 / 3 : ℝ)) (g s) * weightedLinftyNorm (-(1 / 2 : ℝ)) (g s)
            ≤ (B * timeBracket s ^ (-(2 / 5 - δ))) * (B * timeBracket s ^ (-(1 / 2 - δ))) *
                (B * timeBracket s ^ (-(3 / 5 - δ))) := by
              have := weightedLinftyNorm_nonneg (-(1 / 6 : ℝ)) (g s)
              have := weightedLinftyNorm_nonneg (-(1 / 3 : ℝ)) (g s)
              have := weightedLinftyNorm_nonneg (-(1 / 2 : ℝ)) (g s)
              gcongr
          _ = B ^ 3 * (timeBracket s ^ (-(2 / 5 - δ)) * timeBracket s ^ (-(1 / 2 - δ)) *
                timeBracket s ^ (-(3 / 5 - δ))) := by ring
          _ = B ^ 3 * timeBracket s ^ (-(3 / 2 - 3 * δ)) := by
              rw [← Real.rpow_add htb_p, ← Real.rpow_add htb_p]; congr 2; ring
      calc CC * weightedLinftyNorm (-(1 / 6 : ℝ)) (g s) *
            weightedLinftyNorm (-(1 / 3 : ℝ)) (g s) * weightedLinftyNorm (-(1 / 2 : ℝ)) (g s)
          = CC * (weightedLinftyNorm (-(1 / 6 : ℝ)) (g s) *
              weightedLinftyNorm (-(1 / 3 : ℝ)) (g s) *
              weightedLinftyNorm (-(1 / 2 : ℝ)) (g s)) := by
            ring
        _ ≤ CC * (B ^ 3 * timeBracket s ^ (-(3 / 2 - 3 * δ))) :=
            mul_le_mul_of_nonneg_left hprod hCC.le
        _ = CC * B ^ 3 * timeBracket s ^ (-(3 / 2 - 3 * δ)) := by ring
    exact (weightedLinftyNorm_add_le (hQbd (g s) hg12_m).1 (hCbd (g s) hg16_m).1).trans
      (by linarith)
  have hae_g₀ : (weightedLpLift 0 g₀ : T → ℝ) =ᵐ[μB] g₀ :=
    (coeFn_weightedLpLift hg₀_0).mono fun ξ h ↦ by
      simpa only [neg_zero, Real.rpow_zero, one_mul] using h
  have hg₀_lift_mem : MemWeightedLinfty (1 / 2 : ℝ) (weightedLpLift 0 g₀ : T → ℝ) :=
    hg₀.congr_ae hae_g₀.symm
  have hg₀_lift_norm : weightedLinftyNorm (1 / 2 : ℝ) (weightedLpLift 0 g₀ : T → ℝ) =
      weightedLinftyNorm (1 / 2 : ℝ) g₀ :=
    weightedLinftyNorm_congr_ae hae_g₀
  have hcomp : ∀ {μ p C_lin I_Q I_C : ℝ} (hμ0 : 0 ≤ μ)
      (hp : -(3 / 5 : ℝ) * (μ + 1 / 2) + δ = -p)
      (hClin_le : C_lin ≤ Clin) (hIQ_le : I_Q ≤ max I1Q I2Q) (hIC_le : I_C ≤ max I1C I2C)
      (hC_lin_pos : 0 < C_lin) (hIQ0 : 0 ≤ I_Q) (hIC0 : 0 ≤ I_C)
      (hdec : ∀ (u₀ : Lp ℝ ⊤ μB), lpTopToTwo u₀ ∈ (rayleighJeansSpanL2 β γ hpos)ᗮ →
        MemWeightedLinfty (1 / 2 : ℝ) (u₀ : T → ℝ) → ∀ r : ℝ, 0 ≤ r →
          MemWeightedLinfty (-μ) (SL r u₀ : T → ℝ) ∧
            weightedLinftyNorm (-μ) (SL r u₀ : T → ℝ) ≤
              C_lin * timeBracket r ^ (-(3 / 5 : ℝ) * (μ + 1 / 2) + δ) *
                weightedLinftyNorm (1 / 2 : ℝ) (u₀ : T → ℝ))
      (hcvQ : ∀ t : ℝ, 0 ≤ t →
        ∫ s in (0 : ℝ)..t, timeBracket (t - s) ^ (-p) * timeBracket s ^ (-(6 / 5 - 2 * δ)) ≤
          I_Q * timeBracket t ^ (-p))
      (hcvC : ∀ t : ℝ, 0 ≤ t →
        ∫ s in (0 : ℝ)..t, timeBracket (t - s) ^ (-p) * timeBracket s ^ (-(3 / 2 - 3 * δ)) ≤
          I_C * timeBracket t ^ (-p)),
      sSup ((fun t : ℝ ↦ timeBracket t ^ p * weightedLinftyNorm (-μ) (g t)) '' Icc 0 T₀) ≤
        (C₀ / 2) * (weightedLinftyNorm (1 / 2 : ℝ) g₀ + B ^ 2 + B ^ 3) :=
    fun {μ p C_lin I_Q I_C} hμ0 hp hClin_le hIQ_le hIC_le hC_lin_pos hIQ0 hIC0 hdec hcvQ hcvC ↦ by
    refine csSup_le ⟨timeBracket 0 ^ p * weightedLinftyNorm (-μ) (g 0),
      mem_image_of_mem _ ⟨le_rfl, hT⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have hSL_sub : ContinuousOn (fun s ↦ SL (t - s) (weightedLpLift 0 (N s))) (Icc 0 t) :=
      ContinuousOn.clm_apply ((continuous_fputLinearizedSemigroupLinf_nb β γ hpos).comp
        ((continuous_const (y := t)).sub continuous_id)).continuousOn
        (hN_cont.mono (Icc_subset_Icc_right ht.2))
    have hM_sub : ContinuousOn
        (fun s ↦ multDispLp μ hμ0 (SL (t - s) (weightedLpLift 0 (N s)))) (Icc 0 t) :=
      (multDispLp μ hμ0).continuous.comp_continuousOn hSL_sub
    have hM_int : IntervalIntegrable
        (fun s ↦ multDispLp μ hμ0 (SL (t - s) (weightedLpLift 0 (N s)))) volume 0 t :=
      hM_sub.intervalIntegrable_of_Icc ht.1
    have hduhamel_μ : weightedLinftyNorm (-μ) (g t) ≤
        weightedLinftyNorm (-μ) (SL t (weightedLpLift 0 g₀) : T → ℝ) +
          ∫ s in (0 : ℝ)..t, ‖multDispLp μ hμ0 (SL (t - s) (weightedLpLift 0 (N s)))‖ := by
      rw [← norm_weightedLpLift ((hg_mem0 t ht).mono (by linarith)),
        ← multDispLp_weightedLpLift_zero hμ0 (hg_mem0 t ht), hduh t ht, map_add,
        ← (multDispLp μ hμ0).intervalIntegral_comp_comm (hSL_sub.intervalIntegrable_of_Icc ht.1)]
      refine (norm_add_le _ _).trans (add_le_add ?_
        (intervalIntegral.norm_integral_le_integral_norm ht.1))
      rw [(norm_multDispLp_eq hμ0 _).2]
    have hlin_t : weightedLinftyNorm (-μ) (SL t (weightedLpLift 0 g₀) : T → ℝ) ≤
        C_lin * weightedLinftyNorm (1 / 2 : ℝ) g₀ * timeBracket t ^ (-p) := by
      have h1 := (hdec (weightedLpLift 0 g₀) horth₀ hg₀_lift_mem t ht.1).2
      rw [hp, hg₀_lift_norm] at h1; exact h1.trans_eq (by ring)
    have hN_int_maj : ∫ s in (0 : ℝ)..t,
          ‖multDispLp μ hμ0 (SL (t - s) (weightedLpLift 0 (N s)))‖ ≤
        C_lin * (CQ * B ^ 2 * I_Q + CC * B ^ 3 * I_C) * timeBracket t ^ (-p) := by
      let qFn : ℝ → ℝ := fun s ↦ timeBracket (t - s) ^ (-p) * timeBracket s ^ (-(6 / 5 - 2 * δ))
      let cFn : ℝ → ℝ := fun s ↦ timeBracket (t - s) ^ (-p) * timeBracket s ^ (-(3 / 2 - 3 * δ))
      have hq_cont : Continuous qFn :=
        ((continuous_timeBracket_nb.comp
            (continuous_const.sub continuous_id)).rpow continuous_const
          fun s ↦ Or.inl (timeBracket_pos (t - s)).ne').mul
          (continuous_timeBracket_nb.rpow continuous_const fun s ↦ Or.inl (timeBracket_pos s).ne')
      have hc_cont : Continuous cFn :=
        ((continuous_timeBracket_nb.comp
            (continuous_const.sub continuous_id)).rpow continuous_const
          fun s ↦ Or.inl (timeBracket_pos (t - s)).ne').mul
          (continuous_timeBracket_nb.rpow continuous_const fun s ↦ Or.inl (timeBracket_pos s).ne')
      have hq_ii : IntervalIntegrable qFn volume 0 t := hq_cont.intervalIntegrable 0 t
      have hc_ii : IntervalIntegrable cFn volume 0 t := hc_cont.intervalIntegrable 0 t
      have hmono := intervalIntegral.integral_mono_on ht.1 hM_int.norm
        ((hq_ii.const_mul (C_lin * (CQ * B ^ 2))).add (hc_ii.const_mul (C_lin * (CC * B ^ 3))))
        fun s hs ↦ by
          have hsT : s ∈ Icc 0 T₀ := Icc_subset_Icc_right ht.2 hs
          have hN_mem0_s : MemWeightedLinfty 0 (N s) := (hN_mem s hsT).mono (by norm_num)
          have hae_Ns : (weightedLpLift 0 (N s) : T → ℝ) =ᵐ[μB] N s :=
            (coeFn_weightedLpLift hN_mem0_s).mono fun ξ h ↦ by
              simpa only [neg_zero, Real.rpow_zero, one_mul] using h
          have hN_mem12_s : MemWeightedLinfty (1 / 2 : ℝ) (weightedLpLift 0 (N s) : T → ℝ) :=
            (hN_mem s hsT).congr_ae hae_Ns.symm
          have hN_norm_eq : weightedLinftyNorm (1 / 2 : ℝ) (weightedLpLift 0 (N s) : T → ℝ) =
              weightedLinftyNorm (1 / 2) (N s) :=
            weightedLinftyNorm_congr_ae hae_Ns
          have hds := (hdec (weightedLpLift 0 (N s)) (hN_orth s hsT) hN_mem12_s (t - s)
            (sub_nonneg.2 hs.2)).2
          rw [← (norm_multDispLp_eq hμ0 _).2, hp, hN_norm_eq] at hds
          have hnb := hN_bd s hsT
          refine hds.trans ((mul_le_mul_of_nonneg_left hnb
            (mul_nonneg hC_lin_pos.le
              (Real.rpow_nonneg (timeBracket_nonneg (t - s)) _))).trans_eq ?_)
          dsimp only [qFn, cFn]; ring
      rw [intervalIntegral.integral_add (hq_ii.const_mul _) (hc_ii.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
      calc ∫ s in (0 : ℝ)..t, ‖multDispLp μ hμ0 (SL (t - s) (weightedLpLift 0 (N s)))‖
          ≤ (C_lin * (CQ * B ^ 2) * ∫ s in (0 : ℝ)..t, qFn s) +
              C_lin * (CC * B ^ 3) * ∫ s in (0 : ℝ)..t, cFn s := hmono
        _ ≤ C_lin * (CQ * B ^ 2) * (I_Q * timeBracket t ^ (-p)) +
              C_lin * (CC * B ^ 3) * (I_C * timeBracket t ^ (-p)) := by
            dsimp only [qFn, cFn]
            exact add_le_add (mul_le_mul_of_nonneg_left (hcvQ t ht.1)
                (mul_nonneg hC_lin_pos.le (mul_nonneg hCQ.le (sq_nonneg B))))
              (mul_le_mul_of_nonneg_left (hcvC t ht.1)
                (mul_nonneg hC_lin_pos.le (mul_nonneg hCC.le (pow_nonneg hB_nn 3))))
        _ = C_lin * (CQ * B ^ 2 * I_Q + CC * B ^ 3 * I_C) * timeBracket t ^ (-p) := by ring
    have hcan : timeBracket t ^ p * timeBracket t ^ (-p) = 1 := by
      rw [← Real.rpow_add (timeBracket_pos t), add_neg_cancel, Real.rpow_zero]
    have hcomb := hduhamel_μ.trans (add_le_add hlin_t hN_int_maj)
    have hmul_p := mul_le_mul_of_nonneg_left hcomb (Real.rpow_nonneg (timeBracket_nonneg t) p)
    have hcoef_bd : C_lin * (weightedLinftyNorm (1 / 2 : ℝ) g₀ + CQ * B ^ 2 * I_Q +
          CC * B ^ 3 * I_C) ≤
        (C₀ / 2) * (weightedLinftyNorm (1 / 2 : ℝ) g₀ + B ^ 2 + B ^ 3) := by
      have h_half : Clin * max 1 (max (CQ * max I1Q I2Q) (CC * max I1C I2C)) ≤ C₀ / 2 := by
        have := le_max_right Cinit
          (2 * Clin * max 1 (max (CQ * max I1Q I2Q) (CC * max I1C I2C)))
        dsimp only [C₀]; linarith
      have h1_le : C_lin ≤ C₀ / 2 := by
        have hm1 : 1 ≤ max 1 (max (CQ * max I1Q I2Q) (CC * max I1C I2C)) := le_max_left _ _
        calc C_lin ≤ Clin := hClin_le
          _ = Clin * 1 := (mul_one _).symm
          _ ≤ Clin * max 1 (max (CQ * max I1Q I2Q) (CC * max I1C I2C)) :=
              mul_le_mul_of_nonneg_left hm1 (hC_lin_pos.le.trans hClin_le)
          _ ≤ C₀ / 2 := h_half
      have hQ_le : C_lin * (CQ * I_Q) ≤ C₀ / 2 := by
        have hmQ : CQ * I_Q ≤ max 1 (max (CQ * max I1Q I2Q) (CC * max I1C I2C)) :=
          (mul_le_mul_of_nonneg_left hIQ_le hCQ.le).trans
            ((le_max_left _ _).trans (le_max_right _ _))
        exact (mul_le_mul hClin_le hmQ (mul_nonneg hCQ.le hIQ0)
          (hC_lin_pos.le.trans hClin_le)).trans h_half
      have hC_le : C_lin * (CC * I_C) ≤ C₀ / 2 := by
        have hmC : CC * I_C ≤ max 1 (max (CQ * max I1Q I2Q) (CC * max I1C I2C)) :=
          (mul_le_mul_of_nonneg_left hIC_le hCC.le).trans
            ((le_max_right _ _).trans (le_max_right _ _))
        exact (mul_le_mul hClin_le hmC (mul_nonneg hCC.le hIC0)
          (hC_lin_pos.le.trans hClin_le)).trans h_half
      have hwn := weightedLinftyNorm_nonneg (1 / 2 : ℝ) g₀
      have hB2 : 0 ≤ B ^ 2 := sq_nonneg B; have hB3 : 0 ≤ B ^ 3 := pow_nonneg hB_nn 3
      calc C_lin * (weightedLinftyNorm (1 / 2 : ℝ) g₀ + CQ * B ^ 2 * I_Q + CC * B ^ 3 * I_C)
          = C_lin * weightedLinftyNorm (1 / 2 : ℝ) g₀ + (C_lin * (CQ * I_Q)) * B ^ 2 +
              (C_lin * (CC * I_C)) * B ^ 3 := by ring
        _ ≤ (C₀ / 2) * weightedLinftyNorm (1 / 2 : ℝ) g₀ + (C₀ / 2) * B ^ 2 +
              (C₀ / 2) * B ^ 3 := by gcongr
        _ = (C₀ / 2) * (weightedLinftyNorm (1 / 2 : ℝ) g₀ + B ^ 2 + B ^ 3) := by ring
    calc timeBracket t ^ p * weightedLinftyNorm (-μ) (g t)
        ≤ C_lin * (weightedLinftyNorm (1 / 2 : ℝ) g₀ + CQ * B ^ 2 * I_Q + CC * B ^ 3 * I_C) *
            (timeBracket t ^ p * timeBracket t ^ (-p)) :=
          hmul_p.trans_eq (by ring)
      _ = C_lin * (weightedLinftyNorm (1 / 2 : ℝ) g₀ + CQ * B ^ 2 * I_Q + CC * B ^ 3 * I_C) := by
          rw [hcan, mul_one]
      _ ≤ (C₀ / 2) * (weightedLinftyNorm (1 / 2 : ℝ) g₀ + B ^ 2 + B ^ 3) := hcoef_bd
  have hb1 := hcomp (μ := 1 / 6) (p := 2 / 5 - δ) (C_lin := Clin1) (I_Q := I1Q) (I_C := I1C)
    (by norm_num) (by ring) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) hClin1
    hI1Q.le hI1C.le hdec1 hconv1Q hconv1C
  have hb2 := hcomp (μ := 1 / 2) (p := 3 / 5 - δ) (C_lin := Clin2) (I_Q := I2Q) (I_C := I2C)
    (by norm_num) (by ring) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) hClin2
    hI2Q.le hI2C.le hdec2 hconv2Q hconv2C
  have hsum : sSup ((fun t : ℝ ↦ timeBracket t ^ (2 / 5 - δ) *
        weightedLinftyNorm (-(1 / 6 : ℝ)) (g t)) '' Icc 0 T₀) +
      sSup ((fun t : ℝ ↦ timeBracket t ^ (3 / 5 - δ) *
        weightedLinftyNorm (-(1 / 2 : ℝ)) (g t)) '' Icc 0 T₀) ≤
      C₀ * (weightedLinftyNorm (1 / 2 : ℝ) g₀ + B ^ 2 + B ^ 3) := by linarith
  exact ⟨hboot0, hsum⟩

end BootstrapInequality

end Papers.arxiv_2606_01358

end
end
