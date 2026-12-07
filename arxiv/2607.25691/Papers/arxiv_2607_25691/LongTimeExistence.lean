module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuerong Bian, Xu Xu,
"Combinatorial Yamabe flow on infinitely triangulated hyperbolic surfaces",
arXiv:2607.25691 (v2), https://arxiv.org/abs/2607.25691v2. Original paper copyright (c) 2026
Yuerong Bian, Xu Xu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2607_25691.Defs
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import PaperLib.Analysis.ODE.PeanoDissipative
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.MetricSpace.Lipschitz
import Papers.arxiv_2607_25691.Extension
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Long-Time Existence of the Extended Hyperbolic Combinatorial Yamabe Flow

Formalizes Section 5 (*Long-Time Existence of the Extended Hyperbolic Combinatorial Yamabe Flow*,
lines 891–982), including the Evans weak-to-classical $C^1$ regularity lemma for Lipschitz
functions, the truncated finite-subcomplex extended hyperbolic
combinatorial Yamabe flow with its degree-dependent curvature and growth
estimates, and the global $C^1$ existence theorem of
Yuerong Bian and Xu Xu, *Combinatorial Yamabe flow on infinitely triangulated hyperbolic surfaces*,
`arXiv:2607.25691v2`.

## Main declarations

- **Weak-to-classical $C^1$ regularity for Lipschitz functions**:
  `DiscreteConformal.contDiff_one_and_gradient_eq_of_lipschitzWith_weakGradient`,
  `DiscreteConformal.contDiff_one_and_gradient_eq_of_lipschitzWith_ibp`,
  `DiscreteConformal.contDiffOn_one_and_hasDerivAt_Ioo_of_lipschitzOnWith_weakLineDeriv`,
  `DiscreteConformal.contDiffOn_one_and_hasDerivAt_Ioo_of_lipschitzOnWith_ibp`.
- **Truncated finite-subcomplex extended flow and uniform a priori bounds**:
  `DiscreteConformal.IsTruncExtHyperYamabeFlowSol`,
  `DiscreteConformal.exists_isTruncExtHyperYamabeFlowSol`,
  `DiscreteConformal.abs_deriv_truncExtHyperYamabeFlowSol_eq`,
  `DiscreteConformal.abs_deriv_truncExtHyperYamabeFlowSol_le`,
  `DiscreteConformal.lipschitzOnWith_truncExtHyperYamabeFlowSol`,
  `DiscreteConformal.abs_truncExtHyperYamabeFlowSol_sub_le`,
  `DiscreteConformal.abs_truncExtHyperYamabeFlowSol_le`.
- **Arzelà–Ascoli diagonal limit and global long-time existence**:
  `DiscreteConformal.exists_subseq_tendstoUniformlyOn_truncExtHyperYamabeFlowSol`,
  `DiscreteConformal.contDiffOn_one_of_isExtHyperYamabeFlowGlobalSol`,
  `DiscreteConformal.exists_isExtHyperYamabeFlowSol_global`.

## Source correspondence

Corresponds to Yuerong Bian and Xu Xu, *Combinatorial Yamabe flow on infinitely triangulated
hyperbolic surfaces*, `arXiv:2607.25691v2`:
- Section 1 (`\label{thm:longtime}`, lines 231–239) and Section 5 (lines 891–982):
  `exists_isExtHyperYamabeFlowSol_global`, `contDiffOn_one_of_isExtHyperYamabeFlowGlobalSol`.
- Section 5 (`\label{lemma: evans}`, lines 901–905):
  `contDiff_one_and_gradient_eq_of_lipschitzWith_weakGradient`,
  `contDiff_one_and_gradient_eq_of_lipschitzWith_ibp`,
  `contDiffOn_one_and_hasDerivAt_Ioo_of_lipschitzOnWith_weakLineDeriv`,
  `contDiffOn_one_and_hasDerivAt_Ioo_of_lipschitzOnWith_ibp`.
- Section 5 (`\label{eq: ieyf}`, lines 907–971):
  `IsTruncExtHyperYamabeFlowSol`, `exists_isTruncExtHyperYamabeFlowSol`,
  `abs_deriv_truncExtHyperYamabeFlowSol_eq`, `abs_deriv_truncExtHyperYamabeFlowSol_le`,
  `lipschitzOnWith_truncExtHyperYamabeFlowSol`, `abs_truncExtHyperYamabeFlowSol_sub_le`,
  `abs_truncExtHyperYamabeFlowSol_le`,
  `exists_subseq_tendstoUniformlyOn_truncExtHyperYamabeFlowSol`.

## Formalization Notes

None.
-/

@[expose] public section

namespace DiscreteConformal

open Filter Function MeasureTheory Metric Set TopologicalSpace
open PreAbstractSimplicialComplex AbstractSimplicialComplex
open scoped ContDiff Distributions Gradient NNReal RealInnerProductSpace Topology

/-! ### 1. Weak-to-Classical $C^1$ Regularity for Lipschitz Functions -/

section EvansWeakToClassical

/-- Canonical linear isometry equivalence between `EuclideanSpace ℝ (Fin 1)` and `ℝ`. -/
private noncomputable def euclideanFinOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv :=
    { toFun := fun x ↦ x 0
      invFun := fun s ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ s)
      left_inv := fun x ↦ by
        ext i; rw [Subsingleton.elim i 0]
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

/-- A globally Lipschitz function `f : EuclideanSpace ℝ (Fin n) → ℝ` whose weak Fréchet derivative
is represented by a continuous vector field `g` (`x ↦ innerSL ℝ (g x)`) belongs to
$C^1(\mathbb{R}^n)$ and satisfies `gradient f x = g x` at every point `x`. -/
theorem contDiff_one_and_gradient_eq_of_lipschitzWith_weakGradient {n : ℕ} {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LipschitzWith K f)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg : Continuous g)
    (hweak : TauCeti.HasWeakFDerivOn MeasureTheory.volume ⊤ f (fun x ↦ innerSL ℝ (g x))) :
    ContDiff ℝ 1 f ∧ ∀ x, gradient f x = g x := by
  have hf_cont : ContinuousOn f (⊤ : Opens (EuclideanSpace ℝ (Fin n))) :=
    hf.continuous.continuousOn
  have hU_cont : Continuous (fun x ↦ innerSL ℝ (g x)) :=
    (innerSL ℝ).continuous.comp hg
  have hU_cd0 : ContDiffOn ℝ (0 : ℕ∞) (fun x ↦ innerSL ℝ (g x))
      (⊤ : Opens (EuclideanSpace ℝ (Fin n))) :=
    contDiffOn_zero.mpr hU_cont.continuousOn
  have hcd_top := hweak.contDiffOn_succ hf_cont hU_cd0
  have hcd : ContDiff ℝ 1 f := by
    rw [← contDiffOn_univ]
    simpa using hcd_top
  refine ⟨hcd, fun x ↦ ?_⟩
  have hfd : HasFDerivAt f (innerSL ℝ (g x)) x :=
    hweak.hasFDerivAt_of_continuousOn hf_cont hU_cont.continuousOn (mem_univ x)
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, hfd.fderiv, innerSL_apply_apply]

/-- Unbundled integration-by-parts form of weak-to-classical $C^1$ regularity on
`EuclideanSpace ℝ (Fin n)`: if `f` is globally Lipschitz, `g` is continuous, and
`∫ x, f x • gradient φ x = -∫ x, φ x • g x` holds for every smooth compactly supported test
function `φ`, then `f` is $C^1$ and `gradient f x = g x` everywhere. -/
theorem contDiff_one_and_gradient_eq_of_lipschitzWith_ibp {n : ℕ} {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LipschitzWith K f)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg : Continuous g)
    (hibp : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, f x • gradient φ x = -∫ x, φ x • g x) :
    ContDiff ℝ 1 f ∧ ∀ x, gradient f x = g x := by
  have hweak : TauCeti.HasWeakFDerivOn MeasureTheory.volume ⊤ f (fun x ↦ innerSL ℝ (g x)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hu : LocallyIntegrableOn f (⊤ : Opens (EuclideanSpace ℝ (Fin n))) volume :=
      hf.continuous.locallyIntegrable.locallyIntegrableOn _
    have hu' : LocallyIntegrableOn (fun x ↦ innerSL ℝ (g x) v)
        (⊤ : Opens (EuclideanSpace ℝ (Fin n))) volume :=
      (hg.inner continuous_const).locallyIntegrable.locallyIntegrableOn _
    rw [TauCeti.hasWeakLineDerivOn_iff hu hu']
    intro φ hφ hφc _
    have hgrad_eq : gradient φ = fun x ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ φ x) := rfl
    have hgrad_cont : Continuous (gradient φ) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        (hφ.continuous_fderiv (by simp))
    have hgrad_supp : HasCompactSupport (gradient φ) := by
      rw [hgrad_eq]
      exact (hφc.fderiv ℝ).comp_left (map_zero _)
    have hint_lhs : Integrable (fun x ↦ f x • gradient φ x) volume :=
      (hf.continuous.smul hgrad_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.smul_left hgrad_supp)
    have hint_rhs : Integrable (fun x ↦ φ x • g x) volume :=
      (hφ.continuous.smul hg).integrable_of_hasCompactSupport
        (HasCompactSupport.smul_right hφc)
    have hpair := congrArg (fun w ↦ innerSL ℝ v w) (hibp φ hφ hφc)
    rw [map_neg, ← ContinuousLinearMap.integral_comp_comm (innerSL ℝ v) hint_lhs,
      ← ContinuousLinearMap.integral_comp_comm (innerSL ℝ v) hint_rhs] at hpair
    have hlhs : (fun x ↦ innerSL ℝ v (f x • gradient φ x)) =
        fun x ↦ lineDeriv ℝ φ x v • f x := by
      ext x
      have hdiff : DifferentiableAt ℝ φ x := (hφ.differentiable (by simp)) x
      rw [map_smul, innerSL_apply_apply, real_inner_comm, inner_gradient_left,
        hdiff.lineDeriv_eq_fderiv, smul_eq_mul, smul_eq_mul, mul_comm]
    have hrhs : (fun x ↦ innerSL ℝ v (φ x • g x)) =
        fun x ↦ φ x • innerSL ℝ (g x) v := by
      ext x
      rw [map_smul, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
    simpa only [Function.comp_def, hlhs, hrhs] using hpair
  exact contDiff_one_and_gradient_eq_of_lipschitzWith_weakGradient hf hg hweak

/-- One-dimensional weak-line-derivative specialization: if `f : ℝ → ℝ` is Lipschitz on `(a, b)`,
`g : ℝ → ℝ` is continuous on `(a, b)`, and `f` has weak line derivative `g` in direction `1` on
`⟨Set.Ioo a b, isOpen_Ioo⟩`, then `f` is $C^1$ on `(a, b)` and `HasDerivAt f (g t) t` holds for
every `t ∈ Set.Ioo a b`. -/
theorem contDiffOn_one_and_hasDerivAt_Ioo_of_lipschitzOnWith_weakLineDeriv {a b : ℝ} {K : ℝ≥0}
    {f g : ℝ → ℝ} (hf : LipschitzOnWith K f (Ioo a b)) (hg : ContinuousOn g (Ioo a b))
    (hweak : TauCeti.HasWeakLineDerivOn MeasureTheory.volume ⟨Ioo a b, isOpen_Ioo⟩ f g 1) :
    ContDiffOn ℝ 1 f (Ioo a b) ∧ ∀ t ∈ Ioo a b, HasDerivAt f (g t) t := by
  have hf_cont : ContinuousOn f (Ioo a b) := hf.continuousOn
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  let U : ℝ → ℝ →L[ℝ] ℝ := fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g x)
  have hU_one : ∀ x, U x 1 = g x := fun x ↦ by simp [U]
  have hweakF : TauCeti.HasWeakFDerivOn MeasureTheory.volume Ω f U := by
    refine (Module.Basis.singleton Unit ℝ).hasWeakFDerivOn_of_forall hweak.locallyIntegrableOn
      fun _ ↦ ?_
    simpa [Module.Basis.singleton_apply, hU_one] using hweak
  have hU_cont : ContinuousOn U Ω := by
    have hlin : Continuous (fun y : ℝ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) y) :=
      (isBoundedBilinearMap_smulRight : IsBoundedBilinearMap ℝ _).continuous_right
    exact hlin.comp_continuousOn hg
  have hcd0 : ContDiffOn ℝ (0 : ℕ∞) U Ω := contDiffOn_zero.mpr hU_cont
  have hcd1 : ContDiffOn ℝ 1 f (Ioo a b) := by
    simpa [Ω] using hweakF.contDiffOn_succ hf_cont hcd0
  refine ⟨hcd1, fun t ht ↦ ?_⟩
  have hfd := hweakF.hasFDerivAt_of_continuousOn hf_cont hU_cont ht
  simpa [U] using hfd.hasDerivAt

/-- Localized smooth cutoff reduction from `Set.Ioo a b` to a globally Lipschitz function on `ℝ`
satisfying integration by parts on all of `ℝ` around an interior point `t₀ ∈ Set.Ioo a b`. -/
private lemma exists_global_lipschitz_cutoff_ibp {a b : ℝ} {K : ℝ≥0} {f g : ℝ → ℝ}
    (hf : LipschitzOnWith K f (Ioo a b)) (hg : ContinuousOn g (Ioo a b))
    (hibp : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      ∫ t, f t * deriv φ t = -∫ t, g t * φ t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) :
    ∃ (K₁ : ℝ≥0) (f₁ g₁ : ℝ → ℝ),
      LipschitzWith K₁ f₁ ∧ Continuous g₁ ∧ f₁ =ᶠ[𝓝 t₀] f ∧ g₁ t₀ = g t₀ ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          ∫ s, f₁ s * deriv φ s = -∫ s, g₁ s * φ s := by
  have hd_min : 0 < min (t₀ - a) (b - t₀) := lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2)
  let r : ℝ := min (t₀ - a) (b - t₀) / 2
  have hr : 0 < r := half_pos hd_min
  have hsub_closed : closedBall t₀ r ⊆ Ioo a b := by
    intro s hs
    rw [Real.closedBall_eq_Icc] at hs
    have hr1 : r < t₀ - a := (half_lt_self hd_min).trans_le (min_le_left _ _)
    have hr2 : r < b - t₀ := (half_lt_self hd_min).trans_le (min_le_right _ _)
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let χ : ContDiffBump t₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hχ_smooth : ContDiff ℝ ∞ (χ : ℝ → ℝ) := χ.contDiff
  have hχ_supp : tsupport (χ : ℝ → ℝ) = closedBall t₀ r := χ.tsupport_eq
  have hχ_cs : HasCompactSupport (χ : ℝ → ℝ) := χ.hasCompactSupport
  have hf_lip_ball : LipschitzOnWith K f (closedBall t₀ r) := hf.mono hsub_closed
  obtain ⟨Mf, hMf⟩ := (isCompact_closedBall t₀ r).exists_bound_of_continuousOn
    hf_lip_ball.continuousOn
  let fclamp : ℝ → ℝ := fun s ↦ f (max (t₀ - r) (min s (t₀ + r)))
  have hclamp_mem : ∀ s, max (t₀ - r) (min s (t₀ + r)) ∈ closedBall t₀ r := fun s ↦ by
    rw [Real.closedBall_eq_Icc]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hclamp_eq : ∀ s ∈ closedBall t₀ r, fclamp s = f s := fun s hs ↦ by
    rw [Real.closedBall_eq_Icc] at hs
    simp [fclamp, min_eq_left hs.2, max_eq_right hs.1]
  have hclamp_lip : LipschitzWith K fclamp := by
    have hproj : LipschitzWith 1 (fun s : ℝ ↦ max (t₀ - r) (min s (t₀ + r))) :=
      (LipschitzWith.id.min_const (t₀ + r)).const_max (t₀ - r)
    have hcomp := hf_lip_ball.comp (hproj.lipschitzOnWith (s := univ)) fun s _ ↦ hclamp_mem s
    rwa [mul_one, lipschitzOnWith_univ] at hcomp
  have hd_cs : HasCompactSupport (deriv (χ : ℝ → ℝ)) := hχ_cs.fderiv_apply ℝ (1 : ℝ)
  obtain ⟨Mχ, hMχ⟩ := hd_cs.exists_bound_of_continuous (hχ_smooth.continuous_deriv (by simp))
  let Kχ : ℝ≥0 := ⟨max Mχ 0, le_max_right _ _⟩
  have hχ_lip : LipschitzWith Kχ (χ : ℝ → ℝ) := by
    refine lipschitzWith_of_nnNorm_deriv_le (hχ_smooth.differentiable (by simp)) fun s ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hMχ s).trans (le_max_left _ _)
  let f₁ : ℝ → ℝ := fun s ↦ χ s * f s
  have hf₁_eq_clamp : f₁ = fun s ↦ χ s * fclamp s := by
    ext s
    by_cases hs : s ∈ closedBall t₀ r
    · simp [f₁, hclamp_eq s hs]
    · simp [f₁, image_eq_zero_of_notMem_tsupport (hχ_supp ▸ hs)]
  let Mf_nn : ℝ≥0 := ⟨max Mf 0, le_max_right _ _⟩
  let Kf₁ : ℝ≥0 := Kχ * Mf_nn + K
  have hf₁_lip : LipschitzWith Kf₁ f₁ := by
    rw [hf₁_eq_clamp]
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, show χ x * fclamp x - χ y * fclamp y =
      (χ x - χ y) * fclamp x + χ y * (fclamp x - fclamp y) by ring]
    have hfx : |fclamp x| ≤ (Mf_nn : ℝ) :=
      (Real.norm_eq_abs _ ▸ hMf _ (hclamp_mem x)).trans (le_max_left _ _)
    have hχy : |χ y| ≤ 1 := (abs_of_nonneg χ.nonneg).trans_le χ.le_one
    have hd1 : |χ x - χ y| ≤ Kχ * dist x y := by simpa [Real.dist_eq] using hχ_lip.dist_le_mul x y
    have hd2 : |fclamp x - fclamp y| ≤ K * dist x y := by
      simpa [Real.dist_eq] using hclamp_lip.dist_le_mul x y
    calc |(χ x - χ y) * fclamp x + χ y * (fclamp x - fclamp y)|
        ≤ |(χ x - χ y) * fclamp x| + |χ y * (fclamp x - fclamp y)| := abs_add_le _ _
      _ = |χ x - χ y| * |fclamp x| + |χ y| * |fclamp x - fclamp y| := by rw [abs_mul, abs_mul]
      _ ≤ (Kχ * dist x y) * (Mf_nn : ℝ) + 1 * (K * dist x y) := by gcongr
      _ = (Kf₁ : ℝ) * dist x y := by dsimp [Kf₁]; ring
  let g₁ : ℝ → ℝ := fun s ↦
    if s ∈ Ioo a b then deriv (χ : ℝ → ℝ) s * f s + χ s * g s else 0
  have hg₁_zero : ∀ s, s ∉ closedBall t₀ r → g₁ s = 0 := by
    intro s hs
    dsimp only [g₁]
    split_ifs with hab
    · simp [image_eq_zero_of_notMem_tsupport (hχ_supp ▸ hs),
        image_eq_zero_of_notMem_tsupport fun hm ↦ hs (hχ_supp ▸ tsupport_deriv_subset hm)]
    · rfl
  have hg₁_on : EqOn (fun s ↦ deriv (χ : ℝ → ℝ) s * f s + χ s * g s) g₁ (Ioo a b) :=
    fun s hs ↦ (ite_eq_left hs).symm
  have hg₁_cont : Continuous g₁ := by
    rw [continuous_iff_continuousAt]
    intro s
    by_cases hs : s ∈ Ioo a b
    · have hcont_on : ContinuousOn (fun τ ↦ deriv (χ : ℝ → ℝ) τ * f τ + χ τ * g τ) (Ioo a b) :=
        ((hχ_smooth.continuous_deriv (by simp)).continuousOn.mul hf.continuousOn).add
          (hχ_smooth.continuous.continuousOn.mul hg)
      exact (hcont_on.congr hg₁_on.symm).continuousAt (isOpen_Ioo.mem_nhds hs)
    · have hopen_compl : (closedBall t₀ r)ᶜ ∈ 𝓝 s :=
        isClosed_closedBall.isOpen_compl.mem_nhds fun hm ↦ hs (hsub_closed hm)
      exact continuousAt_const.congr
        (Filter.EventuallyEq.symm (by filter_upwards [hopen_compl] with τ hτ using hg₁_zero τ hτ))
  have hχ_one_ev : (χ : ℝ → ℝ) =ᶠ[𝓝 t₀] fun _ ↦ (1 : ℝ) := χ.eventuallyEq_one
  have hf₁_ev : f₁ =ᶠ[𝓝 t₀] f := by
    filter_upwards [hχ_one_ev] with s hs; dsimp [f₁]; rw [hs, one_mul]
  have hg₁_t₀ : g₁ t₀ = g t₀ := by
    have hdχ0 : deriv (χ : ℝ → ℝ) t₀ = 0 := by rw [hχ_one_ev.deriv_eq, deriv_const]
    have hχ1 : χ t₀ = 1 := χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le)
    rw [hg₁_on.symm ht₀]; dsimp only; rw [hdχ0, hχ1, zero_mul, one_mul, zero_add]
  refine ⟨Kf₁, f₁, g₁, hf₁_lip, hg₁_cont, hf₁_ev, hg₁_t₀, fun φ hφ hφc ↦ ?_⟩
  let ψ : ℝ → ℝ := fun s ↦ χ s * φ s
  have hψ_smooth : ContDiff ℝ ∞ ψ := hχ_smooth.mul hφ
  have hψ_supp_sub : tsupport ψ ⊆ closedBall t₀ r :=
    Subset.trans (tsupport_mul_subset_left (f := (χ : ℝ → ℝ)) (g := φ)) hχ_supp.subset
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall t₀ r)
      ((subset_tsupport ψ).trans hψ_supp_sub)
  have hψ_ioo : tsupport ψ ⊆ Ioo a b := hψ_supp_sub.trans hsub_closed
  have hibp_ψ := hibp ψ hψ_smooth hψ_cs hψ_ioo
  have hint_term1 : Integrable (fun s ↦ f s * (deriv (χ : ℝ → ℝ) s * φ s)) volume := by
    have heq1 : (fun s ↦ f s * (deriv (χ : ℝ → ℝ) s * φ s)) =
        fun s ↦ fclamp s * deriv (χ : ℝ → ℝ) s * φ s := by
      ext s
      by_cases hs : s ∈ closedBall t₀ r
      · rw [hclamp_eq s hs]; ring
      · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hs (hχ_supp ▸ tsupport_deriv_subset hm)]
    rw [heq1]
    exact ((hclamp_lip.continuous.mul (hχ_smooth.continuous_deriv (by simp))).mul
      hφ.continuous).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hφc)
  have hint_term2 : Integrable (fun s ↦ f s * (χ s * deriv φ s)) volume := by
    have heq2 : (fun s ↦ f s * (χ s * deriv φ s)) = fun s ↦ f₁ s * deriv φ s := by
      ext s; dsimp [f₁]; ring
    rw [heq2]
    exact (hf₁_lip.continuous.mul (hφ.continuous_deriv (by simp))
      ).integrable_of_hasCompactSupport (HasCompactSupport.mul_left (hφc.fderiv_apply ℝ (1 : ℝ)))
  have hlhs_split : ∫ s, f s * deriv ψ s =
      (∫ s, f s * (deriv (χ : ℝ → ℝ) s * φ s)) + ∫ s, f₁ s * deriv φ s := by
    have hpt : (fun s ↦ f s * deriv ψ s) =
        fun s ↦ f s * (deriv (χ : ℝ → ℝ) s * φ s) + f s * (χ s * deriv φ s) := by
      ext s; dsimp [ψ]
      rw [deriv_fun_mul ((hχ_smooth.differentiable (by simp)) s) ((hφ.differentiable (by simp)) s)]
      ring
    rw [hpt, integral_add hint_term1 hint_term2,
      show (fun s ↦ f s * (χ s * deriv φ s)) = fun s ↦ f₁ s * deriv φ s by ext s; dsimp [f₁]; ring]
  have hrhs_g₁ : ∫ s, g₁ s * φ s =
      (∫ s, f s * (deriv (χ : ℝ → ℝ) s * φ s)) + ∫ s, g s * ψ s := by
    let ψ_tf : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ) := ⟨ψ, hψ_smooth, hψ_cs, hψ_ioo⟩
    have hint_gψ : Integrable (fun s ↦ g s * ψ s) volume := by
      simpa [ψ_tf, mul_comm] using
        ψ_tf.integrable_smul (hg.locallyIntegrableOn isOpen_Ioo.measurableSet)
    have hpt_g₁ : (fun s ↦ g₁ s * φ s) =
        fun s ↦ f s * (deriv (χ : ℝ → ℝ) s * φ s) + g s * ψ s := by
      ext s; dsimp only [g₁, ψ]; split_ifs with hs
      · ring
      · have hnot : s ∉ closedBall t₀ r := fun hm ↦ hs (hsub_closed hm)
        simp [image_eq_zero_of_notMem_tsupport (hχ_supp ▸ hnot),
          image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hχ_supp ▸ tsupport_deriv_subset hm)]
    rw [hpt_g₁, integral_add hint_term1 hint_gψ]
  linarith [hibp_ψ, hlhs_split, hrhs_g₁]

/-- One-dimensional interval corollary of weak-to-classical $C^1$ regularity: if `f : ℝ → ℝ` is
Lipschitz on `Set.Ioo a b`, `g : ℝ → ℝ` is continuous on `Set.Ioo a b`, and
`∫ t, f t * deriv φ t = -∫ t, g t * φ t` holds for every smooth compactly supported test function
`φ : ℝ → ℝ` with `tsupport φ ⊆ Set.Ioo a b`, then `f` is $C^1$ on `Set.Ioo a b` and satisfies
`HasDerivAt f (g t) t` for every `t ∈ Set.Ioo a b`. -/
theorem contDiffOn_one_and_hasDerivAt_Ioo_of_lipschitzOnWith_ibp {a b : ℝ} {K : ℝ≥0}
    {f g : ℝ → ℝ} (hf : LipschitzOnWith K f (Ioo a b)) (hg : ContinuousOn g (Ioo a b))
    (hibp : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      ∫ t, f t * deriv φ t = -∫ t, g t * φ t) :
    ContDiffOn ℝ 1 f (Ioo a b) ∧ ∀ t ∈ Ioo a b, HasDerivAt f (g t) t := by
  have hab_deriv : ∀ t₀ ∈ Ioo a b, HasDerivAt f (g t₀) t₀ := by
    intro t₀ ht₀
    obtain ⟨Kf₁, f₁, g₁, hf₁_lip, hg₁_cont, hf₁_ev, hg₁_t₀, hf₁_ibp_real⟩ :=
      exists_global_lipschitz_cutoff_ibp hf hg hibp ht₀
    let e1 := euclideanFinOneEquiv
    have he1_mp : MeasurePreserving e1 volume volume := e1.measurePreserving
    let F1 : EuclideanSpace ℝ (Fin 1) → ℝ := f₁ ∘ e1
    let G1 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ e1.symm (g₁ (e1 x))
    have hF1_lip : LipschitzWith (Kf₁ * 1) F1 := hf₁_lip.comp e1.isometry.lipschitzWith
    have hG1_cont : Continuous G1 := e1.symm.continuous.comp (hg₁_cont.comp e1.continuous)
    have hF1_ibp : ∀ ψ : EuclideanSpace ℝ (Fin 1) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ x, F1 x • gradient ψ x = -∫ x, ψ x • G1 x := by
      intro ψ hψ hψc
      let φ : ℝ → ℝ := ψ ∘ e1.symm
      have hφ_smooth : ContDiff ℝ ∞ φ := hψ.comp e1.symm.contDiff
      have hφ_cs : HasCompactSupport φ := hψc.comp_homeomorph e1.symm.toHomeomorph
      have hgrad_ψ : ∀ x, gradient ψ x = e1.symm (deriv φ (e1 x)) := fun x ↦ by
        apply ext_inner_right ℝ
        intro v
        have hcomp_eq : ψ = φ ∘ e1 := by ext y; simp [φ]
        have hfd : HasFDerivAt ψ
            ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv φ (e1 x))).comp
              e1.toContinuousLinearEquiv.toContinuousLinearMap) x := by
          rw [hcomp_eq]
          exact (((hφ_smooth.differentiable (by simp)) (e1 x)).hasDerivAt.hasFDerivAt).comp x
            e1.toContinuousLinearEquiv.hasFDerivAt
        rw [inner_gradient_left, hfd.fderiv, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
          ← e1.inner_map_map, e1.apply_symm_apply, real_inner_eq_re_inner, RCLike.inner_apply,
          conj_trivial, RCLike.re_to_real]
        change e1 v * deriv φ (e1 x) = e1 v * deriv φ (e1 x)
        rfl
      have hlhs_eq : ∫ x, F1 x • gradient ψ x = e1.symm (∫ s, f₁ s * deriv φ s) := by
        have hpt : (fun x ↦ F1 x • gradient ψ x) =
            fun x ↦ e1.symm ((f₁ (e1 x)) * deriv φ (e1 x)) := by
          ext x; rw [hgrad_ψ x, ← map_smul]; rfl
        have hint : Integrable (fun s ↦ f₁ s * deriv φ s) volume :=
          (hf₁_lip.continuous.mul (hφ_smooth.continuous_deriv (by simp))
            ).integrable_of_hasCompactSupport
            (HasCompactSupport.mul_left (hφ_cs.fderiv_apply ℝ (1 : ℝ)))
        rw [hpt]
        have hclm := ContinuousLinearMap.integral_comp_comm
          e1.symm.toContinuousLinearEquiv.toContinuousLinearMap
          (he1_mp.integrable_comp_of_integrable hint)
        have hmp_int : ∫ x, f₁ (e1 x) * deriv φ (e1 x) = ∫ s, f₁ s * deriv φ s :=
          he1_mp.integral_comp' (f := e1.toMeasurableEquiv) (g := fun s ↦ f₁ s * deriv φ s)
        simpa [Function.comp_def, hmp_int] using hclm
      have hrhs_eq : ∫ x, ψ x • G1 x = e1.symm (∫ s, g₁ s * φ s) := by
        have hpt : (fun x ↦ ψ x • G1 x) = fun x ↦ e1.symm (g₁ (e1 x) * φ (e1 x)) := by
          ext x; simp [G1, φ, ← map_smul, smul_eq_mul, mul_comm]
        have hint : Integrable (fun s ↦ g₁ s * φ s) volume :=
          (hg₁_cont.mul hφ_smooth.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.mul_left hφ_cs)
        rw [hpt]
        have hclm := ContinuousLinearMap.integral_comp_comm
          e1.symm.toContinuousLinearEquiv.toContinuousLinearMap
          (he1_mp.integrable_comp_of_integrable hint)
        have hmp_int : ∫ x, g₁ (e1 x) * φ (e1 x) = ∫ s, g₁ s * φ s :=
          he1_mp.integral_comp' (f := e1.toMeasurableEquiv) (g := fun s ↦ g₁ s * φ s)
        simpa [Function.comp_def, hmp_int] using hclm
      rw [hlhs_eq, hrhs_eq, hf₁_ibp_real φ hφ_smooth hφ_cs, map_neg]
    obtain ⟨hF1_cd, hF1_grad⟩ :=
      contDiff_one_and_gradient_eq_of_lipschitzWith_ibp hF1_lip hG1_cont hF1_ibp
    have hf₁_eq_F1 : f₁ = F1 ∘ e1.symm := by ext s; simp [F1]
    have hf₁_hasDeriv : HasDerivAt f₁ (g₁ t₀) t₀ := by
      have hfd_F1 : HasFDerivAt F1 (fderiv ℝ F1 (e1.symm t₀)) (e1.symm t₀) :=
        ((hF1_cd.differentiable one_ne_zero) (e1.symm t₀)).hasFDerivAt
      have hfd_f₁ : HasFDerivAt f₁
          ((fderiv ℝ F1 (e1.symm t₀)).comp e1.symm.toContinuousLinearEquiv.toContinuousLinearMap)
          t₀ := by
        rw [hf₁_eq_F1]
        exact hfd_F1.comp t₀ e1.symm.toContinuousLinearEquiv.hasFDerivAt
      have hd_f₁ := hfd_f₁.hasDerivAt
      have hval : ((fderiv ℝ F1 (e1.symm t₀)).comp
          e1.symm.toContinuousLinearEquiv.toContinuousLinearMap) 1 = g₁ t₀ := by
        rw [ContinuousLinearMap.comp_apply, ← inner_gradient_left, hF1_grad (e1.symm t₀)]
        dsimp [G1]
        rw [← e1.inner_map_map, e1.apply_symm_apply]
        change ⟪g₁ t₀, e1 (e1.symm 1)⟫ = g₁ t₀
        rw [e1.apply_symm_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
          RCLike.re_to_real, one_mul]
      rwa [hval] at hd_f₁
    rw [hg₁_t₀] at hf₁_hasDeriv
    exact hf₁_hasDeriv.congr_of_eventuallyEq hf₁_ev.symm
  refine ⟨?_, hab_deriv⟩
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun t ht ↦ (hab_deriv t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hg.congr fun t ht ↦ (hab_deriv t ht).deriv

end EvansWeakToClassical

/-! ### 2. Truncated Finite-Subcomplex Extended Flow and Uniform Estimates -/

section TruncatedExtendedFlow

variable {V : Type*}

/-- A time-dependent conformal factor `un : ℝ → V → ℝ` solves the truncated extended hyperbolic
combinatorial Yamabe flow on the radius-`n` exhaustion subcomplex centered at `i₀` if `un 0 = u0`,
interior vertices `j ∈ subcomplexInnerVerts T i₀ n` evolve by
$\frac{du_j^{[n]}}{dt} = -\widetilde{K}_j(u^{[n]})$ on `[0, ∞)`, and all complement vertices stay
frozen at `u0 j` on `[0, ∞)`. -/
def IsTruncExtHyperYamabeFlowSol (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u0 : V → ℝ) (i₀ : V) (n : ℕ) (un : ℝ → V → ℝ) : Prop :=
  un 0 = u0 ∧
    (∀ j ∈ subcomplexInnerVerts T i₀ n, ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ un s j) (-extHyperCurvature T d₀ (un t) j) (Ici 0) t) ∧
    ∀ j : V, j ∉ subcomplexInnerVerts T i₀ n → ∀ t ∈ Ici (0 : ℝ), un t j = u0 j

lemma isTruncExtHyperYamabeFlowSol_def (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u0 : V → ℝ) (i₀ : V) (n : ℕ) (un : ℝ → V → ℝ) :
    IsTruncExtHyperYamabeFlowSol T d₀ u0 i₀ n un ↔
      un 0 = u0 ∧
        (∀ j ∈ subcomplexInnerVerts T i₀ n, ∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt (fun s ↦ un s j) (-extHyperCurvature T d₀ (un t) j) (Ici 0) t) ∧
        ∀ j : V, j ∉ subcomplexInnerVerts T i₀ n → ∀ t ∈ Ici (0 : ℝ), un t j = u0 j := Iff.rfl

@[simp, grind =]
lemma isTruncExtHyperYamabeFlowSol_iff {T : AbstractSimplicialComplex V} {d₀ : V → V → ℝ}
    {u0 : V → ℝ} {i₀ : V} {n : ℕ} {un : ℝ → V → ℝ} :
    IsTruncExtHyperYamabeFlowSol T d₀ u0 i₀ n un ↔
      un 0 = u0 ∧
        (∀ j ∈ subcomplexInnerVerts T i₀ n, ∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt (fun s ↦ un s j) (-extHyperCurvature T d₀ (un t) j) (Ici 0) t) ∧
        ∀ j : V, j ∉ subcomplexInnerVerts T i₀ n → ∀ t ∈ Ici (0 : ℝ), un t j = u0 j := Iff.rfl

/-- Every vertex coordinate of a truncated extended flow solution has right derivative on `[0, ∞)`:
`-extHyperCurvature T d₀ (un t) j` if `j ∈ subcomplexInnerVerts T i₀ n`, and `0` otherwise. -/
private lemma hasDerivWithinAt_of_isTruncExtHyperYamabeFlowSol
    {T : AbstractSimplicialComplex V} {d₀ : V → V → ℝ} {u0 : V → ℝ} {i₀ : V} {n : ℕ}
    {un : ℝ → V → ℝ} (hun : IsTruncExtHyperYamabeFlowSol T d₀ u0 i₀ n un) (j : V) :
    ∃ f' : ℝ → ℝ, (∀ t ∈ Ici (0 : ℝ), |f' t| ≤ |extHyperCurvature T d₀ (un t) j|) ∧
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ un s j) (f' t) (Ici 0) t := by
  rw [isTruncExtHyperYamabeFlowSol_def] at hun
  by_cases hj : j ∈ subcomplexInnerVerts T i₀ n
  · refine ⟨fun t ↦ -extHyperCurvature T d₀ (un t) j, fun t _ ↦ by simp,
      fun t ht ↦ hun.2.1 j hj t ht⟩
  · refine ⟨fun _ ↦ 0, fun t _ ↦ by simp, fun t ht ↦ ?_⟩
    exact (hasDerivWithinAt_const t (Ici (0 : ℝ)) (u0 j)).congr (fun s hs ↦ hun.2.2 j hj s hs)
      (hun.2.2 j hj t ht)

/-- Pointwise derivative identity $|\frac{du_j^{[n]}}{dt}| = |\widetilde{K}_j(u^{[n]})|$ on `[0, ∞)`
for interior vertices `j ∈ subcomplexInnerVerts T i₀ n`. -/
theorem abs_deriv_truncExtHyperYamabeFlowSol_eq {T : AbstractSimplicialComplex V}
    {d₀ : V → V → ℝ} {u0 : V → ℝ} {i₀ : V} {n : ℕ} {un : ℝ → V → ℝ}
    (hun : IsTruncExtHyperYamabeFlowSol T d₀ u0 i₀ n un)
    {j : V} (hj : j ∈ subcomplexInnerVerts T i₀ n) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    |derivWithin (fun s ↦ un s j) (Ici 0) t| = |extHyperCurvature T d₀ (un t) j| := by
  rw [isTruncExtHyperYamabeFlowSol_def] at hun
  rw [(hun.2.1 j hj t ht).derivWithin (uniqueDiffOn_Ici 0 t ht), abs_neg]

/-- Uniform time-derivative bound $|\frac{du_j^{[n]}}{dt}| \le (2 + \deg(j))\pi$ on `[0, ∞)` for
every vertex `j : V` along a truncated extended flow solution. -/
theorem abs_deriv_truncExtHyperYamabeFlowSol_le {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} {u0 : V → ℝ} {i₀ : V} {n : ℕ}
    {un : ℝ → V → ℝ} (hun : IsTruncExtHyperYamabeFlowSol T d₀ u0 i₀ n un)
    (j : V) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    |derivWithin (fun s ↦ un s j) (Ici 0) t| ≤ (2 + (vertexDegree T j : ℝ)) * Real.pi := by
  obtain ⟨f', hf'_le, hf'_deriv⟩ := hasDerivWithinAt_of_isTruncExtHyperYamabeFlowSol hun j
  rw [(hf'_deriv t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)]
  exact (hf'_le t ht).trans (abs_extHyperCurvature_le hT d₀ (un t) j)

/-- Uniform Lipschitz continuity of every vertex trajectory `t ↦ un t j` on `[0, ∞)` with Lipschitz
constant `(2 + vertexDegree T j) * π`. -/
theorem lipschitzOnWith_truncExtHyperYamabeFlowSol {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} {u0 : V → ℝ} {i₀ : V} {n : ℕ}
    {un : ℝ → V → ℝ} (hun : IsTruncExtHyperYamabeFlowSol T d₀ u0 i₀ n un) (j : V) :
    LipschitzOnWith ⟨(2 + (vertexDegree T j : ℝ)) * Real.pi, by positivity⟩
      (fun t ↦ un t j) (Ici 0) := by
  let C : ℝ≥0 := ⟨(2 + (vertexDegree T j : ℝ)) * Real.pi, by positivity⟩
  obtain ⟨f', hf'_le, hf'_deriv⟩ := hasDerivWithinAt_of_isTruncExtHyperYamabeFlowSol hun j
  refine (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (C := C) hf'_deriv
    fun t ht ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  exact (hf'_le t ht).trans (abs_extHyperCurvature_le hT d₀ (un t) j)

/-- Linear-in-time displacement bound $|u_j^{[n]}(t) - u_j^0| \le (2 + \deg(j))\pi t$ for `t ≥ 0`
and every vertex `j : V`. -/
theorem abs_truncExtHyperYamabeFlowSol_sub_le {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} {u0 : V → ℝ} {i₀ : V} {n : ℕ}
    {un : ℝ → V → ℝ} (hun : IsTruncExtHyperYamabeFlowSol T d₀ u0 i₀ n un)
    (j : V) {t : ℝ} (ht : 0 ≤ t) :
    |un t j - u0 j| ≤ (2 + (vertexDegree T j : ℝ)) * Real.pi * t := by
  have hlip := lipschitzOnWith_truncExtHyperYamabeFlowSol hT hun j
  have h0 : un 0 j = u0 j := congrFun ((isTruncExtHyperYamabeFlowSol_def _ _ _ _ _ _).mp hun).1 j
  have hd := hlip.dist_le_mul t ht 0 le_rfl
  rw [Real.dist_eq, Real.dist_eq, h0, sub_zero, abs_of_nonneg ht] at hd
  exact hd

/-- Uniform amplitude bound $|u_j^{[n]}(t)| \le |u_j^0| + (2 + \deg(j))\pi T_1$ for `t ∈ [0, T₁]`
and every vertex `j : V`. -/
theorem abs_truncExtHyperYamabeFlowSol_le {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} {u0 : V → ℝ} {i₀ : V} {n : ℕ}
    {un : ℝ → V → ℝ} (hun : IsTruncExtHyperYamabeFlowSol T d₀ u0 i₀ n un)
    (j : V) {T₁ t : ℝ} (ht : t ∈ Icc 0 T₁) :
    |un t j| ≤ |u0 j| + (2 + (vertexDegree T j : ℝ)) * Real.pi * T₁ := by
  have hsub := abs_truncExtHyperYamabeFlowSol_sub_le hT hun j ht.1
  have hmul : (2 + (vertexDegree T j : ℝ)) * Real.pi * t ≤
      (2 + (vertexDegree T j : ℝ)) * Real.pi * T₁ :=
    mul_le_mul_of_nonneg_left ht.2 (by positivity)
  have htri : |un t j| ≤ |u0 j| + |un t j - u0 j| := by
    simpa [add_comm] using abs_add_le (un t j - u0 j) (u0 j)
  linarith

/-- Gluing unit-interval autonomous Cauchy–Peano trajectory segments across integer times `k : ℕ`
into a global trajectory on `[0, ∞)`. -/
private lemma exists_global_Ici_of_unit_steps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (xInit : E)
    (hstep : ∀ (k : ℕ) (xk : E), ∃ α : ℝ → E, Continuous α ∧ α k = xk ∧
      ∀ t ∈ Icc (k : ℝ) (k + 1), HasDerivWithinAt α (F (α t)) (Icc (k : ℝ) (k + 1)) t) :
    ∃ xGlob : ℝ → E, xGlob 0 = xInit ∧
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt xGlob (F (xGlob t)) (Ici 0) t := by
  let seg : ℕ → ℝ → E :=
    Nat.rec (hstep 0 xInit).choose (fun k α ↦ (hstep (k + 1) (α ((k : ℝ) + 1))).choose)
  have hseg_zero : seg 0 (0 : ℝ) = xInit := by
    have hspec := (hstep 0 xInit).choose_spec.2.1
    have h0 : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
    exact h0 ▸ hspec
  have hseg_succ_start : ∀ k : ℕ, seg (k + 1) ((k : ℝ) + 1) = seg k ((k : ℝ) + 1) := by
    intro k
    have hspec : seg (k + 1) ((k + 1 : ℕ) : ℝ) = seg k ((k : ℝ) + 1) :=
      (hstep (k + 1) (seg k ((k : ℝ) + 1))).choose_spec.2.1
    have hk1 : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    exact (congrArg (seg (k + 1)) hk1).trans hspec
  have hseg_deriv : ∀ (k : ℕ), ∀ t ∈ Icc (k : ℝ) (k + 1),
      HasDerivWithinAt (seg k) (F (seg k t)) (Icc (k : ℝ) (k + 1)) t := by
    intro k; cases k with
    | zero => exact (hstep 0 xInit).choose_spec.2.2
    | succ k => exact (hstep (k + 1) (seg k ((k : ℝ) + 1))).choose_spec.2.2
  let xGlob : ℝ → E := fun t ↦ if t < 0 then xInit else seg ⌊t⌋₊ t
  have hxGlob_eq_seg : ∀ (k : ℕ), ∀ t ∈ Icc (k : ℝ) (k + 1), xGlob t = seg k t := by
    intro k t ht
    have ht_nn : ¬ t < 0 := not_lt.mpr ((Nat.cast_nonneg k).trans ht.1)
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · simp [xGlob, ht_nn, (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans ht.1)).mpr ⟨ht.1, hlt⟩]
    · have hfl : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by
        rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
      simp [xGlob, ht_nn, hfl, hseg_succ_start k]
  refine ⟨xGlob, by simp [xGlob, hseg_zero], fun t ht ↦ ?_⟩
  let k : ℕ := ⌊t⌋₊
  have ht_ge_k : (k : ℝ) ≤ t := Nat.floor_le ht
  have ht_lt_k1 : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
  have hval_eq : xGlob t = seg k t := hxGlob_eq_seg k t ⟨ht_ge_k, ht_lt_k1.le⟩
  have hd_right_x : HasDerivWithinAt xGlob (F (xGlob t)) (Icc (k : ℝ) (k + 1)) t := by
    rw [hval_eq]
    exact (hseg_deriv k t ⟨ht_ge_k, ht_lt_k1.le⟩).congr (fun s hs ↦ hxGlob_eq_seg k s hs) hval_eq
  by_cases htk : t = (k : ℝ)
  · rcases eq_or_ne k 0 with hk0 | hk0
    · have ht0 : t = 0 := by rw [htk, hk0, Nat.cast_zero]
      have hd0 : HasDerivWithinAt xGlob (F (xGlob 0)) (Icc 0 1) 0 := by
        simpa [ht0, hk0] using hd_right_x
      rw [ht0]
      exact hd0.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
    · obtain ⟨m, hkm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have htm : t = (m : ℝ) + 1 := by rw [htk, hkm]; push_cast; ring
      have hd_right_m : HasDerivWithinAt xGlob (F (xGlob ((m : ℝ) + 1)))
          (Icc ((m : ℝ) + 1) ((m : ℝ) + 1 + 1)) ((m : ℝ) + 1) := by
        have hk_cast : (k : ℝ) = (m : ℝ) + 1 := by rw [hkm]; push_cast; ring
        simpa [htm, hk_cast] using hd_right_x
      have hval_m : xGlob ((m : ℝ) + 1) = seg m ((m : ℝ) + 1) :=
        hxGlob_eq_seg m ((m : ℝ) + 1) ⟨by linarith, le_rfl⟩
      have hd_left_x : HasDerivWithinAt xGlob (F (xGlob ((m : ℝ) + 1)))
          (Icc (m : ℝ) (m + 1)) ((m : ℝ) + 1) := by
        rw [hval_m]
        exact (hseg_deriv m ((m : ℝ) + 1) ⟨by linarith, le_rfl⟩).congr
          (fun s hs ↦ hxGlob_eq_seg m s hs) hval_m
      have hunion := hd_left_x.union hd_right_m
      rw [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at hunion
      rw [htm]
      exact (hunion.hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))).hasDerivWithinAt
  · exact (hd_right_x.hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_ne ht_ge_k (Ne.symm htk)) ht_lt_k1)).hasDerivWithinAt

/-- Global existence on `[0, ∞)` of a solution to the truncated finite-subcomplex extended
hyperbolic combinatorial Yamabe flow, obtained by inductive Cauchy–Peano local existence on
`[k, k + 1]` on the finite-dimensional interior vertex space and gluing across integer times. -/
theorem exists_isTruncExtHyperYamabeFlowSol {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    (u0 : V → ℝ) (i₀ : V) (n : ℕ) :
    ∃ un : ℝ → V → ℝ, IsTruncExtHyperYamabeFlowSol T d₀ u0 i₀ n un := by
  classical
  let In : Finset V := (finite_subcomplexInnerVerts hT i₀ n).toFinset
  let Vn : Finset V := (finite_subcomplexVerts hT i₀ n).toFinset
  have hmem_In : ∀ j : V, j ∈ In ↔ j ∈ subcomplexInnerVerts T i₀ n :=
    fun j ↦ (finite_subcomplexInnerVerts hT i₀ n).mem_toFinset
  have hmem_Vn : ∀ j : V, j ∈ Vn ↔ j ∈ subcomplexVerts T i₀ n :=
    fun j ↦ (finite_subcomplexVerts hT i₀ n).mem_toFinset
  let liftIn : (In → ℝ) → V → ℝ := fun x v ↦ if hv : v ∈ In then x ⟨v, hv⟩ else u0 v
  let F : (In → ℝ) → (In → ℝ) := fun x p ↦ -extHyperCurvature T d₀ (liftIn x) p.1
  have hF_cont : Continuous F := by
    refine continuous_pi fun p ↦ Continuous.neg ?_
    have hp_inner : p.1 ∈ subcomplexInnerVerts T i₀ n := (hmem_In p.1).mp p.2
    have hp_Vn : p.1 ∈ Vn := (hmem_Vn p.1).mpr hp_inner.1
    have hS : ∀ j : V, T.oneSkeleton.Adj p.1 j → j ∈ Vn := fun j hadj ↦
      (hmem_Vn j).mpr (adj_mem_subcomplexVerts_of_mem_subcomplexInnerVerts hT hp_inner hadj)
    have hcurv_Vn := continuous_extHyperCurvature hT hd₀ hp_Vn hS
    let embedVn : (In → ℝ) → (Vn → ℝ) := fun x q ↦
      if hq : q.1 ∈ In then x ⟨q.1, hq⟩ else u0 q.1
    have hembed_cont : Continuous embedVn :=
      continuous_pi fun q ↦ by
        dsimp [embedVn]; split_ifs with hq
        · exact continuous_apply (⟨q.1, hq⟩ : In)
        · exact continuous_const
    have hsame : (fun x : In → ℝ ↦ extHyperCurvature T d₀ (liftIn x) p.1) =
        fun x ↦ extHyperCurvature T d₀ (Function.extend Subtype.val (embedVn x) 0) p.1 := by
      ext x
      obtain ⟨m, hm, c, hc_inj, hverts, hadj_cyc, hc_adj, -⟩ :=
        exists_cyclic_enum_triangles (hT.isLinkCycle p.1)
      rw [extHyperCurvature_eq_two_pi_sub_sum_cyclic hd₀.symm _ hm c hc_inj hverts hadj_cyc,
        extHyperCurvature_eq_two_pi_sub_sum_cyclic hd₀.symm _ hm c hc_inj hverts hadj_cyc]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have heq_on : ∀ v ∈ Vn, Function.extend Subtype.val (embedVn x) 0 v = liftIn x v :=
        fun v hv ↦ Subtype.val_injective.extend_apply (embedVn x) 0 ⟨v, hv⟩
      rw [phTriAngleExt_def, phTriAngleExt_def, heq_on p.1 hp_Vn,
        heq_on (c r) (hS (c r) (hc_adj r)),
        heq_on (c (cycNext (by omega) r)) (hS _ (hc_adj (cycNext (by omega) r)))]
    rw [hsame]
    exact hcurv_Vn.comp hembed_cont
  let degBound : V → ℝ≥0 := fun j ↦ ⟨(2 + (vertexDegree T j : ℝ)) * Real.pi, by positivity⟩
  let L : ℝ := ↑(In.sup degBound) + 1
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hF_bound : ∀ x : In → ℝ, ‖F x‖ ≤ L := by
    intro x
    rw [pi_norm_le_iff_of_nonneg hL_pos.le]
    intro p
    rw [Real.norm_eq_abs]; dsimp [F]; rw [abs_neg]
    have h1 := abs_extHyperCurvature_le hT d₀ (liftIn x) p.1
    have h2 : (degBound p.1 : ℝ) ≤ ↑(In.sup degBound) :=
      NNReal.coe_le_coe.mpr (Finset.le_sup p.2)
    have hdeg_eq : (degBound p.1 : ℝ) = (2 + (vertexDegree T p.1 : ℝ)) * Real.pi := rfl
    rw [hdeg_eq] at h2; dsimp [L]; linarith
  have hstep : ∀ (k : ℕ) (xk : In → ℝ),
      ∃ α : ℝ → (In → ℝ), Continuous α ∧ α k = xk ∧
        ∀ t ∈ Icc (k : ℝ) (k + 1), HasDerivWithinAt α (F (α t)) (Icc (k : ℝ) (k + 1)) t := by
    intro k xk
    have hk_mem : (k : ℝ) ∈ Icc (k : ℝ) (k + 1) := ⟨le_rfl, by linarith⟩
    have hmax : L * max ((k : ℝ) + 1 - k) ((k : ℝ) - k) ≤ L := by
      rw [show (k : ℝ) + 1 - k = 1 by ring, sub_self, max_eq_left zero_le_one, mul_one]
    have hf_cont : ContinuousOn (uncurry fun _ : ℝ ↦ F)
        (Icc (k : ℝ) (k + 1) ×ˢ closedBall xk L) :=
      (hF_cont.comp continuous_snd).continuousOn
    obtain ⟨α, hα_cont, hα_k, -, hα_deriv⟩ :=
      ODE.exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn hk_mem hL_pos.le hL_pos.le
        hmax hf_cont (fun _ _ y _ ↦ hF_bound y)
    exact ⟨α, hα_cont, hα_k, hα_deriv⟩
  obtain ⟨xGlob, hxGlob_zero, hxGlob_deriv⟩ :=
    exists_global_Ici_of_unit_steps F (fun p ↦ u0 p.1) hstep
  refine ⟨fun t ↦ liftIn (xGlob t), ?_⟩
  rw [isTruncExtHyperYamabeFlowSol_def]
  refine ⟨by ext j; dsimp [liftIn]; rw [hxGlob_zero]; split_ifs <;> rfl, ?_, fun j hj t _ ↦ ?_⟩
  · intro j hj t ht
    have hj_In : j ∈ In := (hmem_In j).mpr hj
    have hd_coord : HasDerivWithinAt (fun s ↦ xGlob s ⟨j, hj_In⟩)
        (F (xGlob t) ⟨j, hj_In⟩) (Ici 0) t := by
      simpa [Function.comp_def] using
        ((ContinuousLinearMap.proj (R := ℝ) ⟨j, hj_In⟩).hasFDerivAt.comp_hasDerivWithinAt t
          (hxGlob_deriv t ht))
    simpa [liftIn, hj_In, F] using hd_coord
  · simp [liftIn, show j ∉ In from fun hm ↦ hj ((hmem_In j).mp hm)]

end TruncatedExtendedFlow

/-! ### 3. Arzelà–Ascoli Diagonal Extraction and Global Long-Time Existence -/

section LongTimeExistence

variable {V : Type*}

/-- Abstract countable diagonal subsequence extraction: if `ι` is countable, `P` is closed under
further subsequences (`P i φ → StrictMono σ → P i (φ ∘ σ)`) and tail shifts
(`P i (fun m ↦ φ (m + k)) → P i φ`), and every subsequence admits a further subsequence satisfying
`P i`, then there exists a single strictly monotone subsequence satisfying `P i` for all `i : ι`. -/
private lemma exists_strictMono_forall_subseq_of_countable {ι : Type*} [Countable ι]
    (P : ι → (ℕ → ℕ) → Prop)
    (h_subseq : ∀ (i : ι) (φ σ : ℕ → ℕ), P i φ → StrictMono σ → P i (φ ∘ σ))
    (h_shift_rev : ∀ (i : ι) (φ : ℕ → ℕ) (k : ℕ), P i (fun m ↦ φ (m + k)) → P i φ)
    (h_step : ∀ (i : ι) (φ : ℕ → ℕ), StrictMono φ →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P i (φ ∘ ρ)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i : ι, P i ψ := by
  classical
  by_cases hne : Nonempty ι
  · have : Nonempty ι := hne
    obtain ⟨enum, henum⟩ := exists_surjective_nat ι
    let chainSub : ℕ → {φ : ℕ → ℕ // StrictMono φ} :=
      Nat.rec ⟨id, strictMono_id⟩ fun k ih ↦
        ⟨ih.1 ∘ (h_step (enum k) ih.1 ih.2).choose,
          ih.2.comp (h_step (enum k) ih.1 ih.2).choose_spec.1⟩
    let chain : ℕ → (ℕ → ℕ) := fun k ↦ (chainSub k).1
    have hchain_mono : ∀ k, StrictMono (chain k) := fun k ↦ (chainSub k).2
    have hchain_P : ∀ k, P (enum k) (chain (k + 1)) :=
      fun k ↦ (h_step (enum k) (chainSub k).1 (chainSub k).2).choose_spec.2
    let rel : ℕ → ℕ → ℕ := fun k ↦ (h_step (enum k) (chainSub k).1 (chainSub k).2).choose
    have hrel_mono : ∀ k, StrictMono (rel k) :=
      fun k ↦ (h_step (enum k) (chainSub k).1 (chainSub k).2).choose_spec.1
    have hchain_step : ∀ k, chain (k + 1) = chain k ∘ rel k := fun _ ↦ rfl
    let tail : ∀ (k m : ℕ), ℕ → ℕ := fun k m ↦
      Nat.recOn m (fun n ↦ n) (fun m' recf ↦ if k ≤ m' then recf ∘ rel m' else fun n ↦ n)
    have htail_eq : ∀ k m, k ≤ m → chain m = chain k ∘ tail k m := by
      intro k m hkm
      induction m with
      | zero =>
        obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkm
        rfl
      | succ m' ih =>
        rcases eq_or_lt_of_le hkm with rfl | hlt
        · dsimp [tail]
          rw [ite_eq_right (by omega)]
          rfl
        · have hle : k ≤ m' := Nat.lt_succ_iff.mp hlt
          dsimp [tail]
          rw [ite_eq_left hle, hchain_step m', ih hle]
          rfl
    have htail_mono : ∀ k m, k ≤ m → StrictMono (tail k m) := by
      intro k m hkm
      induction m with
      | zero => exact strictMono_id
      | succ m' ih =>
        dsimp [tail]
        split_ifs with hle
        · exact (ih hle).comp (hrel_mono m')
        · exact strictMono_id
    let ψ : ℕ → ℕ := fun m ↦ chain m m
    have hψ_mono : StrictMono ψ := by
      refine strictMono_nat_of_lt_succ fun m ↦ ?_
      dsimp [ψ]
      rw [hchain_step m, Function.comp_apply]
      have hge : m + 1 ≤ rel m (m + 1) := (hrel_mono m).id_le (m + 1)
      exact hchain_mono m (by omega)
    refine ⟨ψ, hψ_mono, fun i ↦ ?_⟩
    obtain ⟨k, rfl⟩ := henum i
    let σ : ℕ → ℕ := fun m ↦ tail (k + 1) (m + (k + 1)) (m + (k + 1))
    have hσ_mono : StrictMono σ := by
      refine strictMono_nat_of_lt_succ fun m ↦ ?_
      dsimp [σ]
      have hle : k + 1 ≤ m + (k + 1) := Nat.le_add_left _ _
      rw [show m + 1 + (k + 1) = (m + (k + 1)) + 1 by omega]
      change tail (k + 1) (m + (k + 1)) (m + (k + 1)) <
        (if k + 1 ≤ m + (k + 1) then tail (k + 1) (m + (k + 1)) ∘ rel (m + (k + 1))
          else fun n ↦ n) (m + (k + 1) + 1)
      rw [ite_eq_left hle, Function.comp_apply]
      have hge : m + (k + 1) + 1 ≤ rel (m + (k + 1)) (m + (k + 1) + 1) :=
        (hrel_mono _).id_le _
      exact htail_mono (k + 1) (m + (k + 1)) hle (by omega)
    have hψ_shift : (fun m ↦ ψ (m + (k + 1))) = chain (k + 1) ∘ σ := by
      ext m
      dsimp [ψ, σ]
      rw [htail_eq (k + 1) (m + (k + 1)) (Nat.le_add_left _ _), Function.comp_apply]
    apply h_shift_rev (enum k) ψ (k + 1)
    rw [hψ_shift]
    exact h_subseq (enum k) (chain (k + 1)) σ (hchain_P k) hσ_mono
  · refine ⟨id, strictMono_id, fun i ↦ False.elim (hne ⟨i⟩)⟩

/-- Arzelà–Ascoli diagonal subsequence theorem for truncated extended hyperbolic combinatorial
Yamabe flows: any sequence `un n` of truncated solutions admits a subsequence converging uniformly
on `[0, T₁]` for every `T₁ > 0` and every vertex `j : V` to a limit `uStar : ℝ → V → ℝ` satisfying
`uStar 0 = u0` and `LipschitzOnWith ((2 + deg(j)) * π) (fun t ↦ uStar t j) (Ici 0)`. -/
theorem exists_subseq_tendstoUniformlyOn_truncExtHyperYamabeFlowSol
    {T : AbstractSimplicialComplex V} (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ}
    {u0 : V → ℝ} {i₀ : V} {un : ℕ → ℝ → V → ℝ}
    (hun : ∀ n : ℕ, IsTruncExtHyperYamabeFlowSol T d₀ u0 i₀ n (un n)) :
    ∃ (ψ : ℕ → ℕ) (uStar : ℝ → V → ℝ), StrictMono ψ ∧ uStar 0 = u0 ∧
      (∀ j : V, LipschitzOnWith ⟨(2 + (vertexDegree T j : ℝ)) * Real.pi, by positivity⟩
        (fun t ↦ uStar t j) (Ici 0)) ∧
      ∀ (j : V) {T₁ : ℝ}, 0 ≤ T₁ →
        TendstoUniformlyOn (fun l t ↦ un (ψ l) t j) (fun t ↦ uStar t j) atTop (Icc 0 T₁) := by
  have : Countable V := hT.countable
  let Kj : V → ℝ≥0 := fun j ↦ ⟨(2 + (vertexDegree T j : ℝ)) * Real.pi, by positivity⟩
  have hlip_all : ∀ (n : ℕ) (j : V), LipschitzOnWith (Kj j) (fun t ↦ un n t j) (Ici 0) :=
    fun n j ↦ lipschitzOnWith_truncExtHyperYamabeFlowSol hT (hun n) j
  let P : V × ℕ → (ℕ → ℕ) → Prop := fun ⟨j, m⟩ φ ↦
    ∃ g : ℝ → ℝ, TendstoUniformlyOn (fun l t ↦ un (φ l) t j) g atTop (Icc 0 ((m : ℝ) + 1))
  have h_subseq : ∀ (jm : V × ℕ) (φ σ : ℕ → ℕ), P jm φ → StrictMono σ → P jm (φ ∘ σ) := by
    rintro ⟨j, m⟩ φ σ ⟨g, hg⟩ hσ
    refine ⟨g, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
    exact hσ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp hg ε hε)
  have h_shift_rev : ∀ (jm : V × ℕ) (φ : ℕ → ℕ) (k : ℕ),
      P jm (fun l ↦ φ (l + k)) → P jm φ := by
    rintro ⟨j, m⟩ φ k ⟨g, hg⟩
    refine ⟨g, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hg ε hε)
    refine eventually_atTop.mpr ⟨N + k, fun l hl t ht ↦ ?_⟩
    simpa [Nat.sub_add_cancel (le_trans (Nat.le_add_left k N) hl)] using
      hN (l - k) (by omega) t ht
  have h_step : ∀ (jm : V × ℕ) (φ : ℕ → ℕ), StrictMono φ →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P jm (φ ∘ ρ) := by
    rintro ⟨j, m⟩ φ _hφ
    let Xm := Icc (0 : ℝ) ((m : ℝ) + 1)
    have hsub_Ici : Xm ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
    let G : ℕ → C(Xm, ℝ) := fun l ↦
      ⟨fun t ↦ un (φ l) t.1 j,
        ((hlip_all (φ l) j).continuousOn.mono hsub_Ici).comp_continuous continuous_subtype_val
          fun t ↦ t.2⟩
    have hG_lip : ∀ l, LipschitzWith (Kj j) (G l) := fun l ↦ by
      refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
      simpa [G, Subtype.dist_eq] using (hlip_all (φ l) j).dist_le_mul t₁.1 (hsub_Ici t₁.2)
        t₂.1 (hsub_Ici t₂.2)
    have hG_equi : Equicontinuous (fun l ↦ ⇑(G l)) := by
      have hmod : Tendsto (fun s : ℝ ↦ (Kj j : ℝ) * s) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (Kj j : ℝ)
      exact Metric.equicontinuous_of_continuity_modulus (fun s ↦ (Kj j : ℝ) * s) hmod
        (fun l ↦ ⇑(G l)) fun t₁ t₂ l ↦ (hG_lip l).dist_le_mul t₁ t₂
    let R : ℝ := |u0 j| + (Kj j : ℝ) * ((m : ℝ) + 1)
    have hG_pt : ∀ t : Xm, ∃ Q : Set ℝ, IsCompact Q ∧ ∀ l, G l t ∈ Q := fun t ↦ by
      refine ⟨Icc (-R) R, isCompact_Icc, fun l ↦ abs_le.mp ?_⟩
      exact abs_truncExtHyperYamabeFlowSol_le hT (hun (φ l)) j t.2
    have hK_compact : IsCompact (closure (range G)) :=
      ArzelaAscoli.isCompact_closure_range_of_equicontinuous hG_equi hG_pt
    obtain ⟨g_lim, -, ρ, hρ, hlim⟩ :=
      hK_compact.isSeqCompact (fun l ↦ subset_closure (mem_range_self l))
    have hunif_sub : TendstoUniformly (fun l ↦ ⇑(G (ρ l))) ⇑g_lim atTop :=
      ContinuousMap.tendsto_iff_tendstoUniformly.mp hlim
    let g_ext : ℝ → ℝ := fun t ↦
      g_lim ⟨max 0 (min t ((m : ℝ) + 1)), le_max_left _ _,
        max_le (by positivity) (min_le_right _ _)⟩
    refine ⟨ρ, hρ, g_ext, ?_⟩
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have hfun_eq : g_ext ∘ Subtype.val = ⇑g_lim := by
      ext t
      have ht_clamp : max 0 (min t.1 ((m : ℝ) + 1)) = t.1 := by
        rw [min_eq_left t.2.2, max_eq_right t.2.1]
      simp [g_ext, ht_clamp]
    rw [hfun_eq]
    exact hunif_sub
  obtain ⟨ψ, hψ_mono, hψ_P⟩ :=
    exists_strictMono_forall_subseq_of_countable P h_subseq h_shift_rev h_step
  have hpt_conv : ∀ (j : V) (t : ℝ), 0 ≤ t →
      Tendsto (fun l ↦ un (ψ l) t j) atTop (𝓝 ((hψ_P (j, ⌊t⌋₊)).choose t)) := by
    intro j t ht
    have ht_mem : t ∈ Icc (0 : ℝ) ((⌊t⌋₊ : ℝ) + 1) :=
      ⟨ht, (Nat.lt_floor_add_one t).le⟩
    exact (hψ_P (j, ⌊t⌋₊)).choose_spec.tendsto_at ht_mem
  let uStar : ℝ → V → ℝ := fun t j ↦ if 0 ≤ t then (hψ_P (j, ⌊t⌋₊)).choose t else u0 j
  have huStar_tendsto : ∀ (j : V) {t : ℝ}, 0 ≤ t →
      Tendsto (fun l ↦ un (ψ l) t j) atTop (𝓝 (uStar t j)) := by
    intro j t ht
    simp only [uStar, ite_eq_left ht]
    exact hpt_conv j t ht
  have huStar_unif : ∀ (j : V) {T₁ : ℝ}, 0 ≤ T₁ →
      TendstoUniformlyOn (fun l t ↦ un (ψ l) t j) (fun t ↦ uStar t j) atTop (Icc 0 T₁) := by
    intro j T₁ hT₁
    let m : ℕ := ⌊T₁⌋₊
    have hsub_m : Icc 0 T₁ ⊆ Icc (0 : ℝ) ((m : ℝ) + 1) :=
      Icc_subset_Icc_right (Nat.lt_floor_add_one T₁).le
    have hunif_m := (hψ_P (j, m)).choose_spec.mono hsub_m
    refine hunif_m.congr_right fun t ht ↦ ?_
    exact tendsto_nhds_unique (hunif_m.tendsto_at ht) (huStar_tendsto j ht.1)
  have huStar_zero : uStar 0 = u0 := by
    ext j
    have h0 := huStar_tendsto j (le_rfl : (0 : ℝ) ≤ 0)
    have hconst : (fun l ↦ un (ψ l) 0 j) = fun _ ↦ u0 j :=
      funext fun l ↦ congrFun ((isTruncExtHyperYamabeFlowSol_def _ _ _ _ _ _).mp (hun (ψ l))).1 j
    rw [hconst] at h0
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  have huStar_lip : ∀ j : V, LipschitzOnWith (Kj j) (fun t ↦ uStar t j) (Ici 0) := by
    intro j
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
    have hd_seq : ∀ l, dist (un (ψ l) t₁ j) (un (ψ l) t₂ j) ≤ (Kj j : ℝ) * dist t₁ t₂ :=
      fun l ↦ (hlip_all (ψ l) j).dist_le_mul t₁ ht₁ t₂ ht₂
    exact le_of_tendsto ((huStar_tendsto j ht₁).dist (huStar_tendsto j ht₂))
      (Eventually.of_forall hd_seq)
  exact ⟨ψ, uStar, hψ_mono, huStar_zero, huStar_lip, huStar_unif⟩

/-- `extHyperCurvature T d₀ w j` depends only on the 1-ring of `j`. -/
private lemma extHyperCurvature_eq_extend_oneRing {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {S : Finset V} {j : V} (hj_S : j ∈ S) (hS_adj : ∀ v : V, T.oneSkeleton.Adj j v → v ∈ S)
    (w : V → ℝ) :
    extHyperCurvature T d₀ w j =
      extHyperCurvature T d₀ (Function.extend Subtype.val (fun q : S ↦ w q.1) 0) j := by
  obtain ⟨m, hm, c, hc_inj, hverts, hadj_cyc, hc_adj, -⟩ :=
    exists_cyclic_enum_triangles (hT.isLinkCycle j)
  rw [extHyperCurvature_eq_two_pi_sub_sum_cyclic hd₀.symm _ hm c hc_inj hverts hadj_cyc,
    extHyperCurvature_eq_two_pi_sub_sum_cyclic hd₀.symm _ hm c hc_inj hverts hadj_cyc]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hext : ∀ v ∈ S, Function.extend Subtype.val (fun q : S ↦ w q.1) 0 v = w v :=
    fun v hv ↦ Subtype.val_injective.extend_apply (fun q : S ↦ w q.1) 0 ⟨v, hv⟩
  rw [phTriAngleExt_def, phTriAngleExt_def, hext j hj_S,
    hext (c r) (hS_adj _ (hc_adj r)),
    hext (c (cycNext (by omega) r)) (hS_adj _ (hc_adj (cycNext (by omega) r)))]

/-- Helper lemma: if `w : ℝ → V → ℝ` has vertexwise continuous trajectories on `s`, then
`t ↦ -extHyperCurvature T d₀ (w t) j` is continuous on `s`. -/
private lemma continuousOn_neg_extHyperCurvature {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {w : ℝ → V → ℝ} {s : Set ℝ} (hw : ∀ q : V, ContinuousOn (fun t ↦ w t q) s) (j : V) :
    ContinuousOn (fun t ↦ -extHyperCurvature T d₀ (w t) j) s := by
  classical
  let S : Finset V := insert j (finite_adj_of_isInfTriangulatedSurface hT j).toFinset
  have hj_S : j ∈ S := Finset.mem_insert_self _ _
  have hS_adj : ∀ v : V, T.oneSkeleton.Adj j v → v ∈ S := fun v hadj ↦
    Finset.mem_insert_of_mem ((finite_adj_of_isInfTriangulatedSurface hT j).mem_toFinset.mpr hadj)
  have hcurv_cont := Continuous.neg (continuous_extHyperCurvature hT hd₀ hj_S hS_adj)
  let resS : ℝ → (S → ℝ) := fun t q ↦ w t q.1
  refine (hcurv_cont.comp_continuousOn (continuousOn_pi.mpr fun q ↦ hw q.1)).congr fun t _ ↦ ?_
  exact neg_inj.mpr (extHyperCurvature_eq_extend_oneRing hT hd₀ hj_S hS_adj (w t))

/-- Every global solution of the extended hyperbolic combinatorial Yamabe flow has $C^1$ vertex
trajectories on `[0, ∞)`. -/
theorem contDiffOn_one_of_isExtHyperYamabeFlowGlobalSol {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {u : ℝ → V → ℝ} (hu : IsExtHyperYamabeFlowGlobalSol T d₀ u) (i : V) :
    ContDiffOn ℝ 1 (fun t ↦ u t i) (Ici 0) := by
  rw [isExtHyperYamabeFlowGlobalSol_def] at hu
  have hu_cont : ∀ j : V, ContinuousOn (fun t ↦ u t j) (Ici 0) := fun j t ht ↦
    (hu j t ht).continuousWithinAt
  have hderiv_cont := continuousOn_neg_extHyperCurvature hT hd₀ hu_cont i
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
  refine ⟨fun t ht ↦ (hu i t ht).differentiableWithinAt, ?_⟩
  exact hderiv_cont.congr fun t ht ↦ (hu i t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- Passage to the weak-derivative limit on `Set.Ioo 0 T₁` along a uniformly convergent
subsequence of truncated extended flow solutions, yielding `HasDerivAt` on `Set.Ioo 0 T₁` via
`contDiffOn_one_and_hasDerivAt_Ioo_of_lipschitzOnWith_ibp`. -/
private lemma hasDerivAt_Ioo_of_subseq_truncExtHyperYamabeFlowSol
    {T : AbstractSimplicialComplex V} (hT : IsInfTriangulatedSurface T)
    {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀) {u0 : V → ℝ} {i₀ : V}
    {un : ℕ → ℝ → V → ℝ} (hun : ∀ n : ℕ, IsTruncExtHyperYamabeFlowSol T d₀ u0 i₀ n (un n))
    {ψ : ℕ → ℕ} (hψ_mono : StrictMono ψ) {uStar : ℝ → V → ℝ}
    (huStar_lip : ∀ j : V, LipschitzOnWith ⟨(2 + (vertexDegree T j : ℝ)) * Real.pi, by positivity⟩
      (fun t ↦ uStar t j) (Ici 0))
    (huStar_unif : ∀ (j : V) {T₁ : ℝ}, 0 ≤ T₁ →
      TendstoUniformlyOn (fun l t ↦ un (ψ l) t j) (fun t ↦ uStar t j) atTop (Icc 0 T₁))
    (j : V) {T₁ : ℝ} (hT₁ : 0 < T₁)
    (hcurv_cont_Icc : ContinuousOn (fun t ↦ -extHyperCurvature T d₀ (uStar t) j) (Icc 0 T₁))
    (hcurv_pt : Tendsto (fun l ↦ fun t : Icc 0 T₁ ↦ -extHyperCurvature T d₀ (un (ψ l) t.1) j)
      atTop (𝓝 (fun t : Icc 0 T₁ ↦ -extHyperCurvature T d₀ (uStar t.1) j))) :
    ∀ t ∈ Ioo 0 T₁, HasDerivAt (fun s ↦ uStar s j) (-extHyperCurvature T d₀ (uStar t) j) t := by
  have hlip_Ioo : LipschitzOnWith ⟨(2 + (vertexDegree T j : ℝ)) * Real.pi, by positivity⟩
      (fun s ↦ uStar s j) (Ioo 0 T₁) :=
    (huStar_lip j).mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)
  have hibp : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T₁ →
      ∫ s, uStar s j * deriv φ s = -∫ s, (-extHyperCurvature T d₀ (uStar s) j) * φ s := by
    intro φ hφ _hφc hφ_sub
    have hφ0 : φ 0 = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ (lt_irrefl (0 : ℝ)) (hφ_sub hm).1
    have hφT₁ : φ T₁ = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ (lt_irrefl T₁) (hφ_sub hm).2
    have h_whole_eq_interval : ∀ h : ℝ → ℝ, (∀ s, s ∉ Ioo 0 T₁ → h s = 0) →
        ∫ s, h s = ∫ s in (0 : ℝ)..T₁, h s := fun h hh0 ↦ by
      rw [intervalIntegral.integral_of_le hT₁.le,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦
          hh0 s fun hm ↦ hs (Ioo_subset_Ioc_self hm)]
    rw [h_whole_eq_interval _ (fun s hs ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hs (hφ_sub (tsupport_deriv_subset hm))]),
      h_whole_eq_interval _ (fun s hs ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hs (hφ_sub hm)])]
    obtain ⟨N_in, hN_in⟩ :=
      exists_subset_subcomplexInnerVerts_of_finite hT i₀ (Set.finite_singleton j)
    have hibp_l : ∀ l, N_in ≤ ψ l →
        ∫ s in (0 : ℝ)..T₁, un (ψ l) s j * deriv φ s =
          -∫ s in (0 : ℝ)..T₁, (-extHyperCurvature T d₀ (un (ψ l) s) j) * φ s := by
      intro l hl
      have hj_in : j ∈ subcomplexInnerVerts T i₀ (ψ l) := hN_in (ψ l) hl (mem_singleton j)
      have hun_l := (isTruncExtHyperYamabeFlowSol_def _ _ _ _ _ _).mp (hun (ψ l))
      have hu_cont_Icc : ContinuousOn (fun s ↦ un (ψ l) s j) (uIcc 0 T₁) := by
        rw [uIcc_of_le hT₁.le]
        exact fun s hs ↦ (hun_l.2.1 j hj_in s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
      have hu_deriv_Ioo : ∀ s ∈ Ioo (min 0 T₁) (max 0 T₁),
          HasDerivAt (fun τ ↦ un (ψ l) τ j) (-extHyperCurvature T d₀ (un (ψ l) s) j) s := by
        rw [min_eq_left hT₁.le, max_eq_right hT₁.le]
        exact fun s hs ↦ (hun_l.2.1 j hj_in s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
      have hcont_curv_l : ContinuousOn (fun s ↦ -extHyperCurvature T d₀ (un (ψ l) s) j)
          (Icc 0 T₁) :=
        continuousOn_neg_extHyperCurvature hT hd₀
          (fun q ↦ (lipschitzOnWith_truncExtHyperYamabeFlowSol hT (hun (ψ l)) q
            ).continuousOn.mono Icc_subset_Ici_self) j
      have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        hu_cont_Icc hφ.continuous.continuousOn hu_deriv_Ioo
        (fun s _ ↦ ((hφ.differentiable (by simp)) s).hasDerivAt)
        (hcont_curv_l.intervalIntegrable_of_Icc hT₁.le)
        ((hφ.continuous_deriv (by simp)).intervalIntegrable 0 T₁)
      rw [hφ0, hφT₁] at hparts
      linarith
    obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hφ.continuous.continuousOn (s := Icc 0 T₁))
    obtain ⟨Mdφ, hMdφ⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hφ.continuous_deriv (by simp)).continuousOn (s := Icc 0 T₁))
    let B_u : ℝ := |u0 j| + (2 + (vertexDegree T j : ℝ)) * Real.pi * T₁
    have hlhs_tendsto : Tendsto (fun l ↦ ∫ s in (0 : ℝ)..T₁, un (ψ l) s j * deriv φ s) atTop
        (𝓝 (∫ s in (0 : ℝ)..T₁, uStar s j * deriv φ s)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ B_u * max Mdφ 0) ?_ ?_ intervalIntegrable_const ?_
      · refine Eventually.of_forall fun l ↦ ?_
        have hc : ContinuousOn (fun s ↦ un (ψ l) s j * deriv φ s) (uIcc 0 T₁) := by
          rw [uIcc_of_le hT₁.le]
          exact ((lipschitzOnWith_truncExtHyperYamabeFlowSol hT (hun (ψ l)) j
            ).continuousOn.mono Icc_subset_Ici_self).mul
            (hφ.continuous_deriv (by simp)).continuousOn
        exact (hc.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      · refine Eventually.of_forall fun l ↦ Eventually.of_forall fun s hs ↦ ?_
        rw [uIoc_of_le hT₁.le] at hs
        have hs_Icc : s ∈ Icc 0 T₁ := Ioc_subset_Icc_self hs
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |un (ψ l) s j| ≤ B_u :=
          abs_truncExtHyperYamabeFlowSol_le hT (hun (ψ l)) j hs_Icc
        have h2 : |deriv φ s| ≤ max Mdφ 0 :=
          (Real.norm_eq_abs _ ▸ hMdφ s hs_Icc).trans (le_max_left _ _)
        exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
      · refine Eventually.of_forall fun s hs ↦ ?_
        rw [uIoc_of_le hT₁.le] at hs
        exact ((huStar_unif j hT₁.le).tendsto_at (Ioc_subset_Icc_self hs)).mul tendsto_const_nhds
    let B_K : ℝ := (2 + (vertexDegree T j : ℝ)) * Real.pi
    have hrhs_tendsto : Tendsto
        (fun l ↦ -∫ s in (0 : ℝ)..T₁, (-extHyperCurvature T d₀ (un (ψ l) s) j) * φ s) atTop
        (𝓝 (-∫ s in (0 : ℝ)..T₁, (-extHyperCurvature T d₀ (uStar s) j) * φ s)) := by
      refine Tendsto.neg <| intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ B_K * max Mφ 0) ?_ ?_ intervalIntegrable_const ?_
      · refine Eventually.of_forall fun l ↦ ?_
        have hcont_curv_l : ContinuousOn (fun s ↦ -extHyperCurvature T d₀ (un (ψ l) s) j)
            (Icc 0 T₁) :=
          continuousOn_neg_extHyperCurvature hT hd₀
            (fun q ↦ (lipschitzOnWith_truncExtHyperYamabeFlowSol hT (hun (ψ l)) q
              ).continuousOn.mono Icc_subset_Ici_self) j
        have hc : ContinuousOn (fun s ↦ (-extHyperCurvature T d₀ (un (ψ l) s) j) * φ s)
            (uIcc 0 T₁) := by
          rw [uIcc_of_le hT₁.le]
          exact hcont_curv_l.mul hφ.continuous.continuousOn
        exact (hc.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      · refine Eventually.of_forall fun l ↦ Eventually.of_forall fun s hs ↦ ?_
        rw [uIoc_of_le hT₁.le] at hs
        have hs_Icc : s ∈ Icc 0 T₁ := Ioc_subset_Icc_self hs
        rw [Real.norm_eq_abs, abs_mul, abs_neg]
        have h1 : |extHyperCurvature T d₀ (un (ψ l) s) j| ≤ B_K :=
          abs_extHyperCurvature_le hT d₀ (un (ψ l) s) j
        have h2 : |φ s| ≤ max Mφ 0 :=
          (Real.norm_eq_abs _ ▸ hMφ s hs_Icc).trans (le_max_left _ _)
        exact mul_le_mul h1 h2 (abs_nonneg _) (by dsimp [B_K]; positivity)
      · refine Eventually.of_forall fun s hs ↦ ?_
        rw [uIoc_of_le hT₁.le] at hs
        exact (tendsto_pi_nhds.mp hcurv_pt ⟨s, Ioc_subset_Icc_self hs⟩).mul tendsto_const_nhds
    have hev_eq : (fun l ↦ ∫ s in (0 : ℝ)..T₁, un (ψ l) s j * deriv φ s) =ᶠ[atTop]
        fun l ↦ -∫ s in (0 : ℝ)..T₁, (-extHyperCurvature T d₀ (un (ψ l) s) j) * φ s := by
      filter_upwards [hψ_mono.tendsto_atTop.eventually_ge_atTop N_in] with l hl using hibp_l l hl
    exact tendsto_nhds_unique hlhs_tendsto (hrhs_tendsto.congr' hev_eq.symm)
  exact (contDiffOn_one_and_hasDerivAt_Ioo_of_lipschitzOnWith_ibp
    hlip_Ioo (hcurv_cont_Icc.mono Ioo_subset_Icc_self) hibp).2

/-- Long-time existence of the extended hyperbolic combinatorial Yamabe flow on an infinitely
triangulated surface without boundary: for every PH metric `d₀` on `T` and every initial discrete
conformal factor `u0 : V → ℝ`, there exists a global solution `u : ℝ → V → ℝ` on `[0, ∞)` with
`u 0 = u0` whose vertex trajectories belong to $C^1([0, \infty))$. -/
theorem exists_isExtHyperYamabeFlowSol_global {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    (u0 : V → ℝ) :
    ∃ u : ℝ → V → ℝ, IsExtHyperYamabeFlowSol T d₀ u0 u ∧
      ∀ i : V, ContDiffOn ℝ 1 (fun t ↦ u t i) (Set.Ici 0) := by
  classical
  obtain ⟨i₀⟩ := hT.nonempty
  have hex_trunc : ∀ n : ℕ, ∃ un : ℝ → V → ℝ, IsTruncExtHyperYamabeFlowSol T d₀ u0 i₀ n un :=
    fun n ↦ exists_isTruncExtHyperYamabeFlowSol hT hd₀ u0 i₀ n
  let un : ℕ → ℝ → V → ℝ := fun n ↦ (hex_trunc n).choose
  have hun : ∀ n : ℕ, IsTruncExtHyperYamabeFlowSol T d₀ u0 i₀ n (un n) :=
    fun n ↦ (hex_trunc n).choose_spec
  obtain ⟨ψ, uStar, hψ_mono, huStar_zero, huStar_lip, huStar_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_truncExtHyperYamabeFlowSol hT hun
  have hcurv_conv_and_cont : ∀ (j : V) {T₁ : ℝ}, 0 ≤ T₁ →
      ContinuousOn (fun t ↦ -extHyperCurvature T d₀ (uStar t) j) (Icc 0 T₁) ∧
        Tendsto (fun l ↦ fun t : Icc 0 T₁ ↦ -extHyperCurvature T d₀ (un (ψ l) t.1) j) atTop
          (𝓝 (fun t : Icc 0 T₁ ↦ -extHyperCurvature T d₀ (uStar t.1) j)) := by
    intro j T₁ _hT₁
    refine ⟨continuousOn_neg_extHyperCurvature hT hd₀
      (fun q ↦ (huStar_lip q).continuousOn.mono Icc_subset_Ici_self) j,
      tendsto_pi_nhds.mpr fun t ↦ ?_⟩
    let S : Finset V := insert j (finite_adj_of_isInfTriangulatedSurface hT j).toFinset
    have hj_S : j ∈ S := Finset.mem_insert_self _ _
    have hS_adj : ∀ w : V, T.oneSkeleton.Adj j w → w ∈ S := fun w hadj ↦
      Finset.mem_insert_of_mem ((finite_adj_of_isInfTriangulatedSurface hT j).mem_toFinset.mpr hadj)
    have hcurv_S : Continuous (fun x : S → ℝ ↦
        -extHyperCurvature T d₀ (Function.extend Subtype.val x 0) j) :=
      (continuous_extHyperCurvature hT hd₀ hj_S hS_adj).neg
    have hpt_S : Tendsto (fun l ↦ (fun q : S ↦ un (ψ l) t.1 q.1)) atTop
        (𝓝 (fun q : S ↦ uStar t.1 q.1)) :=
      tendsto_pi_nhds.mpr fun q ↦ (huStar_unif q.1 (t.2.1.trans t.2.2)).tendsto_at t.2
    simpa only [Function.comp_def, ← extHyperCurvature_eq_extend_oneRing hT hd₀ hj_S hS_adj]
      using (hcurv_S.tendsto _).comp hpt_S
  have huStar_glob : IsExtHyperYamabeFlowGlobalSol T d₀ uStar := by
    rw [isExtHyperYamabeFlowGlobalSol_def]
    intro j t ht
    have hderiv_pos : ∀ s : ℝ, 0 < s →
        HasDerivAt (fun τ ↦ uStar τ j) (-extHyperCurvature T d₀ (uStar s) j) s := fun s hs ↦ by
      have hpos1 : 0 < s + 1 := by linarith
      obtain ⟨hc, hp⟩ := hcurv_conv_and_cont j hpos1.le
      exact hasDerivAt_Ioo_of_subseq_truncExtHyperYamabeFlowSol hT hd₀ hun hψ_mono huStar_lip
        huStar_unif j hpos1 hc hp s ⟨hs, by linarith⟩
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
    · have hdiff_Ioi : DifferentiableOn ℝ (fun τ ↦ uStar τ j) (Ioi 0) :=
        fun s hs ↦ (hderiv_pos s hs).differentiableAt.differentiableWithinAt
      have hcont_at_zero : ContinuousWithinAt (fun τ ↦ uStar τ j) (Ioi 0) 0 :=
        ((huStar_lip j).continuousOn.continuousWithinAt (le_rfl : (0 : ℝ) ∈ Ici 0)).mono
          Ioi_subset_Ici_self
      obtain ⟨hcurv_cont_01, -⟩ := hcurv_conv_and_cont j zero_le_one
      have htend_curv : Tendsto (fun s ↦ -extHyperCurvature T d₀ (uStar s) j) (𝓝[>] 0)
          (𝓝 (-extHyperCurvature T d₀ (uStar 0) j)) := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
        exact (hcurv_cont_01.continuousWithinAt ⟨le_rfl, zero_le_one⟩).mono Ioo_subset_Icc_self
      have htend_deriv : Tendsto (deriv fun τ ↦ uStar τ j) (𝓝[>] 0)
          (𝓝 (-extHyperCurvature T d₀ (uStar 0) j)) :=
        htend_curv.congr' (by
          filter_upwards [self_mem_nhdsWithin] with s hs using (hderiv_pos s hs).deriv.symm)
      exact hasDerivWithinAt_Ici_of_tendsto_deriv hdiff_Ioi hcont_at_zero self_mem_nhdsWithin
        htend_deriv
    · exact (hderiv_pos t ht_pos).hasDerivWithinAt
  have huStar_sol : IsExtHyperYamabeFlowSol T d₀ u0 uStar :=
    (isExtHyperYamabeFlowSol_def _ _ _ _).mpr ⟨huStar_glob, huStar_zero⟩
  exact ⟨uStar, huStar_sol, fun i ↦ contDiffOn_one_of_isExtHyperYamabeFlowGlobalSol hT hd₀
    huStar_glob i⟩

end LongTimeExistence

end DiscreteConformal
