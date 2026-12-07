module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arda Fazla, Abolfazl Hashemi, "Mitigating
   Spurious Correlations with Memorization-Guided Dataset De-Biasing", arXiv:2606.02830 (v1),
   https://arxiv.org/abs/2606.02830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SpikedSampleCovariance.PopulationCovariance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2606_02830.NTKDecomposition
public import Papers.arxiv_2606_02830.ProblemSetting
public import Papers.arxiv_2606_02830.SpikedDynamics

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Synthetic 2D Toy Model and Multi-Spurious NTK Dynamics

This module formalizes Appendix Section A.3.2 (2D Synthetic Toy Model) and Appendix Section
A.3.3 (Relaxation to Multiple Spurious Correlations) (`appendix/sec_a.tex`) of Fazla and Hashemi
(`arXiv:2606.02830v1`):

- **2D Synthetic Toy Model (Section A.3.2)**:
  `toyFeature`, `toyLinearLogit`, `toyCoreLogit`, `toySpurLogit`, `toyDecomposedLogit`,
  `empiricalNTK_toyDecomposedLogit` (showing exact two-spike NTK `twoSpikeNTK y a (βc^2) (βs^2)`),
  `toy_simplicity_bias_implies_squared_bias`, and `hasDerivAt_expected_toy_sublogits`.
- **Multiple Spurious Correlations (Section A.3.3)**:
  `IsMultiSpuriousDataset`, `IsMultiHomoSpikedKernel`,
  `hasDerivAt_subLogits_of_multiDecomposedGradientFlow`, `hasDerivAt_expected_multi_sublogits`
  (Theorem 5, `appendix/sec_a.tex:565-575`), `alignedSpuriousSet` / `conflictingSpuriousSet`,
  `hasDerivAt_expected_multi_margin`, `hasDerivAt_expected_multi_marginLoss`,
  `multi_simplicity_bias_iff` (Theorem 6, `appendix/sec_a.tex:591-596`), and
  `exists_time_multi_loss_increase_of_bias`.
- **Intended-Domain Realization**: `exists_multi_spurious_ode_witness`, instantiating an `M = 2`,
  `n = 4` multi-spurious `ODE.globalSolution` gradient-flow trajectory under independent standard
  Gaussian initialization `(gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators Gradient InnerProductSpace Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2606_02830

/-! ### 1. Synthetic 2D Toy Linear Model (Appendix A.3.2) -/

section ToyModel

/-- 2D feature vector `x = [βc * y, βs * a]` in `EuclideanSpace ℝ (Fin 2)` (Section A.3.2). -/
@[expose] noncomputable def toyFeature (βc βs y a : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![βc * y, βs * a]

/-- Unfolding lemma for `toyFeature`. -/
lemma toyFeature_def (βc βs y a : ℝ) :
    toyFeature βc βs y a = WithLp.toLp 2 ![βc * y, βs * a] := by rfl

/-- Linear logit `ŷ = w_c * (βc * y) + w_s * (βs * a)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def toyLinearLogit (w : EuclideanSpace ℝ (Fin 2)) (βc βs y a : ℝ) : ℝ :=
  ⟪toyFeature βc βs y a, w⟫_ℝ

/-- Unfolding lemma for `toyLinearLogit`. -/
lemma toyLinearLogit_def (w : EuclideanSpace ℝ (Fin 2)) (βc βs y a : ℝ) :
    toyLinearLogit w βc βs y a = ⟪toyFeature βc βs y a, w⟫_ℝ := by rfl

/-- Core linear subnetwork `h_c(x^c; w_c) = w_c * x^c`. -/
@[expose] def toyCoreLogit (xc wc : ℝ) : ℝ := wc * xc

/-- Unfolding lemma for `toyCoreLogit`. -/
lemma toyCoreLogit_def (xc wc : ℝ) : toyCoreLogit xc wc = wc * xc := by rfl

/-- Spurious linear subnetwork `h_s(x^s; w_s) = w_s * x^s`. -/
@[expose] def toySpurLogit (xs ws : ℝ) : ℝ := ws * xs

/-- Unfolding lemma for `toySpurLogit`. -/
lemma toySpurLogit_def (xs ws : ℝ) : toySpurLogit xs ws = ws * xs := by rfl

/-- Decomposed 2D linear model over `WithLp 2 (ℝ × ℝ)` for dataset `(y, a)`. -/
@[expose] def toyDecomposedLogit {n : ℕ} (βc βs : ℝ) (y a : Fin n → ℝ) (j : Fin n)
    (w : WithLp 2 (ℝ × ℝ)) : ℝ :=
  decomposedLogit (fun i ↦ βc * y i) (fun i ↦ βs * a i) toyCoreLogit toySpurLogit j w

/-- Unfolding lemma for `toyDecomposedLogit`. -/
lemma toyDecomposedLogit_def {n : ℕ} (βc βs : ℝ) (y a : Fin n → ℝ) (j : Fin n)
    (w : WithLp 2 (ℝ × ℝ)) :
    toyDecomposedLogit βc βs y a j w =
      decomposedLogit (fun i ↦ βc * y i) (fun i ↦ βs * a i) toyCoreLogit toySpurLogit j w := by
  rfl

/-- Equivalence between `toyLinearLogit` on `EuclideanSpace ℝ (Fin 2)` and `toyDecomposedLogit`
on `WithLp 2 (ℝ × ℝ)`. -/
lemma toyLinearLogit_eq_decomposed {n : ℕ} (βc βs : ℝ) (y a : Fin n → ℝ) (j : Fin n)
    (w : WithLp 2 (ℝ × ℝ)) :
    toyLinearLogit (WithLp.toLp 2 ![w.fst, w.snd]) βc βs (y j) (a j) =
      toyDecomposedLogit βc βs y a j w := by
  simp only [toyLinearLogit, toyFeature, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, toyDecomposedLogit, decomposedLogit_def,
    toyCoreLogit, toySpurLogit]

/-- Exact gradient of `toyCoreLogit xc`. -/
lemma hasGradientAt_toyCoreLogit (xc wc : ℝ) :
    HasGradientAt (toyCoreLogit xc) xc wc := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd : HasDerivAt (toyCoreLogit xc) xc wc :=
    ((hasDerivAt_id' wc).mul_const xc).congr_deriv (one_mul xc)
  refine hd.hasFDerivAt.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [InnerProductSpace.toDual_apply_apply, RCLike.inner_apply, mul_comm]

/-- Exact gradient of `toySpurLogit xs`. -/
lemma hasGradientAt_toySpurLogit (xs ws : ℝ) :
    HasGradientAt (toySpurLogit xs) xs ws :=
  hasGradientAt_toyCoreLogit xs ws

/-- Core NTK of the 2D toy model: `K_c(j, i) = βc ^ 2 * y j * y i`. -/
@[simp]
theorem empiricalNTK_toyCoreLogit {n : ℕ} (βc : ℝ) (y : Fin n → ℝ) (wc : ℝ) (j i : Fin n) :
    empiricalNTK toyCoreLogit wc (βc * y j) (βc * y i) = βc ^ 2 * y j * y i := by
  rw [empiricalNTK_def, (hasGradientAt_toyCoreLogit _ wc).gradient,
    (hasGradientAt_toyCoreLogit _ wc).gradient]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Spurious NTK of the 2D toy model: `K_s(j, i) = βs ^ 2 * a j * a i`. -/
@[simp]
theorem empiricalNTK_toySpurLogit {n : ℕ} (βs : ℝ) (a : Fin n → ℝ) (ws : ℝ) (j i : Fin n) :
    empiricalNTK toySpurLogit ws (βs * a j) (βs * a i) = βs ^ 2 * a j * a i :=
  empiricalNTK_toyCoreLogit βs a ws j i

/-- Total empirical NTK of the 2D toy model equals `twoSpikeNTK y a (βc ^ 2) (βs ^ 2)`. -/
theorem empiricalNTK_toyDecomposedLogit {n : ℕ} (βc βs : ℝ) (y a : Fin n → ℝ)
    (w : WithLp 2 (ℝ × ℝ)) (j i : Fin n) :
    empiricalNTK (toyDecomposedLogit βc βs y a) w j i =
      twoSpikeNTK y a (βc ^ 2) (βs ^ 2) j i := by
  have hfun : toyDecomposedLogit βc βs y a =
      decomposedLogit (fun k ↦ βc * y k) (fun k ↦ βs * a k) toyCoreLogit toySpurLogit := rfl
  rw [hfun, empiricalNTK_decomposedLogit _ _ _ _ w j i
    (hasGradientAt_toyCoreLogit _ _).differentiableAt
    (hasGradientAt_toySpurLogit _ _).differentiableAt
    (hasGradientAt_toyCoreLogit _ _).differentiableAt
    (hasGradientAt_toySpurLogit _ _).differentiableAt]
  simp [twoSpikeNTK_apply]

/-- When `0 < βc` and `0 < βs`, the 2D toy model kernel satisfies `IsHomoSpikedKernel` with
kernel strengths `βc ^ 2` and `βs ^ 2`. -/
theorem toySpikedKernel_of_linearModel {n : ℕ} {βc βs : ℝ} (hβc : 0 < βc) (hβs : 0 < βs)
    (y a : Fin n → ℝ) (wc ws : ℝ) :
    IsHomoSpikedKernel (fun j i ↦ empiricalNTK toyCoreLogit wc (βc * y j) (βc * y i))
      (fun j i ↦ empiricalNTK toySpurLogit ws (βs * a j) (βs * a i)) y a (βc ^ 2) (βs ^ 2) :=
  ⟨sq_pos_of_pos hβc, sq_pos_of_pos hβs,
    fun j i ↦ empiricalNTK_toyCoreLogit βc y wc j i,
    fun j i ↦ empiricalNTK_toySpurLogit βs a ws j i⟩

/-- On the 2D linear toy model (`α ∈ (1/2, 1]`), the linear-feature bias inequality
`βs * (2 * α - 1) > βc` implies the exact NTK squared-strength bias inequality
`βs ^ 2 * (2 * α - 1) > βc ^ 2`. -/
theorem toy_simplicity_bias_implies_squared_bias {βc βs α : ℝ} (hβc : 0 < βc)
    (hα_lb : 1 / 2 < α) (hα_ub : α ≤ 1) (hlin : βc < βs * (2 * α - 1)) :
    βc ^ 2 < βs ^ 2 * (2 * α - 1) := by
  have h1 : 0 < 2 * α - 1 := by linarith
  have h2 : 2 * α - 1 ≤ 1 := by linarith
  have hsq : βc ^ 2 < (βs * (2 * α - 1)) ^ 2 :=
    sq_lt_sq' (by linarith [hβc, hlin]) hlin
  have hdrop : (βs * (2 * α - 1)) ^ 2 ≤ βs ^ 2 * (2 * α - 1) := by
    have heq : (βs * (2 * α - 1)) ^ 2 = (βs ^ 2 * (2 * α - 1)) * (2 * α - 1) := by ring
    rw [heq]
    exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg βs) h1.le) h2
  linarith

/-- Expected initial subnetwork velocities and minority loss divergence for continuous-time
gradient flow on the 2D synthetic toy linear model. -/
theorem hasDerivAt_expected_toy_sublogits {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (w : Ω → ℝ → WithLp 2 (ℝ × ℝ))
    (y a : Fin n → ℝ) {α βc βs r : ℝ} (hr : 0 < r) (hβc : 0 < βc) (hβs : 0 < βs)
    (hdata : IsSpuriousDataset n y a α)
    (hsym : ∀ i, SymmetricLogitInit P (fun ω ↦ toyDecomposedLogit βc βs y a i (w ω 0)))
    (h_meas : ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ w ω t) P)
    (h_intc : ∀ j, Integrable (fun ω ↦ toyCoreLogit (βc * y j) (w ω 0).fst) P)
    (h_ints : ∀ j, Integrable (fun ω ↦ toySpurLogit (βs * a j) (w ω 0).snd) P)
    (h_ode : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r,
      HasDerivAt (w ω)
        (-gradient (ermLoss logisticLoss (toyDecomposedLogit βc βs y a) id y) (w ω t)) t) :
    ∀ j : Fin n,
      HasDerivAt (fun t ↦ ∫ ω, toyCoreLogit (βc * y j) (w ω t).fst ∂P) (βc ^ 2 / 2 * y j) 0 ∧
      HasDerivAt (fun t ↦ ∫ ω, toySpurLogit (βs * a j) (w ω t).snd ∂P)
        (βs ^ 2 * (2 * α - 1) / 2 * a j) 0 := by
  let hc : Fin n → Ω → ℝ → ℝ := fun j ω t ↦ toyCoreLogit (βc * y j) (w ω t).fst
  let hs : Fin n → Ω → ℝ → ℝ := fun j ω t ↦ toySpurLogit (βs * a j) (w ω t).snd
  let Kc : Fin n → Fin n → ℝ := fun j i ↦ βc ^ 2 * y j * y i
  let Ks : Fin n → Fin n → ℝ := fun j i ↦ βs ^ 2 * a j * a i
  have hkern : IsHomoSpikedKernel Kc Ks y a (βc ^ 2) (βs ^ 2) :=
    ⟨sq_pos_of_pos hβc, sq_pos_of_pos hβs, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have h_measc : ∀ j, ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hc j ω t) P := fun j ↦
    h_meas.mono fun t ht ↦
      ((continuous_id.mul continuous_const).comp
        (WithLp.fstL 2 ℝ ℝ ℝ).continuous).measurable.comp_aemeasurable
        ht.aemeasurable |>.aestronglyMeasurable
  have h_meass : ∀ j, ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hs j ω t) P := fun j ↦
    h_meas.mono fun t ht ↦
      ((continuous_id.mul continuous_const).comp
        (WithLp.sndL 2 ℝ ℝ ℝ).continuous).measurable.comp_aemeasurable
        ht.aemeasurable |>.aestronglyMeasurable
  have h_odec : ∀ j, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r,
      HasDerivAt (hc j ω)
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, Kc j i * logisticLossDeriv (y i) (hc i ω t + hs i ω t)) t := by
    intro j
    filter_upwards [h_ode] with ω hω t ht
    have hsub := (hasDerivAt_subLogit_of_decomposedGradientFlow
      (fun i : Fin n ↦ βc * y i) (fun i : Fin n ↦ βs * a i) toyCoreLogit toySpurLogit
      id y (w ω) (hω t ht) j
      (hasGradientAt_toyCoreLogit _ _).differentiableAt
      (hasGradientAt_toySpurLogit _ _).differentiableAt
      (fun _ ↦ (hasGradientAt_toyCoreLogit _ _).differentiableAt)
      (fun _ ↦ (hasGradientAt_toySpurLogit _ _).differentiableAt)).1
    refine hsub.congr_deriv ?_
    simp only [id_eq, Kc, decomposedLogit_def, hc, hs]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [empiricalNTK_toyCoreLogit]
  have h_odes : ∀ j, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r,
      HasDerivAt (hs j ω)
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, Ks j i * logisticLossDeriv (y i) (hc i ω t + hs i ω t)) t := by
    intro j
    filter_upwards [h_ode] with ω hω t ht
    have hsub := (hasDerivAt_subLogit_of_decomposedGradientFlow
      (fun i : Fin n ↦ βc * y i) (fun i : Fin n ↦ βs * a i) toyCoreLogit toySpurLogit
      id y (w ω) (hω t ht) j
      (hasGradientAt_toyCoreLogit _ _).differentiableAt
      (hasGradientAt_toySpurLogit _ _).differentiableAt
      (fun _ ↦ (hasGradientAt_toyCoreLogit _ _).differentiableAt)
      (fun _ ↦ (hasGradientAt_toySpurLogit _ _).differentiableAt)).2
    refine hsub.congr_deriv ?_
    simp only [id_eq, Ks, decomposedLogit_def, hc, hs]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [empiricalNTK_toySpurLogit]
  have hres := hasDerivAt_expected_homo_sublogits P hc hs Kc Ks y a hr hdata hkern
    (fun i ↦ by simpa [hc, hs, toyDecomposedLogit, decomposedLogit_def] using hsym i)
    h_measc h_meass h_intc h_ints h_odec h_odes
  intro j
  exact ⟨(hres j).1, (hres j).2.1⟩

end ToyModel

/-! ### 2. Relaxation to Multiple Spurious Correlations (Appendix A.3.3) -/

section MultiSpuriousDynamics

/-- Multi-spurious dataset structure (Section A.3.3): `M` binary spurious attributes `a · m`
with empirical majority fractions `α m ∈ (1 / 2, 1]` satisfying `IsSpuriousDataset`. -/
def IsMultiSpuriousDataset (n M : ℕ) (y : Fin n → ℝ) (a : Fin n → Fin M → ℝ)
    (α : Fin M → ℝ) : Prop :=
  0 < n ∧ IsBinarySign y ∧ ∀ m : Fin M, IsSpuriousDataset n y (fun i ↦ a i m) (α m)

/-- Unfolding lemma for `IsMultiSpuriousDataset`. -/
lemma isMultiSpuriousDataset_def (n M : ℕ) (y : Fin n → ℝ) (a : Fin n → Fin M → ℝ)
    (α : Fin M → ℝ) :
    IsMultiSpuriousDataset n M y a α =
      (0 < n ∧ IsBinarySign y ∧ ∀ m : Fin M, IsSpuriousDataset n y (fun i ↦ a i m) (α m)) := by
  rfl

/-- Multi-spurious homogeneous rank-1 spiked NTK decomposition (Section A.3.3 Assumption):
`K_c(j, i) = βc * y_j * y_i` and `K_{s,m}(j, i) = βs m * a_{j,m} * a_{i,m}` with `βc, βs m > 0`. -/
def IsMultiHomoSpikedKernel {n M : ℕ} (Kc : Fin n → Fin n → ℝ) (Ks : Fin M → Fin n → Fin n → ℝ)
    (y : Fin n → ℝ) (a : Fin n → Fin M → ℝ) (βc : ℝ) (βs : Fin M → ℝ) : Prop :=
  0 < βc ∧ (∀ m, 0 < βs m) ∧
    (∀ j i, Kc j i = βc * y j * y i) ∧
    (∀ m j i, Ks m j i = βs m * a j m * a i m)

/-- Unfolding lemma for `IsMultiHomoSpikedKernel`. -/
lemma isMultiHomoSpikedKernel_def {n M : ℕ} (Kc : Fin n → Fin n → ℝ)
    (Ks : Fin M → Fin n → Fin n → ℝ) (y : Fin n → ℝ) (a : Fin n → Fin M → ℝ) (βc : ℝ)
    (βs : Fin M → ℝ) :
    IsMultiHomoSpikedKernel Kc Ks y a βc βs =
      (0 < βc ∧ (∀ m, 0 < βs m) ∧ (∀ j i, Kc j i = βc * y j * y i) ∧
        (∀ m j i, Ks m j i = βs m * a j m * a i m)) := by rfl

/-- Under gradient flow of `multiDecomposedLogit` over `WithLp 2 (E × PiLp 2 F)`, the core
subnetwork and each `m`-th spurious subnetwork obey separate NTK ODEs driven by total-logit loss
gradients. -/
theorem hasDerivAt_subLogits_of_multiDecomposedGradientFlow {X Xc : Type*} {M : ℕ}
    {Xs : Fin M → Type*} {E : Type*} {F : Fin M → Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [∀ m, NormedAddCommGroup (F m)] [∀ m, InnerProductSpace ℝ (F m)] [∀ m, CompleteSpace (F m)]
    {n : ℕ} (projC : X → Xc) (projS : ∀ m, X → Xs m) (hc : Xc → E → ℝ)
    (hs : ∀ m, Xs m → F m → ℝ) (x : Fin n → X) (y : Fin n → ℝ)
    (w : ℝ → WithLp 2 (E × PiLp 2 F)) {t : ℝ}
    (hw : HasDerivAt w
      (-gradient (ermLoss logisticLoss (multiDecomposedLogit projC projS hc hs) x y) (w t)) t)
    (x₀ : X) (hhc₀ : DifferentiableAt ℝ (hc (projC x₀)) (w t).fst)
    (hhs₀ : ∀ m, DifferentiableAt ℝ (hs m (projS m x₀)) ((w t).snd m))
    (hhci : ∀ i, DifferentiableAt ℝ (hc (projC (x i))) (w t).fst)
    (hhsi : ∀ i m, DifferentiableAt ℝ (hs m (projS m (x i))) ((w t).snd m)) :
    HasDerivAt (fun s ↦ hc (projC x₀) (w s).fst)
      (-(n : ℝ)⁻¹ * ∑ i : Fin n, empiricalNTK hc (w t).fst (projC x₀) (projC (x i)) *
        logisticLossDeriv (y i) (multiDecomposedLogit projC projS hc hs (x i) (w t))) t ∧
    ∀ m : Fin M, HasDerivAt (fun s ↦ hs m (projS m x₀) ((w s).snd m))
      (-(n : ℝ)⁻¹ * ∑ i : Fin n, empiricalNTK (hs m) ((w t).snd m) (projS m x₀) (projS m (x i)) *
        logisticLossDeriv (y i) (multiDecomposedLogit projC projS hc hs (x i) (w t))) t := by
  let h := multiDecomposedLogit projC projS hc hs
  have hgrad : gradient (ermLoss logisticLoss h x y) (w t) = (n : ℝ)⁻¹ • ∑ i : Fin n,
      logisticLossDeriv (y i) (h (x i) (w t)) •
        WithLp.toLp 2 (gradient (hc (projC (x i))) (w t).fst,
          WithLp.toLp 2 fun m ↦ gradient (hs m (projS m (x i))) ((w t).snd m)) := by
    rw [gradient_ermLoss logisticLoss h x y (w t)
      (fun i ↦ hasDerivAt_logisticLoss (y i) (h (x i) (w t)))
      (fun i ↦ (hasGradientAt_multiDecomposedLogit projC projS hc hs (x i) (w t)
        (hhci i) (hhsi i)).differentiableAt)]
    refine congrArg ((n : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [(hasGradientAt_multiDecomposedLogit projC projS hc hs (x i) (w t)
      (hhci i) (hhsi i)).gradient]
  constructor
  · have hwfst : HasDerivAt (fun s ↦ (w s).fst)
        (-(n : ℝ)⁻¹ • ∑ i : Fin n, logisticLossDeriv (y i) (h (x i) (w t)) •
          gradient (hc (projC (x i))) (w t).fst) t := by
      have hcomp := (WithLp.fstL 2 ℝ E (PiLp 2 F)).hasFDerivAt.comp_hasDerivAt t hw
      refine hcomp.congr_deriv ?_
      rw [map_neg, hgrad, map_smul, map_sum, neg_smul]
      simp only [map_smul, WithLp.fstL_apply]
      rfl
    have hccomp := hhc₀.hasFDerivAt.comp_hasDerivAt t hwfst
    refine hccomp.congr_deriv ?_
    rw [hhc₀.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
    simp only [real_inner_smul_right, inner_sum, empiricalNTK_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  · intro m
    let projM : WithLp 2 (E × PiLp 2 F) →L[ℝ] F m :=
      (PiLp.proj 2 F m).comp (WithLp.sndL 2 ℝ E (PiLp 2 F))
    have hwm : HasDerivAt (fun s ↦ (w s).snd m)
        (-(n : ℝ)⁻¹ • ∑ i : Fin n, logisticLossDeriv (y i) (h (x i) (w t)) •
          gradient (hs m (projS m (x i))) ((w t).snd m)) t := by
      have hcomp := projM.hasFDerivAt.comp_hasDerivAt t hw
      refine hcomp.congr_deriv ?_
      rw [map_neg, hgrad, map_smul, map_sum, neg_smul]
      simp only [map_smul, projM, ContinuousLinearMap.coe_comp, Function.comp_apply,
        WithLp.sndL_apply, PiLp.proj_apply]
      rfl
    have hmcomp := (hhs₀ m).hasFDerivAt.comp_hasDerivAt t hwm
    refine hmcomp.congr_deriv ?_
    rw [(hhs₀ m).hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
    simp only [real_inner_smul_right, inner_sum, empiricalNTK_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Theorem 5 (Appendix A.3.3, `appendix/sec_a.tex:565-575`)**:
initial expected velocities of the core subnetwork, each `m`-th spurious subnetwork, and the
total expected logit `hc + ∑ m, hs m`. -/
theorem hasDerivAt_expected_multi_sublogits {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n M : ℕ} (hc : Fin n → Ω → ℝ → ℝ)
    (hs : Fin M → Fin n → Ω → ℝ → ℝ) (Kc : Fin n → Fin n → ℝ)
    (Ks : Fin M → Fin n → Fin n → ℝ) (y : Fin n → ℝ) (a : Fin n → Fin M → ℝ)
    (α βs : Fin M → ℝ) {βc r : ℝ} (hr : 0 < r)
    (hdata : IsMultiSpuriousDataset n M y a α)
    (hkern : IsMultiHomoSpikedKernel Kc Ks y a βc βs)
    (hsym : ∀ i, SymmetricLogitInit P (fun ω ↦ hc i ω 0 + ∑ m : Fin M, hs m i ω 0))
    (h_measc : ∀ j, ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hc j ω t) P)
    (h_meass : ∀ m j, ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hs m j ω t) P)
    (h_intc : ∀ j, Integrable (fun ω ↦ hc j ω 0) P)
    (h_ints : ∀ m j, Integrable (fun ω ↦ hs m j ω 0) P)
    (h_odec : ∀ j, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r,
      HasDerivAt (hc j ω)
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, Kc j i *
          logisticLossDeriv (y i) (hc i ω t + ∑ m : Fin M, hs m i ω t)) t)
    (h_odes : ∀ m j, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r,
      HasDerivAt (hs m j ω)
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, Ks m j i *
          logisticLossDeriv (y i) (hc i ω t + ∑ m' : Fin M, hs m' i ω t)) t) :
    ∀ j : Fin n,
      HasDerivAt (fun t ↦ ∫ ω, hc j ω t ∂P) (βc / 2 * y j) 0 ∧
      (∀ m : Fin M, HasDerivAt (fun t ↦ ∫ ω, hs m j ω t ∂P)
        (βs m * (2 * α m - 1) / 2 * a j m) 0) ∧
      HasDerivAt (fun t ↦ ∫ ω, (hc j ω t + ∑ m : Fin M, hs m j ω t) ∂P)
        (βc / 2 * y j + ∑ m : Fin M, βs m * (2 * α m - 1) / 2 * a j m) 0 := by
  intro j
  let h : Fin n → Ω → ℝ → ℝ := fun i ω t ↦ hc i ω t + ∑ m : Fin M, hs m i ω t
  have hmeasi : ∀ i, AEStronglyMeasurable (fun ω ↦ h i ω 0) P := fun i ↦
    (h_intc i).aestronglyMeasurable.add (by
      rw [show (fun ω ↦ ∑ m : Fin M, hs m i ω 0) =
          ∑ m : Fin M, (fun ω ↦ hs m i ω 0) from by ext ω; simp]
      exact Finset.aestronglyMeasurable_sum _ fun m _ ↦ (h_ints m i).aestronglyMeasurable)
  have hinit : ∀ i : Fin n, ∫ ω, logisticLossDeriv (y i) (h i ω 0) ∂P = -(1 / 2) * y i :=
    fun i ↦ expected_init_grad_eq P (hsym i) (y i)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hdata.1
  have hdc : HasDerivAt (fun t ↦ ∫ ω, hc j ω t ∂P) (βc / 2 * y j) 0 := by
    refine (hasDerivAt_expectedSublogit_of_ode P (hc j) h (Kc j) y hr
      (h_measc j) hmeasi (h_intc j) (h_odec j)).congr_deriv ?_
    simp_rw [hinit, hkern.2.2.1 j]
    have hsum : ∑ i : Fin n, βc * y j * y i * (-(1 / 2) * y i) =
        -(βc / 2 * y j) * ∑ i : Fin n, y i * y i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    have hyy : ∑ i : Fin n, y i * y i = (n : ℝ) := by simp_rw [hdata.2.1.mul_self]; simp
    rw [hyy]
    field_simp [hn_pos.ne']
  have hds : ∀ m : Fin M, HasDerivAt (fun t ↦ ∫ ω, hs m j ω t ∂P)
      (βs m * (2 * α m - 1) / 2 * a j m) 0 := by
    intro m
    refine (hasDerivAt_expectedSublogit_of_ode P (hs m j) h (Ks m j) y hr
      (h_meass m j) hmeasi (h_ints m j) (h_odes m j)).congr_deriv ?_
    simp_rw [hinit, hkern.2.2.2 m j]
    have hsum : ∑ i : Fin n, βs m * a j m * a i m * (-(1 / 2) * y i) =
        -(βs m / 2 * a j m) * ∑ i : Fin n, a i m * y i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, sum_spurious_mul_label_eq (hdata.2.2 m)]
    field_simp [hn_pos.ne']
  have hmeas_sum : ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ h j ω t) P := by
    have hfin : ∀ᶠ t in 𝓝 0, ∀ m ∈ (Finset.univ : Finset (Fin M)),
        AEStronglyMeasurable (fun ω ↦ hs m j ω t) P :=
      (Filter.eventually_all_finset Finset.univ).mpr fun m _ ↦ h_meass m j
    filter_upwards [h_measc j, hfin] with t htc hts
    refine htc.add ?_
    rw [show (fun ω ↦ ∑ m : Fin M, hs m j ω t) =
        ∑ m : Fin M, (fun ω ↦ hs m j ω t) from by ext ω; simp]
    exact Finset.aestronglyMeasurable_sum _ fun m hm ↦ hts m hm
  have hint_sum : Integrable (fun ω ↦ h j ω 0) P := by
    refine (h_intc j).add ?_
    induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ P
    | @insert m s hm ih =>
      simp only [Finset.sum_insert hm]
      exact (h_ints m j).add ih
  have hode_sum : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r,
      HasDerivAt (h j ω)
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, (Kc j i + ∑ m : Fin M, Ks m j i) *
          logisticLossDeriv (y i) (h i ω t)) t := by
    have h_all : ∀ᵐ ω ∂P, ∀ m : Fin M, ∀ t ∈ Metric.ball 0 r,
        HasDerivAt (hs m j ω) (-(n : ℝ)⁻¹ * ∑ i : Fin n, Ks m j i *
          logisticLossDeriv (y i) (h i ω t)) t :=
      ae_all_iff.mpr fun m ↦ h_odes m j
    filter_upwards [h_odec j, h_all] with ω hωc hωs t ht
    have hsum_s : HasDerivAt (fun s ↦ ∑ m : Fin M, hs m j ω s)
        (∑ m : Fin M, -(n : ℝ)⁻¹ * ∑ i : Fin n, Ks m j i *
          logisticLossDeriv (y i) (h i ω t)) t := by
      convert HasDerivAt.sum (u := Finset.univ) fun m _ ↦ hωs m t ht using 1
      ext s; simp
    refine ((hωc t ht).add hsum_s).congr_deriv ?_
    have hfac : (∑ m : Fin M, -(n : ℝ)⁻¹ * ∑ i : Fin n, Ks m j i *
        logisticLossDeriv (y i) (h i ω t)) =
        -(n : ℝ)⁻¹ * ∑ i : Fin n, (∑ m : Fin M, Ks m j i) *
          logisticLossDeriv (y i) (h i ω t) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
    rw [hfac, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hdtot : HasDerivAt (fun t ↦ ∫ ω, (hc j ω t + ∑ m : Fin M, hs m j ω t) ∂P)
      (βc / 2 * y j + ∑ m : Fin M, βs m * (2 * α m - 1) / 2 * a j m) 0 := by
    refine (hasDerivAt_expectedSublogit_of_ode P (h j) h
      (fun i ↦ Kc j i + ∑ m : Fin M, Ks m j i) y hr hmeas_sum hmeasi hint_sum
      hode_sum).congr_deriv ?_
    simp_rw [hinit, hkern.2.2.1 j, hkern.2.2.2 _ j, add_mul, Finset.sum_add_distrib]
    have hc_eval : ∑ i : Fin n, βc * y j * y i * (-(1 / 2) * y i) =
        -(βc / 2 * y j * (n : ℝ)) := by
      calc ∑ i : Fin n, βc * y j * y i * (-(1 / 2) * y i)
          = -(βc / 2 * y j) * ∑ i : Fin n, y i * y i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = -(βc / 2 * y j * (n : ℝ)) := by simp_rw [hdata.2.1.mul_self]; simp
    have hs_eval : ∑ i : Fin n, (∑ m : Fin M, βs m * a j m * a i m) * (-(1 / 2) * y i) =
        -(∑ m : Fin M, βs m * (2 * α m - 1) / 2 * a j m * (n : ℝ)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      calc ∑ i : Fin n, βs m * a j m * a i m * (-(1 / 2) * y i)
          = -(βs m / 2 * a j m) * ∑ i : Fin n, a i m * y i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = -(βs m / 2 * a j m) * ((n : ℝ) * (2 * α m - 1)) := by
            rw [sum_spurious_mul_label_eq (hdata.2.2 m)]
        _ = -(βs m * (2 * α m - 1) / 2 * a j m * (n : ℝ)) := by ring
    rw [hc_eval, hs_eval, ← Finset.sum_mul]
    field_simp [hn_pos.ne']
    ring
  exact ⟨hdc, hds, hdtot⟩

/-- Aligned spurious indices `M_align(j) = {m | y_j * a_{j,m} = 1}` (Section A.3.3). -/
@[expose] noncomputable def alignedSpuriousSet {n M : ℕ} (y : Fin n → ℝ)
    (a : Fin n → Fin M → ℝ) (j : Fin n) : Finset (Fin M) :=
  Finset.univ.filter fun m ↦ y j * a j m = 1

/-- Unfolding lemma for `alignedSpuriousSet`. -/
lemma alignedSpuriousSet_def {n M : ℕ} (y : Fin n → ℝ) (a : Fin n → Fin M → ℝ) (j : Fin n) :
    alignedSpuriousSet y a j = Finset.univ.filter fun m ↦ y j * a j m = 1 := by rfl

/-- Membership characterization for `alignedSpuriousSet`. -/
@[simp, grind =]
lemma mem_alignedSpuriousSet_iff {n M : ℕ} (y : Fin n → ℝ) (a : Fin n → Fin M → ℝ)
    (j : Fin n) (m : Fin M) :
    m ∈ alignedSpuriousSet y a j ↔ y j * a j m = 1 := by
  simp [alignedSpuriousSet_def]

/-- Conflicting spurious indices `M_conflict(j) = {m | y_j * a_{j,m} = -1}` (Section A.3.3). -/
@[expose] noncomputable def conflictingSpuriousSet {n M : ℕ} (y : Fin n → ℝ)
    (a : Fin n → Fin M → ℝ) (j : Fin n) : Finset (Fin M) :=
  Finset.univ.filter fun m ↦ y j * a j m = -1

/-- Unfolding lemma for `conflictingSpuriousSet`. -/
lemma conflictingSpuriousSet_def {n M : ℕ} (y : Fin n → ℝ) (a : Fin n → Fin M → ℝ) (j : Fin n) :
    conflictingSpuriousSet y a j = Finset.univ.filter fun m ↦ y j * a j m = -1 := by rfl

/-- Membership characterization for `conflictingSpuriousSet`. -/
@[simp, grind =]
lemma mem_conflictingSpuriousSet_iff {n M : ℕ} (y : Fin n → ℝ) (a : Fin n → Fin M → ℝ)
    (j : Fin n) (m : Fin M) :
    m ∈ conflictingSpuriousSet y a j ↔ y j * a j m = -1 := by
  simp [conflictingSpuriousSet_def]

lemma alignedSpuriousSet_disjoint {n M : ℕ} (y : Fin n → ℝ) (a : Fin n → Fin M → ℝ)
    (j : Fin n) : Disjoint (alignedSpuriousSet y a j) (conflictingSpuriousSet y a j) := by
  rw [Finset.disjoint_left]
  intro m h1 h2
  simp only [alignedSpuriousSet, conflictingSpuriousSet, Finset.mem_filter, Finset.mem_univ,
    true_and] at h1 h2
  linarith

lemma alignedSpuriousSet_union_conflictingSpuriousSet {n M : ℕ} {y : Fin n → ℝ}
    {a : Fin n → Fin M → ℝ} {α : Fin M → ℝ} (hdata : IsMultiSpuriousDataset n M y a α)
    (j : Fin n) :
    alignedSpuriousSet y a j ∪ conflictingSpuriousSet y a j = Finset.univ := by
  ext m
  simp only [Finset.mem_union, alignedSpuriousSet, conflictingSpuriousSet, Finset.mem_filter,
    Finset.mem_univ, true_and, iff_true]
  rcases hdata.2.1.eq_or_eq_neg (hdata.2.2 m).2.2.1 j with heq | heq
  · left; exact (hdata.2.1.mul_eq_one_iff (hdata.2.2 m).2.2.1 j).mpr heq
  · right; exact (hdata.2.1.mul_eq_neg_one_iff (hdata.2.2 m).2.2.1 j).mpr heq

/-- **Theorem 6 proof — Generalized Simplicity Bias Margin Derivative (Appendix A.3.3, Eq. (73))**:
initial expected margin time derivative split into `alignedSpuriousSet` and
`conflictingSpuriousSet`. -/
theorem hasDerivAt_expected_multi_margin {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n M : ℕ} (hc : Fin n → Ω → ℝ → ℝ)
    (hs : Fin M → Fin n → Ω → ℝ → ℝ) (Kc : Fin n → Fin n → ℝ)
    (Ks : Fin M → Fin n → Fin n → ℝ) (y : Fin n → ℝ) (a : Fin n → Fin M → ℝ)
    (α βs : Fin M → ℝ) {βc r : ℝ} (hr : 0 < r)
    (hdata : IsMultiSpuriousDataset n M y a α)
    (hkern : IsMultiHomoSpikedKernel Kc Ks y a βc βs)
    (hsym : ∀ i, SymmetricLogitInit P (fun ω ↦ hc i ω 0 + ∑ m : Fin M, hs m i ω 0))
    (h_measc : ∀ j, ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hc j ω t) P)
    (h_meass : ∀ m j, ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hs m j ω t) P)
    (h_intc : ∀ j, Integrable (fun ω ↦ hc j ω 0) P)
    (h_ints : ∀ m j, Integrable (fun ω ↦ hs m j ω 0) P)
    (h_odec : ∀ j, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r,
      HasDerivAt (hc j ω)
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, Kc j i *
          logisticLossDeriv (y i) (hc i ω t + ∑ m : Fin M, hs m i ω t)) t)
    (h_odes : ∀ m j, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r,
      HasDerivAt (hs m j ω)
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, Ks m j i *
          logisticLossDeriv (y i) (hc i ω t + ∑ m' : Fin M, hs m' i ω t)) t) (j : Fin n) :
    HasDerivAt (fun t ↦ expectedMargin P (fun i ω s ↦ hc i ω s + ∑ m : Fin M, hs m i ω s) y j t)
      (βc / 2 + ∑ m ∈ alignedSpuriousSet y a j, βs m * (2 * α m - 1) / 2 -
        ∑ m ∈ conflictingSpuriousSet y a j, βs m * (2 * α m - 1) / 2) 0 := by
  let h : Fin n → Ω → ℝ → ℝ := fun i ω s ↦ hc i ω s + ∑ m : Fin M, hs m i ω s
  have hvel := hasDerivAt_expected_multi_sublogits P hc hs Kc Ks y a α βs hr hdata hkern hsym
    h_measc h_meass h_intc h_ints h_odec h_odes j
  have hd := hvel.2.2.const_mul (y j)
  rw [show (fun t ↦ y j * ∫ ω, (hc j ω t + ∑ m : Fin M, hs m j ω t) ∂P) =
      fun t ↦ expectedMargin P h y j t from
    funext fun t ↦ (expectedMargin_eq_mul_integral P h y j t).symm] at hd
  refine hd.congr_deriv ?_
  calc y j * (βc / 2 * y j + ∑ m : Fin M, βs m * (2 * α m - 1) / 2 * a j m)
      = βc / 2 * (y j * y j) + ∑ m : Fin M, (βs m * (2 * α m - 1) / 2) * (y j * a j m) := by
        rw [mul_add, Finset.mul_sum]; refine congrArg₂ (· + ·) (by ring)
          (Finset.sum_congr rfl fun m _ ↦ by ring)
    _ = βc / 2 +
          ((∑ m ∈ alignedSpuriousSet y a j, βs m * (2 * α m - 1) / 2 * (y j * a j m)) +
            (∑ m ∈ conflictingSpuriousSet y a j, βs m * (2 * α m - 1) / 2 * (y j * a j m))) := by
        rw [hdata.2.1.mul_self j, mul_one, ← Finset.sum_union (alignedSpuriousSet_disjoint y a j),
          alignedSpuriousSet_union_conflictingSpuriousSet hdata j]
    _ = βc / 2 + ∑ m ∈ alignedSpuriousSet y a j, βs m * (2 * α m - 1) / 2 -
          ∑ m ∈ conflictingSpuriousSet y a j, βs m * (2 * α m - 1) / 2 := by
        have h1 : ∑ m ∈ alignedSpuriousSet y a j, βs m * (2 * α m - 1) / 2 * (y j * a j m) =
            ∑ m ∈ alignedSpuriousSet y a j, βs m * (2 * α m - 1) / 2 := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          simp only [alignedSpuriousSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          rw [hm, mul_one]
        have h2 : ∑ m ∈ conflictingSpuriousSet y a j, βs m * (2 * α m - 1) / 2 * (y j * a j m) =
            -(∑ m ∈ conflictingSpuriousSet y a j, βs m * (2 * α m - 1) / 2) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          simp only [conflictingSpuriousSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          rw [hm, mul_neg_one]
        rw [h1, h2]
        ring

/-- **Theorem 6 proof — Generalized Simplicity Bias Margin Loss Derivative**
(Appendix A.3.3, `appendix/sec_a.tex:611`): at `t = 0`,
`d/dt marginLoss (m̄_t(x_j))|_{t=0} = -(1 / 2) * d/dt m̄_t(x_j)|_{t=0}`. -/
theorem hasDerivAt_expected_multi_marginLoss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n M : ℕ} (hc : Fin n → Ω → ℝ → ℝ)
    (hs : Fin M → Fin n → Ω → ℝ → ℝ) (Kc : Fin n → Fin n → ℝ)
    (Ks : Fin M → Fin n → Fin n → ℝ) (y : Fin n → ℝ) (a : Fin n → Fin M → ℝ)
    (α βs : Fin M → ℝ) {βc r : ℝ} (hr : 0 < r)
    (hdata : IsMultiSpuriousDataset n M y a α)
    (hkern : IsMultiHomoSpikedKernel Kc Ks y a βc βs)
    (hsym : ∀ i, SymmetricLogitInit P (fun ω ↦ hc i ω 0 + ∑ m : Fin M, hs m i ω 0))
    (h_measc : ∀ j, ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hc j ω t) P)
    (h_meass : ∀ m j, ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hs m j ω t) P)
    (h_intc : ∀ j, Integrable (fun ω ↦ hc j ω 0) P)
    (h_ints : ∀ m j, Integrable (fun ω ↦ hs m j ω 0) P)
    (h_odec : ∀ j, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r,
      HasDerivAt (hc j ω)
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, Kc j i *
          logisticLossDeriv (y i) (hc i ω t + ∑ m : Fin M, hs m i ω t)) t)
    (h_odes : ∀ m j, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r,
      HasDerivAt (hs m j ω)
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, Ks m j i *
          logisticLossDeriv (y i) (hc i ω t + ∑ m' : Fin M, hs m' i ω t)) t) (j : Fin n) :
    HasDerivAt
      (fun t ↦ marginLoss
        (expectedMargin P (fun i ω s ↦ hc i ω s + ∑ m : Fin M, hs m i ω s) y j t))
      (-(1 / 2) * (βc / 2 + ∑ m ∈ alignedSpuriousSet y a j, βs m * (2 * α m - 1) / 2 -
        ∑ m ∈ conflictingSpuriousSet y a j, βs m * (2 * α m - 1) / 2)) 0 := by
  let h : Fin n → Ω → ℝ → ℝ := fun i ω s ↦ hc i ω s + ∑ m : Fin M, hs m i ω s
  have hm0 : expectedMargin P h y j 0 = 0 :=
    expectedMargin_zero_eq_zero P h y j (hsym j) ((h_intc j).add (by
      induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ P
      | @insert m s hm ih => simp only [Finset.sum_insert hm]; exact (h_ints m j).add ih))
  have hmd := hasDerivAt_expected_multi_margin P hc hs Kc Ks y a α βs hr hdata hkern hsym
    h_measc h_meass h_intc h_ints h_odec h_odes j
  have hloss : HasDerivAt marginLoss (-(1 / 2)) (expectedMargin P h y j 0) := by
    rw [hm0]
    have h1 := hasDerivAt_logisticLoss 1 0
    rw [show logisticLoss 1 = marginLoss from
      funext fun x ↦ by simp [logisticLoss_eq_marginLoss]] at h1
    simp only [logisticLossDeriv_zero] at h1
    exact h1.congr_deriv (by norm_num)
  exact hloss.comp 0 hmd

/-- **Theorem 6 (Appendix A.3.3, `appendix/sec_a.tex:591-596`, Generalized Simplicity Bias Iff)**:
the initial expected margin velocity is negative (equivalently, the initial expected margin loss
derivative is positive) iff the conflicting weighted spurious sum exceeds `βc` plus the aligned
sum. -/
theorem multi_simplicity_bias_iff {n M : ℕ} (y : Fin n → ℝ) (a : Fin n → Fin M → ℝ)
    (α βs : Fin M → ℝ) (βc : ℝ) (j : Fin n) :
    (βc / 2 + ∑ m ∈ alignedSpuriousSet y a j, βs m * (2 * α m - 1) / 2 -
        ∑ m ∈ conflictingSpuriousSet y a j, βs m * (2 * α m - 1) / 2 < 0) ↔
      βc + ∑ m ∈ alignedSpuriousSet y a j, βs m * (2 * α m - 1) <
        ∑ m ∈ conflictingSpuriousSet y a j, βs m * (2 * α m - 1) := by
  have ha_sum : ∑ m ∈ alignedSpuriousSet y a j, βs m * (2 * α m - 1) / 2 =
      (∑ m ∈ alignedSpuriousSet y a j, βs m * (2 * α m - 1)) / 2 := by
    rw [Finset.sum_div]
  have hc_sum : ∑ m ∈ conflictingSpuriousSet y a j, βs m * (2 * α m - 1) / 2 =
      (∑ m ∈ conflictingSpuriousSet y a j, βs m * (2 * α m - 1)) / 2 := by
    rw [Finset.sum_div]
  rw [ha_sum, hc_sum]
  constructor <;> intro h <;> linarith

/-- Under the generalized simplicity bias condition `sec_a.tex:594`, there exists `T > 0` such that
on `(0, T)` the sample's expected margin is strictly negative and its expected margin loss exceeds
`log 2`. -/
theorem exists_time_multi_loss_increase_of_bias {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n M : ℕ} (hc : Fin n → Ω → ℝ → ℝ)
    (hs : Fin M → Fin n → Ω → ℝ → ℝ) (Kc : Fin n → Fin n → ℝ)
    (Ks : Fin M → Fin n → Fin n → ℝ) (y : Fin n → ℝ) (a : Fin n → Fin M → ℝ)
    (α βs : Fin M → ℝ) {βc r : ℝ} (hr : 0 < r)
    (hdata : IsMultiSpuriousDataset n M y a α)
    (hkern : IsMultiHomoSpikedKernel Kc Ks y a βc βs)
    (hsym : ∀ i, SymmetricLogitInit P (fun ω ↦ hc i ω 0 + ∑ m : Fin M, hs m i ω 0))
    (h_measc : ∀ j, ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hc j ω t) P)
    (h_meass : ∀ m j, ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hs m j ω t) P)
    (h_intc : ∀ j, Integrable (fun ω ↦ hc j ω 0) P)
    (h_ints : ∀ m j, Integrable (fun ω ↦ hs m j ω 0) P)
    (h_odec : ∀ j, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r,
      HasDerivAt (hc j ω)
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, Kc j i *
          logisticLossDeriv (y i) (hc i ω t + ∑ m : Fin M, hs m i ω t)) t)
    (h_odes : ∀ m j, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r,
      HasDerivAt (hs m j ω)
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, Ks m j i *
          logisticLossDeriv (y i) (hc i ω t + ∑ m' : Fin M, hs m' i ω t)) t)
    {j : Fin n}
    (hbias : βc + ∑ m ∈ alignedSpuriousSet y a j, βs m * (2 * α m - 1) <
      ∑ m ∈ conflictingSpuriousSet y a j, βs m * (2 * α m - 1)) :
    ∃ T > 0, ∀ t ∈ Set.Ioo 0 T,
      expectedMargin P (fun i ω s ↦ hc i ω s + ∑ m : Fin M, hs m i ω s) y j t < 0 ∧
      Real.log 2 <
        marginLoss (expectedMargin P (fun i ω s ↦ hc i ω s + ∑ m : Fin M, hs m i ω s) y j t) := by
  let h : Fin n → Ω → ℝ → ℝ := fun i ω s ↦ hc i ω s + ∑ m : Fin M, hs m i ω s
  have hm0 : expectedMargin P h y j 0 = 0 :=
    expectedMargin_zero_eq_zero P h y j (hsym j) ((h_intc j).add (by
      induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ P
      | @insert m s hm ih => simp only [Finset.sum_insert hm]; exact (h_ints m j).add ih))
  have hmd := hasDerivAt_expected_multi_margin P hc hs Kc Ks y a α βs hr hdata hkern hsym
    h_measc h_meass h_intc h_ints h_odec h_odes j
  have hd_neg := (multi_simplicity_bias_iff y a α βs βc j).mpr hbias
  obtain ⟨T, hT, hneg⟩ := exists_neg_of_hasDerivAt_zero_neg hm0 hmd hd_neg
  exact ⟨T, hT, fun t ht ↦ ⟨hneg t ht, marginLoss_gt_log_two_iff.mpr (hneg t ht)⟩⟩

end MultiSpuriousDynamics

/-! ### 3. Multi-Spurious Non-Vacuity Realization (`M = 2`, `n = 4`) -/

section MultiNonVacuityWitness

private lemma lipschitzWith_sigmoid_multi : LipschitzWith (1 / 4 : ℝ≥0) Real.sigmoid := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (Real.hasDerivAt_sigmoid x).differentiableAt)
    fun x ↦ ?_
  rw [(Real.hasDerivAt_sigmoid x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  exact (abs_sigmoid_mul_one_sub_le x).trans_eq (by norm_num)

private lemma integrable_id_gaussianReal_multi (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x) (gaussianReal 0 v) := by
  have h1 : Integrable (fun x : ℝ ↦ Real.exp ((1 : ℝ) * x)) (gaussianReal 0 v) :=
    integrable_exp_mul_gaussianReal 1
  have h2 : Integrable (fun x : ℝ ↦ Real.exp ((-1 : ℝ) * x)) (gaussianReal 0 v) :=
    integrable_exp_mul_gaussianReal (-1)
  refine ((h1.add h2).mono aestronglyMeasurable_id (.of_forall fun x ↦ ?_))
  rw [Real.norm_eq_abs, Pi.add_apply, one_mul, neg_one_mul, Real.norm_of_nonneg (by positivity)]
  have hle1 : x ≤ Real.exp x := le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp x)
  have hle2 : -x ≤ Real.exp (-x) :=
    le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp (-x))
  exact abs_le.mpr ⟨by linarith [Real.exp_pos x], by linarith [Real.exp_pos (-x)]⟩

/-- Concrete `n = 4`, `M = 2` multi-spurious linear gradient-flow trajectory initialized with
independent centered Gaussians on `ℝ × ℝ × ℝ`, witnessing joint satisfiability of
`IsMultiSpuriousDataset`, `IsMultiHomoSpikedKernel`, `hasDerivAt_expected_multi_sublogits`, and
`exists_time_multi_loss_increase_of_bias` at sample `j = 3` (where `0 ∈ conflictingSpuriousSet`
with `βs 0 = 9` and `1 ∈ alignedSpuriousSet` with `βs 1 = 1`, `βc = 1`). -/
theorem exists_multi_spurious_ode_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (hc : Fin 4 → Ω → ℝ → ℝ) (hs : Fin 2 → Fin 4 → Ω → ℝ → ℝ)
      (Kc : Fin 4 → Fin 4 → ℝ) (Ks : Fin 2 → Fin 4 → Fin 4 → ℝ)
      (y : Fin 4 → ℝ) (a : Fin 4 → Fin 2 → ℝ) (α βs : Fin 2 → ℝ),
      IsMultiSpuriousDataset 4 2 y a α ∧
      IsMultiHomoSpikedKernel Kc Ks y a 1 βs ∧
      (∀ i, SymmetricLogitInit P (fun ω ↦ hc i ω 0 + ∑ m : Fin 2, hs m i ω 0)) ∧
      (∀ j, ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hc j ω t) P) ∧
      (∀ m j, ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hs m j ω t) P) ∧
      (∀ j, Integrable (fun ω ↦ hc j ω 0) P) ∧
      (∀ m j, Integrable (fun ω ↦ hs m j ω 0) P) ∧
      (1 + ∑ m ∈ alignedSpuriousSet y a 3, βs m * (2 * α m - 1) <
        ∑ m ∈ conflictingSpuriousSet y a 3, βs m * (2 * α m - 1)) ∧
      (∀ j, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball (0 : ℝ) 1,
        HasDerivAt (hc j ω)
          (-(4 : ℝ)⁻¹ * ∑ i : Fin 4,
            Kc j i * logisticLossDeriv (y i) (hc i ω t + ∑ m : Fin 2, hs m i ω t)) t) ∧
      (∀ m j, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball (0 : ℝ) 1,
        HasDerivAt (hs m j ω)
          (-(4 : ℝ)⁻¹ * ∑ i : Fin 4,
            Ks m j i * logisticLossDeriv (y i) (hc i ω t + ∑ m' : Fin 2, hs m' i ω t)) t) := by
  let μ : Measure ℝ := gaussianReal 0 1
  let P : Measure (ℝ × ℝ × ℝ) := μ.prod (μ.prod μ)
  let y : Fin 4 → ℝ := ![1, 1, -1, 1]
  let a : Fin 4 → Fin 2 → ℝ := fun i m ↦ if m = 0 then (![1, 1, -1, -1] i) else (![1, -1, -1, 1] i)
  let α : Fin 2 → ℝ := fun _ ↦ 3 / 4
  let βs : Fin 2 → ℝ := ![9, 1]
  let Kc : Fin 4 → Fin 4 → ℝ := fun j i ↦ 1 * y j * y i
  let Ks : Fin 2 → Fin 4 → Fin 4 → ℝ := fun m j i ↦ βs m * a j m * a i m
  have hy : IsBinarySign y := fun i ↦ by fin_cases i <;> simp [y]
  have ha0 : IsBinarySign (fun i ↦ a i 0) := fun i ↦ by fin_cases i <;> simp [a]
  have ha1 : IsBinarySign (fun i ↦ a i 1) := fun i ↦ by fin_cases i <;> simp [a]
  have hdata : IsMultiSpuriousDataset 4 2 y a α := by
    refine ⟨by norm_num, hy, fun m ↦ ?_⟩
    fin_cases m
    · dsimp only
      refine ⟨by norm_num, hy, ha0, ?_, by norm_num, by norm_num⟩
      rw [majorityFraction_def, majorityGroup_def]
      have hcard : (Finset.univ.filter fun i : Fin 4 ↦ y i = a i 0).card = 3 := by
        rw [Finset.card_filter, Fin.sum_univ_four]
        simp only [y, a, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three]
        norm_num
      change α 0 = ((Finset.univ.filter fun i : Fin 4 ↦ y i = a i 0).card : ℝ) / 4
      rw [hcard]; norm_num
    · dsimp only
      refine ⟨by norm_num, hy, ha1, ?_, by norm_num, by norm_num⟩
      rw [majorityFraction_def, majorityGroup_def]
      have hcard : (Finset.univ.filter fun i : Fin 4 ↦ y i = a i 1).card = 3 := by
        rw [Finset.card_filter, Fin.sum_univ_four]
        simp only [y, a, Fin.one_eq_zero_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three]
        norm_num
      change α 1 = ((Finset.univ.filter fun i : Fin 4 ↦ y i = a i 1).card : ℝ) / 4
      rw [hcard]; norm_num
  have hkern : IsMultiHomoSpikedKernel Kc Ks y a 1 βs := by
    refine ⟨by norm_num, fun m ↦ ?_, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
    fin_cases m <;> simp [βs]
  have hbias : 1 + ∑ m ∈ alignedSpuriousSet y a 3, βs m * (2 * α m - 1) <
      ∑ m ∈ conflictingSpuriousSet y a 3, βs m * (2 * α m - 1) := by
    have hal : alignedSpuriousSet y a 3 = {1} := by
      ext m; fin_cases m <;> simp [alignedSpuriousSet, y, a]; norm_num
    have hcf : conflictingSpuriousSet y a 3 = {0} := by
      ext m; fin_cases m <;> simp [conflictingSpuriousSet, y, a]; norm_num
    rw [hal, hcf]
    simp [α, βs]
    norm_num
  let u : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun i ↦
    WithLp.toLp 2 ![y i, 3 * a i 0, a i 1]
  let V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun w ↦
    -((4 : ℝ)⁻¹ • ∑ i : Fin 4, logisticLossDeriv (y i) ⟪w, u i⟫_ℝ • u i)
  have hu_norm_sq : ∀ i : Fin 4, ‖u i‖ ^ 2 = 11 := by
    intro i
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, u, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    have hyi := hy.sq_eq_one i
    have ha0i := ha0.sq_eq_one i
    have ha1i := ha1.sq_eq_one i
    calc y i ^ 2 + (3 * a i 0) ^ 2 + a i 1 ^ 2
        = 1 + 9 * a i 0 ^ 2 + 1 := by rw [hyi, ha1i]; ring
      _ = 11 := by rw [ha0i]; ring
  have hV_lip : LipschitzWith 3 V := by
    refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : V w₁ - V w₂ = -((4 : ℝ)⁻¹ • ∑ i : Fin 4,
        (logisticLossDeriv (y i) ⟪w₁, u i⟫_ℝ - logisticLossDeriv (y i) ⟪w₂, u i⟫_ℝ) • u i) := by
      simp only [V]
      rw [show -((4 : ℝ)⁻¹ • ∑ i : Fin 4, logisticLossDeriv (y i) ⟪w₁, u i⟫_ℝ • u i) -
            -((4 : ℝ)⁻¹ • ∑ i : Fin 4, logisticLossDeriv (y i) ⟪w₂, u i⟫_ℝ • u i) =
          -((4 : ℝ)⁻¹ • (∑ i : Fin 4, logisticLossDeriv (y i) ⟪w₁, u i⟫_ℝ • u i -
            ∑ i : Fin 4, logisticLossDeriv (y i) ⟪w₂, u i⟫_ℝ • u i)) by
        rw [smul_sub]; abel]
      simp only [← Finset.sum_sub_distrib, ← sub_smul]
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have hterm : ∀ i : Fin 4,
        ‖(logisticLossDeriv (y i) ⟪w₁, u i⟫_ℝ -
            logisticLossDeriv (y i) ⟪w₂, u i⟫_ℝ) • u i‖ ≤ (11 / 4 : ℝ) * ‖w₁ - w₂‖ := by
      intro i
      rw [norm_smul, Real.norm_eq_abs]
      have hsig := lipschitzWith_sigmoid_multi.dist_le_mul (-y i * ⟪w₁, u i⟫_ℝ)
        (-y i * ⟪w₂, u i⟫_ℝ)
      rw [Real.dist_eq, Real.dist_eq] at hsig
      have harg : |-y i * ⟪w₁, u i⟫_ℝ - (-y i * ⟪w₂, u i⟫_ℝ)| = |⟪w₁ - w₂, u i⟫_ℝ| := by
        have hlin : -y i * ⟪w₁, u i⟫_ℝ - (-y i * ⟪w₂, u i⟫_ℝ) = -y i * ⟪w₁ - w₂, u i⟫_ℝ := by
          rw [inner_sub_left]; ring
        rw [hlin, abs_mul, abs_neg, hy.abs_eq_one i, one_mul]
      rw [harg] at hsig
      have hld : |logisticLossDeriv (y i) ⟪w₁, u i⟫_ℝ - logisticLossDeriv (y i) ⟪w₂, u i⟫_ℝ| ≤
          (1 / 4 : ℝ) * ‖w₁ - w₂‖ * ‖u i‖ := by
        simp only [logisticLossDeriv_def, ← mul_sub, abs_mul, abs_neg, hy.abs_eq_one i, one_mul]
        have hcs : |⟪w₁ - w₂, u i⟫_ℝ| ≤ ‖w₁ - w₂‖ * ‖u i‖ := abs_real_inner_le_norm _ _
        have h4 : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
        rw [h4] at hsig
        linarith
      calc |logisticLossDeriv (y i) ⟪w₁, u i⟫_ℝ -
              logisticLossDeriv (y i) ⟪w₂, u i⟫_ℝ| * ‖u i‖
          ≤ ((1 / 4 : ℝ) * ‖w₁ - w₂‖ * ‖u i‖) * ‖u i‖ :=
            mul_le_mul_of_nonneg_right hld (norm_nonneg _)
        _ = (1 / 4 : ℝ) * ‖w₁ - w₂‖ * ‖u i‖ ^ 2 := by ring
        _ = (11 / 4 : ℝ) * ‖w₁ - w₂‖ := by rw [hu_norm_sq i]; ring
    calc (4 : ℝ)⁻¹ * ‖∑ i : Fin 4, _‖
        ≤ (4 : ℝ)⁻¹ * ∑ i : Fin 4, ‖_‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
      _ ≤ (4 : ℝ)⁻¹ * ∑ _i : Fin 4, ((11 / 4 : ℝ) * ‖w₁ - w₂‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by norm_num)
      _ = (11 / 4 : ℝ) * ‖w₁ - w₂‖ := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      _ ≤ ((3 : ℝ≥0) : ℝ) * ‖w₁ - w₂‖ := by
          norm_num; linarith [norm_nonneg (w₁ - w₂)]
  let initVec : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun ω ↦
    WithLp.toLp 2 ![ω.1, ω.2.1, ω.2.2]
  have hinit_cont : Continuous initVec :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      (continuous_pi fun k ↦ by
        fin_cases k
        · exact continuous_fst
        · exact continuous_fst.comp continuous_snd
        · exact continuous_snd.comp continuous_snd)
  let wTraj : ℝ × ℝ × ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun ω t ↦
    ODE.globalSolution V hV_lip (initVec ω) t
  let hc : Fin 4 → (ℝ × ℝ × ℝ) → ℝ → ℝ := fun j ω t ↦ wTraj ω t 0 * y j
  let hs : Fin 2 → Fin 4 → (ℝ × ℝ × ℝ) → ℝ → ℝ := fun m j ω t ↦
    if m = 0 then wTraj ω t 1 * (3 * a j 0) else wTraj ω t 2 * a j 1
  have hinner_eq : ∀ (w : EuclideanSpace ℝ (Fin 3)) (i : Fin 4),
      ⟪w, u i⟫_ℝ = w 0 * y i + (w 1 * (3 * a i 0) + w 2 * a i 1) := by
    intro w i
    simp only [PiLp.inner_apply, Fin.sum_univ_three, u, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, RCLike.inner_apply, conj_trivial]
    change y i * w 0 + 3 * a i 0 * w 1 + a i 1 * w 2 = _
    ring
  refine ⟨ℝ × ℝ × ℝ, inferInstance, P, inferInstance, hc, hs, Kc, Ks, y, a, α, βs, hdata,
    hkern, ?_, ?_, ?_, ?_, ?_, hbias, ?_, ?_⟩
  · intro i
    have hm0 : Measurable (fun ω : ℝ × ℝ × ℝ ↦ hc i ω 0 + ∑ m : Fin 2, hs m i ω 0) := by
      have heq : (fun ω : ℝ × ℝ × ℝ ↦ hc i ω 0 + ∑ m : Fin 2, hs m i ω 0) =
          fun ω ↦ ω.1 * y i + (ω.2.1 * (3 * a i 0) + ω.2.2 * a i 1) := by
        ext ω
        simp only [hc, hs, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, wTraj,
          ODE.globalSolution_zero, initVec]
        rfl
      rw [heq]; fun_prop
    refine ⟨hm0.aemeasurable, ?_⟩
    let flip2 : ℝ × ℝ → ℝ × ℝ := Prod.map Neg.neg Neg.neg
    let flip3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := Prod.map Neg.neg flip2
    have hμ_neg : μ.map Neg.neg = μ := by
      have hlaw : HasLaw (-id : ℝ → ℝ) (gaussianReal (-0) 1) μ :=
        ProbabilityTheory.gaussianReal_neg ⟨aemeasurable_id, Measure.map_id⟩
      rw [neg_zero] at hlaw
      exact hlaw.map_eq
    have hP2_flip : (μ.prod μ).map flip2 = μ.prod μ := by
      rw [← Measure.map_prod_map μ μ measurable_neg measurable_neg, hμ_neg]
    have hP_flip : P.map flip3 = P := by
      rw [← Measure.map_prod_map μ (μ.prod μ) measurable_neg
        (measurable_neg.prodMap measurable_neg), hμ_neg, hP2_flip]
    have hcomp : (fun ω : ℝ × ℝ × ℝ ↦ -(hc i ω 0 + ∑ m : Fin 2, hs m i ω 0)) =
        (fun ω : ℝ × ℝ × ℝ ↦ hc i ω 0 + ∑ m : Fin 2, hs m i ω 0) ∘ flip3 := by
      ext ω
      simp only [Function.comp_apply, hc, hs, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
        Fin.one_eq_zero_iff, wTraj, ODE.globalSolution_zero, initVec, flip3, flip2]
      change -(ω.1 * y i + (ω.2.1 * (3 * a i 0) + ω.2.2 * a i 1)) =
        (-ω.1) * y i + ((-ω.2.1) * (3 * a i 0) + (-ω.2.2) * a i 1)
      ring
    rw [hcomp, ← Measure.map_map hm0
      (measurable_neg.prodMap (measurable_neg.prodMap measurable_neg)), hP_flip]
  · intro j
    refine .of_forall fun t ↦ ?_
    have hw : Continuous fun ω : ℝ × ℝ × ℝ ↦ wTraj ω t :=
      (ODE.continuous_globalSolution V hV_lip).comp (continuous_const.prodMk hinit_cont)
    have hcont : Continuous fun ω : ℝ × ℝ × ℝ ↦ hc j ω t :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp hw).mul continuous_const
    exact hcont.aestronglyMeasurable
  · intro m j
    refine .of_forall fun t ↦ ?_
    have hw : Continuous fun ω : ℝ × ℝ × ℝ ↦ wTraj ω t :=
      (ODE.continuous_globalSolution V hV_lip).comp (continuous_const.prodMk hinit_cont)
    fin_cases m
    · change AEStronglyMeasurable (fun ω ↦ hs 0 j ω t) P
      rw [show (fun ω : ℝ × ℝ × ℝ ↦ hs 0 j ω t) = fun ω ↦ wTraj ω t 1 * (3 * a j 0) from
        funext fun ω ↦ by simp [hs]]
      exact (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp hw).mul
        continuous_const).aestronglyMeasurable
    · change AEStronglyMeasurable (fun ω ↦ hs 1 j ω t) P
      rw [show (fun ω : ℝ × ℝ × ℝ ↦ hs 1 j ω t) = fun ω ↦ wTraj ω t 2 * a j 1 from
        funext fun ω ↦ by simp [hs]]
      exact (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp hw).mul
        continuous_const).aestronglyMeasurable
  · intro j
    have hint1 : Integrable (fun ω : ℝ × ℝ × ℝ ↦ ω.1) P := by
      have hmap : P.map Prod.fst = μ := by simp [P, Measure.map_fst_prod]
      exact (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).mp
        (by rw [hmap]; exact integrable_id_gaussianReal_multi 1)
    have heq : (fun ω : ℝ × ℝ × ℝ ↦ hc j ω 0) = fun ω ↦ ω.1 * y j := by
      ext ω; simp only [hc, wTraj, ODE.globalSolution_zero, initVec]; rfl
    rw [heq]; exact hint1.mul_const (y j)
  · intro m j
    have hint2 : Integrable (fun ω : ℝ × ℝ × ℝ ↦ ω.2.1) P := by
      have hmap : P.map (Prod.fst ∘ Prod.snd) = μ := by
        rw [← Measure.map_map measurable_fst measurable_snd]
        simp [P, Measure.map_snd_prod, Measure.map_fst_prod]
      change Integrable (Prod.fst ∘ Prod.snd) P
      exact (integrable_map_measure aestronglyMeasurable_id
        (measurable_fst.comp measurable_snd).aemeasurable).mp
        (by rw [hmap]; exact integrable_id_gaussianReal_multi 1)
    have hint3 : Integrable (fun ω : ℝ × ℝ × ℝ ↦ ω.2.2) P := by
      have hmap : P.map (Prod.snd ∘ Prod.snd) = μ := by
        rw [← Measure.map_map measurable_snd measurable_snd]
        simp [P, Measure.map_snd_prod]
      change Integrable (Prod.snd ∘ Prod.snd) P
      exact (integrable_map_measure aestronglyMeasurable_id
        (measurable_snd.comp measurable_snd).aemeasurable).mp
        (by rw [hmap]; exact integrable_id_gaussianReal_multi 1)
    fin_cases m
    · change Integrable (fun ω : ℝ × ℝ × ℝ ↦ hs 0 j ω 0) P
      rw [show (fun ω : ℝ × ℝ × ℝ ↦ hs 0 j ω 0) = fun ω ↦ ω.2.1 * (3 * a j 0) from
        funext fun ω ↦ by simp [hs, wTraj, ODE.globalSolution_zero, initVec]]
      exact hint2.mul_const (3 * a j 0)
    · change Integrable (fun ω : ℝ × ℝ × ℝ ↦ hs 1 j ω 0) P
      rw [show (fun ω : ℝ × ℝ × ℝ ↦ hs 1 j ω 0) = fun ω ↦ ω.2.2 * a j 1 from
        funext fun ω ↦ by simp [hs, wTraj, ODE.globalSolution_zero, initVec]]
      exact hint3.mul_const (a j 1)
  · intro j
    refine .of_forall fun ω t _ ↦ ?_
    have hwt := ODE.hasDerivAt_globalSolution V hV_lip (initVec ω) t
    have hcoord := ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t hwt).mul_const
      (y j)
    refine hcoord.congr_deriv ?_
    simp only [PiLp.proj_apply, V, map_neg, map_smul, map_sum]
    change -((4 : ℝ)⁻¹ * ∑ i : Fin 4, logisticLossDeriv (y i) ⟪wTraj ω t, u i⟫_ℝ * (u i) 0) *
        y j = -(4 : ℝ)⁻¹ * ∑ i : Fin 4,
      Kc j i * logisticLossDeriv (y i) (hc i ω t + ∑ m : Fin 2, hs m i ω t)
    rw [neg_mul, mul_assoc, Finset.sum_mul, ← neg_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hinner_eq (wTraj ω t) i]
    have hsum_s : ∑ m : Fin 2, hs m i ω t = wTraj ω t 1 * (3 * a i 0) + wTraj ω t 2 * a i 1 := by
      simp [hs, Fin.sum_univ_two]
    rw [hsum_s]
    change logisticLossDeriv (y i) (wTraj ω t 0 * y i +
        (wTraj ω t 1 * (3 * a i 0) + wTraj ω t 2 * a i 1)) * y i * y j =
      1 * y j * y i * logisticLossDeriv (y i) (wTraj ω t 0 * y i +
        (wTraj ω t 1 * (3 * a i 0) + wTraj ω t 2 * a i 1))
    ring
  · intro m j
    refine .of_forall fun ω t _ ↦ ?_
    have hwt := ODE.hasDerivAt_globalSolution V hV_lip (initVec ω) t
    fin_cases m
    · dsimp only
      have hcoord := ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt t
        hwt).mul_const (3 * a j 0)
      refine hcoord.congr_deriv ?_
      simp only [PiLp.proj_apply, V, map_neg, map_smul, map_sum]
      change -((4 : ℝ)⁻¹ * ∑ i : Fin 4,
          logisticLossDeriv (y i) ⟪wTraj ω t, u i⟫_ℝ * (u i) 1) * (3 * a j 0) =
        -(4 : ℝ)⁻¹ * ∑ i : Fin 4,
          Ks 0 j i * logisticLossDeriv (y i) (hc i ω t + ∑ m' : Fin 2, hs m' i ω t)
      rw [neg_mul, mul_assoc, Finset.sum_mul, ← neg_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hinner_eq (wTraj ω t) i]
      have hsum_s : ∑ m' : Fin 2, hs m' i ω t =
          wTraj ω t 1 * (3 * a i 0) + wTraj ω t 2 * a i 1 := by
        simp [hs, Fin.sum_univ_two]
      rw [hsum_s]
      change logisticLossDeriv (y i) (wTraj ω t 0 * y i +
          (wTraj ω t 1 * (3 * a i 0) + wTraj ω t 2 * a i 1)) * (3 * a i 0) * (3 * a j 0) =
        βs 0 * a j 0 * a i 0 * logisticLossDeriv (y i) (wTraj ω t 0 * y i +
          (wTraj ω t 1 * (3 * a i 0) + wTraj ω t 2 * a i 1))
      have hβ0 : βs 0 = 9 := rfl
      rw [hβ0]
      ring
    · dsimp only
      have hcoord := ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt.comp_hasDerivAt t
        hwt).mul_const (a j 1)
      refine hcoord.congr_deriv ?_
      simp only [PiLp.proj_apply, V, map_neg, map_smul, map_sum]
      change -((4 : ℝ)⁻¹ * ∑ i : Fin 4,
          logisticLossDeriv (y i) ⟪wTraj ω t, u i⟫_ℝ * (u i) 2) * a j 1 =
        -(4 : ℝ)⁻¹ * ∑ i : Fin 4,
          Ks 1 j i * logisticLossDeriv (y i) (hc i ω t + ∑ m' : Fin 2, hs m' i ω t)
      rw [neg_mul, mul_assoc, Finset.sum_mul, ← neg_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hinner_eq (wTraj ω t) i]
      have hsum_s : ∑ m' : Fin 2, hs m' i ω t =
          wTraj ω t 1 * (3 * a i 0) + wTraj ω t 2 * a i 1 := by
        simp [hs, Fin.sum_univ_two]
      rw [hsum_s]
      change logisticLossDeriv (y i) (wTraj ω t 0 * y i +
          (wTraj ω t 1 * (3 * a i 0) + wTraj ω t 2 * a i 1)) * a i 1 * a j 1 =
        βs 1 * a j 1 * a i 1 * logisticLossDeriv (y i) (wTraj ω t 0 * y i +
          (wTraj ω t 1 * (3 * a i 0) + wTraj ω t 2 * a i 1))
      have hβ1 : βs 1 = 1 := rfl
      rw [hβ1]
      ring

end MultiNonVacuityWitness

end Papers.arxiv_2606_02830
