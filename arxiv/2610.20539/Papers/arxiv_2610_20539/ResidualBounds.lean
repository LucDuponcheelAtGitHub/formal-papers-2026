module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damilola Fasiku, Wentao Tang, "A
   Decomposition-Based Data-Driven Branch-and-Bound Approach for Black-Box Global Optimization",
   arXiv:2610.20539, https://arxiv.org/abs/2610.20539. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2610_20539.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Residual-Based Lower-Bounding Analysis for Formulation 2

Establishes the local $C^{1,1}(Z)$ Taylor quadratic bound, positive directional alignment under
spanning neighbor sets, the sampled gradient and global residual bounds, the deterministic
validity criterion for Formulation 2, and the sufficient fill-distance threshold $h_\omega$.

## Main declarations

* `Papers.arxiv_2610_20539.HasLipschitzGradOn`: local $C^{1,1}(Z)$ smoothness on a set `Z`,
  with bridges from `TauCeti.HasLipschitzGrad` and `SeparableQuadModel.eval`, plus
  `abs_sub_sub_inner_le_of_hasLipschitzGradOn` and `residual_hasLipschitzGradOn`.
* `Papers.arxiv_2610_20539.dirAlignment_pos_of_neighborSpanning`,
  `Papers.arxiv_2610_20539.one_le_dirAmplification`,
  `Papers.arxiv_2610_20539.one_le_maxDirAmplification`,
  `Papers.arxiv_2610_20539.dirAlignment_pos_of_geomAccepted`: positivity and bounds for
  directional alignment and geometric amplification under spanning neighbor sets.
* `Papers.arxiv_2610_20539.sample_gradient_bound`,
  `Papers.arxiv_2610_20539.sampled_residual_bound`: residual gradient bound at fitting points
  and global residual lower bound over bounded convex domains.
* `Papers.arxiv_2610_20539.deterministic_validity_cond_iff`,
  `Papers.arxiv_2610_20539.formulationTwo_deterministic_valid`: deterministic validity of the
  residual-corrected lower bound.
* `Papers.arxiv_2610_20539.hOmega`,
  `Papers.arxiv_2610_20539.sufficient_fill_distance_valid`: sufficient fill-distance threshold
  under the geometric acceptance condition.

## Source correspondence

* `main.tex` (`arXiv:2610.20539`):
  - Assumption 1, Eq. `(32)–(34)`: `HasLipschitzGradOn`, `residual_hasLipschitzGradOn`.
  - Eq. `(36)`: `dirAlignment_pos_of_neighborSpanning`,
    `one_le_dirAmplification`, `one_le_maxDirAmplification`,
    `dirAlignment_pos_of_geomAccepted`.
  - Lemma 1, Eq. `(38)–(39)`, Appendix B.1: `sample_gradient_bound`, `sampled_residual_bound`.
  - Proposition 1, Eq. `(40)–(42)`: `deterministic_validity_cond_iff`,
    `formulationTwo_deterministic_valid`.
  - Lemma 2, Eq. `(46)`, Appendix B.2:
    `hOmega`, `sufficient_fill_distance_valid`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2610_20539

/-! ### 1. Local `C^{1,1}` Smoothness and Taylor Quadratic Bound -/

section LocalSmoothness

section GeneralSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Local `L`-smoothness on `Z`: `0 ≤ L`, `f` has Fréchet derivative `innerSL ℝ (g z)` within
`Z` at every `z ∈ Z`, and `g` is `L`-Lipschitz on `Z`. -/
def HasLipschitzGradOn (L : ℝ) (f : E → ℝ) (g : E → E) (Z : Set E) : Prop :=
  0 ≤ L ∧ (∀ z ∈ Z, HasFDerivWithinAt f (innerSL ℝ (g z)) Z z) ∧
    ∀ z ∈ Z, ∀ y ∈ Z, ‖g z - g y‖ ≤ L * ‖z - y‖

/-- Definitional unfolding of `HasLipschitzGradOn`. -/
theorem hasLipschitzGradOn_def (L : ℝ) (f : E → ℝ) (g : E → E) (Z : Set E) :
    HasLipschitzGradOn L f g Z =
      (0 ≤ L ∧ (∀ z ∈ Z, HasFDerivWithinAt f (innerSL ℝ (g z)) Z z) ∧
        ∀ z ∈ Z, ∀ y ∈ Z, ‖g z - g y‖ ≤ L * ‖z - y‖) := by
  rfl

/-- Characterization of `HasLipschitzGradOn`. -/
@[simp]
theorem hasLipschitzGradOn_iff {L : ℝ} {f : E → ℝ} {g : E → E} {Z : Set E} :
    HasLipschitzGradOn L f g Z ↔
      0 ≤ L ∧ (∀ z ∈ Z, HasFDerivWithinAt f (innerSL ℝ (g z)) Z z) ∧
        ∀ z ∈ Z, ∀ y ∈ Z, ‖g z - g y‖ ≤ L * ‖z - y‖ :=
  Iff.rfl

/-- Characterization of `HasLipschitzGradOn` in terms of `HasGradientWithinAt` on a complete
inner product space. -/
theorem hasLipschitzGradOn_iff_hasGradientWithinAt [CompleteSpace E]
    {L : ℝ} {f : E → ℝ} {g : E → E} {Z : Set E} :
    HasLipschitzGradOn L f g Z ↔
      0 ≤ L ∧ (∀ z ∈ Z, HasGradientWithinAt f (g z) Z z) ∧
        ∀ z ∈ Z, ∀ y ∈ Z, ‖g z - g y‖ ≤ L * ‖z - y‖ :=
  Iff.rfl

/-- Nonnegativity of the local gradient Lipschitz constant. -/
theorem HasLipschitzGradOn.nonneg {L : ℝ} {f : E → ℝ} {g : E → E} {Z : Set E}
    (h : HasLipschitzGradOn L f g Z) : 0 ≤ L :=
  h.1

/-- Fréchet derivative within `Z` from `HasLipschitzGradOn`. -/
theorem HasLipschitzGradOn.hasFDerivWithinAt {L : ℝ} {f : E → ℝ} {g : E → E} {Z : Set E}
    (h : HasLipschitzGradOn L f g Z) {z : E} (hz : z ∈ Z) :
    HasFDerivWithinAt f (innerSL ℝ (g z)) Z z :=
  h.2.1 z hz

/-- Gradient within `Z` from `HasLipschitzGradOn` on a complete inner product space. -/
theorem HasLipschitzGradOn.hasGradientWithinAt [CompleteSpace E]
    {L : ℝ} {f : E → ℝ} {g : E → E} {Z : Set E}
    (h : HasLipschitzGradOn L f g Z) {z : E} (hz : z ∈ Z) :
    HasGradientWithinAt f (g z) Z z :=
  h.2.1 z hz

/-- Local Lipschitz condition for the gradient on `Z`. -/
theorem HasLipschitzGradOn.lipschitz {L : ℝ} {f : E → ℝ} {g : E → E} {Z : Set E}
    (h : HasLipschitzGradOn L f g Z) {z y : E} (hz : z ∈ Z) (hy : y ∈ Z) :
    ‖g z - g y‖ ≤ L * ‖z - y‖ :=
  h.2.2 z hz y hy

/-- Monotonicity of `HasLipschitzGradOn` in the Lipschitz constant. -/
theorem HasLipschitzGradOn.mono {L L' : ℝ} {f : E → ℝ} {g : E → E} {Z : Set E}
    (h : HasLipschitzGradOn L f g Z) (hLL' : L ≤ L') :
    HasLipschitzGradOn L' f g Z :=
  ⟨h.nonneg.trans hLL', h.2.1, fun _ hz _ hy ↦
    (h.lipschitz hz hy).trans (mul_le_mul_of_nonneg_right hLL' (norm_nonneg _))⟩

/-- Subtraction preserves `HasLipschitzGradOn` with summed Lipschitz constants. -/
theorem HasLipschitzGradOn.sub {L₁ L₂ : ℝ} {f₁ f₂ : E → ℝ} {g₁ g₂ : E → E} {Z : Set E}
    (h₁ : HasLipschitzGradOn L₁ f₁ g₁ Z) (h₂ : HasLipschitzGradOn L₂ f₂ g₂ Z) :
    HasLipschitzGradOn (L₁ + L₂) (fun z ↦ f₁ z - f₂ z) (fun z ↦ g₁ z - g₂ z) Z := by
  refine ⟨add_nonneg h₁.nonneg h₂.nonneg, fun z hz ↦ ?_, fun z hz y hy ↦ ?_⟩
  · have hd := (h₁.hasFDerivWithinAt hz).sub (h₂.hasFDerivWithinAt hz)
    convert hd using 1
    ext v
    simp
  · calc
      ‖(g₁ z - g₂ z) - (g₁ y - g₂ y)‖
        = ‖(g₁ z - g₁ y) - (g₂ z - g₂ y)‖ := by congr 1; abel
      _ ≤ ‖g₁ z - g₁ y‖ + ‖g₂ z - g₂ y‖ := norm_sub_le _ _
      _ ≤ L₁ * ‖z - y‖ + L₂ * ‖z - y‖ := add_le_add (h₁.lipschitz hz hy) (h₂.lipschitz hz hy)
      _ = (L₁ + L₂) * ‖z - y‖ := by ring

/-- Global `TauCeti.HasLipschitzGrad` implies `HasLipschitzGradOn` on any subset `Z`. -/
theorem hasLipschitzGradOn_of_tauCeti {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : _root_.TauCeti.HasLipschitzGrad L f g) (Z : Set E) :
    HasLipschitzGradOn L f g Z :=
  ⟨h.nonneg, fun z _ ↦ (h.hasFDerivAt z).hasFDerivWithinAt, fun z _ y _ ↦ h.lipschitz z y⟩

/-- Local `C^{1,1}` quadratic Taylor sandwich bound on a convex set `Z`. -/
theorem abs_sub_sub_inner_le_of_hasLipschitzGradOn {H : ℝ} {f : E → ℝ} {g : E → E} {Z : Set E}
    (hZ : Convex ℝ Z) (hf : HasLipschitzGradOn H f g Z)
    {x y : E} (hx : x ∈ Z) (hy : y ∈ Z) :
    |f y - f x - ⟪g x, y - x⟫| ≤ (H / 2) * ‖y - x‖ ^ 2 := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  let φ : ℝ → ℝ := fun t ↦ f (γ t)
  let φ' : ℝ → ℝ := fun t ↦ ⟪g (γ t), y - x⟫
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Z := fun t ht ↦ hZ.add_smul_sub_mem hx hy ht
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Icc (0 : ℝ) 1) t := by
    intro t ht
    have hf_within := hf.hasFDerivWithinAt (hγ_mem t ht)
    have hcomp := hf_within.comp_hasDerivWithinAt t (hγ_deriv t).hasDerivWithinAt
      (fun s hs ↦ hγ_mem s hs)
    simpa [φ, φ', Function.comp_def] using hcomp
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hφ_deriv t ht).continuousWithinAt
  have hφ_oo : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (φ' t) t :=
    fun t ht ↦ (hφ_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hφ'_cont : ContinuousOn φ' (Icc (0 : ℝ) 1) := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    let M : ℝ := H * ‖y - x‖ ^ 2 + 1
    have hM_pos : 0 < M := by
      have : 0 ≤ H * ‖y - x‖ ^ 2 := mul_nonneg hf.nonneg (sq_nonneg _)
      linarith
    refine ⟨ε / M, div_pos hε hM_pos, fun s hs hst ↦ ?_⟩
    rw [Real.dist_eq] at hst ⊢
    have hlip : |φ' s - φ' t| ≤ H * ‖y - x‖ ^ 2 * |s - t| := by
      calc
        |φ' s - φ' t| = |⟪g (γ s) - g (γ t), y - x⟫| := by
          simp [φ', inner_sub_left]
        _ ≤ ‖g (γ s) - g (γ t)‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
        _ ≤ (H * ‖γ s - γ t‖) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (hf.lipschitz (hγ_mem s hs) (hγ_mem t ht)) (norm_nonneg _)
        _ = (H * ‖(s - t) • (y - x)‖) * ‖y - x‖ := by
          have hsub : γ s - γ t = (s - t) • (y - x) := by
            simp only [γ, sub_smul]
            abel
          rw [hsub]
        _ = H * ‖y - x‖ ^ 2 * |s - t| := by
          rw [norm_smul, Real.norm_eq_abs]
          ring
    calc
      |φ' s - φ' t| ≤ H * ‖y - x‖ ^ 2 * |s - t| := hlip
      _ ≤ M * |s - t| := mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ 1 by norm_num])
        (abs_nonneg _)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hst hM_pos
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  have hφ'_int : IntervalIntegrable φ' volume 0 1 :=
    hφ'_cont.intervalIntegrable_of_Icc zero_le_one
  have hftc : ∫ t in (0 : ℝ)..1, φ' t = f y - f x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      hφ_cont hφ_oo hφ'_int
    simpa [φ, γ] using h
  have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ ⟪g x, y - x⟫) volume 0 1 :=
    intervalIntegrable_const
  have hdiff_eq : f y - f x - ⟪g x, y - x⟫ =
      ∫ t in (0 : ℝ)..1, ⟪g (γ t) - g x, y - x⟫ := by
    have hsub := intervalIntegral.integral_sub hφ'_int hconst_int
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hsub
    rw [hftc] at hsub
    refine hsub.symm.trans ?_
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [φ', inner_sub_left]
  have hnorm_le : |f y - f x - ⟪g x, y - x⟫| ≤
      ∫ t in (0 : ℝ)..1, |⟪g (γ t) - g x, y - x⟫| := by
    rw [hdiff_eq]
    have hle := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun t : ℝ ↦ ⟪g (γ t) - g x, y - x⟫) zero_le_one
    simpa only [Real.norm_eq_abs] using hle
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      |⟪g (γ t) - g x, y - x⟫| ≤ H * ‖y - x‖ ^ 2 * t := fun t ht ↦ by
    calc
      |⟪g (γ t) - g x, y - x⟫| ≤ ‖g (γ t) - g x‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
      _ ≤ (H * ‖γ t - x‖) * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (hf.lipschitz (hγ_mem t ht) hx) (norm_nonneg _)
      _ = (H * (t * ‖y - x‖)) * ‖y - x‖ := by
        have hsub : γ t - x = t • (y - x) := by simp [γ]
        rw [hsub, norm_smul, Real.norm_of_nonneg ht.1]
      _ = H * ‖y - x‖ ^ 2 * t := by ring
  have hintegrand_cont : ContinuousOn (fun t ↦ |⟪g (γ t) - g x, y - x⟫|) (Icc (0 : ℝ) 1) := by
    have hsub_cont : ContinuousOn (fun t ↦ φ' t - ⟪g x, y - x⟫) (Icc (0 : ℝ) 1) :=
      hφ'_cont.sub continuousOn_const
    refine Continuous.comp_continuousOn continuous_abs ?_
    refine hsub_cont.congr fun t _ ↦ ?_
    simp [φ', inner_sub_left]
  have hint1 : IntervalIntegrable (fun t ↦ |⟪g (γ t) - g x, y - x⟫|) volume 0 1 :=
    hintegrand_cont.intervalIntegrable_of_Icc zero_le_one
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ H * ‖y - x‖ ^ 2 * t) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hint_le : ∫ t in (0 : ℝ)..1, |⟪g (γ t) - g x, y - x⟫| ≤
      ∫ t in (0 : ℝ)..1, H * ‖y - x‖ ^ 2 * t :=
    intervalIntegral.integral_mono_on zero_le_one hint1 hint2 hpt
  have hrhs : ∫ t in (0 : ℝ)..1, H * ‖y - x‖ ^ 2 * t = (H / 2) * ‖y - x‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
    ring
  exact hnorm_le.trans (hint_le.trans_eq hrhs)

end GeneralSpace

section EuclideanModel

/-- Every separable convex quadratic model has Lipschitz gradient on any set `Z` with Lipschitz
constant `m.hessianOpNorm`. -/
theorem SeparableQuadModel.hasLipschitzGradOn_eval {σ : Type*} [Fintype σ]
    (m : SeparableQuadModel σ) (Z : Set (EuclideanSpace ℝ σ)) :
    HasLipschitzGradOn m.hessianOpNorm m.eval m.grad Z :=
  ⟨m.hessianOpNorm_nonneg, fun z _ ↦ (m.hasGradientAt_eval z).hasFDerivAt.hasFDerivWithinAt,
    fun z _ y _ ↦ m.norm_grad_sub_le z y⟩

/-- Local `C^{1,1}` smoothness of the residual `e = f - m` with constant
`H = L + ‖∇² m‖₂`. -/
theorem residual_hasLipschitzGradOn {σ : Type*} [Fintype σ]
    {L : ℝ} {f : EuclideanSpace ℝ σ → ℝ} {g : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ}
    {Z : Set (EuclideanSpace ℝ σ)} (hf : HasLipschitzGradOn L f g Z)
    (m : SeparableQuadModel σ) :
    HasLipschitzGradOn (L + m.hessianOpNorm) (residual f m.eval) (fun z ↦ g z - m.grad z) Z := by
  rw [residual_def]
  exact hf.sub (m.hasLipschitzGradOn_eval Z)

end EuclideanModel

end LocalSmoothness

/-! ### 2. Spanning Directions and Positive Directional Alignment -/

section Alignment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Nonnegativity of the directional amplification factor `κ_i = α_i⁻¹`. -/
theorem dirAmplification_nonneg (zi : E) (N_i : Finset E) :
    0 ≤ dirAmplification zi N_i := by
  rw [dirAmplification_def]
  exact inv_nonneg.mpr (dirAlignment_nonneg zi N_i)

/-- Nonnegativity of the maximum directional amplification factor `κ` when `Zfit` is nonempty. -/
theorem maxDirAmplification_nonneg {Zfit : Finset E} (hZ : Zfit.Nonempty)
    (neighbors : E → Finset E) :
    0 ≤ maxDirAmplification Zfit neighbors := by
  obtain ⟨zi, hzi⟩ := hZ
  exact (dirAmplification_nonneg zi (neighbors zi)).trans (dirAmplification_le_max hzi)

/-- If the selected neighbor directions span the finite-dimensional ambient space `E`, then
`dirAlignment zi N_i > 0`. -/
theorem dirAlignment_pos_of_neighborSpanning [FiniteDimensional ℝ E] [Nontrivial E]
    {zi : E} {N_i : Finset E} (hN : N_i.Nonempty) (hspan : NeighborSpanning zi N_i) :
    0 < dirAlignment zi N_i := by
  let φ : E → ℝ := fun v ↦ N_i.sup' hN fun zj ↦ |⟪v, neighborDir zi zj⟫|
  have hφ_cont : Continuous φ := by
    refine Continuous.finset_sup'_apply hN fun zj _ ↦ ?_
    exact continuous_abs.comp (continuous_id.inner continuous_const)
  have hcomp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere (0 : E) 1
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  let w0 : E := (‖w‖)⁻¹ • w
  have hw0_norm : ‖w0‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hsphere_ne : (Metric.sphere (0 : E) 1).Nonempty := ⟨w0, by simp [hw0_norm]⟩
  obtain ⟨v0, hv0_mem, hv0_min⟩ := hcomp.exists_isMinOn hsphere_ne hφ_cont.continuousOn
  have hα_eq : dirAlignment zi N_i = φ v0 := by
    rw [dirAlignment_def, dite_eq_left_of_eq_true (eq_true hN)]
    refine le_antisymm ?_ ?_
    · have hbdd : BddBelow (φ '' Metric.sphere (0 : E) 1) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨v, -, rfl⟩
        obtain ⟨zj, hzj⟩ := hN
        exact (abs_nonneg _).trans (Finset.le_sup' (fun zj ↦ |⟪v, neighborDir zi zj⟫|) hzj)
      exact csInf_le hbdd (Set.mem_image_of_mem φ hv0_mem)
    · refine le_csInf (hsphere_ne.image φ) ?_
      rintro _ ⟨v, hv, rfl⟩
      exact hv0_min hv
  rw [hα_eq]
  have hφ_nonneg : 0 ≤ φ v0 := by
    obtain ⟨zj, hzj⟩ := hN
    exact (abs_nonneg _).trans (Finset.le_sup' (fun zj ↦ |⟪v0, neighborDir zi zj⟫|) hzj)
  refine lt_of_le_of_ne hφ_nonneg fun hzero ↦ ?_
  have horth_mem : ∀ zj ∈ N_i, ⟪v0, neighborDir zi zj⟫ = 0 := by
    intro zj hzj
    have hle : |⟪v0, neighborDir zi zj⟫| ≤ 0 := by
      calc
        |⟪v0, neighborDir zi zj⟫| ≤ φ v0 :=
          Finset.le_sup' (fun zj ↦ |⟪v0, neighborDir zi zj⟫|) hzj
        _ = 0 := hzero.symm
    exact abs_nonpos_iff.mp hle
  have horth_span : ∀ u ∈ Submodule.span ℝ ((fun zj ↦ neighborDir zi zj) '' (N_i : Set E)),
      ⟪v0, u⟫ = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨zj, hzj, rfl⟩ := hx
      exact horth_mem zj hzj
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [real_inner_smul_right, hx, mul_zero]
  rw [neighborSpanning_def] at hspan
  have hv0_in : v0 ∈ Submodule.span ℝ ((fun zj ↦ neighborDir zi zj) '' (N_i : Set E)) := by
    rw [hspan]
    trivial
  have hv0_zero : v0 = 0 := inner_self_eq_zero.mp (horth_span v0 hv0_in)
  have hv0_norm : ‖v0‖ = 1 := by simpa using hv0_mem
  rw [hv0_zero, norm_zero] at hv0_norm
  exact zero_ne_one hv0_norm

/-- Under spanning neighbor directions, `1 ≤ dirAmplification zi N_i`. -/
theorem one_le_dirAmplification [FiniteDimensional ℝ E] [Nontrivial E]
    {zi : E} {N_i : Finset E} (hN : N_i.Nonempty) (hne : ∀ zj ∈ N_i, zj ≠ zi)
    (hspan : NeighborSpanning zi N_i) :
    1 ≤ dirAmplification zi N_i := by
  rw [dirAmplification_def]
  have hpos := dirAlignment_pos_of_neighborSpanning hN hspan
  have hle := dirAlignment_le_one zi N_i hne
  exact (one_le_inv₀ hpos).mpr hle

/-- Under nonempty `Zfit` and spanning neighbor directions, `1 ≤ maxDirAmplification`. -/
theorem one_le_maxDirAmplification [FiniteDimensional ℝ E] [Nontrivial E]
    {Zfit : Finset E} {neighbors : E → Finset E} (hZ : Zfit.Nonempty)
    (hN : ∀ zi ∈ Zfit, (neighbors zi).Nonempty)
    (hne : ∀ zi ∈ Zfit, ∀ zj ∈ neighbors zi, zj ≠ zi)
    (hspan : ∀ zi ∈ Zfit, NeighborSpanning zi (neighbors zi)) :
    1 ≤ maxDirAmplification Zfit neighbors := by
  obtain ⟨zi, hzi⟩ := hZ
  exact (one_le_dirAmplification (hN zi hzi) (hne zi hzi) (hspan zi hzi)).trans
    (dirAmplification_le_max hzi)

/-- Geometric acceptance implies positive directional alignment at every fitting point. -/
theorem dirAlignment_pos_of_geomAccepted [FiniteDimensional ℝ E] [Nontrivial E]
    {Γ₀ h : ℝ} {Zfit : Finset E} {neighbors : E → Finset E}
    (hG : GeomAccepted Γ₀ h Zfit neighbors) {zi : E} (hzi : zi ∈ Zfit) :
    0 < dirAlignment zi (neighbors zi) :=
  dirAlignment_pos_of_neighborSpanning (hG.hN_nonempty zi hzi) (hG.hspan zi hzi)

/-- Geometric acceptance bounds each local directional amplification factor by `Γ₀`. -/
theorem dirAmplification_le_of_geomAccepted
    {Γ₀ h : ℝ} {Zfit : Finset E} {neighbors : E → Finset E}
    (hG : GeomAccepted Γ₀ h Zfit neighbors) {zi : E} (hzi : zi ∈ Zfit) :
    dirAmplification zi (neighbors zi) ≤ Γ₀ :=
  (dirAmplification_le_max hzi).trans hG.hkappa

end Alignment

/-! ### 3. Sampled Gradient and Residual Bounds -/

section SampledBounds

private lemma exists_mem_finset_dist_eq_infDist {E : Type*} [PseudoMetricSpace E]
    {Zfit : Finset E} (hZ : Zfit.Nonempty) (z : E) :
    ∃ zi ∈ Zfit, dist z zi = Metric.infDist z (Zfit : Set E) := by
  obtain ⟨zi, hzi, hmin⟩ := Finset.exists_mem_eq_inf' hZ (fun w ↦ dist z w)
  refine ⟨zi, hzi, le_antisymm ?_ (Metric.infDist_le_dist_of_mem hzi)⟩
  rw [← hmin]
  exact (Metric.le_infDist hZ).mpr fun y hy ↦ Finset.inf'_le (fun w ↦ dist z w) hy

/-- Sampled gradient bound at every fitting point under local `C^{1,1}` smoothness and spanning
neighbor directions. -/
theorem sample_gradient_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : ℝ} {e : E → ℝ} {g_e : E → E} {Z : Set E}
    (hZ_conv : Convex ℝ Z) (he : HasLipschitzGradOn H e g_e Z)
    {Zfit : Finset E} {neighbors : E → Finset E}
    (hZfit_sub : (Zfit : Set E) ⊆ Z)
    (hN_ne : ∀ zi ∈ Zfit, (neighbors zi).Nonempty)
    (hN_mem : ∀ zi ∈ Zfit, ∀ zj ∈ neighbors zi, zj ∈ Z ∧ zj ≠ zi)
    (hspan : ∀ zi ∈ Zfit, NeighborSpanning zi (neighbors zi))
    {zi : E} (hzi : zi ∈ Zfit) :
    ‖g_e zi‖ ≤ maxDirAmplification Zfit neighbors *
      (rawResidualSlope e Zfit neighbors + (H / 2) * maxNeighborDist Zfit neighbors) := by
  have hrhs_nn : 0 ≤ rawResidualSlope e Zfit neighbors +
      (H / 2) * maxNeighborDist Zfit neighbors :=
    add_nonneg (rawResidualSlope_nonneg _ _ _)
      (mul_nonneg (div_nonneg he.nonneg zero_le_two) (maxNeighborDist_nonneg _ _))
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero : g_e zi = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    exact mul_nonneg (maxDirAmplification_nonneg ⟨zi, hzi⟩ neighbors) hrhs_nn
  · by_cases hg0 : g_e zi = 0
    · rw [hg0, norm_zero]
      exact mul_nonneg (maxDirAmplification_nonneg ⟨zi, hzi⟩ neighbors) hrhs_nn
    · have hnorm_pos : 0 < ‖g_e zi‖ := norm_pos_iff.mpr hg0
      let v : E := (‖g_e zi‖)⁻¹ • g_e zi
      have hv_norm : ‖v‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne']
      obtain ⟨zj, hzj, halign_le⟩ :=
        exists_neighbor_dirAlignment_le zi (hN_ne zi hzi) hv_norm
      have hzj_Z : zj ∈ Z := (hN_mem zi hzi zj hzj).1
      have hzj_ne : zj ≠ zi := (hN_mem zi hzi zj hzj).2
      have hdist_pos : 0 < ‖zj - zi‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzj_ne)
      have hzi_Z : zi ∈ Z := hZfit_sub hzi
      have htaylor := abs_sub_sub_inner_le_of_hasLipschitzGradOn hZ_conv he hzi_Z hzj_Z
      have hinner_sub : |⟪g_e zi, zj - zi⟫| ≤ |e zj - e zi| + (H / 2) * ‖zj - zi‖ ^ 2 := by
        have htri : |⟪g_e zi, zj - zi⟫| - |e zj - e zi| ≤
            |e zj - e zi - ⟪g_e zi, zj - zi⟫| := by
          rw [abs_sub_comm (e zj - e zi)]
          exact abs_sub_abs_le_abs_sub ⟪g_e zi, zj - zi⟫ (e zj - e zi)
        linarith
      have hdir_le : |⟪g_e zi, neighborDir zi zj⟫| ≤
          rawResidualSlope e Zfit neighbors + (H / 2) * maxNeighborDist Zfit neighbors := by
        rw [neighborDir_def, real_inner_smul_right, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr hdist_pos.le), inv_mul_eq_div]
        have hdiv : |⟪g_e zi, zj - zi⟫| / ‖zj - zi‖ ≤
            |e zi - e zj| / ‖zi - zj‖ + (H / 2) * ‖zj - zi‖ := by
          rw [div_le_iff₀ hdist_pos, add_mul, abs_sub_comm (e zi) (e zj),
            norm_sub_rev zi zj, div_mul_cancel₀ _ hdist_pos.ne']
          linarith
        refine hdiv.trans (add_le_add (div_norm_le_rawResidualSlope hzi hzj) ?_)
        exact mul_le_mul_of_nonneg_left (norm_sub_le_maxNeighborDist hzi hzj)
          (div_nonneg he.nonneg zero_le_two)
      have halign_mul : dirAlignment zi (neighbors zi) * ‖g_e zi‖ ≤
          |⟪g_e zi, neighborDir zi zj⟫| := by
        have hv_inner : |⟪v, neighborDir zi zj⟫| =
            (‖g_e zi‖)⁻¹ * |⟪g_e zi, neighborDir zi zj⟫| := by
          simp [v, real_inner_smul_left, abs_mul]
        rw [hv_inner] at halign_le
        calc
          dirAlignment zi (neighbors zi) * ‖g_e zi‖
            ≤ ((‖g_e zi‖)⁻¹ * |⟪g_e zi, neighborDir zi zj⟫|) * ‖g_e zi‖ :=
            mul_le_mul_of_nonneg_right halign_le hnorm_pos.le
          _ = |⟪g_e zi, neighborDir zi zj⟫| := by
            rw [mul_assoc, mul_comm |⟪g_e zi, neighborDir zi zj⟫|, ← mul_assoc,
              inv_mul_cancel₀ hnorm_pos.ne', one_mul]
      have hα_pos : 0 < dirAlignment zi (neighbors zi) :=
        dirAlignment_pos_of_neighborSpanning (hN_ne zi hzi) (hspan zi hzi)
      have hlocal_le : ‖g_e zi‖ ≤ dirAmplification zi (neighbors zi) *
          (rawResidualSlope e Zfit neighbors + (H / 2) * maxNeighborDist Zfit neighbors) := by
        rw [dirAmplification_def, inv_mul_eq_div, le_div_iff₀ hα_pos, mul_comm]
        exact halign_mul.trans hdir_le
      exact hlocal_le.trans
        (mul_le_mul_of_nonneg_right (dirAmplification_le_max hzi) hrhs_nn)

/-- Global lower bound on the residual `e(z) = f(z) - m(z)` over a bounded convex domain `Z`. -/
theorem sampled_residual_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : ℝ} {f mEval : E → ℝ} {g_e : E → E} {Z : Set E}
    (hZ_conv : Convex ℝ Z) (hZ_bdd : Bornology.IsBounded Z)
    (he : HasLipschitzGradOn H (residual f mEval) g_e Z)
    {Zfit : Finset E} {neighbors : E → Finset E}
    (hZfit_ne : Zfit.Nonempty) (hZfit_sub : (Zfit : Set E) ⊆ Z)
    (hm_under : UnderestimatesOn mEval f Zfit)
    (hN_ne : ∀ zi ∈ Zfit, (neighbors zi).Nonempty)
    (hN_mem : ∀ zi ∈ Zfit, ∀ zj ∈ neighbors zi, zj ∈ Z ∧ zj ≠ zi)
    (hspan : ∀ zi ∈ Zfit, NeighborSpanning zi (neighbors zi))
    {z : E} (hz : z ∈ Z) :
    residual f mEval z ≥
      -(maxDirAmplification Zfit neighbors *
          rawResidualSlope (residual f mEval) Zfit neighbors +
        (H / 2) * (maxDirAmplification Zfit neighbors * maxNeighborDist Zfit neighbors +
          Metric.fillDistance Zfit Z)) *
        Metric.fillDistance Zfit Z := by
  obtain ⟨zi, hzi, hdist⟩ := exists_mem_finset_dist_eq_infDist hZfit_ne z
  have hzi_Z : zi ∈ Z := hZfit_sub hzi
  have h_nn : 0 ≤ Metric.fillDistance (Zfit : Set E) Z :=
    Metric.fillDistance_nonneg (Zfit : Set E) Z
  have hnorm_le_h : ‖z - zi‖ ≤ Metric.fillDistance (Zfit : Set E) Z := by
    rw [← dist_eq_norm, hdist]
    exact Metric.le_fillDistance_of_mem hZ_bdd hz
  have htaylor := abs_sub_sub_inner_le_of_hasLipschitzGradOn hZ_conv he hzi_Z hz
  have hres_lb : residual f mEval z ≥
      residual f mEval zi + ⟪g_e zi, z - zi⟫ - (H / 2) * ‖z - zi‖ ^ 2 := by
    have h1 := (abs_le.mp htaylor).1
    linarith
  have hres_zi_nn : 0 ≤ residual f mEval zi := by
    rw [residual_apply, sub_nonneg]
    exact (underestimatesOn_iff mEval f Zfit).mp hm_under zi hzi
  have hinner_lb : -‖g_e zi‖ * ‖z - zi‖ ≤ ⟪g_e zi, z - zi⟫ := by
    have hcs : |⟪g_e zi, z - zi⟫| ≤ ‖g_e zi‖ * ‖z - zi‖ := abs_real_inner_le_norm _ _
    linarith [(abs_le.mp hcs).1]
  have hgrad := sample_gradient_bound hZ_conv he hZfit_sub hN_ne hN_mem hspan hzi
  have hgrad_mul : ‖g_e zi‖ * ‖z - zi‖ ≤
      maxDirAmplification Zfit neighbors *
        (rawResidualSlope (residual f mEval) Zfit neighbors +
          (H / 2) * maxNeighborDist Zfit neighbors) *
        Metric.fillDistance (Zfit : Set E) Z := by
    have hrhs_nn : 0 ≤ maxDirAmplification Zfit neighbors *
        (rawResidualSlope (residual f mEval) Zfit neighbors +
          (H / 2) * maxNeighborDist Zfit neighbors) :=
      mul_nonneg (maxDirAmplification_nonneg hZfit_ne neighbors)
        (add_nonneg (rawResidualSlope_nonneg _ _ _)
          (mul_nonneg (div_nonneg he.nonneg zero_le_two) (maxNeighborDist_nonneg _ _)))
    exact mul_le_mul hgrad hnorm_le_h (norm_nonneg _) hrhs_nn
  have hsq_le : (H / 2) * ‖z - zi‖ ^ 2 ≤
      (H / 2) * Metric.fillDistance (Zfit : Set E) Z ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg he.nonneg zero_le_two)
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le_h 2
  linarith

end SampledBounds

/-! ### 4. Deterministic Validity Criterion and Sufficient Fill Distance -/

section ValidityCriteria

/-- Equivalence between the two forms of the deterministic validity inequality for Formulation 2. -/
theorem deterministic_validity_cond_iff (ρ κ B_raw ω H d_N h : ℝ) :
    ρ * B_raw + ω ≥ κ * B_raw + (H / 2) * (κ * d_N + h) ↔
      (ρ - κ) * B_raw + ω ≥ (H / 2) * (κ * d_N + h) := by
  constructor <;> intro hcond <;> linarith

/-- Deterministic validity of the Formulation 2 residual-corrected lower bound. -/
theorem formulationTwo_deterministic_valid {σ : Type*} [Fintype σ]
    {H : ℝ} {f : EuclideanSpace ℝ σ → ℝ} {g_e : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ}
    {Z : Set (EuclideanSpace ℝ σ)}
    (hZ_conv : Convex ℝ Z) (hZ_bdd : Bornology.IsBounded Z)
    {m : SeparableQuadModel σ}
    (he : HasLipschitzGradOn H (residual f m.eval) g_e Z)
    {Zfit : Finset (EuclideanSpace ℝ σ)}
    {neighbors : EuclideanSpace ℝ σ → Finset (EuclideanSpace ℝ σ)}
    (hZfit_ne : Zfit.Nonempty) (hZfit_sub : (Zfit : Set (EuclideanSpace ℝ σ)) ⊆ Z)
    (hm_under : UnderestimatesOn m.eval f Zfit)
    (hN_ne : ∀ zi ∈ Zfit, (neighbors zi).Nonempty)
    (hN_mem : ∀ zi ∈ Zfit, ∀ zj ∈ neighbors zi, zj ∈ Z ∧ zj ≠ zi)
    (hspan : ∀ zi ∈ Zfit, NeighborSpanning zi (neighbors zi))
    {ρ ω : ℝ}
    (hcond : ρ * rawResidualSlope (residual f m.eval) Zfit neighbors + ω ≥
      maxDirAmplification Zfit neighbors *
          rawResidualSlope (residual f m.eval) Zfit neighbors +
        (H / 2) * (maxDirAmplification Zfit neighbors * maxNeighborDist Zfit neighbors +
          Metric.fillDistance Zfit Z)) :
    ∀ z ∈ Z, formulationTwoLB m
      (safetyFactor ρ (rawResidualSlope (residual f m.eval) Zfit neighbors) ω) Zfit Z z ≤ f z := by
  intro z hz
  have hres := sampled_residual_bound hZ_conv hZ_bdd he hZfit_ne hZfit_sub hm_under
    hN_ne hN_mem hspan hz
  have h_nn : 0 ≤ Metric.fillDistance (Zfit : Set (EuclideanSpace ℝ σ)) Z :=
    Metric.fillDistance_nonneg (Zfit : Set (EuclideanSpace ℝ σ)) Z
  have hmul : (maxDirAmplification Zfit neighbors *
      rawResidualSlope (residual f m.eval) Zfit neighbors +
      (H / 2) * (maxDirAmplification Zfit neighbors * maxNeighborDist Zfit neighbors +
        Metric.fillDistance (Zfit : Set (EuclideanSpace ℝ σ)) Z)) *
      Metric.fillDistance (Zfit : Set (EuclideanSpace ℝ σ)) Z ≤
      (ρ * rawResidualSlope (residual f m.eval) Zfit neighbors + ω) *
        Metric.fillDistance (Zfit : Set (EuclideanSpace ℝ σ)) Z :=
    mul_le_mul_of_nonneg_right hcond h_nn
  rw [residual_apply] at hres
  rw [formulationTwoLB_apply, safetyFactor_def]
  linarith

/-- Sufficient fill-distance threshold `h_ω = 2 * ω / (H * (Γ₀^2 + 1))`. -/
def hOmega (H Γ₀ ω : ℝ) : ℝ :=
  2 * ω / (H * (Γ₀ ^ 2 + 1))

/-- Definitional unfolding of `hOmega`. -/
theorem hOmega_def (H Γ₀ ω : ℝ) :
    hOmega H Γ₀ ω = 2 * ω / (H * (Γ₀ ^ 2 + 1)) := by
  rfl

/-- Positivity of `hOmega` for `0 < H` and `0 < ω`. -/
theorem hOmega_pos {H Γ₀ ω : ℝ} (hH : 0 < H) (hω : 0 < ω) : 0 < hOmega H Γ₀ ω := by
  rw [hOmega_def]
  positivity

/-- Sufficient fill-distance condition ensuring validity of Formulation 2 under the geometric
acceptance condition. -/
theorem sufficient_fill_distance_valid {σ : Type*} [Fintype σ]
    {L : ℝ} {f : EuclideanSpace ℝ σ → ℝ} {g : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ}
    {Z : Set (EuclideanSpace ℝ σ)}
    (hL_pos : 0 < L) (hZ_conv : Convex ℝ Z) (hZ_bdd : Bornology.IsBounded Z)
    (hf : HasLipschitzGradOn L f g Z)
    {m : SeparableQuadModel σ} {Zfit : Finset (EuclideanSpace ℝ σ)}
    {neighbors : EuclideanSpace ℝ σ → Finset (EuclideanSpace ℝ σ)}
    (hZfit_ne : Zfit.Nonempty) (hZfit_sub : (Zfit : Set (EuclideanSpace ℝ σ)) ⊆ Z)
    (hm_under : UnderestimatesOn m.eval f Zfit)
    (hN_mem : ∀ zi ∈ Zfit, ∀ zj ∈ neighbors zi, zj ∈ Z)
    {Γ₀ ρ ω : ℝ}
    (hG : GeomAccepted Γ₀ (Metric.fillDistance Zfit Z) Zfit neighbors)
    (hρ : Γ₀ ≤ ρ)
    (hh : Metric.fillDistance Zfit Z ≤ hOmega (L + m.hessianOpNorm) Γ₀ ω) :
    ∀ z ∈ Z, formulationTwoLB m
      (safetyFactor ρ (rawResidualSlope (residual f m.eval) Zfit neighbors) ω) Zfit Z z ≤ f z := by
  let H : ℝ := L + m.hessianOpNorm
  let h : ℝ := Metric.fillDistance (Zfit : Set (EuclideanSpace ℝ σ)) Z
  let B_raw : ℝ := rawResidualSlope (residual f m.eval) Zfit neighbors
  let κ : ℝ := maxDirAmplification Zfit neighbors
  let d_N : ℝ := maxNeighborDist Zfit neighbors
  have hH_pos : 0 < H := add_pos_of_pos_of_nonneg hL_pos m.hessianOpNorm_nonneg
  have hΓ_sq_pos : 0 < Γ₀ ^ 2 + 1 := by positivity
  have hden_pos : 0 < H * (Γ₀ ^ 2 + 1) := mul_pos hH_pos hΓ_sq_pos
  have hmargin : 0 ≤ (ρ - κ) * B_raw := by
    refine mul_nonneg (sub_nonneg.mpr (hG.hkappa.trans hρ)) (rawResidualSlope_nonneg _ _ _)
  have hgeom : (H / 2) * (κ * d_N + h) ≤ (H / 2) * ((Γ₀ ^ 2 + 1) * h) := by
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hH_pos.le zero_le_two)
    have hκ_nn : 0 ≤ κ := maxDirAmplification_nonneg hZfit_ne neighbors
    have hdN_nn : 0 ≤ d_N := maxNeighborDist_nonneg Zfit neighbors
    have hkd : κ * d_N ≤ Γ₀ * (Γ₀ * h) :=
      mul_le_mul hG.hkappa hG.hdN hdN_nn (zero_le_one.trans hG.hΓ₀)
    linarith
  have homega : (H / 2) * ((Γ₀ ^ 2 + 1) * h) ≤ ω := by
    rw [hOmega_def, le_div_iff₀ hden_pos] at hh
    linarith
  have hcond_eq : (ρ - κ) * B_raw + ω ≥ (H / 2) * (κ * d_N + h) := by linarith
  have hcond := (deterministic_validity_cond_iff ρ κ B_raw ω H d_N h).mpr hcond_eq
  exact formulationTwo_deterministic_valid hZ_conv hZ_bdd (residual_hasLipschitzGradOn hf m)
    hZfit_ne hZfit_sub hm_under hG.hN_nonempty
    (fun zi hzi zj hzj ↦ ⟨hN_mem zi hzi zj hzj, hG.hN_ne zi hzi zj hzj⟩)
    hG.hspan hcond

end ValidityCriteria

end Papers.arxiv_2610_20539

end
