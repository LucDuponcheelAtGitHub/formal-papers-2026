module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Saxton, Katarzyna Saxton, "Some
   remarks on structured Keyfitz-Kranzer systems", arXiv:2607.28860,
   https://arxiv.org/abs/2607.28860, DOI: https://doi.org/10.1007/s10659-026-10220-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.JumpCalculus
public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovConservation
public import PaperLib.Analysis.PDE.ConservationLaw
public import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.VectorMeasure.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Operations
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Papers.arxiv_2607_28860.ClassicalRiemann
public import Papers.arxiv_2607_28860.HypersphericalCoordinates
public import Papers.arxiv_2607_28860.LinearHyperbolic
public import Papers.arxiv_2607_28860.PolarDecomposition

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.VectorMeasure.Integral

/-!
# Delta-Shock Solutions and the $\phi = \phi(z)$ Theory

Formalization of the measure-valued delta-shock theory and the $\phi = \phi(z)$ case of
Ralph Saxton and Katarzyna Saxton, *Some remarks on structured Keyfitz-Kranzer systems*
(`arXiv:2607.28860`), under standard Lean axioms.

## Main declarations

- Measure-valued balance law & Reynolds transport: `deltaShockVecMeasure`, `deltaShockPairing`,
  `reynoldsTransport_deltaShock`, `hasDerivAt_deltaShock_balance_of_piecewise`,
  `hasDerivAt_deltaShockPairing_coord`, `generalAlphaMinus`, `generalAlphaPlus`,
  `riemann_deltaShock_deficit`.
- Two-scale cone Radon measures & weak-* limits: `coneLeft`, `coneRight`, `coneIntegral`,
  `coneIntegral_eq_cone`, `coneIntegral_hasDerivAt`, `coneIntegral_conserve`,
  `coneIntegral_inner`, `coneWidth`, `coneMassRatio_eq`, `coneOuterContribution_properties`,
  `coneRadonMeasure`, `innerConeRadonMeasure`, `coneTwoScaleVecMeasure`, `innerConeVecMeasure`,
  `tendsto_coneRadonMeasure_weakStar`, `tendsto_innerConeRadonMeasure_weakStar_time`,
  `tendsto_innerConeRadonMeasure_weakStar_eps`, `tendsto_coneTwoScaleVecMeasure_weakStar_time`,
  `tendsto_innerConeVecMeasure_weakStar_eps`.
- Polar $\delta$-shock ansatz & $\varrho = 0$ trichotomy: `kronDelta`, `deltaHatR`,
  `deltaHatTheta`, `deltaPolarAngle`, `deltaPolarDensity`, `deltaPolar_intsigma`,
  `deltaPolar_w_evolution`, `deltaRho_eq_zero_trichotomy`.
- $\phi = \phi(z)$ delta-shocks: `zDeltaShock_speed_and_sign`, `zDeltaShock_polar_formula`,
  `existsUnique_zSigma`, `zDeltaShock_representation_theorem`, `zDeltaShock_boundary_left_pos`,
  `zDeltaShock_boundary_right_neg`, `zDeltaShock_linearK_projection`,
  `zDeltaShock_ktilde_zero_cond`, `zDeltaShock_ktilde_corollary_repaired`,
  `erratum_ktilde_corollary_counterexample`.

## Formalization Notes

- For $\tilde{K}$ odd and strictly increasing on $[-1, 1]$, deducing $q_+ = -q_-$ and
  $\Theta_\sigma = \|\Theta_+ + \Theta_-\|^{-1}(\Theta_+ + \Theta_-)$ from
  $\tilde{K}(q_-)/q_- = \tilde{K}(q_+)/q_+$ requires injectivity of $q \mapsto \tilde{K}(q)/q$ on
  $(0, 1]$ (`zDeltaShock_ktilde_corollary_repaired`); counterexample
  $\tilde{K}(q) = 511 q + 20 q^3 - 64 q^5$ (`erratum_ktilde_corollary_counterexample`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_28860

/-! ### 1. Measure-Valued Balance Law & Reynolds Transport -/

section MeasureBalanceLaw

variable {n : ℕ}

private lemma continuousOn_swap {E : Type*} [TopologicalSpace E] {f : ℝ → ℝ → E} {s t : Set ℝ}
    (h : ContinuousOn (Function.uncurry f) (s ×ˢ t)) :
    ContinuousOn (Function.uncurry fun x τ ↦ f τ x) (t ×ˢ s) :=
  h.comp (continuousOn_snd.prodMk continuousOn_fst) fun _ hp ↦ ⟨hp.2, hp.1⟩

private lemma integrableOn_piecewiseCurveFun_Icc {E : Type*} [NormedAddCommGroup E]
    {X : ℝ → ℝ} {gL gR : ℝ → ℝ → E} {a b t : ℝ} (hX : X t ∈ Icc a b)
    (hgL : IntervalIntegrable (gL t) volume a (X t))
    (hgR : IntervalIntegrable (gR t) volume (X t) b) :
    IntegrableOn (piecewiseCurveFun X gL gR t) (Icc a b) volume := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc, ← Ioc_union_Ioc_eq_Ioc hX.1 hX.2]
  refine IntegrableOn.union ?_ ?_
  · have hae : ∀ᵐ x ∂volume, x ∈ Ioc a (X t) → piecewiseCurveFun X gL gR t x = gL t x :=
      (ae_iff.mpr (by simp [measure_singleton])).mono fun _ hx hm ↦
        piecewiseCurveFun_of_lt (hm.2.lt_of_ne hx)
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hX.1).mp hgL).congr_fun_ae
      ((ae_restrict_iff' measurableSet_Ioc).mpr (hae.mono fun _ h hx ↦ (h hx).symm))
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hX.2).mp hgR).congr_fun
      (fun _ hx ↦ (piecewiseCurveFun_of_le hx.1.le).symm) measurableSet_Ioc

/-- Vector-valued Radon measure on $[a, b]$ representing
$\hat{\mathbf{u}}(x, t)\,\mathrm{d}x + \mathbf{w}(t)\delta(x - X(t))$. -/
def deltaShockVecMeasure (uHat : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) (X : ℝ → ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin n)) (a b t : ℝ) :
    VectorMeasure ℝ (EuclideanSpace ℝ (Fin n)) :=
  (volume.restrict (Icc a b)).withDensityᵥ (uHat t) + VectorMeasure.dirac (X t) (w t)
theorem deltaShockVecMeasure_def (uHat : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) (X : ℝ → ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    deltaShockVecMeasure uHat X w a b = fun t ↦
      (volume.restrict (Icc a b)).withDensityᵥ (uHat t) + VectorMeasure.dirac (X t) (w t) := rfl
@[simp, grind =] theorem deltaShockVecMeasure_apply
    (uHat : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) (X : ℝ → ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin n)) (a b t : ℝ) :
    deltaShockVecMeasure uHat X w a b t =
      (volume.restrict (Icc a b)).withDensityᵥ (uHat t) + VectorMeasure.dirac (X t) (w t) := rfl
theorem deltaShockVecMeasure_eval_of_mem {uHat : ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {X : ℝ → ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin n)} {a b t : ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hsub : s ⊆ Icc a b) (hX : X t ∈ s)
    (hint : IntegrableOn (uHat t) (Icc a b) volume) :
    deltaShockVecMeasure uHat X w a b t s = (∫ x in s, uHat t x) + w t := by
  rw [deltaShockVecMeasure_apply, add_apply, MeasureTheory.withDensityᵥ_apply hint hs,
    Measure.restrict_restrict hs, inter_eq_left.mpr hsub, VectorMeasure.dirac_apply_of_mem hs hX]
theorem deltaShockVecMeasure_Icc_eq {uHat : ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {X : ℝ → ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin n)} {a b t : ℝ} (hX : X t ∈ Icc a b)
    (hint : IntegrableOn (uHat t) (Icc a b) volume) :
    deltaShockVecMeasure uHat X w a b t (Icc a b) = (∫ x in a..b, uHat t x) + w t := by
  rw [deltaShockVecMeasure_eval_of_mem measurableSet_Icc Subset.rfl hX hint,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (hX.1.trans hX.2)]

/-- Pairing of $\hat{\mathbf{u}}(\cdot, t)\,\mathrm{d}x + \mathbf{w}(t)\delta(x - X(t))$ against
$\psi \in C_c(\mathbb{R}, \mathbb{R})$ (`CompactlySupportedContinuousMap ℝ ℝ`). -/
def deltaShockPairing (uHat : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) (X : ℝ → ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) (ψ : CompactlySupportedContinuousMap ℝ ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  (∫ x, ψ x • uHat t x) + ∫ᵛ x, ψ x ∂•(VectorMeasure.dirac (X t) (w t))
theorem deltaShockPairing_def (uHat : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) (X : ℝ → ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    deltaShockPairing uHat X w t = fun ψ ↦
      (∫ x, ψ x • uHat t x) + ∫ᵛ x, ψ x ∂•(VectorMeasure.dirac (X t) (w t)) := rfl
@[simp, grind =] theorem deltaShockPairing_apply
    (uHat : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) (X : ℝ → ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) (ψ : CompactlySupportedContinuousMap ℝ ℝ) :
    deltaShockPairing uHat X w t ψ = (∫ x, ψ x • uHat t x) + ψ (X t) • w t := by
  simp [deltaShockPairing, VectorMeasure.integral_dirac]

/-- **Reynolds transport theorem for moving-curve Radon measures**: differentiates
$t \mapsto \int_{a(t)}^{b(t)} (\hat{\mathbf{u}}\,\mathrm{d}x + \mathbf{w}(t)\delta(x - X(t)))$
for piecewise $C^1$ $\hat{\mathbf{u}}$ across $x = X(t)$ with $a(t) \le X(t) \le b(t)$. -/
theorem reynoldsTransport_deltaShock
    {uL uLt uR uRt : ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {a b X : ℝ → ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin n)} {A B δ t₀ a' b' X' : ℝ} {w' : EuclideanSpace ℝ (Fin n)}
    (hδ : 0 < δ)
    (huL : ContinuousOn (Function.uncurry uL) (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc A B))
    (huLt : ContinuousOn (Function.uncurry uLt) (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc A B))
    (huR : ContinuousOn (Function.uncurry uR) (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc A B))
    (huRt : ContinuousOn (Function.uncurry uRt) (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc A B))
    (hduL : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ Icc A B, HasDerivAt (fun τ ↦ uL τ x) (uLt t x) t)
    (hduR : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ Icc A B, HasDerivAt (fun τ ↦ uR τ x) (uRt t x) t)
    (ha_mem : ∀ᶠ t in 𝓝 t₀, a t ∈ Icc A B) (hb_mem : ∀ᶠ t in 𝓝 t₀, b t ∈ Icc A B)
    (hX_mem : ∀ᶠ t in 𝓝 t₀, X t ∈ Icc A B)
    (haX : ∀ᶠ t in 𝓝 t₀, a t ≤ X t) (hXb : ∀ᶠ t in 𝓝 t₀, X t ≤ b t)
    (ha : HasDerivAt a a' t₀) (hb : HasDerivAt b b' t₀) (hX : HasDerivAt X X' t₀)
    (hw : HasDerivAt w w' t₀) :
    HasDerivAt
      (fun t ↦ deltaShockVecMeasure (piecewiseCurveFun X uL uR) X w (a t) (b t) t
        (Icc (a t) (b t)))
      (((∫ x in (a t₀)..(X t₀), uLt t₀ x) + (∫ x in (X t₀)..(b t₀), uRt t₀ x)) +
        (w' + X' • (uL t₀ (X t₀) - uR t₀ (X t₀))) +
        (b' • uR t₀ (b t₀) - a' • uL t₀ (a t₀))) t₀ := by
  have hswL := continuousOn_swap huL; have hswR := continuousOn_swap huR
  have hL := intervalIntegral.hasDerivAt_integral_smul_of_continuousOn hδ hswL
    (continuousOn_swap huLt) (fun x hx t ht ↦ hduL t ht x hx) ha_mem hX_mem ha hX
  have hR := intervalIntegral.hasDerivAt_integral_smul_of_continuousOn hδ hswR
    (continuousOn_swap huRt) (fun x hx t ht ↦ hduR t ht x hx) hX_mem hb_mem hX hb
  refine (((hL.fun_add hR).fun_add hw).congr_deriv
      (by rw [smul_sub]; abel)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (by linarith : t₀ - δ < t₀) (by linarith : t₀ < t₀ + δ),
    ha_mem, hb_mem, hX_mem, haX, hXb] with t ht haB hbB hXB haXt hXbt
  have hintL := ((intervalIntegral.continuousOn_slice_left hswL ht).mono
    (Icc_subset_Icc haB.1 hXB.2)).intervalIntegrable_of_Icc (μ := volume) haXt
  have hintR := ((intervalIntegral.continuousOn_slice_left hswR ht).mono
    (Icc_subset_Icc hXB.1 hbB.2)).intervalIntegrable_of_Icc (μ := volume) hXbt
  rw [deltaShockVecMeasure_Icc_eq ⟨haXt, hXbt⟩
      (integrableOn_piecewiseCurveFun_Icc ⟨haXt, hXbt⟩ hintL hintR),
    intervalIntegral_piecewiseCurveFun_eq ⟨haXt, hXbt⟩ hintL hintR]

/-- **Integral balance law and generalized Rankine–Hugoniot condition**:
if the left and right smooth pieces satisfy $\mathbf{u}_t + (\phi(\mathbf{u})\mathbf{u})_x = 0$
and $\mathbf{w}' = [\phi(\mathbf{u})\mathbf{u}] - X'[\mathbf{u}]$, then the moving-interval
balance law holds. -/
theorem hasDerivAt_deltaShock_balance_of_piecewise
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {uL uLt uR uRt : ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {a b X : ℝ → ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin n)} {A B δ t₀ a' b' X' : ℝ} {w' : EuclideanSpace ℝ (Fin n)}
    (hδ : 0 < δ)
    (huL : ContinuousOn (Function.uncurry uL) (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc A B))
    (huLt : ContinuousOn (Function.uncurry uLt) (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc A B))
    (huR : ContinuousOn (Function.uncurry uR) (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc A B))
    (huRt : ContinuousOn (Function.uncurry uRt) (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc A B))
    (hduL : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ Icc A B, HasDerivAt (fun τ ↦ uL τ x) (uLt t x) t)
    (hduR : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ Icc A B, HasDerivAt (fun τ ↦ uR τ x) (uRt t x) t)
    (ha_mem : ∀ᶠ t in 𝓝 t₀, a t ∈ Icc A B) (hb_mem : ∀ᶠ t in 𝓝 t₀, b t ∈ Icc A B)
    (hX_mem : ∀ᶠ t in 𝓝 t₀, X t ∈ Icc A B)
    (haX : ∀ᶠ t in 𝓝 t₀, a t ≤ X t) (hXb : ∀ᶠ t in 𝓝 t₀, X t ≤ b t)
    (ha : HasDerivAt a a' t₀) (hb : HasDerivAt b b' t₀) (hX : HasDerivAt X X' t₀)
    (hw : HasDerivAt w w' t₀)
    (hpdeL : ∀ x ∈ uIcc (a t₀) (X t₀), HasDerivAt (fun y ↦ kkFlux φ (uL t₀ y)) (-(uLt t₀ x)) x)
    (hpdeR : ∀ x ∈ uIcc (X t₀) (b t₀), HasDerivAt (fun y ↦ kkFlux φ (uR t₀ y)) (-(uRt t₀ x)) x)
    (hdshock : w' = (kkFlux φ (uL t₀ (X t₀)) - kkFlux φ (uR t₀ (X t₀))) -
      X' • (uL t₀ (X t₀) - uR t₀ (X t₀))) :
    HasDerivAt
      (fun t ↦ deltaShockVecMeasure (piecewiseCurveFun X uL uR) X w (a t) (b t) t
        (Icc (a t) (b t)))
      ((kkFlux φ (uL t₀ (a t₀)) - kkFlux φ (uR t₀ (b t₀))) +
        b' • uR t₀ (b t₀) - a' • uL t₀ (a t₀)) t₀ := by
  have hRT := reynoldsTransport_deltaShock hδ huL huLt huR huRt hduL hduR
    ha_mem hb_mem hX_mem haX hXb ha hb hX hw
  have hta : t₀ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have hftcL := intervalIntegral.integral_eq_sub_of_hasDerivAt hpdeL
    (((intervalIntegral.continuousOn_slice_left (continuousOn_swap huLt) hta).mono
      (Icc_subset_Icc ha_mem.self_of_nhds.1 hX_mem.self_of_nhds.2)).intervalIntegrable_of_Icc
        haX.self_of_nhds).neg
  have hftcR := intervalIntegral.integral_eq_sub_of_hasDerivAt hpdeR
    (((intervalIntegral.continuousOn_slice_left (continuousOn_swap huRt) hta).mono
      (Icc_subset_Icc hX_mem.self_of_nhds.1 hb_mem.self_of_nhds.2)).intervalIntegrable_of_Icc
        hXb.self_of_nhds).neg
  rw [intervalIntegral.integral_neg] at hftcL hftcR
  have hIntL : ∫ x in (a t₀)..(X t₀), uLt t₀ x =
      kkFlux φ (uL t₀ (a t₀)) - kkFlux φ (uL t₀ (X t₀)) := by simpa using congrArg Neg.neg hftcL
  have hIntR : ∫ x in (X t₀)..(b t₀), uRt t₀ x =
      kkFlux φ (uR t₀ (X t₀)) - kkFlux φ (uR t₀ (b t₀)) := by simpa using congrArg Neg.neg hftcR
  refine hRT.congr_deriv ?_; rw [hIntL, hIntR, hdshock]; abel

/-- Bridge to `JumpCalculus.hasDerivAt_piecewisePairing_add_dirac` for smooth compactly supported
test functions $\psi \in C_c(\mathbb{R}, \mathbb{R})$ supported in $[A, B]$. -/
theorem hasDerivAt_deltaShockPairing_coord
    {uL uLt uR uRt : ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {X : ℝ → ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin n)} {ψ : CompactlySupportedContinuousMap ℝ ℝ}
    {A B t₁ t₂ t₀ X' ψx0 : ℝ} {w' : EuclideanSpace ℝ (Fin n)} (i : Fin n)
    (ht₀ : t₀ ∈ Ioo t₁ t₂)
    (huL : ContinuousOn (Function.uncurry uL) (Icc t₁ t₂ ×ˢ Icc A B))
    (huLt : ContinuousOn (Function.uncurry uLt) (Icc t₁ t₂ ×ˢ Icc A B))
    (huR : ContinuousOn (Function.uncurry uR) (Icc t₁ t₂ ×ˢ Icc A B))
    (huRt : ContinuousOn (Function.uncurry uRt) (Icc t₁ t₂ ×ˢ Icc A B))
    (hduL : ∀ t ∈ Icc t₁ t₂, ∀ x ∈ Icc A B, HasDerivAt (fun τ ↦ uL τ x) (uLt t x) t)
    (hduR : ∀ t ∈ Icc t₁ t₂, ∀ x ∈ Icc A B, HasDerivAt (fun τ ↦ uR τ x) (uRt t x) t)
    (hψ_supp : ∀ x, x ∉ Icc A B → ψ x = 0)
    (hψx : HasDerivAt (fun x ↦ ψ x) ψx0 (X t₀))
    (hX_mem : ∀ᶠ t in 𝓝 t₀, X t ∈ Icc A B) (hX : HasDerivAt X X' t₀) (hw : HasDerivAt w w' t₀) :
    HasDerivAt
      (fun t ↦ deltaShockPairing (piecewiseCurveFun X uL uR) X w t ψ i)
      ((∫ x in A..(X t₀), uLt t₀ x i * ψ x) + (∫ x in (X t₀)..B, uRt t₀ x i * ψ x) +
        (-X' * jumpVal (uL t₀ (X t₀) i) (uR t₀ (X t₀) i)) * ψ (X t₀) +
        w' i * ψ (X t₀) + w t₀ i * X' * ψx0) t₀ := by
  let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcL := proj.continuous.comp_continuousOn huL
  have hcR := proj.continuous.comp_continuousOn huR
  have hd := hasDerivAt_piecewisePairing_add_dirac
    (gL := fun t x ↦ uL t x i) (gLt := fun t x ↦ uLt t x i)
    (gR := fun t x ↦ uR t x i) (gRt := fun t x ↦ uRt t x i)
    (φ := fun _ x ↦ ψ x) (φt := fun _ _ ↦ 0) (φx := fun _ _ ↦ ψx0)
    (w := fun t ↦ w t i) (w' := w' i)
    ht₀ hcL (proj.continuous.comp_continuousOn huLt) hcR (proj.continuous.comp_continuousOn huRt)
    (fun t ht x hx ↦ proj.hasFDerivAt.comp_hasDerivAt t (hduL t ht x hx))
    (fun t ht x hx ↦ proj.hasFDerivAt.comp_hasDerivAt t (hduR t ht x hx))
    (ψ.continuous.comp continuous_snd).continuousOn continuousOn_const
    (hψx.differentiableAt.comp (t₀, X t₀) differentiableAt_snd)
    (fun _ _ _ _ ↦ hasDerivAt_const _ _) hψx
    hX_mem hX (proj.hasFDerivAt.comp_hasDerivAt t₀ hw)
  have hd' : HasDerivAt
      (fun t ↦ (∫ x in A..(X t), uL t x i * ψ x) +
        (∫ x in (X t)..B, uR t x i * ψ x) + w t i * ψ (X t))
      ((∫ x in A..(X t₀), uLt t₀ x i * ψ x) + (∫ x in (X t₀)..B, uRt t₀ x i * ψ x) +
        (-X' * jumpVal (uL t₀ (X t₀) i) (uR t₀ (X t₀) i)) * ψ (X t₀) +
        w' i * ψ (X t₀) + w t₀ i * X' * ψx0) t₀ :=
    hd.congr_deriv (by simp only [mul_zero, add_zero, zero_add])
  refine hd'.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht₀.1 ht₀.2, hX_mem] with t ht hXt
  have hintL : IntervalIntegrable (fun x ↦ uL t x i * ψ x) volume A (X t) :=
    ((hcL.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hx ↦ ⟨ht, Icc_subset_Icc_right hXt.2 hx⟩)).mul
        ψ.continuous.continuousOn).intervalIntegrable_of_Icc hXt.1
  have hintR : IntervalIntegrable (fun x ↦ uR t x i * ψ x) volume (X t) B :=
    ((hcR.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hx ↦ ⟨ht, Icc_subset_Icc_left hXt.1 hx⟩)).mul
        ψ.continuous.continuousOn).intervalIntegrable_of_Icc hXt.2
  have hvec_int : Integrable (fun x ↦ ψ x • piecewiseCurveFun X uL uR t x) volume := by
    have hLv : IntervalIntegrable (fun x ↦ ψ x • uL t x) volume A (X t) :=
      (ψ.continuous.continuousOn.smul (huL.comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ hx ↦ ⟨ht, Icc_subset_Icc_right hXt.2 hx⟩))).intervalIntegrable_of_Icc hXt.1
    have hRv : IntervalIntegrable (fun x ↦ ψ x • uR t x) volume (X t) B :=
      (ψ.continuous.continuousOn.smul (huR.comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ hx ↦ ⟨ht, Icc_subset_Icc_left hXt.1 hx⟩))).intervalIntegrable_of_Icc hXt.2
    have hfun : (fun x ↦ ψ x • piecewiseCurveFun X uL uR t x) =
        (Icc A B).indicator
          (piecewiseCurveFun X (fun τ y ↦ ψ y • uL τ y) (fun τ y ↦ ψ y • uR τ y) t) := by
      ext x; by_cases hx : x ∈ Icc A B
      · rw [Set.indicator_of_mem hx]
        by_cases hlt : x < X t
        · simp [hlt]
        · simp [not_lt.mp hlt]
      · rw [Set.indicator_of_notMem hx, hψ_supp x hx, zero_smul]
    rw [hfun]
    exact (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_piecewiseCurveFun_Icc hXt hLv hRv)
  have heval : (∫ x, ψ x • piecewiseCurveFun X uL uR t x) i =
      ∫ x, piecewiseCurveFun X (fun τ y ↦ uL τ y i) (fun τ y ↦ uR τ y i) t x * ψ x := by
    change proj (∫ x, ψ x • piecewiseCurveFun X uL uR t x) = _
    rw [← proj.integral_comp_comm hvec_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x < X t
    · simp [proj, hx, mul_comm]
    · simp [proj, not_lt.mp hx, mul_comm]
  rw [deltaShockPairing_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, heval,
    integral_piecewiseCurveFun_mul_eq_of_support_subset hXt hψ_supp hintL hintR,
    mul_comm (ψ (X t))]

/-- Left deficit coefficient $\alpha_- = (\phi_- - s) r_-$. -/
def generalAlphaMinus (φMinus s rMinus : ℝ) : ℝ := (φMinus - s) * rMinus
theorem generalAlphaMinus_def (φMinus s : ℝ) :
    generalAlphaMinus φMinus s = fun rMinus ↦ (φMinus - s) * rMinus := rfl
@[simp, grind =] theorem generalAlphaMinus_apply (φMinus s rMinus : ℝ) :
    generalAlphaMinus φMinus s rMinus = (φMinus - s) * rMinus := rfl

/-- Right deficit coefficient $\alpha_+ = (s - \phi_+) r_+$. -/
def generalAlphaPlus (φPlus s rPlus : ℝ) : ℝ := (s - φPlus) * rPlus
theorem generalAlphaPlus_def (φPlus s : ℝ) :
    generalAlphaPlus φPlus s = fun rPlus ↦ (s - φPlus) * rPlus := rfl
@[simp, grind =] theorem generalAlphaPlus_apply (φPlus s rPlus : ℝ) :
    generalAlphaPlus φPlus s rPlus = (s - φPlus) * rPlus := rfl

/-- Generalized Rankine–Hugoniot deficit for constant polar Riemann states
$u_\pm = r_\pm \Theta_\pm$. -/
theorem riemann_deltaShock_deficit (φ : EuclideanSpace ℝ (Fin n) → ℝ) (s rMinus rPlus : ℝ)
    (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)) :
    let uMinus := rMinus • ΘMinus; let uPlus := rPlus • ΘPlus
    (kkFlux φ uMinus - kkFlux φ uPlus) - s • (uMinus - uPlus) =
      (s - φ uPlus) • uPlus + (φ uMinus - s) • uMinus ∧
    (s - φ uPlus) • uPlus + (φ uMinus - s) • uMinus =
      generalAlphaPlus (φ uPlus) s rPlus • ΘPlus +
        generalAlphaMinus (φ uMinus) s rMinus • ΘMinus ∧
    ((kkFlux φ uMinus - kkFlux φ uPlus) - s • (uMinus - uPlus) = 0 ↔
      SatisfiesRankineHugoniot (kkFlux φ) s uPlus uMinus) := by
  intro uMinus uPlus
  refine ⟨by ext i; simp [kkFlux_apply, uMinus, uPlus]; ring,
    by ext i; simp [uMinus, uPlus]; ring,
    by rw [satisfiesRankineHugoniot_iff, sub_eq_zero, eq_comm]⟩

end MeasureBalanceLaw

/-! ### 2. Two-Scale Cone Radon Measures & Weak-* Convergence -/

section TwoScaleConeMeasures

variable {n : ℕ}

/-- Left cone boundary $x_L(t) = s\tau - m_-(\tau - t)$. -/
def coneLeft (s τ mMinus t : ℝ) : ℝ := s * τ - mMinus * (τ - t)
theorem coneLeft_def (s τ mMinus : ℝ) :
    coneLeft s τ mMinus = fun t ↦ s * τ - mMinus * (τ - t) := rfl
@[simp, grind =] theorem coneLeft_apply (s τ mMinus t : ℝ) :
    coneLeft s τ mMinus t = s * τ - mMinus * (τ - t) := rfl

/-- Right cone boundary $x_R(t) = s\tau - m_+(\tau - t)$. -/
def coneRight (s τ mPlus t : ℝ) : ℝ := s * τ - mPlus * (τ - t)
theorem coneRight_def (s τ mPlus : ℝ) :
    coneRight s τ mPlus = fun t ↦ s * τ - mPlus * (τ - t) := rfl
@[simp, grind =] theorem coneRight_apply (s τ mPlus t : ℝ) :
    coneRight s τ mPlus t = s * τ - mPlus * (τ - t) := rfl
theorem coneLeft_inner_eq (s τ φMinus ε t : ℝ) :
    coneLeft s τ (s + ε * (φMinus - s)) t = s * t - ε * (φMinus - s) * (τ - t) := by
  simp only [coneLeft_apply]; ring
theorem coneRight_inner_eq (s τ φPlus ε t : ℝ) :
    coneRight s τ (s + ε * (φPlus - s)) t = s * t - ε * (φPlus - s) * (τ - t) := by
  simp only [coneRight_apply]; ring
theorem coneLeft_le_st {s τ mMinus t : ℝ} (hm : s ≤ mMinus) (ht : t ≤ τ) :
    coneLeft s τ mMinus t ≤ s * t := by simp only [coneLeft_apply]; nlinarith
theorem st_le_coneRight {s τ mPlus t : ℝ} (hm : mPlus ≤ s) (ht : t ≤ τ) :
    s * t ≤ coneRight s τ mPlus t := by simp only [coneRight_apply]; nlinarith
theorem coneLeft_le_coneRight {s τ mMinus mPlus t : ℝ} (hm : mPlus ≤ mMinus) (ht : t ≤ τ) :
    coneLeft s τ mMinus t ≤ coneRight s τ mPlus t := by
  simp only [coneLeft_apply, coneRight_apply]; nlinarith

/-- Cone integral $I(t)_{m_\pm} = \int_{x_L(t)}^{x_R(t)} \mathbf{u}\,\mathrm{d}x$ for the
piecewise constant Riemann delta-shock measure. -/
def coneIntegral (uMinus uPlus : EuclideanSpace ℝ (Fin n)) (φMinus φPlus s τ mMinus mPlus t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  deltaShockVecMeasure
    (piecewiseCurveFun (fun τ' ↦ s * τ') (fun _ _ ↦ uMinus) (fun _ _ ↦ uPlus)) (fun τ' ↦ s * τ')
    (fun τ' ↦ τ' • ((φMinus - s) • uMinus + (s - φPlus) • uPlus))
    (coneLeft s τ mMinus t) (coneRight s τ mPlus t) t
    (Icc (coneLeft s τ mMinus t) (coneRight s τ mPlus t))
theorem coneIntegral_def (uMinus uPlus : EuclideanSpace ℝ (Fin n))
    (φMinus φPlus s τ mMinus mPlus : ℝ) :
    coneIntegral uMinus uPlus φMinus φPlus s τ mMinus mPlus = fun t ↦
      deltaShockVecMeasure
        (piecewiseCurveFun (fun τ' ↦ s * τ') (fun _ _ ↦ uMinus) (fun _ _ ↦ uPlus))
        (fun τ' ↦ s * τ') (fun τ' ↦ τ' • ((φMinus - s) • uMinus + (s - φPlus) • uPlus))
        (coneLeft s τ mMinus t) (coneRight s τ mPlus t) t
        (Icc (coneLeft s τ mMinus t) (coneRight s τ mPlus t)) := rfl

/-- Explicit cone evaluation for $m_+ \le s \le m_-$ and $t \le \tau$. -/
theorem coneIntegral_eq_cone (uMinus uPlus : EuclideanSpace ℝ (Fin n))
    {φMinus φPlus s τ mMinus mPlus t : ℝ} (hmM : s ≤ mMinus) (hmP : mPlus ≤ s) (ht : t ≤ τ) :
    coneIntegral uMinus uPlus φMinus φPlus s τ mMinus mPlus t =
      (τ - t) • ((mMinus - φMinus) • uMinus + (φPlus - mPlus) • uPlus) +
        τ • ((φMinus - s) • uMinus + (s - φPlus) • uPlus) := by
  have hX : s * t ∈ Icc (coneLeft s τ mMinus t) (coneRight s τ mPlus t) :=
    ⟨coneLeft_le_st hmM ht, st_le_coneRight hmP ht⟩
  rw [coneIntegral_def]
  dsimp only
  rw [deltaShockVecMeasure_Icc_eq hX
      (integrableOn_piecewiseCurveFun_Icc hX intervalIntegrable_const intervalIntegrable_const),
    intervalIntegral_piecewiseCurveFun_eq hX intervalIntegrable_const intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [coneLeft_apply, coneRight_apply]; ext i; simp; ring

/-- Time derivative of `coneIntegral`. -/
theorem coneIntegral_hasDerivAt (uMinus uPlus : EuclideanSpace ℝ (Fin n))
    {φMinus φPlus s τ mMinus mPlus t : ℝ} (hmM : s ≤ mMinus) (hmP : mPlus ≤ s) (ht : t < τ) :
    HasDerivAt (coneIntegral uMinus uPlus φMinus φPlus s τ mMinus mPlus)
      ((φMinus - mMinus) • uMinus - (φPlus - mPlus) • uPlus) t := by
  have h1 : HasDerivAt (fun τ' : ℝ ↦ τ - τ') (-1) t := by
    simpa using (hasDerivAt_const t τ).fun_sub (hasDerivAt_id t)
  have hd := (h1.smul_const ((mMinus - φMinus) • uMinus + (φPlus - mPlus) • uPlus)).add_const
    (τ • ((φMinus - s) • uMinus + (s - φPlus) • uPlus))
  refine (hd.congr_deriv (by ext i; simp; ring)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_lt_nhds ht] with τ' hτ'
  exact coneIntegral_eq_cone uMinus uPlus hmM hmP hτ'.le

/-- Conservation along characteristics for $m_\pm = \phi_\pm$. -/
theorem coneIntegral_conserve (uMinus uPlus : EuclideanSpace ℝ (Fin n))
    {φMinus φPlus s τ t : ℝ} (hM : s ≤ φMinus) (hP : φPlus ≤ s) (ht : t ≤ τ) :
    coneIntegral uMinus uPlus φMinus φPlus s τ φMinus φPlus t =
      τ • ((φMinus - s) • uMinus + (s - φPlus) • uPlus) := by
  rw [coneIntegral_eq_cone uMinus uPlus hM hP ht]; simp

/-- Inner cone evaluation for $m_\pm = s + \varepsilon(\phi_\pm - s)$. -/
theorem coneIntegral_inner (uMinus uPlus : EuclideanSpace ℝ (Fin n))
    {φMinus φPlus s τ ε t : ℝ} (hε : 0 ≤ ε) (hM : s ≤ φMinus) (hP : φPlus ≤ s) (ht : t ≤ τ) :
    coneIntegral uMinus uPlus φMinus φPlus s τ
        (s + ε * (φMinus - s)) (s + ε * (φPlus - s)) t =
      (t + ε * (τ - t)) • ((φMinus - s) • uMinus + (s - φPlus) • uPlus) := by
  rw [coneIntegral_eq_cone uMinus uPlus (by nlinarith) (by nlinarith) ht]; ext i; simp; ring

/-- Width $A_{\phi_\pm}(t) = (\phi_- - \phi_+)(\tau - t)$ of $\Omega(t)$. -/
def coneWidth (φMinus φPlus τ t : ℝ) : ℝ := (φMinus - φPlus) * (τ - t)
theorem coneWidth_def (φMinus φPlus τ : ℝ) :
    coneWidth φMinus φPlus τ = fun t ↦ (φMinus - φPlus) * (τ - t) := rfl
@[simp, grind =] theorem coneWidth_apply (φMinus φPlus τ t : ℝ) :
    coneWidth φMinus φPlus τ t = (φMinus - φPlus) * (τ - t) := rfl
theorem coneRight_sub_coneLeft_eq (s τ φMinus φPlus t : ℝ) :
    coneRight s τ φPlus t - coneLeft s τ φMinus t = coneWidth φMinus φPlus τ t := by
  simp only [coneRight_apply, coneLeft_apply, coneWidth_apply]; ring
theorem coneRight_sub_coneLeft_inner_eq (s τ φMinus φPlus ε t : ℝ) :
    coneRight s τ (s + ε * (φPlus - s)) t - coneLeft s τ (s + ε * (φMinus - s)) t =
      ε * coneWidth φMinus φPlus τ t := by
  simp only [coneRight_apply, coneLeft_apply, coneWidth_apply]; ring

/-- Mass ratio $M_\varepsilon(t) = (t + \varepsilon(\tau - t)) / \tau$. -/
theorem coneMassRatio_eq (uMinus uPlus : EuclideanSpace ℝ (Fin n))
    {φMinus φPlus s τ ε t : ℝ} (hε : 0 ≤ ε) (hM : s ≤ φMinus) (hP : φPlus ≤ s)
    (ht0 : 0 ≤ t) (htτ : t ≤ τ) (hτ : 0 < τ)
    (hne : (φMinus - s) • uMinus + (s - φPlus) • uPlus ≠ 0) :
    ‖coneIntegral uMinus uPlus φMinus φPlus s τ
        (s + ε * (φMinus - s)) (s + ε * (φPlus - s)) t‖ /
      ‖coneIntegral uMinus uPlus φMinus φPlus s τ φMinus φPlus t‖ =
      (t + ε * (τ - t)) / τ := by
  rw [coneIntegral_inner uMinus uPlus hε hM hP htτ,
    coneIntegral_conserve uMinus uPlus hM hP htτ, norm_smul, norm_smul,
    Real.norm_of_nonneg (by nlinarith), Real.norm_of_nonneg hτ.le]
  exact mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hne)

/-- Outer contribution $J_\varepsilon(t) = I(t)_{\phi_\pm} - I(t)_{s+\varepsilon(\phi_\pm-s)}$. -/
theorem coneOuterContribution_properties (uMinus uPlus : EuclideanSpace ℝ (Fin n))
    {φMinus φPlus s τ ε : ℝ} (hε : 0 ≤ ε) (hM : s ≤ φMinus) (hP : φPlus ≤ s) :
    let d := (φMinus - s) • uMinus + (s - φPlus) • uPlus
    let J := fun t ↦ coneIntegral uMinus uPlus φMinus φPlus s τ φMinus φPlus t -
      coneIntegral uMinus uPlus φMinus φPlus s τ (s + ε * (φMinus - s)) (s + ε * (φPlus - s)) t
    (∀ t ≤ τ, J t = ((1 - ε) * (τ - t)) • d) ∧ (0 ≤ τ → J 0 = (1 - ε) • (τ • d)) ∧
    Tendsto J (𝓝[≤] τ) (𝓝 0) ∧
    (∀ t ≤ τ, J t + coneIntegral uMinus uPlus φMinus φPlus s τ
      (s + ε * (φMinus - s)) (s + ε * (φPlus - s)) t = τ • d) := by
  intro d J
  have hJ : ∀ t ≤ τ, J t = ((1 - ε) * (τ - t)) • d := fun t ht ↦ by
    dsimp only [J]
    rw [coneIntegral_conserve uMinus uPlus hM hP ht, coneIntegral_inner uMinus uPlus hε hM hP ht]
    ext i; simp [d]; ring
  refine ⟨hJ, fun hτ ↦ by rw [hJ 0 hτ, sub_zero, smul_smul], ?_, fun t ht ↦ by
    dsimp only [J]; rw [sub_add_cancel, coneIntegral_conserve uMinus uPlus hM hP ht]⟩
  have hc : Continuous (fun t : ℝ ↦ ((1 - ε) * (τ - t)) • d) := by fun_prop
  have hlim : Tendsto (fun t : ℝ ↦ ((1 - ε) * (τ - t)) • d) (𝓝[≤] τ) (𝓝 0) := by
    simpa using hc.continuousAt (x := τ) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Iic τ))
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hJ t ht).symm)

/-- Normalized uniform Radon measure $i_{\phi_\pm}(t)$. -/
def coneRadonMeasure (ϱ φMinus φPlus s τ t : ℝ) : Measure ℝ :=
  ENNReal.ofReal (ϱ * τ / coneWidth φMinus φPlus τ t) •
    volume.restrict (Icc (coneLeft s τ φMinus t) (coneRight s τ φPlus t))
theorem coneRadonMeasure_def (ϱ φMinus φPlus s τ : ℝ) :
    coneRadonMeasure ϱ φMinus φPlus s τ = fun t ↦
      ENNReal.ofReal (ϱ * τ / coneWidth φMinus φPlus τ t) •
        volume.restrict (Icc (coneLeft s τ φMinus t) (coneRight s τ φPlus t)) := rfl
@[simp, grind =] theorem coneRadonMeasure_apply (ϱ φMinus φPlus s τ t : ℝ) :
    coneRadonMeasure ϱ φMinus φPlus s τ t =
      ENNReal.ofReal (ϱ * τ / coneWidth φMinus φPlus τ t) •
        volume.restrict (Icc (coneLeft s τ φMinus t) (coneRight s τ φPlus t)) := rfl

/-- Inner normalized uniform Radon measure $i_{s+\varepsilon(\phi_\pm-s)}(t)$. -/
def innerConeRadonMeasure (ϱ φMinus φPlus s τ ε t : ℝ) : Measure ℝ :=
  ENNReal.ofReal (ϱ * (t + ε * (τ - t)) / (ε * coneWidth φMinus φPlus τ t)) •
    volume.restrict (Icc (coneLeft s τ (s + ε * (φMinus - s)) t)
      (coneRight s τ (s + ε * (φPlus - s)) t))
theorem innerConeRadonMeasure_def (ϱ φMinus φPlus s τ ε : ℝ) :
    innerConeRadonMeasure ϱ φMinus φPlus s τ ε = fun t ↦
      ENNReal.ofReal (ϱ * (t + ε * (τ - t)) / (ε * coneWidth φMinus φPlus τ t)) •
        volume.restrict (Icc (coneLeft s τ (s + ε * (φMinus - s)) t)
          (coneRight s τ (s + ε * (φPlus - s)) t)) := rfl
@[simp, grind =] theorem innerConeRadonMeasure_apply (ϱ φMinus φPlus s τ ε t : ℝ) :
    innerConeRadonMeasure ϱ φMinus φPlus s τ ε t =
      ENNReal.ofReal (ϱ * (t + ε * (τ - t)) / (ε * coneWidth φMinus φPlus τ t)) •
        volume.restrict (Icc (coneLeft s τ (s + ε * (φMinus - s)) t)
          (coneRight s τ (s + ε * (φPlus - s)) t)) := rfl

theorem isFiniteMeasure_smul_restrict_Icc (c a b : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal c • volume.restrict (Icc a b)) := by
  constructor; rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top
theorem isFiniteMeasure_coneRadonMeasure (ϱ φMinus φPlus s τ t : ℝ) :
    IsFiniteMeasure (coneRadonMeasure ϱ φMinus φPlus s τ t) :=
  isFiniteMeasure_smul_restrict_Icc _ _ _
theorem isFiniteMeasure_innerConeRadonMeasure (ϱ φMinus φPlus s τ ε t : ℝ) :
    IsFiniteMeasure (innerConeRadonMeasure ϱ φMinus φPlus s τ ε t) :=
  isFiniteMeasure_smul_restrict_Icc _ _ _

/-- Exact pairing $\langle i_{\phi_\pm}(t), \psi\rangle$. -/
theorem integral_coneRadonMeasure_eq {ϱ φMinus φPlus s τ t : ℝ}
    (hϱ : 0 ≤ ϱ) (hτ : 0 ≤ τ) (hφ : φPlus < φMinus) (ht : t < τ)
    (ψ : CompactlySupportedContinuousMap ℝ ℝ) :
    ∫ x, ψ x ∂(coneRadonMeasure ϱ φMinus φPlus s τ t) =
      (ϱ * τ / coneWidth φMinus φPlus τ t) *
        ∫ x in (coneLeft s τ φMinus t)..(coneRight s τ φPlus t), ψ x := by
  have hw : 0 < coneWidth φMinus φPlus τ t := mul_pos (sub_pos.mpr hφ) (sub_pos.mpr ht)
  rw [coneRadonMeasure_apply, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (coneLeft_le_coneRight hφ.le ht.le)]

/-- Exact pairing $\langle i_{s+\varepsilon(\phi_\pm-s)}(t), \psi\rangle$. -/
theorem integral_innerConeRadonMeasure_eq {ϱ φMinus φPlus s τ ε t : ℝ}
    (hϱ : 0 ≤ ϱ) (ht0 : 0 ≤ t) (ht : t < τ) (hε : 0 < ε) (hφ : φPlus < φMinus)
    (ψ : CompactlySupportedContinuousMap ℝ ℝ) :
    ∫ x, ψ x ∂(innerConeRadonMeasure ϱ φMinus φPlus s τ ε t) =
      (ϱ * (t + ε * (τ - t)) / (ε * coneWidth φMinus φPlus τ t)) *
        ∫ x in (coneLeft s τ (s + ε * (φMinus - s)) t)..
          (coneRight s τ (s + ε * (φPlus - s)) t), ψ x := by
  have hw : 0 < ε * coneWidth φMinus φPlus τ t :=
    mul_pos hε (mul_pos (sub_pos.mpr hφ) (sub_pos.mpr ht))
  have hnum : 0 ≤ ϱ * (t + ε * (τ - t)) :=
    mul_nonneg hϱ (add_nonneg ht0 (mul_nonneg hε.le (sub_nonneg.mpr ht.le)))
  rw [innerConeRadonMeasure_apply, integral_smul_measure, ENNReal.toReal_ofReal
    (div_nonneg hnum hw.le), smul_eq_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (coneLeft_le_coneRight (by nlinarith) ht.le)]

private lemma tendsto_avg_intervalIntegral_of_continuousAt {ι : Type*} {l : Filter ι}
    {a b : ι → ℝ} {x₀ : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hab : ∀ᶠ i in l, a i < b i) (ha : Tendsto a l (𝓝 x₀)) (hb : Tendsto b l (𝓝 x₀)) :
    Tendsto (fun i ↦ (b i - a i)⁻¹ * ∫ x in (a i)..(b i), f x) l (𝓝 (f x₀)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf.continuousAt ε hε
  filter_upwards [hab, ha.eventually (Metric.ball_mem_nhds x₀ hδ),
    hb.eventually (Metric.ball_mem_nhds x₀ hδ)] with i habi hai hbi
  have hsub : 0 < b i - a i := sub_pos.mpr habi
  have hconst : f x₀ = (b i - a i)⁻¹ * ∫ _ in (a i)..(b i), f x₀ := by
    rw [intervalIntegral.integral_const, smul_eq_mul, inv_mul_cancel_left₀ hsub.ne']
  rw [Real.dist_eq, hconst, ← mul_sub, ← intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    intervalIntegrable_const, abs_mul, abs_of_pos (inv_pos.mpr hsub), ← Real.norm_eq_abs]
  obtain ⟨xm, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr habi.le)
    (f := fun x ↦ |f x - f x₀|) (hf.sub continuous_const).abs.continuousOn
  have hxm_lt : |f xm - f x₀| < ε := by
    rw [Real.dist_eq, abs_lt] at hai hbi
    simpa [Real.dist_eq] using hball (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hxm.1],
      by linarith [hxm.2]⟩)
  have hle : ‖∫ x in (a i)..(b i), (f x - f x₀)‖ ≤ |f xm - f x₀| * (b i - a i) := by
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x ↦ f x - f x₀)
      (a := a i) (b := b i) (C := |f xm - f x₀|) fun x hx ↦ by
        rw [uIoc_of_le habi.le] at hx
        simpa only [Real.norm_eq_abs] using show |f x - f x₀| ≤ |f xm - f x₀| from
          hmax ⟨hx.1.le, hx.2⟩
    rwa [abs_of_pos hsub] at hbound
  exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hsub.le)).trans_lt
    (by rw [← mul_assoc, mul_comm (b i - a i)⁻¹, mul_assoc, inv_mul_cancel₀ hsub.ne', mul_one]
        exact hxm_lt)

private lemma tendsto_coneLeft_time (s τ m : ℝ) :
    Tendsto (coneLeft s τ m) (𝓝[<] τ) (𝓝 (s * τ)) := by
  have hc : Continuous (coneLeft s τ m) := by rw [coneLeft_def]; fun_prop
  simpa [coneLeft_apply] using
    (hc.continuousAt (x := τ)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio τ))
private lemma tendsto_coneRight_time (s τ m : ℝ) :
    Tendsto (coneRight s τ m) (𝓝[<] τ) (𝓝 (s * τ)) := by
  have hc : Continuous (coneRight s τ m) := by rw [coneRight_def]; fun_prop
  simpa [coneRight_apply] using
    (hc.continuousAt (x := τ)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio τ))

/-- **Weak-* convergence $i_{\phi_\pm}(t) \rightharpoonup \varrho\tau\delta_{s\tau}$ as
$t \to \tau^-$**. -/
theorem tendsto_coneRadonMeasure_weakStar {ϱ φMinus φPlus s τ : ℝ}
    (hϱ : 0 ≤ ϱ) (hτ : 0 ≤ τ) (hφ : φPlus < φMinus)
    (ψ : CompactlySupportedContinuousMap ℝ ℝ) :
    Tendsto (fun t ↦ ∫ x, ψ x ∂(coneRadonMeasure ϱ φMinus φPlus s τ t)) (𝓝[<] τ)
      (𝓝 (∫ x, ψ x ∂(ENNReal.ofReal (ϱ * τ) • Measure.dirac (s * τ)))) := by
  rw [integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg hϱ hτ),
    integral_dirac, smul_eq_mul]
  have havg := tendsto_avg_intervalIntegral_of_continuousAt (f := fun x ↦ ψ x) ψ.continuous
    (eventually_nhdsWithin_of_forall fun t ht ↦ by
      rw [← sub_pos, coneRight_sub_coneLeft_eq, coneWidth_apply]
      exact mul_pos (sub_pos.mpr hφ) (sub_pos.mpr ht))
    (tendsto_coneLeft_time s τ φMinus) (tendsto_coneRight_time s τ φPlus)
  refine (havg.const_mul (ϱ * τ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [integral_coneRadonMeasure_eq hϱ hτ hφ ht ψ,
    ← coneRight_sub_coneLeft_eq s τ φMinus φPlus t, div_eq_mul_inv]; ring

/-- **Weak-* convergence $i_{s+\varepsilon(\phi_\pm-s)}(t) \rightharpoonup \varrho\tau
\delta_{s\tau}$ as $t \to \tau^-$**. -/
theorem tendsto_innerConeRadonMeasure_weakStar_time {ϱ φMinus φPlus s τ ε : ℝ}
    (hϱ : 0 ≤ ϱ) (hτ : 0 < τ) (hε : 0 < ε) (hφ : φPlus < φMinus)
    (ψ : CompactlySupportedContinuousMap ℝ ℝ) :
    Tendsto (fun t ↦ ∫ x, ψ x ∂(innerConeRadonMeasure ϱ φMinus φPlus s τ ε t)) (𝓝[<] τ)
      (𝓝 (∫ x, ψ x ∂(ENNReal.ofReal (ϱ * τ) • Measure.dirac (s * τ)))) := by
  rw [integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg hϱ hτ.le),
    integral_dirac, smul_eq_mul]
  have havg := tendsto_avg_intervalIntegral_of_continuousAt (f := fun x ↦ ψ x) ψ.continuous
    (eventually_nhdsWithin_of_forall fun t ht ↦ by
      rw [← sub_pos, coneRight_sub_coneLeft_inner_eq, coneWidth_apply]
      exact mul_pos hε (mul_pos (sub_pos.mpr hφ) (sub_pos.mpr ht)))
    (tendsto_coneLeft_time s τ (s + ε * (φMinus - s)))
    (tendsto_coneRight_time s τ (s + ε * (φPlus - s)))
  have hcoeff : Tendsto (fun t ↦ ϱ * (t + ε * (τ - t))) (𝓝[<] τ) (𝓝 (ϱ * τ)) := by
    have hc : Continuous (fun t ↦ ϱ * (t + ε * (τ - t))) := by fun_prop
    simpa using hc.continuousAt (x := τ) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio τ))
  refine (hcoeff.mul havg).congr' ?_
  have hpos : ∀ᶠ t in 𝓝[<] τ, 0 ≤ t :=
    ((eventually_gt_nhds hτ).filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ h.le
  filter_upwards [self_mem_nhdsWithin, hpos] with t ht ht0
  rw [integral_innerConeRadonMeasure_eq hϱ ht0 ht hε hφ ψ,
    ← coneRight_sub_coneLeft_inner_eq s τ φMinus φPlus ε t, div_eq_mul_inv]; ring

/-- **Weak-* convergence $i_{s+\varepsilon(\phi_\pm-s)}(t) \rightharpoonup \varrho t
\delta_{st}$ as $\varepsilon \to 0^+$**. -/
theorem tendsto_innerConeRadonMeasure_weakStar_eps {ϱ φMinus φPlus s τ t : ℝ}
    (hϱ : 0 ≤ ϱ) (ht0 : 0 ≤ t) (ht : t < τ) (hφ : φPlus < φMinus)
    (ψ : CompactlySupportedContinuousMap ℝ ℝ) :
    Tendsto (fun ε ↦ ∫ x, ψ x ∂(innerConeRadonMeasure ϱ φMinus φPlus s τ ε t)) (𝓝[>] 0)
      (𝓝 (∫ x, ψ x ∂(ENNReal.ofReal (ϱ * t) • Measure.dirac (s * t)))) := by
  rw [integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg hϱ ht0),
    integral_dirac, smul_eq_mul]
  have havg : Tendsto
      (fun ε ↦ (coneRight s τ (s + ε * (φPlus - s)) t -
          coneLeft s τ (s + ε * (φMinus - s)) t)⁻¹ *
        ∫ x in (coneLeft s τ (s + ε * (φMinus - s)) t)..
          (coneRight s τ (s + ε * (φPlus - s)) t), ψ x) (𝓝[>] 0) (𝓝 (ψ (s * t))) := by
    refine tendsto_avg_intervalIntegral_of_continuousAt ψ.continuous
      (eventually_nhdsWithin_of_forall fun ε hε ↦ by
        rw [← sub_pos, coneRight_sub_coneLeft_inner_eq, coneWidth_apply]
        exact mul_pos hε (mul_pos (sub_pos.mpr hφ) (sub_pos.mpr ht))) ?_ ?_
    · have hc : Continuous (fun ε ↦ coneLeft s τ (s + ε * (φMinus - s)) t) := by
        simp only [coneLeft_inner_eq]; fun_prop
      have h := hc.continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [show coneLeft s τ (s + 0 * (φMinus - s)) t = s * t by
        rw [coneLeft_inner_eq]; ring] at h
    · have hc : Continuous (fun ε ↦ coneRight s τ (s + ε * (φPlus - s)) t) := by
        simp only [coneRight_inner_eq]; fun_prop
      have h := hc.continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [show coneRight s τ (s + 0 * (φPlus - s)) t = s * t by
        rw [coneRight_inner_eq]; ring] at h
  have hcoeff : Tendsto (fun ε ↦ ϱ * (t + ε * (τ - t))) (𝓝[>] 0) (𝓝 (ϱ * t)) := by
    have hc : Continuous (fun ε ↦ ϱ * (t + ε * (τ - t))) := by fun_prop
    simpa using hc.continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine (hcoeff.mul havg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [integral_innerConeRadonMeasure_eq hϱ ht0 ht hε hφ ψ,
    ← coneRight_sub_coneLeft_inner_eq s τ φMinus φPlus ε t, div_eq_mul_inv]; ring

/-- Two-scale vector-valued Radon measure. -/
def coneTwoScaleVecMeasure (d : EuclideanSpace ℝ (Fin n)) (φMinus φPlus s τ ε t : ℝ) :
    VectorMeasure ℝ (EuclideanSpace ℝ (Fin n)) :=
  let _ := isFiniteMeasure_coneRadonMeasure 1 φMinus φPlus s τ t
  let _ := isFiniteMeasure_innerConeRadonMeasure 1 φMinus φPlus s τ ε t
  VectorMeasure.mapRangeL (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) d)
    (((coneRadonMeasure 1 φMinus φPlus s τ t).toSignedMeasure -
        (innerConeRadonMeasure 1 φMinus φPlus s τ ε t).toSignedMeasure) +
      (innerConeRadonMeasure 1 φMinus φPlus s τ ε t).toSignedMeasure)
theorem coneTwoScaleVecMeasure_def (d : EuclideanSpace ℝ (Fin n)) (φMinus φPlus s τ ε : ℝ) :
    coneTwoScaleVecMeasure d φMinus φPlus s τ ε = fun t ↦
      let _ := isFiniteMeasure_coneRadonMeasure 1 φMinus φPlus s τ t
      let _ := isFiniteMeasure_innerConeRadonMeasure 1 φMinus φPlus s τ ε t
      VectorMeasure.mapRangeL (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) d)
        (((coneRadonMeasure 1 φMinus φPlus s τ t).toSignedMeasure -
            (innerConeRadonMeasure 1 φMinus φPlus s τ ε t).toSignedMeasure) +
          (innerConeRadonMeasure 1 φMinus φPlus s τ ε t).toSignedMeasure) := rfl

/-- Inner-scale vector-valued Radon measure. -/
def innerConeVecMeasure (d : EuclideanSpace ℝ (Fin n)) (φMinus φPlus s τ ε t : ℝ) :
    VectorMeasure ℝ (EuclideanSpace ℝ (Fin n)) :=
  let _ := isFiniteMeasure_innerConeRadonMeasure 1 φMinus φPlus s τ ε t
  VectorMeasure.mapRangeL (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) d)
    (innerConeRadonMeasure 1 φMinus φPlus s τ ε t).toSignedMeasure
theorem innerConeVecMeasure_def (d : EuclideanSpace ℝ (Fin n)) (φMinus φPlus s τ ε : ℝ) :
    innerConeVecMeasure d φMinus φPlus s τ ε = fun t ↦
      let _ := isFiniteMeasure_innerConeRadonMeasure 1 φMinus φPlus s τ ε t
      VectorMeasure.mapRangeL (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) d)
        (innerConeRadonMeasure 1 φMinus φPlus s τ ε t).toSignedMeasure := rfl
private lemma integral_mapRangeL_smulRight_toSignedMeasure
    (μ : Measure ℝ) [IsFiniteMeasure μ] (d : EuclideanSpace ℝ (Fin n))
    (ψ : CompactlySupportedContinuousMap ℝ ℝ) :
    ∫ᵛ x, ψ x ∂•(VectorMeasure.mapRangeL
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) d) μ.toSignedMeasure) =
      (∫ x, ψ x ∂μ) • d := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) d
  have hint : μ.toSignedMeasure.Integrable (fun x ↦ ψ x) := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
  have hnat := VectorMeasure.map_integral_comp_eq_integral_mapRangeL μ.toSignedMeasure hint
    (ContinuousLinearMap.id ℝ ℝ) L L (B := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
    (B' := ContinuousLinearMap.lsmul ℝ ℝ) (fun x y ↦ by simp [L, smul_smul, mul_comm])
  rw [← hnat, VectorMeasure.integral_toSignedMeasure]; simp [L]

/-- **Two-scale vector-measure weak-* convergence as $t \to \tau^-$**. -/
theorem tendsto_coneTwoScaleVecMeasure_weakStar_time (d : EuclideanSpace ℝ (Fin n))
    {φMinus φPlus s τ ε : ℝ} (hτ : 0 ≤ τ) (hφ : φPlus < φMinus)
    (ψ : CompactlySupportedContinuousMap ℝ ℝ) :
    Tendsto (fun t ↦ ∫ᵛ x, ψ x ∂•(coneTwoScaleVecMeasure d φMinus φPlus s τ ε t)) (𝓝[<] τ)
      (𝓝 (∫ᵛ x, ψ x ∂•(VectorMeasure.dirac (s * τ) (τ • d)))) := by
  have heq : ∀ t, ∫ᵛ x, ψ x ∂•(coneTwoScaleVecMeasure d φMinus φPlus s τ ε t) =
      (∫ x, ψ x ∂(coneRadonMeasure 1 φMinus φPlus s τ t)) • d := fun t ↦ by
    have _ := isFiniteMeasure_coneRadonMeasure 1 φMinus φPlus s τ t
    have _ := isFiniteMeasure_innerConeRadonMeasure 1 φMinus φPlus s τ ε t
    have hsimp : coneTwoScaleVecMeasure d φMinus φPlus s τ ε t =
        VectorMeasure.mapRangeL (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) d)
          (coneRadonMeasure 1 φMinus φPlus s τ t).toSignedMeasure := by
      dsimp only [coneTwoScaleVecMeasure]; rw [sub_add_cancel]
    rw [hsimp]; exact integral_mapRangeL_smulRight_toSignedMeasure _ d ψ
  simp_rw [heq, VectorMeasure.integral_dirac, ContinuousLinearMap.lsmul_apply]
  have hlim := tendsto_coneRadonMeasure_weakStar (ϱ := 1) (s := s) zero_le_one hτ hφ ψ
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by linarith), integral_dirac,
    smul_eq_mul, one_mul] at hlim
  simpa [smul_smul, mul_comm] using hlim.smul_const d

/-- **Inner-scale vector-measure weak-* convergence as $\varepsilon \to 0^+$**. -/
theorem tendsto_innerConeVecMeasure_weakStar_eps (d : EuclideanSpace ℝ (Fin n))
    {φMinus φPlus s τ t : ℝ} (ht0 : 0 ≤ t) (ht : t < τ) (hφ : φPlus < φMinus)
    (ψ : CompactlySupportedContinuousMap ℝ ℝ) :
    Tendsto (fun ε ↦ ∫ᵛ x, ψ x ∂•(innerConeVecMeasure d φMinus φPlus s τ ε t))
      (𝓝[>] 0) (𝓝 (∫ᵛ x, ψ x ∂•(VectorMeasure.dirac (s * t) (t • d)))) := by
  have heq : ∀ ε, ∫ᵛ x, ψ x ∂•(innerConeVecMeasure d φMinus φPlus s τ ε t) =
      (∫ x, ψ x ∂(innerConeRadonMeasure 1 φMinus φPlus s τ ε t)) • d := fun ε ↦ by
    have _ := isFiniteMeasure_innerConeRadonMeasure 1 φMinus φPlus s τ ε t
    exact integral_mapRangeL_smulRight_toSignedMeasure _ d ψ
  simp_rw [heq, VectorMeasure.integral_dirac, ContinuousLinearMap.lsmul_apply]
  have hlim := tendsto_innerConeRadonMeasure_weakStar_eps (ϱ := 1) (s := s)
    zero_le_one ht0 ht hφ ψ
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by linarith), integral_dirac,
    smul_eq_mul, one_mul] at hlim
  simpa [smul_smul, mul_comm] using hlim.smul_const d

end TwoScaleConeMeasures

/-! ### 3. Polar $\delta$-Shock Ansatz & $\varrho = 0$ Classification -/

section PolarDeltaAnsatz

variable {n : ℕ}

/-- Pointwise Kronecker indicator $\breve{\delta}(x) = 1$ if $x = 0$ else $0$. -/
def kronDelta (x : ℝ) : ℝ := if x = 0 then 1 else 0
theorem kronDelta_def : kronDelta = fun x ↦ if x = 0 then 1 else 0 := rfl
@[simp, grind =] theorem kronDelta_zero : kronDelta 0 = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h
@[simp, grind =] theorem kronDelta_of_ne {x : ℝ} (hx : x ≠ 0) : kronDelta x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hx
theorem kronDelta_ae_zero : kronDelta =ᵐ[volume] (0 : ℝ → ℝ) := by
  change ∀ᵐ x ∂volume, kronDelta x = 0; rw [ae_iff]
  exact measure_mono_null (fun x hx ↦ by by_contra hne; exact hx (kronDelta_of_ne hne))
    (measure_singleton 0)

/-- Piecewise constant radial trace $\hat{r}(x, t) = r_- - [r] H(x - X(t))$. -/
def deltaHatR (X : ℝ → ℝ) (rMinus rPlus t x : ℝ) : ℝ :=
  piecewiseCurveFun X (fun _ _ ↦ rMinus) (fun _ _ ↦ rPlus) t x
theorem deltaHatR_def (X : ℝ → ℝ) (rMinus rPlus : ℝ) :
    deltaHatR X rMinus rPlus = piecewiseCurveFun X (fun _ _ ↦ rMinus) (fun _ _ ↦ rPlus) := rfl
@[simp, grind =] theorem deltaHatR_apply (X : ℝ → ℝ) (rMinus rPlus t x : ℝ) :
    deltaHatR X rMinus rPlus t x = if x < X t then rMinus else rPlus := rfl
theorem deltaHatR_eq_heavisideStep (X : ℝ → ℝ) (rMinus rPlus t x : ℝ) :
    deltaHatR X rMinus rPlus t x = rMinus - (rMinus - rPlus) * heavisideStep (x - X t) := by
  rw [deltaHatR_def, piecewiseCurveFun_eq_heavisideStep]; simp only [smul_eq_mul]; ring

/-- Piecewise constant angular trace $\hat{\Theta}(x, t)$. -/
def deltaHatTheta (X : ℝ → ℝ) (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)) (t x : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  piecewiseCurveFun X (fun _ _ ↦ ΘMinus) (fun _ _ ↦ ΘPlus) t x
theorem deltaHatTheta_def (X : ℝ → ℝ) (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)) :
    deltaHatTheta X ΘMinus ΘPlus = piecewiseCurveFun X (fun _ _ ↦ ΘMinus) (fun _ _ ↦ ΘPlus) := rfl
@[simp, grind =] theorem deltaHatTheta_apply (X : ℝ → ℝ)
    (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)) (t x : ℝ) :
    deltaHatTheta X ΘMinus ΘPlus t x = if x < X t then ΘMinus else ΘPlus := rfl
theorem deltaHatTheta_eq_heavisideStep (X : ℝ → ℝ) (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n))
    (t x : ℝ) :
    deltaHatTheta X ΘMinus ΘPlus t x = ΘMinus - heavisideStep (x - X t) • (ΘMinus - ΘPlus) := by
  rw [deltaHatTheta_def, piecewiseCurveFun_eq_heavisideStep]; module

/-- Pointwise angular factor $(1 - \breve{\delta}_\sigma)\hat{\Theta} +
\breve{\delta}_\sigma\Theta_\sigma$. -/
def deltaPolarAngle (X : ℝ → ℝ) (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n))
    (Θσ : ℝ → EuclideanSpace ℝ (Fin n)) (t x : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (1 - kronDelta (x - X t)) • deltaHatTheta X ΘMinus ΘPlus t x + kronDelta (x - X t) • Θσ t
theorem deltaPolarAngle_def (X : ℝ → ℝ) (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n))
    (Θσ : ℝ → EuclideanSpace ℝ (Fin n)) :
    deltaPolarAngle X ΘMinus ΘPlus Θσ = fun t x ↦
      (1 - kronDelta (x - X t)) • deltaHatTheta X ΘMinus ΘPlus t x +
        kronDelta (x - X t) • Θσ t := rfl
@[simp, grind =] theorem deltaPolarAngle_apply (X : ℝ → ℝ)
    (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)) (Θσ : ℝ → EuclideanSpace ℝ (Fin n)) (t x : ℝ) :
    deltaPolarAngle X ΘMinus ΘPlus Θσ t x =
      (1 - kronDelta (x - X t)) • deltaHatTheta X ΘMinus ΘPlus t x +
        kronDelta (x - X t) • Θσ t := rfl
theorem deltaPolarAngle_at_curve (X : ℝ → ℝ) (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n))
    (Θσ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    deltaPolarAngle X ΘMinus ΘPlus Θσ t (X t) = Θσ t := by simp [deltaPolarAngle_apply]
theorem deltaPolarAngle_of_lt {X : ℝ → ℝ} {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)}
    {Θσ : ℝ → EuclideanSpace ℝ (Fin n)} {t x : ℝ} (hx : x < X t) :
    deltaPolarAngle X ΘMinus ΘPlus Θσ t x = ΘMinus := by
  simp [deltaPolarAngle_apply, kronDelta_of_ne (sub_ne_zero.mpr hx.ne), hx]
theorem deltaPolarAngle_of_gt {X : ℝ → ℝ} {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)}
    {Θσ : ℝ → EuclideanSpace ℝ (Fin n)} {t x : ℝ} (hx : X t < x) :
    deltaPolarAngle X ΘMinus ΘPlus Θσ t x = ΘPlus := by
  simp [deltaPolarAngle_apply, kronDelta_of_ne (sub_ne_zero.mpr hx.ne'), not_lt.mpr hx.le]

/-- Regular density $\hat{r}((1 - \breve{\delta}_\sigma)\hat{\Theta} +
\breve{\delta}_\sigma\Theta_\sigma)$ of the polar $\delta$-shock ansatz. -/
def deltaPolarDensity (X : ℝ → ℝ) (rMinus rPlus : ℝ) (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n))
    (Θσ : ℝ → EuclideanSpace ℝ (Fin n)) (t x : ℝ) : EuclideanSpace ℝ (Fin n) :=
  deltaHatR X rMinus rPlus t x • deltaPolarAngle X ΘMinus ΘPlus Θσ t x
theorem deltaPolarDensity_def (X : ℝ → ℝ) (rMinus rPlus : ℝ)
    (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)) (Θσ : ℝ → EuclideanSpace ℝ (Fin n)) :
    deltaPolarDensity X rMinus rPlus ΘMinus ΘPlus Θσ = fun t x ↦
      deltaHatR X rMinus rPlus t x • deltaPolarAngle X ΘMinus ΘPlus Θσ t x := rfl
@[simp, grind =] theorem deltaPolarDensity_apply (X : ℝ → ℝ) (rMinus rPlus : ℝ)
    (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)) (Θσ : ℝ → EuclideanSpace ℝ (Fin n)) (t x : ℝ) :
    deltaPolarDensity X rMinus rPlus ΘMinus ΘPlus Θσ t x =
      deltaHatR X rMinus rPlus t x • deltaPolarAngle X ΘMinus ΘPlus Θσ t x := rfl
theorem deltaPolarDensity_ae_eq (X : ℝ → ℝ) (rMinus rPlus : ℝ)
    (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)) (Θσ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    deltaPolarDensity X rMinus rPlus ΘMinus ΘPlus Θσ t =ᵐ[volume]
      piecewiseCurveFun X (fun _ _ ↦ rMinus • ΘMinus) (fun _ _ ↦ rPlus • ΘPlus) t := by
  filter_upwards [ae_iff.mpr (by simp [measure_singleton] : volume {x : ℝ | ¬x ≠ X t} = 0)]
    with x hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [deltaPolarDensity_apply, deltaHatR_apply, deltaPolarAngle_of_lt hlt,
      piecewiseCurveFun_of_lt hlt, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
  · rw [deltaPolarDensity_apply, deltaHatR_apply, deltaPolarAngle_of_gt hgt,
      piecewiseCurveFun_of_le hgt.le, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le)]

/-- **Polar $\delta$-shock singular mass and shrinking-interval limit**. -/
theorem deltaPolar_intsigma (X : ℝ → ℝ) (rMinus rPlus : ℝ)
    (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)) (w : ℝ → ℝ)
    (Θσ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (∫ x, kronDelta (x - X t) ∂Measure.dirac (X t) = 1) ∧
    (∫ x, (w t * kronDelta (x - X t)) • deltaPolarAngle X ΘMinus ΘPlus Θσ t x
        ∂Measure.dirac (X t) = w t • Θσ t) ∧
    Tendsto
      (fun η : ℝ ↦ deltaShockVecMeasure
        (deltaPolarDensity X rMinus rPlus ΘMinus ΘPlus Θσ) X (fun τ ↦ w τ • Θσ τ)
        (X t - η) (X t + η) t (Icc (X t - η) (X t + η)))
      (𝓝[>] 0) (𝓝 (w t • Θσ t)) := by
  refine ⟨by simp, by simp, ?_⟩
  have hc : Continuous (fun η : ℝ ↦ (η • (rMinus • ΘMinus) + η • (rPlus • ΘPlus)) +
      w t • Θσ t) := by fun_prop
  have hlim : Tendsto
      (fun η : ℝ ↦ (η • (rMinus • ΘMinus) + η • (rPlus • ΘPlus)) + w t • Θσ t)
      (𝓝[>] 0) (𝓝 (w t • Θσ t)) := by
    simpa using hc.continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  have hXt : X t ∈ Icc (X t - η) (X t + η) := ⟨by linarith, by linarith⟩
  have hae := deltaPolarDensity_ae_eq X rMinus rPlus ΘMinus ΘPlus Θσ t
  have hpol_int := (integrableOn_piecewiseCurveFun_Icc hXt intervalIntegrable_const
    intervalIntegrable_const).congr_fun_ae (ae_restrict_of_ae hae.symm)
  rw [deltaShockVecMeasure_Icc_eq hXt hpol_int,
    intervalIntegral.integral_congr_ae (hae.mono fun _ hx _ ↦ hx),
    intervalIntegral_piecewiseCurveFun_eq hXt intervalIntegrable_const intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const]; simp

/-- Linear growth of $w(t)\Theta_\sigma(t)$ from the Riemann generalized Rankine–Hugoniot ODE. -/
theorem deltaPolar_w_evolution {w : ℝ → ℝ} {Θσ : ℝ → EuclideanSpace ℝ (Fin n)}
    {αMinus αPlus : ℝ} {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)}
    (hd : ∀ t : ℝ, HasDerivAt (fun τ ↦ w τ • Θσ τ) (αPlus • ΘPlus + αMinus • ΘMinus) t) :
    (∀ t : ℝ, w t • Θσ t = w 0 • Θσ 0 + t • (αPlus • ΘPlus + αMinus • ΘMinus)) ∧
    (w 0 = 0 → ∀ t : ℝ, t ≠ 0 → 0 ≤ w t → ‖Θσ t‖ = 1 →
      w t = |t| * ‖αPlus • ΘPlus + αMinus • ΘMinus‖ ∧
      (0 < t → ‖αPlus • ΘPlus + αMinus • ΘMinus‖ • Θσ t =
        αPlus • ΘPlus + αMinus • ΘMinus)) := by
  have hev : ∀ t : ℝ, w t • Θσ t = w 0 • Θσ 0 + t • (αPlus • ΘPlus + αMinus • ΘMinus) := by
    intro t
    have hsub : ∀ τ : ℝ, HasDerivAt
        (fun s ↦ w s • Θσ s - s • (αPlus • ΘPlus + αMinus • ΘMinus)) 0 τ := fun τ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ s • (αPlus • ΘPlus + αMinus • ΘMinus))
          (αPlus • ΘPlus + αMinus • ΘMinus) τ := by
        simpa using (hasDerivAt_id τ).smul_const (αPlus • ΘPlus + αMinus • ΘMinus)
      simpa [sub_self] using (hd τ).fun_sub hlin
    have hconst := is_const_of_deriv_eq_zero (fun τ ↦ (hsub τ).differentiableAt)
      (fun τ ↦ (hsub τ).deriv) t 0
    simp only [zero_smul, sub_zero] at hconst; rw [← hconst]; abel
  refine ⟨hev, fun hw0 t ht hw_nn hΘ ↦ ?_⟩
  have hwt : w t • Θσ t = t • (αPlus • ΘPlus + αMinus • ΘMinus) := by simpa [hw0] using hev t
  have hnorm : w t = |t| * ‖αPlus • ΘPlus + αMinus • ΘMinus‖ := by
    have hn := congrArg norm hwt
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hw_nn, hΘ, mul_one, Real.norm_eq_abs] at hn
    exact hn
  refine ⟨hnorm, fun ht_pos ↦ ?_⟩
  rw [hnorm, abs_of_pos ht_pos, mul_smul] at hwt; exact smul_right_injective _ ht_pos.ne' hwt

/-- **$\varrho = 0$ Trichotomy**: vanishing $\varrho = \|\alpha_+\Theta_+ + \alpha_-\Theta_-\| = 0$
yields a contact discontinuity, a Lax shock, or an anomalous shock. -/
theorem deltaRho_eq_zero_trichotomy {φMinus φPlus s rMinus rPlus : ℝ}
    {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)}
    (hrM : 0 < rMinus) (hrP : 0 < rPlus) (hΘM : ‖ΘMinus‖ = 1) (hΘP : ‖ΘPlus‖ = 1)
    (hρ : ‖generalAlphaPlus φPlus s rPlus • ΘPlus +
      generalAlphaMinus φMinus s rMinus • ΘMinus‖ = 0) :
    (generalAlphaMinus φMinus s rMinus = 0 ∧ generalAlphaPlus φPlus s rPlus = 0 ∧
      s = φPlus ∧ φPlus = φMinus) ∨
    (ΘPlus = ΘMinus ∧ generalAlphaPlus φPlus s rPlus * generalAlphaMinus φMinus s rMinus < 0 ∧
      ((rPlus = rMinus ∧ φPlus = φMinus) ∨
        (rPlus ≠ rMinus ∧ s = (φPlus * rPlus - φMinus * rMinus) / (rPlus - rMinus)))) ∨
    (ΘPlus = -ΘMinus ∧ 0 < generalAlphaPlus φPlus s rPlus * generalAlphaMinus φMinus s rMinus ∧
      s = (φPlus * rPlus + φMinus * rMinus) / (rPlus + rMinus)) := by
  set αM := generalAlphaMinus φMinus s rMinus; set αP := generalAlphaPlus φPlus s rPlus
  have hvec : αP • ΘPlus + αM • ΘMinus = 0 := norm_eq_zero.mp hρ
  have hαP_eq : αP • ΘPlus = (-αM) • ΘMinus := by
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hvec
  by_cases hM0 : αM = 0
  · left
    have hP0 : αP = 0 := by
      rw [hM0, zero_smul, add_zero, smul_eq_zero] at hvec
      exact hvec.resolve_right (norm_ne_zero_iff.mp (by linarith))
    have hsM : s = φMinus := by
      nlinarith [(mul_eq_zero.mp (hM0 : (φMinus - s) * rMinus = 0)).resolve_right hrM.ne']
    have hsP : s = φPlus := by
      nlinarith [(mul_eq_zero.mp (hP0 : (s - φPlus) * rPlus = 0)).resolve_right hrP.ne']
    exact ⟨hM0, hP0, hsP, hsP.symm.trans hsM⟩
  · have hP0 : αP ≠ 0 := fun h ↦ by
      rw [h, zero_smul, zero_add, smul_eq_zero] at hvec
      exact hM0 (hvec.resolve_right (norm_ne_zero_iff.mp (by linarith)))
    have hnorm := congrArg norm hαP_eq
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, hΘP, hΘM,
      mul_one, mul_one] at hnorm
    rcases abs_eq_abs.mp hnorm with hEq | hNeg
    · right; right
      have hdir : ΘPlus = -ΘMinus := smul_right_injective _ hP0 <| by
        dsimp only; rw [hαP_eq, smul_neg, ← neg_smul, hEq]
      have hs : s = (φPlus * rPlus + φMinus * rMinus) / (rPlus + rMinus) := by
        rw [eq_div_iff (add_pos hrP hrM).ne']
        have : (s - φPlus) * rPlus = (φMinus - s) * rMinus := hEq; linarith
      exact ⟨hdir, by rw [hEq]; exact mul_self_pos.mpr hM0, hs⟩
    · right; left
      have hdir : ΘPlus = ΘMinus := smul_right_injective _ hP0 <| by dsimp only; rw [hαP_eq, hNeg]
      have hrel : (s - φPlus) * rPlus = -((φMinus - s) * rMinus) := hNeg
      refine ⟨hdir, by rw [hNeg, neg_mul]; exact neg_lt_zero.mpr (mul_self_pos.mpr hM0), ?_⟩
      by_cases hr : rPlus = rMinus
      · left; exact ⟨hr, by rw [hr] at hrel; nlinarith⟩
      · right; exact ⟨hr, by rw [eq_div_iff (sub_ne_zero.mpr hr)]; linarith⟩

end PolarDeltaAnsatz

/-! ### 4. Delta-Shocks for $\phi = \phi(z)$ -/

section ZDeltaShocks

variable {n : ℕ}

/-- Scalar speed, weighted angular balance, and opposite-sign relation for $\phi = \phi(z)$. -/
theorem zDeltaShock_speed_and_sign {Φ : ℝ → ℝ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {rMinus rPlus : ℝ} {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)}
    (hrM : 0 < rMinus) (hrP : 0 < rPlus) (hΘM : ‖ΘMinus‖ = 1) (hΘP : ‖ΘPlus‖ = 1)
    (hzne : kkZVar K (rMinus • ΘMinus) ≠ kkZVar K (rPlus • ΘPlus)) :
    let zMinus := kkZVar K (rMinus • ΘMinus)
    let zPlus := kkZVar K (rPlus • ΘPlus)
    let s := TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus
    deltaAlphaPlus Φ s zPlus rPlus * K ΘPlus + deltaAlphaMinus Φ s zMinus rMinus * K ΘMinus = 0 ∧
    (0 < deltaAlphaPlus Φ s zPlus rPlus → 0 < deltaAlphaMinus Φ s zMinus rMinus →
      (0 < K ΘMinus ↔ K ΘPlus < 0)) := by
  intro zMinus zPlus s
  have hRH : SatisfiesRankineHugoniot (kkZFlux Φ) s zPlus zMinus := by
    rw [satisfiesRankineHugoniot_iff, smul_eq_mul]; dsimp only [s]
    rw [TauCeti.PDE.rankineHugoniotSpeed_apply, div_mul_eq_mul_div,
      show (kkZFlux Φ zPlus - kkZFlux Φ zMinus) * (zMinus - zPlus) / (zPlus - zMinus) =
        -(kkZFlux Φ zPlus - kkZFlux Φ zMinus) by
        rw [div_eq_iff (sub_ne_zero.mpr hzne.symm)]; ring]; ring
  have hbal := (deltaShock_z_balance hrM hrP hΘM hΘP hRH).1
  refine ⟨by linarith, fun hαP hαM ↦ ⟨fun hKM ↦ ?_, fun hKP ↦ ?_⟩⟩ <;> nlinarith

/-- Polar mass amplitude $\varrho$ and $\phi$-independent unit shock direction $\Theta_\sigma$
for $K(\Theta_-) > 0 > K(\Theta_+)$. -/
theorem zDeltaShock_polar_formula {Φ : ℝ → ℝ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : KKPhiHyp Φ) {rMinus rPlus : ℝ} {ΘMinus ΘPlus Θσ : EuclideanSpace ℝ (Fin n)}
    (hrM : 0 < rMinus) (hrP : 0 < rPlus) (hΘM : ‖ΘMinus‖ = 1) (hΘP : ‖ΘPlus‖ = 1)
    (hKM : 0 < K ΘMinus) (hKP : K ΘPlus < 0) (hΘσ_norm : ‖Θσ‖ = 1)
    (hnow : let zMinus := kkZVar K (rMinus • ΘMinus)
      let zPlus := kkZVar K (rPlus • ΘPlus)
      let s := TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus
      let ρ := ‖deltaAlphaPlus Φ s zPlus rPlus • ΘPlus +
        deltaAlphaMinus Φ s zMinus rMinus • ΘMinus‖
      0 < ρ ∧ ρ • Θσ = deltaAlphaPlus Φ s zPlus rPlus • ΘPlus +
        deltaAlphaMinus Φ s zMinus rMinus • ΘMinus) :
    let zMinus := kkZVar K (rMinus • ΘMinus)
    let zPlus := kkZVar K (rPlus • ΘPlus)
    let s := TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus
    let ρ := ‖deltaAlphaPlus Φ s zPlus rPlus • ΘPlus +
      deltaAlphaMinus Φ s zMinus rMinus • ΘMinus‖
    let v := K ΘMinus • ΘPlus - K ΘPlus • ΘMinus
    ρ • Θσ = (((Φ zMinus - Φ zPlus) / (zMinus - zPlus)) * rPlus * rMinus) • v ∧
    ρ = ((Φ zMinus - Φ zPlus) / (zMinus - zPlus)) * rPlus * rMinus * ‖v‖ ∧
    Θσ = ‖v‖⁻¹ • v ∧
    (K Θσ = 0 ↔ K (‖v‖⁻¹ • v) = 0) := by
  intro zMinus zPlus s ρ v
  have hzlt : zPlus < zMinus := by
    have h1 : 0 < zMinus := by
      rw [show zMinus = rMinus * K ΘMinus from kkZVar_smul K hrM hΘM]; positivity
    have h2 : zPlus < 0 := by
      rw [show zPlus = rPlus * K ΘPlus from kkZVar_smul K hrP hΘP]
      exact mul_neg_of_pos_of_neg hrP hKP
    linarith
  have hdef := (deltaShock_u_deficit_eq (Φ := Φ) hrM hrP hΘM hΘP hzlt.ne').2
  have hc_pos : 0 < (Φ zMinus - Φ zPlus) / (zMinus - zPlus) * rPlus * rMinus :=
    mul_pos (mul_pos (div_pos (sub_pos.mpr (hΦ.strictMono hzlt)) (sub_pos.mpr hzlt)) hrP) hrM
  have hnewr : ρ • Θσ = (((Φ zMinus - Φ zPlus) / (zMinus - zPlus)) * rPlus * rMinus) • v := by
    rw [hnow.2, add_comm, hdef]; congr 1; ring
  have hρ_eq : ρ = ((Φ zMinus - Φ zPlus) / (zMinus - zPlus)) * rPlus * rMinus * ‖v‖ := by
    have hn := congrArg norm hnewr
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hnow.1.le, hΘσ_norm, mul_one,
      Real.norm_of_nonneg hc_pos.le] at hn; exact hn
  have hv_ne : ‖v‖ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hρ_eq; exact hnow.1.ne' hρ_eq
  have hΘσ_eq : Θσ = ‖v‖⁻¹ • v := smul_right_injective _ hnow.1.ne' <| by
    change ρ • Θσ = ρ • (‖v‖⁻¹ • v); rw [hnewr, hρ_eq, smul_smul]; congr 1; field_simp [hv_ne]
  exact ⟨hnewr, hρ_eq, hΘσ_eq, by rw [hΘσ_eq]⟩

/-- Under `KKPhiHyp Φ`, for $z_+ < 0 < z_-$ there is a unique $z_\sigma \in (z_+, z_-)$ with
$\phi(z_\sigma) = s$. -/
theorem existsUnique_zSigma {Φ : ℝ → ℝ} (hΦ : KKPhiHyp Φ) {zMinus zPlus : ℝ}
    (hzP : zPlus < 0) (hzM : 0 < zMinus) :
    let s := TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus
    ∃! zσ ∈ Ioo zPlus zMinus, Φ zσ = s := by
  intro s; have hlt : zPlus < zMinus := hzP.trans hzM
  have hq : 0 < (Φ zMinus - Φ zPlus) / (zMinus - zPlus) :=
    div_pos (sub_pos.mpr (hΦ.strictMono hlt)) (sub_pos.mpr hlt)
  have hs1 : Φ zPlus < s := by
    have := rankineHugoniotSpeed_sub_right_eq (Φ := Φ) hlt.ne'
    have := mul_pos hzM hq; dsimp only [s]; linarith
  have hs2 : s < Φ zMinus := by
    have := rankineHugoniotSpeed_sub_left_eq (Φ := Φ) hlt.ne'
    have := mul_neg_of_neg_of_pos hzP hq; dsimp only [s]; linarith
  obtain ⟨zσ, hzσ_mem, hzσ_eq⟩ := intermediate_value_Ioo hlt.le hΦ.continuous.continuousOn
    (show s ∈ Ioo (Φ zPlus) (Φ zMinus) from ⟨hs1, hs2⟩)
  exact ⟨zσ, ⟨hzσ_mem, hzσ_eq⟩, fun z' ⟨_, hz'⟩ ↦ hΦ.strictMono.injective (hz'.trans hzσ_eq.symm)⟩

/-- **Polar $\delta$-shock representation theorem for $\phi = \phi(z)$**: when
$K(\Theta_\sigma) = 0$, the polar $\delta$-shock ansatz satisfies the generalized
Rankine–Hugoniot balance, shrinking-interval vector-measure limit, zero singular $z$-mass, and
radial singular mass $\varrho t$. -/
theorem zDeltaShock_representation_theorem {Φ : ℝ → ℝ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : KKPhiHyp Φ) {rMinus rPlus : ℝ} {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)}
    (hrM : 0 < rMinus) (hrP : 0 < rPlus) (hΘM : ‖ΘMinus‖ = 1) (hΘP : ‖ΘPlus‖ = 1)
    (hKM : 0 < K ΘMinus) (hKP : K ΘPlus < 0)
    (hzero : K (‖K ΘMinus • ΘPlus - K ΘPlus • ΘMinus‖⁻¹ •
      (K ΘMinus • ΘPlus - K ΘPlus • ΘMinus)) = 0)
    (hnoncol : K ΘMinus • ΘPlus - K ΘPlus • ΘMinus ≠ 0) :
    let uMinus := rMinus • ΘMinus; let uPlus := rPlus • ΘPlus
    let zMinus := kkZVar K uMinus; let zPlus := kkZVar K uPlus
    let s := TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus
    let v := K ΘMinus • ΘPlus - K ΘPlus • ΘMinus; let Θσ := ‖v‖⁻¹ • v
    let ρ := ‖deltaAlphaPlus Φ s zPlus rPlus • ΘPlus +
      deltaAlphaMinus Φ s zMinus rMinus • ΘMinus‖
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ Φ (kkZVar K u)
    (∀ t : ℝ, HasDerivAt (fun τ ↦ (ρ * τ) • Θσ) (ρ • Θσ) t ∧
      ρ • Θσ - s • (uPlus - uMinus) + (kkFlux φ uPlus - kkFlux φ uMinus) = 0 ∧
      ρ • Θσ = (kkFlux φ uMinus - kkFlux φ uPlus) - s • (uMinus - uPlus)) ∧
    (∀ t : ℝ, Tendsto
      (fun η : ℝ ↦ deltaShockVecMeasure
        (deltaPolarDensity (fun τ ↦ s * τ) rMinus rPlus ΘMinus ΘPlus (fun _ ↦ Θσ))
        (fun τ ↦ s * τ) (fun τ ↦ (ρ * τ) • Θσ)
        (s * t - η) (s * t + η) t (Icc (s * t - η) (s * t + η)))
      (𝓝[>] 0) (𝓝 (t • ((s - Φ zPlus) • uPlus + (Φ zMinus - s) • uMinus)))) ∧
    (∀ t : ℝ, ∫ x, (ρ * t) * K Θσ * kronDelta (x - s * t) ∂Measure.dirac (s * t) = 0) ∧
    (∀ t : ℝ, ∫ x, (ρ * t) * kronDelta (x - s * t) ∂Measure.dirac (s * t) = ρ * t) := by
  intro uMinus uPlus zMinus zPlus s v Θσ ρ φ
  have hzlt : zPlus < zMinus := by
    have h1 : 0 < zMinus := by
      rw [show zMinus = rMinus * K ΘMinus from kkZVar_smul K hrM hΘM]; positivity
    have h2 : zPlus < 0 := by
      rw [show zPlus = rPlus * K ΘPlus from kkZVar_smul K hrP hΘP]
      exact mul_neg_of_pos_of_neg hrP hKP
    linarith
  have hdef := deltaShock_u_deficit_eq (Φ := Φ) hrM hrP hΘM hΘP hzlt.ne'
  have hc_pos : 0 < (Φ zMinus - Φ zPlus) / (zMinus - zPlus) * rMinus * rPlus :=
    mul_pos (mul_pos (div_pos (sub_pos.mpr (hΦ.strictMono hzlt)) (sub_pos.mpr hzlt)) hrM) hrP
  have hρ_eq : ρ = ((Φ zMinus - Φ zPlus) / (zMinus - zPlus) * rMinus * rPlus) * ‖v‖ := by
    dsimp only [ρ]; rw [add_comm, hdef.2, norm_smul, Real.norm_of_nonneg hc_pos.le]
  have hρΘσ : ρ • Θσ = (s - Φ zPlus) • uPlus + (Φ zMinus - s) • uMinus := by
    rw [hρ_eq, smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hnoncol), mul_one,
      ← hdef.2, ← hdef.1]
  have hbal_eq : ρ • Θσ = (kkFlux φ uMinus - kkFlux φ uPlus) - s • (uMinus - uPlus) := by
    rw [hρΘσ]; ext i
    simp only [kkFlux_apply, φ, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    change (s - Φ zPlus) * uPlus i + (Φ zMinus - s) * uMinus i =
      Φ zMinus * uMinus i - Φ zPlus * uPlus i - s * (uMinus i - uPlus i); ring
  refine ⟨fun t ↦ ⟨by simpa using ((hasDerivAt_id t).const_mul ρ).smul_const Θσ,
      by rw [hbal_eq]; module, hbal_eq⟩, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ by simp⟩
  · have hlim := (deltaPolar_intsigma (fun τ ↦ s * τ) rMinus rPlus ΘMinus ΘPlus
      (fun τ ↦ ρ * τ) (fun _ ↦ Θσ) t).2.2
    rwa [show (ρ * t) • Θσ = t • ((s - Φ zPlus) • uPlus + (Φ zMinus - s) • uMinus) by
      rw [mul_comm, mul_smul, hρΘσ]] at hlim
  · rw [integral_dirac, sub_self, kronDelta_zero, mul_one, show K Θσ = 0 from hzero, mul_zero]

/-- **Boundary delta-shock (left positive)**: $K(\Theta_-) > K(\Theta_+) = 0$. -/
theorem zDeltaShock_boundary_left_pos {Φ : ℝ → ℝ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : KKPhiHyp Φ) {rMinus rPlus : ℝ} {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)}
    (hrM : 0 < rMinus) (hrP : 0 < rPlus) (hΘM : ‖ΘMinus‖ = 1) (hΘP : ‖ΘPlus‖ = 1)
    (hKM : 0 < K ΘMinus) (hKP : K ΘPlus = 0) :
    let zMinus := kkZVar K (rMinus • ΘMinus); let zPlus := kkZVar K (rPlus • ΘPlus)
    let s := TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus
    zPlus = 0 ∧ s = Φ zMinus ∧ deltaAlphaMinus Φ s zMinus rMinus = 0 ∧
    deltaAlphaPlus Φ s zPlus rPlus = Φ zMinus * rPlus ∧
    deltaAlphaPlus Φ s zPlus rPlus • ΘPlus + deltaAlphaMinus Φ s zMinus rMinus • ΘMinus =
      (Φ zMinus * rPlus) • ΘPlus ∧
    ‖deltaAlphaPlus Φ s zPlus rPlus • ΘPlus + deltaAlphaMinus Φ s zMinus rMinus • ΘMinus‖ =
      Φ zMinus * rPlus ∧
    K (‖K ΘMinus • ΘPlus - K ΘPlus • ΘMinus‖⁻¹ •
      (K ΘMinus • ΘPlus - K ΘPlus • ΘMinus)) = 0 := by
  intro zMinus zPlus s
  have hzM_pos : 0 < zMinus := by
    rw [show zMinus = rMinus * K ΘMinus from kkZVar_smul K hrM hΘM]; positivity
  have hzP : zPlus = 0 := by
    rw [show zPlus = rPlus * K ΘPlus from kkZVar_smul K hrP hΘP, hKP, mul_zero]
  have hs : s = Φ zMinus := by
    simp only [s, TauCeti.PDE.rankineHugoniotSpeed_apply, kkZFlux_apply, hzP, hΦ.map_zero,
      mul_zero, zero_sub]; field_simp [hzM_pos.ne']
  have hαM : deltaAlphaMinus Φ s zMinus rMinus = 0 := by simp [hs]
  have hαP : deltaAlphaPlus Φ s zPlus rPlus = Φ zMinus * rPlus := by simp [hs, hzP, hΦ.map_zero]
  have hcomb : deltaAlphaPlus Φ s zPlus rPlus • ΘPlus +
      deltaAlphaMinus Φ s zMinus rMinus • ΘMinus = (Φ zMinus * rPlus) • ΘPlus := by
    rw [hαP, hαM, zero_smul, add_zero]
  exact ⟨hzP, hs, hαM, hαP, hcomb,
    by rw [hcomb, norm_smul, Real.norm_of_nonneg (mul_pos (hΦ.pos_iff.mpr hzM_pos) hrP).le, hΘP,
      mul_one],
    by rw [hKP, zero_smul, sub_zero, norm_smul, Real.norm_of_nonneg hKM.le, hΘP, mul_one,
      smul_smul, inv_mul_cancel₀ hKM.ne', one_smul, hKP]⟩

/-- **Boundary delta-shock (right negative)**: $K(\Theta_+) < K(\Theta_-) = 0$. -/
theorem zDeltaShock_boundary_right_neg {Φ : ℝ → ℝ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : KKPhiHyp Φ) {rMinus rPlus : ℝ} {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)}
    (hrM : 0 < rMinus) (hrP : 0 < rPlus) (hΘM : ‖ΘMinus‖ = 1) (hΘP : ‖ΘPlus‖ = 1)
    (hKM : K ΘMinus = 0) (hKP : K ΘPlus < 0) :
    let zMinus := kkZVar K (rMinus • ΘMinus); let zPlus := kkZVar K (rPlus • ΘPlus)
    let s := TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus
    zMinus = 0 ∧ s = Φ zPlus ∧ deltaAlphaPlus Φ s zPlus rPlus = 0 ∧
    deltaAlphaMinus Φ s zMinus rMinus = -(Φ zPlus * rMinus) ∧
    deltaAlphaPlus Φ s zPlus rPlus • ΘPlus + deltaAlphaMinus Φ s zMinus rMinus • ΘMinus =
      (-(Φ zPlus * rMinus)) • ΘMinus ∧
    ‖deltaAlphaPlus Φ s zPlus rPlus • ΘPlus + deltaAlphaMinus Φ s zMinus rMinus • ΘMinus‖ =
      -(Φ zPlus * rMinus) ∧
    K (‖K ΘMinus • ΘPlus - K ΘPlus • ΘMinus‖⁻¹ •
      (K ΘMinus • ΘPlus - K ΘPlus • ΘMinus)) = 0 := by
  intro zMinus zPlus s
  have hzP_neg : zPlus < 0 := by
    rw [show zPlus = rPlus * K ΘPlus from kkZVar_smul K hrP hΘP]
    exact mul_neg_of_pos_of_neg hrP hKP
  have hzM : zMinus = 0 := by
    rw [show zMinus = rMinus * K ΘMinus from kkZVar_smul K hrM hΘM, hKM, mul_zero]
  have hs : s = Φ zPlus := by
    simp only [s, TauCeti.PDE.rankineHugoniotSpeed_apply, kkZFlux_apply, hzM, hΦ.map_zero,
      mul_zero, sub_zero]; field_simp [hzP_neg.ne]
  have hαP : deltaAlphaPlus Φ s zPlus rPlus = 0 := by simp [hs]
  have hαM : deltaAlphaMinus Φ s zMinus rMinus = -(Φ zPlus * rMinus) := by
    simp [hs, hzM, hΦ.map_zero]
  have hcomb : deltaAlphaPlus Φ s zPlus rPlus • ΘPlus +
      deltaAlphaMinus Φ s zMinus rMinus • ΘMinus = (-(Φ zPlus * rMinus)) • ΘMinus := by
    rw [hαP, hαM, zero_smul, zero_add]
  have hΦP := hΦ.neg_iff.mpr hzP_neg
  exact ⟨hzM, hs, hαP, hαM, hcomb,
    by rw [hcomb, norm_smul, Real.norm_of_nonneg (by nlinarith), hΘM, mul_one],
    by rw [hKM, zero_smul, zero_sub, ← neg_smul, norm_smul, Real.norm_of_nonneg (by linarith),
      hΘM, mul_one, smul_smul, inv_mul_cancel₀ (by linarith), one_smul, hKM]⟩

/-- **Linear-$K$ projection theorem**: for $K(\Theta) = \langle \mathbf{a}, \Theta \rangle$ with
$\|\mathbf{a}\| = 1$, $\varrho > 0$ forces linear independence of $\Theta_\pm$; the orthogonal
projection $\Theta_\sigma^\perp = \mathrm{starProjection}_S(\mathbf{a})$ onto
$S = \mathrm{span}\{\Theta_-, \Theta_+\}$ is nonzero, satisfies $K = \langle\Theta_\sigma^\perp,
\cdot\rangle$ on $S$, yields $K(\Theta_\sigma) = 0$ identically, and admits a normalized Gram
formula with $|c| \le 1$. -/
theorem zDeltaShock_linearK_projection {a ΘMinus ΘPlus Θσ : EuclideanSpace ℝ (Fin n)}
    {ρ αMinus αPlus : ℝ} (ha : ‖a‖ = 1) (hΘM : ‖ΘMinus‖ = 1) (hΘP : ‖ΘPlus‖ = 1)
    (hΘσ : ‖Θσ‖ = 1) (hρ : 0 < ρ) (hαM : 0 < αMinus) (hαP : 0 < αPlus)
    (hnow : ρ • Θσ = αPlus • ΘPlus + αMinus • ΘMinus)
    (hzs : αPlus * ⟪a, ΘPlus⟫ + αMinus * ⟪a, ΘMinus⟫ = 0)
    (hKM : 0 < ⟪a, ΘMinus⟫) (hKP : ⟪a, ΘPlus⟫ < 0) :
    let K : EuclideanSpace ℝ (Fin n) → ℝ := fun Θ ↦ ⟪a, Θ⟫
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ {ΘMinus, ΘPlus}
    let ΘσPerp : EuclideanSpace ℝ (Fin n) := S.starProjection a
    let p : EuclideanSpace ℝ (Fin n) :=
      (K ΘPlus - K ΘMinus * ⟪ΘPlus, ΘMinus⟫) • ΘPlus +
        (K ΘMinus - K ΘPlus * ⟪ΘPlus, ΘMinus⟫) • ΘMinus
    LinearIndependent ℝ ![ΘMinus, ΘPlus] ∧ |⟪ΘMinus, ΘPlus⟫| < 1 ∧
    ΘσPerp ∈ S ∧ ΘσPerp ≠ 0 ∧ (∀ Θ ∈ S, K Θ = ⟪ΘσPerp, Θ⟫) ∧ K Θσ = 0 ∧
    K (‖K ΘMinus • ΘPlus - K ΘPlus • ΘMinus‖⁻¹ •
      (K ΘMinus • ΘPlus - K ΘPlus • ΘMinus)) = 0 ∧
    (Θσ = (αPlus / ρ) • ΘPlus + (αMinus / ρ) • ΘMinus ∧ 0 < αPlus / ρ ∧ 0 < αMinus / ρ) ∧
    (∃ c : ℝ, |c| ≤ 1 ∧ ΘσPerp = c • (‖p‖⁻¹ • p)) := by
  intro K S ΘσPerp p
  have hnot_eq : ΘPlus ≠ ΘMinus := fun h ↦ by rw [h] at hKP; linarith
  have hnot_neg : ΘPlus ≠ -ΘMinus := fun h ↦ by
    rw [h, inner_neg_right] at hzs
    rw [h, (show αPlus = αMinus by nlinarith), smul_neg, neg_add_cancel] at hnow
    have hn := congrArg norm hnow
    rw [norm_zero, norm_smul, Real.norm_of_nonneg hρ.le, hΘσ, mul_one] at hn; exact hρ.ne' hn
  have habs_lt : |⟪ΘMinus, ΘPlus⟫| < 1 := lt_of_le_of_ne
    (by simpa [hΘM, hΘP] using abs_real_inner_le_norm ΘMinus ΘPlus) fun heq ↦ by
    rcases eq_or_eq_neg_of_abs_eq heq with h | h
    · exact hnot_eq (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (by rw [norm_sub_sq_real, hΘP, hΘM, real_inner_comm, h]; norm_num))))
    · exact hnot_neg (eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (by rw [norm_add_sq_real, hΘP, hΘM, real_inner_comm, h]; norm_num))))
  have hdenom_pos : 0 < 1 - ⟪ΘPlus, ΘMinus⟫ ^ 2 := by
    rw [real_inner_comm]; nlinarith [abs_lt.mp habs_lt]
  have hlin : LinearIndependent ℝ ![ΘMinus, ΘPlus] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i; rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hg
    have hsq : g 0 ^ 2 + 2 * g 0 * g 1 * ⟪ΘMinus, ΘPlus⟫ + g 1 ^ 2 = 0 := by
      have hn := congrArg (fun v ↦ ‖v‖ ^ 2) hg
      rw [norm_zero, zero_pow two_ne_zero, norm_add_sq_real, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, hΘM, hΘP, mul_one, mul_one, sq_abs, sq_abs,
        real_inner_smul_left, real_inner_smul_right] at hn; linarith
    have hg0 : g 0 = 0 := by
      by_contra h0
      have : 0 < (g 1 + g 0 * ⟪ΘMinus, ΘPlus⟫) ^ 2 + (1 - ⟪ΘMinus, ΘPlus⟫ ^ 2) * g 0 ^ 2 := by
        rw [real_inner_comm] at hdenom_pos; positivity
      linarith
    have hg1 : g 1 = 0 := by rw [hg0] at hsq; nlinarith
    fin_cases i <;> assumption
  have hmemS : ΘσPerp ∈ S := Submodule.starProjection_apply_mem S a
  have hagree : ∀ Θ ∈ S, K Θ = ⟪ΘσPerp, Θ⟫ := fun Θ hΘ ↦ by
    have h0 := Submodule.starProjection_inner_eq_zero (K := S) a Θ hΘ
    rwa [inner_sub_left, sub_eq_zero] at h0
  have hM_mem : ΘMinus ∈ S := Submodule.subset_span (by simp)
  have hP_mem : ΘPlus ∈ S := Submodule.subset_span (by simp)
  have hne : ΘσPerp ≠ 0 := fun h0 ↦
    hKM.ne' (by simpa [h0] using hagree ΘMinus hM_mem)
  have hKΘσ : K Θσ = 0 := (mul_eq_zero.mp (by
    dsimp only [K]; rw [← real_inner_smul_right, hnow, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, hzs] : ρ * K Θσ = 0)).resolve_left hρ.ne'
  have hKzero : K (‖K ΘMinus • ΘPlus - K ΘPlus • ΘMinus‖⁻¹ •
      (K ΘMinus • ΘPlus - K ΘPlus • ΘMinus)) = 0 := by
    dsimp only [K]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]; ring
  have hcone : Θσ = (αPlus / ρ) • ΘPlus + (αMinus / ρ) • ΘMinus ∧
      0 < αPlus / ρ ∧ 0 < αMinus / ρ :=
    ⟨by simpa [smul_smul, inv_mul_cancel₀ hρ.ne', div_eq_inv_mul, smul_add] using
      congrArg (fun v ↦ ρ⁻¹ • v) hnow, div_pos hαP hρ, div_pos hαM hρ⟩
  have hproj_eq : ΘσPerp = (1 - ⟪ΘPlus, ΘMinus⟫ ^ 2)⁻¹ • p := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (S.smul_mem _ (S.add_mem (S.smul_mem _ hP_mem) (S.smul_mem _ hM_mem))) fun w hw ↦ ?_
    have hM_orth : ⟪a - (1 - ⟪ΘPlus, ΘMinus⟫ ^ 2)⁻¹ • p, ΘMinus⟫ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hΘM, one_pow, mul_one]
      change K ΘMinus - (1 - ⟪ΘPlus, ΘMinus⟫ ^ 2)⁻¹ *
        ((K ΘPlus - K ΘMinus * ⟪ΘPlus, ΘMinus⟫) * ⟪ΘPlus, ΘMinus⟫ +
          (K ΘMinus - K ΘPlus * ⟪ΘPlus, ΘMinus⟫)) = 0
      field_simp [hdenom_pos.ne']; ring
    have hP_orth : ⟪a - (1 - ⟪ΘPlus, ΘMinus⟫ ^ 2)⁻¹ • p, ΘPlus⟫ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hΘP, one_pow, mul_one]
      have hc : ⟪ΘMinus, ΘPlus⟫ = ⟪ΘPlus, ΘMinus⟫ := real_inner_comm _ _; rw [hc]
      change K ΘPlus - (1 - ⟪ΘPlus, ΘMinus⟫ ^ 2)⁻¹ *
        ((K ΘPlus - K ΘMinus * ⟪ΘPlus, ΘMinus⟫) +
          (K ΘMinus - K ΘPlus * ⟪ΘPlus, ΘMinus⟫) * ⟪ΘPlus, ΘMinus⟫) = 0
      field_simp [hdenom_pos.ne']; ring
    refine Submodule.span_induction (fun x hx ↦ ?_) (inner_zero_right _)
      (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hw
    rcases hx with rfl | rfl; exacts [hM_orth, hP_orth]
  have hp_ne : p ≠ 0 := fun hp0 ↦ by rw [hp0, smul_zero] at hproj_eq; exact hne hproj_eq
  have hnorm_le : ‖ΘσPerp‖ ≤ 1 := by
    have := ContinuousLinearMap.le_opNorm S.starProjection a
    have := Submodule.starProjection_norm_le S; nlinarith [ha, norm_nonneg a]
  have hperp : ∃ c : ℝ, |c| ≤ 1 ∧ ΘσPerp = c • (‖p‖⁻¹ • p) := by
    refine ⟨‖ΘσPerp‖, by rw [abs_of_nonneg (norm_nonneg _)]; exact hnorm_le, ?_⟩
    have hn : ‖ΘσPerp‖ = (1 - ⟪ΘPlus, ΘMinus⟫ ^ 2)⁻¹ * ‖p‖ := by
      rw [hproj_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdenom_pos.le)]
    rw [hn, smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp_ne), mul_one, hproj_eq]
  exact ⟨hlin, habs_lt, hmemS, hne, hagree, hKΘσ, hKzero, hcone, hperp⟩

/-- **Nonlinear $\tilde{K}(q)$ zero-locus condition**: for
$K(\Theta) = \tilde{K}(\langle \mathbf{a}, \Theta \rangle)$ with $\tilde{K}$ odd, continuous on
$[-1, 1]$, and $\tilde{K}' > 0$ on $(-1, 1)$, we have $q_- > 0 > q_+$, and
$\tilde{K}(q_-)/q_- = \tilde{K}(q_+)/q_+$ implies $q_\sigma = 0$ and $K(\Theta_\sigma) = 0$. -/
theorem zDeltaShock_ktilde_zero_cond {Ktilde : ℝ → ℝ}
    {a ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)}
    (ha : ‖a‖ = 1) (hΘM : ‖ΘMinus‖ = 1) (hΘP : ‖ΘPlus‖ = 1)
    (hodd : ∀ q : ℝ, Ktilde (-q) = -Ktilde q) (hcont : ContinuousOn Ktilde (Icc (-1) 1))
    (hderiv_pos : ∀ q ∈ Ioo (-1 : ℝ) 1, 0 < deriv Ktilde q)
    (hKM : 0 < Ktilde ⟪a, ΘMinus⟫) (hKP : Ktilde ⟪a, ΘPlus⟫ < 0) :
    let qMinus := ⟪a, ΘMinus⟫; let qPlus := ⟪a, ΘPlus⟫
    let v := Ktilde qMinus • ΘPlus - Ktilde qPlus • ΘMinus; let Θσ := ‖v‖⁻¹ • v
    0 < qMinus ∧ qPlus < 0 ∧
    ⟪a, Θσ⟫ = (Ktilde qMinus * qPlus - Ktilde qPlus * qMinus) / ‖v‖ ∧
    (Ktilde qMinus / qMinus = Ktilde qPlus / qPlus → ⟪a, Θσ⟫ = 0 ∧ Ktilde ⟪a, Θσ⟫ = 0) := by
  intro qMinus qPlus v Θσ
  have hK0 : Ktilde 0 = 0 := by have h := hodd 0; rw [neg_zero] at h; linarith
  have hmono : StrictMonoOn Ktilde (Icc (-1) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc (-1) 1) hcont (by simpa [interior_Icc] using hderiv_pos)
  have hqM_mem : qMinus ∈ Icc (-1) 1 := abs_le.mp (by
    simpa [ha, hΘM] using abs_real_inner_le_norm a ΘMinus)
  have hqP_mem : qPlus ∈ Icc (-1) 1 := abs_le.mp (by
    simpa [ha, hΘP] using abs_real_inner_le_norm a ΘPlus)
  have h0_mem : (0 : ℝ) ∈ Icc (-1) 1 := ⟨by norm_num, by norm_num⟩
  have hqM_pos : 0 < qMinus := by
    by_contra hle; push Not at hle; linarith [hmono.monotoneOn hqM_mem h0_mem hle]
  have hqP_neg : qPlus < 0 := by
    by_contra hge; push Not at hge; linarith [hmono.monotoneOn h0_mem hqP_mem hge]
  have hkeyq : ⟪a, Θσ⟫ = (Ktilde qMinus * qPlus - Ktilde qPlus * qMinus) / ‖v‖ := by
    dsimp only [Θσ, v]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      div_eq_inv_mul]
  refine ⟨hqM_pos, hqP_neg, hkeyq, fun hgenhug ↦ ?_⟩
  have hnum : Ktilde qMinus * qPlus - Ktilde qPlus * qMinus = 0 := by
    have hmul := congrArg (fun x ↦ x * (qMinus * qPlus)) hgenhug
    have h1 : Ktilde qMinus / qMinus * (qMinus * qPlus) = Ktilde qMinus * qPlus := by
      field_simp [hqM_pos.ne']
    have h2 : Ktilde qPlus / qPlus * (qMinus * qPlus) = Ktilde qPlus * qMinus := by
      field_simp [hqP_neg.ne]
    linarith
  have hqσ : ⟪a, Θσ⟫ = 0 := by rw [hkeyq, hnum, zero_div]
  exact ⟨hqσ, by rw [hqσ, hK0]⟩

/-- **Symmetric bisector corollary under secant injectivity**: adding injectivity of
$q \mapsto \tilde{K}(q)/q$ on $(0, 1]$ yields $q_+ = -q_-$ and
$\Theta_\sigma = \|\Theta_+ + \Theta_-\|^{-1}(\Theta_+ + \Theta_-)$. -/
theorem zDeltaShock_ktilde_corollary_repaired {Ktilde : ℝ → ℝ}
    {a ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)}
    (ha : ‖a‖ = 1) (hΘM : ‖ΘMinus‖ = 1) (hΘP : ‖ΘPlus‖ = 1)
    (hodd : ∀ q : ℝ, Ktilde (-q) = -Ktilde q) (hcont : ContinuousOn Ktilde (Icc (-1) 1))
    (hderiv_pos : ∀ q ∈ Ioo (-1 : ℝ) 1, 0 < deriv Ktilde q)
    (hKM : 0 < Ktilde ⟪a, ΘMinus⟫) (hKP : Ktilde ⟪a, ΘPlus⟫ < 0)
    (hinj : Set.InjOn (fun q ↦ Ktilde q / q) (Ioc 0 1))
    (hgenhug : Ktilde ⟪a, ΘMinus⟫ / ⟪a, ΘMinus⟫ = Ktilde ⟪a, ΘPlus⟫ / ⟪a, ΘPlus⟫) :
    let qMinus := ⟪a, ΘMinus⟫; let qPlus := ⟪a, ΘPlus⟫
    let v := Ktilde qMinus • ΘPlus - Ktilde qPlus • ΘMinus; let Θσ := ‖v‖⁻¹ • v
    qPlus = -qMinus ∧ (ΘPlus ≠ -ΘMinus → Θσ = ‖ΘPlus + ΘMinus‖⁻¹ • (ΘPlus + ΘMinus)) := by
  intro qMinus qPlus v Θσ
  obtain ⟨hqM_pos, hqP_neg, _, _⟩ :=
    zDeltaShock_ktilde_zero_cond ha hΘM hΘP hodd hcont hderiv_pos hKM hKP
  have hqM_mem : qMinus ∈ Icc (-1) 1 := abs_le.mp (by
    simpa [ha, hΘM] using abs_real_inner_le_norm a ΘMinus)
  have hqP_mem : qPlus ∈ Icc (-1) 1 := abs_le.mp (by
    simpa [ha, hΘP] using abs_real_inner_le_norm a ΘPlus)
  have hq_eq : qPlus = -qMinus := by
    have heven : Ktilde (-qPlus) / (-qPlus) = Ktilde qPlus / qPlus := by
      rw [hodd qPlus, neg_div_neg_eq]
    have := hinj ⟨hqM_pos, hqM_mem.2⟩ ⟨neg_pos.mpr hqP_neg, by linarith [hqP_mem.1]⟩
      (hgenhug.trans heven.symm); linarith
  refine ⟨hq_eq, fun _ ↦ ?_⟩
  have hv_eq : v = Ktilde qMinus • (ΘPlus + ΘMinus) := by
    dsimp only [v]; rw [show Ktilde qPlus = -Ktilde qMinus by rw [hq_eq, hodd], neg_smul,
      sub_neg_eq_add, smul_add]
  dsimp only [Θσ]
  rw [hv_eq, norm_smul, Real.norm_of_nonneg hKM.le, mul_inv_rev, smul_smul, mul_assoc,
    inv_mul_cancel₀ hKM.ne', mul_one]

/-- **Antipodal non-sufficiency remark (`lines 1386–1389`)**: when $\Theta_+ = -\Theta_-$ for odd
$\tilde{K}$ with $K(\Theta_-) = \tilde{K}(\langle \mathbf{a}, \Theta_- \rangle) > 0$, the secant
symmetry $q_+ = -q_-$ holds, yet $\Theta_+ + \Theta_- = 0$ and $\varrho = 0$ (no Dirac mass). -/
theorem zDeltaShock_ktilde_antipodal_no_deltaShock {Φ Ktilde : ℝ → ℝ}
    {a ΘMinus : EuclideanSpace ℝ (Fin n)} {rMinus rPlus : ℝ}
    (hrM : 0 < rMinus) (hrP : 0 < rPlus) (hΘM : ‖ΘMinus‖ = 1)
    (hodd : ∀ q : ℝ, Ktilde (-q) = -Ktilde q) (hKM : 0 < Ktilde ⟪a, ΘMinus⟫) :
    let K : EuclideanSpace ℝ (Fin n) → ℝ := fun Θ ↦ Ktilde ⟪a, Θ⟫
    let ΘPlus := -ΘMinus
    let zMinus := kkZVar K (rMinus • ΘMinus); let zPlus := kkZVar K (rPlus • ΘPlus)
    let s := TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus
    ⟪a, ΘPlus⟫ = -⟪a, ΘMinus⟫ ∧ ΘPlus + ΘMinus = 0 ∧
      K ΘMinus • ΘPlus - K ΘPlus • ΘMinus = 0 ∧
      ‖deltaAlphaPlus Φ s zPlus rPlus • ΘPlus +
        deltaAlphaMinus Φ s zMinus rMinus • ΘMinus‖ = 0 := by
  intro K ΘPlus zMinus zPlus s
  have hKP : K ΘPlus = -K ΘMinus := by simp [K, ΘPlus, inner_neg_right, hodd]
  have hv0 : K ΘMinus • ΘPlus - K ΘPlus • ΘMinus = 0 := by simp [ΘPlus, hKP, smul_neg, neg_smul]
  have hΘP : ‖ΘPlus‖ = 1 := by simp [ΘPlus, hΘM]
  have hzlt : zPlus < zMinus := by
    have h1 : 0 < zMinus := by
      rw [show zMinus = rMinus * K ΘMinus from kkZVar_smul K hrM hΘM]; positivity
    have h2 : zPlus < 0 := by
      rw [show zPlus = rPlus * K ΘPlus from kkZVar_smul K hrP hΘP, hKP]; nlinarith
    linarith
  have hdef := (deltaShock_u_deficit_eq (Φ := Φ) hrM hrP hΘM hΘP hzlt.ne').2
  exact ⟨inner_neg_right a ΘMinus, neg_add_cancel ΘMinus, hv0,
    by rw [add_comm, hdef, hv0, smul_zero, norm_zero]⟩

/-- **Counterexample without secant injectivity**: $\tilde{K}(q) = 511 q + 20 q^3 - 64 q^5$ is
odd, $C^1$, and strictly increasing on $[-1, 1]$ with $\tilde{K}(1/2)/(1/2) = 512 =
\tilde{K}(-1/4)/(-1/4)$, yet $q_+ \neq -q_-$ and
$\Theta_\sigma \neq \|\Theta_+ + \Theta_-\|^{-1}(\Theta_+ + \Theta_-)$. -/
theorem erratum_ktilde_corollary_counterexample :
    ∃ (Ktilde : ℝ → ℝ) (a ΘMinus ΘPlus : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 1 Ktilde ∧ (∀ q : ℝ, Ktilde (-q) = -Ktilde q) ∧
      (∀ q ∈ Icc (-1 : ℝ) 1, 0 < deriv Ktilde q) ∧
      ‖a‖ = 1 ∧ ‖ΘMinus‖ = 1 ∧ ‖ΘPlus‖ = 1 ∧
      0 < Ktilde ⟪a, ΘMinus⟫ ∧ Ktilde ⟪a, ΘPlus⟫ < 0 ∧
      Ktilde ⟪a, ΘMinus⟫ / ⟪a, ΘMinus⟫ = Ktilde ⟪a, ΘPlus⟫ / ⟪a, ΘPlus⟫ ∧
      Ktilde ⟪a, ΘMinus⟫ • ΘPlus - Ktilde ⟪a, ΘPlus⟫ • ΘMinus ≠ 0 ∧
      ⟪a, ΘPlus⟫ ≠ -⟪a, ΘMinus⟫ ∧
      (let v := Ktilde ⟪a, ΘMinus⟫ • ΘPlus - Ktilde ⟪a, ΘPlus⟫ • ΘMinus
       ‖v‖⁻¹ • v ≠ ‖ΘPlus + ΘMinus‖⁻¹ • (ΘPlus + ΘMinus)) := by
  let Ktilde : ℝ → ℝ := fun q ↦ 511 * q + 20 * q ^ 3 - 64 * q ^ 5
  let a : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let ΘMinus : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, √3 / 2]
  let ΘPlus : EuclideanSpace ℝ (Fin 2) := !₂[-(1 / 4), √15 / 4]
  have hcont : ContDiff ℝ 1 Ktilde :=
    ((contDiff_const.mul contDiff_id).add (contDiff_const.mul (contDiff_id.pow 3))).sub
      (contDiff_const.mul (contDiff_id.pow 5))
  have hderiv : ∀ q ∈ Icc (-1 : ℝ) 1, 0 < deriv Ktilde q := fun q hq ↦ by
    have hd : HasDerivAt Ktilde (511 * 1 + 20 * (3 * q ^ 2) - 64 * (5 * q ^ 4)) q :=
      (((hasDerivAt_id q).const_mul 511).add ((hasDerivAt_pow 3 q).const_mul 20)).sub
        ((hasDerivAt_pow 5 q).const_mul 64)
    rw [hd.deriv]; nlinarith [hq.1, hq.2, sq_nonneg q, show q ^ 2 ≤ 1 by nlinarith [hq.1, hq.2]]
  have ha : ‖a‖ = 1 := (sq_eq_one_iff.mp (by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [a])).resolve_right
      (by linarith [norm_nonneg a])
  have hΘM : ‖ΘMinus‖ = 1 := (sq_eq_one_iff.mp (by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [ΘMinus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])).resolve_right
      (by linarith [norm_nonneg ΘMinus])
  have hΘP : ‖ΘPlus‖ = 1 := (sq_eq_one_iff.mp (by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [ΘPlus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)])).resolve_right
      (by linarith [norm_nonneg ΘPlus])
  have hqM : ⟪a, ΘMinus⟫ = 1 / 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; norm_num [a, ΘMinus]
  have hqP : ⟪a, ΘPlus⟫ = -(1 / 4) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; norm_num [a, ΘPlus]
  have hKM : Ktilde ⟪a, ΘMinus⟫ = 256 := by rw [hqM]; norm_num [Ktilde]
  have hKP : Ktilde ⟪a, ΘPlus⟫ = -128 := by rw [hqP]; norm_num [Ktilde]
  have hv_ne : Ktilde ⟪a, ΘMinus⟫ • ΘPlus - Ktilde ⟪a, ΘPlus⟫ • ΘMinus ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h0
    simp only [hKM, hKP, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      ΘPlus, ΘMinus, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3),
      Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 15)]
  refine ⟨Ktilde, a, ΘMinus, ΘPlus, hcont, fun q ↦ by dsimp only [Ktilde]; ring, hderiv, ha, hΘM,
    hΘP, by rw [hKM]; norm_num, by rw [hKP]; norm_num, by rw [hKM, hKP, hqM, hqP]; norm_num, hv_ne,
    by rw [hqM, hqP]; norm_num, fun heq ↦ ?_⟩
  have ha_lhs : ⟪a, ‖Ktilde ⟪a, ΘMinus⟫ • ΘPlus - Ktilde ⟪a, ΘPlus⟫ • ΘMinus‖⁻¹ •
      (Ktilde ⟪a, ΘMinus⟫ • ΘPlus - Ktilde ⟪a, ΘPlus⟫ • ΘMinus)⟫ = 0 := by
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      hKM, hKP, hqM, hqP]; norm_num
  have hsum_ne : ΘPlus + ΘMinus ≠ 0 := fun h0 ↦ by
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0; norm_num [ΘPlus, ΘMinus] at this
  rw [heq, real_inner_smul_right, inner_add_right, hqP, hqM] at ha_lhs
  exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hsum_ne)) (by norm_num) ha_lhs

end ZDeltaShocks

end Papers.arxiv_2607_28860
