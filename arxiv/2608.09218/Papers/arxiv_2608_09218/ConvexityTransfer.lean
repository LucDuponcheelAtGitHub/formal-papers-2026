module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Lillo, Giulia Livieri, Gianluca
   Palmari, "Online Learning of Scale Parameters in Score-Driven Filters", arXiv:2608.09218
   (v4), https://arxiv.org/abs/2608.09218. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2608_09218.ConditionalGain
public import TauCeti.Probability.Distributions.StudentT.Basic
public import TauCeti.Probability.Distributions.StudentT.Moments

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# State-to-Gain Convexity Transfer and Log-Scale Scope Examples

Formalization of Section 5.1 and Appendix A.4 of Fabrizio Lillo, Giulia Livieri, and Gianluca
Palmari, *"Online Learning of Scale Parameters in Score-Driven Filters"* (`arXiv:2608.09218v4`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `realizedStateLoss`, `condStateRisk`, `convexOn_realizedLoss`, `convexOn_condKernelLoss`,
  `strictConvexOn_realizedLoss`, `strictConvexOn_condKernelLoss`, `strongConvexOn_realizedLoss`,
  `strongConvexOn_condKernelLoss`.
- `diagLoading_minSingularValue`, `diagLoading_minSingularValue_pos_iff`,
  `scalarLoading_minSingularValue`, `scalarLoading_minSingularValue_pos_iff`.
- `gaussianLocationLoss`, `gaussianLogScaleLoss`, `convexOn_gaussianLogScaleLoss`,
  `strictConvexOn_gaussianLogScaleLoss`, `not_strictConvexOn_gaussianLogScaleLoss_zero`,
  `unbounded_deriv_gaussianLogScaleLoss`, `variance_id_gaussianReal_exp`.
- `studentTLogScaleLoss`, `deriv_studentTLogScaleLoss_mem_Ioc`, `convexOn_studentTLogScaleLoss`,
  `strictConvexOn_studentTLogScaleLoss`, `not_strictConvexOn_studentTLogScaleLoss_zero`,
  `variance_id_studentTMeasure_scale`.

## Source correspondence

- Section 5.1 (`eq::realizedstate`, `eq::realizedstaterisk`, `prop::convexity_transfer`,
  `eq::inequality`, `rem::convexity_scope`) and Appendix A.4 (`app::proof_convexity_transfer`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_09218

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Real

noncomputable section

section ConvexityTransfer

variable {𝒴 Ω : Type*} {m k : ℕ}

/-- Realised state log-loss $\ell_{t+1}^{\mathrm{st}}(\lambda) = -\log p(y_{t+1} \mid \lambda)$
prior to gain-space pullback. -/
def realizedStateLoss (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : 𝒴)
    (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -Real.log (p yNext lam)

theorem realizedStateLoss_def (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : 𝒴)
    (lam : EuclideanSpace ℝ (Fin m)) :
    realizedStateLoss p yNext lam = -Real.log (p yNext lam) := rfl

theorem realizedLoss_eq_realizedStateLoss (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : 𝒴)
    (b : EuclideanSpace ℝ (Fin m)) (H : Matrix (Fin m) (Fin k) ℝ)
    (u : EuclideanSpace ℝ (Fin k)) :
    realizedLoss p yNext b H u = realizedStateLoss p yNext (hatLambda b H u) := rfl

/-- Conditional state risk $R_{t+1}(\lambda) = \mathsf{E}_t[\ell_{t+1}^{\mathrm{st}}(\lambda)]$
under a regular conditional kernel $\kappa$. -/
def condStateRisk [MeasurableSpace Ω] [MeasurableSpace 𝒴] (κ : Kernel Ω 𝒴)
    (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (ω : Ω)
    (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ y, realizedStateLoss p y lam ∂(κ ω)

theorem condStateRisk_def [MeasurableSpace Ω] [MeasurableSpace 𝒴] (κ : Kernel Ω 𝒴)
    (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (ω : Ω)
    (lam : EuclideanSpace ℝ (Fin m)) :
    condStateRisk κ p ω lam = ∫ y, realizedStateLoss p y lam ∂(κ ω) := rfl

theorem condKernelLoss_eq_condStateRisk [MeasurableSpace Ω] [MeasurableSpace 𝒴] (κ : Kernel Ω 𝒴)
    (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (b : Ω → EuclideanSpace ℝ (Fin m))
    (H : Ω → Matrix (Fin m) (Fin k) ℝ) (ω : Ω) (u : EuclideanSpace ℝ (Fin k)) :
    condKernelLoss κ p b H ω u = condStateRisk κ p ω (hatLambda (b ω) (H ω) u) := rfl

theorem hatLambda_convexCombo (b : EuclideanSpace ℝ (Fin m)) (H : Matrix (Fin m) (Fin k) ℝ)
    (α β : EuclideanSpace ℝ (Fin k)) {a b' : ℝ} (hab : a + b' = 1) :
    hatLambda b H (a • α + b' • β) = a • hatLambda b H α + b' • hatLambda b H β := by
  rw [hatLambda_def, hatLambda_def, hatLambda_def, map_add, map_smul, map_smul]
  calc b + (a • H.toEuclideanLin α + b' • H.toEuclideanLin β)
      = (a + b') • b + (a • H.toEuclideanLin α + b' • H.toEuclideanLin β) := by
          rw [hab, one_smul]
    _ = (a • b + a • H.toEuclideanLin α) + (b' • b + b' • H.toEuclideanLin β) := by
          rw [add_smul]; abel
    _ = a • (b + H.toEuclideanLin α) + b' • (b + H.toEuclideanLin β) := by
          rw [smul_add, smul_add]

theorem hatLambda_sub_hatLambda (b : EuclideanSpace ℝ (Fin m)) (H : Matrix (Fin m) (Fin k) ℝ)
    (α β : EuclideanSpace ℝ (Fin k)) :
    hatLambda b H α - hatLambda b H β = H.toEuclideanLin (α - β) := by
  rw [hatLambda_def, hatLambda_def, add_sub_add_left_eq_sub, ← map_sub]

/-- Affine pullback preserves convexity from the reachable set `reachableSet b H 𝒜` to `𝒜`. -/
theorem convexOn_comp_hatLambda {b : EuclideanSpace ℝ (Fin m)} {H : Matrix (Fin m) (Fin k) ℝ}
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ConvexOn ℝ (reachableSet b H 𝒜) f) (h𝒜 : Convex ℝ 𝒜) :
    ConvexOn ℝ 𝒜 (fun α ↦ f (hatLambda b H α)) := by
  refine ⟨h𝒜, fun α hα β hβ a b' ha hb' hab ↦ ?_⟩
  dsimp only
  rw [hatLambda_convexCombo b H α β hab]
  exact hf.2 ⟨α, hα, rfl⟩ ⟨β, hβ, rfl⟩ ha hb' hab

/-- Affine pullback preserves strict convexity when `H` separates distinct gains in `𝒜`. -/
theorem strictConvexOn_comp_hatLambda {b : EuclideanSpace ℝ (Fin m)} {H : Matrix (Fin m) (Fin k) ℝ}
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : StrictConvexOn ℝ (reachableSet b H 𝒜) f) (h𝒜 : Convex ℝ 𝒜)
    (hH : ∀ α ∈ 𝒜, ∀ β ∈ 𝒜, α ≠ β → H.toEuclideanLin (α - β) ≠ 0) :
    StrictConvexOn ℝ 𝒜 (fun α ↦ f (hatLambda b H α)) := by
  refine ⟨h𝒜, fun α hα β hβ hne a b' ha hb' hab ↦ ?_⟩
  dsimp only
  rw [hatLambda_convexCombo b H α β hab]
  have hneq : hatLambda b H α ≠ hatLambda b H β := by
    rw [ne_eq, hatLambda_eq_hatLambda_iff, isObsEquiv_iff]
    exact hH α hα β hβ hne
  exact hf.2 ⟨α, hα, rfl⟩ ⟨β, hβ, rfl⟩ hneq ha hb' hab

/-- Strong convexity inequality pulled back along `hatLambda b H`
(`prop::convexity_transfer`, item 4, Eq. `eq::inequality`). -/
theorem strongConvexOn_hatLambda_ineq {b : EuclideanSpace ℝ (Fin m)}
    {H : Matrix (Fin m) (Fin k) ℝ} {𝒜 : Set (EuclideanSpace ℝ (Fin k))} {μ : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : StrongConvexOn (reachableSet b H 𝒜) μ f)
    {α β : EuclideanSpace ℝ (Fin k)} (hα : α ∈ 𝒜) (hβ : β ∈ 𝒜)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    f (hatLambda b H (τ • α + (1 - τ) • β)) ≤
      τ * f (hatLambda b H α) + (1 - τ) * f (hatLambda b H β) -
        (μ / 2) * τ * (1 - τ) * ‖H.toEuclideanLin (α - β)‖ ^ 2 := by
  have hab : τ + (1 - τ) = 1 := add_sub_cancel τ 1
  have hineq := hf.2 ⟨α, hα, rfl⟩ ⟨β, hβ, rfl⟩ hτ.1 (sub_nonneg.mpr hτ.2) hab
  dsimp only at hineq
  rw [← hatLambda_convexCombo b H α β hab, hatLambda_sub_hatLambda] at hineq
  simpa only [smul_eq_mul] using hineq.trans_eq (by ring)

/-- Strong-convexity modulus transfer along `hatLambda b H` using any lower bound `c` on
`H.minSingularValue ^ 2`. -/
theorem strongConvexOn_comp_hatLambda_of_sq_le {b : EuclideanSpace ℝ (Fin m)}
    {H : Matrix (Fin m) (Fin k) ℝ} {𝒜 : Set (EuclideanSpace ℝ (Fin k))} {μ c : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : StrongConvexOn (reachableSet b H 𝒜) μ f)
    (h𝒜 : Convex ℝ 𝒜) (hμ : 0 ≤ μ) (hc : c ≤ H.minSingularValue ^ 2) :
    StrongConvexOn 𝒜 (μ * c) (fun α ↦ f (hatLambda b H α)) := by
  refine ⟨h𝒜, fun α hα β hβ a b' ha hb' hab ↦ ?_⟩
  have hineq := hf.2 ⟨α, hα, rfl⟩ ⟨β, hβ, rfl⟩ ha hb' hab
  dsimp only at hineq ⊢
  rw [← hatLambda_convexCombo b H α β hab, hatLambda_sub_hatLambda] at hineq
  have hnorm : c * ‖α - β‖ ^ 2 ≤ ‖H.toEuclideanLin (α - β)‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans (H.sq_minSingularValue_mul_norm_sq_le _)
  refine hineq.trans ?_
  have hdiff : 0 ≤ a * b' * (μ / 2 * ‖H.toEuclideanLin (α - β)‖ ^ 2) -
      a * b' * ((μ * c) / 2 * ‖α - β‖ ^ 2) := by
    have hmul : a * b' * ((μ * c) / 2 * ‖α - β‖ ^ 2) ≤
        a * b' * (μ / 2 * ‖H.toEuclideanLin (α - β)‖ ^ 2) := by
      have : (μ * c) / 2 * ‖α - β‖ ^ 2 = (μ / 2) * (c * ‖α - β‖ ^ 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hnorm (by positivity)) (mul_nonneg ha hb')
    linarith
  simp only [smul_eq_mul]
  linarith

/-- Strong-convexity modulus transfer with sharp singular-value modulus `μ * σ_min(H)^2`. -/
theorem strongConvexOn_comp_hatLambda_minSingularValue {b : EuclideanSpace ℝ (Fin m)}
    {H : Matrix (Fin m) (Fin k) ℝ} {𝒜 : Set (EuclideanSpace ℝ (Fin k))} {μ : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : StrongConvexOn (reachableSet b H 𝒜) μ f)
    (h𝒜 : Convex ℝ 𝒜) (hμ : 0 ≤ μ) :
    StrongConvexOn 𝒜 (μ * H.minSingularValue ^ 2) (fun α ↦ f (hatLambda b H α)) :=
  strongConvexOn_comp_hatLambda_of_sq_le hf h𝒜 hμ le_rfl

/-- `prop::convexity_transfer`, item (1): realized state convexity transfers to `realizedLoss`. -/
theorem convexOn_realizedLoss {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {yNext : 𝒴}
    {b : EuclideanSpace ℝ (Fin m)} {H : Matrix (Fin m) (Fin k) ℝ}
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))}
    (hf : ConvexOn ℝ (reachableSet b H 𝒜) (realizedStateLoss p yNext)) (h𝒜 : Convex ℝ 𝒜) :
    ConvexOn ℝ 𝒜 (realizedLoss p yNext b H) :=
  convexOn_comp_hatLambda hf h𝒜

/-- `prop::convexity_transfer`, item (2): conditional state risk convexity transfers to
`condKernelLoss`. -/
theorem convexOn_condKernelLoss [MeasurableSpace Ω] [MeasurableSpace 𝒴] {κ : Kernel Ω 𝒴}
    {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {b : Ω → EuclideanSpace ℝ (Fin m)}
    {H : Ω → Matrix (Fin m) (Fin k) ℝ} {𝒜 : Set (EuclideanSpace ℝ (Fin k))} {ω : Ω}
    (hf : ConvexOn ℝ (reachableSet (b ω) (H ω) 𝒜) (condStateRisk κ p ω)) (h𝒜 : Convex ℝ 𝒜) :
    ConvexOn ℝ 𝒜 (condKernelLoss κ p b H ω) :=
  convexOn_comp_hatLambda hf h𝒜

/-- `rem::convexity_scope`: conditional expectation preserves convexity of finite state risk. -/
theorem convexOn_condStateRisk_of_realizedStateLoss [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    {κ : Kernel Ω 𝒴} {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {ω : Ω}
    {𝒮 : Set (EuclideanSpace ℝ (Fin m))}
    (hp : ∀ᵐ y ∂(κ ω), ConvexOn ℝ 𝒮 (fun lam ↦ realizedStateLoss p y lam)) (h𝒮 : Convex ℝ 𝒮)
    (hint : ∀ lam ∈ 𝒮, Integrable (fun y ↦ realizedStateLoss p y lam) (κ ω)) :
    ConvexOn ℝ 𝒮 (condStateRisk κ p ω) := by
  refine ⟨h𝒮, fun lam₁ h₁ lam₂ h₂ a b ha hb hab ↦ ?_⟩
  have h_ae : (fun y ↦ realizedStateLoss p y (a • lam₁ + b • lam₂)) ≤ᵐ[κ ω]
      fun y ↦ a * realizedStateLoss p y lam₁ + b * realizedStateLoss p y lam₂ :=
    hp.mono fun y hy ↦ by simpa [smul_eq_mul] using hy.2 h₁ h₂ ha hb hab
  have hle : ∫ y, realizedStateLoss p y (a • lam₁ + b • lam₂) ∂(κ ω) ≤
      ∫ y, a * realizedStateLoss p y lam₁ + b * realizedStateLoss p y lam₂ ∂(κ ω) :=
    integral_mono_ae (hint _ (h𝒮 h₁ h₂ ha hb hab))
      (((hint _ h₁).const_mul a).add ((hint _ h₂).const_mul b)) h_ae
  rw [integral_add ((hint _ h₁).const_mul a) ((hint _ h₂).const_mul b),
    integral_const_mul, integral_const_mul] at hle
  simpa only [condStateRisk_def, smul_eq_mul] using hle

/-- Pointwise a.e. convexity inequality for conditional-expectation loss `condExpLoss`. -/
theorem ae_condExpLoss_convexCombo_le {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℤ mΩ)
    (P : Measure Ω) (t : ℤ) {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {yNext : Ω → 𝒴}
    {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ}
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))}
    (hp : ∀ᵐ ω ∂P, ConvexOn ℝ (reachableSet (b ω) (H ω) 𝒜) (realizedStateLoss p (yNext ω)))
    {α β : EuclideanSpace ℝ (Fin k)} (hα : α ∈ 𝒜) (hβ : β ∈ 𝒜) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hintα : Integrable (fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) α) P)
    (hintβ : Integrable (fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) β) P)
    (hintτ : Integrable (fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω)
      (τ • α + (1 - τ) • β)) P) :
    condExpLoss ℱ P p yNext b H t (τ • α + (1 - τ) • β) ≤ᵐ[P]
      τ • condExpLoss ℱ P p yNext b H t α + (1 - τ) • condExpLoss ℱ P p yNext b H t β := by
  have hab : τ + (1 - τ) = 1 := add_sub_cancel τ 1
  have hpt : (fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) (τ • α + (1 - τ) • β)) ≤ᵐ[P]
      fun ω ↦ τ * realizedLoss p (yNext ω) (b ω) (H ω) α +
        (1 - τ) * realizedLoss p (yNext ω) (b ω) (H ω) β :=
    hp.mono fun ω hω ↦ by
      have hsub := hω.2 ⟨α, hα, rfl⟩ ⟨β, hβ, rfl⟩ hτ.1 (sub_nonneg.mpr hτ.2) hab
      rw [← hatLambda_convexCombo (b ω) (H ω) α β hab] at hsub
      simpa [realizedLoss_eq_realizedStateLoss, smul_eq_mul] using hsub
  have hmono : P[fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) (τ • α + (1 - τ) • β) | ℱ t] ≤ᵐ[P]
      P[fun ω ↦ τ * realizedLoss p (yNext ω) (b ω) (H ω) α +
        (1 - τ) * realizedLoss p (yNext ω) (b ω) (H ω) β | ℱ t] :=
    condExp_mono hintτ ((hintα.const_mul τ).add (hintβ.const_mul (1 - τ))) hpt
  have hlin : P[fun ω ↦ τ * realizedLoss p (yNext ω) (b ω) (H ω) α +
        (1 - τ) * realizedLoss p (yNext ω) (b ω) (H ω) β | ℱ t] =ᵐ[P]
      τ • condExpLoss ℱ P p yNext b H t α + (1 - τ) • condExpLoss ℱ P p yNext b H t β := by
    have hadd := condExp_add (hintα.const_mul τ) (hintβ.const_mul (1 - τ)) (ℱ t)
    have hs1 := condExp_smul (μ := P) τ (fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) α) (ℱ t)
    have hs2 := condExp_smul (μ := P) (1 - τ)
      (fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) β) (ℱ t)
    filter_upwards [hadd, hs1, hs2] with ω ha h1 h2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha h1 h2 ⊢
    change P[(fun x ↦ τ * realizedLoss p (yNext x) (b x) (H x) α) +
        fun x ↦ (1 - τ) * realizedLoss p (yNext x) (b x) (H x) β | ℱ t] ω =
      τ * P[fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) α | ℱ t] ω +
        (1 - τ) * P[fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) β | ℱ t] ω
    rw [ha, ← h1, ← h2]
    rfl
  exact hmono.trans_eq hlin

/-- `prop::convexity_transfer`, item (3) for `realizedLoss`. -/
theorem strictConvexOn_realizedLoss {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {yNext : 𝒴}
    {b : EuclideanSpace ℝ (Fin m)} {H : Matrix (Fin m) (Fin k) ℝ}
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))}
    (hf : StrictConvexOn ℝ (reachableSet b H 𝒜) (realizedStateLoss p yNext))
    (h𝒜 : Convex ℝ 𝒜) (hH : ∀ α ∈ 𝒜, ∀ β ∈ 𝒜, α ≠ β → H.toEuclideanLin (α - β) ≠ 0) :
    StrictConvexOn ℝ 𝒜 (realizedLoss p yNext b H) :=
  strictConvexOn_comp_hatLambda hf h𝒜 hH

/-- `prop::convexity_transfer`, item (3) for `condKernelLoss`. -/
theorem strictConvexOn_condKernelLoss [MeasurableSpace Ω] [MeasurableSpace 𝒴] {κ : Kernel Ω 𝒴}
    {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {b : Ω → EuclideanSpace ℝ (Fin m)}
    {H : Ω → Matrix (Fin m) (Fin k) ℝ} {𝒜 : Set (EuclideanSpace ℝ (Fin k))} {ω : Ω}
    (hf : StrictConvexOn ℝ (reachableSet (b ω) (H ω) 𝒜) (condStateRisk κ p ω))
    (h𝒜 : Convex ℝ 𝒜)
    (hH : ∀ α ∈ 𝒜, ∀ β ∈ 𝒜, α ≠ β → (H ω).toEuclideanLin (α - β) ≠ 0) :
    StrictConvexOn ℝ 𝒜 (condKernelLoss κ p b H ω) :=
  strictConvexOn_comp_hatLambda hf h𝒜 hH

/-- `prop::convexity_transfer`, item (4) (Eq. `eq::inequality`) for `realizedLoss`. -/
theorem realizedLoss_strongConvex_ineq {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {yNext : 𝒴}
    {b : EuclideanSpace ℝ (Fin m)} {H : Matrix (Fin m) (Fin k) ℝ}
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} {μ : ℝ}
    (hf : StrongConvexOn (reachableSet b H 𝒜) μ (realizedStateLoss p yNext))
    {α β : EuclideanSpace ℝ (Fin k)} (hα : α ∈ 𝒜) (hβ : β ∈ 𝒜)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    realizedLoss p yNext b H (τ • α + (1 - τ) • β) ≤
      τ * realizedLoss p yNext b H α + (1 - τ) * realizedLoss p yNext b H β -
        (μ / 2) * τ * (1 - τ) * ‖H.toEuclideanLin (α - β)‖ ^ 2 :=
  strongConvexOn_hatLambda_ineq hf hα hβ hτ

/-- `prop::convexity_transfer`, item (4) for `realizedLoss` with singular-value bound. -/
theorem strongConvexOn_realizedLoss {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {yNext : 𝒴}
    {b : EuclideanSpace ℝ (Fin m)} {H : Matrix (Fin m) (Fin k) ℝ}
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} {μ c : ℝ}
    (hf : StrongConvexOn (reachableSet b H 𝒜) μ (realizedStateLoss p yNext))
    (h𝒜 : Convex ℝ 𝒜) (hμ : 0 ≤ μ) (hc : c ≤ H.minSingularValue ^ 2) :
    StrongConvexOn 𝒜 (μ * c) (realizedLoss p yNext b H) :=
  strongConvexOn_comp_hatLambda_of_sq_le hf h𝒜 hμ hc

/-- `prop::convexity_transfer`, item (4) (Eq. `eq::inequality`) for `condKernelLoss`. -/
theorem condKernelLoss_strongConvex_ineq [MeasurableSpace Ω] [MeasurableSpace 𝒴] {κ : Kernel Ω 𝒴}
    {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {b : Ω → EuclideanSpace ℝ (Fin m)}
    {H : Ω → Matrix (Fin m) (Fin k) ℝ} {𝒜 : Set (EuclideanSpace ℝ (Fin k))} {ω : Ω} {μ : ℝ}
    (hf : StrongConvexOn (reachableSet (b ω) (H ω) 𝒜) μ (condStateRisk κ p ω))
    {α β : EuclideanSpace ℝ (Fin k)} (hα : α ∈ 𝒜) (hβ : β ∈ 𝒜)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    condKernelLoss κ p b H ω (τ • α + (1 - τ) • β) ≤
      τ * condKernelLoss κ p b H ω α + (1 - τ) * condKernelLoss κ p b H ω β -
        (μ / 2) * τ * (1 - τ) * ‖(H ω).toEuclideanLin (α - β)‖ ^ 2 :=
  strongConvexOn_hatLambda_ineq hf hα hβ hτ

/-- `prop::convexity_transfer`, item (4) for `condKernelLoss` with singular-value bound. -/
theorem strongConvexOn_condKernelLoss [MeasurableSpace Ω] [MeasurableSpace 𝒴] {κ : Kernel Ω 𝒴}
    {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {b : Ω → EuclideanSpace ℝ (Fin m)}
    {H : Ω → Matrix (Fin m) (Fin k) ℝ} {𝒜 : Set (EuclideanSpace ℝ (Fin k))} {ω : Ω}
    {μ c : ℝ} (hf : StrongConvexOn (reachableSet (b ω) (H ω) 𝒜) μ (condStateRisk κ p ω))
    (h𝒜 : Convex ℝ 𝒜) (hμ : 0 ≤ μ) (hc : c ≤ (H ω).minSingularValue ^ 2) :
    StrongConvexOn 𝒜 (μ * c) (condKernelLoss κ p b H ω) :=
  strongConvexOn_comp_hatLambda_of_sq_le hf h𝒜 hμ hc

/-- Closed-form minimum singular value of the diagonal gain loading `diagLoading d`
for `0 < m`: $\sigma_{\min}(\mathrm{diag}(d)) = \min_j |d_j|$. -/
theorem diagLoading_minSingularValue (hm : 0 < m) (d : EuclideanSpace ℝ (Fin m)) :
    (diagLoading d).minSingularValue =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
        (fun j ↦ |d j|) := by
  let f : Fin m → ℝ := fun j ↦ |d j|
  let perm : Equiv.Perm (Fin m) := Tuple.sortDesc f
  have hperm : Antitone fun k : Fin m ↦ ‖d.ofLp (perm k)‖ := by
    intro i j hij
    simpa [f, Real.norm_eq_abs] using Tuple.antitone_sortDesc f hij
  let last : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  have hsv : (diagLoading d).minSingularValue = |d (perm last)| := by
    rw [Matrix.minSingularValue_def, Fintype.card_fin]
    have hdiag : (diagLoading d).toEuclideanLin =
        Matrix.toLin (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (Matrix.diagonal d.ofLp) := by
      rw [diagLoading_def d, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rw [hdiag]
    have h := Matrix.singularValues_toLin_diagonal
      (EuclideanSpace.basisFun (Fin m) ℝ) d.ofLp perm hperm last
    simpa [last, Real.norm_eq_abs] using h
  rw [hsv]
  refine le_antisymm ?_ (Finset.inf'_le (fun j ↦ |d j|) (Finset.mem_univ (perm last)))
  refine Finset.le_inf' _ _ fun j _ ↦ ?_
  obtain ⟨k, rfl⟩ := perm.surjective j
  exact hperm (Nat.le_sub_one_of_lt k.isLt)

theorem diagLoading_minSingularValue_pos_iff (hm : 0 < m) (d : EuclideanSpace ℝ (Fin m)) :
    0 < (diagLoading d).minSingularValue ↔ ∀ j, d j ≠ 0 := by
  rw [diagLoading_minSingularValue hm d, Finset.lt_inf'_iff]
  simp [abs_pos]

/-- Closed-form minimum singular value of the scalar gain loading `scalarLoading d`:
$\sigma_{\min}(d) = \|d\|$. -/
theorem scalarLoading_minSingularValue (d : EuclideanSpace ℝ (Fin m)) :
    (scalarLoading d).minSingularValue = ‖d‖ := by
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
  have hx : ‖x‖ = 1 := by simp [x]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hsing := (scalarLoading d).toEuclideanLin.singularValues_eq_single_of_finrank_eq_one hfin hx
  have hlin : (scalarLoading d).toEuclideanLin x = d := by
    have h := hatLambda_scalarLoading_eq (0 : EuclideanSpace ℝ (Fin m)) d x
    rw [hatLambda_def, zero_add, zero_add] at h
    simpa [x] using h
  rw [Matrix.minSingularValue_def, Fintype.card_fin, Nat.sub_self, hsing, hlin,
    Finsupp.single_eq_same]

theorem scalarLoading_minSingularValue_pos_iff (d : EuclideanSpace ℝ (Fin m)) :
    0 < (scalarLoading d).minSingularValue ↔ d ≠ 0 := by
  rw [scalarLoading_minSingularValue, norm_pos_iff]

end ConvexityTransfer

section ScopeExamples

/-- State negative log-likelihood in the Gaussian location model with variance `σSq`. -/
def gaussianLocationLoss (σSq : ℝ≥0) (y lam : ℝ) : ℝ :=
  -Real.log (gaussianPDFReal lam σSq y)

theorem gaussianLocationLoss_def (σSq : ℝ≥0) (y lam : ℝ) :
    gaussianLocationLoss σSq y lam = -Real.log (gaussianPDFReal lam σSq y) := rfl

theorem gaussianLocationLoss_eq {σSq : ℝ≥0} (hσ : 0 < σSq) (y lam : ℝ) :
    gaussianLocationLoss σSq y lam =
      (1 / 2) * Real.log (2 * π * σSq) + (y - lam) ^ 2 / (2 * σSq) := by
  have hpos : (0 : ℝ) < σSq := hσ
  rw [gaussianLocationLoss_def, gaussianPDFReal_def]
  simp only
  rw [Real.log_mul (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))) (Real.exp_ne_zero _),
    Real.log_inv, Real.log_exp, Real.sqrt_eq_rpow, Real.log_rpow (by positivity)]
  have hsq : (y - lam) ^ 2 = (lam - y) ^ 2 := by ring
  rw [hsq]; ring

theorem strongConvexOn_gaussianLocationLoss {σSq : ℝ≥0} (hσ : 0 < σSq) (y : ℝ) :
    StrongConvexOn Set.univ (σSq : ℝ)⁻¹ (gaussianLocationLoss σSq y) := by
  have hpos : (0 : ℝ) < σSq := hσ
  rw [strongConvexOn_iff_convex]
  have hfun : (fun x : ℝ ↦ gaussianLocationLoss σSq y x - (σSq : ℝ)⁻¹ / 2 * ‖x‖ ^ 2) =
      fun x : ℝ ↦ ((1 / 2) * Real.log (2 * π * σSq) + y ^ 2 / (2 * σSq)) +
        (-y / σSq) * x := by
    ext x
    rw [gaussianLocationLoss_eq hσ y x, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  rw [hfun]
  exact ((convexOn_const _ convex_univ).add
    ((LinearMap.mul ℝ ℝ (-y / σSq)).convexOn convex_univ))

theorem strongConvexOn_gaussianLocationLoss_scalar {σSq : ℝ≥0} (hσ : 0 < σSq) (y b d : ℝ) :
    StrongConvexOn Set.univ (d ^ 2 / σSq) (fun α ↦ gaussianLocationLoss σSq y (b + d * α)) := by
  have hbase := strongConvexOn_gaussianLocationLoss hσ y
  refine ⟨convex_univ, fun α _ β _ a b' ha hb' hab ↦ ?_⟩
  have hcomb : b + d * (a • α + b' • β) = a • (b + d * α) + b' • (b + d * β) := by
    simp only [smul_eq_mul]
    calc b + d * (a * α + b' * β)
        = (a + b') * b + d * (a * α + b' * β) := by rw [hab, one_mul]
      _ = a * (b + d * α) + b' * (b + d * β) := by ring
  have hineq := hbase.2 (Set.mem_univ (b + d * α)) (Set.mem_univ (b + d * β)) ha hb' hab
  dsimp only at hineq ⊢
  rw [← hcomb] at hineq
  refine hineq.trans_eq ?_
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hdiff : (b + d * α) - (b + d * β) = d * (α - β) := by ring
  rw [hdiff]
  ring

/-- State negative log-likelihood for the Gaussian log scale-squared model
$y \mid h \sim \mathcal{N}(0, e^h)$. -/
def gaussianLogScaleLoss (y h : ℝ) : ℝ :=
  -Real.log (gaussianPDFReal 0 (NNReal.mk (Real.exp h) (Real.exp_pos h).le) y)

theorem gaussianLogScaleLoss_def (y h : ℝ) :
    gaussianLogScaleLoss y h =
      -Real.log (gaussianPDFReal 0 (NNReal.mk (Real.exp h) (Real.exp_pos h).le) y) := rfl

theorem gaussianLogScaleLoss_eq (y h : ℝ) :
    gaussianLogScaleLoss y h =
      (1 / 2) * Real.log (2 * π) + (1 / 2) * (h + y ^ 2 * Real.exp (-h)) := by
  have hexp : 0 < Real.exp h := Real.exp_pos h
  have hpi : 0 < 2 * π * Real.exp h := by positivity
  rw [gaussianLogScaleLoss_def, gaussianPDFReal_def]
  simp only [sub_zero, NNReal.coe_mk]
  rw [Real.log_mul (inv_ne_zero (Real.sqrt_ne_zero'.mpr hpi)) (Real.exp_ne_zero _),
    Real.log_inv, Real.log_exp, Real.sqrt_eq_rpow, Real.log_rpow hpi,
    Real.log_mul (by positivity) hexp.ne', Real.log_exp, Real.exp_neg]
  ring

theorem hasDerivAt_gaussianLogScaleLoss (y h : ℝ) :
    HasDerivAt (gaussianLogScaleLoss y) ((1 / 2) * (1 - y ^ 2 * Real.exp (-h))) h := by
  have hfn : gaussianLogScaleLoss y =
      fun t ↦ (1 / 2) * Real.log (2 * π) + (1 / 2) * (t + y ^ 2 * Real.exp (-t)) :=
    funext (gaussianLogScaleLoss_eq y)
  rw [hfn]
  have hd : HasDerivAt (fun t : ℝ ↦ t + y ^ 2 * Real.exp (-t)) (1 - y ^ 2 * Real.exp (-h)) h := by
    have h1 := hasDerivAt_id h
    have h2 := ((hasDerivAt_neg h).exp).const_mul (y ^ 2)
    simpa [sub_eq_add_neg, mul_neg] using h1.fun_add h2
  simpa using (hd.const_mul (1 / 2 : ℝ)).const_add ((1 / 2) * Real.log (2 * π))

theorem deriv_gaussianLogScaleLoss (y h : ℝ) :
    deriv (gaussianLogScaleLoss y) h = (1 / 2) * (1 - y ^ 2 * Real.exp (-h)) :=
  (hasDerivAt_gaussianLogScaleLoss y h).deriv

theorem hasDerivAt_deriv_gaussianLogScaleLoss (y h : ℝ) :
    HasDerivAt (deriv (gaussianLogScaleLoss y)) ((1 / 2) * y ^ 2 * Real.exp (-h)) h := by
  have hfn : deriv (gaussianLogScaleLoss y) = fun t ↦ (1 / 2) * (1 - y ^ 2 * Real.exp (-t)) :=
    funext (deriv_gaussianLogScaleLoss y)
  rw [hfn]
  have hd := (((hasDerivAt_neg h).exp).const_mul (y ^ 2)).const_sub 1
  simpa [mul_assoc] using hd.const_mul (1 / 2 : ℝ)

theorem iteratedDeriv_two_gaussianLogScaleLoss (y h : ℝ) :
    (deriv^[2] (gaussianLogScaleLoss y)) h = (1 / 2) * y ^ 2 * Real.exp (-h) := by
  change deriv (deriv (gaussianLogScaleLoss y)) h = _
  exact (hasDerivAt_deriv_gaussianLogScaleLoss y h).deriv

/-- The Gaussian log-scale-squared negative log-likelihood `gaussianLogScaleLoss y` is convex on
`ℝ` for every observation `y`. -/
theorem convexOn_gaussianLogScaleLoss (y : ℝ) :
    ConvexOn ℝ Set.univ (gaussianLogScaleLoss y) := by
  refine convexOn_univ_of_deriv2_nonneg ?_ ?_ ?_
  · exact fun h ↦ (hasDerivAt_gaussianLogScaleLoss y h).differentiableAt
  · exact fun h ↦ (hasDerivAt_deriv_gaussianLogScaleLoss y h).differentiableAt
  · intro h
    rw [iteratedDeriv_two_gaussianLogScaleLoss]
    positivity

/-- For any nonzero observation `y ≠ 0`, `gaussianLogScaleLoss y` is strictly convex on `ℝ`. -/
theorem strictConvexOn_gaussianLogScaleLoss {y : ℝ} (hy : y ≠ 0) :
    StrictConvexOn ℝ Set.univ (gaussianLogScaleLoss y) := by
  refine strictConvexOn_univ_of_deriv2_pos ?_ ?_
  · have hdiff : Differentiable ℝ (gaussianLogScaleLoss y) :=
      fun h ↦ (hasDerivAt_gaussianLogScaleLoss y h).differentiableAt
    exact hdiff.continuous
  · intro h
    rw [iteratedDeriv_two_gaussianLogScaleLoss]
    positivity

theorem gaussianLogScaleLoss_zero_eq (h : ℝ) :
    gaussianLogScaleLoss 0 h = (1 / 2) * Real.log (2 * π) + (1 / 2) * h := by
  rw [gaussianLogScaleLoss_eq]; ring

/-- At `y = 0`, `gaussianLogScaleLoss 0` is affine and therefore fails to be strictly convex. -/
theorem not_strictConvexOn_gaussianLogScaleLoss_zero :
    ¬ StrictConvexOn ℝ Set.univ (gaussianLogScaleLoss 0) := by
  intro hsc
  have hlt := hsc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ)) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [gaussianLogScaleLoss_zero_eq, smul_eq_mul] at hlt
  linarith

/-- For any nonzero observation `y ≠ 0`, the derivative of `gaussianLogScaleLoss y` is unbounded
over `h ∈ ℝ`. -/
theorem unbounded_deriv_gaussianLogScaleLoss {y : ℝ} (hy : y ≠ 0) (M : ℝ) :
    ∃ h : ℝ, M < |deriv (gaussianLogScaleLoss y) h| := by
  have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  let C : ℝ := (2 * max M 0 + 1) / y ^ 2 + 1
  refine ⟨-Real.log C, ?_⟩
  have hC : 0 < C := by positivity
  rw [deriv_gaussianLogScaleLoss, neg_neg, Real.exp_log hC]
  have hval : (1 / 2) * (1 - y ^ 2 * C) = -(max M 0) - y ^ 2 / 2 := by
    dsimp only [C]; field_simp; ring
  rw [hval, abs_of_neg (by linarith [le_max_right M 0])]
  linarith [le_max_left M 0]

/-- Variance of a centred Gaussian law with variance parameter `exp h` equals `exp h`. -/
theorem variance_id_gaussianReal_exp (h : ℝ) :
    Var[id; gaussianReal 0 (NNReal.mk (Real.exp h) (Real.exp_pos h).le)] = Real.exp h := by
  simp

/-- Normalization constant $-\log C_{\nu_{\mathrm{df}}}$ in the Student-$t$ log scale-squared
loss. -/
def studentTLogConst (ν : ℝ) : ℝ :=
  -Real.log (Real.Gamma ((ν + 1) / 2) / (√(ν * π) * Real.Gamma (ν / 2)))

/-- State negative log-likelihood for the Student-$t$ log scale-squared model
$y = e^{h/2} Z$ with $Z \sim t_\nu$. -/
def studentTLogScaleLoss (ν y h : ℝ) : ℝ :=
  -Real.log (Real.exp (-h / 2) * TauCeti.Probability.studentTPDFReal ν (Real.exp (-h / 2) * y))

theorem studentTLogScaleLoss_def (ν y h : ℝ) :
    studentTLogScaleLoss ν y h =
      -Real.log (Real.exp (-h / 2) *
        TauCeti.Probability.studentTPDFReal ν (Real.exp (-h / 2) * y)) := rfl

theorem studentTLogScaleLoss_eq {ν : ℝ} (hν : 0 < ν) (y h : ℝ) :
    studentTLogScaleLoss ν y h =
      studentTLogConst ν + (1 / 2) * h +
        ((ν + 1) / 2) * Real.log (1 + y ^ 2 * Real.exp (-h) / ν) := by
  have hcpos := TauCeti.Probability.studentT_const_pos hν
  have hexpsq : (Real.exp (-h / 2) * y) ^ 2 = y ^ 2 * Real.exp (-h) := by
    rw [mul_pow, mul_comm (Real.exp (-h / 2) ^ 2), ← Real.exp_nat_mul]
    congr 2
    ring
  have h1z : 0 < 1 + y ^ 2 * Real.exp (-h) / ν := by positivity
  rw [studentTLogScaleLoss_def, TauCeti.Probability.studentTPDFReal_of_pos hν, hexpsq]
  rw [Real.log_mul (Real.exp_ne_zero _) (mul_pos hcpos (Real.rpow_pos_of_pos h1z _)).ne',
    Real.log_mul hcpos.ne' (Real.rpow_pos_of_pos h1z _).ne',
    Real.log_exp, Real.log_rpow h1z, studentTLogConst]
  ring

theorem hasDerivAt_studentTLogScaleLoss {ν : ℝ} (hν : 0 < ν) (y h : ℝ) :
    HasDerivAt (studentTLogScaleLoss ν y)
      (1 / 2 - ((ν + 1) / 2) * (y ^ 2 * Real.exp (-h) / ν) /
        (1 + y ^ 2 * Real.exp (-h) / ν)) h := by
  have hfn : studentTLogScaleLoss ν y = fun t ↦
      studentTLogConst ν + (1 / 2) * t +
        ((ν + 1) / 2) * Real.log (1 + y ^ 2 * Real.exp (-t) / ν) :=
    funext (studentTLogScaleLoss_eq hν y)
  rw [hfn]
  have hz : HasDerivAt (fun t : ℝ ↦ 1 + y ^ 2 * Real.exp (-t) / ν)
      (-(y ^ 2 * Real.exp (-h) / ν)) h := by
    have h1 := (((hasDerivAt_neg h).exp).const_mul (y ^ 2)).div_const ν
    simpa [mul_neg, neg_div] using h1.const_add 1
  have hpos : 1 + y ^ 2 * Real.exp (-h) / ν ≠ 0 :=
    (by positivity : 0 < 1 + y ^ 2 * Real.exp (-h) / ν).ne'
  have hlog := (hz.log hpos).const_mul ((ν + 1) / 2)
  have hlin := ((hasDerivAt_id h).const_mul (1 / 2 : ℝ)).const_add (studentTLogConst ν)
  have hsum := hlin.fun_add hlog
  convert hsum using 1
  · ext t; simp only [id_eq]
  · ring

theorem deriv_studentTLogScaleLoss {ν : ℝ} (hν : 0 < ν) (y h : ℝ) :
    deriv (studentTLogScaleLoss ν y) h =
      1 / 2 - ((ν + 1) / 2) * (y ^ 2 * Real.exp (-h) / ν) /
        (1 + y ^ 2 * Real.exp (-h) / ν) :=
  (hasDerivAt_studentTLogScaleLoss hν y h).deriv

/-- The Student-$t$ score with respect to log scale-squared `h` is uniformly bounded and
saturating in `[-ν/2, 1/2]` (`rem::convexity_scope`). -/
theorem deriv_studentTLogScaleLoss_mem_Ioc {ν : ℝ} (hν : 0 < ν) (y h : ℝ) :
    deriv (studentTLogScaleLoss ν y) h ∈ Set.Ioc (-ν / 2) (1 / 2) := by
  rw [deriv_studentTLogScaleLoss hν y h]
  set z : ℝ := y ^ 2 * Real.exp (-h) / ν
  have hz_nn : 0 ≤ z := by positivity
  have h1z : 0 < 1 + z := by linarith
  have hfrac_nn : 0 ≤ z / (1 + z) := div_nonneg hz_nn h1z.le
  have hfrac_lt : z / (1 + z) < 1 := (div_lt_one h1z).mpr (lt_one_add z)
  have hnu1 : 0 < (ν + 1) / 2 := by linarith
  refine ⟨?_, ?_⟩
  · have hmul : ((ν + 1) / 2) * (z / (1 + z)) < (ν + 1) / 2 := by
      simpa using mul_lt_mul_of_pos_left hfrac_lt hnu1
    linarith [show ((ν + 1) / 2) * z / (1 + z) = ((ν + 1) / 2) * (z / (1 + z)) by ring]
  · have : 0 ≤ ((ν + 1) / 2) * z / (1 + z) := by positivity
    linarith

theorem abs_deriv_studentTLogScaleLoss_le {ν : ℝ} (hν : 0 < ν) (y h : ℝ) :
    |deriv (studentTLogScaleLoss ν y) h| ≤ max (1 / 2) (ν / 2) := by
  have hmem := deriv_studentTLogScaleLoss_mem_Ioc hν y h
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · linarith [le_max_right (1 / 2) (ν / 2), hmem.1]
  · exact hmem.2.trans (le_max_left _ _)

theorem hasDerivAt_deriv_studentTLogScaleLoss {ν : ℝ} (hν : 0 < ν) (y h : ℝ) :
    HasDerivAt (deriv (studentTLogScaleLoss ν y))
      (((ν + 1) / 2) * (y ^ 2 * Real.exp (-h) / ν) /
        (1 + y ^ 2 * Real.exp (-h) / ν) ^ 2) h := by
  have hfn : deriv (studentTLogScaleLoss ν y) = fun t ↦
      1 / 2 - ((ν + 1) / 2) * (y ^ 2 * Real.exp (-t) / ν) /
        (1 + y ^ 2 * Real.exp (-t) / ν) :=
    funext (deriv_studentTLogScaleLoss hν y)
  rw [hfn]
  have hz : HasDerivAt (fun t : ℝ ↦ y ^ 2 * Real.exp (-t) / ν)
      (-(y ^ 2 * Real.exp (-h) / ν)) h := by
    simpa [mul_neg, neg_div] using (((hasDerivAt_neg h).exp).const_mul (y ^ 2)).div_const ν
  have h1z : HasDerivAt (fun t : ℝ ↦ 1 + y ^ 2 * Real.exp (-t) / ν)
      (-(y ^ 2 * Real.exp (-h) / ν)) h := hz.const_add 1
  have hpos : 1 + y ^ 2 * Real.exp (-h) / ν ≠ 0 := by positivity
  have hq := (hz.fun_div h1z hpos).const_mul ((ν + 1) / 2)
  have hsub := (hasDerivAt_const h (1 / 2 : ℝ)).fun_sub hq
  convert hsub using 1
  · ext t; ring
  · have hpos' : 1 + y ^ 2 * Real.exp (-h) * ν⁻¹ ≠ 0 := by simpa [div_eq_mul_inv] using hpos
    field_simp [hpos, hpos']
    ring

theorem iteratedDeriv_two_studentTLogScaleLoss {ν : ℝ} (hν : 0 < ν) (y h : ℝ) :
    (deriv^[2] (studentTLogScaleLoss ν y)) h =
      ((ν + 1) / 2) * (y ^ 2 * Real.exp (-h) / ν) /
        (1 + y ^ 2 * Real.exp (-h) / ν) ^ 2 := by
  change deriv (deriv (studentTLogScaleLoss ν y)) h = _
  exact (hasDerivAt_deriv_studentTLogScaleLoss hν y h).deriv

/-- For `0 < ν`, the Student-$t$ log-scale-squared negative log-likelihood
`studentTLogScaleLoss ν y` is convex on `ℝ` for every observation `y`. -/
theorem convexOn_studentTLogScaleLoss {ν : ℝ} (hν : 0 < ν) (y : ℝ) :
    ConvexOn ℝ Set.univ (studentTLogScaleLoss ν y) := by
  refine convexOn_univ_of_deriv2_nonneg ?_ ?_ ?_
  · exact fun h ↦ (hasDerivAt_studentTLogScaleLoss hν y h).differentiableAt
  · exact fun h ↦ (hasDerivAt_deriv_studentTLogScaleLoss hν y h).differentiableAt
  · intro h
    rw [iteratedDeriv_two_studentTLogScaleLoss hν]
    positivity

/-- For `0 < ν` and any nonzero observation `y ≠ 0`, `studentTLogScaleLoss ν y` is strictly convex
on `ℝ`. -/
theorem strictConvexOn_studentTLogScaleLoss {ν : ℝ} (hν : 0 < ν) {y : ℝ} (hy : y ≠ 0) :
    StrictConvexOn ℝ Set.univ (studentTLogScaleLoss ν y) := by
  refine strictConvexOn_univ_of_deriv2_pos ?_ ?_
  · have hdiff : Differentiable ℝ (studentTLogScaleLoss ν y) :=
      fun h ↦ (hasDerivAt_studentTLogScaleLoss hν y h).differentiableAt
    exact hdiff.continuous
  · intro h
    rw [iteratedDeriv_two_studentTLogScaleLoss hν]
    have hexp : 0 < Real.exp (-h) := Real.exp_pos (-h)
    have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
    positivity

theorem studentTLogScaleLoss_zero_eq {ν : ℝ} (hν : 0 < ν) (h : ℝ) :
    studentTLogScaleLoss ν 0 h = studentTLogConst ν + (1 / 2) * h := by
  rw [studentTLogScaleLoss_eq hν]; simp

/-- At `y = 0`, `studentTLogScaleLoss ν 0` (`0 < ν`) is affine and fails to be strictly convex. -/
theorem not_strictConvexOn_studentTLogScaleLoss_zero {ν : ℝ} (hν : 0 < ν) :
    ¬ StrictConvexOn ℝ Set.univ (studentTLogScaleLoss ν 0) := by
  intro hsc
  have hlt := hsc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ)) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [studentTLogScaleLoss_zero_eq hν, smul_eq_mul] at hlt
  linarith

/-- Predictive variance of the log scale-squared Student-$t$ return law $e^{h/2} Z$
when $\nu_{\mathrm{df}} > 2$: $\mathrm{Var}(e^{h/2} Z) = e^h \nu / (\nu - 2)$. -/
theorem variance_id_studentTMeasure_scale {ν : ℝ} (hν : 2 < ν) (h : ℝ) :
    Var[id; (TauCeti.Probability.studentTMeasure ν).map (fun z ↦ Real.exp (h / 2) * z)] =
      Real.exp h * (ν / (ν - 2)) := by
  rw [variance_id_map (measurable_id'.const_mul _).aemeasurable, variance_const_mul,
    show Var[fun x : ℝ ↦ x; TauCeti.Probability.studentTMeasure ν] =
      Var[id; TauCeti.Probability.studentTMeasure ν] from rfl,
    TauCeti.Probability.variance_id_studentTMeasure hν, ← Real.exp_nat_mul]
  congr 2
  ring

end ScopeExamples


end

end Papers.arxiv_2608_09218
